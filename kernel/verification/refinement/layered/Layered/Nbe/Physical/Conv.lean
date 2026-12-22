import Layered.Nbe.Physical.SpineChain
import Layered.Nbe.Physical.SlotShapes
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE
import Layered.Nbe.Physical.PureHelpers
import Layered.Nbe.Physical.RegionLookup
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Terms.NodeEq

/-!
# Batch E (4/4): Main Conversion Driver (`Conv.lean`)

Proves the `Proof.Core.body` step theorems for the five conversion components of `Proof.Core`:
1. `conv_cold_step` (`ConvStepSpec`)
2. `conv_delta_step` (`ConvStepSpec`)
3. `conv_step_step` (`ConvStepSpec`)
4. `conv_closure_step` (`ConvClosureSpec`)
5. `conv_types_step` (`ConvTypesSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

open Kernel.nbe
open Layered.Nbe

/-! ### Local Helpers -/

private theorem derives_lift_locals_cv {W} {L1 L2 : LocalTable} {Δ : Ctx} {f : Form}
    (hL : LocalTable.Grows L1 L2) (hcur : FrameCurrent Δ L2)
    (hd : Derives W { Δ with locals := L1 Δ.context } f) :
    Derives W Δ f :=
  hd.mono_locals (L' := Δ.locals) (fun i l hl => by rw [hcur i]; exact hL Δ.context i l hl)

private theorem conv_ev_mono_cv {W} {L1 L2 : LocalTable} {o : LocalOrigin} {a b : CVal}
    (hL : LocalTable.Grows L1 L2) (hev : ConversionEvidence W L1 o a b) :
    ConversionEvidence W L2 o a b := fun Δ hcur hal => by
  have h0 := hev { Δ with locals := L1 Δ.context } (fun _ => rfl) (by cases o <;> exact hal)
  exact h0.imp (derives_lift_locals_cv hL hcur) (derives_lift_locals_cv hL hcur)

private theorem v_eq_iff_cv {x y : nbe.V} {b : Bool}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq x y = ok b) : b = true ↔ x = y := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  cases Result.ok_injective h
  exact decide_eq_true_iff

private theorem usize_cast_u32_val_cv (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem vec_index_usize_cv {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem origin_allows_locals_cv {o : LocalOrigin} {Δ : Ctx} {L}
    (h : o.Allows Δ) : o.Allows { Δ with locals := L } := by
  cases o <;> exact h

private theorem result_map_done_spec {r : core.result.Result Bool nbe.Fail}
    {r' : core.result.Result nbe.Step nbe.Fail}
    (h : core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r () = ok r') :
    match r with
    | .Ok b => r' = .Ok (.Done b)
    | .Err e => r' = .Err e := by
  unfold core.result.Result.map at h
  cases r with
  | Err e => cases Result.ok_injective h; rfl
  | Ok b =>
    unfold nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep
      nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep.call_once
      nbe.Step.Done.constructor at h
    simp only [bind_ok] at h
    cases Result.ok_injective h; rfl

private theorem biguint_arc_eq_true {a b : alloc.sync.Arc num_bigint.biguint.BigUint}
    (h : alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint a b = ok true) :
    a.val = b.val := by
  unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint at h
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec] at h
  exact of_decide_eq_true (Result.ok_injective h)

private theorem usable_join_left_cv {o1 o2 : LocalOrigin} :
    UsableBy (o1.join o2) o1 := fun _ h => by
  cases o1 <;> cases o2 <;> simp [LocalOrigin.join, LocalOrigin.Allows] at h ⊢ <;> exact h

private theorem usable_join_right_cv {Δ : Ctx} {o1 o2 : LocalOrigin}
    (h1 : o1.Allows Δ) (h2 : o2.Allows Δ) :
    UsableBy (o1.join o2) o2 := (LocalOrigin.join_allows_refines h1 h2).2.2

private theorem usable_join_pair_cv {o ox oy : LocalOrigin}
    (hx : UsableBy o ox) (hy : UsableBy o oy) : UsableBy o (ox.join oy) := fun Δ h =>
  (LocalOrigin.join_allows_refines (hx Δ h) (hy Δ h)).1

private theorem usable_join_comm_cv {Δ : Ctx} {ox oy : LocalOrigin}
    (hx : ox.Allows Δ) (hy : oy.Allows Δ) :
    UsableBy (ox.join oy) (oy.join ox) :=
  usable_join_pair_cv (usable_join_right_cv hx hy) usable_join_left_cv

private theorem proj_head_info_cv {W G Δ} {en : nbe.Engine} {v sx : nbe.V}
    {nx ix sp : U32} {av : CVal}
    (hinv : Inv W G Δ en)
    (hslot : (EngineRd en).slotVal v = some (.Neutral (.Proj nx ix sx) sp))
    (hr : ReadsVal (EngineRd en) v av) :
    ∃ (vsx : CVal) (args : List CVal),
      av = .neutral (.proj nx ix.val vsx) args ∧
      ReadsVal (EngineRd en) sx vsx ∧
      UsableBy (G.handles.val v) (G.handles.val sx) ∧
      (av.Below en.d.val → vsx.Below en.d.val) := by
  cases hr with
  | neutral hsv hhd hsp =>
    rw [hslot] at hsv; cases hsv
    cases hhd with
    | proj hsxR =>
      obtain ⟨vs, hvsH, _⟩ := SpineHandles.of_reads hsp
      obtain ⟨hno, _⟩ := hinv.neuOrigin v (.Proj nx ix sx) sp vs hslot hvsH
      refine ⟨_, _, rfl, hsxR, ?_, ?_⟩
      · intro Δ' hal'
        rw [hno] at hal'
        exact usable_join_left_cv Δ' hal'
      · intro hB
        cases hB with
        | neutral hhB _ => cases hhB with | proj h => exact h
  | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
    rw [hslot] at hsv; cases hsv

private theorem stuck_head_info_cv {W G Δ} {en : nbe.Engine} {v fx : nbe.V}
    {sp : U32} {av : CVal}
    (hinv : Inv W G Δ en)
    (hslot : (EngineRd en).slotVal v = some (.Neutral (.Stuck fx) sp))
    (hr : ReadsVal (EngineRd en) v av) :
    ∃ (vfx : CVal) (args : List CVal),
      av = .neutral (.stuck vfx) args ∧
      ReadsVal (EngineRd en) fx vfx ∧
      UsableBy (G.handles.val v) (G.handles.val fx) ∧
      (av.Below en.d.val → vfx.Below en.d.val) := by
  cases hr with
  | neutral hsv hhd hsp =>
    rw [hslot] at hsv; cases hsv
    cases hhd with
    | stuck hfxR =>
      obtain ⟨vs, hvsH, _⟩ := SpineHandles.of_reads hsp
      obtain ⟨hno, _⟩ := hinv.neuOrigin v (.Stuck fx) sp vs hslot hvsH
      refine ⟨_, _, rfl, hfxR, ?_, ?_⟩
      · intro Δ' hal'
        rw [hno] at hal'
        exact usable_join_left_cv Δ' hal'
      · intro hB
        cases hB with
        | neutral hhB _ => cases hhB with | stuck h => exact h
  | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
    rw [hslot] at hsv; cases hsv

private theorem cached_proj_receiver_spec {W G Δ} {en : nbe.Engine} {s w : nbe.V} {vs : CVal}
    (hinv : Inv W G Δ en) (hsR : ReadsVal (EngineRd en) s vs)
    (h : nbe.Engine.cached_proj_receiver en s = ok w) :
    ∃ vw, ReadsVal (EngineRd en) w vw ∧ ScopedBy vs.Below vw ∧
      UsableBy (G.handles.val s) (G.handles.val w) ∧
      Evidence W G.locals (G.handles.val s) (.whnf vs vw) := by
  have hRefl : w = s → ∃ vw, ReadsVal (EngineRd en) w vw ∧ ScopedBy vs.Below vw ∧
      UsableBy (G.handles.val s) (G.handles.val w) ∧
      Evidence W G.locals (G.handles.val s) (.whnf vs vw) := by
    intro hw; subst hw
    exact ⟨vs, hsR, fun _ hb => hb, fun _ ha => ha, fun _ _ _ => .whnfRefl⟩
  unfold nbe.Engine.cached_proj_receiver at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases v1 with
  | Neutral hd sp =>
    cases Result.ok_injective hb
    simp only [↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none => exact hRefl (Result.ok_injective h).symm
    | some w0 =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact hRefl (Result.ok_injective h).symm
      | true =>
        simp only [↓reduceIte] at h
        cases Result.ok_injective h
        have hslot := view_val_slot hvw hv1
        unfold Rd.slotVal EngineRd at hslot
        cases hget : en.s.vals.val[s.val]? with
        | none => rw [hget] at hslot; cases hslot
        | some sl =>
          rw [hget] at hslot
          exact hinv.lookupWhnf hget (Option.some.inj hslot) hsR ho
  | _ =>
    cases Result.ok_injective hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact hRefl (Result.ok_injective h).symm

theorem check_proj_opaque_spec {W G Δ} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result Unit nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.check_proj_opaque en v = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (∀ e, r = .Err e → FailureIn W G Δ en' e) := by
  unfold nbe.Engine.check_proj_opaque at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨v2, _, h⟩ := bind_eq_ok h
  cases v2 with
  | Neutral hd _ =>
    cases hd with
    | Proj _ _ _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨v4, _, h⟩ := bind_eq_ok h
      cases v4 with
      | Neutral hd1 _ =>
        cases hd1 with
        | Const c _ cls =>
          cases cls with
          | Opaque =>
            obtain ⟨⟨rD, en1⟩, hrD, h⟩ := bind_eq_ok h
            obtain ⟨hpD, _⟩ := hinv.of_decl hrD
            cases rD with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hpD, fun _ hc => by cases hc⟩
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hpD, fun _ _ => FailureIn.of_plain (engine_decl_err hrD)⟩
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨EnginePost.refl hinv, fun _ hc => by cases hc⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨EnginePost.refl hinv, fun _ hc => by cases hc⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨EnginePost.refl hinv, fun _ hc => by cases hc⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨EnginePost.refl hinv, fun _ hc => by cases hc⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun _ hc => by cases hc⟩

private theorem same_opaque_atom_loop_spec {W G Δ} {en : nbe.Engine} :
    ∀ {x y : nbe.V} {vx vy : CVal} {b : Bool} {en' : nbe.Engine},
      Inv W G Δ en → ReadsVal (EngineRd en) x vx → ReadsVal (EngineRd en) y vy →
      nbe.Engine.same_opaque_atom_loop en en.t en.env en.context en.s en.params en.locals
        en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_
        en.known en.config en.string_expansion_supported en.eager en.native en.wanted en.d
        en.depth en.depth_limit en.budget en.admission en.in_whnf en.first_trial_env
        en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys
        en.closures en.probe en.aborted en.failure x y = ok (b, en') →
      EnginePost W G Δ en en' G := by
  intro x y vx vy b en' hinv hxR hyR h
  have hEq :
      ({ en with
        t := en.t, env := en.env, context := en.context, s := en.s,
        params := en.params, locals := en.locals, local_binders := en.local_binders,
        local_infer := en.local_infer, local_eval := en.local_eval, local_values := en.local_values,
        scope := en.scope, unsafe_ := en.unsafe_, known := en.known, config := en.config,
        string_expansion_supported := en.string_expansion_supported, eager := en.eager,
        native := en.native, wanted := en.wanted, d := en.d, depth := en.depth,
        depth_limit := en.depth_limit, budget := en.budget, admission := en.admission,
        in_whnf := en.in_whnf, first_trial_env := en.first_trial_env, trial_evals := en.trial_evals,
        region_at := en.region_at, region := en.region, dropped_whnf_fps := en.dropped_whnf_fps,
        region_subst_keys := en.region_subst_keys, closures := en.closures, probe := en.probe,
        aborted := en.aborted, failure := en.failure } : nbe.Engine) = en := by cases en; rfl
  suffices hgen : ∀ (x y : nbe.V) {vx vy : CVal} {res : Bool × nbe.Engine},
      Inv W G Δ en → ReadsVal (EngineRd en) x vx → ReadsVal (EngineRd en) y vy →
      nbe.Engine.same_opaque_atom_loop en en.t en.env en.context en.s en.params en.locals
        en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_
        en.known en.config en.string_expansion_supported en.eager en.native en.wanted en.d
        en.depth en.depth_limit en.budget en.admission en.in_whnf en.first_trial_env
        en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys
        en.closures en.probe en.aborted en.failure x y = ok res →
      EnginePost W G Δ en res.2 G by
    exact hgen x y hinv hxR hyR h
  partial_induct nbe.Engine.same_opaque_atom_loop
  intro fn ih x y vx vy res hinv0 hxR0 hyR0 hcall
  dsimp only at hcall
  rw [hEq] at hcall
  obtain ⟨b5, _, hcall⟩ := bind_eq_ok hcall
  cases b5 with
  | true =>
    simp only [↓reduceIte] at hcall
    cases Result.ok_injective hcall
    exact EnginePost.refl hinv0
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨vw1, hvw1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨v6, hv6, hcall⟩ := bind_eq_ok hcall
    obtain ⟨vw2, hvw2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨v8, hv8, hcall⟩ := bind_eq_ok hcall
    cases v6 with
    | Neutral hdx _ =>
      cases v8 with
      | Neutral hdy _ =>
        cases hdx with
        | Proj nx ix sx =>
          cases hdy with
          | Proj ny iy sy =>
            dsimp only at hcall
            split at hcall
            · split at hcall
              · split at hcall
                · split at hcall
                  · obtain ⟨vsx, _, _, hsxR, _, _⟩ := proj_head_info_cv hinv0 (view_val_slot hvw1 hv6) hxR0
                    obtain ⟨vsy, _, _, hsyR, _, _⟩ := proj_head_info_cv hinv0 (view_val_slot hvw2 hv8) hyR0
                    exact ih sx sy hinv0 hsxR hsyR hcall
                  · rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
                · rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
              · rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
            · rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
          | _ => dsimp only at hcall; split at hcall <;> (rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0)
        | Const _ _ cx =>
          cases hdy with
          | Const _ _ cy =>
            cases cx with
            | Opaque =>
              cases cy with
              | Opaque =>
                dsimp only at hcall
                split at hcall
                · split at hcall
                  · exact (Inv.of_same_head hinv0 hxR0 hyR0 hcall).1
                  · rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
                · rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
              | _ => dsimp only at hcall; split at hcall <;> (try split at hcall) <;> (rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0)
            | _ => dsimp only at hcall; split at hcall <;> (try split at hcall) <;> (rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0)
          | _ => dsimp only at hcall; split at hcall <;> (rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0)
        | _ => dsimp only at hcall; rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
      | _ => dsimp only at hcall; rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0
    | _ => dsimp only at hcall; rw [hEq] at hcall; cases Result.ok_injective hcall; exact EnginePost.refl hinv0

theorem same_opaque_atom_spec {W G Δ} {en en' : nbe.Engine} {x y : nbe.V} {vx vy : CVal} {b : Bool}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x vx) (hyR : ReadsVal (EngineRd en) y vy)
    (h : nbe.Engine.same_opaque_atom en x y = ok (b, en')) :
    EnginePost W G Δ en en' G :=
  same_opaque_atom_loop_spec hinv hxR hyR h

private def ConvStepPost (W : World) (G : Ghost) (Δ : Ctx) (e2 : nbe.Engine) (x y : nbe.V)
    (ax ay : CVal) (r : core.result.Result nbe.Step nbe.Fail) (G2 : Ghost) : Prop :=
  match r with
  | .Err f => FailureIn W G2 Δ e2 f
  | .Ok (.Done b) =>
    b = true → ConversionEvidence W G2.locals ((G.handles.val x).join (G.handles.val y)) ax ay
  | .Ok (.Next a b) | .Ok (.Unfolded a b) =>
    ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
      va.Below e2.d.val ∧ vb.Below e2.d.val ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val a) ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val b) ∧
      ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
        ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
        (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
        (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))

private theorem conv_step_post_mono {W G G1 G2 Δ} {en e1 e2 : nbe.Engine} {x y : nbe.V}
    {ax ay : CVal} {r : core.result.Result nbe.Step nbe.Fail}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (hp1 : EnginePost W G Δ en e1 G1)
    (hp2 : EnginePost W G1 Δ e1 e2 G2)
    (hpost : ConvStepPost W G1 Δ e2 x y ax ay r G2) :
    ∃ G', EnginePost W G Δ en e2 G' ∧ ConvStepPost W G Δ e2 x y ax ay r G' := by
  have hGx : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
  have hGy : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
  refine ⟨G2, hp1.trans hp2, ?_⟩
  unfold ConvStepPost at hpost ⊢
  cases r with
  | Err _ => assumption
  | Ok st =>
    cases st with
    | Done b => dsimp only at hpost ⊢; rw [hGx, hGy] at hpost; exact hpost
    | Next a b => dsimp only at hpost ⊢; rw [hGx, hGy] at hpost; exact hpost
    | Unfolded a b => dsimp only at hpost ⊢; rw [hGx, hGy] at hpost; exact hpost

private theorem step_back_l {W} {G : Ghost} {x : nbe.V} {oY : LocalOrigin} {ax ax' ay : CVal}
    (hstep : Evidence W G.locals (G.handles.val x) (.step ax ax'))
    {Δ' : Ctx} (hext : LocalsExtends (G.locals Δ'.context) Δ'.locals)
    (hal : ((G.handles.val x).join oY).Allows Δ')
    (hconv : Derives W Δ' (.conv ax' ay) ∨ Derives W Δ' (.conv ay ax')) :
    Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax) := by
  have hxA' : (G.handles.val x).Allows Δ' := usable_join_left_cv Δ' hal
  have hs0 : Derives W { Δ' with locals := G.locals Δ'.context } (.step ax ax') :=
    hstep { Δ' with locals := G.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hxA')
  have hs' : Derives W Δ' (.step ax ax') := hs0.mono_locals (L' := Δ'.locals) hext
  rcases hconv with hc | hc
  · exact .inl (.convStepL (dir := true) hs' (fun _ => hc) (fun h => by cases h))
  · exact .inl (.convStepL (dir := false) hs' (fun h => by cases h) (fun _ => hc))

private theorem step_back_r {W} {G : Ghost} {Δ : Ctx} {y : nbe.V} {oX : LocalOrigin} {ax ay ay' : CVal}
    (hoxA : oX.Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hstep : Evidence W G.locals (G.handles.val y) (.step ay ay'))
    {Δ' : Ctx} (hext : LocalsExtends (G.locals Δ'.context) Δ'.locals)
    (hal : (oX.join (G.handles.val y)).Allows Δ')
    (hconv : Derives W Δ' (.conv ax ay') ∨ Derives W Δ' (.conv ay' ax)) :
    Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax) := by
  have hyA' : (G.handles.val y).Allows Δ' := usable_join_right_cv hoxA hyA Δ' hal
  have hs0 : Derives W { Δ' with locals := G.locals Δ'.context } (.step ay ay') :=
    hstep { Δ' with locals := G.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hyA')
  have hs' : Derives W Δ' (.step ay ay') := hs0.mono_locals (L' := Δ'.locals) hext
  rcases hconv with hc | hc
  · exact .inl (.convStepR (dir := true) hs' (fun _ => hc) (fun h => by cases h))
  · exact .inl (.convStepR (dir := false) hs' (fun h => by cases h) (fun _ => hc))

private theorem unwrap_or_opt_spec {α : Type} (o : Option α) (d : α) :
    core.option.Option.unwrap_or o d = match o with | some v => v | none => d := by
  cases o <;> rfl

private theorem vec_index_usize_of_get_cv {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have hget : v[i.val]? = some x := by simpa [alloc.vec.Vec.getElem?_Nat_eq] using h
  rw [hget]

/-- The String-to-bytes model is injective. -/
private theorem strOfString_inj_cv {a b : String} {x : Str}
    (ha : StdModel.strOfString a = ok x) (hb : StdModel.strOfString b = ok x) : a = b := by
  unfold StdModel.strOfString at ha hb
  dsimp only at ha hb
  split at ha
  · split at hb
    · have hx := (Result.ok_injective ha).trans (Result.ok_injective hb).symm
      have hv := congrArg (fun s : Str => s.val.map UScalar.val) hx
      have e1 : ∀ (f : UInt8 → U8), (∀ y, (f y).val = y.toNat) → ∀ l : List UInt8,
          (l.map f).map UScalar.val = l.map UInt8.toNat := by
        intro f hf l; rw [List.map_map]; exact List.map_congr_left (fun y _ => hf y)
      simp only [Slice.from_val] at hv
      rw [e1 _ (fun _ => rfl), e1 _ (fun _ => rfl)] at hv
      have hl : a.toByteArray.toList = b.toByteArray.toList := by
        have hinj : Function.Injective UInt8.toNat := fun b1 b2 h => by
          rw [← @UInt8.ofNat_toNat b1, ← @UInt8.ofNat_toNat b2, h]
        exact (List.map_injective_iff.mpr hinj) hv
      have hda := Leap.Refinement.Terms.byteArray_toList_eq_data_toList a.toByteArray
      have hdb := Leap.Refinement.Terms.byteArray_toList_eq_data_toList b.toByteArray
      exact String.toByteArray_inj.mp (ByteArray.ext (Array.ext' (hda.symm.trans (hl.trans hdb))))
    · simp at hb
  · simp at ha

/-- The literal bytes a view reads for a string node are the bytes of the world's string. -/
private theorem str_literal_world_cv {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {sa : alloc.sync.Arc String} {s1 : Str}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hsa : W.node e = some (.Str sa)) (h : nbe.View.str_literal vw e = ok s1) :
    StdModel.strOfString sa = ok s1 := by
  have h0 := h
  unfold nbe.View.str_literal at h0
  obtain ⟨st, -, h0⟩ := bind_eq_ok h0
  obtain ⟨pn, hpn, -⟩ := bind_eq_ok h0
  obtain ⟨n, hWn, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ := hinv.world.packed vw e pn hvw hpn
  rw [hsa] at hWn
  cases hWn
  cases hk : pn.kind with
  | Str =>
    obtain ⟨s, hs, hlit⟩ := hStr hk
    cases hs
    exact hlit s1 h
  | Bound => cases hB hk
  | Free => cases hF hk
  | «Sort» => cases hS hk
  | Const => obtain ⟨us, hus, -⟩ := hC hk; cases hus
  | App => cases hA hk
  | Lam => cases hL hk
  | Pi => cases hP hk
  | Let => obtain ⟨v, b, hv, -⟩ := hLet hk; cases hv
  | Proj => obtain ⟨tn, idx, hv, -⟩ := hPr hk; cases hv
  | Nat => obtain ⟨bv, hv, -⟩ := hN hk; cases hv

private theorem has_nat_predecessor_mono_cv {W G G1 Δ} {en e1 : nbe.Engine} {vw : nbe.View} {v : nbe.V}
    (hp : EnginePost W G Δ en e1 G1)
    (hvw : nbe.Engine.view en = ok vw)
    (hhas : nbe.View.has_nat_predecessor vw v = ok true) :
    ∃ vw1, nbe.Engine.view e1 = ok vw1 ∧ nbe.View.has_nat_predecessor vw1 v = ok true := by
  let vw1 : nbe.View :=
    { t := e1.t, s := e1.s, packed := e1.packed, extra := e1.extra,
      decl_meta := e1.decl_meta, env := e1.env, known := e1.known }
  have hvw1 : nbe.Engine.view e1 = ok vw1 := rfl
  refine ⟨vw1, hvw1, ?_⟩
  unfold nbe.View.has_nat_predecessor at hhas ⊢
  obtain ⟨v1, hv1, hhas⟩ := bind_eq_ok hhas
  have hslot0 := view_val_slot hvw hv1
  have hslot1 : (EngineRd e1).slotVal v = some v1 := hp.ext.vals v v1 hslot0
  have hv1' : nbe.View.val vw1 v = ok v1 := by
    unfold nbe.View.val
    obtain ⟨slot, hget, hvalEq⟩ : ∃ slot, e1.s.vals.val[v.val]? = some slot ∧ slot.val = v1 := by
      unfold Rd.slotVal EngineRd at hslot1
      cases hg : e1.s.vals.val[v.val]? with
      | none => rw [hg] at hslot1; cases hslot1
      | some sl => rw [hg] at hslot1; exact ⟨sl, rfl, Option.some.inj hslot1⟩
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Slot) e1.s.vals
        (UScalar.cast .Usize v) = ok slot := by
      apply vec_index_usize_of_get_cv
      rw [usize_cast_u32_val_cv]; exact hget
    simp only [lift, bind_ok]
    rw [hidx, bind_ok, hvalEq]
  rw [hv1', bind_ok]
  have hknEq : vw1.known = vw.known := by
    have h0 := view_spec hvw
    change e1.known = vw.known
    rw [h0.2.2.2.2.2.2, hp.sameKnown]
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c lvls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨b, hb, hhas⟩ := bind_eq_ok hhas
        dsimp only
        rw [hknEq, hb, bind_ok]
        cases b with
        | false => simp at hhas
        | true =>
          simp only [↓reduceIte] at hhas ⊢
          obtain ⟨slen, hslen, hhas⟩ := bind_eq_ok hhas
          have hslen1 : nbe.View.spine_len vw1 sp = ok slen := by
            unfold nbe.View.spine_len at hslen ⊢
            obtain ⟨isp, hisp, hslen⟩ := bind_eq_ok hslen
            obtain ⟨spRec, hspIdx, hslen⟩ := bind_eq_ok hslen
            cases Result.ok_injective hslen
            have hget0 : en.s.spines.val[isp.val]? = some spRec := by
              have h0 := view_spec hvw
              have hgetVw := vec_index_usize_cv hspIdx
              rw [h0.2.1] at hgetVw; exact hgetVw
            have hget1 : e1.s.spines.val[isp.val]? = some spRec := hp.ext.spines _ _ hget0
            rw [hisp, bind_ok, vec_index_usize_of_get_cv hget1, bind_ok]
          rw [hslen1, bind_ok]; exact hhas
      | _ => simp at hhas
    | _ => simp at hhas
  | Nat i =>
    obtain ⟨i1, hi1, hhas⟩ := bind_eq_ok hhas
    obtain ⟨a, haIdx, hhas⟩ := bind_eq_ok hhas
    have hget0 : en.s.nats.val[i1.val]? = some a := by
      have h0 := view_spec hvw
      have hgetVw := vec_index_usize_cv haIdx
      rw [h0.2.1] at hgetVw; exact hgetVw
    have hget1 : e1.s.nats.val[i1.val]? = some a := hp.ext.nats _ _ hget0
    dsimp only
    rw [hi1, bind_ok, vec_index_usize_of_get_cv hget1, bind_ok]
    exact hhas
  | _ => simp at hhas

private theorem conv_whnf_lift_l {W Δ' a a' b}
    (hw : Derives W Δ' (.whnf a a'))
    (hc : Derives W Δ' (.conv a' b) ∨ Derives W Δ' (.conv b a')) :
    Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a) := by
  rcases hc with h | h
  · exact .inl (.convWhnfL (dir := true) hw (fun _ => h) (fun hf => by cases hf))
  · exact .inl (.convWhnfL (dir := false) hw (fun hf => by cases hf) (fun _ => h))

private theorem conv_whnf_lift_r {W Δ' a b b'}
    (hw : Derives W Δ' (.whnf b b'))
    (hc : Derives W Δ' (.conv a b') ∨ Derives W Δ' (.conv b' a)) :
    Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a) := by
  rcases hc with h | h
  · exact .inl (.convWhnfR (dir := true) hw (fun _ => h) (fun hf => by cases hf))
  · exact .inl (.convWhnfR (dir := false) hw (fun hf => by cases hf) (fun _ => h))

/-! ### 0. `infer_for_conv` -/

theorem infer_for_conv_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    InferForConvSpec W (Proof.Core.infer_for_conv (Proof.Core.body fs)) := by
  unfold InferForConvSpec
  intro G Δ en en' x ax r hinv hxR haxB hxA h
  rw [Proof.Core.infer_for_conv.eq_body] at h
  core_opaque dsimp only [Proof.Core.infer_for_conv.body] at h
  obtain ⟨⟨r0, e1⟩, hvt, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hvtP⟩ := ih.value_type hinv hxR haxB hxA hvt
  cases r0 with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hvtP⟩

/-! ### 1. `conv_cold` -/

private noncomputable def convColdTail (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result ((core.result.Result nbe.Step nbe.Fail) × nbe.Engine) := do
  let (r, self1) ← Proof.Core.proof_irrelevant fs self x y
  match r with
  | core.result.Result.Ok val =>
    match val with
    | none =>
      let v ← self1.view
      let v1 ← v.val x
      let v2 ← self1.view
      let v3 ← v2.val y
      let s : nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine) ←
        match v1 with
        | nbe.Val.Neutral _ _ =>
          match v3 with
          | nbe.Val.Lam _ _ _ =>
            let (r1, self2) ← Proof.Core.conv_eta fs self1 y x
            match r1 with
            | core.result.Result.Ok val1 =>
              if val1 = true then
                Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true), self2))
              else
                let (r2, self3) ← Proof.Core.conv_structure_eta fs self2 y x
                let r3 ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r2 ()
                Result.ok (Sum.inr (r3, self3))
            | core.result.Result.Err e1 =>
              Result.ok (Sum.inr (core.result.Result.Err e1, self2))
          | nbe.Val.Nat _ =>
            let (r1, self2) ← nbe.Engine.nat_constructor self1 y
            match r1 with
            | core.result.Result.Ok val1 =>
              Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Next x val1), self2))
            | core.result.Result.Err e1 =>
              Result.ok (Sum.inr (core.result.Result.Err e1, self2))
          | nbe.Val.Str _ =>
            let (r1, self2) ← Proof.Core.string_constructor fs self1 y
            match r1 with
            | core.result.Result.Ok val1 =>
              match val1 with
              | none => Result.ok (Sum.inl self2)
              | some c =>
                let (r2, self3) ← Proof.Core.whnf fs self2 c
                match r2 with
                | core.result.Result.Ok val2 =>
                  Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Next x val2), self3))
                | core.result.Result.Err e1 =>
                  Result.ok (Sum.inr (core.result.Result.Err e1, self3))
            | core.result.Result.Err e1 =>
              Result.ok (Sum.inr (core.result.Result.Err e1, self2))
          | _ => Result.ok (Sum.inl self1)
        | nbe.Val.Lam _ _ _ =>
          match v3 with
          | nbe.Val.Neutral _ _ =>
            let (r1, self2) ← Proof.Core.conv_eta fs self1 x y
            match r1 with
            | core.result.Result.Ok val1 =>
              if val1 = true then
                Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true), self2))
              else
                let (r2, self3) ← Proof.Core.conv_structure_eta fs self2 x y
                let r3 ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r2 ()
                Result.ok (Sum.inr (r3, self3))
            | core.result.Result.Err e1 =>
              Result.ok (Sum.inr (core.result.Result.Err e1, self2))
          | nbe.Val.Lam _ _ _ =>
            let (r1, self2) ← Proof.Core.conv_lambdas fs self1 x y
            let r2 ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r1 ()
            Result.ok (Sum.inr (r2, self2))
          | _ => Result.ok (Sum.inl self1)
        | nbe.Val.Nat _ =>
          match v3 with
          | nbe.Val.Neutral _ _ =>
            let (r1, self2) ← nbe.Engine.nat_constructor self1 x
            match r1 with
            | core.result.Result.Ok val1 =>
              Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Next val1 y), self2))
            | core.result.Result.Err e1 =>
              Result.ok (Sum.inr (core.result.Result.Err e1, self2))
          | _ => Result.ok (Sum.inl self1)
        | nbe.Val.Str _ =>
          match v3 with
          | nbe.Val.Neutral _ _ =>
            let (r1, self2) ← Proof.Core.string_constructor fs self1 x
            match r1 with
            | core.result.Result.Ok val1 =>
              match val1 with
              | none => Result.ok (Sum.inl self2)
              | some c =>
                let (r2, self3) ← Proof.Core.whnf fs self2 c
                match r2 with
                | core.result.Result.Ok val2 =>
                  Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Next val2 y), self3))
                | core.result.Result.Err e1 =>
                  Result.ok (Sum.inr (core.result.Result.Err e1, self3))
            | core.result.Result.Err e1 =>
              Result.ok (Sum.inr (core.result.Result.Err e1, self2))
          | _ => Result.ok (Sum.inl self1)
        | _ => Result.ok (Sum.inl self1)
      match s with
      | Sum.inl self2 =>
        let (r1, self3) ← Proof.Core.conv_structure_eta fs self2 x y
        match r1 with
        | core.result.Result.Ok val1 =>
          if val1 = true then
            Result.ok (core.result.Result.Ok (nbe.Step.Done true), self3)
          else
            let (r2, self4) ← Proof.Core.conv_structure_eta fs self3 y x
            match r2 with
            | core.result.Result.Ok val2 =>
              if val2 = true then
                Result.ok (core.result.Result.Ok (nbe.Step.Done true), self4)
              else
                let (r3, self5) ← Proof.Core.conv_unit fs self4 x y
                let r4 ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r3 ()
                Result.ok (r4, self5)
            | core.result.Result.Err e1 =>
              Result.ok (core.result.Result.Err e1, self4)
        | core.result.Result.Err e1 =>
          Result.ok (core.result.Result.Err e1, self3)
      | Sum.inr p => Result.ok p
    | some r1 => Result.ok (core.result.Result.Ok (nbe.Step.Done r1), self1)
  | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, self1)

private theorem convColdTail_spec {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G Δ en en' x y ax ay r}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (h : convColdTail fs en x y = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  unfold convColdTail at h
  obtain ⟨⟨r0, e1⟩, hpi, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hpiPost⟩ := ih.proof_irrelevant hinv hxR hyR haxB hayB hxA hyA hpi
  cases r0 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok opt =>
    cases opt with
    | some bPi =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, fun hb => hpiPost (by rw [hb])⟩
    | none =>
      have hxR1 : ReadsVal (EngineRd e1) x ax := hxR.mono hp1.ext
      have hyR1 : ReadsVal (EngineRd e1) y ay := hyR.mono hp1.ext
      have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
      have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      simp only [hvw1, bind_ok] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hslotX := view_val_slot hvw1 hv1
      have hslotY := view_val_slot hvw1 hv2
      -- Prove the unified specification for `s : Sum Engine (Result Step Failure × Engine)`
      have hsSpec :
          (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G1 Δ e1 e2 G2) ∧
          (∀ r' e2, s = .inr (r', e2) →
            ∃ G2, EnginePost W G1 Δ e1 e2 G2 ∧
              ConvStepPost W G1 Δ e2 x y ax ay r' G2) := by
        -- Helper for neutral-lam / lam-neutral / lam-lam / neutral-nat / nat-neutral / neutral-str / str-neutral
        have hInlRefl : ∀ {P : core.result.Result nbe.Step nbe.Fail → nbe.Engine → Prop},
            ok (Sum.inl e1) = ok s →
            (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G1 Δ e1 e2 G2) ∧
            (∀ r' e2, s = .inr (r', e2) → P r' e2) := fun hhs => by
          cases Result.ok_injective hhs
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1, EnginePost.refl hp1.inv⟩), (fun _ _ hc => by cases hc)⟩
        cases v1 with
        | Neutral hx1 spx1 =>
          cases v2 with
          | Lam d2 env2 body2 =>
            obtain ⟨ch1, args1, rfl⟩ := hxR1.neutral_shape hslotX
            obtain ⟨σ2, rfl⟩ := hyR1.lam_shape hslotY
            obtain ⟨⟨r1, e2⟩, heta, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hetaPost⟩ := ih.conv_eta hp1.inv hyR1 hxR1
              (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ haxB)
              (hG1y.symm ▸ hyA) (hG1x.symm ▸ hxA) heta
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
              cases hc
              exact ⟨G2, hp2, hetaPost⟩
            | Ok b1 =>
              cases b1 with
              | true =>
                cases Result.ok_injective hs
                refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                cases hc
                exact ⟨G2, hp2, fun _ =>
                  conv_evidence_comm (hG1y.symm ▸ hyA) (hG1x.symm ▸ hxA) (hetaPost rfl)⟩
              | false =>
                obtain ⟨⟨r3, e3⟩, hse, hs⟩ := bind_eq_ok hs
                obtain ⟨r4, hmap, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                have hG2x : G2.handles.val x = G1.handles.val x := hp2.ghost.valOrigin hxR1
                have hG2y : G2.handles.val y = G1.handles.val y := hp2.ghost.valOrigin hyR1
                obtain ⟨G3, hp3, hsePost⟩ := ih.conv_structure_eta hp2.inv (hyR1.mono hp2.ext) (hxR1.mono hp2.ext)
                  (by rw [hp2.sameD, hp1.sameD]; exact hayB) (by rw [hp2.sameD, hp1.sameD]; exact haxB)
                  (by rw [hG2y, hG1y]; exact hyA) (by rw [hG2x, hG1x]; exact hxA) hse
                have hmapS := result_map_done_spec hmap
                refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                cases hc
                refine ⟨G3, hp2.trans hp3, ?_⟩
                rw [hG2x, hG2y] at hsePost
                cases r3 with
                | Err _ => rw [hmapS]; exact hsePost
                | Ok b3 =>
                  rw [hmapS]; intro hb3
                  exact conv_evidence_comm (hG1y.symm ▸ hyA) (hG1x.symm ▸ hxA) (hsePost hb3)
          | Nat _ =>
            obtain ⟨ch1, args1, rfl⟩ := hxR1.neutral_shape hslotX
            obtain ⟨k, rfl, -⟩ := hyR1.nat_shape hslotY
            obtain ⟨⟨r1, e2⟩, hnc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hncPost⟩ := Inv.of_nat_constructor hp1.inv hyR1 hnc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
            | Ok val1 =>
              cases Result.ok_injective hs
              obtain ⟨vc, hvcR, hvcCl, hG2v, hncW⟩ := hncPost
              refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
              cases hc
              have hG2x : G2.handles.val x = G1.handles.val x := hp2.ghost.valOrigin hxR1
              refine ⟨G2, hp2, .neutral ch1 args1, vc, hxR1.mono hp2.ext, hvcR,
                hp2.sameD.symm ▸ hp1.sameD.symm ▸ haxB, hvcCl _, ?_, ?_, ?_⟩
              · rw [hG2x]; exact usable_join_left_cv
              · rw [hG2v]; exact fun _ _ => trivial
              · intro Δ' _ _ hconv
                rcases hconv with h1 | h1
                · exact .inl (.convNatR hncW h1)
                · exact .inr (.convNatL hncW h1)
          | Str eStr =>
            obtain ⟨ch1, args1, rfl⟩ := hxR1.neutral_shape hslotX
            have hayEq := hyR1.str_shape hslotY
            subst hayEq
            obtain ⟨⟨r1, e2⟩, hsc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hscPost⟩ := ih.string_constructor hp1.inv hyR1 hsc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
            | Ok optC =>
              cases optC with
              | none =>
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
              | some cV =>
                obtain ⟨vc, hvcR, hvcCl, hG2c, hscEv⟩ := hscPost
                obtain ⟨⟨r2, e3⟩, hwh, hs⟩ := bind_eq_ok hs
                obtain ⟨G3, hp3, hwhPost⟩ := ih.whnf hp2.inv hvcR (hvcCl _)
                  (by rw [hG2c]; trivial) hwh
                have hp23 := hp2.trans hp3
                cases r2 with
                | Err _ =>
                  cases Result.ok_injective hs
                  exact ⟨(fun _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G3, hp23, (by assumption)⟩)⟩
                | Ok val2 =>
                  cases Result.ok_injective hs
                  obtain ⟨vc', hvc'R, hvc'Sc, hvc'Us, hwhEv⟩ := hwhPost
                  rw [hG2c] at hvc'Us hwhEv
                  have hG3x : G3.handles.val x = G1.handles.val x := hp23.ghost.valOrigin hxR1
                  refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                  cases hc
                  refine ⟨G3, hp23, .neutral ch1 args1, vc', hxR1.mono hp23.ext, hvc'R,
                    hp23.sameD.symm ▸ hp1.sameD.symm ▸ haxB, hvc'Sc _ (hvcCl _), ?_, ?_, ?_⟩
                  · rw [hG3x]; exact usable_join_left_cv
                  · exact fun Δ' _ => hvc'Us Δ' trivial
                  · intro Δ' hext _ hconv
                    have hsc0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.strCtor (.str eStr) vc) :=
                      (Evidence.mono_locals hp3.ghost.locals hscEv) { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hwh0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.whnf vc vc') :=
                      hwhEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hsc' := hsc0.mono_locals (L' := Δ'.locals) hext
                    have hwh' := hwh0.mono_locals (L' := Δ'.locals) hext
                    rcases hconv with h1 | h1
                    · exact .inl (.convStrR hsc' hwh' h1)
                    · exact .inr (.convStrL hsc' hwh' h1)
          | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Unused => exact hInlRefl hs
        | Lam d1 env1 body1 =>
          obtain ⟨σ1, rfl⟩ := hxR1.lam_shape hslotX
          cases v2 with
          | Neutral _ _ =>
            obtain ⟨ch2, args2, rfl⟩ := hyR1.neutral_shape hslotY
            obtain ⟨⟨r1, e2⟩, heta, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hetaPost⟩ := ih.conv_eta hp1.inv hxR1 hyR1
              (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
              (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) heta
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
              cases hc
              exact ⟨G2, hp2, hetaPost⟩
            | Ok b1 =>
              cases b1 with
              | true =>
                cases Result.ok_injective hs
                refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                cases hc
                exact ⟨G2, hp2, fun _ => hetaPost rfl⟩
              | false =>
                obtain ⟨⟨r3, e3⟩, hse, hs⟩ := bind_eq_ok hs
                obtain ⟨r4, hmap, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                have hG2x : G2.handles.val x = G1.handles.val x := hp2.ghost.valOrigin hxR1
                have hG2y : G2.handles.val y = G1.handles.val y := hp2.ghost.valOrigin hyR1
                obtain ⟨G3, hp3, hsePost⟩ := ih.conv_structure_eta hp2.inv (hxR1.mono hp2.ext) (hyR1.mono hp2.ext)
                  (by rw [hp2.sameD, hp1.sameD]; exact haxB) (by rw [hp2.sameD, hp1.sameD]; exact hayB)
                  (by rw [hG2x, hG1x]; exact hxA) (by rw [hG2y, hG1y]; exact hyA) hse
                have hmapS := result_map_done_spec hmap
                refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                cases hc
                refine ⟨G3, hp2.trans hp3, ?_⟩
                rw [hG2x, hG2y] at hsePost
                cases r3 with
                | Err _ => rw [hmapS]; exact hsePost
                | Ok b3 => rw [hmapS]; exact hsePost
          | Lam d2 env2 body2 =>
            obtain ⟨σ2, rfl⟩ := hyR1.lam_shape hslotY
            obtain ⟨⟨r1, e2⟩, hlam, hs⟩ := bind_eq_ok hs
            obtain ⟨r2, hmap, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            obtain ⟨G2, hp2, hlamPost⟩ := ih.conv_lambdas hp1.inv hxR1 hyR1 trivial trivial
              (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
              (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) hlam
            have hmapS := result_map_done_spec hmap
            refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
            cases hc
            refine ⟨G2, hp2, ?_⟩
            cases r1 with
            | Err _ => rw [hmapS]; exact hlamPost
            | Ok b1 => rw [hmapS]; exact hlamPost
          | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact hInlRefl hs
        | Nat _ =>
          cases v2 with
          | Neutral _ _ =>
            obtain ⟨k, rfl, -⟩ := hxR1.nat_shape hslotX
            obtain ⟨ch2, args2, rfl⟩ := hyR1.neutral_shape hslotY
            obtain ⟨⟨r1, e2⟩, hnc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hncPost⟩ := Inv.of_nat_constructor hp1.inv hxR1 hnc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
            | Ok val1 =>
              cases Result.ok_injective hs
              obtain ⟨vc, hvcR, hvcCl, hG2v, hncW⟩ := hncPost
              have hG2y : G2.handles.val y = G1.handles.val y := hp2.ghost.valOrigin hyR1
              refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
              cases hc
              refine ⟨G2, hp2, vc, .neutral ch2 args2, hvcR, hyR1.mono hp2.ext,
                hvcCl _, hp2.sameD.symm ▸ hp1.sameD.symm ▸ hayB, ?_, ?_, ?_⟩
              · rw [hG2v]; exact fun _ _ => trivial
              · rw [hG2y]; exact usable_join_right_cv (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA)
              · intro Δ' _ _ hconv
                rcases hconv with h1 | h1
                · exact .inl (.convNatL hncW h1)
                · exact .inr (.convNatR hncW h1)
          | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact hInlRefl hs
        | Str eStr =>
          cases v2 with
          | Neutral _ _ =>
            have haxEq := hxR1.str_shape hslotX
            subst haxEq
            obtain ⟨ch2, args2, rfl⟩ := hyR1.neutral_shape hslotY
            obtain ⟨⟨r1, e2⟩, hsc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hscPost⟩ := ih.string_constructor hp1.inv hxR1 hsc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
            | Ok optC =>
              cases optC with
              | none =>
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
              | some cV =>
                obtain ⟨vc, hvcR, hvcCl, hG2c, hscEv⟩ := hscPost
                obtain ⟨⟨r2, e3⟩, hwh, hs⟩ := bind_eq_ok hs
                obtain ⟨G3, hp3, hwhPost⟩ := ih.whnf hp2.inv hvcR (hvcCl _)
                  (by rw [hG2c]; trivial) hwh
                have hp23 := hp2.trans hp3
                cases r2 with
                | Err _ =>
                  cases Result.ok_injective hs
                  exact ⟨(fun _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G3, hp23, (by assumption)⟩)⟩
                | Ok val2 =>
                  cases Result.ok_injective hs
                  obtain ⟨vc', hvc'R, hvc'Sc, hvc'Us, hwhEv⟩ := hwhPost
                  rw [hG2c] at hvc'Us hwhEv
                  have hG3y : G3.handles.val y = G1.handles.val y := hp23.ghost.valOrigin hyR1
                  refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                  cases hc
                  refine ⟨G3, hp23, vc', .neutral ch2 args2, hvc'R, hyR1.mono hp23.ext,
                    hvc'Sc _ (hvcCl _), hp23.sameD.symm ▸ hp1.sameD.symm ▸ hayB, ?_, ?_, ?_⟩
                  · exact fun Δ' _ => hvc'Us Δ' trivial
                  · rw [hG3y]; exact usable_join_right_cv (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA)
                  · intro Δ' hext _ hconv
                    have hsc0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.strCtor (.str eStr) vc) :=
                      (Evidence.mono_locals hp3.ghost.locals hscEv) { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hwh0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.whnf vc vc') :=
                      hwhEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hsc' := hsc0.mono_locals (L' := Δ'.locals) hext
                    have hwh' := hwh0.mono_locals (L' := Δ'.locals) hext
                    rcases hconv with h1 | h1
                    · exact .inl (.convStrL hsc' hwh' h1)
                    · exact .inr (.convStrR hsc' hwh' h1)
          | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact hInlRefl hs
        | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Unused => exact hInlRefl hs
      cases s with
      | inr p =>
        rcases p with ⟨r', e2⟩
        obtain ⟨G2, hp2, hpost⟩ := hsSpec.2 r' e2 rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact conv_step_post_mono hxR hyR hp1 hp2 hpost
      | inl e2 =>
        obtain ⟨G2, hp2⟩ := hsSpec.1 e2 rfl
        have hp12 := hp1.trans hp2
        have hxR2 : ReadsVal (EngineRd e2) x ax := hxR.mono hp12.ext
        have hyR2 : ReadsVal (EngineRd e2) y ay := hyR.mono hp12.ext
        have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
        have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
        obtain ⟨⟨r1, e3⟩, hse1, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hse1Post⟩ := ih.conv_structure_eta hp2.inv hxR2 hyR2
          (hp12.sameD.symm ▸ haxB) (hp12.sameD.symm ▸ hayB)
          (hG2x.symm ▸ hxA) (hG2y.symm ▸ hyA) hse1
        have hp13 := hp12.trans hp3
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by assumption)⟩
        | Ok b1 =>
          cases b1 with
          | true =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hev := hse1Post rfl
            rw [hG2x, hG2y] at hev
            exact ⟨G3, hp13, fun _ => hev⟩
          | false =>
            have hxR3 : ReadsVal (EngineRd e3) x ax := hxR.mono hp13.ext
            have hyR3 : ReadsVal (EngineRd e3) y ay := hyR.mono hp13.ext
            have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
            have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
            obtain ⟨⟨r2, e4⟩, hse2, h⟩ := bind_eq_ok h
            obtain ⟨G4, hp4, hse2Post⟩ := ih.conv_structure_eta hp3.inv hyR3 hxR3
              (hp13.sameD.symm ▸ hayB) (hp13.sameD.symm ▸ haxB)
              (hG3y.symm ▸ hyA) (hG3x.symm ▸ hxA) hse2
            have hp14 := hp13.trans hp4
            cases r2 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G4, hp14, (by assumption)⟩
            | Ok b2 =>
              cases b2 with
              | true =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hev := hse2Post rfl
                rw [hG3x, hG3y] at hev
                exact ⟨G4, hp14, fun _ => conv_evidence_comm hyA hxA hev⟩
              | false =>
                have hxR4 : ReadsVal (EngineRd e4) x ax := hxR.mono hp14.ext
                have hyR4 : ReadsVal (EngineRd e4) y ay := hyR.mono hp14.ext
                have hG4x : G4.handles.val x = G.handles.val x := hp14.ghost.valOrigin hxR
                have hG4y : G4.handles.val y = G.handles.val y := hp14.ghost.valOrigin hyR
                obtain ⟨⟨r3, e5⟩, hcu, h⟩ := bind_eq_ok h
                obtain ⟨r4, hmap, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨G5, hp5, hcuPost⟩ := ih.conv_unit hp4.inv hxR4 hyR4
                  (hp14.sameD.symm ▸ haxB) (hp14.sameD.symm ▸ hayB)
                  (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hcu
                have hmapS := result_map_done_spec hmap
                refine ⟨G5, hp14.trans hp5, ?_⟩
                cases r3 with
                | Err e =>
                  have hr4 : r4 = .Err e := hmapS
                  subst hr4
                  assumption
                | Ok b3 =>
                  rw [hmapS]; intro hb3
                  have hev := hcuPost hb3
                  rw [hG4x, hG4y] at hev
                  exact hev

theorem conv_cold_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStepSpec W (Proof.Core.conv_cold (Proof.Core.body fs)) := by
  unfold ConvStepSpec
  intro G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_cold.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_cold.body] at h
  -- Stage A: `check_proj_opaque` on `x`
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨bX, _, h⟩ := bind_eq_ok h
  obtain ⟨sX, hsX, h⟩ := bind_eq_ok h
  have hsXSpec :
      (∀ e1, sX = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
      (∀ r' e1, sX = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧ ConvStepPost W G Δ e1 x y ax ay r' G1) := by
    cases bX with
    | false =>
      cases Result.ok_injective hsX
      exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨⟨rX, e1⟩, hcpo, hsX⟩ := bind_eq_ok hsX
      obtain ⟨hpX, hfailX⟩ := check_proj_opaque_spec hinv hcpo
      cases rX with
      | Ok _ =>
        cases Result.ok_injective hsX
        exact ⟨(fun _ hc => by cases hc; exact ⟨G, hpX⟩), (fun _ _ hc => by cases hc)⟩
      | Err e =>
        cases Result.ok_injective hsX
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G, hpX, hfailX e rfl⟩)⟩
  cases sX with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hsXSpec.2 r' e1 rfl
  | inl e1x =>
    obtain ⟨G1x, hp1x⟩ := hsXSpec.1 e1x rfl
    -- Stage B: `check_proj_opaque` on `y`
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨bY, _, h⟩ := bind_eq_ok h
    obtain ⟨sY, hsY, h⟩ := bind_eq_ok h
    have hsYSpec :
        (∀ e1, sY = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
        (∀ r' e1, sY = .inr (r', e1) →
          ∃ G1, EnginePost W G Δ en e1 G1 ∧ ConvStepPost W G Δ e1 x y ax ay r' G1) := by
      cases bY with
      | false =>
        cases Result.ok_injective hsY
        exact ⟨(fun _ hc => by cases hc; exact ⟨G1x, hp1x⟩), (fun _ _ hc => by cases hc)⟩
      | true =>
        obtain ⟨⟨rY, e1⟩, hcpo, hsY⟩ := bind_eq_ok hsY
        obtain ⟨hpY, hfailY⟩ := check_proj_opaque_spec hp1x.inv hcpo
        cases rY with
        | Ok _ =>
          cases Result.ok_injective hsY
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1x, hp1x.trans hpY⟩), (fun _ _ hc => by cases hc)⟩
        | Err e =>
          cases Result.ok_injective hsY
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1x, hp1x.trans hpY, hfailY e rfl⟩)⟩
    cases sY with
    | inr p =>
      rcases p with ⟨r', e1⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hsYSpec.2 r' e1 rfl
    | inl e1y =>
      obtain ⟨G1y, hp1y⟩ := hsYSpec.1 e1y rfl
      -- Stage C: `if unfolded` Stuck/Stuck head + spine comparison
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hs2Spec :
          (∀ e2, s2 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
          (∀ r' e2, s2 = .inr (r', e2) →
            ∃ G2, EnginePost W G Δ en e2 G2 ∧ ConvStepPost W G Δ e2 x y ax ay r' G2) := by
        have hKeep : ok (Sum.inl e1y) = ok s2 →
            (∀ e2, s2 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
            (∀ r' e2, s2 = .inr (r', e2) →
              ∃ G2, EnginePost W G Δ en e2 G2 ∧ ConvStepPost W G Δ e2 x y ax ay r' G2) := fun hhs => by
          cases Result.ok_injective hhs
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1y, hp1y⟩), (fun _ _ hc => by cases hc)⟩
        cases unfolded with
        | false => exact hKeep hs2
        | true =>
          obtain ⟨vwA, hvwA, hs2⟩ := bind_eq_ok hs2
          obtain ⟨vA, hvA, hs2⟩ := bind_eq_ok hs2
          obtain ⟨vwB, hvwB, hs2⟩ := bind_eq_ok hs2
          obtain ⟨vB, hvB, hs2⟩ := bind_eq_ok hs2
          have hslotA := view_val_slot hvwA hvA
          have hslotB := view_val_slot hvwB hvB
          cases vA with
          | Neutral hdx spx =>
            cases vB with
            | Neutral hdy spy =>
              cases hdx with
              | Stuck fx =>
                cases hdy with
                | Stuck fy =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨iX, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨iY, _, hs2⟩ := bind_eq_ok hs2
                  split at hs2
                  · obtain ⟨vfx, xs, haxEq, hfxR, hfxUs, hfxB⟩ :=
                      stuck_head_info_cv hp1y.inv hslotA (hxR.mono hp1y.ext)
                    obtain ⟨vfy, ys, hayEq, hfyR, hfyUs, hfyB⟩ :=
                      stuck_head_info_cv hp1y.inv hslotB (hyR.mono hp1y.ext)
                    have hG1yx : G1y.handles.val x = G.handles.val x := hp1y.ghost.valOrigin hxR
                    have hG1yy : G1y.handles.val y = G.handles.val y := hp1y.ghost.valOrigin hyR
                    obtain ⟨⟨rF, e3⟩, hcvF, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨G3, hp3, hcvFPost⟩ := ih.conv hp1y.inv hfxR hfyR
                      (hfxB (hp1y.sameD.symm ▸ haxB)) (hfyB (hp1y.sameD.symm ▸ hayB))
                      (hfxUs Δ (hG1yx.symm ▸ hxA)) (hfyUs Δ (hG1yy.symm ▸ hyA)) hcvF
                    have hp13 := hp1y.trans hp3
                    cases rF with
                    | Err _ =>
                      cases Result.ok_injective hs2
                      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp13, (by assumption)⟩)⟩
                    | Ok bF =>
                      cases bF with
                      | false =>
                        cases Result.ok_injective hs2
                        exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp13⟩), (fun _ _ hc => by cases hc)⟩
                      | true =>
                        have hfConv := hcvFPost rfl
                        have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
                        have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
                        obtain ⟨⟨rS, e4⟩, hcs, hs2⟩ := bind_eq_ok hs2
                        obtain ⟨G4, hp4, hcsPost⟩ := ih.conv_spines hp13.inv
                          (haxEq ▸ hxR.mono hp13.ext) (hayEq ▸ hyR.mono hp13.ext)
                          (haxEq ▸ hp13.sameD.symm ▸ haxB) (hayEq ▸ hp13.sameD.symm ▸ hayB)
                          (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) hcs
                        have hp14 := hp13.trans hp4
                        cases rS with
                        | Err _ =>
                          cases Result.ok_injective hs2
                          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp14, (by assumption)⟩)⟩
                        | Ok bS =>
                          cases bS with
                          | false =>
                            cases Result.ok_injective hs2
                            exact ⟨(fun _ hc => by cases hc; exact ⟨G4, hp14⟩), (fun _ _ hc => by cases hc)⟩
                          | true =>
                            cases Result.ok_injective hs2
                            have hspEv := hcsPost rfl
                            rw [hG3x, hG3y] at hspEv
                            refine ⟨(fun _ hc => by cases hc), fun r' e' hc => ?_⟩
                            cases hc
                            refine ⟨G4, hp14, fun _ Δ' hcur hal' => ?_⟩
                            have hfC' := conv_ev_mono_cv hp4.ghost.locals hfConv Δ' hcur
                              (usable_join_pair_cv (hfxUs.trans (hG1yx.symm ▸ usable_join_left_cv))
                                (hfyUs.trans (hG1yy.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                            have hsp' := hspEv Δ' hcur hal'
                            rw [haxEq, hayEq]
                            rcases hfC' with hF | hF
                            · exact .inl (.convStuck (dir := true) (fun _ => hF) (fun hc => by cases hc) hsp')
                            · exact .inl (.convStuck (dir := false) (fun hc => by cases hc) (fun _ => hF) hsp')
                  · exact hKeep hs2
                | _ => exact hKeep hs2
              | _ => exact hKeep hs2
            | _ => exact hKeep hs2
          | _ => exact hKeep hs2
      cases s2 with
      | inr p =>
        rcases p with ⟨r', e2⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hs2Spec.2 r' e2 rfl
      | inl e2 =>
        obtain ⟨G2, hp2⟩ := hs2Spec.1 e2 rfl
        -- Stage D: `if !unfolded` and `x` is `Head.Stuck`, call `infer_for_conv x`
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        have hs3Spec :
            (∀ e3, s3 = .inl e3 → ∃ G3, EnginePost W G Δ en e3 G3) ∧
            (∀ r' e3, s3 = .inr (r', e3) →
              ∃ G3, EnginePost W G Δ en e3 G3 ∧ ConvStepPost W G Δ e3 x y ax ay r' G3) := by
          clear h
          cases unfolded with
          | true =>
            cases Result.ok_injective hs3
            exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
          | false =>
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨bSt, _, hs3⟩ := bind_eq_ok hs3
            cases bSt with
            | false =>
              cases Result.ok_injective hs3
              exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
            | true =>
              have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
              obtain ⟨⟨rI, e3⟩, hifc, hs3⟩ := bind_eq_ok hs3
              obtain ⟨G3, hp3, hifcP⟩ := ih.infer_for_conv hp2.inv (hxR.mono hp2.ext)
                (hp2.sameD.symm ▸ haxB) (hG2x.symm ▸ hxA) hifc
              have hp23 := hp2.trans hp3
              cases rI with
              | Ok _ =>
                cases Result.ok_injective hs3
                exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp23⟩), (fun _ _ hc => by cases hc)⟩
              | Err _ =>
                cases Result.ok_injective hs3
                exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp23, (by assumption)⟩)⟩
        cases s3 with
        | inr p =>
          rcases p with ⟨r', e3⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact hs3Spec.2 r' e3 rfl
        | inl e3 =>
          obtain ⟨G3, hp3⟩ := hs3Spec.1 e3 rfl
          have hG3x : G3.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
          have hG3y : G3.handles.val y = G.handles.val y := hp3.ghost.valOrigin hyR
          obtain ⟨G', hp', hP⟩ := convColdTail_spec ih hp3.inv
            (hxR.mono hp3.ext) (hyR.mono hp3.ext)
            (hp3.sameD.symm ▸ haxB) (hp3.sameD.symm ▸ hayB)
            (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) h
          exact conv_step_post_mono hxR hyR hp3 hp' hP

/-! ### 2. `conv_delta` -/

private theorem conv_delta_next_pair_cv {W} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V}
    {ax ay : CVal} {sx sy : Option nbe.V} {vx vy : nbe.V}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsx : ∀ x', sx = some x' →
      ∃ ax', ReadsVal (EngineRd en) x' ax' ∧ ax'.Below en.d.val ∧
        UsableBy (G.handles.val x) (G.handles.val x') ∧
        Evidence W G.locals (G.handles.val x) (.step ax ax'))
    (hsy : ∀ y', sy = some y' →
      ∃ ay', ReadsVal (EngineRd en) y' ay' ∧ ay'.Below en.d.val ∧
        UsableBy (G.handles.val y) (G.handles.val y') ∧
        Evidence W G.locals (G.handles.val y) (.step ay ay'))
    (hvx : lift (core.option.Option.unwrap_or sx x) = ok vx)
    (hvy : lift (core.option.Option.unwrap_or sy y) = ok vy) :
    ∃ va vb, ReadsVal (EngineRd en) vx va ∧ ReadsVal (EngineRd en) vy vb ∧
      va.Below en.d.val ∧ vb.Below en.d.val ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G.handles.val vx) ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G.handles.val vy) ∧
      ∀ Δ', LocalsExtends (G.locals Δ'.context) Δ'.locals →
        ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
        (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
        (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax)) := by
  simp only [lift, unwrap_or_opt_spec] at hvx hvy
  cases sx with
  | none =>
    cases Result.ok_injective hvx
    cases sy with
    | none =>
      cases Result.ok_injective hvy
      exact ⟨ax, ay, hxR, hyR, haxB, hayB, usable_join_left_cv, usable_join_right_cv hxA hyA, (fun _ _ _ h => h)⟩
    | some y' =>
      cases Result.ok_injective hvy
      obtain ⟨ay', hy'R, hay'B, hy'Us, hy'Ev⟩ := hsy y' rfl
      refine ⟨ax, ay', hxR, hy'R, haxB, hay'B,
        usable_join_left_cv, hy'Us.trans (usable_join_right_cv hxA hyA), ?_⟩
      intro Δ' hext hal hconv
      exact step_back_r hxA hyA hy'Ev hext hal hconv
  | some x' =>
    cases Result.ok_injective hvx
    obtain ⟨ax', hx'R, hax'B, hx'Us, hx'Ev⟩ := hsx x' rfl
    cases sy with
    | none =>
      cases Result.ok_injective hvy
      refine ⟨ax', ay, hx'R, hyR, hax'B, hayB,
        hx'Us.trans usable_join_left_cv, usable_join_right_cv hxA hyA, ?_⟩
      intro Δ' hext hal hconv
      exact step_back_l hx'Ev hext hal hconv
    | some y' =>
      cases Result.ok_injective hvy
      obtain ⟨ay', hy'R, hay'B, hy'Us, hy'Ev⟩ := hsy y' rfl
      refine ⟨ax', ay', hx'R, hy'R, hax'B, hay'B,
        hx'Us.trans usable_join_left_cv, hy'Us.trans (usable_join_right_cv hxA hyA), ?_⟩
      intro Δ' hext hal hconv
      have h1 := step_back_r hxA hyA hy'Ev hext hal hconv
      exact step_back_l hx'Ev hext hal h1

private theorem delta_step_L {W} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V}
    {ax ay : CVal}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    : ∀ {G0 e0 e1 r0},
    EnginePost W G Δ en e0 G0 → StepResult W G0 Δ e0 e1 x ax r0 →
    ∃ G1, EnginePost W G Δ en e1 G1 ∧
      match r0 with
      | .Err f => FailureIn W G1 Δ e1 f
      | .Ok none => True
      | .Ok (some x') =>
        ∃ va vb, ReadsVal (EngineRd e1) x' va ∧ ReadsVal (EngineRd e1) y vb ∧
          va.Below e1.d.val ∧ vb.Below e1.d.val ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val x') ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val y) ∧
          ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
            ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
            (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
            (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax)) := by
  intro G0 e0 e1 r0 hp0 hst
  obtain ⟨G1, hp1, hstP⟩ := hst
  have hp01 := hp0.trans hp1
  refine ⟨G1, hp01, ?_⟩
  cases r0 with
  | Err _ => assumption
  | Ok opt =>
    cases opt with
    | none => trivial
    | some x' =>
      obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hstP
      have hG0x : G0.handles.val x = G.handles.val x := hp0.ghost.valOrigin hxR
      have hG1y : G1.handles.val y = G.handles.val y := hp01.ghost.valOrigin hyR
      rw [hG0x] at hx'Us hx'Ev
      refine ⟨ax', ay, hx'R, hyR.mono hp01.ext,
        hp01.sameD.symm ▸ hax'Sc en.d.val haxB, hp01.sameD.symm ▸ hayB,
        hx'Us.trans usable_join_left_cv, hG1y.symm ▸ usable_join_right_cv hxA hyA, ?_⟩
      intro Δ' hext hal hconv
      have hxA' : (G.handles.val x).Allows Δ' := usable_join_left_cv Δ' hal
      have hs0 := hx'Ev { Δ' with locals := G1.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hxA')
      have hs' := hs0.mono_locals (L' := Δ'.locals) hext
      rcases hconv with hc | hc
      · exact .inl (.convStepL (dir := true) hs' (fun _ => hc) (fun h => by cases h))
      · exact .inl (.convStepL (dir := false) hs' (fun h => by cases h) (fun _ => hc))

private theorem delta_step_R {W} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V}
    {ax ay : CVal}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    : ∀ {G0 e0 e1 r0},
    EnginePost W G Δ en e0 G0 → StepResult W G0 Δ e0 e1 y ay r0 →
    ∃ G1, EnginePost W G Δ en e1 G1 ∧
      match r0 with
      | .Err f => FailureIn W G1 Δ e1 f
      | .Ok none => True
      | .Ok (some y') =>
        ∃ va vb, ReadsVal (EngineRd e1) x va ∧ ReadsVal (EngineRd e1) y' vb ∧
          va.Below e1.d.val ∧ vb.Below e1.d.val ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val x) ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val y') ∧
          ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
            ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
            (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
            (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax)) := by
  intro G0 e0 e1 r0 hp0 hst
  obtain ⟨G1, hp1, hstP⟩ := hst
  have hp01 := hp0.trans hp1
  refine ⟨G1, hp01, ?_⟩
  cases r0 with
  | Err _ => assumption
  | Ok opt =>
    cases opt with
    | none => trivial
    | some y' =>
      obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hstP
      have hG0y : G0.handles.val y = G.handles.val y := hp0.ghost.valOrigin hyR
      have hG1x : G1.handles.val x = G.handles.val x := hp01.ghost.valOrigin hxR
      rw [hG0y] at hy'Us hy'Ev
      refine ⟨ax, ay', hxR.mono hp01.ext, hy'R,
        hp01.sameD.symm ▸ haxB, hp01.sameD.symm ▸ hay'Sc en.d.val hayB,
        hG1x.symm ▸ usable_join_left_cv, hy'Us.trans (usable_join_right_cv hxA hyA), ?_⟩
      intro Δ' hext hal hconv
      have hyA' : (G.handles.val y).Allows Δ' := usable_join_right_cv hxA hyA Δ' hal
      have hs0 := hy'Ev { Δ' with locals := G1.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hyA')
      have hs' := hs0.mono_locals (L' := Δ'.locals) hext
      rcases hconv with hc | hc
      · exact .inl (.convStepR (dir := true) hs' (fun _ => hc) (fun h => by cases h))
      · exact .inl (.convStepR (dir := false) hs' (fun h => by cases h) (fun _ => hc))

private noncomputable def deltaDefinitions (fs : Proof.Core.Functions) (self7 : nbe.Engine)
    (x y : nbe.V) (b4 b5 : Bool) :
    Result (nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine)) :=
  if b4 = true then
      if b5 = true then do
        let v7 ← self7.view
        let rx ← v7.delta_rank self7.context x
        let v8 ← self7.view
        let ry ← v8.delta_rank self7.context y
        let (b6, self8) ← self7.same_head x y
        let s6 : nbe.Engine ⊕ ((core.result.Result nbe.Step nbe.Fail × nbe.Engine) ⊕ (nbe.Engine × Option nbe.V × Option nbe.V)) ←
          if b6 = true then Result.ok (Sum.inl self8)
            else do
              let b7 ←
                Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8
                    core.cmp.PartialEqU32 rx ry
              if b7 = true then Result.ok (Sum.inl self8)
                else do
                  let b8 ←
                    Pair.Insts.CoreCmpPartialOrdPair.gt core.cmp.PartialOrdU8
                        core.cmp.PartialOrdU32 rx ry
                  if b8 = true then do
                      let (r1, self9) ← Proof.Core.step fs self8 x false
                      match r1 with
                        | core.result.Result.Ok val1 =>
                          Result.ok (Sum.inr (Sum.inr (self9, val1, none)))
                        | core.result.Result.Err e =>
                          Result.ok (Sum.inr (Sum.inl (core.result.Result.Err e, self9)))
                    else do
                      let (r1, self9) ← Proof.Core.step fs self8 y false
                      match r1 with
                        | core.result.Result.Ok val1 =>
                          Result.ok (Sum.inr (Sum.inr (self9, none, val1)))
                        | core.result.Result.Err e =>
                          Result.ok (Sum.inr (Sum.inl (core.result.Result.Err e, self9)))
        let s7 : (nbe.Engine × Option nbe.V × Option nbe.V) ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine) ←
          match s6 with
            | Sum.inl self9 => do
              let (r1, self10) ← Proof.Core.step fs self9 x false
              match r1 with
                | core.result.Result.Ok val1 => do
                  let (r2, self11) ← Proof.Core.step fs self10 y false
                  match r2 with
                    | core.result.Result.Ok val2 => Result.ok (Sum.inl (self11, val1, val2))
                    | core.result.Result.Err e =>
                      Result.ok (Sum.inr (core.result.Result.Err e, self11))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (core.result.Result.Err e, self10))
            | Sum.inr s8 =>
              match s8 with
              | Sum.inl p => Result.ok (Sum.inr p)
              | Sum.inr t => Result.ok (Sum.inl t)
        match s7 with
          | Sum.inl t =>
            let (self9, sx, sy) := t
            match sx with
            | none =>
              match sy with
              | none => do
                let (r1, self10) ← Proof.Core.step fs self9 x false
                match r1 with
                  | core.result.Result.Ok val1 => do
                    let (r2, self11) ← Proof.Core.step fs self10 y false
                    match r2 with
                      | core.result.Result.Ok val2 =>
                        let b7 := core.option.Option.is_some val1;
                        if b7 = true then do
                          let v9 ← lift (core.option.Option.unwrap_or val1 x)
                          let v10 ← lift (core.option.Option.unwrap_or val2 y)
                          Result.ok
                              (Sum.inr
                                (core.result.Result.Ok (nbe.Step.Unfolded v9 v10), self11))
                        else
                          let b8 := core.option.Option.is_some val2;
                          if b8 = true then do
                            let v9 ← lift (core.option.Option.unwrap_or val1 x)
                            let v10 ← lift (core.option.Option.unwrap_or val2 y)
                            Result.ok
                                (Sum.inr
                                  (core.result.Result.Ok (nbe.Step.Unfolded v9 v10), self11))
                          else Result.ok (Sum.inl self11)
                      | core.result.Result.Err e =>
                        Result.ok (Sum.inr (core.result.Result.Err e, self11))
                  | core.result.Result.Err e =>
                    Result.ok (Sum.inr (core.result.Result.Err e, self10))
              | some _ => do
                let v9 ← lift (core.option.Option.unwrap_or none x)
                let v10 ← lift (core.option.Option.unwrap_or sy y)
                Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Unfolded v9 v10), self9))
            | some _ => do
              let v9 ← lift (core.option.Option.unwrap_or sx x)
              let v10 ← lift (core.option.Option.unwrap_or sy y)
              Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Unfolded v9 v10), self9))
          | Sum.inr p => Result.ok (Sum.inr p)
      else do
        let (r1, self8) ← Proof.Core.step fs self7 x false
        match r1 with
          | core.result.Result.Ok val1 =>
            match val1 with
            | none => Result.ok (Sum.inl self8)
            | some r2 =>
              Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Unfolded r2 y), self8))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, self8))
    else
      if b5 = true then do
        let (r1, self8) ← Proof.Core.step fs self7 y false
        match r1 with
          | core.result.Result.Ok val1 =>
            match val1 with
            | none => Result.ok (Sum.inl self8)
            | some r2 =>
              Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Unfolded x r2), self8))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, self8))
      else Result.ok (.inl self7)

private theorem deltaDefinitions_spec {W : World} {fs : Proof.Core.Functions}
    {G G7 Δ en e7 x y ax ay s5}
    (ih : CoreContract W fs) (hp7 : EnginePost W G Δ en e7 G7)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (b4 b5 : Bool) (hs5 : deltaDefinitions fs e7 x y b4 b5 = ok s5) :
    (∀ e8, s5 = .inl e8 → ∃ G8, EnginePost W G Δ en e8 G8) ∧
    (∀ r' e8, s5 = .inr (r', e8) →
      ∃ G8, EnginePost W G Δ en e8 G8 ∧
        ConvStepPost W G Δ e8 x y ax ay r' G8) := by
  unfold deltaDefinitions at hs5
  cases b4 with
  | false =>
    cases b5 with
    | false =>
      cases Result.ok_injective hs5
      exact ⟨(fun _ hc => by cases hc; exact ⟨G7, hp7⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨⟨r1, e8⟩, hds, hs5⟩ := bind_eq_ok hs5
      have hG7y : G7.handles.val y = G.handles.val y := hp7.ghost.valOrigin hyR
      obtain ⟨G8, hp8, hP⟩ := delta_step_R hxR hyR haxB hayB hxA hyA hp7
        (ih.step hp7.inv (hyR.mono hp7.ext) (hp7.sameD.symm ▸ hayB) (hG7y.symm ▸ hyA) hds)
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs5
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, (by assumption)⟩)⟩
      | Ok opt =>
        cases opt with
        | none =>
          cases Result.ok_injective hs5
          exact ⟨(fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
        | some r2 =>
          cases Result.ok_injective hs5
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, hP⟩)⟩
  | true =>
    cases b5 with
    | false =>
      obtain ⟨⟨r1, e8⟩, hds, hs5⟩ := bind_eq_ok hs5
      have hG7x : G7.handles.val x = G.handles.val x := hp7.ghost.valOrigin hxR
      obtain ⟨G8, hp8, hP⟩ := delta_step_L hxR hyR haxB hayB hxA hyA hp7
        (ih.step hp7.inv (hxR.mono hp7.ext) (hp7.sameD.symm ▸ haxB) (hG7x.symm ▸ hxA) hds)
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs5
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, (by assumption)⟩)⟩
      | Ok opt =>
        cases opt with
        | none =>
          cases Result.ok_injective hs5
          exact ⟨(fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
        | some r2 =>
          cases Result.ok_injective hs5
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, hP⟩)⟩
    | true =>
      -- Both `x` and `y` are definitions: unfold one or both!
      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
      obtain ⟨⟨b6, e8⟩, hsh2, hs5⟩ := bind_eq_ok hs5
      obtain ⟨hp78, _⟩ := Inv.of_same_head hp7.inv (hxR.mono hp7.ext) (hyR.mono hp7.ext) hsh2
      have hp8 := hp7.trans hp78
      obtain ⟨s6, hs6, hs5⟩ := bind_eq_ok hs5
      obtain ⟨s7, hs7, hs5⟩ := bind_eq_ok hs5
      -- Helper for an optional step result `(e9, sx, sy)`
      let OptStepInv (eCur : nbe.Engine) (sx sy : Option nbe.V) : Prop :=
        ∃ GCur, EnginePost W G Δ en eCur GCur ∧
          (∀ x', sx = some x' →
            ∃ ax', ReadsVal (EngineRd eCur) x' ax' ∧ ax'.Below eCur.d.val ∧
              UsableBy (GCur.handles.val x) (GCur.handles.val x') ∧
              Evidence W GCur.locals (GCur.handles.val x) (.step ax ax')) ∧
          (∀ y', sy = some y' →
            ∃ ay', ReadsVal (EngineRd eCur) y' ay' ∧ ay'.Below eCur.d.val ∧
              UsableBy (GCur.handles.val y) (GCur.handles.val y') ∧
              Evidence W GCur.locals (GCur.handles.val y) (.step ay ay'))
      have hPairDelta : ∀ {G0 e0 e1' e2' r1 r2},
          EnginePost W G Δ en e0 G0 →
          Proof.Core.step fs e0 x false = ok (r1, e1') →
          (∀ val1, r1 = .Ok val1 → Proof.Core.step fs e1' y false = ok (r2, e2')) →
          (match r1 with
           | .Err f => ∃ G1, EnginePost W G Δ en e1' G1 ∧ FailureIn W G1 Δ e1' f
           | .Ok val1 =>
             match r2 with
             | .Err f => ∃ G2, EnginePost W G Δ en e2' G2 ∧ FailureIn W G2 Δ e2' f
             | .Ok val2 => OptStepInv e2' val1 val2) := by
        intro G0 e0 e1' e2' r1 r2 hp0 hds1 hds2
        have hG0x : G0.handles.val x = G.handles.val x := hp0.ghost.valOrigin hxR
        obtain ⟨G1', hp1', hds1P⟩ := ih.step hp0.inv (hxR.mono hp0.ext)
          (hp0.sameD.symm ▸ haxB) (hG0x.symm ▸ hxA) hds1
        have hp01' := hp0.trans hp1'
        cases r1 with
        | Err _ => exact ⟨G1', hp01', (by assumption)⟩
        | Ok val1 =>
          have hG1'y : G1'.handles.val y = G.handles.val y := hp01'.ghost.valOrigin hyR
          obtain ⟨G2', hp2', hds2P⟩ := ih.step hp01'.inv (hyR.mono hp01'.ext)
            (hp01'.sameD.symm ▸ hayB) (hG1'y.symm ▸ hyA) (hds2 val1 rfl)
          have hp02' := hp01'.trans hp2'
          cases r2 with
          | Err _ => exact ⟨G2', hp02', (by assumption)⟩
          | Ok val2 =>
            refine ⟨G2', hp02', fun x' hx' => ?_, fun y' hy' => ?_⟩
            · subst hx'
              obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hds1P
              have hG2'x' : G2'.handles.val x' = G1'.handles.val x' := hp2'.ghost.valOrigin hx'R
              have hG2'x : G2'.handles.val x = G0.handles.val x :=
                (hp02'.ghost.valOrigin hxR).trans hG0x.symm
              refine ⟨ax', hx'R.mono hp2'.ext, hp02'.sameD.symm ▸ hax'Sc en.d.val haxB,
                by rw [hG2'x', hG2'x]; exact hx'Us, ?_⟩
              rw [hG2'x]; exact Evidence.mono_locals hp2'.ghost.locals hx'Ev
            · subst hy'
              obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hds2P
              have hG2'y : G2'.handles.val y = G1'.handles.val y :=
                (hp02'.ghost.valOrigin hyR).trans hG1'y.symm
              refine ⟨ay', hy'R, hp02'.sameD.symm ▸ hay'Sc en.d.val hayB,
                by rw [hG2'y]; exact hy'Us, by rw [hG2'y]; exact hy'Ev⟩
      have hs6Spec :
          (∀ e9, s6 = .inl e9 → e9 = e8) ∧
          (∀ r' e9, s6 = .inr (.inl (r', e9)) → ∃ G9, EnginePost W G Δ en e9 G9 ∧ ∃ e, r' = .Err e ∧ FailureIn W G9 Δ e9 e) ∧
          (∀ e9 sx sy, s6 = .inr (.inr (e9, sx, sy)) → OptStepInv e9 sx sy) := by
        cases b6 with
        | true =>
          cases Result.ok_injective hs6
          exact ⟨(fun _ hc => by cases hc; rfl), (fun _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
        | false =>
          obtain ⟨b7, _, hs6⟩ := bind_eq_ok hs6
          cases b7 with
          | true =>
            cases Result.ok_injective hs6
            exact ⟨(fun _ hc => by cases hc; rfl), (fun _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
          | false =>
            obtain ⟨b8, _, hs6⟩ := bind_eq_ok hs6
            cases b8 with
            | true =>
              obtain ⟨⟨r1, e9⟩, hds1, hs6⟩ := bind_eq_ok hs6
              have hG8x : G7.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
              obtain ⟨G9, hp9, hds1P⟩ := ih.step hp8.inv (hxR.mono hp8.ext)
                (hp8.sameD.symm ▸ haxB) (hG8x.symm ▸ hxA) hds1
              have hp89 := hp8.trans hp9
              cases r1 with
              | Err eErr =>
                cases Result.ok_injective hs6
                exact ⟨(fun _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G9, hp89, eErr, rfl, by assumption⟩),
                  (fun _ _ _ hc => by cases hc)⟩
              | Ok val1 =>
                cases Result.ok_injective hs6
                refine ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
                cases hc
                refine ⟨G9, hp89, fun x' hx' => ?_, fun _ hc => by cases hc⟩
                subst hx'
                obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hds1P
                have hG9x : G9.handles.val x = G7.handles.val x :=
                  (hp89.ghost.valOrigin hxR).trans hG8x.symm
                exact ⟨ax', hx'R, hp89.sameD.symm ▸ hax'Sc en.d.val haxB,
                  by rw [hG9x]; exact hx'Us, by rw [hG9x]; exact hx'Ev⟩
            | false =>
              obtain ⟨⟨r1, e9⟩, hds1, hs6⟩ := bind_eq_ok hs6
              have hG8y : G7.handles.val y = G.handles.val y := hp8.ghost.valOrigin hyR
              obtain ⟨G9, hp9, hds1P⟩ := ih.step hp8.inv (hyR.mono hp8.ext)
                (hp8.sameD.symm ▸ hayB) (hG8y.symm ▸ hyA) hds1
              have hp89 := hp8.trans hp9
              cases r1 with
              | Err eErr =>
                cases Result.ok_injective hs6
                exact ⟨(fun _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G9, hp89, eErr, rfl, by assumption⟩),
                  (fun _ _ _ hc => by cases hc)⟩
              | Ok val1 =>
                cases Result.ok_injective hs6
                refine ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
                cases hc
                refine ⟨G9, hp89, (fun _ hc => by cases hc), fun y' hy' => ?_⟩
                subst hy'
                obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hds1P
                have hG9y : G9.handles.val y = G7.handles.val y :=
                  (hp89.ghost.valOrigin hyR).trans hG8y.symm
                exact ⟨ay', hy'R, hp89.sameD.symm ▸ hay'Sc en.d.val hayB,
                  by rw [hG9y]; exact hy'Us, by rw [hG9y]; exact hy'Ev⟩
      have hs7Spec :
          (∀ e9 sx sy, s7 = .inl (e9, sx, sy) → OptStepInv e9 sx sy) ∧
          (∀ r' e9, s7 = .inr (r', e9) → ∃ G9, EnginePost W G Δ en e9 G9 ∧ ∃ e, r' = .Err e ∧ FailureIn W G9 Δ e9 e) := by
        cases s6 with
        | inl e9 =>
          have he9 := hs6Spec.1 e9 rfl
          subst he9
          obtain ⟨⟨r1, e10⟩, hds1, hs7⟩ := bind_eq_ok hs7
          cases r1 with
          | Err eErr =>
            cases Result.ok_injective hs7
            have hG8x : G7.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
            obtain ⟨G10, hp10, hds1P⟩ := ih.step hp8.inv (hxR.mono hp8.ext)
              (hp8.sameD.symm ▸ haxB) (hG8x.symm ▸ hxA) hds1
            exact ⟨(fun _ _ _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G10, hp8.trans hp10, eErr, rfl, by assumption⟩)⟩
          | Ok val1 =>
            obtain ⟨⟨r2, e11⟩, hds2, hs7⟩ := bind_eq_ok hs7
            have hP := hPairDelta hp8 hds1 (fun _ _ => hds2)
            cases r2 with
            | Err eErr =>
              cases Result.ok_injective hs7
              obtain ⟨G11, hp11, hf11⟩ := hP
              exact ⟨(fun _ _ _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G11, hp11, eErr, rfl, by assumption⟩)⟩
            | Ok val2 =>
              cases Result.ok_injective hs7
              exact ⟨(fun _ _ _ hc => by cases hc; exact hP), (fun _ _ hc => by cases hc)⟩
        | inr s8 =>
          cases s8 with
          | inl p =>
            rcases p with ⟨r', e9⟩
            cases Result.ok_injective hs7
            exact ⟨(fun _ _ _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact hs6Spec.2.1 r' e9 rfl)⟩
          | inr t =>
            rcases t with ⟨e9, sx, sy⟩
            cases Result.ok_injective hs7
            exact ⟨(fun _ _ _ hc => by cases hc; exact hs6Spec.2.2 e9 sx sy rfl),
              (fun _ _ hc => by cases hc)⟩
      cases s7 with
      | inr p =>
        rcases p with ⟨r', e9⟩
        cases Result.ok_injective hs5
        obtain ⟨G9, hp9, eErr, rfl, hf9⟩ := hs7Spec.2 r' e9 rfl
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G9, hp9, (by assumption)⟩)⟩
      | inl t =>
        rcases t with ⟨e9, sx, sy⟩
        obtain ⟨G9, hp9, hsxP, hsyP⟩ := hs7Spec.1 e9 sx sy rfl
        have hG9x : G9.handles.val x = G.handles.val x := hp9.ghost.valOrigin hxR
        have hG9y : G9.handles.val y = G.handles.val y := hp9.ghost.valOrigin hyR
        cases sx with
        | some x' =>
          obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
          obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
          cases Result.ok_injective hs5
          have hNxt := conv_delta_next_pair_cv (hxR.mono hp9.ext) (hyR.mono hp9.ext)
            (hp9.sameD.symm ▸ haxB) (hp9.sameD.symm ▸ hayB)
            (hG9x.symm ▸ hxA) (hG9y.symm ▸ hyA) hsxP hsyP hv6 hv7
          rw [hG9x, hG9y] at hNxt
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp9, hNxt⟩)⟩
        | none =>
          cases sy with
          | some y' =>
            obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
            obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
            cases Result.ok_injective hs5
            have hNxt := conv_delta_next_pair_cv (hxR.mono hp9.ext) (hyR.mono hp9.ext)
              (hp9.sameD.symm ▸ haxB) (hp9.sameD.symm ▸ hayB)
              (hG9x.symm ▸ hxA) (hG9y.symm ▸ hyA) hsxP hsyP hv6 hv7
            rw [hG9x, hG9y] at hNxt
            exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp9, hNxt⟩)⟩
          | none =>
            obtain ⟨⟨r1, e10⟩, hds1, hs5⟩ := bind_eq_ok hs5
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs5
              obtain ⟨G10, hp10, hds1P⟩ := ih.step hp9.inv (hxR.mono hp9.ext)
                (hp9.sameD.symm ▸ haxB) (hG9x.symm ▸ hxA) hds1
              exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G10, hp9.trans hp10, (by assumption)⟩)⟩
            | Ok val1 =>
              obtain ⟨⟨r2, e11⟩, hds2, hs5⟩ := bind_eq_ok hs5
              have hP := hPairDelta hp9 hds1 (fun _ _ => hds2)
              cases r2 with
              | Err _ =>
                cases Result.ok_injective hs5
                obtain ⟨G11, hp11, hf11⟩ := hP
                exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, (by assumption)⟩)⟩
              | Ok val2 =>
                obtain ⟨G11, hp11, hsx11, hsy11⟩ := hP
                have hG11x : G11.handles.val x = G.handles.val x := hp11.ghost.valOrigin hxR
                have hG11y : G11.handles.val y = G.handles.val y := hp11.ghost.valOrigin hyR
                change (if core.option.Option.is_some val1 = true then _ else _) = _ at hs5
                split at hs5
                · obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
                  have hNxt := conv_delta_next_pair_cv (hxR.mono hp11.ext) (hyR.mono hp11.ext)
                    (hp11.sameD.symm ▸ haxB) (hp11.sameD.symm ▸ hayB)
                    (hG11x.symm ▸ hxA) (hG11y.symm ▸ hyA) hsx11 hsy11 hv6 hv7
                  rw [hG11x, hG11y] at hNxt
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, hNxt⟩)⟩
                · change (if core.option.Option.is_some val2 = true then _ else _) = _ at hs5
                  split at hs5
                  · obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
                    obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
                    cases Result.ok_injective hs5
                    have hNxt := conv_delta_next_pair_cv (hxR.mono hp11.ext) (hyR.mono hp11.ext)
                      (hp11.sameD.symm ▸ haxB) (hp11.sameD.symm ▸ hayB)
                      (hG11x.symm ▸ hxA) (hG11y.symm ▸ hyA) hsx11 hsy11 hv6 hv7
                    rw [hG11x, hG11y] at hNxt
                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, hNxt⟩)⟩
                  · cases Result.ok_injective hs5
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G11, hp11⟩), (fun _ _ hc => by cases hc)⟩

private noncomputable def deltaFinish (fs : Proof.Core.Functions) (self8 : nbe.Engine)
    (x y : nbe.V) (unfolded same : Bool) : Result (core.result.Result nbe.Step nbe.Fail × nbe.Engine) := do
  let s6 ←
    if same = true then do
        let (r1, self9) ← Proof.Core.conv_spines fs self8 x y
        match r1 with
          | core.result.Result.Ok val1 =>
            if val1 = true then
              Result.ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true), self9))
            else Result.ok (Sum.inl self9)
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, self9))
      else Result.ok (Sum.inl self8)
  match s6 with
    | Sum.inl self9 => do
      let v7 ← self9.view
      let v8 ← v7.val x
      let v9 ← self9.view
      let v10 ← v9.val y
      match v8 with
        | nbe.Val.Neutral h spx =>
          match v10 with
          | nbe.Val.Neutral h1 spy =>
            match h with
            | nbe.Head.Proj nx ix sx =>
              match h1 with
              | nbe.Head.Proj ny iy sy =>
                if nx = ny then
                  if ix = iy then do
                    let b6 ←
                      core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV sx
                          sy
                    if b6 = true then do
                        let v11 ← self9.view
                        let i ← v11.spine_len spx
                        let v12 ← self9.view
                        let i1 ← v12.spine_len spy
                        if i = i1 then do
                            let sx_w ← nbe.Engine.cached_proj_receiver self9 sx
                            let sy_w ← nbe.Engine.cached_proj_receiver self9 sy
                            let b7 ← nbe.V.Insts.CoreCmpPartialEqV.eq sx_w sy_w
                            let s7 : (nbe.Engine × Bool) ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine) ←
                              if b7 = true then Result.ok (Sum.inl (self9, true))
                              else do
                                let (b8, self10) ← nbe.Engine.same_head self9 sx sy
                                let s8 : (nbe.Engine × Bool) ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine) ←
                                  if b8 = true then do
                                    let (r1, self11) ← Proof.Core.conv fs self10 sx sy
                                    match r1 with
                                    | core.result.Result.Ok val1 =>
                                      Result.ok (Sum.inl (self11, val1))
                                    | core.result.Result.Err e =>
                                      Result.ok (Sum.inr (core.result.Result.Err e, self11))
                                  else do
                                    let (r1, self11) ← Proof.Core.conv fs self10 sx_w sy_w
                                    match r1 with
                                    | core.result.Result.Ok val1 =>
                                      Result.ok (Sum.inl (self11, val1))
                                    | core.result.Result.Err e =>
                                      Result.ok (Sum.inr (core.result.Result.Err e, self11))
                                match s8 with
                                | Sum.inl _ => Result.ok s8
                                | Sum.inr _ => Result.ok s8
                            match s7 with
                            | Sum.inl p =>
                              let (e, recv_eq) := p
                              if recv_eq = true then do
                                let (r1, self10) ← Proof.Core.conv_spines fs e x y
                                match r1 with
                                | core.result.Result.Ok val1 =>
                                  if val1 = true then
                                    Result.ok (core.result.Result.Ok (nbe.Step.Done true), self10)
                                  else Proof.Core.conv_cold fs self10 x y unfolded
                                | core.result.Result.Err e1 =>
                                  Result.ok (core.result.Result.Err e1, self10)
                              else Proof.Core.conv_cold fs e x y unfolded
                            | Sum.inr p => Result.ok p
                          else Proof.Core.conv_cold fs self9 x y unfolded
                      else Proof.Core.conv_cold fs self9 x y unfolded
                  else Proof.Core.conv_cold fs self9 x y unfolded
                else Proof.Core.conv_cold fs self9 x y unfolded
              | _ => Proof.Core.conv_cold fs self9 x y unfolded
            | _ => Proof.Core.conv_cold fs self9 x y unfolded
          | _ => Proof.Core.conv_cold fs self9 x y unfolded
        | _ => Proof.Core.conv_cold fs self9 x y unfolded
    | Sum.inr p => Result.ok p

private theorem deltaFinish_spec {W : World} {fs : Proof.Core.Functions}
    {G G8 Δ en e8 x y unfolded ax ay same r en'}
    (ih : CoreContract W fs) (hp8 : EnginePost W G Δ en e8 G8)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsameSound : same = true → ∃ hx hy xs ys, ax = .neutral hx xs ∧ ay = .neutral hy ys ∧ SameHead W hx hy)
    (h : deltaFinish fs e8 x y unfolded same = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  unfold deltaFinish at h
  -- Stage 6: `if same then conv_spines`
  obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
  have hs6Spec :
      (∀ e9, s6 = .inl e9 → ∃ G9, EnginePost W G Δ en e9 G9) ∧
      (∀ r' e9, s6 = .inr (r', e9) →
        ∃ G9, EnginePost W G Δ en e9 G9 ∧
          match r' with
          | .Err f => FailureIn W G9 Δ e9 f
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G9.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
    cases same with
    | false =>
      cases Result.ok_injective hs6
      exact ⟨(fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hsameSound rfl
      subst haxN; subst hayN
      have hG8x : G8.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
      have hG8y : G8.handles.val y = G.handles.val y := hp8.ghost.valOrigin hyR
      obtain ⟨⟨r1, e9⟩, hcs, hs6⟩ := bind_eq_ok hs6
      obtain ⟨G9, hp9, hcsPost⟩ := ih.conv_spines hp8.inv
        (hxR.mono hp8.ext) (hyR.mono hp8.ext)
        (hp8.sameD.symm ▸ haxB) (hp8.sameD.symm ▸ hayB)
        (hG8x.symm ▸ hxA) (hG8y.symm ▸ hyA) hcs
      have hp89 := hp8.trans hp9
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs6
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp89, (by assumption)⟩)⟩
      | Ok b1 =>
        cases b1 with
        | false =>
          cases Result.ok_injective hs6
          exact ⟨(fun _ hc => by cases hc; exact ⟨G9, hp89⟩), (fun _ _ hc => by cases hc)⟩
        | true =>
          cases Result.ok_injective hs6
          have hspEv := hcsPost rfl
          rw [hG8x, hG8y] at hspEv
          exact ⟨(fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G9, hp89, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
  cases s6 with
  | inr p =>
    rcases p with ⟨r', e9⟩
    obtain ⟨G9, hp9, hP⟩ := hs6Spec.2 r' e9 rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨G9, hp9, ?_⟩
    cases r' with
    | Err _ => assumption
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
  | inl e9 =>
    obtain ⟨G9, hp9⟩ := hs6Spec.1 e9 rfl
    -- Stage 7: `Proj` congruence or fallback `conv_cold`
    have hCold : ∀ {GCur eCur} (hpCur : EnginePost W G Δ en eCur GCur),
        Proof.Core.conv_cold fs eCur x y unfolded = ok (r, en') →
        ∃ G', EnginePost W G Δ en en' G' ∧
          ConvStepPost W G Δ en' x y ax ay r G' := by
      intro GCur eCur hpCur hcc
      have hGx := hpCur.ghost.valOrigin hxR
      have hGy := hpCur.ghost.valOrigin hyR
      obtain ⟨G', hp', hP⟩ := ih.conv_cold hpCur.inv (hxR.mono hpCur.ext) (hyR.mono hpCur.ext)
        (hpCur.sameD.symm ▸ haxB) (hpCur.sameD.symm ▸ hayB)
        (hGx.symm ▸ hxA) (hGy.symm ▸ hyA) hcc
      exact conv_step_post_mono hxR hyR hpCur hp' hP
    obtain ⟨vw6, hvw6, h⟩ := bind_eq_ok h
    obtain ⟨v7, hv7, h⟩ := bind_eq_ok h
    obtain ⟨_, otherView, h⟩ := bind_eq_ok h
    obtain ⟨v8, hv8, h⟩ := bind_eq_ok h
    have hslotX9 := view_val_slot hvw6 hv7
    have hslotY9 := view_val_slot otherView hv8
    cases v7 with
    | Neutral hdx spx =>
      cases v8 with
      | Neutral hdy spy =>
        cases hdx with
        | Proj nx ix sx =>
          cases hdy with
          | Proj ny iy sy =>
            dsimp only at h
            by_cases hnxEq : nx = ny
            · rw [ite_eq_left hnxEq] at h
              subst hnxEq
              by_cases hixEq : ix = iy
              · rw [ite_eq_left hixEq] at h
                subst hixEq
                obtain ⟨b6, _, h⟩ := bind_eq_ok h
                cases b6 with
                | false => exact hCold hp9 h
                | true =>
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨iX, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨iY, _, h⟩ := bind_eq_ok h
                  by_cases hspEq : iX = iY
                  · rw [ite_eq_left hspEq] at h
                    obtain ⟨vsx, xs, rfl, hsxR, hsxUs, hsxB⟩ :=
                      proj_head_info_cv hp9.inv hslotX9 (hxR.mono hp9.ext)
                    obtain ⟨vsy, ys, rfl, hsyR, hsyUs, hsyB⟩ :=
                      proj_head_info_cv hp9.inv hslotY9 (hyR.mono hp9.ext)
                    have hG9x : G9.handles.val x = G.handles.val x := hp9.ghost.valOrigin hxR
                    have hG9y : G9.handles.val y = G.handles.val y := hp9.ghost.valOrigin hyR
                    have hsxB9 : vsx.Below e9.d.val := hsxB (hp9.sameD.symm ▸ haxB)
                    have hsyB9 : vsy.Below e9.d.val := hsyB (hp9.sameD.symm ▸ hayB)
                    have hsxA9 : (G9.handles.val sx).Allows Δ := hsxUs Δ (hG9x.symm ▸ hxA)
                    have hsyA9 : (G9.handles.val sy).Allows Δ := hsyUs Δ (hG9y.symm ▸ hyA)
                    obtain ⟨sx_w, hsxw, h⟩ := bind_eq_ok h
                    obtain ⟨sy_w, hsyw, h⟩ := bind_eq_ok h
                    obtain ⟨vsxw, hsxwR, hsxwSc, hsxwUs, hsxwWh⟩ :=
                      cached_proj_receiver_spec hp9.inv hsxR hsxw
                    obtain ⟨vsyw, hsywR, hsywSc, hsywUs, hsywWh⟩ :=
                      cached_proj_receiver_spec hp9.inv hsyR hsyw
                    have hsxwB : vsxw.Below e9.d.val := hsxwSc e9.d.val hsxB9
                    have hsywB : vsyw.Below e9.d.val := hsywSc e9.d.val hsyB9
                    obtain ⟨b7, hb7, h⟩ := bind_eq_ok h
                    obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                    have hs7Spec :
                        (∀ eRecv bRecv, s7 = .inl (eRecv, bRecv) →
                          ∃ GRecv, EnginePost W G Δ en eRecv GRecv ∧
                            (bRecv = true →
                              ConversionEvidence W GRecv.locals ((G.handles.val x).join (G.handles.val y)) vsx vsy)) ∧
                        (∀ r' eRecv, s7 = .inr (r', eRecv) →
                          ∃ GRecv, EnginePost W G Δ en eRecv GRecv ∧
                            ConvStepPost W G Δ eRecv x y (.neutral (.proj nx ix vsx) xs) (.neutral (.proj nx ix vsy) ys) r' GRecv) := by
                      have liftCached : ∀ {GRecv : Ghost}
                          (hLoc : LocalTable.Grows G9.locals GRecv.locals)
                          (hcv : ConversionEvidence W GRecv.locals ((G9.handles.val sx_w).join (G9.handles.val sy_w)) vsxw vsyw),
                          ConversionEvidence W GRecv.locals ((G.handles.val x).join (G.handles.val y)) vsx vsy := by
                        intro GRecv hLoc hcv Δ' hcur hal'
                        have hxA' : (G9.handles.val sx).Allows Δ' :=
                          hsxUs Δ' (hG9x.symm ▸ usable_join_left_cv Δ' hal')
                        have hyA' : (G9.handles.val sy).Allows Δ' :=
                          hsyUs Δ' (hG9y.symm ▸ usable_join_right_cv hxA hyA Δ' hal')
                        have hwA' : ((G9.handles.val sx_w).join (G9.handles.val sy_w)).Allows Δ' :=
                          usable_join_pair_cv (hsxwUs.trans (hsxUs.trans (hG9x.symm ▸ usable_join_left_cv)))
                            (hsywUs.trans (hsyUs.trans (hG9y.symm ▸ usable_join_right_cv hxA hyA))) Δ' hal'
                        have hcW := hcv Δ' hcur hwA'
                        have hwL : Derives W Δ' (.whnf vsx vsxw) :=
                          (Evidence.mono_locals hLoc hsxwWh) Δ' hcur hxA'
                        have hwR : Derives W Δ' (.whnf vsy vsyw) :=
                          (Evidence.mono_locals hLoc hsywWh) Δ' hcur hyA'
                        exact conv_whnf_lift_r hwR (conv_whnf_lift_l hwL hcW)
                      cases b7 with
                      | true =>
                        cases Result.ok_injective hs7
                        have heqW : sx_w = sy_w := (v_eq_iff_cv hb7).mp rfl
                        subst heqW
                        have hvalEq : vsxw = vsyw := Reads.functional hsxwR hsywR
                        subst hvalEq
                        refine ⟨fun eR bR hc => ?_, fun _ _ hc => by cases hc⟩
                        cases hc
                        exact ⟨G9, hp9, fun _ => liftCached (fun _ _ _ h => h) (fun _ _ _ => .inl .convRefl)⟩
                      | false =>
                        obtain ⟨⟨b8, e10⟩, hshS, hs7⟩ := bind_eq_ok hs7
                        obtain ⟨hp910, _⟩ := Inv.of_same_head hp9.inv hsxR hsyR hshS
                        have hp10 := hp9.trans hp910
                        obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
                        have hs8Eq : s7 = s8 := by
                          cases s8 <;> cases Result.ok_injective hs7 <;> rfl
                        subst hs8Eq
                        cases b8 with
                        | true =>
                          obtain ⟨⟨r1, e11⟩, hcvS, hs8⟩ := bind_eq_ok hs8
                          obtain ⟨G11, hp11, hcvSPost⟩ := ih.conv hp10.inv
                            (hsxR.mono hp910.ext) (hsyR.mono hp910.ext)
                            (hp910.sameD.symm ▸ hsxB9) (hp910.sameD.symm ▸ hsyB9)
                            hsxA9 hsyA9 hcvS
                          have hp911 := hp10.trans hp11
                          cases r1 with
                          | Err _ =>
                            cases Result.ok_injective hs8
                            exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp911, (by assumption)⟩)⟩
                          | Ok b1 =>
                            cases Result.ok_injective hs8
                            refine ⟨fun eR bR hc => ?_, fun _ _ hc => by cases hc⟩
                            cases hc
                            refine ⟨G11, hp911, fun hb1 => ?_⟩
                            have hsConv := hcvSPost hb1
                            intro Δ' hcur hal'
                            exact hsConv Δ' hcur
                              (usable_join_pair_cv (hsxUs.trans (hG9x.symm ▸ usable_join_left_cv))
                                (hsyUs.trans (hG9y.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                        | false =>
                          obtain ⟨⟨r1, e11⟩, hcvS, hs8⟩ := bind_eq_ok hs8
                          obtain ⟨G11, hp11, hcvSPost⟩ := ih.conv hp10.inv
                            (hsxwR.mono hp910.ext) (hsywR.mono hp910.ext)
                            (hp910.sameD.symm ▸ hsxwB) (hp910.sameD.symm ▸ hsywB)
                            (hsxwUs Δ hsxA9) (hsywUs Δ hsyA9) hcvS
                          have hp911 := hp10.trans hp11
                          cases r1 with
                          | Err _ =>
                            cases Result.ok_injective hs8
                            exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp911, (by assumption)⟩)⟩
                          | Ok b1 =>
                            cases Result.ok_injective hs8
                            refine ⟨fun eR bR hc => ?_, fun _ _ hc => by cases hc⟩
                            cases hc
                            exact ⟨G11, hp911, fun hb1 => liftCached (fun c i l h => hp11.ghost.locals c i l (hp910.ghost.locals c i l h)) (hcvSPost hb1)⟩
                    cases s7 with
                    | inr p =>
                      rcases p with ⟨r', eRecv⟩
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact hs7Spec.2 r' eRecv rfl
                    | inl p =>
                      rcases p with ⟨eRecv, bRecv⟩
                      obtain ⟨GRecv, hpRecv, hRecvEv⟩ := hs7Spec.1 eRecv bRecv rfl
                      cases bRecv with
                      | false => exact hCold hpRecv h
                      | true =>
                        have hsConv := hRecvEv rfl
                        have hGRx : GRecv.handles.val x = G.handles.val x := hpRecv.ghost.valOrigin hxR
                        have hGRy : GRecv.handles.val y = G.handles.val y := hpRecv.ghost.valOrigin hyR
                        obtain ⟨⟨r2, e12⟩, hcs, h⟩ := bind_eq_ok h
                        obtain ⟨G12, hp12, hcsPost⟩ := ih.conv_spines hpRecv.inv
                          (hxR.mono hpRecv.ext) (hyR.mono hpRecv.ext)
                          (hpRecv.sameD.symm ▸ haxB) (hpRecv.sameD.symm ▸ hayB)
                          (hGRx.symm ▸ hxA) (hGRy.symm ▸ hyA) hcs
                        have hpR12 := hpRecv.trans hp12
                        cases r2 with
                        | Err _ =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G12, hpR12, (by assumption)⟩
                        | Ok b2 =>
                          cases b2 with
                          | false => exact hCold hpR12 h
                          | true =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            have hspEv := hcsPost rfl
                            rw [hGRx, hGRy] at hspEv
                            refine ⟨G12, hpR12, fun _ Δ' hcur hal' => ?_⟩
                            have hsC' := conv_ev_mono_cv hp12.ghost.locals hsConv Δ' hcur hal'
                            have hsp' := hspEv Δ' hcur hal'
                            rcases hsC' with hS | hS
                            · exact .inl (.convProj (dir := true) (fun _ => hS) (fun hc => by cases hc) hsp')
                            · exact .inl (.convProj (dir := false) (fun hc => by cases hc) (fun _ => hS) hsp')
                  · rw [ite_eq_right hspEq] at h; exact hCold hp9 h
              · rw [ite_eq_right hixEq] at h; exact hCold hp9 h
            · rw [ite_eq_right hnxEq] at h; exact hCold hp9 h
          | _ => exact hCold hp9 h
        | _ => exact hCold hp9 h
      | _ => exact hCold hp9 h
    | _ => exact hCold hp9 h

private theorem deltaOptStep_L {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G G5 : Ghost} {Δ : Ctx} {en e5 : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {b2 : Bool}
    {s3 : nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine)}
    (hp45 : EnginePost W G Δ en e5 G5)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hs3 : (if b2 = true then do
      let (r1, e6) ← Proof.Core.step fs e5 x false
      match r1 with
      | core.result.Result.Ok val1 =>
        match val1 with
        | none => ok (Sum.inl e6)
        | some r2 => ok (Sum.inr (core.result.Result.Ok (nbe.Step.Unfolded r2 y), e6))
      | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, e6))
      else ok (Sum.inl e5)) = ok s3) :
    (∀ e6, s3 = .inl e6 → ∃ G6, EnginePost W G Δ en e6 G6) ∧
    (∀ r' e6, s3 = .inr (r', e6) →
      ∃ G6, EnginePost W G Δ en e6 G6 ∧ ConvStepPost W G Δ e6 x y ax ay r' G6) := by
  cases b2 with
  | false =>
    cases Result.ok_injective hs3
    exact ⟨(fun _ hc => by cases hc; exact ⟨G5, hp45⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    obtain ⟨⟨r1, e6⟩, hst, hs3⟩ := bind_eq_ok hs3
    have hG5x : G5.handles.val x = G.handles.val x := hp45.ghost.valOrigin hxR
    obtain ⟨G6, hp6, hP⟩ := delta_step_L hxR hyR haxB hayB hxA hyA hp45
      (ih.step hp45.inv (hxR.mono hp45.ext) (hp45.sameD.symm ▸ haxB) (hG5x.symm ▸ hxA) hst)
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs3
      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G6, hp6, (by assumption)⟩)⟩
    | Ok opt =>
      cases opt with
      | none =>
        cases Result.ok_injective hs3
        exact ⟨(fun _ hc => by cases hc; exact ⟨G6, hp6⟩), (fun _ _ hc => by cases hc)⟩
      | some r2 =>
        cases Result.ok_injective hs3
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G6, hp6, hP⟩)⟩

private theorem deltaOptStep_R {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G G6 : Ghost} {Δ : Ctx} {en e6 : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {b3 : Bool}
    {s4 : nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine)}
    (hp6 : EnginePost W G Δ en e6 G6)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hs4 : (if b3 = true then do
      let (r1, e7) ← Proof.Core.step fs e6 y false
      match r1 with
      | core.result.Result.Ok val1 =>
        match val1 with
        | none => ok (Sum.inl e7)
        | some r2 => ok (Sum.inr (core.result.Result.Ok (nbe.Step.Unfolded x r2), e7))
      | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, e7))
      else ok (Sum.inl e6)) = ok s4) :
    (∀ e7, s4 = .inl e7 → ∃ G7, EnginePost W G Δ en e7 G7) ∧
    (∀ r' e7, s4 = .inr (r', e7) →
      ∃ G7, EnginePost W G Δ en e7 G7 ∧ ConvStepPost W G Δ e7 x y ax ay r' G7) := by
  cases b3 with
  | false =>
    cases Result.ok_injective hs4
    exact ⟨(fun _ hc => by cases hc; exact ⟨G6, hp6⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    obtain ⟨⟨r1, e7⟩, hst, hs4⟩ := bind_eq_ok hs4
    have hG6y : G6.handles.val y = G.handles.val y := hp6.ghost.valOrigin hyR
    obtain ⟨G7, hp7, hP⟩ := delta_step_R hxR hyR haxB hayB hxA hyA hp6
      (ih.step hp6.inv (hyR.mono hp6.ext) (hp6.sameD.symm ▸ hayB) (hG6y.symm ▸ hyA) hst)
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs4
      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G7, hp7, (by assumption)⟩)⟩
    | Ok opt =>
      cases opt with
      | none =>
        cases Result.ok_injective hs4
        exact ⟨(fun _ hc => by cases hc; exact ⟨G7, hp7⟩), (fun _ _ hc => by cases hc)⟩
      | some r2 =>
        cases Result.ok_injective hs4
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G7, hp7, hP⟩)⟩



private noncomputable def chainAttempt (en : nbe.Engine) (x y : nbe.V) (budget : U32)
    (unfolded : Bool) : Result (Sum nbe.Engine ((core.result.Result nbe.Step nbe.Fail) × nbe.Engine)) :=
  if budget = 0#u32 then
    if unfolded then ok (.inl en)
    else
      let inactive := core.option.Option.is_none en.probe
      if inactive then do
        let (hit, e) ← nbe.Engine.congruent_chain en x y
        if hit then ok (.inr (.Ok (.Done true), e)) else ok (.inl e)
      else ok (.inl en)
  else ok (.inl en)

private theorem chainAttempt_spec {W G Δ} {en : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {budget : U32} {unfolded : Bool} {out}
    (hinv : Inv W G Δ en) (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (h : chainAttempt en x y budget unfolded = ok out) :
    match out with
    | .inl e => EnginePost W G Δ en e G
    | .inr (r, e) => EnginePost W G Δ en e G ∧ r = .Ok (.Done true) ∧
        ∀ Δ', Derives W Δ' (.conv ax ay) := by
  unfold chainAttempt at h
  split at h
  · split at h
    · cases Result.ok_injective h; exact EnginePost.refl hinv
    dsimp only at h
    split at h
    · obtain ⟨⟨b, e⟩, hchain, hend⟩ := bind_eq_ok h
      obtain ⟨hp, arg⟩ := hinv.of_congruent_chain hx hy hchain
      cases b
      · cases Result.ok_injective hend; exact hp
      · cases Result.ok_injective hend; exact ⟨hp, rfl, arg rfl⟩
    · cases Result.ok_injective h; exact EnginePost.refl hinv
  · cases Result.ok_injective h; exact EnginePost.refl hinv

private noncomputable def deltaSpineCheck (fs : Proof.Core.Functions) (en : nbe.Engine)
    (x y : nbe.V) (same unfolded : Bool) (rank : U8) :
    Result (Sum nbe.Engine ((core.result.Result nbe.Step nbe.Fail) × nbe.Engine)) :=
  if same
  then
    if rank > 0#u8
    then
      do
      let (r, self4, budget) ←
        Proof.Core.congruent fs en x y nbe.PROBE_BUDGET
      match r with
      | core.result.Result.Ok val =>
        if val
        then
          ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true),
            self4))
        else
          let s3 : _root_.Sum _ ((core.result.Result nbe.Step nbe.Fail) ×
            _) ←
            chainAttempt self4 x y budget unfolded
          match s3 with
          | Sum.inl self5 =>
            let (r1, self6) ← Proof.Core.probe_spines fs self5 x y
            match r1 with
            | core.result.Result.Ok val1 =>
              if val1
              then
                ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true),
                  self6))
              else ok (Sum.inl self6)
            | core.result.Result.Err e =>
              ok (Sum.inr (core.result.Result.Err e, self6))
          | Sum.inr _ => ok s3
      | core.result.Result.Err e =>
        ok (Sum.inr (core.result.Result.Err e, self4))
    else ok (Sum.inl en)
  else ok (Sum.inl en)

private theorem deltaSpineCheck_spec {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) {G G2 Δ en e3 x y ax ay same s2}
    (hp3 : EnginePost W G Δ en e3 G2)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsameSound : same = true → ∃ hx hy xs ys, ax = .neutral hx xs ∧ ay = .neutral hy ys ∧ SameHead W hx hy)
    (unfolded : Bool) (rank : U8)
    (hs2 : deltaSpineCheck fs e3 x y same unfolded rank = ok s2) :
    (∀ e4, s2 = .inl e4 → ∃ G4, EnginePost W G Δ en e4 G4) ∧
    (∀ r' e4, s2 = .inr (r', e4) →
      ∃ G4, EnginePost W G Δ en e4 G4 ∧
        match r' with
        | .Err f => FailureIn W G4 Δ e4 f
        | .Ok (.Done b) =>
          b = true → ConversionEvidence W G4.locals ((G.handles.val x).join (G.handles.val y)) ax ay
        | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
  unfold deltaSpineCheck at hs2
  cases same with
  | false =>
    cases Result.ok_injective hs2
    exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp3⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    change (if rank > 0#u8 then _ else _) = _ at hs2
    split at hs2
    · obtain ⟨⟨rC, e4, budget⟩, hcong, hs2⟩ := bind_eq_ok hs2
      have hG2x : G2.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
      have hG2y : G2.handles.val y = G.handles.val y := hp3.ghost.valOrigin hyR
      obtain ⟨G4, hp4, hcongPost⟩ := ih.congruent hp3.inv (hxR.mono hp3.ext) (hyR.mono hp3.ext)
        (hp3.sameD.symm ▸ haxB) (hp3.sameD.symm ▸ hayB)
        (hG2x.symm ▸ hxA) (hG2y.symm ▸ hyA) hcong
      have hp34 := hp3.trans hp4
      cases rC with
      | Err _ =>
        cases Result.ok_injective hs2
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp34, (by assumption)⟩)⟩
      | Ok bC =>
        cases bC with
        | true =>
          cases Result.ok_injective hs2
          have hcev := hcongPost rfl
          rw [hG2x, hG2y] at hcev
          exact ⟨(fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G4, hp34, fun _ Δ' hcur hal' => (hcev Δ' hcur hal').imp .convCong .convCong⟩)⟩
        | false =>
          obtain ⟨attempt, ha, hs2⟩ := bind_eq_ok hs2
          have hsound := chainAttempt_spec (budget := budget) (unfolded := unfolded)
            hp34.inv (hxR.mono hp34.ext) (hyR.mono hp34.ext) ha
          cases attempt with
          | inr p =>
            obtain ⟨r, e⟩ := p
            obtain ⟨hp, rfl, arg⟩ := hsound
            cases Result.ok_injective hs2
            exact ⟨(fun _ hc => by cases hc), fun _ _ hc => by
              cases hc
              exact ⟨G4, hp34.trans hp, fun _ Δ' _ _ => .inl (arg Δ')⟩⟩
          | inl e =>
            have hp34 := hp34.trans hsound
            obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hsameSound rfl
            subst haxN; subst hayN
            have hG4x : G4.handles.val x = G.handles.val x := hp34.ghost.valOrigin hxR
            have hG4y : G4.handles.val y = G.handles.val y := hp34.ghost.valOrigin hyR
            obtain ⟨⟨rP, e5⟩, hps, hs2⟩ := bind_eq_ok hs2
            obtain ⟨G5, hp5, hpsPost⟩ := ih.probe_spines hp34.inv
              (hxR.mono hp34.ext) (hyR.mono hp34.ext)
              (hp34.sameD.symm ▸ haxB) (hp34.sameD.symm ▸ hayB)
              (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hps
            have hp35 := hp34.trans hp5
            cases rP with
            | Err _ =>
              cases Result.ok_injective hs2
              exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G5, hp35, (by assumption)⟩)⟩
            | Ok bP =>
              cases bP with
              | false =>
                cases Result.ok_injective hs2
                exact ⟨(fun _ hc => by cases hc; exact ⟨G5, hp35⟩), (fun _ _ hc => by cases hc)⟩
              | true =>
                cases Result.ok_injective hs2
                have hspEv := hpsPost rfl
                rw [hG4x, hG4y] at hspEv
                exact ⟨(fun _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G5, hp35, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
    · cases Result.ok_injective hs2
      exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp3⟩), (fun _ _ hc => by cases hc)⟩

theorem conv_delta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStepSpec W (Proof.Core.conv_delta (Proof.Core.body fs)) := by
  unfold ConvStepSpec
  intro G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_delta.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_delta.body] at h
  -- Stage 0: `reduces_first x`
  obtain ⟨vw0, _, h⟩ := bind_eq_ok h
  obtain ⟨b0, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs0Spec :
      (∀ e1, s = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
      (∀ r' e1, s = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          ConvStepPost W G Δ e1 x y ax ay r' G1) := by
    cases b0 with
    | false =>
      cases Result.ok_injective hs
      exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨⟨r0, e1⟩, hst, hs⟩ := bind_eq_ok hs
      obtain ⟨G1, hp1, hP⟩ := delta_step_L hxR hyR haxB hayB hxA hyA (EnginePost.refl hinv) (ih.step hinv hxR haxB hxA hst)
      cases r0 with
      | Err _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, (by assumption)⟩)⟩
      | Ok opt =>
        cases opt with
        | none =>
          cases Result.ok_injective hs
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1, hp1⟩), (fun _ _ hc => by cases hc)⟩
        | some r1 =>
          cases Result.ok_injective hs
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, hP⟩)⟩
  cases s with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hs0Spec.2 r' e1 rfl
  | inl e1 =>
    obtain ⟨G1, hp1⟩ := hs0Spec.1 e1 rfl
    -- Stage 1: `reduces_first y`
    obtain ⟨vw1, _, h⟩ := bind_eq_ok h
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1Spec :
        (∀ e2, s1 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
        (∀ r' e2, s1 = .inr (r', e2) →
          ∃ G2, EnginePost W G Δ en e2 G2 ∧
            ConvStepPost W G Δ e2 x y ax ay r' G2) := by
      cases b1 with
      | false =>
        cases Result.ok_injective hs1
        exact ⟨(fun _ hc => by cases hc; exact ⟨G1, hp1⟩), (fun _ _ hc => by cases hc)⟩
      | true =>
        obtain ⟨⟨r0, e2⟩, hst, hs1⟩ := bind_eq_ok hs1
        have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
        obtain ⟨G2, hp2, hP⟩ := delta_step_R hxR hyR haxB hayB hxA hyA hp1
          (ih.step hp1.inv (hyR.mono hp1.ext) (hp1.sameD.symm ▸ hayB) (hG1y.symm ▸ hyA) hst)
        cases r0 with
        | Err _ =>
          cases Result.ok_injective hs1
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
        | Ok opt =>
          cases opt with
          | none =>
            cases Result.ok_injective hs1
            exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
          | some r1 =>
            cases Result.ok_injective hs1
            exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp2, hP⟩)⟩
    cases s1 with
    | inr p =>
      rcases p with ⟨r', e2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hs1Spec.2 r' e2 rfl
    | inl e2 =>
      obtain ⟨G2, hp2⟩ := hs1Spec.1 e2 rfl
      -- Stage 2: `same_head` + `congruent` + `probe_spines`
      obtain ⟨⟨same, e3⟩, hsh, h⟩ := bind_eq_ok h
      obtain ⟨hp23, hsameSound⟩ := Inv.of_same_head hp2.inv (hxR.mono hp2.ext) (hyR.mono hp2.ext) hsh
      have hp3 := hp2.trans hp23
      obtain ⟨vw2, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨rank, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hs2Spec := deltaSpineCheck_spec ih hp3 hxR hyR haxB hayB hxA hyA
        hsameSound unfolded rank (s2 := s2) hs2
      cases s2 with
      | inr p =>
        rcases p with ⟨r', e4⟩
        obtain ⟨G4, hp4, hP⟩ := hs2Spec.2 r' e4 rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G4, hp4, ?_⟩
        cases r' with
        | Err _ => assumption
        | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
      | inl e4 =>
        obtain ⟨G4, hp4⟩ := hs2Spec.1 e4 rfl
        -- Stage 3: `proof_irrelevant`
        have hG4x : G4.handles.val x = G.handles.val x := hp4.ghost.valOrigin hxR
        have hG4y : G4.handles.val y = G.handles.val y := hp4.ghost.valOrigin hyR
        obtain ⟨⟨rPi, e5⟩, hpi, h⟩ := bind_eq_ok h
        obtain ⟨G5, hp5, hpiPost⟩ := ih.proof_irrelevant hp4.inv (hxR.mono hp4.ext) (hyR.mono hp4.ext)
          (hp4.sameD.symm ▸ haxB) (hp4.sameD.symm ▸ hayB)
          (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hpi
        have hp45 := hp4.trans hp5
        cases rPi with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G5, hp45, (by assumption)⟩
        | Ok optPi =>
          cases optPi with
          | some bPi =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G5, hp45, fun hb => ?_⟩
            have hev := hpiPost (by rw [hb])
            rw [hG4x, hG4y] at hev
            exact hev
          | none =>
            -- Stage 4: `is_eliminator x` / `is_eliminator y`
            obtain ⟨vw3, _, h⟩ := bind_eq_ok h
            obtain ⟨b2, _, h⟩ := bind_eq_ok h
            obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
            have hs3Spec := deltaOptStep_L ih hp45 hxR hyR haxB hayB hxA hyA hs3
            cases s3 with
            | inr p =>
              rcases p with ⟨r', e6⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact hs3Spec.2 r' e6 rfl
            | inl e6 =>
              obtain ⟨G6, hp6⟩ := hs3Spec.1 e6 rfl
              obtain ⟨vw4, _, h⟩ := bind_eq_ok h
              obtain ⟨b3, _, h⟩ := bind_eq_ok h
              obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
              have hs4Spec := deltaOptStep_R ih hp6 hxR hyR haxB hayB hxA hyA hs4
              cases s4 with
              | inr p =>
                rcases p with ⟨r', e7⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact hs4Spec.2 r' e7 rfl
              | inl e7 =>
                obtain ⟨G7, hp7⟩ := hs4Spec.1 e7 rfl
                -- Stage 5: `is_definition x` / `is_definition y` + `step`
                obtain ⟨vw5, _, h⟩ := bind_eq_ok h
                obtain ⟨b4, _, h⟩ := bind_eq_ok h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨b5, _, h⟩ := bind_eq_ok h
                obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
                have hs5Spec := deltaDefinitions_spec ih hp7 hxR hyR haxB hayB hxA hyA b4 b5 (s5 := s5) hs5
                cases s5 with
                | inr p =>
                  rcases p with ⟨r', e8⟩
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact hs5Spec.2 r' e8 rfl
                | inl e8 =>
                  obtain ⟨G8, hp8⟩ := hs5Spec.1 e8 rfl
                  exact deltaFinish_spec ih hp8 hxR hyR haxB hayB hxA hyA hsameSound h

/-! ### 3. `conv_step` -/

private noncomputable def projectionTrial (fs : Proof.Core.Functions) (self2 : nbe.Engine) (x y : nbe.V) :
    Result (nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine)) := do
  let v10 ← self2.view
  let v11 ← v10.val x
  let v12 ← self2.view
  let v13 ← v12.val y
  match v11 with
    | nbe.Val.Neutral h spx =>
      match v13 with
      | nbe.Val.Neutral h1 spy =>
        match h with
        | nbe.Head.Proj nx ix sx =>
          match h1 with
          | nbe.Head.Proj ny iy sy =>
            if nx = ny then
              if ix = iy then do
                let b6 ←
                  core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV sx sy
                if b6 = true then do
                    let v14 ← self2.view
                    let i ← v14.spine_len spx
                    let v15 ← self2.view
                    let i1 ← v15.spine_len spy
                    if i = i1 then do
                        let (r, self3) ← Proof.Core.conv fs self2 sx sy
                        match r with
                          | core.result.Result.Ok val =>
                            if val = true then do
                              let (r1, self4) ← Proof.Core.conv_spines fs self3 x y
                              match r1 with
                                | core.result.Result.Ok val1 =>
                                  if val1 = true then
                                    Result.ok
                                      (Sum.inr
                                        (core.result.Result.Ok (nbe.Step.Done true),
                                          self4))
                                  else Result.ok (Sum.inl self4)
                                | core.result.Result.Err e1 =>
                                  Result.ok (Sum.inr (core.result.Result.Err e1, self4))
                            else Result.ok (Sum.inl self3)
                          | core.result.Result.Err e1 =>
                            Result.ok (Sum.inr (core.result.Result.Err e1, self3))
                      else Result.ok (.inl self2)
                  else Result.ok (.inl self2)
              else Result.ok (.inl self2)
            else Result.ok (.inl self2)
          | _ => Result.ok (.inl self2)
        | _ => Result.ok (.inl self2)
      | _ => Result.ok (.inl self2)
    | _ => Result.ok (.inl self2)

private theorem projectionTrial_spec {W : World} {fs : Proof.Core.Functions}
    {G G2 Δ en e2 x y ax ay s4}
    (ih : CoreContract W fs) (hp2 : EnginePost W G Δ en e2 G2)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hs4 : projectionTrial fs e2 x y = ok s4) :
    (∀ e1, s4 = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
    (∀ r' e1, s4 = .inr (r', e1) →
      ∃ G1, EnginePost W G Δ en e1 G1 ∧
        match r' with
        | .Err f => FailureIn W G1 Δ e1 f
        | .Ok (.Done b) =>
          b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
        | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
  unfold projectionTrial at hs4
  have hKeepS5 : ∀ {P : core.result.Result nbe.Step nbe.Fail → nbe.Engine → Prop},
      ok (Sum.inl e2) = ok s4 →
      (∀ e', s4 = .inl e' → ∃ G', EnginePost W G Δ en e' G') ∧
      (∀ r' e', s4 = .inr (r', e') → P r' e') := fun hhs => by
    cases Result.ok_injective hhs
    exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
  obtain ⟨vw5, hvw5, hs4⟩ := bind_eq_ok hs4
  obtain ⟨v6, hv6, hs4⟩ := bind_eq_ok hs4
  obtain ⟨_, otherView, hs4⟩ := bind_eq_ok hs4
  obtain ⟨v7, hv7, hs4⟩ := bind_eq_ok hs4
  have hslotX2 := view_val_slot hvw5 hv6
  have hslotY2 := view_val_slot otherView hv7
  cases v6 with
  | Neutral hdx spx =>
    cases v7 with
    | Neutral hdy spy =>
      cases hdx with
      | Proj nx ix sx =>
        cases hdy with
        | Proj ny iy sy =>
          dsimp only at hs4
          split at hs4
          · rename_i hnxEq; subst hnxEq
            split at hs4
            · rename_i hixEq; subst hixEq
              obtain ⟨b6, _, hs4⟩ := bind_eq_ok hs4
              cases b6 with
              | false => exact hKeepS5 hs4
              | true =>
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                split at hs4
                · obtain ⟨vsx, xs, rfl, hsxR, hsxUs, hsxB⟩ :=
                    proj_head_info_cv hp2.inv hslotX2 (hxR.mono hp2.ext)
                  obtain ⟨vsy, ys, rfl, hsyR, hsyUs, hsyB⟩ :=
                    proj_head_info_cv hp2.inv hslotY2 (hyR.mono hp2.ext)
                  have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
                  have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
                  obtain ⟨⟨r1, e3⟩, hcvS, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨G3, hp3, hcvSPost⟩ := ih.conv hp2.inv hsxR hsyR
                    (hsxB (hp2.sameD.symm ▸ haxB)) (hsyB (hp2.sameD.symm ▸ hayB))
                    (hsxUs Δ (hG2x.symm ▸ hxA)) (hsyUs Δ (hG2y.symm ▸ hyA)) hcvS
                  have hp23 := hp2.trans hp3
                  cases r1 with
                  | Err _ =>
                    cases Result.ok_injective hs4
                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp23, (by assumption)⟩)⟩
                  | Ok b1 =>
                    cases b1 with
                    | false =>
                      cases Result.ok_injective hs4
                      exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp23⟩), (fun _ _ hc => by cases hc)⟩
                    | true =>
                      have hsConv := hcvSPost rfl
                      have hG3x : G3.handles.val x = G.handles.val x := hp23.ghost.valOrigin hxR
                      have hG3y : G3.handles.val y = G.handles.val y := hp23.ghost.valOrigin hyR
                      obtain ⟨⟨r2, e4⟩, hcs, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨G4, hp4, hcsPost⟩ := ih.conv_spines hp23.inv
                        (hxR.mono hp23.ext) (hyR.mono hp23.ext)
                        (hp23.sameD.symm ▸ haxB) (hp23.sameD.symm ▸ hayB)
                        (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) hcs
                      have hp24 := hp23.trans hp4
                      cases r2 with
                      | Err _ =>
                        cases Result.ok_injective hs4
                        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp24, (by assumption)⟩)⟩
                      | Ok b2 =>
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs4
                          exact ⟨(fun _ hc => by cases hc; exact ⟨G4, hp24⟩), (fun _ _ hc => by cases hc)⟩
                        | true =>
                          cases Result.ok_injective hs4
                          have hspEv := hcsPost rfl
                          rw [hG3x, hG3y] at hspEv
                          refine ⟨(fun _ hc => by cases hc), fun r' e' hc => ?_⟩
                          cases hc
                          refine ⟨G4, hp24, fun _ Δ' hcur hal' => ?_⟩
                          have hsC' := conv_ev_mono_cv hp4.ghost.locals hsConv Δ' hcur
                            (usable_join_pair_cv (hsxUs.trans (hG2x.symm ▸ usable_join_left_cv))
                              (hsyUs.trans (hG2y.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                          have hsp' := hspEv Δ' hcur hal'
                          rcases hsC' with hS | hS
                          · exact .inl (.convProj (dir := true) (fun _ => hS) (fun hc => by cases hc) hsp')
                          · exact .inl (.convProj (dir := false) (fun hc => by cases hc) (fun _ => hS) hsp')
                · exact hKeepS5 hs4
            · exact hKeepS5 hs4
          · exact hKeepS5 hs4
        | _ => exact hKeepS5 hs4
      | _ => exact hKeepS5 hs4
    | _ => exact hKeepS5 hs4
  | _ => exact hKeepS5 hs4

private theorem convStep_sameHead_spec {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G : Ghost} {Δ : Ctx} {en e1 : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {bSH : Bool}
    {s5 : nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en e1 G)
    (hshSound : bSH = true → ∃ chx chy xs ys, ax = .neutral chx xs ∧ ay = .neutral chy ys ∧ SameHead W chx chy)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hs5 : (if bSH = true then do
      let (r1, e2) ← Proof.Core.conv_spines fs e1 x y
      match r1 with
      | core.result.Result.Ok b1 =>
        if b1 = true then ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true), e2))
        else ok (Sum.inl e2)
      | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, e2))
      else ok (Sum.inl e1)) = ok s5) :
    (∀ e2, s5 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
    (∀ r' e2, s5 = .inr (r', e2) →
      ∃ G2, EnginePost W G Δ en e2 G2 ∧
        match r' with
        | .Err f => FailureIn W G2 Δ e2 f
        | .Ok (.Done b) =>
          b = true → ConversionEvidence W G2.locals ((G.handles.val x).join (G.handles.val y)) ax ay
        | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
  cases bSH with
  | false =>
    cases Result.ok_injective hs5
    exact ⟨(fun _ hc => by cases hc; exact ⟨G, hp1⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hshSound rfl
    subst haxN; subst hayN
    obtain ⟨⟨r1, e2⟩, hcs, hs5⟩ := bind_eq_ok hs5
    obtain ⟨G2, hp2, hcsPost⟩ := ih.conv_spines hp1.inv
      (hxR.mono hp1.ext) (hyR.mono hp1.ext)
      (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB) hxA hyA hcs
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs5
      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp12, (by assumption)⟩)⟩
    | Ok b1 =>
      cases b1 with
      | false =>
        cases Result.ok_injective hs5
        exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp12⟩), (fun _ _ hc => by cases hc)⟩
      | true =>
        cases Result.ok_injective hs5
        have hspEv := hcsPost rfl
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G2, hp12, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩

theorem conv_step_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStepSpec W (Proof.Core.conv_step (Proof.Core.body fs)) := by
  unfold ConvStepSpec
  intro G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_step.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hslotX := view_val_slot hvw hv1
  have hslotY := view_val_slot hvw hv2
  have hsSpec :
      (∀ e c, s = .inl (e, c) → e = en.env ∧ c = en.context) ∧
      (∀ r' e1, s = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          match r' with
          | .Err f => FailureIn W G1 Δ e1 f
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
    clear h
    have hInl0 : ∀ {P : core.result.Result nbe.Step nbe.Fail → nbe.Engine → Prop},
        ok (Sum.inl (en.env, en.context)) = ok s →
        (∀ e c, s = .inl (e, c) → e = en.env ∧ c = en.context) ∧
        (∀ r' e1, s = .inr (r', e1) → P r' e1) := fun hhs => by
      cases Result.ok_injective hhs
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩), (fun _ _ hc => by cases hc)⟩
    cases v1 with
    | Lam d1 env1 body1 =>
      cases v2 with
      | Lam d2 env2 body2 =>
        have hlamX : IsLam ax := by
          obtain ⟨_, rfl⟩ := hxR.lam_shape hslotX
          trivial
        have hlamY : IsLam ay := by
          obtain ⟨_, rfl⟩ := hyR.lam_shape hslotY
          trivial
        obtain ⟨⟨r1, e1⟩, hlam, hs⟩ := bind_eq_ok hs
        obtain ⟨r2, hmap, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨G1, hp1, hlamPost⟩ := ih.conv_lambdas hinv hxR hyR hlamX hlamY haxB hayB hxA hyA hlam
        have hmapS := result_map_done_spec hmap
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G1, hp1, ?_⟩
        cases r1 with
        | Err _ => rw [hmapS]; exact hlamPost
        | Ok b1 => rw [hmapS]; exact hlamPost
      | _ => exact hInl0 hs
    | «Sort» a =>
      cases v2 with
      | «Sort» b =>
        obtain ⟨u, rfl, haR⟩ := hxR.sort_shape hslotX
        obtain ⟨v, rfl, hbR⟩ := hyR.sort_shape hslotY
        obtain ⟨⟨b1, e1⟩, hleq, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨hp1, hleqT, _⟩ := Inv.of_level_eq hinv haR hbR hleq
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, hp1, fun hb1 => ?_⟩
        have huv := hleqT hb1
        subst huv
        exact fun _ _ _ => .inl .convRefl
      | _ => exact hInl0 hs
    | Nat a =>
      cases v2 with
      | Nat b =>
        obtain ⟨ka, rfl, hnaGet⟩ := hxR.nat_shape hslotX
        obtain ⟨kb, rfl, hnbGet⟩ := hyR.nat_shape hslotY
        obtain ⟨ia, hia, hs⟩ := bind_eq_ok hs
        obtain ⟨a1, ha1Idx, hs⟩ := bind_eq_ok hs
        obtain ⟨ib, hib, hs⟩ := bind_eq_ok hs
        obtain ⟨a2, ha2Idx, hs⟩ := bind_eq_ok hs
        obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, EnginePost.refl hinv, fun hb1T => ?_⟩
        subst hb1T
        have hiaV : ia.val = a.val := by
          simp only [lift] at hia; cases Result.ok_injective hia; exact usize_cast_u32_val_cv a
        have hibV : ib.val = b.val := by
          simp only [lift] at hib; cases Result.ok_injective hib; exact usize_cast_u32_val_cv b
        obtain ⟨buA, hbuAGet, hbuAVal⟩ := hnaGet
        obtain ⟨buB, hbuBGet, hbuBVal⟩ := hnbGet
        have ha1Eq : a1 = buA := Option.some.inj ((vec_index_usize_cv ha1Idx).symm.trans (hiaV ▸ hbuAGet))
        have ha2Eq : a2 = buB := Option.some.inj ((vec_index_usize_cv ha2Idx).symm.trans (hibV ▸ hbuBGet))
        have hValEq : ka = kb := by
          rw [← hbuAVal, ← hbuBVal, ← ha1Eq, ← ha2Eq]
          exact biguint_arc_eq_true hb1
        subst hValEq
        exact fun _ _ _ => .inl .convRefl
      | _ => exact hInl0 hs
    | Str a =>
      cases v2 with
      | Str b =>
        have haxEq := hxR.str_shape hslotX
        have hayEq := hyR.str_shape hslotY
        subst haxEq; subst hayEq
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, EnginePost.refl hinv, fun hb1T => ?_⟩
        subst hb1T
        obtain ⟨sa, hsa⟩ := hinv.extra.valsStr x a hslotX
        obtain ⟨sb, hsb⟩ := hinv.extra.valsStr y b hslotY
        have hlitA := str_literal_world_cv hinv hvw hsa hs1
        have hlitB := str_literal_world_cv hinv hvw hsb hs2
        have h12 : s1 = s2 := by
          unfold Str.Insts.CoreCmpPartialEqStr.eq at hb1
          exact of_decide_eq_true (Result.ok_injective hb1)
        subst h12
        have hsEq : sa = sb := strOfString_inj_cv hlitA hlitB
        subst hsEq
        exact fun _ _ _ => .inl (.convStrEq hsa hsb)
      | _ => exact hInl0 hs
    | _ => exact hInl0 hs
  clear hs
  cases s with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨G1, hp1, hP⟩ := hsSpec.2 r' e1 rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨G1, hp1, ?_⟩
    cases r' with
    | Err _ => assumption
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
  | inl p =>
    rcases p with ⟨eEnv, cCtx⟩
    obtain ⟨rfl, rfl⟩ := hsSpec.1 eEnv cCtx rfl
    -- `{ en with env := en.env, context := en.context } = en`
    -- Stage 1: `is_pi x && is_pi y`
    obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
    simp only [hvw3, bind_ok] at h
    obtain ⟨bPiX, hbPiX, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1Spec :
        (∀ r' e1, s1 = .inr (r', e1) →
          ∃ G1, EnginePost W G Δ en e1 G1 ∧
            match r' with
            | .Err f => FailureIn W G1 Δ e1 f
            | .Ok (.Done b) =>
              b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
            | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
      clear h
      cases bPiX with
      | false => cases Result.ok_injective hs1; exact fun _ _ hc => by cases hc
      | true =>
        obtain ⟨bPiY, hbPiY, hs1⟩ := bind_eq_ok hs1
        cases bPiY with
        | false => cases Result.ok_injective hs1; exact fun _ _ hc => by cases hc
        | true =>
          have hpiX : IsPi ax := (view_is_pi_spec hvw3 hxR hbPiX).mp rfl
          have hpiY : IsPi ay := (view_is_pi_spec hvw3 hyR hbPiY).mp rfl
          obtain ⟨⟨r1, e1⟩, hpis, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r2, hmap, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          obtain ⟨G1, hp1, hpisPost⟩ := ih.conv_pis hinv hxR hyR hpiX hpiY haxB hayB hxA hyA hpis
          have hmapS := result_map_done_spec hmap
          intro r' e1' hc; cases hc
          refine ⟨G1, hp1, ?_⟩
          cases r1 with
          | Err _ => rw [hmapS]; exact hpisPost
          | Ok b1 => rw [hmapS]; exact hpisPost
    clear hs1
    cases s1 with
    | inr p1 =>
      rcases p1 with ⟨r', e1⟩
      obtain ⟨G1, hp1, hP⟩ := hs1Spec r' e1 rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G1, hp1, ?_⟩
      cases r' with
      | Err _ => assumption
      | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
    | inl _ =>
      -- Stage 2: `has_nat_predecessor x && has_nat_predecessor y`
      obtain ⟨bPredX, hbPredX, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hs2Spec :
          (∀ r' e2, s2 = .inr (r', e2) →
            ∃ G2, EnginePost W G Δ en e2 G2 ∧
              match r' with
              | .Err f => FailureIn W G2 Δ e2 f
              | .Ok (.Done _) | .Ok (.Unfolded _ _) => False
              | .Ok (.Next a b) =>
                ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
                  va.Below e2.d.val ∧ vb.Below e2.d.val ∧
                  UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val a) ∧
                UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val b) ∧
                  ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
                    ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                    (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                    (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
        clear h
        cases bPredX with
        | false => cases Result.ok_injective hs2; exact fun _ _ hc => by cases hc
        | true =>
          obtain ⟨bPredY, hbPredY, hs2⟩ := bind_eq_ok hs2
          cases bPredY with
          | false => cases Result.ok_injective hs2; exact fun _ _ hc => by cases hc
          | true =>
            obtain ⟨⟨px, e1⟩, hpx, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨py, e2⟩, hpy, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            obtain ⟨G1, pax, hp1, hpxR, hpredX, hpxSc, hpxUs⟩ :=
              Inv.of_nat_predecessor hinv hvw3 hxR hbPredX hpx
            obtain ⟨vw1, hvw1, hbPredY1⟩ := has_nat_predecessor_mono_cv hp1 hvw3 hbPredY
            obtain ⟨G2, pay, hp2, hpyR, hpredY, hpySc, hpyUs⟩ :=
              Inv.of_nat_predecessor hp1.inv hvw1 (hyR.mono hp1.ext) hbPredY1 hpy
            have hp12 := hp1.trans hp2
            have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
            have hG2px : G2.handles.val px = G1.handles.val px := hp2.ghost.valOrigin hpxR
            rw [hG1y] at hpyUs
            intro r' e2' hc; cases hc
            refine ⟨G2, hp12, pax, pay, hpxR.mono hp2.ext, hpyR,
              hp12.sameD.symm ▸ hpxSc en.d.val haxB, hp12.sameD.symm ▸ hpySc en.d.val hayB, ?_, ?_, ?_⟩
            · rw [hG2px]; exact hpxUs.trans usable_join_left_cv
            · exact hpyUs.trans (usable_join_right_cv hxA hyA)
            · intro Δ' _ _ hconv
              rcases hconv with hc | hc
              · exact .inl (.convNatPred (dir := true) hpredX hpredY (fun _ => hc) (fun hf => by cases hf))
              · exact .inl (.convNatPred (dir := false) hpredX hpredY (fun hf => by cases hf) (fun _ => hc))
      clear hs2
      cases s2 with
      | inr p2 =>
        rcases p2 with ⟨r', e2⟩
        obtain ⟨G2, hp2, hP⟩ := hs2Spec r' e2 rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G2, hp2, ?_⟩
        cases r' with
        | Err _ => assumption
        | Ok st => cases st with | Done _ => exact False.elim hP | Next _ _ => exact hP | Unfolded _ _ => exact False.elim hP
      | inl _ =>
        -- Stage 3: `nat_zero x && nat_zero y`
        obtain ⟨bZ1, hbZ1, h⟩ := bind_eq_ok h
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        have hs3Spec :
            ∀ r' e1, s3 = .inr (r', e1) →
              e1 = en ∧ r' = .Ok (.Done true) ∧ NatZeroV W ax ∧ NatZeroV W ay := by
          clear h
          cases bZ1 with
          | false => cases Result.ok_injective hs3; exact fun _ _ hc => by cases hc
          | true =>
            obtain ⟨bZ2, hbZ2, hs3⟩ := bind_eq_ok hs3
            cases bZ2 with
            | false => cases Result.ok_injective hs3; exact fun _ _ hc => by cases hc
            | true =>
              cases Result.ok_injective hs3
              intro r' e1 hc; cases hc
              exact ⟨rfl, rfl, view_nat_zero_spec hinv hvw3 hxR hbZ1, view_nat_zero_spec hinv hvw3 hyR hbZ2⟩
        clear hs3
        cases s3 with
        | inr p3 =>
          rcases p3 with ⟨r', e1⟩
          obtain ⟨rfl, rfl, hzX, hzY⟩ := hs3Spec r' e1 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.convNatZero hzX hzY)⟩
        | inl _ =>
          -- Stage 4: neutrals fast path (`same_head` + `conv_spines`, or `Proj` congruence)
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨neutrals, _, h⟩ := bind_eq_ok h
          obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
          have hs4Spec :
              (∀ e1, s4 = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
              (∀ r' e1, s4 = .inr (r', e1) →
                ∃ G1, EnginePost W G Δ en e1 G1 ∧
                  match r' with
                  | .Err f => FailureIn W G1 Δ e1 f
                  | .Ok (.Done b) =>
                    b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                  | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
            clear h
            cases neutrals with
            | false =>
              cases Result.ok_injective hs4
              exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨bRed, _, hs4⟩ := bind_eq_ok hs4
              cases bRed with
              | true =>
                cases Result.ok_injective hs4
                exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
              | false =>
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨bStuck, _, hs4⟩ := bind_eq_ok hs4
                cases bStuck with
                | true =>
                  cases Result.ok_injective hs4
                  exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
                | false =>
                  obtain ⟨⟨bSH, e1⟩, hsh, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨hp1, hshSound⟩ := Inv.of_same_head hinv hxR hyR hsh
                  obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
                  have hs5Spec := convStep_sameHead_spec ih hp1 hshSound hxR hyR haxB hayB hxA hyA hs5
                  clear hs5
                  cases s5 with
                  | inr p5 =>
                    rcases p5 with ⟨r', e2⟩
                    cases Result.ok_injective hs4
                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact hs5Spec.2 r' e2 rfl)⟩
                  | inl e2 =>
                    obtain ⟨G2, hp2⟩ := hs5Spec.1 e2 rfl
                    exact projectionTrial_spec ih hp2 hxR hyR haxB hayB hxA hyA hs4
          clear hs4
          cases s4 with
          | inr p4 =>
            rcases p4 with ⟨r', e1⟩
            obtain ⟨G1, hp1, hP⟩ := hs4Spec.2 r' e1 rfl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G1, hp1, ?_⟩
            cases r' with
            | Err _ => assumption
            | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
          | inl e1 =>
            obtain ⟨G1, hp1⟩ := hs4Spec.1 e1 rfl
            have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
            have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
            obtain ⟨_, hview, h⟩ := bind_eq_ok h
            simp only [hview, bind_ok] at h
            obtain ⟨b4, _, h⟩ := bind_eq_ok h
            have finish : ∀ {fn}, ConvStepSpec W fn → fn e1 x y unfolded = ok (r, en') →
                ∃ G2, EnginePost W G Δ en en' G2 ∧ ConvStepPost W G Δ en' x y ax ay r G2 := by
              intro fn spec run
              obtain ⟨_, result, step⟩ := spec hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
                (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
                (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) run
              exact conv_step_post_mono hxR hyR hp1 result step
            cases b4 with
            | true => exact finish ih.conv_delta h
            | false =>
              obtain ⟨b5, _, h⟩ := bind_eq_ok h
              cases b5 with
              | true => exact finish ih.conv_delta h
              | false => exact finish ih.conv_cold h

/-! ### 4. `conv_inner.closure` -/

theorem conv_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvClosureSpec W
      (Proof.Core.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once
        (Proof.Core.body fs)) := by
  unfold ConvClosureSpec
  intro G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.body] at h
  exact ih.conv_step hinv hxR hyR haxB hayB hxA hyA h

/-! ### 5. `conv_types` -/

theorem conv_types_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv_types (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_types.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_types.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := (v_eq_iff_cv hb).mp rfl
    subst hxy
    have haEq : ax = ay := Reads.functional hxR hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    exact ih.conv hinv hxR hyR haxB hayB hxA hyA h

end Layered.Nbe.Physical


/-! ### Pure-member (`MBody`) replay of the 7 conversion members -/

namespace Layered.Nbe.Physical.PureTrial

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Oracle :=
  ∀ i, In i → Core pureSignature (Out i)

/-! #### 1. `conv_cold` -/

private noncomputable abbrev convColdMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.member

private abbrev ColdStage := nbe.Engine ⊕ (core.result.Result nbe.Step nbe.Fail × nbe.Engine)

private noncomputable def coldString (en : nbe.Engine) (v : nbe.V) (next : nbe.V → nbe.Step) :
    MBody pureSignature _ In Out ColdStage :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index (en, v)).bind fun a =>
    core.result.Result.casesOn a.1
      (fun opt => Option.casesOn opt (MBody.lift (ok (.inl a.2))) fun val =>
        (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index (a.2, val)).bind fun result =>
          MBody.lift (let (r, en') := result
            match r with
            | .Ok v' => ok (.inr (.Ok (next v'), en'))
            | .Err f => ok (.inr (.Err f, en'))))
      (fun f => MBody.lift (ok (.inr (.Err f, a.2))))

private theorem coldString_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    {G1 Δ e1 v eStr} {qPi qS : Cursor pureSignature} {s : ColdStage}
    (next : nbe.V → nbe.Step) (hqPi : AllReplies (LegalReply cl own) qPi)
    (hinv : Inv W G1 Δ e1) (reading : ReadsVal (EngineRd e1) v (.str eStr))
    (hs : (coldString e1 v next).evalWith cc (coldString e1 v next).entry qPi = ok (s, qS)) :
    AllReplies (LegalReply cl own) qS ∧
    (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G1 Δ e1 e2 G2) ∧
    (∀ r e2, s = .inr (r, e2) → ∃ G2, EnginePost W G1 Δ e1 e2 G2 ∧
      match r with
      | .Err f => FailureIn W G2 Δ e2 f
      | .Ok step => ∃ v' vc vc', step = next v' ∧ ReadsVal (EngineRd e2) v' vc' ∧
          vc'.Below e2.d.val ∧ UsableBy .independent (G2.handles.val v') ∧
          Evidence W G2.locals .independent (.strCtor (.str eStr) vc) ∧
          Evidence W G2.locals .independent (.whnf vc vc')) := by
  unfold coldString at hs
  obtain ⟨⟨r1, e2⟩, qSc, hsc, hs⟩ := bind_call_ok hs
  have hqSc : AllReplies (LegalReply cl own) qSc := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsc; exact allReplies_suffix hqPi
  obtain ⟨G2, hp2, hscPost⟩ := hStrCtor qPi hqPi hinv reading (atCursor_of hsc)
  cases r1 with
  | Err _ =>
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    exact ⟨hqSEq ▸ hqSc, (fun _ hc => by cases hc),
      (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
  | Ok optC =>
    cases optC with
    | none =>
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      exact ⟨hqSEq ▸ hqSc, (fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
    | some cV =>
      obtain ⟨vc, hvcR, hvcCl, hG2c, hscEv⟩ := hscPost
      obtain ⟨⟨r2, e3⟩, qWh, hwh, hs⟩ := bind_call_ok hs
      have hqWh : AllReplies (LegalReply cl own) qWh := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh; exact allReplies_suffix hqSc
      obtain ⟨G3, hp3, hwhPost⟩ := hWhnf qSc hqSc hp2.inv hvcR (hvcCl _)
        (by rw [hG2c]; trivial) (atCursor_of hwh)
      have hp23 := hp2.trans hp3
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases r2 with
      | Err _ =>
        cases Result.ok_injective hs'
        exact ⟨hqSEq ▸ hqWh, (fun _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G3, hp23, (by assumption)⟩)⟩
      | Ok val2 =>
        cases Result.ok_injective hs'
        obtain ⟨vc', hvc'R, hvc'Sc, hvc'Us, hwhEv⟩ := hwhPost
        rw [hG2c] at hvc'Us hwhEv
        refine ⟨hqSEq ▸ hqWh, (fun _ hc => by cases hc), fun _ _ hc => ?_⟩
        cases hc
        exact ⟨G3, hp23, val2, vc, vc', rfl, hvc'R, hvc'Sc _ (hvcCl _), hvc'Us,
          Evidence.mono_locals hp3.ghost.locals hscEv, hwhEv⟩

private abbrev ColdRun := MBody pureSignature _ In Out ColdStage

private noncomputable def coldDone (test : MBody pureSignature _ In Out
    (core.result.Result Bool nbe.Fail × nbe.Engine)) : ColdRun :=
  test.bind fun a => MBody.lift (let (r, en) := a
    do
      let step ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r ()
      ok (.inr (step, en)))

/-- Function eta for a lambda against a neutral, and structure eta when it fails. -/
private noncomputable def coldEta (en : nbe.Engine) (lam other : nbe.V) : ColdRun :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index (en, lam, other)).bind fun a =>
    core.result.Result.casesOn (motive := fun _ => ColdRun) a.1
      (fun b => if _ : b = true then MBody.lift (ok (.inr (.Ok (.Done true), a.2)))
        else coldDone (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index (a.2, lam, other)))
      (fun e => MBody.lift (ok (.inr (.Err e, a.2))))

private noncomputable def coldNeutral (en : nbe.Engine) (x y : nbe.V) (other : nbe.Val) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (.inl en))
  nbe.Val.casesOn other (fun _ _ => skip)
    (fun _ _ _ => coldEta en y x)
    (fun _ _ _ => skip) (fun _ _ _ => skip) (fun _ => skip)
    (fun _ => (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en y)).bind fun a =>
      MBody.lift (let (r, en') := a
        match r with
        | .Ok v => ok (.inr (.Ok (.Next x v), en'))
        | .Err f => ok (.inr (.Err f, en'))))
    (fun _ => coldString en y (nbe.Step.Next x)) skip

private noncomputable def coldLam (en : nbe.Engine) (x y : nbe.V) (other : nbe.Val) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (.inl en))
  nbe.Val.casesOn other
    (fun _ _ => coldEta en x y)
    (fun _ _ _ => coldDone (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.index (en, x, y)))
    (fun _ _ _ => skip) (fun _ _ _ => skip) (fun _ => skip) (fun _ => skip) (fun _ => skip) skip

private def ColdPost (W : World) (cl : PureClosures) (own : Option InputId) (G : Ghost) (Δ : Ctx)
    (en : nbe.Engine) (x y : nbe.V) (ax ay : CVal) (q : Cursor pureSignature) (s : ColdStage) : Prop :=
  AllReplies (LegalReply cl own) q ∧
  (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
  (∀ r e2, s = .inr (r, e2) → ∃ G2, EnginePost W G Δ en e2 G2 ∧ ConvStepPost W G Δ e2 x y ax ay r G2)

private theorem cold_skip {W cl own G Δ en x y ax ay q qS s} {cc : Oracle}
    (hinv : Inv W G Δ en) (hq : AllReplies (LegalReply cl own) q)
    (hs : let body : ColdRun := MBody.lift (ok (.inl en))
          body.evalWith cc body.entry q = ok (s, qS)) :
    ColdPost W cl own G Δ en x y ax ay qS s := by
  obtain ⟨eq, mid⟩ := MBody.evalWith_lift_ok hs
  cases Result.ok_injective eq
  exact ⟨mid ▸ hq, (fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩

private theorem coldEta_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConvEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index) q (en, lam, other)))
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    {G1 Δ e1 lam other} {d : U32} {σ : CEnv} {b : U32} {h : CHead} {args : List CVal}
    {s : ColdStage} {qPi qS : Cursor pureSignature}
    (hinv : Inv W G1 Δ e1) (hqPi : AllReplies (LegalReply cl own) qPi)
    (hlR : ReadsVal (EngineRd e1) lam (.lam d σ b)) (hoR : ReadsVal (EngineRd e1) other (.neutral h args))
    (hlB : (CVal.lam d σ b).Below e1.d.val) (hoB : (CVal.neutral h args).Below e1.d.val)
    (hlA : (G1.handles.val lam).Allows Δ) (hoA : (G1.handles.val other).Allows Δ)
    (hs : (coldEta e1 lam other).evalWith cc (coldEta e1 lam other).entry qPi = ok (s, qS)) :
    AllReplies (LegalReply cl own) qS ∧ ∃ r e2, s = .inr (r, e2) ∧ ∃ G2, EnginePost W G1 Δ e1 e2 G2 ∧
      (∀ f, r = .Err f → FailureIn W G2 Δ e2 f) ∧
      (∀ step, r = .Ok step → ∃ bRes, step = .Done bRes ∧ (bRes = true →
        ConversionEvidence W G2.locals ((G1.handles.val lam).join (G1.handles.val other))
          (.lam d σ b) (.neutral h args))) := by
  unfold coldEta at hs
  obtain ⟨⟨r1, e2⟩, qE, heta, hs⟩ := bind_call_ok hs
  have hqE : AllReplies (LegalReply cl own) qE := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ heta; exact allReplies_suffix hqPi
  obtain ⟨G2, hp2, hetaPost⟩ := hConvEta qPi hqPi hinv hlR hoR hlB hoB hlA hoA (atCursor_of heta)
  cases r1 with
  | Err _ =>
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    exact ⟨hqSEq ▸ hqE, _, _, rfl, G2, hp2, fun _ hf => (by cases hf; exact hetaPost),
      fun _ hc => (by cases hc)⟩
  | Ok b1 =>
    cases b1 with
    | true =>
      replace hs := (evalWith_dite_pos (rfl : true = true)).symm.trans hs
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      exact ⟨hqSEq ▸ hqE, _, _, rfl, G2, hp2, fun _ hc => (by cases hc),
        fun _ hc => (by cases hc; exact ⟨true, rfl, fun _ => hetaPost rfl⟩)⟩
    | false =>
      replace hs := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs
      unfold coldDone at hs
      obtain ⟨⟨r3, e3⟩, qT, hse, hs⟩ := bind_call_ok hs
      have hqT : AllReplies (LegalReply cl own) qT := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hse; exact allReplies_suffix hqE
      have hG2l : G2.handles.val lam = G1.handles.val lam := hp2.ghost.valOrigin hlR
      have hG2o : G2.handles.val other = G1.handles.val other := hp2.ghost.valOrigin hoR
      obtain ⟨G3, hp3, hsePost⟩ := hConvStructEta qE hqE hp2.inv (hlR.mono hp2.ext) (hoR.mono hp2.ext)
        (by rw [hp2.sameD]; exact hlB) (by rw [hp2.sameD]; exact hoB)
        (by rw [hG2l]; exact hlA) (by rw [hG2o]; exact hoA) (atCursor_of hse)
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      obtain ⟨r4, hmap, hs'⟩ := bind_eq_ok hs'
      cases Result.ok_injective hs'
      have hmapS := result_map_done_spec hmap
      rw [hG2l, hG2o] at hsePost
      refine ⟨hqSEq ▸ hqT, _, _, rfl, G3, hp2.trans hp3, fun f hf => ?_, fun step hst => ?_⟩
      · cases r3 with
        | Err _ => rw [hmapS] at hf; cases hf; exact hsePost
        | Ok _ => rw [hmapS] at hf; cases hf
      · cases r3 with
        | Err _ => rw [hmapS] at hst; cases hst
        | Ok b3 => rw [hmapS] at hst; cases hst; exact ⟨b3, rfl, hsePost⟩

private theorem coldNeutral_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNatCtorSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (res, mid) →
        nbe.Engine.nat_constructor en v = ok res)
    (hConvEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index) q (en, lam, other)))
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    {G1 Δ e1 x y ax ay v2 hx1 spx1} {s : ColdStage} {qPi qS : Cursor pureSignature}
    (hinv : Inv W G1 Δ e1) (hqPi : AllReplies (LegalReply cl own) qPi)
    (hxR1 : ReadsVal (EngineRd e1) x ax) (hyR1 : ReadsVal (EngineRd e1) y ay)
    (haxB : ax.Below e1.d.val) (hayB : ay.Below e1.d.val)
    (hxA : (G1.handles.val x).Allows Δ) (hyA : (G1.handles.val y).Allows Δ)
    (hslotX : (EngineRd e1).slotVal x = some (.Neutral hx1 spx1))
    (hslotY : (EngineRd e1).slotVal y = some v2)
    (hs : (coldNeutral e1 x y v2).evalWith cc (coldNeutral e1 x y v2).entry qPi = ok (s, qS)) :
    ColdPost W cl own G1 Δ e1 x y ax ay qS s := by
  unfold coldNeutral at hs
  cases v2 with
  | Lam d2 env2 body2 =>
    obtain ⟨ch1, args1, rfl⟩ := hxR1.neutral_shape hslotX
    obtain ⟨σ2, rfl⟩ := hyR1.lam_shape hslotY
    obtain ⟨hqS, r', e2', rfl, G2, hp2, hErr, hOk⟩ :=
      coldEta_spec hpre hConvEta hConvStructEta hinv hqPi hyR1 hxR1 hayB haxB hyA hxA hs
    refine ⟨hqS, (fun _ hc => by cases hc), fun r e2 hc => ?_⟩
    cases hc
    refine ⟨G2, hp2, ?_⟩
    cases r' with
    | Err f => exact hErr f rfl
    | Ok step =>
      obtain ⟨bRes, rfl, hb⟩ := hOk step rfl
      intro hbt
      exact conv_evidence_comm hyA hxA (hb hbt)
  | Nat _ =>
    obtain ⟨ch1, args1, rfl⟩ := hxR1.neutral_shape hslotX
    obtain ⟨k, rfl, -⟩ := hyR1.nat_shape hslotY
    obtain ⟨⟨r1, e2⟩, qNc, hncB, hs⟩ := bind_body_ok hs
    have hqNc : AllReplies (LegalReply cl own) qNc := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hncB; exact allReplies_suffix hqPi
    have hnc := hNatCtorSrc qPi e1 y hinv hqPi _ _ hncB
    obtain ⟨G2, hp2, hncPost⟩ := Inv.of_nat_constructor hinv hyR1 hnc
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs'
      exact ⟨hqSEq ▸ hqNc, (fun _ hc => by cases hc),
        (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
    | Ok val1 =>
      cases Result.ok_injective hs'
      obtain ⟨vc, hvcR, hvcCl, hG2v, hncW⟩ := hncPost
      refine ⟨hqSEq ▸ hqNc, (fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
      cases hc
      have hG2x : G2.handles.val x = G1.handles.val x := hp2.ghost.valOrigin hxR1
      refine ⟨G2, hp2, .neutral ch1 args1, vc, hxR1.mono hp2.ext, hvcR,
        hp2.sameD.symm ▸ haxB, hvcCl _, ?_, ?_, ?_⟩
      · rw [hG2x]; exact usable_join_left_cv
      · rw [hG2v]; exact fun _ _ => trivial
      · intro Δ' _ _ hconv
        rcases hconv with h1 | h1
        · exact .inl (.convNatR hncW h1)
        · exact .inr (.convNatL hncW h1)
  | Str eStr =>
    obtain ⟨ch1, args1, rfl⟩ := hxR1.neutral_shape hslotX
    have hayEq := hyR1.str_shape hslotY
    subst hayEq
    obtain ⟨legal, keep, finish⟩ := coldString_spec hpre hStrCtor hWhnf (nbe.Step.Next x)
      hqPi hinv hyR1 (s := s) (qS := qS) hs
    refine ⟨legal, keep, fun r' e2' hc => ?_⟩
    obtain ⟨G3, hp23, post⟩ := finish _ _ hc
    cases r' with
    | Err _ => exact ⟨G3, hp23, post⟩
    | Ok step =>
      obtain ⟨val2, vc, vc', rfl, hvc'R, hvc'Sc, hvc'Us, hscEv, hwhEv⟩ := post
      have hG3x : G3.handles.val x = G1.handles.val x := hp23.ghost.valOrigin hxR1
      refine ⟨G3, hp23, .neutral ch1 args1, vc', hxR1.mono hp23.ext, hvc'R,
        hp23.sameD.symm ▸ haxB, hvc'Sc, ?_, ?_, ?_⟩
      · rw [hG3x]; exact usable_join_left_cv
      · exact fun Δ' _ => hvc'Us Δ' trivial
      · intro Δ' hext _ hconv
        have hsc0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.strCtor (.str eStr) vc) :=
          hscEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
        have hwh0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.whnf vc vc') :=
          hwhEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
        have hsc' := hsc0.mono_locals (L' := Δ'.locals) hext
        have hwh' := hwh0.mono_locals (L' := Δ'.locals) hext
        rcases hconv with h1 | h1
        · exact .inl (.convStrR hsc' hwh' h1)
        · exact .inr (.convStrL hsc' hwh' h1)
  | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Unused => exact cold_skip hinv hqPi hs

private theorem coldLam_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConvEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index) q (en, lam, other)))
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    (hConvLams : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.index) q (en, x, y)))
    {G1 Δ e1 x y ax ay v2 d1 env1 body1} {s : ColdStage} {qPi qS : Cursor pureSignature}
    (hinv : Inv W G1 Δ e1) (hqPi : AllReplies (LegalReply cl own) qPi)
    (hxR1 : ReadsVal (EngineRd e1) x ax) (hyR1 : ReadsVal (EngineRd e1) y ay)
    (haxB : ax.Below e1.d.val) (hayB : ay.Below e1.d.val)
    (hxA : (G1.handles.val x).Allows Δ) (hyA : (G1.handles.val y).Allows Δ)
    (hslotX : (EngineRd e1).slotVal x = some (.Lam d1 env1 body1))
    (hslotY : (EngineRd e1).slotVal y = some v2)
    (hs : (coldLam e1 x y v2).evalWith cc (coldLam e1 x y v2).entry qPi = ok (s, qS)) :
    ColdPost W cl own G1 Δ e1 x y ax ay qS s := by
  unfold coldLam at hs
  obtain ⟨σ1, rfl⟩ := hxR1.lam_shape hslotX
  cases v2 with
  | Neutral _ _ =>
    obtain ⟨ch2, args2, rfl⟩ := hyR1.neutral_shape hslotY
    obtain ⟨hqS, r', e2', rfl, G2, hp2, hErr, hOk⟩ :=
      coldEta_spec hpre hConvEta hConvStructEta hinv hqPi hxR1 hyR1 haxB hayB hxA hyA hs
    refine ⟨hqS, (fun _ hc => by cases hc), fun r e2 hc => ?_⟩
    cases hc
    refine ⟨G2, hp2, ?_⟩
    cases r' with
    | Err f => exact hErr f rfl
    | Ok step =>
      obtain ⟨bRes, rfl, hb⟩ := hOk step rfl
      exact hb
  | Lam d2 env2 body2 =>
    obtain ⟨σ2, rfl⟩ := hyR1.lam_shape hslotY
    obtain ⟨⟨r1, e2⟩, qL, hlam, hs⟩ := bind_call_ok hs
    have hqL : AllReplies (LegalReply cl own) qL := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hlam; exact allReplies_suffix hqPi
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    obtain ⟨r2, hmap, hs'⟩ := bind_eq_ok hs'
    cases Result.ok_injective hs'
    obtain ⟨G2, hp2, hlamPost⟩ := hConvLams qPi hqPi hinv hxR1 hyR1 trivial trivial
      (haxB) (hayB)
      (hxA) (hyA) (atCursor_of hlam)
    have hmapS := result_map_done_spec hmap
    refine ⟨hqSEq ▸ hqL, (fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
    cases hc
    refine ⟨G2, hp2, ?_⟩
    cases r1 with
    | Err _ => rw [hmapS]; exact hlamPost
    | Ok b1 => rw [hmapS]; exact hlamPost
  | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact cold_skip hinv hqPi hs

private noncomputable def coldCases (en : nbe.Engine) (x y : nbe.V) (v1 v2 : nbe.Val) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (.inl en))
  let onNeutral := fun (body : ColdRun) => nbe.Val.casesOn v2 (fun _ _ => body)
    (fun _ _ _ => skip) (fun _ _ _ => skip) (fun _ _ _ => skip)
    (fun _ => skip) (fun _ => skip) (fun _ => skip) skip
  nbe.Val.casesOn v1 (fun _ _ => coldNeutral en x y v2) (fun _ _ _ => coldLam en x y v2)
    (fun _ _ _ => skip) (fun _ _ _ => skip) (fun _ => skip)
    (fun _ => onNeutral ((MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en x)).bind fun a =>
      MBody.lift (let (r, en') := a
        match r with
        | .Ok v => ok (.inr (.Ok (.Next v y), en'))
        | .Err f => ok (.inr (.Err f, en')))))
    (fun _ => onNeutral (coldString en x (fun v => .Next v y))) skip

private theorem coldCases_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNatCtorSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (res, mid) →
        nbe.Engine.nat_constructor en v = ok res)
    (hConvEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index) q (en, lam, other)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hConvLams : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.index) q (en, x, y)))
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    {G1 Δ e1 x y ax ay v1 v2} {s : ColdStage} {qPi qS : Cursor pureSignature}
    (hinv : Inv W G1 Δ e1) (hqPi : AllReplies (LegalReply cl own) qPi)
    (hxR1 : ReadsVal (EngineRd e1) x ax) (hyR1 : ReadsVal (EngineRd e1) y ay)
    (haxB : ax.Below e1.d.val) (hayB : ay.Below e1.d.val)
    (hxA : (G1.handles.val x).Allows Δ) (hyA : (G1.handles.val y).Allows Δ)
    (hslotX : (EngineRd e1).slotVal x = some v1)
    (hslotY : (EngineRd e1).slotVal y = some v2)
    (hs : (coldCases e1 x y v1 v2).evalWith cc (coldCases e1 x y v1 v2).entry qPi = ok (s, qS)) :
    ColdPost W cl own G1 Δ e1 x y ax ay qS s := by
  unfold coldCases at hs
  cases v1 with
  | Neutral hx1 spx1 =>
    exact coldNeutral_spec hpre hNatCtorSrc hConvEta hConvStructEta hStrCtor hWhnf hinv hqPi hxR1 hyR1
      (haxB) (hayB) (hxA) (hyA)
      hslotX hslotY hs
  | Lam d1 env1 body1 =>
    exact coldLam_spec hpre hConvEta hConvStructEta hConvLams hinv hqPi hxR1 hyR1
      (haxB) (hayB) (hxA) (hyA)
      hslotX hslotY hs
  | Nat _ =>
    cases v2 with
    | Neutral _ _ =>
      obtain ⟨k, rfl, -⟩ := hxR1.nat_shape hslotX
      obtain ⟨ch2, args2, rfl⟩ := hyR1.neutral_shape hslotY
      obtain ⟨⟨r1, e2⟩, qNc, hncB, hs⟩ := bind_body_ok hs
      have hqNc : AllReplies (LegalReply cl own) qNc := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hncB; exact allReplies_suffix hqPi
      have hnc := hNatCtorSrc qPi e1 x hinv hqPi _ _ hncB
      obtain ⟨G2, hp2, hncPost⟩ := Inv.of_nat_constructor hinv hxR1 hnc
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs'
        exact ⟨hqSEq ▸ hqNc, (fun _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G2, hp2, (by assumption)⟩)⟩
      | Ok val1 =>
        cases Result.ok_injective hs'
        obtain ⟨vc, hvcR, hvcCl, hG2v, hncW⟩ := hncPost
        have hG2y : G2.handles.val y = G1.handles.val y := hp2.ghost.valOrigin hyR1
        refine ⟨hqSEq ▸ hqNc, (fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
        cases hc
        refine ⟨G2, hp2, vc, .neutral ch2 args2, hvcR, hyR1.mono hp2.ext,
          hvcCl _, hp2.sameD.symm ▸ hayB, ?_, ?_, ?_⟩
        · rw [hG2v]; exact fun _ _ => trivial
        · rw [hG2y]; exact usable_join_right_cv (hxA) (hyA)
        · intro Δ' _ _ hconv
          rcases hconv with h1 | h1
          · exact .inl (.convNatL hncW h1)
          · exact .inr (.convNatR hncW h1)
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact cold_skip hinv hqPi hs
  | Str eStr =>
    cases v2 with
    | Neutral _ _ =>
      have haxEq := hxR1.str_shape hslotX
      subst haxEq
      obtain ⟨ch2, args2, rfl⟩ := hyR1.neutral_shape hslotY
      obtain ⟨legal, keep, finish⟩ := coldString_spec hpre hStrCtor hWhnf (fun v => .Next v y)
        hqPi hinv hxR1 (s := s) (qS := qS) hs
      refine ⟨legal, keep, fun r' e2' hc => ?_⟩
      obtain ⟨G3, hp23, post⟩ := finish _ _ hc
      cases r' with
      | Err _ => exact ⟨G3, hp23, post⟩
      | Ok step =>
        obtain ⟨val2, vc, vc', rfl, hvc'R, hvc'Sc, hvc'Us, hscEv, hwhEv⟩ := post
        have hG3y : G3.handles.val y = G1.handles.val y := hp23.ghost.valOrigin hyR1
        refine ⟨G3, hp23, vc', .neutral ch2 args2, hvc'R, hyR1.mono hp23.ext,
          hvc'Sc, hp23.sameD.symm ▸ hayB, ?_, ?_, ?_⟩
        · exact fun Δ' _ => hvc'Us Δ' trivial
        · rw [hG3y]; exact usable_join_right_cv (hxA) (hyA)
        · intro Δ' hext _ hconv
          have hsc0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.strCtor (.str eStr) vc) :=
            hscEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
          have hwh0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.whnf vc vc') :=
            hwhEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
          have hsc' := hsc0.mono_locals (L' := Δ'.locals) hext
          have hwh' := hwh0.mono_locals (L' := Δ'.locals) hext
          rcases hconv with h1 | h1
          · exact .inl (.convStrL hsc' hwh' h1)
          · exact .inr (.convStrR hsc' hwh' h1)
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact cold_skip hinv hqPi hs
  | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Unused => exact cold_skip hinv hqPi hs

private abbrev StepRun := MBody pureSignature _ In Out
  (core.result.Result nbe.Step nbe.Fail × nbe.Engine)

private noncomputable def coldFallback (en : nbe.Engine) (x y : nbe.V) : StepRun :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index (en, x, y)).bind fun a =>
    core.result.Result.casesOn a.1
      (fun b => if _ : b = true then MBody.lift (ok (.Ok (.Done true), a.2))
        else (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index (a.2, y, x)).bind fun a =>
          core.result.Result.casesOn a.1
            (fun b => if _ : b = true then MBody.lift (ok (.Ok (.Done true), a.2))
              else (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.index (a.2, x, y)).bind fun a =>
                MBody.lift (let (r, en') := a
                  do
                    let step ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r ()
                    ok (step, en')))
            (fun f => MBody.lift (ok (.Err f, a.2))))
      (fun f => MBody.lift (ok (.Err f, a.2)))

private theorem coldFallback_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    (hConvUnit : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.index) q (en, x, y)))
    {G G2 Δ en e2 en' x y ax ay r qS rest}
    (hp12 : EnginePost W G Δ en e2 G2) (hqS : AllReplies (LegalReply cl own) qS)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (h_after_s : (coldFallback e2 x y).evalWith cc (coldFallback e2 x y).entry qS = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  unfold coldFallback at h_after_s
  have hxR2 : ReadsVal (EngineRd e2) x ax := hxR.mono hp12.ext
  have hyR2 : ReadsVal (EngineRd e2) y ay := hyR.mono hp12.ext
  have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
  have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
  obtain ⟨⟨r1, e3⟩, qSe1, hse1, h_after_se1⟩ := bind_call_ok h_after_s
  have hqSe1 : AllReplies (LegalReply cl own) qSe1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hse1; exact allReplies_suffix hqS
  obtain ⟨G3, hp3, hse1Post⟩ := hConvStructEta qS hqS hp12.inv hxR2 hyR2
    (hp12.sameD.symm ▸ haxB) (hp12.sameD.symm ▸ hayB)
    (hG2x.symm ▸ hxA) (hG2y.symm ▸ hyA) (atCursor_of hse1)
  have hp13 := hp12.trans hp3
  cases r1 with
  | Err _ =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_se1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G3, hp13, (by assumption)⟩
  | Ok b1 =>
    cases b1 with
    | true =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_se1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      have hev := hse1Post rfl
      rw [hG2x, hG2y] at hev
      exact ⟨G3, hp13, fun _ => hev⟩
    | false =>
      have hxR3 : ReadsVal (EngineRd e3) x ax := hxR.mono hp13.ext
      have hyR3 : ReadsVal (EngineRd e3) y ay := hyR.mono hp13.ext
      have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
      have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
      obtain ⟨⟨r2, e4⟩, qSe2, hse2, h_after_se2⟩ := bind_call_ok h_after_se1
      have hqSe2 : AllReplies (LegalReply cl own) qSe2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hse2; exact allReplies_suffix hqSe1
      obtain ⟨G4, hp4, hse2Post⟩ := hConvStructEta qSe1 hqSe1 hp3.inv hyR3 hxR3
        (hp13.sameD.symm ▸ hayB) (hp13.sameD.symm ▸ haxB)
        (hG3y.symm ▸ hyA) (hG3x.symm ▸ hxA) (atCursor_of hse2)
      have hp14 := hp13.trans hp4
      cases r2 with
      | Err _ =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_se2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G4, hp14, (by assumption)⟩
      | Ok b2 =>
        cases b2 with
        | true =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_se2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          have hev := hse2Post rfl
          rw [hG3x, hG3y] at hev
          exact ⟨G4, hp14, fun _ => conv_evidence_comm hyA hxA hev⟩
        | false =>
          have hxR4 : ReadsVal (EngineRd e4) x ax := hxR.mono hp14.ext
          have hyR4 : ReadsVal (EngineRd e4) y ay := hyR.mono hp14.ext
          have hG4x : G4.handles.val x = G.handles.val x := hp14.ghost.valOrigin hxR
          have hG4y : G4.handles.val y = G.handles.val y := hp14.ghost.valOrigin hyR
          obtain ⟨⟨r3, e5⟩, _, hcu, h_after_cu⟩ := bind_call_ok h_after_se2
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_cu
          obtain ⟨r4, hmap, h'⟩ := bind_eq_ok h'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          obtain ⟨G5, hp5, hcuPost⟩ := hConvUnit qSe2 hqSe2 hp4.inv hxR4 hyR4
            (hp14.sameD.symm ▸ haxB) (hp14.sameD.symm ▸ hayB)
            (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) (atCursor_of hcu)
          have hmapS := result_map_done_spec hmap
          refine ⟨G5, hp14.trans hp5, ?_⟩
          cases r3 with
          | Err e =>
            have hr4 : r4 = .Err e := hmapS
            subst hr4
            assumption
          | Ok b3 =>
            rw [hmapS]; intro hb3
            have hev := hcuPost hb3
            rw [hG4x, hG4y] at hev
            exact hev

/-- `infer_for_conv_step` over the twin's pure member. -/
theorem infer_for_conv_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, x))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferForConvSpec W (fun en x =>
        atCursor (fun arg =>
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_for_conv.member arg).evalWith cc
            (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_for_conv.member arg).entry) q (en, x)) := by
  unfold InferForConvSpec
  intro q hleg G Δ en en' x ax r hinv hxR haxB hxA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_for_conv.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r0, e1⟩, _, hvt, h⟩ := bind_call_ok h
  obtain ⟨G1, hp1, hvtP⟩ := hValType q hleg hinv hxR haxB hxA (atCursor_of hvt)
  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
  cases r0 with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G1, hp1, trivial⟩
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G1, hp1, hvtP⟩

private theorem coldAfterPi_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNatCtorSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (res, mid) →
        nbe.Engine.nat_constructor en v = ok res)
    (hConvEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index) q (en, lam, other)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en s =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, s)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hConvLams : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.index) q (en, x, y)))
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    (hConvUnit : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.index) q (en, x, y)))
    {G G4 : Ghost} {Δ : Ctx} {en e4 en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {v1 v2 : nbe.Val} {s : Sum nbe.Engine (core.result.Result nbe.Step nbe.Fail × nbe.Engine)}
    {r : core.result.Result nbe.Step nbe.Fail} {qPi qS rest : Cursor pureSignature}
    (hp34 : EnginePost W G Δ en e4 G4)
    (hqPi : AllReplies (LegalReply cl own) qPi)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hslotX : (EngineRd e4).slotVal x = some v1)
    (hslotY : (EngineRd e4).slotVal y = some v2)
    (hs : (coldCases e4 x y v1 v2).evalWith cc (coldCases e4 x y v1 v2).entry qPi = ok (s, qS))
    (h_after_s : ((Sum.casesOn s (fun e5 => coldFallback e5 x y) (fun p => MBody.lift (ok p))) : StepRun).evalWith cc
      ((Sum.casesOn s (fun e5 => coldFallback e5 x y) (fun p => MBody.lift (ok p))) : StepRun).entry qS =
      ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  have hxR4 : ReadsVal (EngineRd e4) x ax := hxR.mono hp34.ext
  have hyR4 : ReadsVal (EngineRd e4) y ay := hyR.mono hp34.ext
  have hG4x : G4.handles.val x = G.handles.val x := hp34.ghost.valOrigin hxR
  have hG4y : G4.handles.val y = G.handles.val y := hp34.ghost.valOrigin hyR
  have hsSpec := coldCases_spec hpre hNatCtorSrc hConvEta hStrCtor hWhnf hConvLams hConvStructEta
    hp34.inv hqPi hxR4 hyR4 (hp34.sameD.symm ▸ haxB) (hp34.sameD.symm ▸ hayB)
    (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hslotX hslotY (qS := qS) (s := s) hs
  obtain ⟨hqS, hsSpec1, hsSpec2⟩ := hsSpec
  cases s with
  | inr p =>
    rcases p with ⟨r', e5⟩
    obtain ⟨G5, hp5, hpost⟩ := hsSpec2 r' e5 rfl
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact conv_step_post_mono hxR hyR hp34 hp5 hpost
  | inl e5 =>
    obtain ⟨G5, hp5⟩ := hsSpec1 e5 rfl
    have hp35 := hp34.trans hp5
    exact coldFallback_spec hpre hConvStructEta hConvUnit hp35 hqS hxR hyR haxB hayB hxA hyA
      (rest := rest) h_after_s

private noncomputable def coldStage2 (e1 : nbe.Engine) (x y : nbe.V) (unfolded : Bool) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (Sum.inl e1))
  if _ : unfolded = true then
    (MBody.lift e1.view).bind fun v4 =>
    (MBody.lift (v4.val x)).bind fun v5 =>
    (MBody.lift e1.view).bind fun v6 =>
    (MBody.lift (v6.val y)).bind fun v7 =>
    nbe.Val.casesOn v5
      (fun h spx =>
        nbe.Val.casesOn v7
          (fun h1 spy =>
            nbe.Head.casesOn h
              (fun _ _ => skip) (fun _ => skip) (fun _ _ => skip) (fun _ _ _ => skip)
              (fun fx =>
                nbe.Head.casesOn h1
                  (fun _ _ => skip) (fun _ => skip) (fun _ _ => skip) (fun _ _ _ => skip)
                  (fun fy =>
                    (MBody.lift e1.view).bind fun v8 =>
                    (MBody.lift (v8.spine_len spx)).bind fun i =>
                    (MBody.lift e1.view).bind fun v9 =>
                    (MBody.lift (v9.spine_len spy)).bind fun i1 =>
                    if _ : i = i1 then
                      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (e1, fx, fy)).bind fun a =>
                      core.result.Result.casesOn a.1
                        (fun val =>
                          if _ : val = true then
                            (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index (a.2, x, y)).bind fun a1 =>
                            MBody.lift (let (r1, self4) := a1; match r1 with
                              | core.result.Result.Ok val1 =>
                                if val1 = true then ok (Sum.inr (core.result.Result.Ok (nbe.Step.Done true), self4))
                                else ok (Sum.inl self4)
                              | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self4)))
                          else MBody.lift (ok (Sum.inl a.2)))
                        (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, a.2))))
                    else skip)
                  (fun _ _ _ => skip))
              (fun _ _ _ => skip))
          (fun _ _ _ => skip) (fun _ _ _ => skip) (fun _ _ _ => skip)
          (fun _ => skip) (fun _ => skip) (fun _ => skip) skip)
      (fun _ _ _ => skip) (fun _ _ _ => skip) (fun _ _ _ => skip)
      (fun _ => skip) (fun _ => skip) (fun _ => skip) skip
  else skip

private theorem coldStage2_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    {G : Ghost} {Δ : Ctx} {en e1 : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {unfolded : Bool}
    {s2 : ColdStage} {q1 q2 : Cursor pureSignature}
    (hp1 : EnginePost W G Δ en e1 G)
    (hq1 : AllReplies (LegalReply cl own) q1)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hs2 : (coldStage2 e1 x y unfolded).evalWith cc (coldStage2 e1 x y unfolded).entry q1 = ok (s2, q2)) :
    (∀ e2, s2 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
    (∀ r' e2, s2 = .inr (r', e2) →
      ∃ G2, EnginePost W G Δ en e2 G2 ∧ ConvStepPost W G Δ e2 x y ax ay r' G2) := by
  unfold coldStage2 at hs2
  have hKeepS1 : (MBody.lift (ok (Sum.inl e1))).evalWith cc
      (MBody.lift (ok (Sum.inl e1))).entry q1 = ok (s2, q2) →
      (∀ e2, s2 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
      (∀ r' e2, s2 = .inr (r', e2) →
        ∃ G2, EnginePost W G Δ en e2 G2 ∧ ConvStepPost W G Δ e2 x y ax ay r' G2) := fun hhs => by
    obtain ⟨hhs', _⟩ := MBody.evalWith_lift_ok hhs
    cases Result.ok_injective hhs'
    exact ⟨(fun _ hc => by cases hc; exact ⟨G, hp1⟩), (fun _ _ hc => by cases hc)⟩
  cases unfolded with
  | false => exact hKeepS1 ((evalWith_dite_neg (by decide)).symm.trans hs2)
  | true =>
    replace hs2 := (evalWith_dite_pos rfl).symm.trans hs2
    obtain ⟨vw2, hvw2, hs2⟩ := bind_lift_ok hs2
    obtain ⟨v2x, hv2x, hs2⟩ := bind_lift_ok hs2
    obtain ⟨vw2a, hvw2a, hs2⟩ := bind_lift_ok hs2
    have hvw2aEq : vw2a = vw2 := Result.ok_injective (hvw2a.symm.trans hvw2)
    subst vw2a
    obtain ⟨v2y, hv2y, hs2⟩ := bind_lift_ok hs2
    have hslotX1 := view_val_slot hvw2 hv2x
    have hslotY1 := view_val_slot hvw2 hv2y
    cases v2x with
    | Neutral hdx spx =>
      cases v2y with
      | Neutral hdy spy =>
        cases hdx with
        | Stuck fx =>
          cases hdy with
          | Stuck fy =>
            obtain ⟨_, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨iL1, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨iL2, _, hs2⟩ := bind_lift_ok hs2
            by_cases hiEq : iL1 = iL2
            · replace hs2 := (evalWith_dite_pos hiEq).symm.trans hs2
              obtain ⟨vfx, xs, rfl, hfxR, hfxUs, hfxB⟩ :=
                stuck_head_info_cv hp1.inv hslotX1 (hxR.mono hp1.ext)
              obtain ⟨vfy, ys, rfl, hfyR, hfyUs, hfyB⟩ :=
                stuck_head_info_cv hp1.inv hslotY1 (hyR.mono hp1.ext)
              obtain ⟨⟨r1, e3⟩, qCv, hcvF, hs2⟩ := bind_call_ok hs2
              have hqCv : AllReplies (LegalReply cl own) qCv := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcvF; exact allReplies_suffix hq1
              obtain ⟨G3, hp3, hcvFPost⟩ := hConv q1 hq1 hp1.inv hfxR hfyR
                (hfxB (hp1.sameD.symm ▸ haxB)) (hfyB (hp1.sameD.symm ▸ hayB))
                (hfxUs Δ hxA) (hfyUs Δ hyA) (atCursor_of hcvF)
              have hp13 := hp1.trans hp3
              cases r1 with
              | Err _ =>
                obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
                cases Result.ok_injective hs2'
                exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp13, (by assumption)⟩)⟩
              | Ok b1 =>
                cases b1 with
                | false =>
                  obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg (by decide)).symm.trans hs2)
                  cases Result.ok_injective hs2'
                  exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp13⟩), (fun _ _ hc => by cases hc)⟩
                | true =>
                  replace hs2 := (evalWith_dite_pos rfl).symm.trans hs2
                  have hfConv := hcvFPost rfl
                  have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
                  have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
                  obtain ⟨⟨r2, e4⟩, _, hcs, hs2⟩ := bind_call_ok hs2
                  obtain ⟨G4, hp4, hcsPost⟩ := hConvSpines qCv hqCv hp13.inv
                    (hxR.mono hp13.ext) (hyR.mono hp13.ext)
                    (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
                    (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) (atCursor_of hcs)
                  have hp14 := hp13.trans hp4
                  obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
                  cases r2 with
                  | Err _ =>
                    cases Result.ok_injective hs2'
                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp14, (by assumption)⟩)⟩
                  | Ok b2 =>
                    cases b2 with
                    | false =>
                      cases Result.ok_injective hs2'
                      exact ⟨(fun _ hc => by cases hc; exact ⟨G4, hp14⟩), (fun _ _ hc => by cases hc)⟩
                    | true =>
                      cases Result.ok_injective hs2'
                      have hspEv := hcsPost rfl
                      rw [hG3x, hG3y] at hspEv
                      refine ⟨(fun _ hc => by cases hc), fun _ _ hc => ?_⟩
                      cases hc
                      refine ⟨G4, hp14, fun _ Δ' hcur hal' => ?_⟩
                      have hfC' := conv_ev_mono_cv hp4.ghost.locals hfConv Δ' hcur
                        (usable_join_pair_cv (hfxUs.trans usable_join_left_cv)
                          (hfyUs.trans (usable_join_right_cv hxA hyA)) Δ' hal')
                      have hsp' := hspEv Δ' hcur hal'
                      rcases hfC' with hF | hF
                      · exact .inl (.convStuck (dir := true) (fun _ => hF) (fun hc => by cases hc) hsp')
                      · exact .inl (.convStuck (dir := false) (fun hc => by cases hc) (fun _ => hF) hsp')
            · replace hs2 := (evalWith_dite_neg hiEq).symm.trans hs2; exact hKeepS1 hs2
          | _ => exact hKeepS1 hs2
        | _ => exact hKeepS1 hs2
      | _ => exact hKeepS1 hs2
    | _ => exact hKeepS1 hs2

/-- `conv_cold_step` over the twin's pure member. -/
theorem conv_cold_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hNatCtorSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (res, mid) →
        nbe.Engine.nat_constructor en v = ok res)
    (hCheckProjOpaqueSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).entry q = ok (res, mid) →
        nbe.Engine.check_proj_opaque en v = ok res)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hInferForConv : ∀ q, AllReplies (LegalReply cl own) q →
      InferForConvSpec W (fun en x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_for_conv.index) q (en, x)))
    (hProofIrr : ∀ q, AllReplies (LegalReply cl own) q →
      ProofIrrelevantSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.proof_irrelevant.index) q (en, x, y)))
    (hConvEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.index) q (en, lam, other)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hConvLams : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.index) q (en, x, y)))
    (hConvStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.index) q (en, x, y)))
    (hConvUnit : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (fun arg => (convColdMember arg).evalWith cc (convColdMember arg).entry) q (en, x, y, unfolded)) := by
  unfold ConvStepSpec
  intro q hleg G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convColdMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.member.eq_body] at h
  dsimp only at h
  -- Stage 0a: `check_proj_opaque` on `x`
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨bxP, _, h⟩ := bind_lift_ok h
  obtain ⟨s0, q0, hs0, h⟩ := MBody.evalWith_bind_ok h
  have hq0 : AllReplies (LegalReply cl own) q0 := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs0; exact allReplies_suffix hleg
  have hs0Spec :
      (∀ e0, s0 = .inl e0 → EnginePost W G Δ en e0 G) ∧
      (∀ r' e0, s0 = .inr (r', e0) → EnginePost W G Δ en e0 G ∧ ConvStepPost W G Δ e0 x y ax ay r' G) := by
    cases bxP with
    | false =>
      obtain ⟨hs0', _⟩ := MBody.evalWith_lift_ok hs0
      cases Result.ok_injective hs0'
      exact ⟨(fun _ hc => by cases hc; exact EnginePost.refl hinv), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨⟨rC, e0⟩, _, hcB, hs0⟩ := bind_body_ok hs0
      have hc := hCheckProjOpaqueSrc q en x hinv hleg _ _ hcB
      obtain ⟨hpC, hErrC⟩ := check_proj_opaque_spec hinv hc
      obtain ⟨hs0', _⟩ := MBody.evalWith_lift_ok hs0
      cases rC with
      | Ok _ =>
        cases Result.ok_injective hs0'
        exact ⟨(fun _ hc => by cases hc; exact hpC), (fun _ _ hc => by cases hc)⟩
      | Err eErr =>
        cases Result.ok_injective hs0'
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨hpC, hErrC eErr rfl⟩)⟩
  cases s0 with
  | inr p0 =>
    rcases p0 with ⟨r', e0⟩
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    obtain ⟨hp0, hP0⟩ := hs0Spec.2 r' e0 rfl
    exact ⟨G, hp0, hP0⟩
  | inl e0 =>
    have hp0 := hs0Spec.1 e0 rfl
    -- Stage 0b: `check_proj_opaque` on `y`
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨byP, _, h⟩ := bind_lift_ok h
    obtain ⟨s1, q1, hs1, h⟩ := MBody.evalWith_bind_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs1; exact allReplies_suffix hq0
    have hs1Spec :
        (∀ e1, s1 = .inl e1 → EnginePost W G Δ en e1 G) ∧
        (∀ r' e1, s1 = .inr (r', e1) → EnginePost W G Δ en e1 G ∧ ConvStepPost W G Δ e1 x y ax ay r' G) := by
      clear h
      cases byP with
      | false =>
        obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1'
        exact ⟨(fun _ hc => by cases hc; exact hp0), (fun _ _ hc => by cases hc)⟩
      | true =>
        obtain ⟨⟨rC, e1⟩, _, hcB, hs1⟩ := bind_body_ok hs1
        have hc := hCheckProjOpaqueSrc q0 e0 y hp0.inv hq0 _ _ hcB
        obtain ⟨hpC, hErrC⟩ := check_proj_opaque_spec hp0.inv hc
        obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
        cases rC with
        | Ok _ =>
          cases Result.ok_injective hs1'
          exact ⟨(fun _ hc => by cases hc; exact hp0.trans hpC), (fun _ _ hc => by cases hc)⟩
        | Err eErr =>
          cases Result.ok_injective hs1'
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨hp0.trans hpC, hErrC eErr rfl⟩)⟩
    cases s1 with
    | inr p1 =>
      rcases p1 with ⟨r', e1⟩
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      obtain ⟨hp1, hP1⟩ := hs1Spec.2 r' e1 rfl
      exact ⟨G, hp1, hP1⟩
    | inl e1 =>
      have hp1 := hs1Spec.1 e1 rfl
      -- Stage 0c: `if unfolded` Stuck/Stuck structural check
      obtain ⟨s2, q2, hs2, h⟩ := MBody.evalWith_bind_ok h
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs2; exact allReplies_suffix hq1
      have hs2Spec := coldStage2_spec hpre hConv hConvSpines hp1 hq1 hxR hyR haxB hayB hxA hyA hs2
      cases s2 with
      | inr p2 =>
        rcases p2 with ⟨r', e2⟩
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact hs2Spec.2 r' e2 rfl
      | inl e2 =>
        obtain ⟨G2, hp2⟩ := hs2Spec.1 e2 rfl
        -- Stage 0d: `if !unfolded` infer left stuck head
        obtain ⟨s3, q3, hs3, h⟩ := MBody.evalWith_bind_ok h
        have hq3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs3; exact allReplies_suffix hq2
        have hs3Spec :
            (∀ e3, s3 = .inl e3 → ∃ G3, EnginePost W G Δ en e3 G3) ∧
            (∀ r' e3, s3 = .inr (r', e3) →
              ∃ G3, EnginePost W G Δ en e3 G3 ∧ ConvStepPost W G Δ e3 x y ax ay r' G3) := by
          clear h
          cases unfolded with
          | true =>
            obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
            cases Result.ok_injective hs3'
            exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
          | false =>
            obtain ⟨_, _, hs3⟩ := bind_lift_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_lift_ok hs3
            obtain ⟨bSt, _, hs3⟩ := bind_lift_ok hs3
            cases bSt with
            | false =>
              obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
              cases Result.ok_injective hs3'
              exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
            | true =>
              have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
              obtain ⟨⟨rInf, e3⟩, _, hinf, hs3⟩ := bind_call_ok hs3
              obtain ⟨G3, hp3, hinfP⟩ := hInferForConv q2 hq2 hp2.inv (hxR.mono hp2.ext)
                (hp2.sameD.symm ▸ haxB) (hG2x.symm ▸ hxA) (atCursor_of hinf)
              have hp23 := hp2.trans hp3
              obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
              cases rInf with
              | Ok _ =>
                cases Result.ok_injective hs3'
                exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp23⟩), (fun _ _ hc => by cases hc)⟩
              | Err _ =>
                cases Result.ok_injective hs3'
                exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp23, hinfP⟩)⟩
        cases s3 with
        | inr p3 =>
          rcases p3 with ⟨r', e3⟩
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact hs3Spec.2 r' e3 rfl
        | inl e3 =>
          obtain ⟨G3, hp3⟩ := hs3Spec.1 e3 rfl
          have hG3x : G3.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
          have hG3y : G3.handles.val y = G.handles.val y := hp3.ghost.valOrigin hyR
          obtain ⟨⟨r0, e4⟩, qPi, hpi, h⟩ := bind_call_ok h
          have hqPi : AllReplies (LegalReply cl own) qPi := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hpi; exact allReplies_suffix hq3
          obtain ⟨G4, hp4, hpiPost⟩ := hProofIrr q3 hq3 hp3.inv (hxR.mono hp3.ext) (hyR.mono hp3.ext)
            (hp3.sameD.symm ▸ haxB) (hp3.sameD.symm ▸ hayB)
            (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) (atCursor_of hpi)
          have hp34 := hp3.trans hp4
          cases r0 with
          | Err _ =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G4, hp34, (by assumption)⟩
          | Ok opt =>
            cases opt with
            | some bPi =>
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              refine ⟨G4, hp34, fun hb => ?_⟩
              have hev := hpiPost (by rw [hb])
              rw [hG3x, hG3y] at hev
              exact hev
            | none =>
              obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
              obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
              obtain ⟨vw1a, hvw1a, h⟩ := bind_lift_ok h
              have hvw1aEq : vw1a = vw1 := Result.ok_injective (hvw1a.symm.trans hvw1)
              subst vw1a
              obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
              obtain ⟨s, qS, hs, h_after_s⟩ := MBody.evalWith_bind_ok h
              exact coldAfterPi_spec hpre hNatCtorSrc hConvEta hStrCtor hWhnf hConvLams
                hConvStructEta hConvUnit hp34 hqPi hxR hyR haxB hayB hxA hyA
                (view_val_slot hvw1 hv1) (view_val_slot hvw1 hv2) hs h_after_s

/-! #### 2. `conv_delta` -/

private noncomputable abbrev convDeltaMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.member

private noncomputable def deltaTry (en : nbe.Engine) (v : nbe.V) (next : nbe.V → nbe.Step)
    (test : Bool) : ColdRun :=
  if _ : test = true then
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index (en, v, false)).bind fun a =>
      MBody.lift (let (r, en') := a
        match r with
        | .Ok opt =>
          match opt with
          | none => ok (.inl en')
          | some v' => ok (.inr (.Ok (next v'), en'))
        | .Err f => ok (.inr (.Err f, en')))
  else MBody.lift (ok (.inl en))

private theorem deltaTryL {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v all =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, all)))
    {G G5 Δ en e5 x y ax ay s3 qIn qOut}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hp45 : EnginePost W G Δ en e5 G5) (hqPi : AllReplies (LegalReply cl own) qIn)
    (b2 : Bool)
    (hs3 : let body := deltaTry e5 x (fun v => .Unfolded v y) b2
           body.evalWith cc body.entry qIn = ok (s3, qOut)) :
    ColdPost W cl own G Δ en x y ax ay qOut s3 := by
  dsimp only [deltaTry] at hs3
  cases b2 with
  | false =>
    obtain ⟨hs3', hq3Eq⟩ := MBody.evalWith_lift_ok hs3
    cases Result.ok_injective hs3'
    exact ⟨hq3Eq ▸ hqPi, (fun _ hc => by cases hc; exact ⟨G5, hp45⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    obtain ⟨⟨r1, e6⟩, qSt, hst, hs3⟩ := bind_call_ok hs3
    have hqSt : AllReplies (LegalReply cl own) qSt := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hst; exact allReplies_suffix hqPi
    have hG5x : G5.handles.val x = G.handles.val x := hp45.ghost.valOrigin hxR
    obtain ⟨G6, hp6, hP⟩ := delta_step_L hxR hyR haxB hayB hxA hyA hp45
      (hStep qIn hqPi hp45.inv (hxR.mono hp45.ext) (hp45.sameD.symm ▸ haxB) (hG5x.symm ▸ hxA) (atCursor_of hst))
    obtain ⟨hs3', hq3Eq⟩ := MBody.evalWith_lift_ok hs3
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs3'
      exact ⟨hq3Eq ▸ hqSt, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G6, hp6, (by assumption)⟩)⟩
    | Ok opt =>
      cases opt with
      | none =>
        cases Result.ok_injective hs3'
        exact ⟨hq3Eq ▸ hqSt, (fun _ hc => by cases hc; exact ⟨G6, hp6⟩), (fun _ _ hc => by cases hc)⟩
      | some r2 =>
        cases Result.ok_injective hs3'
        exact ⟨hq3Eq ▸ hqSt, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G6, hp6, hP⟩)⟩

private theorem deltaTryR {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v all =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, all)))
    {G G6 Δ en e6 x y ax ay s4 qIn qOut}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hp6 : EnginePost W G Δ en e6 G6) (hq3 : AllReplies (LegalReply cl own) qIn)
    (b3 : Bool)
    (hs4 : let body := deltaTry e6 y (nbe.Step.Unfolded x) b3
           body.evalWith cc body.entry qIn = ok (s4, qOut)) :
    ColdPost W cl own G Δ en x y ax ay qOut s4 := by
  dsimp only [deltaTry] at hs4
  cases b3 with
  | false =>
    obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
    cases Result.ok_injective hs4'
    exact ⟨hq4Eq ▸ hq3, (fun _ hc => by cases hc; exact ⟨G6, hp6⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    obtain ⟨⟨r1, e7⟩, qSt, hst, hs4⟩ := bind_call_ok hs4
    have hqSt : AllReplies (LegalReply cl own) qSt := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hst; exact allReplies_suffix hq3
    have hG6y : G6.handles.val y = G.handles.val y := hp6.ghost.valOrigin hyR
    obtain ⟨G7, hp7, hP⟩ := delta_step_R hxR hyR haxB hayB hxA hyA hp6
      (hStep qIn hq3 hp6.inv (hyR.mono hp6.ext) (hp6.sameD.symm ▸ hayB) (hG6y.symm ▸ hyA) (atCursor_of hst))
    obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs4'
      exact ⟨hq4Eq ▸ hqSt, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G7, hp7, (by assumption)⟩)⟩
    | Ok opt =>
      cases opt with
      | none =>
        cases Result.ok_injective hs4'
        exact ⟨hq4Eq ▸ hqSt, (fun _ hc => by cases hc; exact ⟨G7, hp7⟩), (fun _ _ hc => by cases hc)⟩
      | some r2 =>
        cases Result.ok_injective hs4'
        exact ⟨hq4Eq ▸ hqSt, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G7, hp7, hP⟩)⟩

private abbrev DeltaPair := nbe.Engine × Option nbe.V × Option nbe.V
private abbrev DeltaResult := core.result.Result nbe.Step nbe.Fail × nbe.Engine
private abbrev DeltaChoice := nbe.Engine ⊕ (DeltaResult ⊕ DeltaPair)
private abbrev DeltaRun := MBody pureSignature _ In Out

private noncomputable def deltaOne (en : nbe.Engine) (v : nbe.V)
    (pair : nbe.Engine → Option nbe.V → DeltaPair) : DeltaRun DeltaChoice :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index (en, v, false)).bind fun a =>
    MBody.lift (let (r, en') := a
      match r with
      | .Ok result => ok (.inr (.inr (pair en' result)))
      | .Err f => ok (.inr (.inl (.Err f, en'))))

private noncomputable def deltaRank (en : nbe.Engine) (x y : nbe.V) (same : Bool)
    (rx ry : U8 × U32) : DeltaRun DeltaChoice :=
  if _ : same = true then MBody.lift (ok (.inl en))
  else
    (MBody.lift (Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8 core.cmp.PartialEqU32 rx ry)).bind fun eq =>
      if _ : eq = true then MBody.lift (ok (.inl en))
      else
        (MBody.lift (Pair.Insts.CoreCmpPartialOrdPair.gt core.cmp.PartialOrdU8 core.cmp.PartialOrdU32 rx ry)).bind fun gt =>
          if _ : gt = true then deltaOne en x (fun e v => (e, v, none))
          else deltaOne en y (fun e v => (e, none, v))

private noncomputable def deltaBoth (en : nbe.Engine) (x y : nbe.V) :
    DeltaRun (DeltaPair ⊕ DeltaResult) :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index (en, x, false)).bind fun a =>
    core.result.Result.casesOn a.1
      (fun sx =>
        (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index (a.2, y, false)).bind fun b =>
          MBody.lift (let (r, en') := b
            match r with
            | .Ok sy => ok (.inl (en', sx, sy))
            | .Err f => ok (.inr (.Err f, en'))))
      (fun f => MBody.lift (ok (.inr (.Err f, a.2))))

private noncomputable def deltaNext (en : nbe.Engine) (x y : nbe.V) (sx sy : Option nbe.V) :
    Result ColdStage := do
  let vx ← lift (core.option.Option.unwrap_or sx x)
  let vy ← lift (core.option.Option.unwrap_or sy y)
  ok (.inr (.Ok (.Unfolded vx vy), en))

private noncomputable def deltaRetry (en : nbe.Engine) (x y : nbe.V) : ColdRun :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index (en, x, false)).bind fun a =>
    core.result.Result.casesOn a.1
      (fun sx =>
        (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index (a.2, y, false)).bind fun b =>
          MBody.lift (let (r, en') := b
            match r with
            | .Ok sy =>
              if core.option.Option.is_some sx = true then deltaNext en' x y sx sy
              else if core.option.Option.is_some sy = true then deltaNext en' x y sx sy
              else ok (.inl en')
            | .Err f => ok (.inr (.Err f, en'))))
      (fun f => MBody.lift (ok (.inr (.Err f, a.2))))

private noncomputable def deltaUnfold (en : nbe.Engine) (x y : nbe.V) : ColdRun :=
  (MBody.lift en.view).bind fun vx =>
    (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.View.delta_rank vx en.context x)).bind fun rx =>
      (MBody.lift en.view).bind fun vy =>
        (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.View.delta_rank vy en.context y)).bind fun ry =>
          (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y)).bind fun sh =>
            (deltaRank sh.2 x y sh.1 rx ry).bind fun pick =>
              (show DeltaRun (DeltaPair ⊕ DeltaResult) from Sum.casesOn pick (fun e => deltaBoth e x y)
                (fun chosen => MBody.lift (match chosen with
                  | .inl err => ok (.inr err)
                  | .inr pair => ok (.inl pair)))).bind fun result =>
                Sum.casesOn result
                  (fun p => Option.casesOn p.2.1
                    (Option.casesOn p.2.2 (deltaRetry p.1 x y)
                      (fun vy => MBody.lift (deltaNext p.1 x y none (some vy))))
                    (fun vx => MBody.lift (deltaNext p.1 x y (some vx) p.2.2)))
                  (fun err => MBody.lift (ok (.inr err)))

private theorem deltaUnfold_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v all =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, all)))
    {G G7 Δ en e7 x y ax ay s5 q4 q5}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hp7 : EnginePost W G Δ en e7 G7) (hq4 : AllReplies (LegalReply cl own) q4)
    (hs5 : (deltaUnfold e7 x y).evalWith cc (deltaUnfold e7 x y).entry q4 = ok (s5, q5)) :
    ColdPost W cl own G Δ en x y ax ay q5 s5 := by
  unfold deltaUnfold at hs5
  obtain ⟨_, _, hs5⟩ := bind_lift_ok hs5
  obtain ⟨_, qDr1, hdr1B, hs5⟩ := bind_body_ok hs5
  have hqDr1 : AllReplies (LegalReply cl own) qDr1 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hdr1B; exact allReplies_suffix hq4
  obtain ⟨_, _, hs5⟩ := bind_lift_ok hs5
  obtain ⟨_, qDr2, hdr2B, hs5⟩ := bind_body_ok hs5
  have hqDr2 : AllReplies (LegalReply cl own) qDr2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hdr2B; exact allReplies_suffix hqDr1
  obtain ⟨⟨b6, e8⟩, qSh2, hsh2B, hs5⟩ := bind_body_ok hs5
  have hqSh2 : AllReplies (LegalReply cl own) qSh2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hsh2B; exact allReplies_suffix hqDr2
  have hsh2 := hSameHeadSrc qDr2 e7 x y hp7.inv hqDr2 _ _ hsh2B
  obtain ⟨hp78, _⟩ := Inv.of_same_head hp7.inv (hxR.mono hp7.ext) (hyR.mono hp7.ext) hsh2
  have hp8 := hp7.trans hp78
  obtain ⟨s6, q6, hs6, hs5⟩ := MBody.evalWith_bind_ok hs5
  obtain ⟨s7, q7, hs7, hs5⟩ := MBody.evalWith_bind_ok hs5
  -- Helper for an optional step result `(e9, sx, sy)`
  let OptStepInv (eCur : nbe.Engine) (sx sy : Option nbe.V) : Prop :=
    ∃ GCur, EnginePost W G Δ en eCur GCur ∧
      (∀ x', sx = some x' →
        ∃ ax', ReadsVal (EngineRd eCur) x' ax' ∧ ax'.Below eCur.d.val ∧
          UsableBy (GCur.handles.val x) (GCur.handles.val x') ∧
          Evidence W GCur.locals (GCur.handles.val x) (.step ax ax')) ∧
      (∀ y', sy = some y' →
        ∃ ay', ReadsVal (EngineRd eCur) y' ay' ∧ ay'.Below eCur.d.val ∧
          UsableBy (GCur.handles.val y) (GCur.handles.val y') ∧
          Evidence W GCur.locals (GCur.handles.val y) (.step ay ay'))
  have hPairDelta : ∀ {G0 e0 e1' e2' r1 r2 qa qb},
      AllReplies (LegalReply cl own) qa →
      AllReplies (LegalReply cl own) qb →
      EnginePost W G Δ en e0 G0 →
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) qa (e0, x, false) = ok (r1, e1') →
      (∀ val1, r1 = .Ok val1 → atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) qb (e1', y, false) = ok (r2, e2')) →
      (match r1 with
       | .Err f => ∃ G1, EnginePost W G Δ en e1' G1 ∧ FailureIn W G1 Δ e1' f
       | .Ok val1 =>
         match r2 with
         | .Err f => ∃ G2, EnginePost W G Δ en e2' G2 ∧ FailureIn W G2 Δ e2' f
         | .Ok val2 => OptStepInv e2' val1 val2) := by
    intro G0 e0 e1' e2' r1 r2 qa qb hqa hqb hp0 hds1 hds2
    have hG0x : G0.handles.val x = G.handles.val x := hp0.ghost.valOrigin hxR
    obtain ⟨G1', hp1', hds1P⟩ := hStep qa hqa hp0.inv (hxR.mono hp0.ext)
      (hp0.sameD.symm ▸ haxB) (hG0x.symm ▸ hxA) hds1
    have hp01' := hp0.trans hp1'
    cases r1 with
    | Err _ => exact ⟨G1', hp01', (by assumption)⟩
    | Ok val1 =>
      have hG1'y : G1'.handles.val y = G.handles.val y := hp01'.ghost.valOrigin hyR
      obtain ⟨G2', hp2', hds2P⟩ := hStep qb hqb hp01'.inv (hyR.mono hp01'.ext)
        (hp01'.sameD.symm ▸ hayB) (hG1'y.symm ▸ hyA) (hds2 val1 rfl)
      have hp02' := hp01'.trans hp2'
      cases r2 with
      | Err _ => exact ⟨G2', hp02', (by assumption)⟩
      | Ok val2 =>
        refine ⟨G2', hp02', fun x' hx' => ?_, fun y' hy' => ?_⟩
        · subst hx'
          obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hds1P
          have hG2'x' : G2'.handles.val x' = G1'.handles.val x' := hp2'.ghost.valOrigin hx'R
          have hG2'x : G2'.handles.val x = G0.handles.val x :=
            (hp02'.ghost.valOrigin hxR).trans hG0x.symm
          refine ⟨ax', hx'R.mono hp2'.ext, hp02'.sameD.symm ▸ hax'Sc en.d.val haxB,
            by rw [hG2'x', hG2'x]; exact hx'Us, ?_⟩
          rw [hG2'x]; exact Evidence.mono_locals hp2'.ghost.locals hx'Ev
        · subst hy'
          obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hds2P
          have hG2'y : G2'.handles.val y = G1'.handles.val y :=
            (hp02'.ghost.valOrigin hyR).trans hG1'y.symm
          refine ⟨ay', hy'R, hp02'.sameD.symm ▸ hay'Sc en.d.val hayB,
            by rw [hG2'y]; exact hy'Us, by rw [hG2'y]; exact hy'Ev⟩
  have hs6Spec :
      AllReplies (LegalReply cl own) q6 ∧
      (∀ e9, s6 = .inl e9 → e9 = e8) ∧
      (∀ r' e9, s6 = .inr (.inl (r', e9)) → ∃ G9, EnginePost W G Δ en e9 G9 ∧ ∃ e, r' = .Err e ∧ FailureIn W G9 Δ e9 e) ∧
      (∀ e9 sx sy, s6 = .inr (.inr (e9, sx, sy)) → OptStepInv e9 sx sy) := by
    cases b6 with
    | true =>
      obtain ⟨hs6', hq6Eq⟩ := MBody.evalWith_lift_ok hs6
      cases Result.ok_injective hs6'
      exact ⟨hq6Eq ▸ hqSh2, (fun _ hc => by cases hc; rfl), (fun _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
    | false =>
      obtain ⟨b7, _, hs6⟩ := bind_lift_ok hs6
      cases b7 with
      | true =>
        obtain ⟨hs6', hq6Eq⟩ := MBody.evalWith_lift_ok hs6
        cases Result.ok_injective hs6'
        exact ⟨hq6Eq ▸ hqSh2, (fun _ hc => by cases hc; rfl), (fun _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
      | false =>
        obtain ⟨b8, _, hs6⟩ := bind_lift_ok hs6
        cases b8 with
        | true =>
          obtain ⟨⟨r1, e9⟩, qSt, hds1, hs6⟩ := bind_call_ok hs6
          have hqSt : AllReplies (LegalReply cl own) qSt := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds1; exact allReplies_suffix hqSh2
          have hG8x : G7.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
          obtain ⟨G9, hp9, hds1P⟩ := hStep qSh2 hqSh2 hp8.inv (hxR.mono hp8.ext)
            (hp8.sameD.symm ▸ haxB) (hG8x.symm ▸ hxA) (atCursor_of hds1)
          have hp89 := hp8.trans hp9
          obtain ⟨hs6', hq6Eq⟩ := MBody.evalWith_lift_ok hs6
          cases r1 with
          | Err eErr =>
            cases Result.ok_injective hs6'
            exact ⟨hq6Eq ▸ hqSt, (fun _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G9, hp89, eErr, rfl, by assumption⟩),
              (fun _ _ _ hc => by cases hc)⟩
          | Ok val1 =>
            cases Result.ok_injective hs6'
            refine ⟨hq6Eq ▸ hqSt, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
            cases hc
            refine ⟨G9, hp89, fun x' hx' => ?_, fun _ hc => by cases hc⟩
            subst hx'
            obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hds1P
            have hG9x : G9.handles.val x = G7.handles.val x :=
              (hp89.ghost.valOrigin hxR).trans hG8x.symm
            exact ⟨ax', hx'R, hp89.sameD.symm ▸ hax'Sc en.d.val haxB,
              by rw [hG9x]; exact hx'Us, by rw [hG9x]; exact hx'Ev⟩
        | false =>
          obtain ⟨⟨r1, e9⟩, qSt, hds1, hs6⟩ := bind_call_ok hs6
          have hqSt : AllReplies (LegalReply cl own) qSt := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds1; exact allReplies_suffix hqSh2
          have hG8y : G7.handles.val y = G.handles.val y := hp8.ghost.valOrigin hyR
          obtain ⟨G9, hp9, hds1P⟩ := hStep qSh2 hqSh2 hp8.inv (hyR.mono hp8.ext)
            (hp8.sameD.symm ▸ hayB) (hG8y.symm ▸ hyA) (atCursor_of hds1)
          have hp89 := hp8.trans hp9
          obtain ⟨hs6', hq6Eq⟩ := MBody.evalWith_lift_ok hs6
          cases r1 with
          | Err eErr =>
            cases Result.ok_injective hs6'
            exact ⟨hq6Eq ▸ hqSt, (fun _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G9, hp89, eErr, rfl, by assumption⟩),
              (fun _ _ _ hc => by cases hc)⟩
          | Ok val1 =>
            cases Result.ok_injective hs6'
            refine ⟨hq6Eq ▸ hqSt, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
            cases hc
            refine ⟨G9, hp89, (fun _ hc => by cases hc), fun y' hy' => ?_⟩
            subst hy'
            obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hds1P
            have hG9y : G9.handles.val y = G7.handles.val y :=
              (hp89.ghost.valOrigin hyR).trans hG8y.symm
            exact ⟨ay', hy'R, hp89.sameD.symm ▸ hay'Sc en.d.val hayB,
              by rw [hG9y]; exact hy'Us, by rw [hG9y]; exact hy'Ev⟩
  obtain ⟨hq6, hs6Spec1, hs6Spec2, hs6Spec3⟩ := hs6Spec
  have hs7Spec :
      AllReplies (LegalReply cl own) q7 ∧
      (∀ e9 sx sy, s7 = .inl (e9, sx, sy) → OptStepInv e9 sx sy) ∧
      (∀ r' e9, s7 = .inr (r', e9) → ∃ G9, EnginePost W G Δ en e9 G9 ∧ ∃ e, r' = .Err e ∧ FailureIn W G9 Δ e9 e) := by
    cases s6 with
    | inl e9 =>
      have he9 := hs6Spec1 e9 rfl
      subst he9
      obtain ⟨⟨r1, e10⟩, qSt1, hds1, hs7⟩ := bind_call_ok hs7
      have hqSt1 : AllReplies (LegalReply cl own) qSt1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds1; exact allReplies_suffix hq6
      cases r1 with
      | Err eErr =>
        obtain ⟨hs7', hq7Eq⟩ := MBody.evalWith_lift_ok hs7
        cases Result.ok_injective hs7'
        have hG8x : G7.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
        obtain ⟨G10, hp10, hds1P⟩ := hStep q6 hq6 hp8.inv (hxR.mono hp8.ext)
          (hp8.sameD.symm ▸ haxB) (hG8x.symm ▸ hxA) (atCursor_of hds1)
        exact ⟨hq7Eq ▸ hqSt1, (fun _ _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G10, hp8.trans hp10, eErr, rfl, by assumption⟩)⟩
      | Ok val1 =>
        obtain ⟨⟨r2, e11⟩, qSt2, hds2, hs7⟩ := bind_call_ok hs7
        have hqSt2 : AllReplies (LegalReply cl own) qSt2 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds2; exact allReplies_suffix hqSt1
        have hP := hPairDelta hq6 hqSt1 hp8 (atCursor_of hds1) (fun _ _ => atCursor_of hds2)
        obtain ⟨hs7', hq7Eq⟩ := MBody.evalWith_lift_ok hs7
        cases r2 with
        | Err eErr =>
          cases Result.ok_injective hs7'
          obtain ⟨G11, hp11, hf11⟩ := hP
          exact ⟨hq7Eq ▸ hqSt2, (fun _ _ _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G11, hp11, eErr, rfl, by assumption⟩)⟩
        | Ok val2 =>
          cases Result.ok_injective hs7'
          exact ⟨hq7Eq ▸ hqSt2, (fun _ _ _ hc => by cases hc; exact hP), (fun _ _ hc => by cases hc)⟩
    | inr s8 =>
      cases s8 with
      | inl p =>
        rcases p with ⟨r', e9⟩
        obtain ⟨hs7', hq7Eq⟩ := MBody.evalWith_lift_ok hs7
        cases Result.ok_injective hs7'
        exact ⟨hq7Eq ▸ hq6, (fun _ _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact hs6Spec2 r' e9 rfl)⟩
      | inr t =>
        rcases t with ⟨e9, sx, sy⟩
        obtain ⟨hs7', hq7Eq⟩ := MBody.evalWith_lift_ok hs7
        cases Result.ok_injective hs7'
        exact ⟨hq7Eq ▸ hq6, (fun _ _ _ hc => by cases hc; exact hs6Spec3 e9 sx sy rfl),
          (fun _ _ hc => by cases hc)⟩
  obtain ⟨hq7, hs7Spec1, hs7Spec2⟩ := hs7Spec
  cases s7 with
  | inr p =>
    rcases p with ⟨r', e9⟩
    obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
    cases Result.ok_injective hs5'
    obtain ⟨G9, hp9, eErr, rfl, hf9⟩ := hs7Spec2 r' e9 rfl
    exact ⟨hq5Eq ▸ hq7, (fun _ hc => by cases hc),
      (fun _ _ hc => by cases hc; exact ⟨G9, hp9, (by assumption)⟩)⟩
  | inl t =>
    rcases t with ⟨e9, sx, sy⟩
    obtain ⟨G9, hp9, hsxP, hsyP⟩ := hs7Spec1 e9 sx sy rfl
    have hG9x : G9.handles.val x = G.handles.val x := hp9.ghost.valOrigin hxR
    have hG9y : G9.handles.val y = G.handles.val y := hp9.ghost.valOrigin hyR
    cases sx with
    | some x' =>
      obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
      obtain ⟨v6, hv6, hs5'⟩ := bind_eq_ok hs5'
      obtain ⟨v7, hv7, hs5'⟩ := bind_eq_ok hs5'
      cases Result.ok_injective hs5'
      have hNxt := conv_delta_next_pair_cv (hxR.mono hp9.ext) (hyR.mono hp9.ext)
        (hp9.sameD.symm ▸ haxB) (hp9.sameD.symm ▸ hayB)
        (hG9x.symm ▸ hxA) (hG9y.symm ▸ hyA) hsxP hsyP hv6 hv7
      rw [hG9x, hG9y] at hNxt
      exact ⟨hq5Eq ▸ hq7, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp9, hNxt⟩)⟩
    | none =>
      cases sy with
      | some y' =>
        obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
        obtain ⟨v6, hv6, hs5'⟩ := bind_eq_ok hs5'
        obtain ⟨v7, hv7, hs5'⟩ := bind_eq_ok hs5'
        cases Result.ok_injective hs5'
        have hNxt := conv_delta_next_pair_cv (hxR.mono hp9.ext) (hyR.mono hp9.ext)
          (hp9.sameD.symm ▸ haxB) (hp9.sameD.symm ▸ hayB)
          (hG9x.symm ▸ hxA) (hG9y.symm ▸ hyA) hsxP hsyP hv6 hv7
        rw [hG9x, hG9y] at hNxt
        exact ⟨hq5Eq ▸ hq7, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp9, hNxt⟩)⟩
      | none =>
        obtain ⟨⟨r1, e10⟩, qSt1, hds1, hs5⟩ := bind_call_ok hs5
        have hqSt1 : AllReplies (LegalReply cl own) qSt1 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds1; exact allReplies_suffix hq7
        cases r1 with
        | Err _ =>
          obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
          cases Result.ok_injective hs5'
          obtain ⟨G10, hp10, hds1P⟩ := hStep q7 hq7 hp9.inv (hxR.mono hp9.ext)
            (hp9.sameD.symm ▸ haxB) (hG9x.symm ▸ hxA) (atCursor_of hds1)
          exact ⟨hq5Eq ▸ hqSt1, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G10, hp9.trans hp10, (by assumption)⟩)⟩
        | Ok val1 =>
          obtain ⟨⟨r2, e11⟩, qSt2, hds2, hs5⟩ := bind_call_ok hs5
          have hqSt2 : AllReplies (LegalReply cl own) qSt2 := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds2; exact allReplies_suffix hqSt1
          have hP := hPairDelta hq7 hqSt1 hp9 (atCursor_of hds1) (fun _ _ => atCursor_of hds2)
          obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
          cases r2 with
          | Err _ =>
            cases Result.ok_injective hs5'
            obtain ⟨G11, hp11, hf11⟩ := hP
            exact ⟨hq5Eq ▸ hqSt2, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, (by assumption)⟩)⟩
          | Ok val2 =>
            obtain ⟨G11, hp11, hsx11, hsy11⟩ := hP
            have hG11x : G11.handles.val x = G.handles.val x := hp11.ghost.valOrigin hxR
            have hG11y : G11.handles.val y = G.handles.val y := hp11.ghost.valOrigin hyR
            change (if core.option.Option.is_some val1 = true then _ else _) = _ at hs5'
            split at hs5'
            · obtain ⟨v6, hv6, hs5'⟩ := bind_eq_ok hs5'
              obtain ⟨v7, hv7, hs5'⟩ := bind_eq_ok hs5'
              cases Result.ok_injective hs5'
              have hNxt := conv_delta_next_pair_cv (hxR.mono hp11.ext) (hyR.mono hp11.ext)
                (hp11.sameD.symm ▸ haxB) (hp11.sameD.symm ▸ hayB)
                (hG11x.symm ▸ hxA) (hG11y.symm ▸ hyA) hsx11 hsy11 hv6 hv7
              rw [hG11x, hG11y] at hNxt
              exact ⟨hq5Eq ▸ hqSt2, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, hNxt⟩)⟩
            · split at hs5'
              · obtain ⟨v6, hv6, hs5'⟩ := bind_eq_ok hs5'
                obtain ⟨v7, hv7, hs5'⟩ := bind_eq_ok hs5'
                cases Result.ok_injective hs5'
                have hNxt := conv_delta_next_pair_cv (hxR.mono hp11.ext) (hyR.mono hp11.ext)
                  (hp11.sameD.symm ▸ haxB) (hp11.sameD.symm ▸ hayB)
                  (hG11x.symm ▸ hxA) (hG11y.symm ▸ hyA) hsx11 hsy11 hv6 hv7
                rw [hG11x, hG11y] at hNxt
                exact ⟨hq5Eq ▸ hqSt2, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, hNxt⟩)⟩
              · cases Result.ok_injective hs5'
                exact ⟨hq5Eq ▸ hqSt2, (fun _ hc => by cases hc; exact ⟨G11, hp11⟩), (fun _ _ hc => by cases hc)⟩

private noncomputable def onNeutral {α : Type 1} (v : nbe.Val) (miss : α)
    (hit : nbe.Head → U32 → α) : α :=
  nbe.Val.casesOn v hit (fun _ _ _ => miss) (fun _ _ _ => miss) (fun _ _ _ => miss)
    (fun _ => miss) (fun _ => miss) (fun _ => miss) miss

private noncomputable def onProjection {α : Type 1} (head : nbe.Head) (miss : α)
    (hit : U32 → U32 → nbe.V → α) : α :=
  nbe.Head.casesOn head (fun _ _ => miss) (fun _ => miss) (fun _ _ => miss) hit (fun _ => miss) (fun _ _ _ => miss)

private noncomputable def projectionCompare {α : Type} (en : nbe.Engine) (x y : nbe.V)
    (fallback : nbe.Engine → DeltaRun α)
    (compare : nbe.V → nbe.V → DeltaRun α) : DeltaRun α :=
  let miss := fallback en
  (MBody.lift en.view).bind fun left =>
    (MBody.lift (left.val x)).bind fun vx =>
      (MBody.lift en.view).bind fun right =>
        (MBody.lift (right.val y)).bind fun vy =>
          onNeutral vx miss fun hx spx => onNeutral vy miss fun hy spy =>
            onProjection hx miss fun nx ix sx => onProjection hy miss fun ny iy sy =>
              if _ : nx = ny then
                if _ : ix = iy then
                  (MBody.lift (core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV sx sy)).bind fun ne =>
                    if _ : ne = true then
                      (MBody.lift en.view).bind fun vx =>
                        (MBody.lift (vx.spine_len spx)).bind fun lx =>
                          (MBody.lift en.view).bind fun vy =>
                            (MBody.lift (vy.spine_len spy)).bind fun ly =>
                              if _ : lx = ly then compare sx sy else miss
                    else miss
                else miss
              else miss

private noncomputable def deltaProjection (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) : StepRun :=
  let cold := fun e => MBody.call (In := In) (Out := Out) (σ := pureSignature)
    Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index (e, x, y, unfolded)
  projectionCompare en x y cold fun sx sy =>
    (MBody.lift (nbe.Engine.cached_proj_receiver en sx)).bind fun sx_w =>
      (MBody.lift (nbe.Engine.cached_proj_receiver en sy)).bind fun sy_w =>
        (MBody.lift (nbe.V.Insts.CoreCmpPartialEqV.eq sx_w sy_w)).bind fun b7 =>
          (if _ : b7 = true then MBody.lift (ok (Sum.inl (en, true)))
          else
            (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en sx sy)).bind fun sh =>
              (if _ : sh.1 = true then
                (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (sh.2, sx, sy)).bind fun a =>
                  MBody.lift (match a.1 with
                  | .Ok b => ok (Sum.inl (a.2, b))
                  | .Err f => ok (Sum.inr (.Err f, a.2)))
              else
                (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (sh.2, sx_w, sy_w)).bind fun a =>
                  MBody.lift (match a.1 with
                  | .Ok b => ok (Sum.inl (a.2, b))
                  | .Err f => ok (Sum.inr (.Err f, a.2)))).bind fun s8 =>
                MBody.lift (match s8 with | Sum.inl _ => ok s8 | Sum.inr _ => ok s8)).bind fun s7 =>
            Sum.casesOn s7
              (fun p => if _ : p.2 = true then
                (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index (p.1, x, y)).bind fun b =>
                  core.result.Result.casesOn b.1
                    (fun agree => if _ : agree = true then MBody.lift (ok (.Ok (.Done true), b.2)) else cold b.2)
                    (fun f => MBody.lift (ok (.Err f, b.2)))
              else cold p.1)
              (fun err => MBody.lift (ok err))

private noncomputable def compareSpines (en : nbe.Engine) (x y : nbe.V) (same : Bool) : ColdRun :=
  if _ : same = true then
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index (en, x, y)).bind fun a =>
      MBody.lift (let (r, en') := a
        match r with
        | .Ok b => if b = true then ok (.inr (.Ok (.Done true), en')) else ok (.inl en')
        | .Err f => ok (.inr (.Err f, en')))
  else MBody.lift (ok (.inl en))

private noncomputable def deltaLast (en : nbe.Engine) (x y : nbe.V) (unfolded same : Bool) : StepRun :=
  (compareSpines en x y same).bind fun result => Sum.casesOn result (fun e => deltaProjection e x y unfolded) (fun r => MBody.lift (ok r))

private theorem deltaProjection_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    {G G9 Δ en e9 x y unfolded ax ay r en' q6 rest}
    (hp9 : EnginePost W G Δ en e9 G9) (hq6 : AllReplies (LegalReply cl own) q6)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (h : (deltaProjection e9 x y unfolded).evalWith cc (deltaProjection e9 x y unfolded).entry q6 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  dsimp only [deltaProjection, projectionCompare, onNeutral, onProjection] at h
  -- Stage 7: `Proj` congruence or fallback `conv_cold`
  have hCold : ∀ {GCur eCur qCur} (hqCur : AllReplies (LegalReply cl own) qCur)
      (hpCur : EnginePost W G Δ en eCur GCur),
      (MBody.call (In := In) (Out := Out)
        Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index (eCur, x, y, unfolded)).evalWith cc
        (MBody.call (In := In) (Out := Out)
          Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index (eCur, x, y, unfolded)).entry qCur = ok ((r, en'), rest) →
      ∃ G', EnginePost W G Δ en en' G' ∧
        ConvStepPost W G Δ en' x y ax ay r G' := by
    intro GCur eCur qCur hqCur hpCur hcc
    have hcc' := MBody.evalWith_call_ok hcc
    have hGx := hpCur.ghost.valOrigin hxR
    have hGy := hpCur.ghost.valOrigin hyR
    obtain ⟨G', hp', hP⟩ := hConvCold qCur hqCur hpCur.inv (hxR.mono hpCur.ext) (hyR.mono hpCur.ext)
      (hpCur.sameD.symm ▸ haxB) (hpCur.sameD.symm ▸ hayB)
      (hGx.symm ▸ hxA) (hGy.symm ▸ hyA) (atCursor_of hcc')
    exact conv_step_post_mono hxR hyR hpCur hp' hP
  obtain ⟨vw6, hvw6, h⟩ := bind_lift_ok h
  obtain ⟨v7, hv7, h⟩ := bind_lift_ok h
  obtain ⟨vw6a, hvw6a, h⟩ := bind_lift_ok h
  have hvw6aEq : vw6a = vw6 := Result.ok_injective (hvw6a.symm.trans hvw6)
  subst vw6a
  obtain ⟨v8, hv8, h⟩ := bind_lift_ok h
  have hslotX9 := view_val_slot hvw6 hv7
  have hslotY9 := view_val_slot hvw6 hv8
  cases v7 with
  | Neutral hdx spx =>
    cases v8 with
    | Neutral hdy spy =>
      cases hdx with
      | Proj nx ix sx =>
        cases hdy with
        | Proj ny iy sy =>
          dsimp only at h
          by_cases hnxEq : nx = ny
          · replace h := (evalWith_dite_pos hnxEq).symm.trans h
            subst hnxEq
            by_cases hixEq : ix = iy
            · replace h := (evalWith_dite_pos hixEq).symm.trans h
              subst hixEq
              obtain ⟨b6, _, h⟩ := bind_lift_ok h
              cases b6 with
              | false => exact hCold hq6 hp9 h
              | true =>
                obtain ⟨_, _, h⟩ := bind_lift_ok h
                obtain ⟨iL1, _, h⟩ := bind_lift_ok h
                obtain ⟨_, _, h⟩ := bind_lift_ok h
                obtain ⟨iL2, _, h⟩ := bind_lift_ok h
                by_cases hiEq : iL1 = iL2
                · replace h := (evalWith_dite_pos hiEq).symm.trans h
                  obtain ⟨vsx, xs, rfl, hsxR, hsxUs, hsxB⟩ :=
                    proj_head_info_cv hp9.inv hslotX9 (hxR.mono hp9.ext)
                  obtain ⟨vsy, ys, rfl, hsyR, hsyUs, hsyB⟩ :=
                    proj_head_info_cv hp9.inv hslotY9 (hyR.mono hp9.ext)
                  have hG9x : G9.handles.val x = G.handles.val x := hp9.ghost.valOrigin hxR
                  have hG9y : G9.handles.val y = G.handles.val y := hp9.ghost.valOrigin hyR
                  have hsxB9 : vsx.Below e9.d.val := hsxB (hp9.sameD.symm ▸ haxB)
                  have hsyB9 : vsy.Below e9.d.val := hsyB (hp9.sameD.symm ▸ hayB)
                  have hsxA9 : (G9.handles.val sx).Allows Δ := hsxUs Δ (hG9x.symm ▸ hxA)
                  have hsyA9 : (G9.handles.val sy).Allows Δ := hsyUs Δ (hG9y.symm ▸ hyA)
                  obtain ⟨sx_w, hsxw, h⟩ := bind_lift_ok h
                  obtain ⟨sy_w, hsyw, h⟩ := bind_lift_ok h
                  obtain ⟨vsxw, hsxwR, hsxwSc, hsxwUs, hsxwWh⟩ :=
                    cached_proj_receiver_spec hp9.inv hsxR hsxw
                  obtain ⟨vsyw, hsywR, hsywSc, hsywUs, hsywWh⟩ :=
                    cached_proj_receiver_spec hp9.inv hsyR hsyw
                  have hsxwB : vsxw.Below e9.d.val := hsxwSc e9.d.val hsxB9
                  have hsywB : vsyw.Below e9.d.val := hsywSc e9.d.val hsyB9
                  obtain ⟨b7, hb7, h⟩ := bind_lift_ok h
                  obtain ⟨s7, q7, hs7, h⟩ := MBody.evalWith_bind_ok h
                  have hq7 : AllReplies (LegalReply cl own) q7 := by
                    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs7; exact allReplies_suffix hq6
                  have hs7Spec :
                      (∀ eRecv bRecv, s7 = .inl (eRecv, bRecv) →
                        ∃ GRecv, EnginePost W G Δ en eRecv GRecv ∧
                          (bRecv = true →
                            ConversionEvidence W GRecv.locals ((G.handles.val x).join (G.handles.val y)) vsx vsy)) ∧
                      (∀ r' eRecv, s7 = .inr (r', eRecv) →
                        ∃ GRecv, EnginePost W G Δ en eRecv GRecv ∧
                          ConvStepPost W G Δ eRecv x y (.neutral (.proj nx ix vsx) xs) (.neutral (.proj nx ix vsy) ys) r' GRecv) := by
                    have liftCached : ∀ {GRecv : Ghost}
                        (hLoc : LocalTable.Grows G9.locals GRecv.locals)
                        (hcv : ConversionEvidence W GRecv.locals ((G9.handles.val sx_w).join (G9.handles.val sy_w)) vsxw vsyw),
                        ConversionEvidence W GRecv.locals ((G.handles.val x).join (G.handles.val y)) vsx vsy := by
                      intro GRecv hLoc hcv Δ' hcur hal'
                      have hxA' : (G9.handles.val sx).Allows Δ' :=
                        hsxUs Δ' (hG9x.symm ▸ usable_join_left_cv Δ' hal')
                      have hyA' : (G9.handles.val sy).Allows Δ' :=
                        hsyUs Δ' (hG9y.symm ▸ usable_join_right_cv hxA hyA Δ' hal')
                      have hwA' : ((G9.handles.val sx_w).join (G9.handles.val sy_w)).Allows Δ' :=
                        usable_join_pair_cv (hsxwUs.trans (hsxUs.trans (hG9x.symm ▸ usable_join_left_cv)))
                          (hsywUs.trans (hsyUs.trans (hG9y.symm ▸ usable_join_right_cv hxA hyA))) Δ' hal'
                      have hcW := hcv Δ' hcur hwA'
                      have hwL : Derives W Δ' (.whnf vsx vsxw) :=
                        (Evidence.mono_locals hLoc hsxwWh) Δ' hcur hxA'
                      have hwR : Derives W Δ' (.whnf vsy vsyw) :=
                        (Evidence.mono_locals hLoc hsywWh) Δ' hcur hyA'
                      exact conv_whnf_lift_r hwR (conv_whnf_lift_l hwL hcW)
                    cases b7 with
                    | true =>
                      obtain ⟨hs7', _⟩ := MBody.evalWith_lift_ok hs7
                      cases Result.ok_injective hs7'
                      have heqW : sx_w = sy_w := (v_eq_iff_cv hb7).mp rfl
                      subst heqW
                      have hvalEq : vsxw = vsyw := Reads.functional hsxwR hsywR
                      subst hvalEq
                      refine ⟨fun eR bR hc => ?_, fun _ _ hc => by cases hc⟩
                      cases hc
                      exact ⟨G9, hp9, fun _ => liftCached (fun _ _ _ h => h) (fun _ _ _ => .inl .convRefl)⟩
                    | false =>
                      obtain ⟨⟨b8, e10⟩, qSh, hshB, hs7⟩ := bind_body_ok hs7
                      have hqSh : AllReplies (LegalReply cl own) qSh := by
                        obtain ⟨u, rfl⟩ := body_prefix _ _ hshB; exact allReplies_suffix hq6
                      have hshS := hSameHeadSrc q6 e9 sx sy hp9.inv hq6 _ _ hshB
                      obtain ⟨hp910, _⟩ := Inv.of_same_head hp9.inv hsxR hsyR hshS
                      have hp10 := hp9.trans hp910
                      obtain ⟨s8, _, hs8, hs7⟩ := MBody.evalWith_bind_ok hs7
                      obtain ⟨hs7', _⟩ := MBody.evalWith_lift_ok hs7
                      have hs8Eq : s7 = s8 := by
                        cases s8 <;> cases Result.ok_injective hs7' <;> rfl
                      subst hs8Eq
                      cases b8 with
                      | true =>
                        obtain ⟨⟨r1, e11⟩, _, hcvS, hs8⟩ := bind_call_ok hs8
                        obtain ⟨G11, hp11, hcvSPost⟩ := hConv qSh hqSh hp10.inv
                          (hsxR.mono hp910.ext) (hsyR.mono hp910.ext)
                          (hp910.sameD.symm ▸ hsxB9) (hp910.sameD.symm ▸ hsyB9)
                          hsxA9 hsyA9 (atCursor_of hcvS)
                        have hp911 := hp10.trans hp11
                        obtain ⟨hs8', _⟩ := MBody.evalWith_lift_ok hs8
                        cases r1 with
                        | Err _ =>
                          cases Result.ok_injective hs8'
                          exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp911, (by assumption)⟩)⟩
                        | Ok b1 =>
                          cases Result.ok_injective hs8'
                          refine ⟨fun eR bR hc => ?_, fun _ _ hc => by cases hc⟩
                          cases hc
                          refine ⟨G11, hp911, fun hb1 => ?_⟩
                          have hsConv := hcvSPost hb1
                          intro Δ' hcur hal'
                          exact hsConv Δ' hcur
                            (usable_join_pair_cv (hsxUs.trans (hG9x.symm ▸ usable_join_left_cv))
                              (hsyUs.trans (hG9y.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                      | false =>
                        obtain ⟨⟨r1, e11⟩, _, hcvS, hs8⟩ := bind_call_ok hs8
                        obtain ⟨G11, hp11, hcvSPost⟩ := hConv qSh hqSh hp10.inv
                          (hsxwR.mono hp910.ext) (hsywR.mono hp910.ext)
                          (hp910.sameD.symm ▸ hsxwB) (hp910.sameD.symm ▸ hsywB)
                          (hsxwUs Δ hsxA9) (hsywUs Δ hsyA9) (atCursor_of hcvS)
                        have hp911 := hp10.trans hp11
                        obtain ⟨hs8', _⟩ := MBody.evalWith_lift_ok hs8
                        cases r1 with
                        | Err _ =>
                          cases Result.ok_injective hs8'
                          exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp911, (by assumption)⟩)⟩
                        | Ok b1 =>
                          cases Result.ok_injective hs8'
                          refine ⟨fun eR bR hc => ?_, fun _ _ hc => by cases hc⟩
                          cases hc
                          exact ⟨G11, hp911, fun hb1 => liftCached (fun c i l h => hp11.ghost.locals c i l (hp910.ghost.locals c i l h)) (hcvSPost hb1)⟩
                  cases s7 with
                  | inr p =>
                    rcases p with ⟨r', eRecv⟩
                    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                    exact hs7Spec.2 r' eRecv rfl
                  | inl p =>
                    rcases p with ⟨eRecv, bRecv⟩
                    obtain ⟨GRecv, hpRecv, hRecvEv⟩ := hs7Spec.1 eRecv bRecv rfl
                    cases bRecv with
                    | false => exact hCold hq7 hpRecv h
                    | true =>
                      have hsConv := hRecvEv rfl
                      have hGRx : GRecv.handles.val x = G.handles.val x := hpRecv.ghost.valOrigin hxR
                      have hGRy : GRecv.handles.val y = G.handles.val y := hpRecv.ghost.valOrigin hyR
                      obtain ⟨⟨r2, e12⟩, qCs2, hcs, h⟩ := bind_call_ok h
                      have hqCs2 : AllReplies (LegalReply cl own) qCs2 := by
                        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcs; exact allReplies_suffix hq7
                      obtain ⟨G12, hp12, hcsPost⟩ := hConvSpines q7 hq7 hpRecv.inv
                        (hxR.mono hpRecv.ext) (hyR.mono hpRecv.ext)
                        (hpRecv.sameD.symm ▸ haxB) (hpRecv.sameD.symm ▸ hayB)
                        (hGRx.symm ▸ hxA) (hGRy.symm ▸ hyA) (atCursor_of hcs)
                      have hpR12 := hpRecv.trans hp12
                      cases r2 with
                      | Err _ =>
                        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                        exact ⟨G12, hpR12, (by assumption)⟩
                      | Ok b2 =>
                        cases b2 with
                        | false => exact hCold hqCs2 hpR12 h
                        | true =>
                          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                          have hspEv := hcsPost rfl
                          rw [hGRx, hGRy] at hspEv
                          refine ⟨G12, hpR12, fun _ Δ' hcur hal' => ?_⟩
                          have hsC' := conv_ev_mono_cv hp12.ghost.locals hsConv Δ' hcur hal'
                          have hsp' := hspEv Δ' hcur hal'
                          rcases hsC' with hS | hS
                          · exact .inl (.convProj (dir := true) (fun _ => hS) (fun hc => by cases hc) hsp')
                          · exact .inl (.convProj (dir := false) (fun hc => by cases hc) (fun _ => hS) hsp')
                · replace h := (evalWith_dite_neg hiEq).symm.trans h; exact hCold hq6 hp9 h
            · replace h := (evalWith_dite_neg hixEq).symm.trans h; exact hCold hq6 hp9 h
          · replace h := (evalWith_dite_neg hnxEq).symm.trans h; exact hCold hq6 hp9 h
        | _ => exact hCold hq6 hp9 h
      | _ => exact hCold hq6 hp9 h
    | _ => exact hCold hq6 hp9 h
  | _ => exact hCold hq6 hp9 h

private theorem deltaLast_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    {G G8 Δ en e8 x y unfolded ax ay same r en' q5 rest}
    (hp8 : EnginePost W G Δ en e8 G8) (hq5 : AllReplies (LegalReply cl own) q5)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsameSound : same = true → ∃ hx hy xs ys, ax = .neutral hx xs ∧ ay = .neutral hy ys ∧ SameHead W hx hy)
    (h : (deltaLast e8 x y unfolded same).evalWith cc (deltaLast e8 x y unfolded same).entry q5 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  dsimp only [deltaLast, compareSpines] at h
  -- Stage 6: `if same then conv_spines`
  obtain ⟨s6, q6, hs6, h⟩ := MBody.evalWith_bind_ok h
  have hs6Spec :
      AllReplies (LegalReply cl own) q6 ∧
      (∀ e9, s6 = .inl e9 → ∃ G9, EnginePost W G Δ en e9 G9) ∧
      (∀ r' e9, s6 = .inr (r', e9) →
        ∃ G9, EnginePost W G Δ en e9 G9 ∧
          match r' with
          | .Err f => FailureIn W G9 Δ e9 f
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G9.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
    cases same with
    | false =>
      obtain ⟨hs6', hq6Eq⟩ := MBody.evalWith_lift_ok hs6
      cases Result.ok_injective hs6'
      exact ⟨hq6Eq ▸ hq5, (fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hsameSound rfl
      subst haxN; subst hayN
      have hG8x : G8.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
      have hG8y : G8.handles.val y = G.handles.val y := hp8.ghost.valOrigin hyR
      obtain ⟨⟨r1, e9⟩, qCs, hcs, hs6⟩ := bind_call_ok hs6
      have hqCs : AllReplies (LegalReply cl own) qCs := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcs; exact allReplies_suffix hq5
      obtain ⟨G9, hp9, hcsPost⟩ := hConvSpines q5 hq5 hp8.inv
        (hxR.mono hp8.ext) (hyR.mono hp8.ext)
        (hp8.sameD.symm ▸ haxB) (hp8.sameD.symm ▸ hayB)
        (hG8x.symm ▸ hxA) (hG8y.symm ▸ hyA) (atCursor_of hcs)
      have hp89 := hp8.trans hp9
      obtain ⟨hs6', hq6Eq⟩ := MBody.evalWith_lift_ok hs6
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs6'
        exact ⟨hq6Eq ▸ hqCs, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp89, (by assumption)⟩)⟩
      | Ok b1 =>
        cases b1 with
        | false =>
          cases Result.ok_injective hs6'
          exact ⟨hq6Eq ▸ hqCs, (fun _ hc => by cases hc; exact ⟨G9, hp89⟩), (fun _ _ hc => by cases hc)⟩
        | true =>
          cases Result.ok_injective hs6'
          have hspEv := hcsPost rfl
          rw [hG8x, hG8y] at hspEv
          exact ⟨hq6Eq ▸ hqCs, (fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G9, hp89, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
  obtain ⟨hq6, hs6Spec1, hs6Spec2⟩ := hs6Spec
  cases s6 with
  | inr p =>
    rcases p with ⟨r', e9⟩
    obtain ⟨G9, hp9, hP⟩ := hs6Spec2 r' e9 rfl
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    refine ⟨G9, hp9, ?_⟩
    cases r' with
    | Err _ => assumption
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
  | inl e9 =>
    obtain ⟨G9, hp9⟩ := hs6Spec1 e9 rfl
    exact deltaProjection_spec hpre hSameHeadSrc hConvSpines hConvCold hConv hp9 hq6 hxR hyR haxB hayB hxA hyA
      (rest := rest) h

private noncomputable def deltaContinue (stage : ColdRun) (next : nbe.Engine → StepRun) : StepRun :=
  stage.bind fun result => Sum.casesOn result next (fun r => MBody.lift (ok r))

private noncomputable def deltaSelect (en : nbe.Engine) (x y : nbe.V) (left right : Bool) : ColdRun :=
  if _ : left = true then
    if _ : right = true then deltaUnfold en x y
    else deltaTry en x (fun v => .Unfolded v y) true
  else deltaTry en y (nbe.Step.Unfolded x) right

private noncomputable def deltaEliminators (en : nbe.Engine) (x y : nbe.V) (unfolded same : Bool) : StepRun :=
  (MBody.lift en.view).bind fun vx =>
    (MBody.lift (vx.is_eliminator x)).bind fun bx =>
      deltaContinue (deltaTry en x (fun v => .Unfolded v y) bx) fun e =>
        (MBody.lift e.view).bind fun vy =>
          (MBody.lift (vy.is_eliminator y)).bind fun by' =>
            deltaContinue (deltaTry e y (nbe.Step.Unfolded x) by') fun e =>
              (MBody.lift e.view).bind fun vx =>
                (MBody.lift (vx.is_definition e.context x)).bind fun dx =>
                  (MBody.lift e.view).bind fun vy =>
                    (MBody.lift (vy.is_definition e.context y)).bind fun dy =>
                      deltaContinue (deltaSelect e x y dx dy) fun e => deltaLast e x y unfolded same

private noncomputable def deltaProof (en : nbe.Engine) (x y : nbe.V) (unfolded same : Bool) : StepRun :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.proof_irrelevant.index (en, x, y)).bind fun a =>
    core.result.Result.casesOn a.1
      (fun opt => Option.casesOn opt (deltaEliminators a.2 x y unfolded same)
        (fun b => MBody.lift (ok (.Ok (.Done b), a.2))))
      (fun f => MBody.lift (ok (.Err f, a.2)))

private theorem deltaProof_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v all =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, all)))
    (hProofIrr : ∀ q, AllReplies (LegalReply cl own) q →
      ProofIrrelevantSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.proof_irrelevant.index) q (en, x, y)))
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    {G G4 Δ en e4 x y unfolded ax ay same r en' q2 rest}
    (hp4 : EnginePost W G Δ en e4 G4) (hq2 : AllReplies (LegalReply cl own) q2)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsameSound : same = true → ∃ hx hy xs ys, ax = .neutral hx xs ∧ ay = .neutral hy ys ∧ SameHead W hx hy)
    (h : (deltaProof e4 x y unfolded same).evalWith cc (deltaProof e4 x y unfolded same).entry q2 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  dsimp only [deltaProof, deltaEliminators, deltaContinue] at h
  -- Stage 3: `proof_irrelevant`
  have hG4x : G4.handles.val x = G.handles.val x := hp4.ghost.valOrigin hxR
  have hG4y : G4.handles.val y = G.handles.val y := hp4.ghost.valOrigin hyR
  obtain ⟨⟨rPi, e5⟩, qPi, hpi, h⟩ := bind_call_ok h
  have hqPi : AllReplies (LegalReply cl own) qPi := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hpi; exact allReplies_suffix hq2
  obtain ⟨G5, hp5, hpiPost⟩ := hProofIrr q2 hq2 hp4.inv (hxR.mono hp4.ext) (hyR.mono hp4.ext)
    (hp4.sameD.symm ▸ haxB) (hp4.sameD.symm ▸ hayB)
    (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) (atCursor_of hpi)
  have hp45 := hp4.trans hp5
  cases rPi with
  | Err _ =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G5, hp45, (by assumption)⟩
  | Ok optPi =>
    cases optPi with
    | some bPi =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      refine ⟨G5, hp45, fun hb => ?_⟩
      have hev := hpiPost (by rw [hb])
      rw [hG4x, hG4y] at hev
      exact hev
    | none =>
      -- Stage 4: `is_eliminator x` / `is_eliminator y`
      obtain ⟨vw3, _, h⟩ := bind_lift_ok h
      obtain ⟨b2, _, h⟩ := bind_lift_ok h
      obtain ⟨s3, q3, hs3, h⟩ := MBody.evalWith_bind_ok h
      have hs3Spec := deltaTryL hpre hStep hxR hyR haxB hayB hxA hyA hp45 hqPi b2
        (s3 := s3) (qOut := q3) hs3
      obtain ⟨hq3, hs3Spec1, hs3Spec2⟩ := hs3Spec
      cases s3 with
      | inr p =>
        rcases p with ⟨r', e6⟩
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact hs3Spec2 r' e6 rfl
      | inl e6 =>
        obtain ⟨G6, hp6⟩ := hs3Spec1 e6 rfl
        obtain ⟨vw4, _, h⟩ := bind_lift_ok h
        obtain ⟨b3, _, h⟩ := bind_lift_ok h
        obtain ⟨s4, q4, hs4, h⟩ := MBody.evalWith_bind_ok h
        have hs4Spec := deltaTryR hpre hStep hxR hyR haxB hayB hxA hyA hp6 hq3 b3
          (s4 := s4) (qOut := q4) hs4
        obtain ⟨hq4, hs4Spec1, hs4Spec2⟩ := hs4Spec
        cases s4 with
        | inr p =>
          rcases p with ⟨r', e7⟩
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact hs4Spec2 r' e7 rfl
        | inl e7 =>
          obtain ⟨G7, hp7⟩ := hs4Spec1 e7 rfl
          -- Stage 5: `is_definition x` / `is_definition y` + `step`
          obtain ⟨vw5, _, h⟩ := bind_lift_ok h
          obtain ⟨b4, _, h⟩ := bind_lift_ok h
          obtain ⟨vw5a, _, h⟩ := bind_lift_ok h
          obtain ⟨b5, _, h⟩ := bind_lift_ok h
          obtain ⟨s5, q5, hs5, h⟩ := MBody.evalWith_bind_ok h
          have hs5Spec :
              AllReplies (LegalReply cl own) q5 ∧
              (∀ e8, s5 = .inl e8 → ∃ G8, EnginePost W G Δ en e8 G8) ∧
              (∀ r' e8, s5 = .inr (r', e8) →
                ∃ G8, EnginePost W G Δ en e8 G8 ∧
                  ConvStepPost W G Δ e8 x y ax ay r' G8) := by
            cases b4 with
            | false => exact deltaTryR hpre hStep hxR hyR haxB hayB hxA hyA hp7 hq4 b5 hs5
            | true =>
              cases b5 with
              | false => exact deltaTryL hpre hStep hxR hyR haxB hayB hxA hyA hp7 hq4 true hs5
              | true => exact deltaUnfold_spec hpre hSameHeadSrc hStep hxR hyR haxB hayB hxA hyA hp7 hq4 hs5
          obtain ⟨hq5, hs5Spec1, hs5Spec2⟩ := hs5Spec
          cases s5 with
          | inr p =>
            rcases p with ⟨r', e8⟩
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact hs5Spec2 r' e8 rfl
          | inl e8 =>
            obtain ⟨G8, hp8⟩ := hs5Spec1 e8 rfl
            exact deltaLast_spec hpre hSameHeadSrc hConvSpines hConvCold hConv hp8 hq5 hxR hyR haxB hayB hxA hyA
              hsameSound (rest := rest) h

private noncomputable def deltaChain (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) (budget : U32) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (.inl en))
  if _ : budget = 0#u32 then
    if _ : unfolded = true then skip
    else if _ : core.option.Option.is_none en.probe = true then
      (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y)).bind fun a =>
        MBody.lift (let (hit, e) := a
          if hit then ok (.inr (.Ok (.Done true), e)) else ok (.inl e))
    else skip
  else skip

private theorem deltaChain_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hChainSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = ok (res, mid) →
        nbe.Engine.congruent_chain en x y = ok res)
    {G Δ en x y ax ay q rest out}
    (hinv : Inv W G Δ en) (hq : AllReplies (LegalReply cl own) q)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (unfolded : Bool) (budget : U32)
    (h : let body := deltaChain en x y unfolded budget
         body.evalWith cc body.entry q = ok (out, rest)) :
    AllReplies (LegalReply cl own) rest ∧
      match out with
      | .inl e => EnginePost W G Δ en e G
      | .inr (r, e) => EnginePost W G Δ en e G ∧ r = .Ok (.Done true) ∧
          ∀ Δ', Derives W Δ' (.conv ax ay) := by
  dsimp only [deltaChain] at h
  by_cases hz : budget = 0#u32
  case neg =>
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hz).symm.trans h)
    cases Result.ok_injective eq
    exact ⟨hq, EnginePost.refl hinv⟩
  replace h := (evalWith_dite_pos hz).symm.trans h
  by_cases hu : unfolded = true
  · obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos hu).symm.trans h)
    cases Result.ok_injective eq
    exact ⟨hq, EnginePost.refl hinv⟩
  replace h := (evalWith_dite_neg hu).symm.trans h
  by_cases hn : core.option.Option.is_none en.probe = true
  case neg =>
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hn).symm.trans h)
    cases Result.ok_injective eq
    exact ⟨hq, EnginePost.refl hinv⟩
  replace h := (evalWith_dite_pos hn).symm.trans h
  obtain ⟨⟨b, e⟩, mid, run, tail⟩ := bind_body_ok h
  have src := hChainSrc _ _ _ _ hinv hq _ _ run
  obtain ⟨post, arg⟩ := hinv.of_congruent_chain hx hy src
  obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok tail
  obtain ⟨_, hu⟩ := body_prefix _ _ run
  refine ⟨allReplies_suffix (hu ▸ hq), ?_⟩
  cases b <;> cases Result.ok_injective eq
  · exact post
  · exact ⟨post, rfl, arg rfl⟩

private noncomputable def deltaProbe (en : nbe.Engine) (x y : nbe.V) (same unfolded : Bool) (rank : U8) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (.inl en))
  if _ : same = true then
    if _ : rank > 0#u8 then
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index (en, x, y, nbe.PROBE_BUDGET)).bind fun a =>
        core.result.Result.casesOn a.1
          (fun b => if _ : b = true then MBody.lift (ok (.inr (.Ok (.Done true), a.2.1)))
            else (deltaChain a.2.1 x y unfolded a.2.2).bind fun attempt =>
              Sum.casesOn attempt (fun e =>
                (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines.index (e, x, y)).bind fun p =>
                  MBody.lift (let (r, e) := p
                    match r with
                    | .Ok b => if b = true then ok (.inr (.Ok (.Done true), e)) else ok (.inl e)
                    | .Err f => ok (.inr (.Err f, e)))) (fun val => MBody.lift (ok (.inr val))))
          (fun f => MBody.lift (ok (.inr (.Err f, a.2.1))))
    else skip
  else skip

private noncomputable def deltaBody (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) : StepRun :=
  (MBody.lift en.view).bind fun vx =>
    (MBody.lift (vx.reduces_first en.context x)).bind fun bx =>
      deltaContinue (deltaTry en x (fun v => .Unfolded v y) bx) fun e =>
        (MBody.lift e.view).bind fun vy =>
          (MBody.lift (vy.reduces_first e.context y)).bind fun by' =>
            deltaContinue (deltaTry e y (nbe.Step.Unfolded x) by') fun e =>
              (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head e x y)).bind fun sh =>
                (MBody.lift sh.2.view).bind fun view =>
                  (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.View.delta_rank view sh.2.context x)).bind fun rank =>
                    deltaContinue (deltaProbe sh.2 x y sh.1 unfolded rank.1) fun e => deltaProof e x y unfolded sh.1

private theorem deltaBody_eq (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) :
    convDeltaMember (en, x, y, unfolded) = deltaBody en x y unfolded := by
  exact Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.member.eq_body (en, x, y, unfolded)

private theorem deltaProbe_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hChainSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = ok (res, mid) →
        nbe.Engine.congruent_chain en x y = ok res)
    (hCong : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index) q (en, x, y, budget)))
    (hProbeSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines.index) q (en, x, y)))
    {G G2 Δ en e3 x y ax ay same s2 qDr q2}
    (hp3 : EnginePost W G Δ en e3 G2) (hqDr : AllReplies (LegalReply cl own) qDr)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsameSound : same = true → ∃ hx hy xs ys, ax = .neutral hx xs ∧ ay = .neutral hy ys ∧ SameHead W hx hy)
    (unfolded : Bool) (rank : U8)
    (hs2 : let body := deltaProbe e3 x y same unfolded rank
           body.evalWith cc body.entry qDr = ok (s2, q2)) :
    AllReplies (LegalReply cl own) q2 ∧
    (∀ e4, s2 = .inl e4 → ∃ G4, EnginePost W G Δ en e4 G4) ∧
    (∀ r' e4, s2 = .inr (r', e4) →
      ∃ G4, EnginePost W G Δ en e4 G4 ∧
        match r' with
        | .Err f => FailureIn W G4 Δ e4 f
        | .Ok (.Done b) =>
          b = true → ConversionEvidence W G4.locals ((G.handles.val x).join (G.handles.val y)) ax ay
        | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
  dsimp only [deltaProbe] at hs2
  cases same with
  | false =>
    obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
    cases Result.ok_injective hs2'
    exact ⟨hq2Eq ▸ hqDr, (fun _ hc => by cases hc; exact ⟨G2, hp3⟩), (fun _ _ hc => by cases hc)⟩
  | true =>
    by_cases hrk : rank > 0#u8
    · replace hs2 := (evalWith_dite_pos hrk).symm.trans hs2
      obtain ⟨⟨rC, e4, budget⟩, qC, hcong, hs2⟩ := bind_call_ok hs2
      have hqC : AllReplies (LegalReply cl own) qC := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcong; exact allReplies_suffix hqDr
      have hG2x : G2.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
      have hG2y : G2.handles.val y = G.handles.val y := hp3.ghost.valOrigin hyR
      obtain ⟨G4, hp4, hcongPost⟩ := hCong qDr hqDr hp3.inv (hxR.mono hp3.ext) (hyR.mono hp3.ext)
        (hp3.sameD.symm ▸ haxB) (hp3.sameD.symm ▸ hayB)
        (hG2x.symm ▸ hxA) (hG2y.symm ▸ hyA) (atCursor_of hcong)
      have hp34 := hp3.trans hp4
      cases rC with
      | Err _ =>
        obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
        cases Result.ok_injective hs2'
        exact ⟨hq2Eq ▸ hqC, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp34, (by assumption)⟩)⟩
      | Ok bC =>
        cases bC with
        | true =>
          obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
          cases Result.ok_injective hs2'
          have hcev := hcongPost rfl
          rw [hG2x, hG2y] at hcev
          exact ⟨hq2Eq ▸ hqC, (fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G4, hp34, fun _ Δ' hcur hal' => (hcev Δ' hcur hal').imp .convCong .convCong⟩)⟩
        | false =>
          obtain ⟨attempt, qA, ha, hs2⟩ := MBody.evalWith_bind_ok hs2
          obtain ⟨hqA, stage⟩ := deltaChain_spec hChainSrc hp34.inv hqC
            (hxR.mono hp34.ext) (hyR.mono hp34.ext) unfolded budget ha
          cases attempt with
          | inr p =>
            obtain ⟨r, e⟩ := p
            obtain ⟨hp, rfl, arg⟩ := stage
            obtain ⟨eq, hq⟩ := MBody.evalWith_lift_ok hs2
            cases Result.ok_injective eq
            exact ⟨hq ▸ hqA, (fun _ hc => by cases hc), fun _ _ hc => by
              cases hc
              exact ⟨G4, hp34.trans hp, fun _ Δ' _ _ => .inl (arg Δ')⟩⟩
          | inl e =>
            have hp34 := hp34.trans stage
            obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hsameSound rfl
            subst haxN; subst hayN
            have hG4x : G4.handles.val x = G.handles.val x := hp34.ghost.valOrigin hxR
            have hG4y : G4.handles.val y = G.handles.val y := hp34.ghost.valOrigin hyR
            obtain ⟨⟨rP, e5⟩, qP, hps, hs2⟩ := bind_call_ok hs2
            have hqP : AllReplies (LegalReply cl own) qP := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hps; exact allReplies_suffix hqA
            obtain ⟨G5, hp5, hpsPost⟩ := hProbeSpines qA hqA hp34.inv
              (hxR.mono hp34.ext) (hyR.mono hp34.ext)
              (hp34.sameD.symm ▸ haxB) (hp34.sameD.symm ▸ hayB)
              (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) (atCursor_of hps)
            have hp35 := hp34.trans hp5
            obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
            cases rP with
            | Err _ =>
              cases Result.ok_injective hs2'
              exact ⟨hq2Eq ▸ hqP, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G5, hp35, (by assumption)⟩)⟩
            | Ok bP =>
              cases bP with
              | false =>
                cases Result.ok_injective hs2'
                exact ⟨hq2Eq ▸ hqP, (fun _ hc => by cases hc; exact ⟨G5, hp35⟩), (fun _ _ hc => by cases hc)⟩
              | true =>
                cases Result.ok_injective hs2'
                have hspEv := hpsPost rfl
                rw [hG4x, hG4y] at hspEv
                exact ⟨hq2Eq ▸ hqP, (fun _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G5, hp35, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
    · replace hs2 := (evalWith_dite_neg hrk).symm.trans hs2
      obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      exact ⟨hq2Eq ▸ hqDr, (fun _ hc => by cases hc; exact ⟨G2, hp3⟩), (fun _ _ hc => by cases hc)⟩

/-- `conv_delta_step` over the twin's pure member. -/
theorem conv_delta_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hChainSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = ok (res, mid) →
        nbe.Engine.congruent_chain en x y = ok res)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun en v all =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (en, v, all)))
    (hCong : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index) q (en, x, y, budget)))
    (hProbeSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines.index) q (en, x, y)))
    (hProofIrr : ∀ q, AllReplies (LegalReply cl own) q →
      ProofIrrelevantSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.proof_irrelevant.index) q (en, x, y)))
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (fun arg => (convDeltaMember arg).evalWith cc (convDeltaMember arg).entry) q (en, x, y, unfolded)) := by
  unfold ConvStepSpec
  intro q hleg G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  rw [deltaBody_eq] at h
  dsimp only [deltaBody, deltaContinue] at h
  -- Stage 0: `reduces_first x`
  obtain ⟨vw0, _, h⟩ := bind_lift_ok h
  obtain ⟨b0, _, h⟩ := bind_lift_ok h
  obtain ⟨s, q0, hs, h⟩ := MBody.evalWith_bind_ok h
  have hs0Spec := deltaTryL hpre hStep hxR hyR haxB hayB hxA hyA (EnginePost.refl hinv) hleg b0
    (s3 := s) (qOut := q0) hs
  obtain ⟨hq0, hs0Spec1, hs0Spec2⟩ := hs0Spec
  cases s with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact hs0Spec2 r' e1 rfl
  | inl e1 =>
    obtain ⟨G1, hp1⟩ := hs0Spec1 e1 rfl
    -- Stage 1: `reduces_first y`
    obtain ⟨vw1, _, h⟩ := bind_lift_ok h
    obtain ⟨b1, _, h⟩ := bind_lift_ok h
    obtain ⟨s1, q1, hs1, h⟩ := MBody.evalWith_bind_ok h
    have hs1Spec := deltaTryR hpre hStep hxR hyR haxB hayB hxA hyA hp1 hq0 b1
      (s4 := s1) (qOut := q1) hs1
    obtain ⟨hq1, hs1Spec1, hs1Spec2⟩ := hs1Spec
    cases s1 with
    | inr p =>
      rcases p with ⟨r', e2⟩
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact hs1Spec2 r' e2 rfl
    | inl e2 =>
      obtain ⟨G2, hp2⟩ := hs1Spec1 e2 rfl
      -- Stage 2: `same_head` + `congruent` + `probe_spines`
      obtain ⟨⟨same, e3⟩, qSh, hshB, h⟩ := bind_body_ok h
      have hqSh : AllReplies (LegalReply cl own) qSh := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hshB; exact allReplies_suffix hq1
      have hsh := hSameHeadSrc q1 e2 x y hp2.inv hq1 _ _ hshB
      obtain ⟨hp23, hsameSound⟩ := Inv.of_same_head hp2.inv (hxR.mono hp2.ext) (hyR.mono hp2.ext) hsh
      have hp3 := hp2.trans hp23
      obtain ⟨vw2, _, h⟩ := bind_lift_ok h
      obtain ⟨⟨rank, _⟩, qDr, hdrB, h⟩ := bind_body_ok h
      have hqDr : AllReplies (LegalReply cl own) qDr := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hdrB; exact allReplies_suffix hqSh
      obtain ⟨s2, q2, hs2, h⟩ := MBody.evalWith_bind_ok h
      have hs2Spec := deltaProbe_spec hpre hChainSrc hCong hProbeSpines hp3 hqDr hxR hyR haxB hayB hxA hyA
        hsameSound unfolded rank (s2 := s2) (q2 := q2) hs2
      obtain ⟨hq2, hs2Spec1, hs2Spec2⟩ := hs2Spec
      cases s2 with
      | inr p =>
        rcases p with ⟨r', e4⟩
        obtain ⟨G4, hp4, hP⟩ := hs2Spec2 r' e4 rfl
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        refine ⟨G4, hp4, ?_⟩
        cases r' with
        | Err _ => assumption
        | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
      | inl e4 =>
        obtain ⟨G4, hp4⟩ := hs2Spec1 e4 rfl
        exact deltaProof_spec hpre hSameHeadSrc hStep hProofIrr hConvSpines hConvCold hConv
          hp4 hq2 hxR hyR haxB hayB hxA hyA hsameSound (rest := rest) h

/-! #### 3. `conv_step` -/

private noncomputable abbrev convStepMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_step.member

private noncomputable def stepProjection (en : nbe.Engine) (x y : nbe.V) : ColdRun :=
  projectionCompare en x y (fun e => MBody.lift (ok (.inl e))) fun sx sy =>
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (en, sx, sy)).bind fun a =>
      core.result.Result.casesOn a.1
        (fun same => compareSpines a.2 x y same)
        (fun f => MBody.lift (ok (.inr (.Err f, a.2))))

private noncomputable def stepNeutral (en : nbe.Engine) (x y : nbe.V) (both : Bool) : ColdRun :=
  let skip : ColdRun := MBody.lift (ok (.inl en))
  if _ : both = true then
    (MBody.lift en.view).bind fun view =>
      (MBody.lift (view.reducible en.context x)).bind fun red =>
        if _ : red = true then skip
        else
          (MBody.lift en.view).bind fun view2 =>
            (MBody.lift (view2.val x)).bind fun vx =>
              (MBody.lift (match vx with
                | .Neutral h _ => match h with | .Stuck _ => ok true | _ => ok false
                | _ => ok false)).bind fun stuck =>
                if _ : stuck = true then skip
                else
                  (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y)).bind fun sh =>
                    (compareSpines sh.2 x y sh.1).bind fun s =>
                      Sum.casesOn s (fun e => stepProjection e x y) (fun v => MBody.lift (ok (.inr v)))
  else skip

private noncomputable def stepFallback (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) : StepRun :=
  (MBody.lift en.view).bind fun view =>
    (MBody.lift (view.reducible en.context x)).bind fun rx =>
      if _ : rx = true then MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.index (en, x, y, unfolded)
      else
        (MBody.lift en.view).bind fun view =>
          (MBody.lift (view.reducible en.context y)).bind fun ry =>
            if _ : ry = true then MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.index (en, x, y, unfolded)
            else MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index (en, x, y, unfolded)

private noncomputable def stepHeads (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) : StepRun :=
  (MBody.lift en.view).bind fun view =>
    (MBody.lift (view.val x)).bind fun vx =>
      (MBody.lift (match vx with | .Neutral _ _ => ok true | _ => ok false)).bind fun neutral =>
        (MBody.lift (if neutral = true then do
          let vy ← en.view
          let v ← vy.val y
          match v with | .Neutral _ _ => ok true | _ => ok false
        else ok false)).bind fun both =>
          deltaContinue (stepNeutral en x y both) (fun e => stepFallback e x y unfolded)

private theorem stepHeads_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hConvDelta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.index) q (en, x, y, unfolded)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded)))
    {G Δ en x y unfolded ax ay r en' q1 rest}
    (hinv : Inv W G Δ en) (hq1 : AllReplies (LegalReply cl own) q1)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (h : (stepHeads en x y unfolded).evalWith cc (stepHeads en x y unfolded).entry q1 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  dsimp only [stepHeads, deltaContinue, stepFallback] at h
  -- Stage 4: neutrals fast path (`same_head` + `conv_spines`, or `Proj` congruence)
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨neutrals, _, h⟩ := bind_lift_ok h
  obtain ⟨s4, q4, hs4, h⟩ := MBody.evalWith_bind_ok h
  dsimp only [stepNeutral, compareSpines, stepProjection, projectionCompare, onNeutral, onProjection] at hs4
  have hs4Spec :
      AllReplies (LegalReply cl own) q4 ∧
      (∀ e1, s4 = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
      (∀ r' e1, s4 = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          match r' with
          | .Err f => FailureIn W G1 Δ e1 f
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
    cases neutrals with
    | false =>
      obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
      cases Result.ok_injective hs4'
      exact ⟨hq4Eq ▸ hq1, (fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨_, _, hs4⟩ := bind_lift_ok hs4
      obtain ⟨bRed, _, hs4⟩ := bind_lift_ok hs4
      cases bRed with
      | true =>
        obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        exact ⟨hq4Eq ▸ hq1, (fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
      | false =>
        obtain ⟨_, _, hs4⟩ := bind_lift_ok hs4
        obtain ⟨_, _, hs4⟩ := bind_lift_ok hs4
        obtain ⟨bStuck, _, hs4⟩ := bind_lift_ok hs4
        cases bStuck with
        | true =>
          obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
          cases Result.ok_injective hs4'
          exact ⟨hq4Eq ▸ hq1, (fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
        | false =>
          obtain ⟨⟨bSH, e1⟩, qSh, hshB, hs4⟩ := bind_body_ok hs4
          have hqSh : AllReplies (LegalReply cl own) qSh := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hshB; exact allReplies_suffix hq1
          have hsh := hSameHeadSrc q1 en x y hinv hq1 _ _ hshB
          obtain ⟨hp1, hshSound⟩ := Inv.of_same_head hinv hxR hyR hsh
          obtain ⟨s5, q5, hs5, hs4⟩ := MBody.evalWith_bind_ok hs4
          have hs5Spec :
              AllReplies (LegalReply cl own) q5 ∧
              (∀ e2, s5 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
              (∀ r' e2, s5 = .inr (r', e2) →
                ∃ G2, EnginePost W G Δ en e2 G2 ∧
                  match r' with
                  | .Err f => FailureIn W G2 Δ e2 f
                  | .Ok (.Done b) =>
                    b = true → ConversionEvidence W G2.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                  | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
            cases bSH with
            | false =>
              obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
              cases Result.ok_injective hs5'
              exact ⟨hq5Eq ▸ hqSh, (fun _ hc => by cases hc; exact ⟨G, hp1⟩), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hshSound rfl
              subst haxN; subst hayN
              obtain ⟨⟨r1, e2⟩, qCs, hcs, hs5⟩ := bind_call_ok hs5
              have hqCs : AllReplies (LegalReply cl own) qCs := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcs; exact allReplies_suffix hqSh
              obtain ⟨G2, hp2, hcsPost⟩ := hConvSpines qSh hqSh hp1.inv
                (hxR.mono hp1.ext) (hyR.mono hp1.ext)
                (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB) hxA hyA (atCursor_of hcs)
              have hp12 := hp1.trans hp2
              obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
              cases r1 with
              | Err _ =>
                cases Result.ok_injective hs5'
                exact ⟨hq5Eq ▸ hqCs, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp12, (by assumption)⟩)⟩
              | Ok b1 =>
                cases b1 with
                | false =>
                  cases Result.ok_injective hs5'
                  exact ⟨hq5Eq ▸ hqCs, (fun _ hc => by cases hc; exact ⟨G2, hp12⟩), (fun _ _ hc => by cases hc)⟩
                | true =>
                  cases Result.ok_injective hs5'
                  have hspEv := hcsPost rfl
                  exact ⟨hq5Eq ▸ hqCs, (fun _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G2, hp12, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
          obtain ⟨hq5, hs5Spec1, hs5Spec2⟩ := hs5Spec
          cases s5 with
          | inr p5 =>
            rcases p5 with ⟨r', e2⟩
            obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
            cases Result.ok_injective hs4'
            exact ⟨hq4Eq ▸ hq5, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact hs5Spec2 r' e2 rfl)⟩
          | inl e2 =>
            obtain ⟨G2, hp2⟩ := hs5Spec1 e2 rfl
            have hKeepS5 : ∀ {P : core.result.Result nbe.Step nbe.Fail → nbe.Engine → Prop},
                (MBody.lift (ok (Sum.inl e2))).evalWith cc
                  (MBody.lift (ok (Sum.inl e2))).entry q5 = ok (s4, q4) →
                AllReplies (LegalReply cl own) q4 ∧
                (∀ e', s4 = .inl e' → ∃ G', EnginePost W G Δ en e' G') ∧
                (∀ r' e', s4 = .inr (r', e') → P r' e') := fun hhs => by
              obtain ⟨hhs', hq4Eq⟩ := MBody.evalWith_lift_ok hhs
              cases Result.ok_injective hhs'
              exact ⟨hq4Eq ▸ hq5, (fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
            obtain ⟨vw5, hvw5, hs4⟩ := bind_lift_ok hs4
            obtain ⟨v6, hv6, hs4⟩ := bind_lift_ok hs4
            obtain ⟨vw5a, hvw5a, hs4⟩ := bind_lift_ok hs4
            have hvw5aEq : vw5a = vw5 := Result.ok_injective (hvw5a.symm.trans hvw5)
            subst vw5a
            obtain ⟨v7, hv7, hs4⟩ := bind_lift_ok hs4
            have hslotX2 := view_val_slot hvw5 hv6
            have hslotY2 := view_val_slot hvw5 hv7
            cases v6 with
            | Neutral hdx spx =>
              cases v7 with
              | Neutral hdy spy =>
                cases hdx with
                | Proj nx ix sx =>
                  cases hdy with
                  | Proj ny iy sy =>
                    dsimp only at hs4
                    by_cases hnxEq : nx = ny
                    · replace hs4 := (evalWith_dite_pos hnxEq).symm.trans hs4
                      subst hnxEq
                      by_cases hixEq : ix = iy
                      · replace hs4 := (evalWith_dite_pos hixEq).symm.trans hs4
                        subst hixEq
                        obtain ⟨b6, _, hs4⟩ := bind_lift_ok hs4
                        cases b6 with
                        | false => exact hKeepS5 hs4
                        | true =>
                          obtain ⟨_, _, hs4⟩ := bind_lift_ok hs4
                          obtain ⟨iL1, _, hs4⟩ := bind_lift_ok hs4
                          obtain ⟨_, _, hs4⟩ := bind_lift_ok hs4
                          obtain ⟨iL2, _, hs4⟩ := bind_lift_ok hs4
                          by_cases hiEq : iL1 = iL2
                          · replace hs4 := (evalWith_dite_pos hiEq).symm.trans hs4
                            obtain ⟨vsx, xs, rfl, hsxR, hsxUs, hsxB⟩ :=
                              proj_head_info_cv hp2.inv hslotX2 (hxR.mono hp2.ext)
                            obtain ⟨vsy, ys, rfl, hsyR, hsyUs, hsyB⟩ :=
                              proj_head_info_cv hp2.inv hslotY2 (hyR.mono hp2.ext)
                            have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
                            have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
                            obtain ⟨⟨r1, e3⟩, qCv, hcvS, hs4⟩ := bind_call_ok hs4
                            have hqCv : AllReplies (LegalReply cl own) qCv := by
                              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcvS; exact allReplies_suffix hq5
                            obtain ⟨G3, hp3, hcvSPost⟩ := hConv q5 hq5 hp2.inv hsxR hsyR
                              (hsxB (hp2.sameD.symm ▸ haxB)) (hsyB (hp2.sameD.symm ▸ hayB))
                              (hsxUs Δ (hG2x.symm ▸ hxA)) (hsyUs Δ (hG2y.symm ▸ hyA)) (atCursor_of hcvS)
                            have hp23 := hp2.trans hp3
                            cases r1 with
                            | Err _ =>
                              obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
                              cases Result.ok_injective hs4'
                              exact ⟨hq4Eq ▸ hqCv, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp23, (by assumption)⟩)⟩
                            | Ok b1 =>
                              cases b1 with
                              | false =>
                                obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
                                cases Result.ok_injective hs4'
                                exact ⟨hq4Eq ▸ hqCv, (fun _ hc => by cases hc; exact ⟨G3, hp23⟩), (fun _ _ hc => by cases hc)⟩
                              | true =>
                                have hsConv := hcvSPost rfl
                                have hG3x : G3.handles.val x = G.handles.val x := hp23.ghost.valOrigin hxR
                                have hG3y : G3.handles.val y = G.handles.val y := hp23.ghost.valOrigin hyR
                                obtain ⟨⟨r2, e4⟩, qCs2, hcs, hs4⟩ := bind_call_ok hs4
                                have hqCs2 : AllReplies (LegalReply cl own) qCs2 := by
                                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcs; exact allReplies_suffix hqCv
                                obtain ⟨G4, hp4, hcsPost⟩ := hConvSpines qCv hqCv hp23.inv
                                  (hxR.mono hp23.ext) (hyR.mono hp23.ext)
                                  (hp23.sameD.symm ▸ haxB) (hp23.sameD.symm ▸ hayB)
                                  (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) (atCursor_of hcs)
                                have hp24 := hp23.trans hp4
                                obtain ⟨hs4', hq4Eq⟩ := MBody.evalWith_lift_ok hs4
                                cases r2 with
                                | Err _ =>
                                  cases Result.ok_injective hs4'
                                  exact ⟨hq4Eq ▸ hqCs2, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp24, (by assumption)⟩)⟩
                                | Ok b2 =>
                                  cases b2 with
                                  | false =>
                                    cases Result.ok_injective hs4'
                                    exact ⟨hq4Eq ▸ hqCs2, (fun _ hc => by cases hc; exact ⟨G4, hp24⟩), (fun _ _ hc => by cases hc)⟩
                                  | true =>
                                    cases Result.ok_injective hs4'
                                    have hspEv := hcsPost rfl
                                    rw [hG3x, hG3y] at hspEv
                                    refine ⟨hq4Eq ▸ hqCs2, (fun _ hc => by cases hc), fun r' e' hc => ?_⟩
                                    cases hc
                                    refine ⟨G4, hp24, fun _ Δ' hcur hal' => ?_⟩
                                    have hsC' := conv_ev_mono_cv hp4.ghost.locals hsConv Δ' hcur
                                      (usable_join_pair_cv (hsxUs.trans (hG2x.symm ▸ usable_join_left_cv))
                                        (hsyUs.trans (hG2y.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                                    have hsp' := hspEv Δ' hcur hal'
                                    rcases hsC' with hS | hS
                                    · exact .inl (.convProj (dir := true) (fun _ => hS) (fun hc => by cases hc) hsp')
                                    · exact .inl (.convProj (dir := false) (fun hc => by cases hc) (fun _ => hS) hsp')
                          · replace hs4 := (evalWith_dite_neg hiEq).symm.trans hs4; exact hKeepS5 hs4
                      · replace hs4 := (evalWith_dite_neg hixEq).symm.trans hs4; exact hKeepS5 hs4
                    · replace hs4 := (evalWith_dite_neg hnxEq).symm.trans hs4; exact hKeepS5 hs4
                  | _ => exact hKeepS5 hs4
                | _ => exact hKeepS5 hs4
              | _ => exact hKeepS5 hs4
            | _ => exact hKeepS5 hs4
  obtain ⟨hq4, hs4Spec1, hs4Spec2⟩ := hs4Spec
  cases s4 with
  | inr p4 =>
    rcases p4 with ⟨r', e1⟩
    obtain ⟨G1, hp1, hP⟩ := hs4Spec2 r' e1 rfl
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    refine ⟨G1, hp1, ?_⟩
    cases r' with
    | Err _ => assumption
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
  | inl e1 =>
    obtain ⟨G1, hp1⟩ := hs4Spec1 e1 rfl
    have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
    have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨b4, _, h⟩ := bind_lift_ok h
    cases b4 with
    | true =>
      have hcall := MBody.evalWith_call_ok h
      obtain ⟨G2, hp2, hP⟩ := hConvDelta q4 hq4 hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
        (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
        (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) (atCursor_of hcall)
      exact conv_step_post_mono hxR hyR hp1 hp2 hP
    | false =>
      obtain ⟨_, _, h⟩ := bind_lift_ok h
      obtain ⟨b5, _, h⟩ := bind_lift_ok h
      cases b5 with
      | true =>
        have hcall := MBody.evalWith_call_ok h
        obtain ⟨G2, hp2, hP⟩ := hConvDelta q4 hq4 hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
          (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
          (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) (atCursor_of hcall)
        exact conv_step_post_mono hxR hyR hp1 hp2 hP
      | false =>
        have hcall := MBody.evalWith_call_ok h
        obtain ⟨G2, hp2, hP⟩ := hConvCold q4 hq4 hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
          (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
          (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) (atCursor_of hcall)
        exact conv_step_post_mono hxR hyR hp1 hp2 hP

private abbrev StepTest := Unit ⊕ DeltaResult

private noncomputable def stepPi (en : nbe.Engine) (x y : nbe.V) (pi : Bool) : DeltaRun StepTest :=
  let skip : DeltaRun StepTest := MBody.lift (ok (.inl ()))
  if _ : pi = true then
    (MBody.lift en.view).bind fun view =>
      (MBody.lift (view.is_pi y)).bind fun other =>
        if _ : other = true then
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.index (en, x, y)).bind fun a =>
            MBody.lift (let (r, e) := a
              do
                let step ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r ()
                ok (.inr (step, e)))
        else skip
  else skip

private noncomputable def stepPred (en : nbe.Engine) (x y : nbe.V) (pred : Bool) : Result StepTest :=
  if pred = true then do
    let view ← en.view
    let other ← view.has_nat_predecessor y
    if other = true then do
      let (px, e) ← en.nat_predecessor x
      let (py, e') ← e.nat_predecessor y
      ok (.inr (.Ok (.Next px py), e'))
    else ok (.inl ())
  else ok (.inl ())

private noncomputable def stepZero (en : nbe.Engine) (y : nbe.V) (zero : Bool) : Result StepTest :=
  if zero = true then do
    let view ← en.view
    let other ← view.nat_zero y
    if other = true then ok (.inr (.Ok (.Done true), en)) else ok (.inl ())
  else ok (.inl ())

private noncomputable def stepContinue (stage : DeltaRun StepTest) (next : StepRun) : StepRun :=
  stage.bind fun result => Sum.casesOn result (fun _ => next) (fun r => MBody.lift (ok r))

private noncomputable def stepTests (en : nbe.Engine) (x y : nbe.V) (unfolded : Bool) : StepRun :=
  (MBody.lift en.view).bind fun view =>
    (MBody.lift (view.is_pi x)).bind fun pi =>
      stepContinue (stepPi en x y pi) <|
        (MBody.lift en.view).bind fun view =>
          (MBody.lift (view.has_nat_predecessor x)).bind fun pred =>
            stepContinue (MBody.lift (stepPred en x y pred)) <|
              (MBody.lift en.view).bind fun view =>
                (MBody.lift (view.nat_zero x)).bind fun zero =>
                  stepContinue (MBody.lift (stepZero en y zero)) (stepHeads en x y unfolded)

private theorem stepTests_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hConvPis : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.index) q (en, x, y)))
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hConvDelta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.index) q (en, x, y, unfolded)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded)))
    {G Δ en x y unfolded ax ay r en' qS rest}
    (hinv : Inv W G Δ en) (hqS : AllReplies (LegalReply cl own) qS)
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (h : (stepTests en x y unfolded).evalWith cc (stepTests en x y unfolded).entry qS = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvStepPost W G Δ en' x y ax ay r G' := by
  dsimp only [stepTests, stepContinue] at h
  -- Stage 1: `is_pi x && is_pi y`
  obtain ⟨vw3, hvw3, h⟩ := bind_lift_ok h
  obtain ⟨bPiX, hbPiX, h⟩ := bind_lift_ok h
  obtain ⟨s1, q1, hs1, h⟩ := MBody.evalWith_bind_ok h
  have hs1Spec :
      AllReplies (LegalReply cl own) q1 ∧
      (∀ r' e1, s1 = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          match r' with
          | .Err f => FailureIn W G1 Δ e1 f
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
    cases bPiX with
    | false =>
      obtain ⟨hs1', hq1Eq⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective hs1'
      exact ⟨hq1Eq ▸ hqS, fun _ _ hc => by cases hc⟩
    | true =>
      obtain ⟨vw3a, hvw3a, hs1⟩ := bind_lift_ok hs1
      have hvw3aEq : vw3a = vw3 := Result.ok_injective (hvw3a.symm.trans hvw3)
      subst vw3a
      obtain ⟨bPiY, hbPiY, hs1⟩ := bind_lift_ok hs1
      cases bPiY with
      | false =>
        obtain ⟨hs1', hq1Eq⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1'
        exact ⟨hq1Eq ▸ hqS, fun _ _ hc => by cases hc⟩
      | true =>
        have hpiX : IsPi ax := (view_is_pi_spec hvw3 hxR hbPiX).mp rfl
        have hpiY : IsPi ay := (view_is_pi_spec hvw3 hyR hbPiY).mp rfl
        obtain ⟨⟨r1, e1⟩, qPis, hpis, hs1⟩ := bind_call_ok hs1
        have hqPis : AllReplies (LegalReply cl own) qPis := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hpis; exact allReplies_suffix hqS
        obtain ⟨hs1', hq1Eq⟩ := MBody.evalWith_lift_ok hs1
        obtain ⟨r2, hmap, hs1'⟩ := bind_eq_ok hs1'
        cases Result.ok_injective hs1'
        obtain ⟨G1, hp1, hpisPost⟩ := hConvPis qS hqS hinv hxR hyR hpiX hpiY haxB hayB hxA hyA (atCursor_of hpis)
        have hmapS := result_map_done_spec hmap
        refine ⟨hq1Eq ▸ hqPis, fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G1, hp1, ?_⟩
        cases r1 with
        | Err _ => rw [hmapS]; exact hpisPost
        | Ok b1 => rw [hmapS]; exact hpisPost
  obtain ⟨hq1, hs1Spec⟩ := hs1Spec
  cases s1 with
  | inr p1 =>
    rcases p1 with ⟨r', e1⟩
    obtain ⟨G1, hp1, hP⟩ := hs1Spec r' e1 rfl
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    refine ⟨G1, hp1, ?_⟩
    cases r' with
    | Err _ => assumption
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
  | inl _ =>
    -- Stage 2: `has_nat_predecessor x && has_nat_predecessor y`
    obtain ⟨vw4a, hvw4a, h⟩ := bind_lift_ok h
    have hvw4aEq : vw4a = vw3 := Result.ok_injective (hvw4a.symm.trans hvw3)
    subst vw4a
    obtain ⟨bPredX, hbPredX, h⟩ := bind_lift_ok h
    obtain ⟨s2, hs2, h⟩ := bind_lift_ok h
    have hs2Spec :
        (∀ r' e2, s2 = .inr (r', e2) →
          ∃ G2, EnginePost W G Δ en e2 G2 ∧
            match r' with
            | .Err f => FailureIn W G2 Δ e2 f
            | .Ok (.Done _) | .Ok (.Unfolded _ _) => False
            | .Ok (.Next a b) =>
              ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
                va.Below e2.d.val ∧ vb.Below e2.d.val ∧
                UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val a) ∧
              UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val b) ∧
                ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
                  ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                  (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                  (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
      cases bPredX with
      | false => cases Result.ok_injective hs2; exact fun _ _ hc => by cases hc
      | true =>
        obtain ⟨vw4b, hvw4b, hs2⟩ := bind_eq_ok hs2
        have hvw4bEq : vw4b = vw3 := Result.ok_injective (hvw4b.symm.trans hvw3)
        subst vw4b
        obtain ⟨bPredY, hbPredY, hs2⟩ := bind_eq_ok hs2
        cases bPredY with
        | false => cases Result.ok_injective hs2; exact fun _ _ hc => by cases hc
        | true =>
          obtain ⟨⟨px, e1⟩, hpx, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨py, e2⟩, hpy, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          obtain ⟨G1, pax, hp1, hpxR, hpredX, hpxSc, hpxUs⟩ :=
            Inv.of_nat_predecessor hinv hvw3 hxR hbPredX hpx
          obtain ⟨vw1, hvw1, hbPredY1⟩ := has_nat_predecessor_mono_cv hp1 hvw3 hbPredY
          obtain ⟨G2, pay, hp2, hpyR, hpredY, hpySc, hpyUs⟩ :=
            Inv.of_nat_predecessor hp1.inv hvw1 (hyR.mono hp1.ext) hbPredY1 hpy
          have hp12 := hp1.trans hp2
          have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
          have hG2px : G2.handles.val px = G1.handles.val px := hp2.ghost.valOrigin hpxR
          rw [hG1y] at hpyUs
          intro r' e2' hc; cases hc
          refine ⟨G2, hp12, pax, pay, hpxR.mono hp2.ext, hpyR,
            hp12.sameD.symm ▸ hpxSc en.d.val haxB, hp12.sameD.symm ▸ hpySc en.d.val hayB, ?_, ?_, ?_⟩
          · rw [hG2px]; exact hpxUs.trans usable_join_left_cv
          · exact hpyUs.trans (usable_join_right_cv hxA hyA)
          · intro Δ' _ _ hconv
            rcases hconv with hc | hc
            · exact .inl (.convNatPred (dir := true) hpredX hpredY (fun _ => hc) (fun hf => by cases hf))
            · exact .inl (.convNatPred (dir := false) hpredX hpredY (fun hf => by cases hf) (fun _ => hc))
    cases s2 with
    | inr p2 =>
      rcases p2 with ⟨r', e2⟩
      obtain ⟨G2, hp2, hP⟩ := hs2Spec r' e2 rfl
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      refine ⟨G2, hp2, ?_⟩
      cases r' with
      | Err _ => assumption
      | Ok st => cases st with | Done _ => exact False.elim hP | Next _ _ => exact hP | Unfolded _ _ => exact False.elim hP
    | inl _ =>
      -- Stage 3: `nat_zero x && nat_zero y`
      obtain ⟨vw5a, hvw5a, h⟩ := bind_lift_ok h
      have hvw5aEq : vw5a = vw3 := Result.ok_injective (hvw5a.symm.trans hvw3)
      subst vw5a
      obtain ⟨bZ1, hbZ1, h⟩ := bind_lift_ok h
      obtain ⟨s3, hs3, h⟩ := bind_lift_ok h
      have hs3Spec :
          ∀ r' e1, s3 = .inr (r', e1) →
            e1 = en ∧ r' = .Ok (.Done true) ∧ NatZeroV W ax ∧ NatZeroV W ay := by
        cases bZ1 with
        | false => cases Result.ok_injective hs3; exact fun _ _ hc => by cases hc
        | true =>
          obtain ⟨vw5b, hvw5b, hs3⟩ := bind_eq_ok hs3
          have hvw5bEq : vw5b = vw3 := Result.ok_injective (hvw5b.symm.trans hvw3)
          subst vw5b
          obtain ⟨bZ2, hbZ2, hs3⟩ := bind_eq_ok hs3
          cases bZ2 with
          | false => cases Result.ok_injective hs3; exact fun _ _ hc => by cases hc
          | true =>
            cases Result.ok_injective hs3
            intro r' e1 hc; cases hc
            exact ⟨rfl, rfl, view_nat_zero_spec hinv hvw3 hxR hbZ1, view_nat_zero_spec hinv hvw3 hyR hbZ2⟩
      cases s3 with
      | inr p3 =>
        rcases p3 with ⟨r', e1⟩
        obtain ⟨rfl, rfl, hzX, hzY⟩ := hs3Spec r' e1 rfl
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.convNatZero hzX hzY)⟩
      | inl _ =>
        exact stepHeads_spec hpre hSameHeadSrc hConvSpines hConv hConvDelta hConvCold hinv hq1
          hxR hyR haxB hayB hxA hyA (rest := rest) h

-- `conv_step` dispatches across value constructors and neutral fast paths, each with a receipt check.
/-- `conv_step_step` over the twin's pure member. -/
theorem conv_step_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hLevelEqSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (res, mid) →
        nbe.Engine.level_eq en a b = ok res)
    (hStrLitSrc : ∀ {G Δ en} q vw a, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw a).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw a).entry q = ok (res, mid) →
        nbe.View.str_literal vw a = ok res)
    (hSameHeadSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (res, mid) →
        nbe.Engine.same_head en x y = ok res)
    (hConvLams : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.index) q (en, x, y)))
    (hConvPis : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.index) q (en, x, y)))
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hConvDelta : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_delta.index) q (en, x, y, unfolded)))
    (hConvCold : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_cold.index) q (en, x, y, unfolded))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (fun arg => (convStepMember arg).evalWith cc (convStepMember arg).entry) q (en, x, y, unfolded)) := by
  unfold ConvStepSpec
  intro q hleg G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convStepMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_step.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  obtain ⟨vwa, hvwa, h⟩ := bind_lift_ok h
  have hvwaEq : vwa = vw := Result.ok_injective (hvwa.symm.trans hvw)
  subst vwa
  obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
  obtain ⟨s, qS, hs, h⟩ := MBody.evalWith_bind_ok h
  have hslotX := view_val_slot hvw hv1
  have hslotY := view_val_slot hvw hv2
  have hsSpec :
      AllReplies (LegalReply cl own) qS ∧
      (∀ e c, s = .inl (e, c) → e = en.env ∧ c = en.context) ∧
      (∀ r' e1, s = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          match r' with
          | .Err f => FailureIn W G1 Δ e1 f
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) | .Ok (.Unfolded _ _) => False) := by
    have hInl0 : ∀ {P : core.result.Result nbe.Step nbe.Fail → nbe.Engine → Prop},
        (MBody.lift (ok (Sum.inl (en.env, en.context)))).evalWith cc
          (MBody.lift (ok (Sum.inl (en.env, en.context)))).entry q = ok (s, qS) →
        AllReplies (LegalReply cl own) qS ∧
        (∀ e c, s = .inl (e, c) → e = en.env ∧ c = en.context) ∧
        (∀ r' e1, s = .inr (r', e1) → P r' e1) := fun hhs => by
      obtain ⟨hhs', hqSEq⟩ := MBody.evalWith_lift_ok hhs
      cases Result.ok_injective hhs'
      exact ⟨hqSEq ▸ hleg, (fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩), (fun _ _ hc => by cases hc)⟩
    cases v1 with
    | Lam d1 env1 body1 =>
      cases v2 with
      | Lam d2 env2 body2 =>
        have hlamX : IsLam ax := by
          obtain ⟨_, rfl⟩ := hxR.lam_shape hslotX
          trivial
        have hlamY : IsLam ay := by
          obtain ⟨_, rfl⟩ := hyR.lam_shape hslotY
          trivial
        obtain ⟨⟨r1, e1⟩, qL, hlam, hs⟩ := bind_call_ok hs
        have hqL : AllReplies (LegalReply cl own) qL := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hlam; exact allReplies_suffix hleg
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        obtain ⟨r2, hmap, hs'⟩ := bind_eq_ok hs'
        cases Result.ok_injective hs'
        obtain ⟨G1, hp1, hlamPost⟩ := hConvLams q hleg hinv hxR hyR hlamX hlamY haxB hayB hxA hyA (atCursor_of hlam)
        have hmapS := result_map_done_spec hmap
        refine ⟨hqSEq ▸ hqL, (fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G1, hp1, ?_⟩
        cases r1 with
        | Err _ => rw [hmapS]; exact hlamPost
        | Ok b1 => rw [hmapS]; exact hlamPost
      | _ => exact hInl0 hs
    | «Sort» a =>
      cases v2 with
      | «Sort» b =>
        obtain ⟨u, rfl, haR⟩ := hxR.sort_shape hslotX
        obtain ⟨v, rfl, hbR⟩ := hyR.sort_shape hslotY
        obtain ⟨⟨b1, e1⟩, qLeq, hleqB, hs⟩ := bind_body_ok hs
        have hqLeq : AllReplies (LegalReply cl own) qLeq := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hleqB; exact allReplies_suffix hleg
        have hleq := hLevelEqSrc q en a b hinv hleg _ _ hleqB
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        obtain ⟨hp1, hleqT, _⟩ := Inv.of_level_eq hinv haR hbR hleq
        refine ⟨hqSEq ▸ hqLeq, (fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, hp1, fun hb1 => ?_⟩
        have huv := hleqT hb1
        subst huv
        exact fun _ _ _ => .inl .convRefl
      | _ => exact hInl0 hs
    | Nat a =>
      cases v2 with
      | Nat b =>
        obtain ⟨ka, rfl, hnaGet⟩ := hxR.nat_shape hslotX
        obtain ⟨kb, rfl, hnbGet⟩ := hyR.nat_shape hslotY
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        obtain ⟨ia, hia, hs'⟩ := bind_eq_ok hs'
        obtain ⟨a1, ha1Idx, hs'⟩ := bind_eq_ok hs'
        obtain ⟨ib, hib, hs'⟩ := bind_eq_ok hs'
        obtain ⟨a2, ha2Idx, hs'⟩ := bind_eq_ok hs'
        obtain ⟨b1, hb1, hs'⟩ := bind_eq_ok hs'
        cases Result.ok_injective hs'
        refine ⟨hqSEq ▸ hleg, (fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, EnginePost.refl hinv, fun hb1T => ?_⟩
        subst hb1T
        have hiaV : ia.val = a.val := by
          simp only [lift] at hia; cases Result.ok_injective hia; exact usize_cast_u32_val_cv a
        have hibV : ib.val = b.val := by
          simp only [lift] at hib; cases Result.ok_injective hib; exact usize_cast_u32_val_cv b
        obtain ⟨buA, hbuAGet, hbuAVal⟩ := hnaGet
        obtain ⟨buB, hbuBGet, hbuBVal⟩ := hnbGet
        have ha1Eq : a1 = buA := Option.some.inj ((vec_index_usize_cv ha1Idx).symm.trans (hiaV ▸ hbuAGet))
        have ha2Eq : a2 = buB := Option.some.inj ((vec_index_usize_cv ha2Idx).symm.trans (hibV ▸ hbuBGet))
        have hValEq : ka = kb := by
          rw [← hbuAVal, ← hbuBVal, ← ha1Eq, ← ha2Eq]
          exact biguint_arc_eq_true hb1
        subst hValEq
        exact fun _ _ _ => .inl .convRefl
      | _ => exact hInl0 hs
    | Str a =>
      cases v2 with
      | Str b =>
        have haxEq := hxR.str_shape hslotX
        have hayEq := hyR.str_shape hslotY
        subst haxEq; subst hayEq
        obtain ⟨vwS1, hvwS1, hs⟩ := bind_lift_ok hs
        have hvwS1Eq : vwS1 = vw := Result.ok_injective (hvwS1.symm.trans hvw)
        subst vwS1
        obtain ⟨s1, qS1, hs1B, hs⟩ := bind_body_ok hs
        have hqS1 : AllReplies (LegalReply cl own) qS1 := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hs1B; exact allReplies_suffix hleg
        have hs1 := hStrLitSrc q vw a hinv hvw hleg _ _ hs1B
        obtain ⟨vwS2, hvwS2, hs⟩ := bind_lift_ok hs
        have hvwS2Eq : vwS2 = vw := Result.ok_injective (hvwS2.symm.trans hvw)
        subst vwS2
        obtain ⟨s2, qS2, hs2B, hs⟩ := bind_body_ok hs
        have hqS2 : AllReplies (LegalReply cl own) qS2 := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hs2B; exact allReplies_suffix hqS1
        have hs2 := hStrLitSrc qS1 vw b hinv hvw hqS1 _ _ hs2B
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        obtain ⟨b1, hb1, hs'⟩ := bind_eq_ok hs'
        cases Result.ok_injective hs'
        refine ⟨hqSEq ▸ hqS2, (fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, EnginePost.refl hinv, fun hb1T => ?_⟩
        subst hb1T
        obtain ⟨sa, hsa⟩ := hinv.extra.valsStr x a hslotX
        obtain ⟨sb, hsb⟩ := hinv.extra.valsStr y b hslotY
        have hlitA := str_literal_world_cv hinv hvw hsa hs1
        have hlitB := str_literal_world_cv hinv hvw hsb hs2
        have h12 : s1 = s2 := by
          unfold Str.Insts.CoreCmpPartialEqStr.eq at hb1
          exact of_decide_eq_true (Result.ok_injective hb1)
        subst h12
        have hsEq : sa = sb := strOfString_inj_cv hlitA hlitB
        subst hsEq
        exact fun _ _ _ => .inl (.convStrEq hsa hsb)
      | _ => exact hInl0 hs
    | _ => exact hInl0 hs
  obtain ⟨hqS, hsSpec1, hsSpec2⟩ := hsSpec
  cases s with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨G1, hp1, hP⟩ := hsSpec2 r' e1 rfl
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    refine ⟨G1, hp1, ?_⟩
    cases r' with
    | Err _ => assumption
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP | Unfolded _ _ => exact False.elim hP
  | inl p =>
    rcases p with ⟨eEnv, cCtx⟩
    obtain ⟨rfl, rfl⟩ := hsSpec1 eEnv cCtx rfl
    exact stepTests_spec hpre hSameHeadSrc hConvPis hConvSpines hConv hConvDelta hConvCold hinv hqS
      hxR hyR haxB hayB hxA hyA (rest := rest) h

/-! #### 4. `conv_inner.closure` -/

private noncomputable abbrev convClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member

/-- `conv_closure_step` over the twin's pure member. -/
theorem conv_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hConvStep : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStepSpec W (fun en x y unfolded =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_step.index) q (en, x, y, unfolded))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvClosureSpec W (fun c en =>
        atCursor (fun arg => (convClosureMember arg).evalWith cc (convClosureMember arg).entry) q (c, en)) := by
  unfold ConvClosureSpec
  intro q hleg G Δ en en' x y unfolded ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member.eq_body] at h
  dsimp only at h
  exact hConvStep q hleg hinv hxR hyR haxB hayB hxA hyA (atCursor_of (MBody.evalWith_call_ok h))

/-! #### 5. `conv_types` -/

private noncomputable abbrev convTypesMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.member

/-- `conv_types_step` over the twin's pure member. -/
theorem conv_types_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (fun arg => (convTypesMember arg).evalWith cc (convTypesMember arg).entry) q (en, x, y)) := by
  unfold ConvTypesSpec
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convTypesMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.member.eq_body] at h
  dsimp only at h
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  cases b with
  | true =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hxy : x = y := (v_eq_iff_cv hb).mp rfl
    subst hxy
    have haEq : ax = ay := Reads.functional hxR hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    exact hConv q hleg hinv hxR hyR haxB hayB hxA hyA (atCursor_of (MBody.evalWith_call_ok h))

end Layered.Nbe.Physical.PureTrial
