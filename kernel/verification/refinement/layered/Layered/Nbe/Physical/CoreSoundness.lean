import Layered.Nbe.Physical.Apply
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.CheckedType
import Layered.Nbe.Physical.DeltaArith
import Layered.Nbe.Physical.Domains
import Layered.Nbe.Physical.EvalApp
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.EvalLeaf
import Layered.Nbe.Physical.EvalMemo
import Layered.Nbe.Physical.IotaHelpers
import Layered.Nbe.Physical.IotaQuot
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.Locals
import Layered.Nbe.Physical.Project
import Layered.Nbe.Physical.ProjectionType
import Layered.Nbe.Physical.SortProp
import Layered.Nbe.Physical.SpineType
import Layered.Nbe.Physical.Step
import Layered.Nbe.Physical.StringsNats
import Layered.Nbe.Physical.ValueType
import Layered.Nbe.Physical.Whnf
import Layered.Nbe.Physical.Congruence
import Layered.Nbe.Physical.Signatures
import Layered.Nbe.Physical.BindersEtaUnit
import Layered.Nbe.Physical.Conv
import Layered.Nbe.Physical.RegionBodies

/-!
# Route L Physical-Half Closure: All `Proof.Core` Components via `Proof.Core.induct`

Closes the simultaneous fixed-point induction over the entire mutual `Proof.Core`
block of `kernel/src/nbe.rs`, yielding `CoreContract W Proof.Core.functions` unconditionally,
plus direct specializations to the actual Aeneas-generated `Kernel.nbe.Engine.*` entry points.

Note: this module stays strictly inside `Layered.Nbe.Physical` (zero imports of `Metalean` or
`Layered.Nbe.Sound`).
-/

set_option autoImplicit false

open Kernel

namespace Layered.Nbe.Physical

/-- One-step closure of all components of `Proof.Core.body` under `CoreContract W`. -/
theorem core_body_step (W : World)
    (fs : Proof.Core.Functions) (hc : CoreContract W fs) :
    CoreContract W (Proof.Core.body fs) where
  eval := eval_step hc
  eval_leaf := eval_leaf_step hc
  eval_memo := eval_memo_step hc
  eval_memo_c0 := eval_memo_closure_step hc
  eval_memo_c1 := eval_memo_closure1_step hc
  eval_memo_keyed := eval_memo_keyed_step hc
  eval_memo_keyed_c := eval_memo_keyed_closure_step hc
  eval_memo_keyed_c1 := eval_memo_keyed_closure1_step hc
  eval_under_args_mut := eval_under_args_mut_step hc
  eval_under_args := eval_under_args_step hc
  eval_compound := eval_compound_step hc
  scoped_eval := scoped_eval_step hc
  scoped_eval_c := scoped_eval_closure_step hc
  eval_let_loop := eval_let_loop_step hc
  eval_let := eval_let_step hc
  eval_lam_args_loop := eval_lam_args_loop_step hc
  eval_lam_args := eval_lam_args_step hc
  eval_app := eval_app_step hc
  eval_app_loop0 := eval_app_loop0_step hc
  eval_app_loop1 := eval_app_loop1_step hc
  eval_app_loop2 := eval_app_loop2_step hc
  eval_app_loop3 := eval_app_loop3_step hc
  eval_app_loop3_0 := eval_app_loop3_loop0_step hc
  eval_app_loop3_1 := eval_app_loop3_loop1_step hc
  eval_app_loop3_2 := eval_app_loop3_loop2_step hc
  local_ := local_step hc
  apply := apply_step hc
  apply_many_loop := apply_many_loop_step hc
  apply_many := apply_many_step hc
  apply_spine := apply_spine_step hc
  try_project := try_project_step hc
  project := project_step hc
  step_proj := step_proj_step hc
  string_constructor := string_constructor_step hc
  checked_type := checked_type_step hc
  projection_type := projection_type_step hc
  step := step_step hc
  step_c := step_closure_step hc
  unfold := unfold_step hc
  iota := iota_step hc
  quot := quot_step hc
  whnf := whnf_step hc
  observe_whnf := observe_whnf_step hc
  whnf_walk := whnf_walk_step hc
  whnf_walk_inner := whnf_walk_inner_step hc
  whnf_walk_loop0 := whnf_walk_loop0_step hc
  scoped_whnf := scoped_whnf_step hc
  lam_domain := lam_domain_step hc
  ty_value := ty_value_step hc
  ty_pi := ty_pi_step hc
  pi_domain := pi_domain_step hc
  pi_apply := pi_apply_step hc
  instantiate := instantiate_step hc
  const_type := const_type_step hc
  head_type := head_type_step hc
  value_type := value_type_step hc
  value_type_c := value_type_closure_step hc
  spine_type := spine_type_step hc
  infer := infer_step hc
  value_sort_level := value_sort_level_step hc
  source_sort_level := source_sort_level_step hc
  sort_level := sort_level_step hc
  type_level := type_level_step hc
  type_level_c := type_level_closure_step hc
  type_level_cc := type_level_inner_closure_step hc
  is_prop_type := is_prop_type_step hc
  is_prop_type_c := is_prop_type_closure_step hc
  is_prop_type_cc := is_prop_type_inner_closure_step hc
  make_local := make_local_step hc
  string_list_loop := string_list_loop_step hc
  string_list := string_list_step hc
  as_nat := as_nat_step hc
  nat_from_whnf_loop := nat_from_whnf_loop_step hc
  nat_from_whnf := nat_from_whnf_step hc
  definition := definition_step hc
  unfold_body := unfold_body_step hc
  native_operands := native_operands_step hc
  native_arithmetic := native_arithmetic_step hc
  increment_operand_loop := increment_operand_loop_step hc
  increment_operand := increment_operand_step hc
  conv_types := conv_types_step hc
  k_constructor := k_constructor_step hc
  structure_eta_loop := structure_eta_loop_step hc
  structure_eta := structure_eta_step hc
  proof_only_structure_loop := proof_only_structure_loop_step hc
  proof_only_structure := proof_only_structure_step hc
  fields_are_proofs := fields_are_proofs_step hc
  fields_are_proofs_c := fields_are_proofs_closure_step hc
  major_premise_loop := major_premise_loop_step hc
  major_premise := major_premise_step hc
  constructor_of_family_loop := constructor_of_family_loop_step hc
  constructor_of_family := constructor_of_family_step hc
  same_family_instance_loop := same_family_instance_loop_step hc
  same_family_instance := same_family_instance_step hc
  spine_type_loop := spine_type_loop_step hc
  checked_head_type := checked_head_type_step hc
  checked_type_c := checked_type_closure_step hc
  checked_type_cc0 := checked_type_cc0_step hc
  checked_type_cc1 := checked_type_cc1_step hc
  checked_type_cc2 := checked_type_cc2_step hc
  projection_type_loop0 := projection_type_loop0_step hc
  projection_type_loop0_0 := projection_type_loop0_loop0_step hc
  infer_c := infer_c_step hc
  infer_c1 := infer_c1_step hc
  infer_c2 := infer_c2_step hc
  infer_compound_loop0 := infer_compound_loop0_step hc
  infer_compound_loop1 := infer_compound_loop1_step hc
  infer_compound_loop1_1 := infer_compound_loop1_1_step hc
  infer_compound_loop1_2 := infer_compound_loop1_2_step hc
  infer_compound := infer_compound_step hc
  infer_compound_c := infer_compound_c_step hc
  infer_compound_c1 := infer_compound_c1_step hc
  infer_compound_c2 := infer_compound_c2_step hc
  check_argument := check_argument_step hc
  under_congruent_step := under01Boolcongruent_stepclosure_step hc
  congruent := congruent_fn_step hc
  congruent_body := congruent_body_step hc
  congruent_step_loop := congruent_step_loop_step hc
  congruent_step := congruent_step_step hc
  congruent_step_c := congruent_step_closure_step hc
  telescope_signature_c := telescope_signature_closure_step hc
  telescope_signature := telescope_signature_step hc
  declared_signature := declared_signature_step hc
  signature := signature_step hc
  static_proof := static_proof_step hc
  proof_irrelevant := proof_irrelevant_step hc
  conv_spines_loop := conv_spines_loop_step hc
  conv_spines := conv_spines_step hc
  probe_spines_loop := probe_spines_loop_step hc
  probe_spines := probe_spines_step hc
  conv_pis_loop := conv_pis_loop_step hc
  conv_pis_c := conv_pis_closure_step hc
  conv_pis := conv_pis_step hc
  body_type := body_type_step hc
  conv_lambdas_loop := conv_lambdas_loop_step hc
  conv_lambdas_c := conv_lambdas_closure_step hc
  conv_lambdas := conv_lambdas_step hc
  conv_eta_c := conv_eta_closure_step hc
  conv_eta := conv_eta_step hc
  conv_structure_eta := conv_structure_eta_step hc
  conv_structure_eta_loop := conv_structure_eta_loop_step hc
  conv_structure_eta_c := conv_structure_eta_closure_step hc
  conv_structure_fields_loop := conv_structure_fields_loop_step hc
  conv_structure_fields := conv_structure_fields_step hc
  conv_unit := conv_unit_step hc
  infer_for_conv := infer_for_conv_step hc
  conv_cold := conv_cold_step hc
  conv_delta := conv_delta_step hc
  conv_step := conv_step_step hc
  conv_c := conv_closure_step hc
  conv_inner := conv_inner_step hc
  conv_loop0 := conv_loop0_step hc
  conv := conv_fn_step hc

/-- **Headline physical-half theorem:** the entire mutual fixed point
`Proof.Core.functions` satisfies `CoreContract W`, proved by one simultaneous fixed-point
induction `Proof.Core.induct`. -/
theorem core_fixpoint_contract (W : World) :
    CoreContract W Proof.Core.functions :=
  Proof.Core.induct (CoreContract W) (CoreContract_admissible W) (core_body_step W)

/-! ### Direct Specializations to the Generated `Kernel.nbe.Engine` Entry Points -/

theorem engine_eval_sound (W : World) :
    EvalFnSpec W nbe.Engine.eval :=
  Proof.Core.eval.eq_functions ▸ (core_fixpoint_contract W).eval

theorem engine_whnf_sound (W : World) :
    WhnfSpec W nbe.Engine.whnf :=
  Proof.Core.whnf.eq_functions ▸ (core_fixpoint_contract W).whnf

theorem engine_infer_sound (W : World) :
    InferSpec W nbe.Engine.infer :=
  Proof.Core.infer.eq_functions ▸ (core_fixpoint_contract W).infer

theorem engine_conv_sound (W : World) :
    ConvTypesSpec W nbe.Engine.conv :=
  Proof.Core.conv.eq_functions ▸ (core_fixpoint_contract W).conv

theorem engine_conv_types_sound (W : World) :
    ConvTypesSpec W nbe.Engine.conv_types :=
  Proof.Core.conv_types.eq_functions ▸ (core_fixpoint_contract W).conv_types

theorem engine_step_sound (W : World) :
    StepSpec W nbe.Engine.step :=
  Proof.Core.step.eq_functions ▸ (core_fixpoint_contract W).step

theorem engine_static_proof_sound (W : World) :
    StaticProofSpec W nbe.Engine.static_proof :=
  Proof.Core.static_proof.eq_functions ▸ (core_fixpoint_contract W).static_proof

theorem engine_infer_for_conv_sound (W : World) :
    InferForConvSpec W nbe.Engine.infer_for_conv :=
  Proof.Core.infer_for_conv.eq_functions ▸ (core_fixpoint_contract W).infer_for_conv

open Aeneas.Std Aeneas.Std.Result Leap.Refinement.Fixpoint in
private def ConvEntryPost (W : World) (G : Ghost) (Δ : Ctx) (en' : nbe.Engine) (x y : nbe.V)
    (ax ay : CVal) (r : core.result.Result Bool nbe.Fail) (G' : Ghost) : Prop :=
  match r with
  | .Err f => FailureIn W G' Δ en' f
  | .Ok b =>
    b = true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

open Aeneas.Std Aeneas.Std.Result Leap.Refinement.Fixpoint in
private theorem conv_entry_loop_sound (W : World) :
    ∀ (self : nbe.Engine) (x y : nbe.V) (e : env.Environment) (c : synthetic.Context)
      {G Δ} {ax ay : CVal} {res : (core.result.Result Bool nbe.Fail) × nbe.Engine},
      Inv W G Δ self → ReadsVal (EngineRd self) x ax → ReadsVal (EngineRd self) y ay →
      ax.Below self.d.val → ay.Below self.d.val →
      (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
      nbe.Engine.conv_entry_loop self x y e c = ok res →
      ∃ G', EnginePost W G Δ self res.2 G' ∧
        ConvEntryPost W G Δ res.2 x y ax ay res.1 G' := by
  partial_induct nbe.Engine.conv_entry_loop
  intro fn ih self x y e c G Δ ax ay res hinv hxR hyR haxB hayB hxA hyA h
  rcases res with ⟨r, en'⟩
  dsimp only at h ⊢
  obtain ⟨bEq, hbEq, h⟩ := bind_eq_ok h
  cases bEq with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := of_decide_eq_true (Result.ok_injective hbEq)
    subst hxy
    have haEq : ax = ay := Reads.functional hxR hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨rSc, e1⟩, hsc, h⟩ := bind_eq_ok h
    obtain ⟨hpSc, hsameSc, herrSc, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
    cases rSc with
    | Err f =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hpSc, herrSc f rfl⟩
    | Ok bSc =>
      have he1Eq : e1 = self := hsameSc bSc rfl
      subst e1
      cases bSc with
      | true =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.convCong (.congClosure (hscSound rfl)))⟩
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨b1, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hsSpec :
            (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G Δ self e2 G2) ∧
            (∀ e2 x2 y2 e' c', s = .inr (.inl (e2, x2, y2, e', c')) →
              ∃ G2 ax2, EnginePost W G Δ self e2 G2 ∧
                y2 = y ∧ ReadsVal (EngineRd e2) x2 ax2 ∧ ax2.Below e2.d.val ∧
                UsableBy (G.handles.val x) (G2.handles.val x2) ∧
                Evidence W G2.locals (G.handles.val x) (.step ax ax2)) ∧
            (∀ r' e2, s = .inr (.inr (r', e2)) →
              ∃ G2, EnginePost W G Δ self e2 G2 ∧
                match r' with
                | .Err f => FailureIn W G2 Δ e2 f
                | .Ok _ => False) := by
          cases b1 with
          | false =>
            cases Result.ok_injective hs
            exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩),
              (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
          | true =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨b2, _, hs⟩ := bind_eq_ok hs
            cases b2 with
            | false =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩),
                (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨⟨r1, e2⟩, hst, hs⟩ := bind_eq_ok hs
              obtain ⟨G2, hp2, hstP⟩ := engine_step_sound W hinv hxR haxB hxA hst
              cases r1 with
              | Err f =>
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G2, hp2, hstP⟩)⟩
              | Ok opt =>
                cases opt with
                | none =>
                  cases Result.ok_injective hs
                  exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩),
                    (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
                | some x2 =>
                  cases Result.ok_injective hs
                  obtain ⟨ax2, hx2R, hax2Sc, hx2Us, hx2Ev⟩ := hstP
                  refine ⟨(fun _ hc => by cases hc), ?_, (fun _ _ hc => by cases hc)⟩
                  intro _ _ _ _ _ hc; cases hc
                  exact ⟨G2, ax2, hp2, rfl, hx2R, hp2.sameD.symm ▸ hax2Sc self.d.val haxB, hx2Us, hx2Ev⟩
        cases s with
        | inr s1 =>
          cases s1 with
          | inr p =>
            rcases p with ⟨r', e2⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G2, hp2, hf2⟩ := hsSpec.2.2 r' e2 rfl
            refine ⟨G2, hp2, ?_⟩
            cases r' with
            | Err _ => exact hf2
            | Ok _ => exact False.elim hf2
          | inl t =>
            rcases t with ⟨e2, x2, y2, e', c'⟩
            obtain ⟨G2, ax2, hp2, hy2Eq, hx2R, hax2B, hx2Us, hx2Ev⟩ := hsSpec.2.1 e2 x2 y2 e' c' rfl
            subst y2
            have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
            obtain ⟨G', hp', hres⟩ := ih e2 x2 y e' c' hp2.inv hx2R (hyR.mono hp2.ext) hax2B (hp2.sameD.symm ▸ hayB)
              (hx2Us Δ hxA) (hG2y.symm ▸ hyA) h
            refine ⟨G', hp2.trans hp', ?_⟩
            cases r with
            | Err _ => exact hres
            | Ok b =>
              intro hb Δ' hcur hal'
              have hxA' : (G.handles.val x).Allows Δ' :=
                (LocalOrigin.join_allows_refines hxA hyA).2.1 Δ' hal'
              have hyA' : (G.handles.val y).Allows Δ' :=
                (LocalOrigin.join_allows_refines hxA hyA).2.2 Δ' hal'
              have hal2' : ((G2.handles.val x2).join (G2.handles.val y)).Allows Δ' :=
                (LocalOrigin.join_allows_refines (hx2Us Δ' hxA') (hG2y.symm ▸ hyA')).1
              have hconv := hres hb Δ' hcur hal2'
              have hs' := (Evidence.mono_locals hp'.ghost.locals hx2Ev) Δ' hcur hxA'
              rcases hconv with hc | hc
              · exact .inl (.convStepL (dir := true) hs' (fun _ => hc) (fun hf => by cases hf))
              · exact .inl (.convStepL (dir := false) hs' (fun hf => by cases hf) (fun _ => hc))
        | inl e2 =>
          obtain ⟨G2, hp2⟩ := hsSpec.1 e2 rfl
          have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
          have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨b2, _, h⟩ := bind_eq_ok h
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          have hs1Spec :
              (∀ e3, s1 = .inl e3 → ∃ G3, EnginePost W G Δ self e3 G3) ∧
              (∀ e3 x3 y3 e' c', s1 = .inr (.inl (e3, x3, y3, e', c')) →
                ∃ G3 ay3, EnginePost W G Δ self e3 G3 ∧
                  x3 = x ∧ ReadsVal (EngineRd e3) y3 ay3 ∧ ay3.Below e3.d.val ∧
                  UsableBy (G.handles.val y) (G3.handles.val y3) ∧
                  Evidence W G3.locals (G.handles.val y) (.step ay ay3)) ∧
              (∀ r' e3, s1 = .inr (.inr (r', e3)) →
                ∃ G3, EnginePost W G Δ self e3 G3 ∧
                  match r' with
                  | .Err f => FailureIn W G3 Δ e3 f
                  | .Ok _ => False) := by
            cases b2 with
            | false =>
              cases Result.ok_injective hs1
              exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩),
                (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨b3, _, hs1⟩ := bind_eq_ok hs1
              cases b3 with
              | false =>
                cases Result.ok_injective hs1
                exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩),
                  (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
              | true =>
                obtain ⟨⟨r1, e3⟩, hst, hs1⟩ := bind_eq_ok hs1
                obtain ⟨G3, hp3, hstP⟩ := engine_step_sound W hp2.inv (hyR.mono hp2.ext)
                  (hp2.sameD.symm ▸ hayB) (hG2y.symm ▸ hyA) hst
                have hp23 := hp2.trans hp3
                cases r1 with
                | Err f =>
                  cases Result.ok_injective hs1
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G3, hp23, hstP⟩)⟩
                | Ok opt =>
                  cases opt with
                  | none =>
                    cases Result.ok_injective hs1
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp23⟩),
                      (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
                  | some y3 =>
                    cases Result.ok_injective hs1
                    obtain ⟨ay3, hy3R, hay3Sc, hy3Us, hy3Ev⟩ := hstP
                    rw [hG2y] at hy3Us hy3Ev
                    refine ⟨(fun _ hc => by cases hc), ?_, (fun _ _ hc => by cases hc)⟩
                    intro _ _ _ _ _ hc; cases hc
                    exact ⟨G3, ay3, hp23, rfl, hy3R, hp23.sameD.symm ▸ hay3Sc self.d.val hayB, hy3Us, hy3Ev⟩
          cases s1 with
          | inr s2 =>
            cases s2 with
            | inr p =>
              rcases p with ⟨r', e3⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨G3, hp3, hf3⟩ := hs1Spec.2.2 r' e3 rfl
              refine ⟨G3, hp3, ?_⟩
              cases r' with
              | Err _ => exact hf3
              | Ok _ => exact False.elim hf3
            | inl t =>
              rcases t with ⟨e3, x3, y3, e', c'⟩
              obtain ⟨G3, ay3, hp3, hx3Eq, hy3R, hay3B, hy3Us, hy3Ev⟩ := hs1Spec.2.1 e3 x3 y3 e' c' rfl
              subst x3
              have hG3x : G3.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
              obtain ⟨G', hp', hres⟩ := ih e3 x y3 e' c' hp3.inv (hxR.mono hp3.ext) hy3R (hp3.sameD.symm ▸ haxB) hay3B
                (hG3x.symm ▸ hxA) (hy3Us Δ hyA) h
              refine ⟨G', hp3.trans hp', ?_⟩
              cases r with
              | Err _ => exact hres
              | Ok b =>
                intro hb Δ' hcur hal'
                have hxA' : (G.handles.val x).Allows Δ' :=
                  (LocalOrigin.join_allows_refines hxA hyA).2.1 Δ' hal'
                have hyA' : (G.handles.val y).Allows Δ' :=
                  (LocalOrigin.join_allows_refines hxA hyA).2.2 Δ' hal'
                have hal3' : ((G3.handles.val x).join (G3.handles.val y3)).Allows Δ' :=
                  (LocalOrigin.join_allows_refines (hG3x.symm ▸ hxA') (hy3Us Δ' hyA')).1
                have hconv := hres hb Δ' hcur hal3'
                have hs' := (Evidence.mono_locals hp'.ghost.locals hy3Ev) Δ' hcur hyA'
                rcases hconv with hc | hc
                · exact .inl (.convStepR (dir := true) hs' (fun _ => hc) (fun hf => by cases hf))
                · exact .inl (.convStepR (dir := false) hs' (fun hf => by cases hf) (fun _ => hc))
          | inl e3 =>
            obtain ⟨G3, hp3⟩ := hs1Spec.1 e3 rfl
            have finishConv : ∀ {GCur eCur} (hpCur : EnginePost W G Δ self eCur GCur),
                nbe.Engine.conv eCur x y = ok (r, en') →
                ∃ G', EnginePost W G Δ self en' G' ∧
                  ConvEntryPost W G Δ en' x y ax ay r G' := by
              intro GCur eCur hpCur hcv
              have hGx := hpCur.ghost.valOrigin hxR
              have hGy := hpCur.ghost.valOrigin hyR
              obtain ⟨G', hp', hP⟩ := engine_conv_sound W hpCur.inv
                (hxR.mono hpCur.ext) (hyR.mono hpCur.ext)
                (hpCur.sameD.symm ▸ haxB) (hpCur.sameD.symm ▸ hayB)
                (hGx.symm ▸ hxA) (hGy.symm ▸ hyA) hcv
              refine ⟨G', hpCur.trans hp', ?_⟩
              cases r with
              | Err _ => exact hP
              | Ok b => rw [hGx, hGy] at hP; exact hP
            obtain ⟨⟨b3, e4⟩, hsoa, h⟩ := bind_eq_ok h
            have hp34 := same_opaque_atom_spec hp3.inv (hxR.mono hp3.ext) (hyR.mono hp3.ext) hsoa
            have hp4 := hp3.trans hp34
            cases b3 with
            | true =>
              exact finishConv hp4 h
            | false =>
              obtain ⟨⟨r1, e5⟩, hcpo1, h⟩ := bind_eq_ok h
              obtain ⟨hp45, hfail1⟩ := check_proj_opaque_spec hp4.inv hcpo1
              have hp5 := hp4.trans hp45
              cases r1 with
              | Err f =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G3, hp5, hfail1 f rfl⟩
              | Ok _ =>
                obtain ⟨⟨r2, e6⟩, hcpo2, h⟩ := bind_eq_ok h
                obtain ⟨hp56, hfail2⟩ := check_proj_opaque_spec hp5.inv hcpo2
                have hp6 := hp5.trans hp56
                cases r2 with
                | Err f =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G3, hp6, hfail2 f rfl⟩
                | Ok _ =>
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨cheap, _, h⟩ := bind_eq_ok h
                  cases cheap with
                  | true =>
                    simp only [↓reduceIte] at h
                    exact finishConv hp6 h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    obtain ⟨b5, _, h⟩ := bind_eq_ok h
                    cases b5 with
                    | true =>
                      simp only [↓reduceIte] at h
                      exact finishConv hp6 h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨⟨r3, e7⟩, hsp, h⟩ := bind_eq_ok h
                      obtain ⟨G7, hp67, hspFail⟩ := engine_static_proof_sound W hp6.inv hsp
                      have hp7 := hp6.trans hp67
                      cases r3 with
                      | Err f =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G7, hp7, hspFail f rfl⟩
                      | Ok _ =>
                        obtain ⟨b6, _, h⟩ := bind_eq_ok h
                        cases b6 with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at h
                          exact finishConv hp7 h
                        | true =>
                          simp only [↓reduceIte] at h
                          have hG7x : G7.handles.val x = G.handles.val x := hp7.ghost.valOrigin hxR
                          obtain ⟨⟨r4, e8⟩, hifc, h⟩ := bind_eq_ok h
                          obtain ⟨G8, hp78, hifcP⟩ := engine_infer_for_conv_sound W hp7.inv
                            (hxR.mono hp7.ext) (hp7.sameD.symm ▸ haxB) (hG7x.symm ▸ hxA) hifc
                          have hp8 := hp7.trans hp78
                          cases r4 with
                          | Err f =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G8, hp8, hifcP⟩
                          | Ok _ =>
                            exact finishConv hp8 h

theorem engine_conv_entry_sound (W : World) :
    ConvTypesSpec W nbe.Engine.conv_entry := by
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  exact conv_entry_loop_sound W en x y en.env en.context hinv hxR hyR haxB hayB hxA hyA h

theorem engine_is_prop_type_sound (W : World) :
    IsPropTypeSpec W nbe.Engine.is_prop_type :=
  Proof.Core.is_prop_type.eq_functions ▸ (core_fixpoint_contract W).is_prop_type

theorem engine_sort_level_sound (W : World) :
    SortLevelSpec W nbe.Engine.sort_level :=
  Proof.Core.sort_level.eq_functions ▸ (core_fixpoint_contract W).sort_level

theorem engine_type_level_sound (W : World) :
    TypeLevelSpec W nbe.Engine.type_level :=
  Proof.Core.type_level.eq_functions ▸ (core_fixpoint_contract W).type_level

theorem engine_value_type_sound (W : World) :
    ValueTypeSpec W nbe.Engine.value_type :=
  Proof.Core.value_type.eq_functions ▸ (core_fixpoint_contract W).value_type

theorem engine_checked_type_sound (W : World) :
    CheckedTypeSpec W nbe.Engine.checked_type :=
  Proof.Core.checked_type.eq_functions ▸ (core_fixpoint_contract W).checked_type

theorem engine_apply_sound (W : World) :
    ApplySpec W nbe.Engine.apply :=
  Proof.Core.apply.eq_functions ▸ (core_fixpoint_contract W).apply

theorem engine_apply_spine_sound (W : World) :
    ApplySpineSpec W nbe.Engine.apply_spine :=
  Proof.Core.apply_spine.eq_functions ▸ (core_fixpoint_contract W).apply_spine

theorem engine_project_sound (W : World) :
    ProjectSpec W nbe.Engine.project :=
  Proof.Core.project.eq_functions ▸ (core_fixpoint_contract W).project

theorem engine_local_sound (W : World) :
    LocalSpec W nbe.Engine.local :=
  Proof.Core.local.eq_functions ▸ (core_fixpoint_contract W).local_


end Layered.Nbe.Physical
