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
  eval_app_loop1 := eval_app_loop1_step hc
  eval_app_loop0 := eval_app_loop0_step hc
  eval_app_loop2 := eval_app_loop2_step hc
  eval_app_loop3 := eval_app_loop3_step hc
  eval_app_loop4 := eval_app_loop4_step hc
  eval_app_loop5 := eval_app_loop5_step hc
  eval_app_loop5_0 := eval_app_loop5_loop0_step hc
  eval_app_loop5_1 := eval_app_loop5_loop1_step hc
  eval_app_loop5_2 := eval_app_loop5_loop2_step hc
  eval_app_loop5_3 := eval_app_loop5_loop3_step hc
  local_ := local_step hc
  apply := apply_step hc
  apply_many_loop := apply_many_loop_step hc
  apply_many := apply_many_step hc
  apply_spine := apply_spine_step hc
  project := project_step hc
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

theorem engine_project_sound (W : World) :
    ProjectSpec W nbe.Engine.project :=
  Proof.Core.project.eq_functions ▸ (core_fixpoint_contract W).project

theorem engine_local_sound (W : World) :
    LocalSpec W nbe.Engine.local :=
  Proof.Core.local.eq_functions ▸ (core_fixpoint_contract W).local_


end Layered.Nbe.Physical
