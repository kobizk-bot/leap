import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch E

Invokes `core_component_body` once for each of the 39 Batch E conversion components:
- Congruence (6): `under01Boolcongruent_stepclosure`, `congruent`, `congruent_body`,
  `congruent_step_loop`, `congruent_step`, `congruent_step.closure`
- Signatures, proof irrelevance, spines (10): `telescope_signature.closure`,
  `telescope_signature`, `declared_signature`, `signature`, `static_proof`,
  `proof_irrelevant`, `conv_spines_loop`, `conv_spines`, `probe_spines_loop`, `probe_spines`
- Binders, eta, structure eta, unit (15): `conv_pis.closure.call_mut_loop`,
  `conv_pis.closure.call_mut`, `conv_pis`, `body_type`, `conv_lambdas.closure.call_mut_loop`,
  `conv_lambdas.closure.call_mut`, `conv_lambdas`, `conv_eta.closure`, `conv_eta`,
  `conv_structure_eta`, `conv_structure_eta.closure.call_mut_loop`, `conv_structure_eta.closure.call_mut`,
  `conv_structure_fields_loop`, `conv_structure_fields`, `conv_unit`
- Main conversion driver (8): `conv_cold`, `conv_delta`, `conv_step`, `conv_inner.closure`,
  `conv_inner`, `conv_inner_loop0`, `conv`, `conv_types`
-/


core_component_body Proof.Core.under01Boolcongruent_stepclosure
core_component_body Proof.Core.congruent
core_component_body Proof.Core.congruent_body
core_component_body Proof.Core.congruent_step_loop
core_component_body Proof.Core.congruent_step
core_component_body Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once
core_component_body Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once
core_component_body Proof.Core.telescope_signature
core_component_body Proof.Core.declared_signature
core_component_body Proof.Core.signature
core_component_body Proof.Core.static_proof
core_component_body Proof.Core.proof_irrelevant
core_component_body Proof.Core.conv_spines_loop
core_component_body Proof.Core.conv_spines
core_component_body Proof.Core.probe_spines_loop
core_component_body Proof.Core.probe_spines
core_component_body Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
core_component_body Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
core_component_body Proof.Core.conv_pis
core_component_body Proof.Core.body_type
core_component_body Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
core_component_body Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
core_component_body Proof.Core.conv_lambdas
core_component_body Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once
core_component_body Proof.Core.conv_eta
core_component_body Proof.Core.conv_structure_eta
core_component_body Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
core_component_body Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
core_component_body Proof.Core.conv_structure_fields_loop
core_component_body Proof.Core.conv_structure_fields
core_component_body Proof.Core.conv_unit
core_component_body Proof.Core.infer_for_conv
core_component_body Proof.Core.conv_cold
core_component_body Proof.Core.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once
core_component_body Proof.Core.conv_inner
core_component_body Proof.Core.conv_inner_loop0
core_component_body Proof.Core.conv
core_component_body Proof.Core.conv_types
