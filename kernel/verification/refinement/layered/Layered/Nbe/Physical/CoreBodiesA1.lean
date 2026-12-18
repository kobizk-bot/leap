import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch A1

Invokes `core_component_body` once for each Batch A1 component:
- `scoped_eval` + closure, `eval`, `eval_compound`, `eval_let` (+ loop),
- `eval_lam_args` (`eval_lam_args_loop0` is already in `CoreBlock.lean`),
- `apply_many` (+ loop), `apply_spine`,
- `eval_app` + `eval_app_loop0..5` + inner loops (`loop5_loop{0..3}`).
-/


core_component_body Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval
core_component_body Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
core_component_body Proof.Core.eval
core_component_body Proof.Core.eval_compound
core_component_body Proof.Core.eval_let_loop
core_component_body Proof.Core.eval_let
core_component_body Proof.Core.eval_lam_args
core_component_body Proof.Core.apply_many_loop0
core_component_body Proof.Core.apply_many
core_component_body Proof.Core.apply_spine
core_component_body Proof.Core.eval_app
core_component_body Proof.Core.eval_app_loop3
core_component_body Proof.Core.eval_app_loop4
core_component_body Proof.Core.eval_app_loop5
core_component_body Proof.Core.eval_app_loop5_loop0
core_component_body Proof.Core.eval_app_loop5_loop1
core_component_body Proof.Core.eval_app_loop5_loop2
core_component_body Proof.Core.eval_app_loop5_loop3
core_component_body Proof.Core.eval_app_loop1
core_component_body Proof.Core.eval_app_loop0
core_component_body Proof.Core.eval_app_loop2
