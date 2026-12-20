import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for the 6-Function Physical Gate

Invokes `core_component_body` once for each of the 20 `Proof.Core` components
comprising the physical-gate functions (`eval_leaf`, `eval_memo` + 2 closures,
`eval_memo_keyed` + 2 closures, `eval_under_args_mut`, `eval_under_args`, `apply`, `project`, `step` + closure, `whnf` + `observe_whnf` + `whnf_walk` +
`whnf_walk_inner` + `whnf_walk_inner_loop0` + `scoped_whnf`).
-/


core_component_body Proof.Core.eval_leaf
core_component_body Proof.Core.eval_memo
core_component_body Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
core_component_body Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
core_component_body Proof.Core.eval_memo_keyed
core_component_body Proof.Core.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
core_component_body Proof.Core.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
core_component_body Proof.Core.eval_under_args_mut
core_component_body Proof.Core.eval_under_args
core_component_body Proof.Core.apply
core_component_body Proof.Core.try_project
core_component_body Proof.Core.project
core_component_body Proof.Core.step_proj
core_component_body Proof.Core.step
core_component_body Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once
core_component_body Proof.Core.whnf
core_component_body Proof.Core.observe_whnf
core_component_body Proof.Core.whnf_walk
core_component_body Proof.Core.whnf_walk_inner
core_component_body Proof.Core.whnf_walk_inner_loop0
core_component_body Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf
