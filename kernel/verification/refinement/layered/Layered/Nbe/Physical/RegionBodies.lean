import Layered.Nbe.Physical.RegionWhnfLoop
import Layered.Nbe.Physical.RegionConvLoop
import Layered.Nbe.Physical.CoreBodiesE

/-! # The two walks in the evaluator's mutual recursion -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

variable {W : World} {fs : Proof.Core.Functions}

theorem whnf_walk_loop0_step (hc : CoreContract W fs) :
    WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_inner_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk_inner_loop0.eq_body]
  exact Region.whnf_loop (loop := Proof.Core.whnf_walk_inner_loop0 fs) (reduce := Proof.Core.step fs) hc.whnf_walk_loop0 hc.step

theorem whnf_walk_inner_step (hc : CoreContract W fs) :
    WhnfWalkInnerSpec W (Proof.Core.whnf_walk_inner (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk_inner.eq_body]
  exact Region.whnf_inner (loop := Proof.Core.whnf_walk_inner_loop0 fs) hc.whnf_walk_loop0

theorem whnf_walk_step (hc : CoreContract W fs) :
    WhnfWalkSpec W (Proof.Core.whnf_walk (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk.eq_body]
  exact Region.whnf_walk (inner := Proof.Core.whnf_walk_inner fs) hc.whnf_walk_inner

theorem conv_loop0_step (hc : CoreContract W fs) :
    ConvLoop0Spec W (Proof.Core.conv_inner_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.conv_inner_loop0.eq_body]
  exact Region.conv_loop (loop := Proof.Core.conv_inner_loop0 fs)
    (reduce := Proof.Core.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once fs) hc.conv_loop0 hc.conv_c

theorem conv_inner_step (hc : CoreContract W fs) :
    ConvInnerSpec W (Proof.Core.conv_inner (Proof.Core.body fs)) := by
  rw [Proof.Core.conv_inner.eq_body]
  exact Region.conv_inner (loop := Proof.Core.conv_inner_loop0 fs) hc.conv_loop0

theorem conv_fn_step (hc : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv (Proof.Core.body fs)) := by
  rw [Proof.Core.conv.eq_body]
  exact Region.conv (inner := Proof.Core.conv_inner fs) hc.conv_inner

end Layered.Nbe.Physical
