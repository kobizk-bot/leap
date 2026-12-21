import Layered.Nbe.Physical.ChainReplay
import Layered.Stateful.EvalPollSimWF
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.Twin.Bodies.L015_1
import Lean

/-!
# Shared `MBody` False-Poll Simulation Machinery & 53 External Callee Adapters (`EvalPollSimMutualBase`)

Provides:
1. Uniform `ext_sim` lemmas for all 53 external `MBody.ofBody` callees of `L014_0`, taking only
   `StaticTransferWF t₀ env₀`, `TEUCFrame.holds` on inputs, `AllReplies (LegalReply pureClosures own) q`,
   and `∀ used, q = used ++ rest → AllFalsePolls used`.
2. `MBody` lockstep simulation combinators and the `solveMBodySim` / `derive_l014_step` metaprogram.
3. Concrete `L014Spec` for `Body.mutual_spec` over all 149 members of `L014_0` (handling members
   `conv_lambdas` and `conv_pis` closure writebacks via their `back2`-preserving existential postcondition).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF

namespace Layered.Stateful.EvalPollSim.Ext
open Layered.Nbe.Physical Layered.Stateful.EvalPollSim.WF

theorem congruent_chain_src {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
      (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.congruent_chain en x y = Result.ok r :=
by
  refine ChainReplay.congruent_chain_src ?_ (by intros; exact absent_arguments_src (by assumption) (by assumption) (by assumption)) ?_ hwf hq h
  · intro e x y own q rest b e' wf legal run
    have src := same_head_src wf legal run
    have ff := WF.nbe.Engine.same_head.teuc_wf _ _ _ e x y _ (teuc_of_evalTransferWF e wf) src
    exact ⟨src, evalTransferWF_of_teuc (WF.EvalTransferWF.toStatic wf) ff.2⟩
  · intro e x y b e' wf src
    have ff := WF.nbe.Engine.absent_pair.teuc_wf _ _ _ e x y _ (teuc_of_evalTransferWF e wf) src
    exact evalTransferWF_of_teuc (WF.EvalTransferWF.toStatic wf) ff.2

end Layered.Stateful.EvalPollSim.Ext

namespace Layered.Stateful.EvalPollSim.Mutual

/-! ### 1. Extra `TEUCFrame` instances for `nbe.View`, `scope_backend.Storage`, `Arena Univ` -/

instance : TEUCFrame nbe.View where
  holds := fun t₀ env₀ _ vw => vw.t = t₀ ∧ vw.env = env₀

instance : TEUCFrame scope_backend.Storage where
  holds := fun t₀ _ _ st => st = t₀.scope

instance : TEUCFrame (verified_arena.Arena level_ast.Univ) where
  holds := fun _ _ _ a => ArenaWF a

theorem engine_view_teuc {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {en : nbe.Engine} {vw : nbe.View}
    (h : nbe.Engine.view en = Result.ok vw) (he : TEUCFrame.holds t₀ env₀ ctx₀ en) :
    TEUCFrame.holds t₀ env₀ ctx₀ vw := by
  unfold nbe.Engine.view at h
  cases Result.ok_injective h
  exact ⟨he.1, he.2.1⟩

theorem terms_deref_teuc {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {t : term.Terms} {st : scope_backend.Storage}
    (h : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok st)
    (ht : TEUCFrame.holds t₀ env₀ ctx₀ t) :
    TEUCFrame.holds t₀ env₀ ctx₀ st := by
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  cases Result.ok_injective h
  exact congrArg term.Terms.scope ht

derive_tok_ok Kernel.nbe.Engine.positive_under_loop
derive_tok_ok Kernel.nbe.Engine.positive_under
derive_tok_ok Kernel.nbe.Engine.positive_instance

/-! ### 2. `AllFalsePolls` cursor splitting helpers -/

theorem allFalsePolls_append_left {u₁ u₂ : Cursor pureSignature}
    (h : AllFalsePolls (u₁ ++ u₂)) : AllFalsePolls u₁ :=
  fun r hr => h r (List.mem_append_left _ hr)

theorem allFalsePolls_append_right {u₁ u₂ : Cursor pureSignature}
    (h : AllFalsePolls (u₁ ++ u₂)) : AllFalsePolls u₂ :=
  fun r hr => h r (List.mem_append_right _ hr)

/-! ### 3. All 53 uniform `ext_sim` lemmas for `L014_0`'s `MBody.ofBody` callees -/

section ExtSim

variable {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
  {own : Option InputId} {q rest : Cursor pureSignature}

-- 1-2. Polling externals: `heartbeat` and `charge_probe`
theorem nbe.Engine.heartbeat.ext_sim
    (_ : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (_ : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = Result.ok (r, rest)) :
    nbe.Engine.heartbeat (HasWithToken.setTok tok₀ en) = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  obtain ⟨res, en'⟩ := r
  obtain ⟨htok, ht, henv, hctx, hs, _⟩ := heartbeat_false_poll run hfalse
  exact ⟨htok tok₀, trivial, ht.trans he.1, henv.trans he.2.1, hctx.trans he.2.2.1,
    hs ▸ he.2.2.2.1, hs ▸ he.2.2.2.2⟩

theorem nbe.Engine.charge_probe.ext_sim
    (_ : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (_ : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = Result.ok (r, rest)) :
    nbe.Engine.charge_probe (HasWithToken.setTok tok₀ en) = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  obtain ⟨res, en'⟩ := r
  obtain ⟨htok, ht, henv, hctx, hs, _⟩ := charge_probe_false_poll run hfalse
  exact ⟨htok tok₀, trivial, ht.trans he.1, henv.trans he.2.1, hctx.trans he.2.2.1,
    hs ▸ he.2.2.2.1, hs ▸ he.2.2.2.2⟩

-- 3-31. 29 `nbe.Engine.*` non-polling externals
theorem nbe.Engine.absent_arguments.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {r : U64 × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
      (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = Result.ok (r, rest)) :
    nbe.Engine.absent_arguments (HasWithToken.setTok tok₀ en) n = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := absent_arguments_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.absent_arguments.tok_ok tok₀ en n r hsrc,
    WF.nbe.Engine.absent_arguments.teuc_wf t₀ env₀ ctx₀ en n r he hsrc⟩

theorem nbe.Engine.apply_many_loop0_loop0.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {args : Slice nbe.V} {en : nbe.Engine} {f : nbe.V} {i : Usize} {i1 : U32}
    {env1 : nbe.EnvId} {body : U32} {env2 : nbe.EnvId} {body1 : U32} {i2 : Usize} {body2 : U32}
    {e1 : env.Environment} {c : synthetic.Context} {r : nbe.Engine × Usize × U32}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (he1 : TEUCFrame.holds t₀ env₀ ctx₀ e1)
    (hc : TEUCFrame.holds t₀ env₀ ctx₀ c)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).eval
      (Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).entry q = Result.ok (r, rest)) :
    nbe.Engine.apply_many_loop0_loop0 args (HasWithToken.setTok tok₀ en) f i i1 env1 body env2 body1 i2 body2 e1 c =
      Result.ok (HasWithToken.setTok tok₀ r) ∧ TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := apply_many_loop0_loop0_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.apply_many_loop0_loop0.tok_ok tok₀ args en f i i1 env1 body env2 body1 i2 body2 e1 c r hsrc,
    WF.nbe.Engine.apply_many_loop0_loop0.teuc_wf t₀ env₀ ctx₀ args en f i i1 env1 body env2 body1 i2 body2 e1 c r he he1 hc hsrc⟩

theorem nbe.Engine.binds_unused.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {p : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.binds_unused en p).eval
      (Twin.Body.Kernel.nbe.Engine.binds_unused en p).entry q = Result.ok (r, rest)) :
    nbe.Engine.binds_unused (HasWithToken.setTok tok₀ en) p = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := binds_unused_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.binds_unused.tok_ok tok₀ en p r hsrc,
    WF.nbe.Engine.binds_unused.teuc_wf t₀ env₀ ctx₀ en p r he hsrc⟩

theorem nbe.Engine.check_constant.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.check_constant en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.check_constant en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.check_constant (HasWithToken.setTok tok₀ en) n levels = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := check_constant_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.check_constant.tok_ok tok₀ en n levels r hsrc,
    WF.nbe.Engine.check_constant.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc⟩

theorem nbe.Engine.check_proj_opaque.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {v : nbe.V} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).eval
      (Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).entry q = Result.ok (r, rest)) :
    nbe.Engine.check_proj_opaque (HasWithToken.setTok tok₀ en) v = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := check_proj_opaque_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.check_proj_opaque.tok_ok tok₀ en v r hsrc,
    WF.nbe.Engine.check_proj_opaque.teuc_wf t₀ env₀ ctx₀ en v r he hsrc⟩

theorem nbe.Engine.same_opaque_atom.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {x y : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.same_opaque_atom (HasWithToken.setTok tok₀ en) x y = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := same_opaque_atom_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.same_opaque_atom.tok_ok tok₀ en x y r hsrc,
    WF.nbe.Engine.same_opaque_atom.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc⟩

theorem nbe.Engine.const_levels.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {e : U32} {r : nbe.List × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.const_levels en e).eval
      (Twin.Body.Kernel.nbe.Engine.const_levels en e).entry q = Result.ok (r, rest)) :
    nbe.Engine.const_levels (HasWithToken.setTok tok₀ en) e = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := const_levels_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.const_levels.tok_ok tok₀ en e r hsrc,
    WF.nbe.Engine.const_levels.teuc_wf t₀ env₀ ctx₀ en e r he hsrc⟩

theorem nbe.Engine.constant.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {r : nbe.V × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.constant en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.constant en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.constant (HasWithToken.setTok tok₀ en) n levels = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := constant_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.constant.tok_ok tok₀ en n levels r hsrc,
    WF.nbe.Engine.constant.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc⟩

theorem nbe.Engine.decl.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.decl en n).eval
      (Twin.Body.Kernel.nbe.Engine.decl en n).entry q = Result.ok (r, rest)) :
    nbe.Engine.decl (HasWithToken.setTok tok₀ en) n = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := decl_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.decl.tok_ok tok₀ en n r hsrc,
    WF.nbe.Engine.decl.teuc_wf t₀ env₀ ctx₀ en n r he hsrc⟩

theorem nbe.Engine.eval_const_head.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {env1 : nbe.EnvId} {head : U32} {hp_node : scope_backend.PackedNode}
    {r : nbe.Head × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).eval
      (Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).entry q = Result.ok (r, rest)) :
    nbe.Engine.eval_const_head (HasWithToken.setTok tok₀ en) env1 head hp_node = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := eval_const_head_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.eval_const_head.tok_ok tok₀ en env1 head hp_node r hsrc,
    WF.nbe.Engine.eval_const_head.teuc_wf t₀ env₀ ctx₀ en env1 head hp_node r he hsrc⟩

theorem nbe.Engine.fast_key_env_inline.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {m : scope_backend.PackedMeta}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).eval
      (Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).entry q = Result.ok (r, rest)) :
    nbe.Engine.fast_key_env_inline (HasWithToken.setTok tok₀ en) env1 e m = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := fast_key_env_inline_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.fast_key_env_inline.tok_ok tok₀ en env1 e m r hsrc,
    WF.nbe.Engine.fast_key_env_inline.teuc_wf t₀ env₀ ctx₀ en env1 e m r he hsrc⟩

theorem nbe.Engine.impl.known.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {k : Option U32} {what : Str} {r : core.result.Result U32 nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
      (Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = Result.ok (r, rest)) :
    nbe.Engine.impl.known (HasWithToken.setTok tok₀ en) k what = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := known_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.impl.known.tok_ok tok₀ en k what r hsrc,
    WF.nbe.Engine.impl.known.teuc_wf t₀ env₀ ctx₀ en k what r he hsrc⟩

theorem nbe.Engine.impl.string_expansion_supported.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).eval
      (Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).entry q = Result.ok (r, rest)) :
    nbe.Engine.impl.string_expansion_supported (HasWithToken.setTok tok₀ en) = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := string_expansion_supported_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.impl.string_expansion_supported.tok_ok tok₀ en r hsrc,
    WF.nbe.Engine.impl.string_expansion_supported.teuc_wf t₀ env₀ ctx₀ en r he hsrc⟩

theorem nbe.Engine.import_level.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {l : U32} {r : U32 × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.import_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.import_level en l).entry q = Result.ok (r, rest)) :
    nbe.Engine.import_level (HasWithToken.setTok tok₀ en) l = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := import_level_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.import_level.tok_ok tok₀ en l r hsrc,
    WF.nbe.Engine.import_level.teuc_wf t₀ env₀ ctx₀ en l r he hsrc⟩

theorem nbe.Engine.infer_compound_loop1_loop0.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {iter : core.ops.range.Range Usize} {en : nbe.Engine} {check1 : Bool}
    {env1 : nbe.EnvId} {e : U32} {p : scope_backend.PackedNode}
    {first_f first_a head : U32} {hp_node : scope_backend.PackedNode}
    {args : Slice U32} {head_env : nbe.EnvId} {args_len : Usize} {t : nbe.Ty}
    {idx : Usize} {function i : U32} {e1 : env.Environment} {c : synthetic.Context}
    {args1 : Slice U32} {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta} {e3 : env.Environment} {c2 : synthetic.Context}
    {r : nbe.Engine × U32}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (he1 : TEUCFrame.holds t₀ env₀ ctx₀ e1) (hc : TEUCFrame.holds t₀ env₀ ctx₀ c)
    (he2 : TEUCFrame.holds t₀ env₀ ctx₀ e2) (hc1 : TEUCFrame.holds t₀ env₀ ctx₀ c1)
    (he3 : TEUCFrame.holds t₀ env₀ ctx₀ e3) (hc2 : TEUCFrame.holds t₀ env₀ ctx₀ c2)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
        s s1 s2 e2 c1 s3 s4 s5 e3 c2).eval
      (Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
        s s1 s2 e2 c1 s3 s4 s5 e3 c2).entry q = Result.ok (r, rest)) :
    nbe.Engine.infer_compound_loop1_loop0 iter (HasWithToken.setTok tok₀ en) check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
        s s1 s2 e2 c1 s3 s4 s5 e3 c2 =
      Result.ok (HasWithToken.setTok tok₀ r) ∧ TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := infer_compound_loop1_loop0_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.infer_compound_loop1_loop0.tok_ok tok₀ iter en check1 env1 e p
      first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
      s s1 s2 e2 c1 s3 s4 s5 e3 c2 r hsrc,
    WF.nbe.Engine.infer_compound_loop1_loop0.teuc_wf t₀ env₀ ctx₀ iter en check1 env1 e p
      first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
      s s1 s2 e2 c1 s3 s4 s5 e3 c2 r he he1 hc he2 hc1 he3 hc2 hsrc⟩

theorem nbe.Engine.level_eq.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {a b : U32} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
      (Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = Result.ok (r, rest)) :
    nbe.Engine.level_eq (HasWithToken.setTok tok₀ en) a b = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := level_eq_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.level_eq.tok_ok tok₀ en a b r hsrc,
    WF.nbe.Engine.level_eq.teuc_wf t₀ env₀ ctx₀ en a b r he hsrc⟩

theorem nbe.Engine.levels_eq.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {a b : nbe.List} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.levels_eq en a b).eval
      (Twin.Body.Kernel.nbe.Engine.levels_eq en a b).entry q = Result.ok (r, rest)) :
    nbe.Engine.levels_eq (HasWithToken.setTok tok₀ en) a b = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := levels_eq_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.levels_eq.tok_ok tok₀ en a b r hsrc,
    WF.nbe.Engine.levels_eq.teuc_wf t₀ env₀ ctx₀ en a b r he hsrc⟩

theorem nbe.Engine.literal.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {e : U32} {r : nbe.V × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.literal en e).eval
      (Twin.Body.Kernel.nbe.Engine.literal en e).entry q = Result.ok (r, rest)) :
    nbe.Engine.literal (HasWithToken.setTok tok₀ en) e = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := literal_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.literal.tok_ok tok₀ en e r hsrc,
    WF.nbe.Engine.literal.teuc_wf t₀ env₀ ctx₀ en e r he hsrc⟩

theorem nbe.Engine.major_function_expected.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {args : Slice nbe.V}
    {r : nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).eval
      (Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).entry q = Result.ok (r, rest)) :
    nbe.Engine.major_function_expected (HasWithToken.setTok tok₀ en) n levels args =
      Result.ok (HasWithToken.setTok tok₀ r) ∧ TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := major_function_expected_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.major_function_expected.tok_ok tok₀ en n levels args r hsrc,
    WF.nbe.Engine.major_function_expected.teuc_wf t₀ env₀ ctx₀ en n levels args r he hsrc⟩

theorem nbe.Engine.named.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {levels : Slice U32} {r : nbe.V × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.named en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.named en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.named (HasWithToken.setTok tok₀ en) n levels = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := named_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.named.tok_ok tok₀ en n levels r hsrc,
    WF.nbe.Engine.named.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc⟩

theorem nbe.Engine.nat_constructor.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
      (Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = Result.ok (r, rest)) :
    nbe.Engine.nat_constructor (HasWithToken.setTok tok₀ en) v = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := nat_constructor_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.nat_constructor.tok_ok tok₀ en v r hsrc,
    WF.nbe.Engine.nat_constructor.teuc_wf t₀ env₀ ctx₀ en v r he hsrc⟩

theorem nbe.Engine.never_zero.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
      (Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = Result.ok (r, rest)) :
    nbe.Engine.never_zero (HasWithToken.setTok tok₀ en) n = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := never_zero_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.never_zero.tok_ok tok₀ en n r hsrc,
    WF.nbe.Engine.never_zero.teuc_wf t₀ env₀ ctx₀ en n r he hsrc⟩

theorem nbe.Engine.pi_uses_binder.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {pi : nbe.Pi} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).eval
      (Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).entry q = Result.ok (r, rest)) :
    nbe.Engine.pi_uses_binder (HasWithToken.setTok tok₀ en) pi = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := pi_uses_binder_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.pi_uses_binder.tok_ok tok₀ en pi r hsrc,
    WF.nbe.Engine.pi_uses_binder.teuc_wf t₀ env₀ ctx₀ en pi r he hsrc⟩

theorem nbe.Engine.positive_instance.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {l : U32} {params : Slice U32} {levels : nbe.List} {r : Bool}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.positive_instance en l params levels).eval
      (Twin.Body.Kernel.nbe.Engine.positive_instance en l params levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.positive_instance (HasWithToken.setTok tok₀ en) l params levels = Result.ok r ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := positive_instance_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.positive_instance.tok_ok tok₀ en l params levels r hsrc, trivial⟩

theorem nbe.Engine.same_closure.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {x y : nbe.V} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.same_closure (HasWithToken.setTok tok₀ en) x y = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := same_closure_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.same_closure.tok_ok tok₀ en x y r hsrc,
    WF.nbe.Engine.same_closure.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc⟩

theorem nbe.Engine.same_head.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {x y : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.same_head (HasWithToken.setTok tok₀ en) x y = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := same_head_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.same_head.tok_ok tok₀ en x y r hsrc,
    WF.nbe.Engine.same_head.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc⟩

theorem nbe.Engine.congruent_chain.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {x y : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
      (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.congruent_chain (HasWithToken.setTok tok₀ en) x y = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := congruent_chain_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.congruent_chain.tok_ok tok₀ en x y r hsrc,
    WF.nbe.Engine.congruent_chain.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc⟩

theorem nbe.Engine.string_parts.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.string_parts en).eval
      (Twin.Body.Kernel.nbe.Engine.string_parts en).entry q = Result.ok (r, rest)) :
    nbe.Engine.string_parts (HasWithToken.setTok tok₀ en) = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := string_parts_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.string_parts.tok_ok tok₀ en r hsrc,
    WF.nbe.Engine.string_parts.teuc_wf t₀ env₀ ctx₀ en r he hsrc⟩

theorem nbe.Engine.string_type.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.string_type en).eval
      (Twin.Body.Kernel.nbe.Engine.string_type en).entry q = Result.ok (r, rest)) :
    nbe.Engine.string_type (HasWithToken.setTok tok₀ en) = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := string_type_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.string_type.tok_ok tok₀ en r hsrc,
    WF.nbe.Engine.string_type.teuc_wf t₀ env₀ ctx₀ en r he hsrc⟩

theorem nbe.Engine.subst_level.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {envId : nbe.EnvId} {l : U32} {r : U32 × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.subst_level en envId l).eval
      (Twin.Body.Kernel.nbe.Engine.subst_level en envId l).entry q = Result.ok (r, rest)) :
    nbe.Engine.subst_level (HasWithToken.setTok tok₀ en) envId l = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := subst_level_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.subst_level.tok_ok tok₀ en envId l r hsrc,
    WF.nbe.Engine.subst_level.teuc_wf t₀ env₀ ctx₀ en envId l r he hsrc⟩

theorem nbe.Engine.subst_list.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {envId : nbe.EnvId} {list : nbe.List} {r : nbe.List × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.subst_list en envId list).eval
      (Twin.Body.Kernel.nbe.Engine.subst_list en envId list).entry q = Result.ok (r, rest)) :
    nbe.Engine.subst_list (HasWithToken.setTok tok₀ en) envId list = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := subst_list_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.subst_list.tok_ok tok₀ en envId list r hsrc,
    WF.nbe.Engine.subst_list.teuc_wf t₀ env₀ ctx₀ en envId list r he hsrc⟩

theorem nbe.Engine.subst_root.ext_sim
    (hst : StaticTransferWF t₀ env₀) (tok₀ : limits.CancelToken)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.subst_root en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.subst_root en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.subst_root (HasWithToken.setTok tok₀ en) n levels = Result.ok (HasWithToken.setTok tok₀ r) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := subst_root_src (evalTransferWF_of_teuc hst he) hleg run
  exact ⟨Pure.nbe.Engine.subst_root.tok_ok tok₀ en n levels r hsrc,
    WF.nbe.Engine.subst_root.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc⟩

-- 32-53. 22 non-Engine external Twin adapters (directly from `StaticTransferWF` + `TEUCFrame`!)
theorem env.Environment.contains_decl.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {ev : env.Environment} {n : U32} {r : Bool}
    (hev : TEUCFrame.holds t₀ env₀ ctx₀ ev)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.env.Environment.contains_decl ev n).eval
      (Twin.Body.Kernel.env.Environment.contains_decl ev n).entry q = Result.ok (r, rest)) :
    env.Environment.contains_decl ev n = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨env.Environment.contains_decl_src (hev ▸ hst.declsFlat) hleg run, trivial⟩

theorem error.universe_arity.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {ev : env.Environment} {n : U32} {i i' : Usize} {r : error_ast.Error error.Diagnostic}
    (hev : TEUCFrame.holds t₀ env₀ ctx₀ ev)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.error.universe_arity ev n i i').eval
      (Twin.Body.Kernel.error.universe_arity ev n i i').entry q = Result.ok (r, rest)) :
    error.universe_arity ev n i i' = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨error.universe_arity_src (hev ▸ hst.namesWF) hleg run, trivial⟩

theorem error.undefined_universe.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {ev : env.Environment} {levels : verified_arena.Arena level_ast.Univ} {level : U32}
    {params : Slice U32} {r : error_ast.Error error.Diagnostic}
    (hev : TEUCFrame.holds t₀ env₀ ctx₀ ev) (hlv : TEUCFrame.holds t₀ env₀ ctx₀ levels)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.error.undefined_universe ev levels level params).eval
      (Twin.Body.Kernel.error.undefined_universe ev levels level params).entry q = Result.ok (r, rest)) :
    error.undefined_universe ev levels level params = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨error.undefined_universe_src (hev ▸ hst.namesWF) hlv hleg run, trivial⟩

theorem nbe.View.class.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {n : U32} {r : nbe.Class}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.class vw n).eval
      (Twin.Body.Kernel.nbe.View.class vw n).entry q = Result.ok (r, rest)) :
    nbe.View.class vw n = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.class_src (fun _ hm fm hfm => by
      have hm' : _ = alloc.sync.Arc.deref vw.env.decls := (Result.ok_injective hm).symm
      rw [hm', hvw.2] at hfm; exact hst.declsFlat fm hfm) hleg run, trivial⟩

theorem nbe.View.impl.extra.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {idx : U32} {r : Array U32 2#usize}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.impl.extra vw idx).eval
      (Twin.Body.Kernel.nbe.View.impl.extra vw idx).entry q = Result.ok (r, rest)) :
    nbe.View.impl.extra vw idx = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.impl.extra_src (hvw.1 ▸ hst.storeWF.extra) hleg run, trivial⟩

theorem nbe.View.impl.packed.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {e : U32} {r : scope_backend.PackedNode}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
      (Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = Result.ok (r, rest)) :
    nbe.View.impl.packed vw e = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.impl.packed_src (hvw.1 ▸ hst.storeWF.packed) hleg run, trivial⟩

theorem nbe.View.mask.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {e : U32} {r : U64}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.mask vw e).eval
      (Twin.Body.Kernel.nbe.View.mask vw e).entry q = Result.ok (r, rest)) :
    nbe.View.mask vw e = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.mask_src (hvw.1 ▸ hst.storeWF.packed) (hvw.1 ▸ hst.storeWF.wide_masks) hleg run, trivial⟩

theorem nbe.View.name.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {n : U32} {r : Str}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.name vw n).eval
      (Twin.Body.Kernel.nbe.View.name vw n).entry q = Result.ok (r, rest)) :
    nbe.View.name vw n = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.name_src (hvw.2 ▸ hst.namesWF) hleg run, trivial⟩

theorem nbe.View.nonrec_structure.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {n : U32} {r : Bool}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.nonrec_structure vw n).eval
      (Twin.Body.Kernel.nbe.View.nonrec_structure vw n).entry q = Result.ok (r, rest)) :
    nbe.View.nonrec_structure vw n = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.nonrec_structure_src (fun _ hm fm hfm => by
      have hm' : _ = alloc.sync.Arc.deref vw.env.decls := (Result.ok_injective hm).symm
      rw [hm', hvw.2] at hfm; exact hst.declsFlat fm hfm) hleg run, trivial⟩

theorem nbe.View.peel_apps_from.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {e : U32} {n : Usize} {buf : Array U32 16#usize} {spill : alloc.vec.Vec U32}
    {r : (U32 × scope_backend.PackedNode × Slice U32) × (Array U32 16#usize × alloc.vec.Vec U32)}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.peel_apps_from vw e n buf spill).eval
      (Twin.Body.Kernel.nbe.View.peel_apps_from vw e n buf spill).entry q = Result.ok (r, rest)) :
    nbe.View.peel_apps_from vw e n buf spill = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.peel_apps_from_src (hvw.1 ▸ hst.storeWF.packed) hleg run,
    ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩

theorem nbe.View.str_literal.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {e : U32} {r : Str}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.str_literal vw e).eval
      (Twin.Body.Kernel.nbe.View.str_literal vw e).entry q = Result.ok (r, rest)) :
    nbe.View.str_literal vw e = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.str_literal_src (hvw.1 ▸ hst.storeWF.packed)
      (fun _ hd => by
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hd
        rw [← Result.ok_injective hd, hvw.1]; exact hst.storeWF.strs) hleg run, trivial⟩

theorem nbe.View.is_eager_argument.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {e : U32} {r : Bool}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.is_eager_argument vw e).eval
      (Twin.Body.Kernel.nbe.View.is_eager_argument vw e).entry q = Result.ok (r, rest)) :
    nbe.View.is_eager_argument vw e = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.is_eager_argument_src (by change FlatBaseOK _ vw.t.scope.packed.base; rw [hvw.1]; exact hst.storeWF.packed.base) hleg run, trivial⟩

theorem nbe.View.delta_rank.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {ctx : synthetic.Context} {v : nbe.V} {r : U8 × U32}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.delta_rank vw ctx v).eval
      (Twin.Body.Kernel.nbe.View.delta_rank vw ctx v).entry q = Result.ok (r, rest)) :
    nbe.View.delta_rank vw ctx v = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.delta_rank_src (by rw [hvw.2]; exact hst.declsFlat) hleg run, trivial, trivial⟩

theorem nbe.View.quot_family.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {vw : nbe.View} {n : U32} {binders : Usize} {domain : Bool} {r : Option U32}
    (hvw : TEUCFrame.holds t₀ env₀ ctx₀ vw)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.View.quot_family vw n binders domain).eval
      (Twin.Body.Kernel.nbe.View.quot_family vw n binders domain).entry q = Result.ok (r, rest)) :
    nbe.View.quot_family vw n binders domain = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨nbe.View.quot_family_src
    (by rw [hvw.1]; exact hst.storeWF.packed.base)
    (by rw [hvw.2]; exact hst.declsFlat) hleg run, trivial⟩

theorem scope_backend.Storage.mask_from_packed.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {st : scope_backend.Storage} {p : scope_backend.PackedNode} {r : U64}
    (hstr : TEUCFrame.holds t₀ env₀ ctx₀ st)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.scope_backend.Storage.mask_from_packed st p).eval
      (Twin.Body.Kernel.scope_backend.Storage.mask_from_packed st p).entry q = Result.ok (r, rest)) :
    scope_backend.Storage.mask_from_packed st p = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨scope_backend.Storage.mask_from_packed_src (hstr ▸ hst.storeWF.wide_masks) hleg run, trivial⟩

theorem scope_backend.Storage.nat_literal_at.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {st : scope_backend.Storage} {idx : U32} {r : num_bigint.biguint.BigUint}
    (hstr : TEUCFrame.holds t₀ env₀ ctx₀ st)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.scope_backend.Storage.nat_literal_at st idx).eval
      (Twin.Body.Kernel.scope_backend.Storage.nat_literal_at st idx).entry q = Result.ok (r, rest)) :
    scope_backend.Storage.nat_literal_at st idx = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨scope_backend.Storage.nat_literal_at_src (hstr ▸ hst.storeWF.nats.base) hleg run, trivial⟩

theorem term.Terms.positive.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {t : term.Terms} {a : U32} {r : Bool}
    (ht : TEUCFrame.holds t₀ env₀ ctx₀ t)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.term.Terms.positive t a).eval
      (Twin.Body.Kernel.term.Terms.positive t a).entry q = Result.ok (r, rest)) :
    term.Terms.positive t a = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨term.Terms.positive_src (ht ▸ hst.termLevelsWF) hleg run, trivial⟩

theorem term.Universes.imax.ext_sim
    (_ : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {u : term.Universes} {a b : U32} {r : U32 × term.Universes}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.term.Universes.imax u a b).eval
      (Twin.Body.Kernel.term.Universes.imax u a b).entry q = Result.ok (r, rest)) :
    term.Universes.imax u a b = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := term.Universes.imax_src hu.1 hu.2 hleg run
  exact ⟨hsrc, trivial, universes_imax_wf_pair hu.1 hu.2 hsrc⟩

theorem term.Universes.level_allowed.ext_sim
    (_ : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {u : term.Universes} {l : U32} {params : Slice U32} {r : Bool}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.term.Universes.level_allowed u l params).eval
      (Twin.Body.Kernel.term.Universes.level_allowed u l params).entry q = Result.ok (r, rest)) :
    term.Universes.level_allowed u l params = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨term.Universes.level_allowed_src hu.1 hleg run, trivial⟩

theorem term.Universes.param_levels.ext_sim
    (_ : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {u : term.Universes} {ps : Slice U32} {r : alloc.vec.Vec U32 × term.Universes}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.term.Universes.param_levels u ps).eval
      (Twin.Body.Kernel.term.Universes.param_levels u ps).entry q = Result.ok (r, rest)) :
    term.Universes.param_levels u ps = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := term.Universes.param_levels_src hu.1 hu.2 hleg run
  exact ⟨hsrc, trivial, universes_param_levels_wf_pair hu.1 hu.2 hsrc⟩

theorem term.Universes.positive.ext_sim
    (_ : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {u : term.Universes} {a : U32} {r : Bool}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.term.Universes.positive u a).eval
      (Twin.Body.Kernel.term.Universes.positive u a).entry q = Result.ok (r, rest)) :
    term.Universes.positive u a = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨term.Universes.positive_src hu.1 hleg run, trivial⟩

theorem term.Universes.succ.ext_sim
    (_ : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {u : term.Universes} {a : U32} {r : U32 × term.Universes}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.term.Universes.succ u a).eval
      (Twin.Body.Kernel.term.Universes.succ u a).entry q = Result.ok (r, rest)) :
    term.Universes.succ u a = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r := by
  have hsrc := term.Universes.succ_src hu.1 hu.2 hleg run
  exact ⟨hsrc, trivial, universes_succ_wf_pair hu.1 hu.2 hsrc⟩

theorem universe.Terms.level_eq.ext_sim
    (hst : StaticTransferWF t₀ env₀) (_ : limits.CancelToken)
    {t : term.Terms} {av bv : U32} {r : Bool}
    (ht : TEUCFrame.holds t₀ env₀ ctx₀ t)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.universe.Terms.level_eq t av bv).eval
      (Twin.Body.Kernel.universe.Terms.level_eq t av bv).entry q = Result.ok (r, rest)) :
    universe.Terms.level_eq t av bv = Result.ok r ∧ TEUCFrame.holds t₀ env₀ ctx₀ r :=
  ⟨universe.Terms.level_eq_src (ht ▸ hst.termLevelsWF) hleg run, trivial⟩

end ExtSim

end Layered.Stateful.EvalPollSim.Mutual
