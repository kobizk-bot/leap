import Layered.Stateful.EvalPollSimRecBase
import Layered.Stateful.EvalPollSimMutualBase

/-!
# Unconditional `TEUCFrame` + `HasRecMode` External Callee Lemmas (`EvalPollSimRecMutualBase`)

Proves `TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r`
for `MBody.ofBody` external callees of `L014_0` whose outputs carry frame or mode data, on any legal cursor.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Rec

namespace Layered.Stateful.EvalPollSim.Rec

/-- Strict/non-strict `HasRecMode` lifted structurally over return types. -/
class RecOutStrict (α : Type) where
  holds : Bool → α → Prop

instance (priority := low) recOutStrictDefault {α : Type} : RecOutStrict α where
  holds := fun _ _ => True

instance : RecOutStrict nbe.Engine where
  holds := HasRecMode

instance : RecOutStrict nbe.Engine.conv_pis.closure where
  holds := fun s c => HasRecMode s c.2.2.1

instance : RecOutStrict nbe.Engine.conv_lambdas.closure where
  holds := fun s c => HasRecMode s c.2.2.1

instance : RecOutStrict nbe.Engine.conv_structure_eta.closure where
  holds := fun s c => HasRecMode s c.2.2.2.2.2.1

instance {α β : Type} [RecOutStrict α] [RecOutStrict β] : RecOutStrict (α × β) where
  holds := fun s p => RecOutStrict.holds s p.1 ∧ RecOutStrict.holds s p.2

instance {α β : Type} [RecOutStrict α] [RecOutStrict β] : RecOutStrict (_root_.Sum α β) where
  holds := fun s x => match x with
    | .inl a => RecOutStrict.holds s a
    | .inr b => RecOutStrict.holds s b

instance {α : Type} [RecOutStrict α] : RecOutStrict (Option α) where
  holds := fun s x => match x with
    | none => True
    | some a => RecOutStrict.holds s a

instance {α β : Type} [RecOutStrict α] [RecOutStrict β] : RecOutStrict (core.result.Result α β) where
  holds := fun s x => match x with
    | .Ok a => RecOutStrict.holds s a
    | .Err b => RecOutStrict.holds s b

theorem HasRecMode.of_recModeFrame {strict : Bool} {en en' : nbe.Engine}
    (h : HasRecMode strict en)
    (hf : RecModeFrame.holds en.native en.wanted en.aborted en.probe en') :
    HasRecMode strict en' :=
  h.of_eq hf.1 hf.2.1 hf.2.2.1 hf.2.2.2

section ExtRec

variable {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
  {own : Option InputId} {q rest : Cursor pureSignature}

theorem nbe.Engine.heartbeat.ext_rec
    (_ : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hrec : HasRecMode strict en)
    (_ : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  obtain ⟨res, en'⟩ := r
  obtain ⟨ht, henv, hctx, hs, hnat, hwan, hab, hpr⟩ := heartbeat_rec_uncond run
  exact ⟨⟨trivial, ht.trans he.1, henv.trans he.2.1, hctx.trans he.2.2.1,
    hs ▸ he.2.2.2.1, hs ▸ he.2.2.2.2⟩, (by cases res <;> exact trivial), hrec.of_eq hnat hwan hab hpr⟩

theorem nbe.Engine.charge_probe.ext_rec
    (_ : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (hrec : HasRecMode strict en)
    (_ : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  obtain ⟨res, en'⟩ := r
  obtain ⟨ht, henv, hctx, hs, hrec'⟩ := charge_probe_rec_uncond hrec run
  exact ⟨⟨trivial, ht.trans he.1, henv.trans he.2.1, hctx.trans he.2.2.1,
    hs ▸ he.2.2.2.1, hs ▸ he.2.2.2.2⟩, (by cases res <;> exact trivial), hrec'⟩

theorem nbe.Engine.absent_arguments.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {r : U64 × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
      (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := absent_arguments_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.absent_arguments.rec_mode en.native en.wanted en.aborted en.probe en n r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.absent_arguments.teuc_wf t₀ env₀ ctx₀ en n r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.apply_many_loop0_loop0.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {args : Slice nbe.V} {en : nbe.Engine} {f : nbe.V} {i : Usize} {i1 : U32}
    {env1 : nbe.EnvId} {body : U32} {env2 : nbe.EnvId} {body1 : U32} {i2 : Usize} {body2 : U32}
    {e1 : env.Environment} {c : synthetic.Context} {r : nbe.Engine × Usize × U32}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en) (he1 : TEUCFrame.holds t₀ env₀ ctx₀ e1)
    (hc : TEUCFrame.holds t₀ env₀ ctx₀ c)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).eval
      (Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := apply_many_loop0_loop0_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.apply_many_loop0_loop0.rec_mode en.native en.wanted en.aborted en.probe args en f i i1 env1 body env2 body1 i2 body2 e1 c r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.apply_many_loop0_loop0.teuc_wf t₀ env₀ ctx₀ args en f i i1 env1 body env2 body1 i2 body2 e1 c r he he1 hc hsrc, ⟨hrec.of_recModeFrame hrm.1, trivial, trivial⟩⟩

theorem nbe.Engine.binds_unused.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {p : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.binds_unused en p).eval
      (Twin.Body.Kernel.nbe.Engine.binds_unused en p).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := binds_unused_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.binds_unused.rec_mode en.native en.wanted en.aborted en.probe en p r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.binds_unused.teuc_wf t₀ env₀ ctx₀ en p r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.check_constant.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_constant en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.check_constant en n levels).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := check_constant_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.check_constant.rec_mode en.native en.wanted en.aborted en.probe en n levels r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.check_constant.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.check_proj_opaque.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {v : nbe.V} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).eval
      (Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := check_proj_opaque_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.check_proj_opaque.rec_mode en.native en.wanted en.aborted en.probe en v r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.check_proj_opaque.teuc_wf t₀ env₀ ctx₀ en v r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.same_opaque_atom.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {x y : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := same_opaque_atom_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.same_opaque_atom.rec_mode en.native en.wanted en.aborted en.probe en x y r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.same_opaque_atom.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.const_levels.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {e : U32} {r : nbe.List × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.const_levels en e).eval
      (Twin.Body.Kernel.nbe.Engine.const_levels en e).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := const_levels_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.const_levels.rec_mode en.native en.wanted en.aborted en.probe en e r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.const_levels.teuc_wf t₀ env₀ ctx₀ en e r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.constant.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {r : nbe.V × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.constant en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.constant en n levels).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := constant_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.constant.rec_mode en.native en.wanted en.aborted en.probe en n levels r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.constant.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.decl.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.decl en n).eval
      (Twin.Body.Kernel.nbe.Engine.decl en n).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := decl_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.decl.rec_mode en.native en.wanted en.aborted en.probe en n r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.decl.teuc_wf t₀ env₀ ctx₀ en n r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.eval_const_head.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {env1 : nbe.EnvId} {head : U32} {hp_node : scope_backend.PackedNode}
    {r : nbe.Head × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).eval
      (Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := eval_const_head_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.eval_const_head.rec_mode en.native en.wanted en.aborted en.probe en env1 head hp_node r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.eval_const_head.teuc_wf t₀ env₀ ctx₀ en env1 head hp_node r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.fast_key_env_inline.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {m : scope_backend.PackedMeta}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).eval
      (Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := fast_key_env_inline_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.fast_key_env_inline.rec_mode en.native en.wanted en.aborted en.probe en env1 e m r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.fast_key_env_inline.teuc_wf t₀ env₀ ctx₀ en env1 e m r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.impl.known.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {k : Option U32} {what : Str} {r : core.result.Result U32 nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
      (Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := known_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.impl.known.rec_mode en.native en.wanted en.aborted en.probe en k what r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.impl.known.teuc_wf t₀ env₀ ctx₀ en k what r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.impl.string_expansion_supported.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).eval
      (Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := string_expansion_supported_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.impl.string_expansion_supported.rec_mode en.native en.wanted en.aborted en.probe en r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.impl.string_expansion_supported.teuc_wf t₀ env₀ ctx₀ en r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.import_level.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {l : U32} {r : U32 × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.import_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.import_level en l).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := import_level_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.import_level.rec_mode en.native en.wanted en.aborted en.probe en l r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.import_level.teuc_wf t₀ env₀ ctx₀ en l r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.infer_compound_loop1_loop0.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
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
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (he1 : TEUCFrame.holds t₀ env₀ ctx₀ e1) (hc : TEUCFrame.holds t₀ env₀ ctx₀ c)
    (he2 : TEUCFrame.holds t₀ env₀ ctx₀ e2) (hc1 : TEUCFrame.holds t₀ env₀ ctx₀ c1)
    (he3 : TEUCFrame.holds t₀ env₀ ctx₀ e3) (hc2 : TEUCFrame.holds t₀ env₀ ctx₀ c2)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
        s s1 s2 e2 c1 s3 s4 s5 e3 c2).eval
      (Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
        s s1 s2 e2 c1 s3 s4 s5 e3 c2).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := infer_compound_loop1_loop0_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.infer_compound_loop1_loop0.rec_mode en.native en.wanted en.aborted en.probe iter en check1 env1 e p
      first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
      s s1 s2 e2 c1 s3 s4 s5 e3 c2 r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.infer_compound_loop1_loop0.teuc_wf t₀ env₀ ctx₀ iter en check1 env1 e p
      first_f first_a head hp_node args head_env args_len t idx function i e1 c args1
      s s1 s2 e2 c1 s3 s4 s5 e3 c2 r he he1 hc he2 hc1 he3 hc2 hsrc, ⟨hrec.of_recModeFrame hrm.1, trivial⟩⟩

theorem nbe.Engine.level_eq.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {a b : U32} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
      (Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := level_eq_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.level_eq.rec_mode en.native en.wanted en.aborted en.probe en a b r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.level_eq.teuc_wf t₀ env₀ ctx₀ en a b r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.levels_eq.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {a b : nbe.List} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.levels_eq en a b).eval
      (Twin.Body.Kernel.nbe.Engine.levels_eq en a b).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := levels_eq_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.levels_eq.rec_mode en.native en.wanted en.aborted en.probe en a b r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.levels_eq.teuc_wf t₀ env₀ ctx₀ en a b r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.literal.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {e : U32} {r : nbe.V × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.literal en e).eval
      (Twin.Body.Kernel.nbe.Engine.literal en e).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := literal_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.literal.rec_mode en.native en.wanted en.aborted en.probe en e r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.literal.teuc_wf t₀ env₀ ctx₀ en e r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.major_function_expected.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {args : Slice nbe.V}
    {r : nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).eval
      (Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := major_function_expected_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.major_function_expected.rec_mode en.native en.wanted en.aborted en.probe en n levels args r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.major_function_expected.teuc_wf t₀ env₀ ctx₀ en n levels args r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.named.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {levels : Slice U32} {r : nbe.V × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.named en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.named en n levels).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := named_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.named.rec_mode en.native en.wanted en.aborted en.probe en n levels r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.named.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.nat_constructor.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
      (Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := nat_constructor_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.nat_constructor.rec_mode en.native en.wanted en.aborted en.probe en v r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.nat_constructor.teuc_wf t₀ env₀ ctx₀ en v r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.never_zero.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
      (Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := never_zero_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.never_zero.rec_mode en.native en.wanted en.aborted en.probe en n r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.never_zero.teuc_wf t₀ env₀ ctx₀ en n r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.pi_uses_binder.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {pi : nbe.Pi} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).eval
      (Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := pi_uses_binder_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.pi_uses_binder.rec_mode en.native en.wanted en.aborted en.probe en pi r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.pi_uses_binder.teuc_wf t₀ env₀ ctx₀ en pi r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.same_closure.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {x y : nbe.V} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := same_closure_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.same_closure.rec_mode en.native en.wanted en.aborted en.probe en x y r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.same_closure.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.same_head.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {x y : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := same_head_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.same_head.rec_mode en.native en.wanted en.aborted en.probe en x y r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.same_head.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.congruent_chain.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {x y : nbe.V} {r : Bool × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
      (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := congruent_chain_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.congruent_chain.rec_mode en.native en.wanted en.aborted en.probe en x y r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.congruent_chain.teuc_wf t₀ env₀ ctx₀ en x y r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.string_parts.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.string_parts en).eval
      (Twin.Body.Kernel.nbe.Engine.string_parts en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := string_parts_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.string_parts.rec_mode en.native en.wanted en.aborted en.probe en r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.string_parts.teuc_wf t₀ env₀ ctx₀ en r he hsrc, ⟨(by
    cases r.1 with
    | Ok _ => exact ⟨trivial, trivial, trivial, trivial, trivial⟩
    | Err _ => exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.string_type.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.string_type en).eval
      (Twin.Body.Kernel.nbe.Engine.string_type en).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := string_type_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.string_type.rec_mode en.native en.wanted en.aborted en.probe en r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.string_type.teuc_wf t₀ env₀ ctx₀ en r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.subst_level.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {envId : nbe.EnvId} {l : U32} {r : U32 × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.subst_level en envId l).eval
      (Twin.Body.Kernel.nbe.Engine.subst_level en envId l).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := subst_level_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.subst_level.rec_mode en.native en.wanted en.aborted en.probe en envId l r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.subst_level.teuc_wf t₀ env₀ ctx₀ en envId l r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.subst_list.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {envId : nbe.EnvId} {list : nbe.List} {r : nbe.List × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.subst_list en envId list).eval
      (Twin.Body.Kernel.nbe.Engine.subst_list en envId list).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := subst_list_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.subst_list.rec_mode en.native en.wanted en.aborted en.probe en envId list r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.subst_list.teuc_wf t₀ env₀ ctx₀ en envId list r he hsrc, ⟨trivial, hrec.of_recModeFrame hrm.2⟩⟩

theorem nbe.Engine.subst_root.ext_rec
    (hst : StaticTransferWF t₀ env₀) (strict : Bool)
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en) (hrec : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.subst_root en n levels).eval
      (Twin.Body.Kernel.nbe.Engine.subst_root en n levels).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := subst_root_src (evalTransferWF_of_teuc hst he) hleg run
  have hrm := Rec.nbe.Engine.subst_root.rec_mode en.native en.wanted en.aborted en.probe en n levels r ⟨rfl, rfl, rfl, rfl⟩ hsrc
  exact ⟨WF.nbe.Engine.subst_root.teuc_wf t₀ env₀ ctx₀ en n levels r he hsrc, ⟨(by cases r.1 <;> exact trivial), hrec.of_recModeFrame hrm.2⟩⟩

theorem term.Universes.imax.ext_rec
    (_ : StaticTransferWF t₀ env₀) (strict : Bool)
    {u : term.Universes} {a b : U32} {r : U32 × term.Universes}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Universes.imax u a b).eval
      (Twin.Body.Kernel.term.Universes.imax u a b).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := term.Universes.imax_src hu.1 hu.2 hleg run
  exact ⟨⟨trivial, universes_imax_wf_pair hu.1 hu.2 hsrc⟩, trivial, trivial⟩

theorem term.Universes.param_levels.ext_rec
    (_ : StaticTransferWF t₀ env₀) (strict : Bool)
    {u : term.Universes} {ps : Slice U32} {r : alloc.vec.Vec U32 × term.Universes}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Universes.param_levels u ps).eval
      (Twin.Body.Kernel.term.Universes.param_levels u ps).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := term.Universes.param_levels_src hu.1 hu.2 hleg run
  exact ⟨⟨trivial, universes_param_levels_wf_pair hu.1 hu.2 hsrc⟩, trivial, trivial⟩

theorem term.Universes.succ.ext_rec
    (_ : StaticTransferWF t₀ env₀) (strict : Bool)
    {u : term.Universes} {a : U32} {r : U32 × term.Universes}
    (hu : TEUCFrame.holds t₀ env₀ ctx₀ u)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Universes.succ u a).eval
      (Twin.Body.Kernel.term.Universes.succ u a).entry q = Result.ok (r, rest)) :
    TEUCFrame.holds t₀ env₀ ctx₀ r ∧ RecOutStrict.holds strict r := by
  have hsrc := term.Universes.succ_src hu.1 hu.2 hleg run
  exact ⟨⟨trivial, universes_succ_wf_pair hu.1 hu.2 hsrc⟩, trivial, trivial⟩

end ExtRec

end Layered.Stateful.EvalPollSim.Rec
