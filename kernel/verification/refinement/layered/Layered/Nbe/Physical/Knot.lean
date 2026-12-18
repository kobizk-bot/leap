import Layered.Nbe.Physical.KnotSteps1
import Layered.Nbe.Physical.KnotSteps2
import Layered.Nbe.Physical.KnotSteps3

/-!
# Evaluator Mutual Fixed-Point Soundness on Pure Twin Bodies (`Knot`)

Assembles all 150 member step obligations into `Body.mutual_spec`
(`evaluator_knot`), proving `evaluator_twin_spec` for every member of the 150-function
evaluator mutual block on any legal pure-host cursor `q`, together with direct specializations
to the generated `Twin.Body.Kernel.nbe.Engine` entry points.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe

open Layered.Nbe.Physical

/-- Combined one-step obligation over all 150 members of the evaluator mutual block. -/
theorem evaluator_knot_step (W : World) (o : Option InputId) :
    ∀ i x, MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o i x) (members i x) := by
  knot_dispatch step W o

/-- **Headline M5 (A) evaluator pure-run knot:** every member of the 150-function evaluator
mutual block satisfies its `memberSpec` (prefix consumption + `CoreContract` postcondition
on any legal pure-host cursor). -/
theorem evaluator_twin_spec (W : World) (o : Option InputId) (i : Fin 150) (x : In i) :
    CoreSpec (memberSpec W pureClosures o i x)
      ((Body.mutual members i x).eval (Body.mutual members i x).entry) :=
  evaluator_knot (evaluator_knot_step W o) i x

/-! ### Direct Specializations to the Twin `Kernel.nbe.Engine` Entry Points -/

theorem engine_eval_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    EvalFnSpec W (fun en env1 e => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e) q) :=
  of_post.Engine_eval (fun x w mid h => (evaluator_twin_spec W o Engine.eval.index x q w mid h).2 hq)

theorem engine_whnf_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    WhnfSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v) q) :=
  of_post.Engine_whnf (fun x w mid h => (evaluator_twin_spec W o Engine.whnf.index x q w mid h).2 hq)

theorem engine_scoped_whnf_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    NeutralWhnfSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf en v) q) :=
  of_post.reduction_Engine_scoped_whnf (fun x w mid h => (evaluator_twin_spec W o reduction.Engine.scoped_whnf.index x q w mid h).2 hq)

theorem engine_infer_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InferSpec W (fun en env1 e c => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en env1 e c) q) :=
  of_post.Engine_infer (fun x w mid h => (evaluator_twin_spec W o Engine.infer.index x q w mid h).2 hq)


theorem engine_conv_types_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ConvTypesSpec W (fun en x y => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y) q) :=
  of_post.Engine_conv_types (fun x w mid h => (evaluator_twin_spec W o Engine.conv_types.index x q w mid h).2 hq)

theorem engine_is_prop_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    IsPropTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type en v) q) :=
  of_post.Engine_is_prop_type (fun x w mid h => (evaluator_twin_spec W o Engine.is_prop_type.index x q w mid h).2 hq)

theorem engine_sort_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    SortLevelSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level en v) q) :=
  of_post.Engine_sort_level (fun x w mid h => (evaluator_twin_spec W o Engine.sort_level.index x q w mid h).2 hq)

theorem engine_type_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    TypeLevelSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level en v) q) :=
  of_post.Engine_type_level (fun x w mid h => (evaluator_twin_spec W o Engine.type_level.index x q w mid h).2 hq)

theorem engine_value_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ValueTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type en v) q) :=
  of_post.Engine_value_type (fun x w mid h => (evaluator_twin_spec W o Engine.value_type.index x q w mid h).2 hq)

theorem engine_checked_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    CheckedTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type en v) q) :=
  of_post.Engine_checked_type (fun x w mid h => (evaluator_twin_spec W o Engine.checked_type.index x q w mid h).2 hq)

theorem engine_apply_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ApplySpec W (fun en f a => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a) q) :=
  of_post.Engine_apply (fun x w mid h => (evaluator_twin_spec W o Engine.apply.index x q w mid h).2 hq)

theorem engine_project_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ProjectSpec W (fun en s n i => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.project en s n i) q) :=
  of_post.Engine_project (fun x w mid h => (evaluator_twin_spec W o Engine.project.index x q w mid h).2 hq)

theorem engine_local_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    LocalSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.local en v) q) :=
  of_post.Engine_local (fun x w mid h => (evaluator_twin_spec W o Engine.local.index x q w mid h).2 hq)

theorem engine_instantiate_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InstantiateSpec W (fun en p x => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p x) q) :=
  of_post.Engine_instantiate (fun x w mid h => (evaluator_twin_spec W o Engine.instantiate.index x q w mid h).2 hq)

theorem engine_ty_value_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    TyValueSpec W (fun en t => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en t) q) :=
  of_post.Engine_ty_value (fun x w mid h => (evaluator_twin_spec W o Engine.ty_value.index x q w mid h).2 hq)

theorem engine_lam_domain_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    LamDomainSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v) q) :=
  of_post.Engine_lam_domain (fun x w mid h => (evaluator_twin_spec W o Engine.lam_domain.index x q w mid h).2 hq)

theorem engine_source_sort_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    SourceSortLevelSpec W (fun en v env e => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level en v env e) q) :=
  of_post.Engine_source_sort_level (fun x w mid h => (evaluator_twin_spec W o Engine.source_sort_level.index x q w mid h).2 hq)


end Layered.Nbe.Physical.Knot
