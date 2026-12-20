import Layered.Stateful.Query
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.WorkerSubstituteP
import Layered.Nbe.EnvPrimitiveBE
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.Twin.Bodies.L015_1

/-!
# Leaves for the quotient-replay `CheckerTermFrame`

`CheckerTermFrame keeps` bundles the four terms-store writes used during readback and diagnostics
(`node`, `level`, `instantiate_levels`, `subst_many`) together with reflexivity on unchanged stores
and transitivity. Each lemma below turns a *generated* run of one store write into its source
equation (through the corresponding `_src` transfer) and hands that equation to the frame; the
heartbeat, `charge_probe` and `ty_value (.Value _)` leaves need no store write at all.

The `node`, `instantiate_levels` and `subst_many` leaves inherit the `HintBasesUnpacked` premise of
their transfers and are named `..._unpackedHints` to keep that restriction visible: they do not cover
an arbitrary `EvalTransferWF` input.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Accessors

variable {keeps : term.Terms → term.Terms → Prop}

/-! ### 1. Terms-store writes with only a transfer -/

/-- A returning generated run of `term.Terms.node` keeps the frame, through `node_src`. -/
theorem terms_node_frame_unpackedHints
    {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.node (Leap.Host.Transfer.term.Terms.node_src terms levels legal run)

/-- A returning generated run of `term.Terms.level` keeps the frame, through `level_src`. -/
theorem terms_level_frame_flatMap
    {t : term.Terms} {level : level_ast.Univ} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.level t level).eval
      (Twin.Body.Kernel.term.Terms.level t level).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.level (Leap.Host.Transfer.term.Terms.level_src levels levelMap legal run)

/-- A returning generated run of `term.Terms.instantiate_levels` keeps the frame, through
`instantiate_levels_src`. -/
theorem terms_instantiate_levels_frame_unpackedHints
    {t : term.Terms} {e : U32} {ps us : Slice U32} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.instantiate
    (Leap.Host.Transfer.term.Terms.instantiate_levels_src terms levels levelMap legal run).1

/-- A returning generated run of `term.Terms.subst_many` keeps the frame, through `subst_many_src`. -/
theorem terms_subst_many_frame_unpackedHints
    {t : term.Terms} {e : U32} {values : Slice U32} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many t e values).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.substMany (Leap.Host.Transfer.term.Terms.subst_many_src terms legal run).1

/-! ### 2. Steps that leave the terms untouched -/

/-- A returning generated run of `nbe.Engine.heartbeat` keeps the frame: it moves only the budget
and the failure slot. -/
theorem heartbeat_frame {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (laws : CheckerTermFrame keeps)
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = Result.ok ((r, en'), rest)) :
    keeps en.t en'.t := by
  obtain ⟨same, _⟩ := Layered.Nbe.heartbeat_specP (bodyAt_of run)
  have ht : en'.t = en.t := by rw [same]
  exact laws.sameStores (a := en.t) (b := en'.t) (by rw [ht]) (by rw [ht])

/-- A returning generated run of `nbe.Engine.charge_probe` keeps the frame, with no recursion-mode
guard: it moves only the budget, probe, aborted and failure slots. -/
theorem charge_probe_frame {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (laws : CheckerTermFrame keeps)
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = Result.ok ((r, en'), rest)) :
    keeps en.t en'.t := by
  obtain same := Layered.Nbe.charge_probe_specP (bodyAt_of run)
  have ht : en'.t = en.t := by rw [same]
  exact laws.sameStores (a := en.t) (b := en'.t) (by rw [ht]) (by rw [ht])

/-! ### 3. `ty_value` on a `.Value` argument -/

/-- A returning generated run of `nbe.Engine.ty_value` on a `.Value` returns that value and the
engine unchanged. -/
theorem ty_value_value_frame
    {en : nbe.Engine} {v : nbe.V} {q rest : Cursor pureSignature}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (run : (Twin.Body.Kernel.nbe.Engine.ty_value en (.Value v)).eval
      (Twin.Body.Kernel.nbe.Engine.ty_value en (.Value v)).entry q = Result.ok (out, rest)) :
    out = (.Ok v, en) := by
  rw [Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at run
  obtain ⟨calls, -, ran⟩ := Body.mutual_local_run _ run
  change (Twin.Body.Kernel.nbe.Engine.ty_value.member (en, nbe.Ty.Value v)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.ty_value.member (en, nbe.Ty.Value v)).entry q = _ at ran
  rw [Twin.Body.Kernel.nbe.Engine.ty_value.member.eq_body] at ran
  dsimp only at ran
  obtain ⟨value, -⟩ := Occurrence.MBody.evalWith_lift_ok ran
  exact (Result.ok_injective value).symm

end Layered.Stateful
