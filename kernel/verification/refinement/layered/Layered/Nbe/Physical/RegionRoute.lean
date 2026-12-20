import Kernel

/-! # Dispatch of the five interning operations

The wrapper chooses a literal boolean for inlining. Its selected body
always starts with the mode given by the actual optional frame. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Nbe.Physical.Region

theorem neutral_apply_head_route (e : nbe.Engine) (head : nbe.Head) (args : Slice nbe.V) :
    nbe.Engine.neutral_apply_head e head args =
      nbe.Engine.neutral_apply_head_inner e e.region.isSome head args := by
  unfold nbe.Engine.neutral_apply_head nbe.Engine.neutral_apply_head_scratch
  cases e.region <;> rfl

theorem neutral_apply_slice_route (e : nbe.Engine) (head : nbe.Head) (sp : U32) (extra : Slice nbe.V) :
    nbe.Engine.neutral_apply_slice e head sp extra =
      nbe.Engine.neutral_apply_slice_inner e e.region.isSome head sp extra := by
  unfold nbe.Engine.neutral_apply_slice nbe.Engine.neutral_apply_slice_scratch
  cases e.region <;> rfl

theorem extend_route (e : nbe.Engine) (parent : nbe.EnvId) (value : nbe.V) :
    nbe.Engine.extend e parent value =
      nbe.Engine.extend_inner e e.region.isSome parent value := by
  unfold nbe.Engine.extend nbe.Engine.extend_scratch
  cases e.region <;> rfl

theorem intern_frame_one_route (e : nbe.Engine) (subst : U32) (mask : U64) (v : nbe.V) :
    nbe.Engine.intern_frame_one e subst mask v =
      nbe.Engine.intern_frame_one_inner e e.region.isSome subst mask v := by
  unfold nbe.Engine.intern_frame_one nbe.Engine.intern_frame_one_scratch
  cases e.region <;> rfl

theorem intern_frame_route (e : nbe.Engine) (subst : U32) (mask : U64) (values : Slice nbe.V) :
    nbe.Engine.intern_frame e subst mask values =
      nbe.Engine.intern_frame_inner e e.region.isSome subst mask values := by
  unfold nbe.Engine.intern_frame nbe.Engine.intern_frame_scratch
  cases e.region <;> rfl

end Layered.Nbe.Physical.Region
