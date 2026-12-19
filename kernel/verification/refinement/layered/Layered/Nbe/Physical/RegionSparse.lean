import Layered.Nbe.Physical.RegionNode

/-! # Reinstalling sparse chunks outside the frame index -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old en out : nbe.Engine} {G H : Ghost}
  {a : Rd.EnvCore} {e f p : nbe.EnvId} {sb start value : U32}
  {xs ys : List nbe.V}

structure SparseCopy (W : World) (Δ : Ctx) (old en : nbe.Engine) (G H : Ghost)
    (e : nbe.EnvId) (a : Rd.EnvCore) (p : nbe.EnvId) (sb : U32) (xs ys : List nbe.V) : Prop where
  valid : Inv W G Δ old
  current : Inv W H Δ en
  src : (EngineRd old).envAt e = some a
  frame : a.frame_start ≠ nbe.NONE
  sparse : isDenseFrameWord a.frame_start = false
  parent : CopiedFrame (EngineRd old) (EngineRd en) G H a.parent p
  subst : CopiedSubst (EngineRd old) (EngineRd en) a.subst sb
  captures : Captures (EngineRd old) a xs
  copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) xs ys

theorem SparseCopy.direct (copy : SparseCopy W Δ old en G H e a p sb xs ys)
    (low : start.val < 2 ^ 30) (ne : start ≠ nbe.NONE) (kind : isDenseFrameWord start = false)
    (target : ∀ S : Rd, S.s.frame_values = en.s.frame_values →
      ∀ b : Rd.EnvCore, b.frame_start = start → b.presence = a.presence → b.value = value →
        Captures S b ys)
    (call : nbe.Engine.sparse_frame en p a.len sb a.presence start value = ok (f, out)) :
    NodeResult W Δ old en out G H e f := by
  unfold nbe.Engine.sparse_frame at call
  obtain ⟨_, fresh, call⟩ := bind_eq_ok call
  rw [env_pruned_val, bind_ok] at call
  simp only [lift, bind_ok] at call
  obtain ⟨_, push, call⟩ := bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have link := frameWord_sparse_or low
  have frame : frameWord (start ||| 1073741824#u32) ≠ nbe.NONE := by rw [link]; exact ne
  have sparse : isDenseFrameWord (frameWord (start ||| 1073741824#u32)) = false := by rw [link]; exact kind
  apply append_node copy.valid copy.current copy.src fresh push rfl
    (fun _ _ len => copy.parent.shortParent
      (copy.valid.cache.keyEnv.sparseFrameParent e a copy.src copy.frame copy.sparse len))
  intro S J ext ghost origin slot fv
  have parent := copy.parent.mono ext ghost
  have copied : List.Forall₂ (CopiedVal (EngineRd old) S G J) xs ys :=
    copy.copies.imp (fun _ _ v => v.mono ext ghost)
  have pairs := copy.captures.pairs (target S fv (Rd.EnvCore.ofNode
    ⟨p, value, a.len, sb, start ||| 1073741824#u32, nbe.ROOT, a.presence⟩) link rfl rfl) rfl copied
  exact ⟨fun h => (frame h).elim,
    .sparse copy.valid.envsRead copy.src slot copy.frame copy.sparse frame sparse rfl rfl
      (copy.subst.mono ext) origin (fun _ => parent.env) pairs.forward,
    .sparse copy.src slot copy.frame copy.sparse frame sparse rfl rfl (fun _ => parent) pairs⟩

theorem SparseCopy.inline {values : alloc.vec.Vec nbe.V}
    (copy : SparseCopy W Δ old en G H e a p sb xs values.val)
    (pow : core.num.U64.is_power_of_two a.presence = ok true)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) values 0#usize = ok value)
    (call : nbe.Engine.sparse_frame en p a.len sb a.presence 0#u32 value = ok (f, out)) :
    NodeResult W Δ old en out G H e f := by
  have power := (u64_is_power_of_two_eq pow).mp rfl
  have len := copy.copies.length_eq.symm.trans
    (copy.captures.length.trans (u64_isPowerOfTwo_iff_len_one.mp power))
  have eq : values.val = [value] := by
    apply List.ext_getElem len
    intro i hi _
    obtain rfl : i = 0 := by omega
    have first : values.val[0]? = some value := vec_index read
    rw [List.getElem?_eq_getElem hi] at first
    exact Option.some.inj first
  refine copy.direct (by decide) (by unfold nbe.NONE; decide)
    (by unfold isDenseFrameWord DENSE_FRAME_MASK nbe.NONE; decide) ?_ call
  intro S _ b _ mask val
  rw [eq, ← val]
  exact .inline S b (by rw [mask]; exact power)

theorem SparseCopy.packed {cells : alloc.vec.Vec nbe.V}
    (copy : SparseCopy W Δ old en G H e a p sb xs ys)
    (pow : core.num.U64.is_power_of_two a.presence = ok false)
    (loc : nbe.frame_id (alloc.vec.Vec.len en.s.frame_values) = ok start)
    (append : cells.val = en.s.frame_values.val ++ ys)
    (call : nbe.Engine.sparse_frame { en with s := { en.s with frame_values := cells } }
      p a.len sb a.presence start 0#u32 = ok (f, out)) :
    NodeResult W Δ old en out G H e f := by
  have mid := copy.current.appendCaptures append
  have next : SparseCopy W Δ old { en with s := { en.s with frame_values := cells } }
      G H e a p sb xs ys :=
    ⟨copy.valid, mid.inv, copy.src, copy.frame, copy.sparse, copy.parent.mono mid.ext mid.ghost,
      copy.subst.mono mid.ext, copy.captures, copy.copies.imp (fun _ _ v => v.mono mid.ext mid.ghost)⟩
  obtain ⟨_, ne, kind⟩ := frame_id_not_dense loc
  refine NodeResult.before (next.direct (frame_id_spec loc).2 ne kind ?_ call) mid rfl
  intro S eq b pos mask _
  have length := copy.copies.length_eq.symm.trans copy.captures.length
  refine .packed (by rw [mask]; exact length) ?_ ?_
  · intro one
    exact Bool.false_ne_true ((u64_is_power_of_two_eq pow).mpr
      (u64_isPowerOfTwo_iff_len_one.mpr (length.symm.trans one)))
  · intro i hi
    rw [pos, eq]
    exact appended_capture loc append i hi

end Layered.Nbe.Physical.Region
