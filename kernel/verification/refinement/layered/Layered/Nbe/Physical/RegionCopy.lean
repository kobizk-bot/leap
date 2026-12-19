import Layered.Nbe.Physical.RegionCells
import Layered.Nbe.Physical.RegionRollback
import Layered.Nbe.Physical.RegionInstall

/-! # Semantic invariant of the installation cursor

The source is fixed while the reconstructed store grows. References to old
slots use facts transported through the mark. References into the copy plan
use the corresponding entry in one of the three output vectors. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out mark : nbe.Engine} {G H J saved : Ghost}
  {frame first : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}

def input (old : nbe.Engine) (frame : nbe.region.RegionFrame) : Input :=
  ⟨old.s, old.region_subst_keys, frame.vals_mark, frame.envs_mark, frame.substs_mark,
    frame.scratch.frame_ids⟩

structure Snapshot (W : World) (Δ : Ctx) (old start : nbe.Engine) (G : Ghost)
    (frame : nbe.region.RegionFrame) : Prop where
  valid : Inv W G Δ old
  active : old.region = some frame
  initial : Inv W G Δ start
  trial : start.first_trial_env = nbe.NONE
  vals : ∀ v, UScalar.cast .Usize v < frame.vals_mark →
    CopiedVal (EngineRd old) (EngineRd start) G G v v
  envs : ∀ e, UScalar.cast .Usize e < frame.envs_mark →
    CopiedFrame (EngineRd old) (EngineRd start) G G e e
  substs : ∀ k, UScalar.cast .Usize k < frame.substs_mark →
    CopiedSubst (EngineRd old) (EngineRd start) k k
  level : ∀ l u, (EngineRd old).LvlReads l u → (EngineRd start).LvlReads l u
  lists : ∀ l us, (EngineRd old).LvlsReads l us → (EngineRd start).LvlsReads l us
  locals : ∀ (i : U32) info, old.s.locals.val[i.val]? = some info →
    start.s.locals.val[i.val]? = some info ∧ UScalar.cast .Usize info.head < frame.vals_mark ∧
      UScalar.cast .Usize info.ty < frame.vals_mark
  scalars : ∀ v x, ¬ UScalar.cast .Usize v < frame.vals_mark →
    (EngineRd old).slotVal v = some x → Scalar x → G.handles.val v = .independent
  binders : ∀ v (pi : Bool) d e b, ¬ UScalar.cast .Usize v < frame.vals_mark →
    (EngineRd old).slotVal v = some (if pi then .Pi d e b else .Lam d e b) →
    BinderEntry W G Δ.context (EngineRd old) (pi, d, e, b) v

theorem before_mark {i : U32} {s : nbe.Store}
    (m : Marks s frame) (hit : (s.vals.val[i.val]?).isSome) :
    UScalar.cast .Usize i < frame.vals_mark := by
  rw [m.vals]
  change (UScalar.cast .Usize i).val < s.vals.val.length
  rw [cast_u32_usize_val]
  simpa using hit

theorem after_mark {i : U32} {r : Rd} (m : Marks r.s frame)
    (ge : ¬ UScalar.cast .Usize i < frame.vals_mark) : r.slotVal i = none := by
  cases h : r.s.vals.val[i.val]? with
  | none => simp [Rd.slotVal, h]
  | some a => exact False.elim (ge (before_mark m (by simp [h])))

theorem snapshot (valid : Inv W saved Δ mark) (marks : Marks mark.s frame)
    (live : old.region = some frame)
    (post : EnginePost W saved Δ { mark with region := some first } old G)
    (same : alloc.vec.Vec.len old.s.locals = frame.locals_mark)
    (initial : Inv W G Δ start) (trial : start.first_trial_env = nbe.NONE)
    (ext : StoreExtends (EngineRd mark) (EngineRd start)) (u : start.s.u = old.s.u)
    (lists : start.s.lists = old.s.lists) :
    Snapshot W Δ old start G frame := by
  have levels : ∀ l us, (EngineRd old).LvlsReads l us → (EngineRd start).LvlsReads l us := by
    intro l us read
    unfold Rd.LvlsReads Rd.LvlReads
    rw [u, lists]
    exact read
  have before : StoreExtends (EngineRd mark) (EngineRd old) := post.ext
  have ghost : GhostExtends saved G (EngineRd mark) := post.ghost
  refine ⟨post.inv, live, initial, trial, ?_, ?_, ?_, ?_, levels, ?_, ?_, ?_⟩
  · intro v lt
    rw [marks.vals] at lt
    apply CopiedVal.of_prefix valid.valsRead before ext ghost ghost
    rw [← cast_u32_usize_val]
    exact lt
  · intro e lt
    rw [marks.envs] at lt
    apply CopiedFrame.of_prefix valid.envsRead before ext ghost ghost
    rw [← cast_u32_usize_val]
    exact lt
  · intro k lt f read
    rcases read with none | ⟨present, sb, us, stored, values, eq⟩
    · exact .inl none
    rw [marks.substs] at lt
    have bound : k.val < mark.s.substs.val.length := by rw [← cast_u32_usize_val]; exact lt
    have atMark := List.getElem?_eq_getElem bound
    have atSource := before.substs _ _ atMark
    cases Option.some.inj (atSource.symm.trans stored)
    exact .inr ⟨present, _, us, ext.substs _ _ atMark, levels _ _ values, eq⟩
  · intro l u' read
    unfold Rd.LvlReads
    rw [u]
    exact read
  · intro i info hit
    have length : old.s.locals.val.length = mark.s.locals.val.length :=
      congrArg (fun x : Usize => x.val) (same.trans marks.locals)
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [length] at lt
    have atMark := List.getElem?_eq_getElem lt
    cases Option.some.inj ((before.locals _ _ atMark).symm.trans hit)
    obtain ⟨_, _, ty, _, _, head, _⟩ := valid.localHead i _ atMark
    refine ⟨ext.locals _ _ atMark, before_mark marks ?_, before_mark marks ?_⟩
    · simpa only [Rd.slotVal, Option.isSome_map] using (Option.isSome_iff_exists.mpr ⟨_, head⟩)
    · simpa only [Rd.slotVal, Option.isSome_map] using ReadsVal.isSome ty
  · intro v val ge hit
    rcases post.effect.fresh v val hit with kept | fresh
    · cases (after_mark (r := EngineRd mark) marks ge).symm.trans kept
    exact fresh.1
  · intro v pi d e b ge hit
    rcases post.effect.fresh v _ hit with kept | fresh
    · cases (after_mark (r := EngineRd mark) marks ge).symm.trans kept
    exact fresh.2 pi d e b rfl

structure CursorOK (W : World) (Δ : Ctx) (old start : nbe.Engine) (G : Ghost)
    (xs : List Source) (en : nbe.Engine) (H : Ghost) (vs es ss : alloc.vec.Vec U32) : Prop where
  post : EnginePost W G Δ start en H
  trial : en.first_trial_env = nbe.NONE
  vals : Installed xs ValueAt (CopiedVal (EngineRd old) (EngineRd en) G H) vs
  envs : Installed xs EnvAt (CopiedFrame (EngineRd old) (EngineRd en) G H) es
  substs : Installed xs SubstAt (CopiedSubst (EngineRd old) (EngineRd en)) ss

namespace CursorOK

theorem initial (snap : Snapshot W Δ old start G frame) :
    CursorOK W Δ old start G [] start G vs es ss := by
  refine ⟨.refl snap.initial, snap.trial, ?_, ?_, ?_⟩
  · intro x i h; simp [ValueAt] at h
  · intro x i h; simp [EnvAt] at h
  · intro x i h; simp [SubstAt] at h

theorem advance (state : CursorOK W Δ old start G xs en H vs es ss)
    (next : EnginePost W H Δ en out J) (trial : out.first_trial_env = en.first_trial_env) :
    CursorOK W Δ old start G xs out J vs es ss :=
  ⟨state.post.trans next, trial.trans state.trial,
    state.vals.mono (fun _ _ h => h.mono next.ext next.ghost),
    state.envs.mono (fun _ _ h => h.mono next.ext next.ghost),
    state.substs.mono (fun _ _ h => h.mono next.ext)⟩

theorem value (state : CursorOK W Δ old start G xs en H vs es ss)
    {v w : U32} {idx : Usize} {prev back}
    (pos : idx.val = xs.length)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) vs idx =
      ok (prev, back)) (copy : CopiedVal (EngineRd old) (EngineRd en) G H v w) :
    CursorOK W Δ old start G (xs ++ [.value v]) en H (back w) es ss := by
  refine ⟨state.post, state.trial, state.vals.write value_split pos write ?_,
    state.envs.skip env_split ?_, state.substs.skip subst_split ?_⟩
  · intro x h
    cases (show Source.value v = .value x from h)
    exact copy
  · rintro x (h | ⟨_, h⟩) <;> cases h
  · rintro x ⟨_, h⟩; cases h

theorem environment (state : CursorOK W Δ old start G xs en H vs es ss)
    {e f : U32} {idx : Usize} {prev back}
    (pos : idx.val = xs.length)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) es idx =
      ok (prev, back)) (copy : CopiedFrame (EngineRd old) (EngineRd en) G H e f) :
    CursorOK W Δ old start G (xs ++ [.environment e]) en H vs (back f) ss := by
  refine ⟨state.post, state.trial, state.vals.skip value_split ?_,
    state.envs.write env_split pos write ?_, state.substs.skip subst_split ?_⟩
  · intro x h; cases h
  · rintro x (h | ⟨_, h⟩) <;> cases h
    exact copy
  · rintro x ⟨_, h⟩; cases h

theorem substitution (state : CursorOK W Δ old start G xs en H vs es ss)
    {e f k l : U32} {idx : Usize} {prev back prev' back'}
    (pos : idx.val = xs.length)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) es idx =
      ok (prev, back))
    (write' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ss idx =
      ok (prev', back'))
    (root : CopiedFrame (EngineRd old) (EngineRd en) G H e f)
    (subst : CopiedSubst (EngineRd old) (EngineRd en) k l) :
    CursorOK W Δ old start G (xs ++ [.substitution k e]) en H vs (back f) (back' l) := by
  refine ⟨state.post, state.trial, state.vals.skip value_split ?_,
    state.envs.write env_split pos write ?_, state.substs.write subst_split pos write' ?_⟩
  · intro x h; cases h
  · rintro x (h | ⟨_, h⟩) <;> cases h
    exact root
  · rintro x ⟨_, h⟩; cases h
    exact subst

end CursorOK
end Layered.Nbe.Physical.Region
