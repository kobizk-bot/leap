module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.VerifiedInterner
import LeapRefinement.Transfer.Twin.StorageNodeReplay
import LeapRefinement.Host.Twin.Bodies.L000_9
import LeapRefinement.Host.Twin.Bodies.L002_5
import LeapRefinement.Host.Twin.Bodies.L004_7
meta import LeapRefinement.Transfer.Derive

/-! Transfer lemmas for the `scope_backend` sources: a returning twin run of one of them on a cursor of legal
replies is the source equation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.packed_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_uncached
  with "0.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.extra_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_uncached
  with "0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.level_args_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_uncached
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.wide_masks_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.wide_masks_uncached
  with "0.3.0"

/-- A returning twin run of `Storage::packed_uncached` is the source's uncached read of `packed`. -/
private theorem packed_uncached_wf {own : Option InputId} {self : scope_backend.Storage} {i : Usize}
    {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_uncached self i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_uncached self i).entry q = ok (r, rest)) :
    scope_backend.Storage.packed_uncached self i = ok r :=
  scope_backend.Storage.packed_uncached_src hw.base hq h

/-- A returning twin run of `Storage::try_packed_uncached` is the source's bounded uncached read of `packed`. -/
theorem scope_backend.Storage.try_packed_uncached_src {own : Option InputId} {self : scope_backend.Storage}
    {i : Usize} {q rest : Cursor pureSignature} {r : Option scope_backend.PackedNode}
    (hw : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.packed.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_packed_uncached self i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_packed_uncached self i).entry q = ok (r, rest)) :
    scope_backend.Storage.try_packed_uncached self i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_packed_uncached.eq_body] at h
  unfold scope_backend.Storage.try_packed_uncached
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  rw [hi1, bind_ok]
  by_cases hge : i ≥ i1
  · replace h := (body_dite_pos hge).symm.trans h
    simp only [hge, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hge).symm.trans h
    simp only [hge, ↓reduceIte]
    obtain ⟨er, mid, her, h⟩ := body_bind_ok h
    erw [arena_get_uncached_transfer .PackedNode hw hq her, bind_ok]
    exact (body_lift_ok h).1

/-- A returning twin run of `Storage::extra_uncached` is the source's uncached read of `extra`. -/
private theorem extra_uncached_wf {own : Option InputId} {self : scope_backend.Storage} {i : Usize}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_uncached self i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_uncached self i).entry q = ok (r, rest)) :
    scope_backend.Storage.extra_uncached self i = ok r :=
  scope_backend.Storage.extra_uncached_src hw.base hq h

/-- A returning twin run of `Storage::level_args_uncached` is the source's uncached read of `level_args`. -/
private theorem level_args_uncached_wf {own : Option InputId} {self : scope_backend.Storage}
    {i : Usize} {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_uncached self i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_uncached self i).entry q = ok (r, rest)) :
    scope_backend.Storage.level_args_uncached self i = ok r :=
  scope_backend.Storage.level_args_uncached_src hw.base hq h

/-- A returning twin run of `Storage::wide_masks_uncached` is the source's uncached read of `wide_masks`. -/
private theorem wide_masks_uncached_wf {own : Option InputId} {self : scope_backend.Storage}
    {i : Usize} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.wide_masks_uncached self i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.wide_masks_uncached self i).entry q = ok (r, rest)) :
    scope_backend.Storage.wide_masks_uncached self i = ok r :=
  scope_backend.Storage.wide_masks_uncached_src hw.base hq h

/-- A returning twin run of `Storage::extra_pair` is the source's read of the extra arena. -/
theorem scope_backend.Storage.extra_pair_src {own : Option InputId} {self : scope_backend.Storage} {idx : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.extra_pair self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_pair.eq_body] at h
  unfold scope_backend.Storage.extra_pair
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact extra_uncached_wf hw hq h

/-- A returning twin run of `Storage::packed_ref` is the source's read of the packed arena. -/
theorem scope_backend.Storage.packed_ref_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref self e).entry q = ok (r, rest)) :
    scope_backend.Storage.packed_ref self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref.eq_body] at h
  unfold scope_backend.Storage.packed_ref
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact packed_uncached_wf hw hq h

/-- A returning twin run of the `Storage::view_packed` closure's `call_once` is the source's read of the extra
arena. -/
theorem scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.view_packed.closure} {a : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).entry q = ok (r, rest)) :
    scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  unfold scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact extra_uncached_wf hw hq h

/-- A returning twin run of `Storage::str_literal_at` is the source's read of the string arena. -/
theorem scope_backend.Storage.str_literal_at_src {own : Option InputId} {self : scope_backend.Storage} {idx : U32}
    {q rest : Cursor pureSignature} {r : Str}
    (hw : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.str_literal_at self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal_at.eq_body] at h
  unfold scope_backend.Storage.str_literal_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs i = ok a :=
    arena_index_transfer .ArcString hw.base hq hc
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `Storage::mask_from_packed` is the source's mask for the node. -/
theorem scope_backend.Storage.mask_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.mask_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed.eq_body] at h
  unfold scope_backend.Storage.mask_from_packed
  obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
  rw [hmt, bind_ok]
  cases mt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact wide_masks_uncached_wf hw hq h
  · exact (body_lift_ok h).1

/-- A returning twin run of `Storage::loose_from_packed` is the source's loose bound for the node. -/
theorem scope_backend.Storage.loose_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.loose_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.loose_from_packed.eq_body] at h
  unfold scope_backend.Storage.loose_from_packed
  obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
  rw [hmt, bind_ok]
  cases mt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact wide_masks_uncached_wf hw hq h

/-- A returning twin run of the `Storage::level_args_at` loop is the source loop's result, for a well-formed level
argument arena. -/
theorem scope_backend.Storage.level_args_at_loop_src {own : Option InputId} {s : scope_backend.Storage}
    {off len : Usize} {out : smallvec.SmallVec (Array U32 4#usize) U32} {i : Usize}
    {q rest : Cursor pureSignature} {w : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop s off len out i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop s off len out i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.level_args_at_loop s off len out i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop.eq_body] at h
  let spec : (i : Unit) →
      (scope_backend.Storage × Usize × Usize × smallvec.SmallVec (Array U32 4#usize) U32 × Usize) →
      Cursor pureSignature → smallvec.SmallVec (Array U32 4#usize) U32 → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.level_args_at_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, off, len, out, i) q w rest h hw hq
  intro _ ⟨s', off', len', out', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.level_args_at_loop]
  by_cases hlt : i' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨o1, ho1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, mid1, hv, hrun⟩ := bind_body_ok hrun
    have hv' : scope_backend.Storage.level_args_uncached s' i2 = ok v :=
      level_args_uncached_wf hw' hq' hv
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨o2, ho2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
    have hrec := hcall () (s', off', len', o2, i4) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
    simp only [ho1, hi2, hv', ho2, hi4, bind_ok]
    exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of `Storage::level_args_at` is the source's pooled level-argument read. -/
theorem scope_backend.Storage.level_args_at_src {own : Option InputId} {self : scope_backend.Storage}
    {off : Usize} {q rest : Cursor pureSignature} {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at self off).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at self off).entry q = ok (r, rest)) :
    scope_backend.Storage.level_args_at self off = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at.eq_body] at h
  unfold scope_backend.Storage.level_args_at
  obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.level_args_uncached self off = ok v :=
    level_args_uncached_wf hw hq hv
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hv', bind_ok]
  obtain ⟨len, hlen, h⟩ := body_bind_lift_ok h
  rw [hlen, bind_ok]
  obtain ⟨out, hout, h⟩ := body_bind_lift_ok h
  rw [hout, bind_ok]
  exact scope_backend.Storage.level_args_at_loop_src hw hq1 h

/-- A returning twin run of `Storage::mask_at` is the source's mask read for the node. -/
theorem scope_backend.Storage.mask_at_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF self.packed) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_at self e).entry q = ok (r, rest)) :
    scope_backend.Storage.mask_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_at.eq_body] at h
  unfold scope_backend.Storage.mask_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.Storage.packed_uncached self i = ok pn :=
    packed_uncached_wf hw hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.mask_from_packed_src hwm hq1 h

/-- A returning twin run of `Storage::const_universe_args_from_packed` is the source's universe-argument read. -/
theorem scope_backend.Storage.const_universe_args_from_packed_src {own : Option InputId}
    {self : scope_backend.Storage} {p : scope_backend.PackedNode} {q rest : Cursor pureSignature}
    {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed self p).entry q =
        ok (r, rest)) :
    scope_backend.Storage.const_universe_args_from_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed.eq_body] at h
  unfold scope_backend.Storage.const_universe_args_from_packed
  obtain ⟨clt, hclt, h⟩ := body_bind_lift_ok h
  rw [hclt, bind_ok]
  cases clt <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact scope_backend.Storage.level_args_at_src hw hq h

/-- A returning twin run of `Storage::const_universe_args` is the source's universe-argument read at the node. -/
theorem scope_backend.Storage.const_universe_args_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.packed) (hwl : ArenaWF self.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args self e).entry q = ok (r, rest)) :
    scope_backend.Storage.const_universe_args self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args.eq_body] at h
  unfold scope_backend.Storage.const_universe_args
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.Storage.packed_uncached self i = ok pn :=
    packed_uncached_wf hw hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.const_universe_args_from_packed_src hwl hq1 h

/-- A returning twin run of `Storage::view_packed` is the source's view of the packed node. -/
theorem scope_backend.Storage.view_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.view_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed.eq_body] at h
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i2288779563.LeapRefinement.Host.Twin.Bodies.L002_5]
    at h
  unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  dsimp only at h
  cases kind <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1

/-- A returning twin run of `Storage::view_node` is the source's view of the node. -/
theorem scope_backend.Storage.view_node_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.packed) (hwe : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node self e).entry q = ok (r, rest)) :
    scope_backend.Storage.view_node self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node.eq_body] at h
  unfold scope_backend.Storage.view_node
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.Storage.packed_uncached self i = ok pn :=
    packed_uncached_wf hw hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.view_packed_src hwe hq1 h

/-- A returning twin run of `Storage::extra_at_slow` is the source's read of the extra arena. -/
theorem scope_backend.Storage.extra_at_slow_src {own : Option InputId} {self : scope_backend.Storage}
    {idx : U32} {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_at_slow self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_at_slow self idx).entry q = ok (r, rest)) :
    scope_backend.Storage.extra_at_slow self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_at_slow.eq_body] at h
  unfold scope_backend.Storage.extra_at_slow
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact extra_uncached_wf hw hq h

/-- A returning twin run of `Storage::packed_ref_slow` is the source's read of the packed arena. -/
theorem scope_backend.Storage.packed_ref_slow_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref_slow self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref_slow self e).entry q = ok (r, rest)) :
    scope_backend.Storage.packed_ref_slow self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_ref_slow.eq_body] at h
  unfold scope_backend.Storage.packed_ref_slow
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact packed_uncached_wf hw hq h

/-- A returning twin run of `Storage::short_bound_at` is the source's loose bound for the node. -/
theorem scope_backend.Storage.short_bound_at_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : U16}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.short_bound_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.short_bound_at self e).entry q = ok (r, rest)) :
    scope_backend.Storage.short_bound_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.short_bound_at.eq_body] at h
  unfold scope_backend.Storage.short_bound_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.Storage.packed_uncached self i = ok pn :=
    packed_uncached_wf hw hq hp
  rw [hp', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of the `Storage::unpack_packed` closure's `call_once` is the source's read of the extra
arena. -/
theorem scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.unpack_packed.closure} {a : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c a).entry q = ok (r, rest)) :
    scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact extra_uncached_wf hw hq h

/-- A returning twin run of the `Storage::fingerprint_packed` loop is the source loop's hash. -/
theorem scope_backend.Storage.fingerprint_packed_loop0_src {own : Option InputId}
    {s : scope_backend.Storage} {hash : U64} {off len i : Usize}
    {q rest : Cursor pureSignature} {w : U64}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed_loop0 s hash off len i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed_loop0 s hash off len i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed_loop0.eq_body] at h
  let spec : (i : Unit) → (scope_backend.Storage × U64 × Usize × Usize × Usize) →
      Cursor pureSignature → U64 → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.fingerprint_packed_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, hash, off, len, i) q w rest h hw hq
  intro _ ⟨s', hash', off', len', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.fingerprint_packed_loop0]
  by_cases hlt : i' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, mid1, hv, hrun⟩ := bind_body_ok hrun
    have hv' : scope_backend.Storage.level_args_uncached s' i2 = ok v :=
      level_args_uncached_wf hw' hq' hv
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
    obtain ⟨hash1, hmix, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
    have hrec := hcall () (s', hash1, off', len', i5) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
    simp only [hi1, hi2, hv', hi4, hmix, hi5, bind_ok]
    exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of the `Storage::nodes_equal` loop is the source loop's result. -/
theorem scope_backend.Storage.nodes_equal_loop_src {own : Option InputId} {s : scope_backend.Storage}
    {oa ob la i : Usize} {q rest : Cursor pureSignature} {w : Unit ⊕ Unit}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nodes_equal_loop s oa ob la i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nodes_equal_loop s oa ob la i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.nodes_equal_loop s oa ob la i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nodes_equal_loop.eq_body] at h
  let spec : (i : Unit) → (scope_backend.Storage × Usize × Usize × Usize × Usize) →
      Cursor pureSignature → Unit ⊕ Unit → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.nodes_equal_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, oa, ob, la, i) q w rest h hw hq
  intro _ ⟨s', oa', ob', la', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.nodes_equal_loop]
  by_cases hlt : i' < la'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v1, mid1, hv1, hrun⟩ := bind_body_ok hrun
    have hv1' : scope_backend.Storage.level_args_uncached s' i2 = ok v1 :=
      level_args_uncached_wf hw' hq' hv1
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv1
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v2, mid2, hv2, hrun⟩ := bind_body_ok hrun
    have hv2' : scope_backend.Storage.level_args_uncached s' i5 = ok v2 :=
      level_args_uncached_wf hw' hq1 hv2
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hv2
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    simp only [hi1, hi2, hv1', hi4, hi5, hv2', bind_ok]
    by_cases hne : (v1 != v2) = true
    · replace hrun := (evalWith_dite_pos hne).symm.trans hrun
      simp only [hne, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hne).symm.trans hrun
      simp only [hne, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨i7, hi7, hrun⟩ := bind_lift_ok hrun
      have hrec := hcall () (s', oa', ob', la', i7) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq2
      simp only [hi7, bind_ok]
      exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of the `Storage::free_bound_lookup_base` loop is the source loop's result. -/
theorem scope_backend.Storage.free_bound_lookup_base_loop_src {own : Option InputId}
    {s : scope_backend.Storage} {e : U32} {lo len : Usize}
    {q rest : Cursor pureSignature} {w : U32 ⊕ Unit}
    (hw : ArenaWF s.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop s e lo len).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop s e lo len).entry q =
        ok (w, rest)) :
    scope_backend.Storage.free_bound_lookup_base_loop s e lo len = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop.eq_body] at h
  let spec : (i : Unit) → (scope_backend.Storage × U32 × Usize × Usize) →
      Cursor pureSignature → U32 ⊕ Unit → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.free_bounds → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.free_bound_lookup_base_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, e, lo, len) q w rest h hw hq
  intro _ ⟨s', e', lo', len'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.free_bound_lookup_base_loop]
  by_cases hlt : lo' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨mid, hmid, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a, mid1, ha, hrun⟩ := bind_body_ok hrun
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        ArrayU322.Insts.Leap_kernelStoragePageRecord s'.free_bounds mid = ok a :=
      arena_index_transfer .ArrayU322 hw'.base hq' ha
    obtain ⟨pre, hpre⟩ := body_prefix _ _ ha
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨id, hid, hrun⟩ := bind_lift_ok hrun
    obtain ⟨bound, hbound, hrun⟩ := bind_lift_ok hrun
    simp only [hi, hi1, hmid, ha', hid, hbound, bind_ok]
    by_cases h1 : id < e'
    · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
      simp only [h1, ↓reduceIte]
      obtain ⟨lo1, hlo1, hrun⟩ := bind_lift_ok hrun
      have hrec := hcall () (s', e', lo1, len') _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
      simp only [hlo1, bind_ok]
      exact hrec
    · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
      simp only [h1, ↓reduceIte]
      by_cases h2 : id > e'
      · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
        simp only [h2, ↓reduceIte]
        exact hcall () (s', e', lo', mid) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq1
      · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
        simp only [h2, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hrun).1
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of the `Storage::same_packed` loop is the source loop's result. -/
theorem scope_backend.Storage.same_packed_loop_src {own : Option InputId} {s : scope_backend.Storage}
    {pn : scope_backend.PackedNode} {other : expr_ast.Node} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {slice : Slice U32} {off off1 len i : Usize}
    {q rest : Cursor pureSignature} {w : Unit ⊕ Unit}
    (hw : ArenaWF s.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop s pn other n us slice off off1 len i).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop s pn other n us slice off off1 len i).entry q =
        ok (w, rest)) :
    scope_backend.Storage.same_packed_loop s pn other n us slice off off1 len i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop.eq_body] at h
  let spec : (i : Unit) →
      (scope_backend.Storage × scope_backend.PackedNode × expr_ast.Node × U32 ×
        expr_ast.universe_args.UniverseArgs × Slice U32 × Usize × Usize × Usize × Usize) →
      Cursor pureSignature → Unit ⊕ Unit → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.1.level_args → AllReplies (LegalReply pureClosures own) q →
      scope_backend.Storage.same_packed_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, pn, other, n, us, slice, off, off1, len, i) q w rest h hw hq
  intro _ ⟨s', pn', other', n', us', sl', off', off1', len', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [scope_backend.Storage.same_packed_loop]
  by_cases hlt : i' < len'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨i1, hi1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, mid1, hv, hrun⟩ := bind_body_ok hrun
    have hv' : scope_backend.Storage.level_args_uncached s' i2 = ok v :=
      level_args_uncached_wf hw' hq' hv
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hv
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨u, hu, hrun⟩ := bind_lift_ok hrun
    simp only [hi1, hi2, hv', hu, bind_ok]
    by_cases hne : (v != u) = true
    · replace hrun := (evalWith_dite_pos hne).symm.trans hrun
      simp only [hne, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hne).symm.trans hrun
      simp only [hne, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
      have hrec := hcall () (s', pn', other', n', us', sl', off', off1', len', i5) _ _ _
        (MBody.evalWith_call_ok hrun) hw' hq1
      simp only [hi5, bind_ok]
      exact hrec
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of `Storage::free_bound_lookup_base` is the source's lookup result. -/
theorem scope_backend.Storage.free_bound_lookup_base_src {own : Option InputId}
    {self : scope_backend.Storage} {e : U32} {q rest : Cursor pureSignature} {r : Option U32}
    (hw : ArenaWF self.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base self e).entry q = ok (r, rest)) :
    scope_backend.Storage.free_bound_lookup_base self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base.eq_body] at h
  unfold scope_backend.Storage.free_bound_lookup_base
  obtain ⟨len, hlen, h⟩ := body_bind_lift_ok h
  rw [hlen, bind_ok]
  by_cases hz : len = 0#usize
  · replace h := (body_dite_pos hz).symm.trans h
    simp only [hz, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hz).symm.trans h
    simp only [hz, ↓reduceIte]
    obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
    have hv' : scope_backend.Storage.free_bound_lookup_base_loop self e 0#usize len = ok v :=
      scope_backend.Storage.free_bound_lookup_base_loop_src hw hq hv
    rw [hv', bind_ok]
    cases v with
    | inl i => exact (body_lift_ok h).1
    | inr u => exact (body_lift_ok h).1

/-- A returning twin run of `Storage::unpack_packed` is the source's node read: the decode yields a `NodeView`
whose arm either wraps its payload or reads the nats or strs arena. -/
theorem scope_backend.Storage.unpack_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : expr_ast.Node}
    (hwe : ArenaWF self.extra) (hl : ArenaWF self.level_args)
    (hn : ArenaWF self.nats) (hs : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed self p).entry q = ok (r, rest)) :
    scope_backend.Storage.unpack_packed self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed.eq_body] at h
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3403169984.LeapRefinement.Host.Twin.Bodies.L004_7]
    at h
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view
  cases kind <;> dsimp only at h ⊢
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    obtain ⟨us, mid2, hus, h⟩ := body_bind_ok h
    have hus' : scope_backend.Storage.const_universe_args_from_packed self ⟨pa, pb, pu, scope_backend.PackedKind.Const, flags, rng⟩ = ok us :=
      scope_backend.Storage.const_universe_args_from_packed_src hl hq hus
    rw [hus', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨a, mid1, hc, hdec⟩ := body_bind_ok hdec
    have hc' : scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hwe hq hc
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    obtain ⟨v, hv, hval⟩ := bind_eq_ok hval
    obtain ⟨b, hb, hval⟩ := bind_eq_ok hval
    cases Result.ok_injective hval
    simp only at h ⊢
    simp only [hc', hv, hb, bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨a, mid1, hc, hdec⟩ := body_bind_ok hdec
    have hc' : scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hwe hq hc
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    obtain ⟨n, hnn, hval⟩ := bind_eq_ok hval
    obtain ⟨i, hi, hval⟩ := bind_eq_ok hval
    cases Result.ok_injective hval
    simp only at h ⊢
    simp only [hc', hnn, hi, bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
    obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord self.nats i = ok v :=
      arena_index_transfer .ArcBigUint hn.base hq hv
    simp only [hi, hv', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨nv, mid, hdec, h⟩ := body_bind_ok h
    obtain ⟨hval, rfl⟩ := body_lift_ok hdec
    cases Result.ok_injective hval
    simp only [bind_ok] at h ⊢
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
    obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs i = ok v :=
      arena_index_transfer .ArcString hs.base hq hv
    simp only [hi, hv', bind_ok]
    exact (body_lift_ok h).1

/-- A returning twin run of `Storage::unpack` is the source's node read at the handle. -/
theorem scope_backend.Storage.unpack_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : expr_ast.Node}
    (hwp : ArenaWF self.packed) (hwe : ArenaWF self.extra) (hl : ArenaWF self.level_args)
    (hn : ArenaWF self.nats) (hs : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack self e).entry q = ok (r, rest)) :
    scope_backend.Storage.unpack self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack.eq_body] at h
  unfold scope_backend.Storage.unpack
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.Storage.packed_uncached self i = ok pn :=
    packed_uncached_wf hwp hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.unpack_packed_src hwe hl hn hs hq1 h

/-- A returning twin run of `StorageView::extra_at` is the source's read: the view's own slice below its length,
the store's arena past it. -/
theorem scope_backend.StorageView.extra_at_src {own : Option InputId} {self : scope_backend.StorageView}
    {idx : U32} {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.extra_at self idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.extra_at self idx).entry q = ok (r, rest)) :
    scope_backend.StorageView.extra_at self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.extra_at.eq_body] at h
  unfold scope_backend.StorageView.extra_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  by_cases hlt : i < self.extra.len
  · replace h := (body_dite_pos hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact scope_backend.Storage.extra_at_slow_src hw hq h

/-- A returning twin run of `StorageView::packed_ref` is the source's read: the view's own slice below its length,
the store's arena past it. -/
theorem scope_backend.StorageView.packed_ref_src {own : Option InputId} {self : scope_backend.StorageView}
    {e : U32} {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.storage.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.packed_ref self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.packed_ref self e).entry q = ok (r, rest)) :
    scope_backend.StorageView.packed_ref self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.packed_ref.eq_body] at h
  unfold scope_backend.StorageView.packed_ref
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  by_cases hlt : i < self.packed.len
  · replace h := (body_dite_pos hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hlt).symm.trans h
    simp only [hlt, ↓reduceIte]
    exact scope_backend.Storage.packed_ref_slow_src hw hq h

/-- A returning twin run of `StorageView::polymorphic_at` is the source's flag test on the node the view reads. -/
theorem scope_backend.StorageView.polymorphic_at_src {own : Option InputId} {self : scope_backend.StorageView}
    {e : U32} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.storage.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at self e).entry q = ok (r, rest)) :
    scope_backend.StorageView.polymorphic_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at.eq_body] at h
  unfold scope_backend.StorageView.polymorphic_at
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.StorageView.packed_ref self e = ok pn :=
    scope_backend.StorageView.packed_ref_src hw hq hp
  rw [hp', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `Storage::free_slow` is the source's saturated free bound: the tail slot when the
handle is past the tail base and its entry is non-zero, else the base's search. -/
theorem scope_backend.Storage.free_slow_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF self.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow self e).entry q = ok (r, rest)) :
    scope_backend.Storage.free_slow self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow.eq_body] at h
  unfold scope_backend.Storage.free_slow
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨off1, hoff, h⟩ := body_bind_lift_ok h
  rw [hoff, bind_ok]
  cases off1 with
  | none =>
    obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.Storage.free_bound_lookup_base self e = ok a :=
      scope_backend.Storage.free_bound_lookup_base_src hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  | some off =>
    dsimp only
    obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
    rw [hb, bind_ok]
    cases b with
    | none =>
      obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
      have hc' : scope_backend.Storage.free_bound_lookup_base self e = ok a :=
        scope_backend.Storage.free_bound_lookup_base_src hw hq hc
      rw [hc', bind_ok]
      exact (body_lift_ok h).1
    | some bound =>
      dsimp only
      by_cases hz : (bound != 0#u32) = true
      · replace h := (body_dite_pos hz).symm.trans h
        simp only [hz, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hz).symm.trans h
        simp only [hz, ↓reduceIte, Bool.false_eq_true]
        obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
        have hc' : scope_backend.Storage.free_bound_lookup_base self e = ok a :=
          scope_backend.Storage.free_bound_lookup_base_src hw hq hc
        rw [hc', bind_ok]
        exact (body_lift_ok h).1

/-- A returning twin run of `Storage::free_bound_lookup` is the source's lookup: a non-free node at the handle is
`none`, and a free node past the tail base reads the tail slot, else the base's search. -/
theorem scope_backend.Storage.free_bound_lookup_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {q rest : Cursor pureSignature} {r : Option U32}
    (hw : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup self e).entry q = ok (r, rest)) :
    scope_backend.Storage.free_bound_lookup self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup.eq_body] at h
  unfold scope_backend.Storage.free_bound_lookup
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  nth_rewrite 1 [hi]
  rw [bind_ok]
  obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
  have ho' : scope_backend.Storage.try_packed_uncached self i = ok o :=
    scope_backend.Storage.try_packed_uncached_src hw.base hq ho
  obtain ⟨pre, hpre⟩ := body_prefix _ _ ho
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [ho', bind_ok]
  cases o with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only
    obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
    rw [ha, bind_ok]
    by_cases hsat : a < scope_backend.FREE_SAT
    · replace h := (body_dite_pos hsat).symm.trans h
      simp only [hsat, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hsat).symm.trans h
      simp only [hsat, ↓reduceIte]
      obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
      rw [hi2, bind_ok]
      obtain ⟨off1, hoff, h⟩ := body_bind_lift_ok h
      rw [hoff, bind_ok]
      cases off1 with
      | none => exact scope_backend.Storage.free_bound_lookup_base_src hwfb hq1 h
      | some offv =>
        dsimp only
        obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
        rw [hb, bind_ok]
        cases b with
        | none => exact scope_backend.Storage.free_bound_lookup_base_src hwfb hq1 h
        | some bound =>
          dsimp only
          by_cases hz : (bound != 0#u32) = true
          · replace h := (body_dite_pos hz).symm.trans h
            simp only [hz, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hz).symm.trans h
            simp only [hz, ↓reduceIte, Bool.false_eq_true]
            exact scope_backend.Storage.free_bound_lookup_base_src hwfb hq1 h

/-- A returning twin run of `Storage::meta_slow` is the source's metadata for the node: the free value is inline or
looked up, and the mask tag either names it or reads the wide-mask arena. -/
theorem scope_backend.Storage.meta_slow_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_slow self e p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_slow self e p).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_slow self e p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_slow.eq_body] at h
  unfold scope_backend.Storage.meta_slow
  obtain ⟨fi, hfi, h⟩ := body_bind_lift_ok h
  rw [hfi, bind_ok]
  by_cases hsat : fi < scope_backend.FREE_SAT
  · rw [dite_eq_left hsat] at h
    simp only [hsat, ↓reduceIte]
    obtain ⟨fv, hfv, h⟩ := body_bind_lift_ok h
    rw [hfv, bind_ok]
    obtain ⟨pl, hpl, h⟩ := body_bind_lift_ok h
    rw [hpl, bind_ok]
    obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
    rw [hmt, bind_ok]
    cases mt with
    | Inline u => dsimp only at h ⊢; exact (body_lift_ok h).1
    | AllShort => dsimp only at h ⊢; exact (body_lift_ok h).1
    | WideMask idx =>
      dsimp only at h ⊢
      obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
      rw [hi, bind_ok]
      obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
      have hv' : scope_backend.Storage.wide_masks_uncached self idx = ok v :=
        wide_masks_uncached_wf hwm hq hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1
    | WideBound idx =>
      dsimp only at h ⊢
      obtain ⟨v, mid, hv, h⟩ := body_bind_ok h
      have hv' : scope_backend.Storage.wide_masks_uncached self idx = ok v :=
        wide_masks_uncached_wf hwm hq hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1
  · rw [dite_eq_right hsat] at h
    simp only [hsat, ↓reduceIte]
    obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
    obtain ⟨o1, midA, hl, hexp⟩ := body_bind_ok ho
    have hl' : scope_backend.Storage.free_bound_lookup self e = ok o1 :=
      scope_backend.Storage.free_bound_lookup_src hwp hwfb hq hl
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hl
    have hq1 : AllReplies (LegalReply pureClosures own) midA := allReplies_suffix (hpre ▸ hq)
    obtain ⟨-, rfl⟩ := body_lift_ok hexp
    rw [hl', bind_ok]
    rw [(body_lift_ok hexp).1, bind_ok]
    obtain ⟨pl, hpl, h⟩ := body_bind_lift_ok h
    rw [hpl, bind_ok]
    obtain ⟨mt, hmt, h⟩ := body_bind_lift_ok h
    rw [hmt, bind_ok]
    cases mt with
    | Inline u => dsimp only at h ⊢; exact (body_lift_ok h).1
    | AllShort => dsimp only at h ⊢; exact (body_lift_ok h).1
    | WideMask idx =>
      dsimp only at h ⊢
      obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
      rw [hi, bind_ok]
      obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
      have hv' : scope_backend.Storage.wide_masks_uncached self idx = ok v :=
        wide_masks_uncached_wf hwm hq1 hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1
    | WideBound idx =>
      dsimp only at h ⊢
      obtain ⟨v, mid2, hv, h⟩ := body_bind_ok h
      have hv' : scope_backend.Storage.wide_masks_uncached self idx = ok v :=
        wide_masks_uncached_wf hwm hq1 hv
      rw [hv', bind_ok]
      exact (body_lift_ok h).1

/-- A returning twin run of `Storage::meta_from_packed` is the source's metadata: an inline mask tag builds the
`Meta` directly, otherwise `meta_slow` decides. -/
theorem scope_backend.Storage.meta_from_packed_src {own : Option InputId} {self : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_from_packed self e p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_from_packed self e p).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_from_packed self e p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_from_packed.eq_body] at h
  unfold scope_backend.Storage.meta_from_packed
  obtain ⟨fi, hfi, h⟩ := body_bind_lift_ok h
  rw [hfi, bind_ok]
  obtain ⟨wb, hwb, h⟩ := body_bind_lift_ok h
  rw [hwb, bind_ok]
  obtain ⟨an, han, h⟩ := body_bind_lift_ok h
  rw [han, bind_ok]
  by_cases hz : an = 0#u32
  · rw [dite_eq_left hz] at h
    simp only [hz, ↓reduceIte]
    by_cases hsat : fi < scope_backend.FREE_SAT
    · rw [dite_eq_left hsat] at h
      simp only [hsat, ↓reduceIte]
      exact (body_lift_ok h).1
    · rw [dite_eq_right hsat] at h
      simp only [hsat, ↓reduceIte]
      exact scope_backend.Storage.meta_slow_src hwp hwfb hwm hq h
  · rw [dite_eq_right hz] at h
    simp only [hz, ↓reduceIte]
    exact scope_backend.Storage.meta_slow_src hwp hwfb hwm hq h

/-- The `try_view_node` closure's `call_once` is `view_packed`. -/
theorem scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.try_view_node.closure} {p : scope_backend.PackedNode}
    {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF c.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once
        c p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once
        c p).entry q = ok (r, rest)) :
    scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once c p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once.eq_body]
    at h
  exact scope_backend.Storage.view_packed_src hw hq h

/-- The `try_meta_at` closure's `call_once` is `meta_from_packed` at the closure's own store and handle. -/
theorem scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once_src
    {own : Option InputId} {c : scope_backend.Storage.try_meta_at.closure} {p : scope_backend.PackedNode}
    {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF c.1.packed) (hwfb : ArenaWF c.1.free_bounds) (hwm : ArenaWF c.1.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once
        c p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once
        c p).entry q = ok (r, rest)) :
    scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once c p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once.eq_body]
    at h
  exact scope_backend.Storage.meta_from_packed_src hwp hwfb hwm hq h

/-- The `decode_view` closure's `call_once` is `StorageView::extra_at`. -/
theorem scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {own : Option InputId} {c : scope_backend.StorageView.decode_view.closure} {idx : U32}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c idx).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        c idx).entry q = ok (r, rest)) :
    scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body]
    at h
  exact scope_backend.StorageView.extra_at_src hw hq h

/-- A returning twin run of `Storage::meta_at` is the source's metadata at the handle. -/
theorem scope_backend.Storage.meta_at_src {own : Option InputId} {self : scope_backend.Storage} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_at self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_at self e).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_at self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_at.eq_body] at h
  unfold scope_backend.Storage.meta_at
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.Storage.packed_uncached self i = ok pn :=
    packed_uncached_wf hwp hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.Storage.meta_from_packed_src hwp hwfb hwm hq1 h

/-- The `meta_of` closure's `call` is `meta_at`. -/
theorem scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
    {own : Option InputId} {c : scope_backend.Storage.meta_of.closure} {e : U32}
    {q rest : Cursor pureSignature} {r : scope_backend.Meta}
    (hwp : ArenaWF c.packed) (hwfb : ArenaWF c.free_bounds) (hwm : ArenaWF c.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
        c e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
        c e).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call c e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call.eq_body]
    at h
  exact scope_backend.Storage.meta_at_src hwp hwfb hwm hq h

/-- A returning twin run of `Storage::meta_of` is the source's metadata for the node. -/
theorem scope_backend.Storage.meta_of_src {own : Option InputId} {self : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {q rest : Cursor pureSignature} {r : Option scope_backend.Meta}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of self node leaf).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of self node leaf).entry q = ok (r, rest)) :
    scope_backend.Storage.meta_of self node leaf = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.meta_of.eq_body] at h
  unfold scope_backend.Storage.meta_of
  cases node <;> dsimp only at h ⊢
  all_goals first
    | exact (body_lift_ok h).1
    | (obtain ⟨m1, mid1, hc1, h⟩ := body_bind_ok h
       have hc1' := scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
         hwp hwfb hwm hq hc1
       obtain ⟨p1, hp1⟩ := body_prefix _ _ hc1
       have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
       rw [hc1', bind_ok]
       first
       | exact (body_lift_ok h).1
       | (obtain ⟨m2, mid2, hc2, h⟩ := body_bind_ok h
          have hc2' := scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
            hwp hwfb hwm hq1 hc2
          obtain ⟨p2, hp2⟩ := body_prefix _ _ hc2
          have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp2 ▸ hq1)
          rw [hc2', bind_ok]
          first
          | exact (body_lift_ok h).1
          | (obtain ⟨m3, mid3, hc3, h⟩ := body_bind_ok h
             have hc3' := scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call_src
               hwp hwfb hwm hq2 hc3
             rw [hc3', bind_ok]
             exact (body_lift_ok h).1)))

/-- A returning twin run of `Storage::push_node_slow` is the source's node push. -/
theorem scope_backend.Storage.push_node_slow_src {own : Option InputId} {self : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {q rest : Cursor pureSignature}
    {r : Option U32 × scope_backend.Storage}
    (hwp : ArenaWF self.packed) (hwfb : ArenaWF self.free_bounds) (hwm : ArenaWF self.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow self node leaf).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow self node leaf).entry q = ok (r, rest)) :
    scope_backend.Storage.push_node_slow self node leaf = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_node_slow.eq_body] at h
  unfold scope_backend.Storage.push_node_slow
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  have hm' : scope_backend.Storage.meta_of self node leaf = ok m :=
    scope_backend.Storage.meta_of_src hwp hwfb hwm hq hm
  obtain ⟨p, hp⟩ := body_prefix _ _ hm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hp ▸ hq)
  rw [hm', bind_ok]
  cases m with
  | none => exact (body_lift_ok h).1
  | some val => exact (body_lift_ok h).1

/-- A returning twin run of `StorageView::decode_view` is the source's view of the packed node, at the view's own
store. -/
theorem scope_backend.StorageView.decode_view_src {own : Option InputId} {self : scope_backend.StorageView}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view self p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view self p).entry q = ok (r, rest)) :
    scope_backend.StorageView.decode_view self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.eq_body] at h
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i1621744803.LeapRefinement.Host.Twin.Bodies.L004_7]
    at h
  unfold scope_backend.StorageView.decode_view scope_backend.PackedNode.decode_view
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  cases kind <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
        self pb = ok a :=
      scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1

/-- A returning twin run of `StorageView::view_node` is the source's view of the node: the view's own packed read,
decoded against the same store. -/
theorem scope_backend.StorageView.view_node_src {own : Option InputId} {self : scope_backend.StorageView}
    {e : U32} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.storage.packed) (hwe : ArenaWF self.storage.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node self e).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node self e).entry q = ok (r, rest)) :
    scope_backend.StorageView.view_node self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node.eq_body] at h
  unfold scope_backend.StorageView.view_node
  obtain ⟨pn, mid, hp, h⟩ := body_bind_ok h
  have hp' : scope_backend.StorageView.packed_ref self e = ok pn :=
    scope_backend.StorageView.packed_ref_src hw hq hp
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hp', bind_ok]
  exact scope_backend.StorageView.decode_view_src hwe hq1 h

/-- A returning twin run of `TermHints::insert` is the source's insert: a fresh tag is recorded in the heads interner
and chained from the previous one, and an existing tag is remapped. No flat-base premises are needed
because `PairU32U32` decodes to `.fail .panic`. -/
theorem scope_backend.TermHints.insert_src {self : scope_backend.TermHints} {tag id : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : scope_backend.TermHints}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert self tag id).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert self tag id).entry q = ok (r, rest)) :
    scope_backend.TermHints.insert self tag id = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.insert.eq_body] at h
  unfold scope_backend.TermHints.insert
  obtain ⟨mi, hmi, h⟩ := body_bind_lift_ok h
  rw [hmi, bind_ok]
  obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
  have ho' := Leap.Host.Transfer.verified_interner.Interner.get_U32_src
    (self := self.heads) (key := tag) hq ho
  obtain ⟨p0, hp0⟩ := body_prefix _ _ ho
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hp0 ▸ hq)
  rw [ho', bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    obtain ⟨hd, mid2, hi1, h⟩ := body_bind_ok h
    have hi1' := Leap.Host.Transfer.verified_interner.Interner.insert_U32_src
      (self := self.heads) (key := tag) (value := id) hq1 hi1
    rw [hi1', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨pv, mid2, hp, h⟩ := body_bind_ok h
    have hp' := Leap.Host.Transfer.verified_interner.Interner.insert_U32_src
      (self := self.previous) (key := id) (value := val) hq1 hp
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hp
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp1 ▸ hq1)
    rw [hp', bind_ok]
    obtain ⟨hd, mid3, hi2, h⟩ := body_bind_ok h
    have hi2' := Leap.Host.Transfer.verified_interner.Interner.insert_U32_src
      (self := self.heads) (key := tag) (value := id) hq2 hi2
    rw [hi2', bind_ok]
    exact (body_lift_ok h).1

/-- Transfer the packed-node fingerprint and the arena reads used by its payload. -/
theorem scope_backend.Storage.fingerprint_packed_src {self : scope_backend.Storage} {id : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U64}
    (hpacked : ArenaWF self.packed) (hextra : ArenaWF self.extra) (hlevels : ArenaWF self.level_args)
    (hnats : ArenaWF self.nats) (hstrs : ArenaWF self.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed self id).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed self id).entry q = ok (r, rest)) :
    scope_backend.Storage.fingerprint_packed self id = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.fingerprint_packed.eq_body] at h
  unfold Kernel.scope_backend.Storage.fingerprint_packed
  obtain ⟨index, indexEq, h⟩ := body_bind_lift_ok h
  obtain ⟨node, afterNode, nodeRun, h⟩ := body_bind_ok h
  have nodeEq : scope_backend.Storage.packed_uncached self index = ok node :=
    packed_uncached_wf hpacked hq nodeRun
  obtain ⟨_, nodePrefix⟩ := body_prefix _ _ nodeRun
  have legalNode := allReplies_suffix (nodePrefix ▸ hq)
  rw [indexEq, bind_ok, nodeEq, bind_ok]
  generalize kindEq : node.kind = kind at h ⊢
  cases kind with
  | Bound | Free | «Sort» | App | Lam | Pi => exact (body_lift_ok h).1
  | Const =>
    obtain ⟨header, headerEq, h⟩ := body_bind_lift_ok h
    obtain ⟨hash, hashEq, h⟩ := body_bind_lift_ok h
    obtain ⟨tag, tagEq, h⟩ := body_bind_lift_ok h
    change Std.bind (lift (core.convert.num.FromU64U32.from node.a)) _ = Result.ok r
    rw [headerEq, bind_ok, hashEq, bind_ok, tagEq, bind_ok]
    cases tag with
    | Empty | Single _ => exact (body_lift_ok h).1
    | Pooled offset =>
      obtain ⟨count, afterCount, countRun, h⟩ := body_bind_ok h
      have countEq : scope_backend.Storage.level_args_uncached self offset = ok count :=
        level_args_uncached_wf hlevels legalNode countRun
      obtain ⟨_, countPrefix⟩ := body_prefix _ _ countRun
      have legalCount := allReplies_suffix (countPrefix ▸ legalNode)
      obtain ⟨length, lengthEq, h⟩ := body_bind_lift_ok h
      change Std.bind (scope_backend.Storage.level_args_uncached self offset) _ = Result.ok r
      rw [countEq, bind_ok, lengthEq, bind_ok]
      exact scope_backend.Storage.fingerprint_packed_loop0_src hlevels legalCount h
  | Let | Proj =>
    obtain ⟨offset, offsetEq, h⟩ := body_bind_lift_ok h
    obtain ⟨pair, _, pairRun, h⟩ := body_bind_ok h
    have pairEq : scope_backend.Storage.extra_uncached self offset = ok pair :=
      extra_uncached_wf hextra legalNode pairRun
    change Std.bind (lift (UScalar.cast .Usize node.b)) _ = Result.ok r
    rw [offsetEq, bind_ok, pairEq, bind_ok]
    exact (body_lift_ok h).1
  | Nat =>
    obtain ⟨offset, offsetEq, h⟩ := body_bind_lift_ok h
    obtain ⟨data, _, dataRun, h⟩ := body_bind_ok h
    have dataEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord self.nats offset = ok data :=
      arena_index_transfer .ArcBigUint hnats.base legalNode dataRun
    change Std.bind (lift (UScalar.cast .Usize node.a)) _ = Result.ok r
    rw [offsetEq, bind_ok, dataEq, bind_ok]
    exact (body_lift_ok h).1
  | Str =>
    obtain ⟨offset, offsetEq, h⟩ := body_bind_lift_ok h
    obtain ⟨data, _, dataRun, h⟩ := body_bind_ok h
    have dataEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord self.strs offset = ok data :=
      arena_index_transfer .ArcString hstrs.base legalNode dataRun
    change Std.bind (lift (UScalar.cast .Usize node.a)) _ = Result.ok r
    rw [offsetEq, bind_ok, dataEq, bind_ok]
    exact (body_lift_ok h).1

/-- Replay the cached free-variable lookup and any resulting storage writeback. -/
theorem scope_backend.Storage.free_variable_src {own : Option InputId} {self : scope_backend.Storage}
    {var : U32} {q rest : Cursor pureSignature} {r : Option U32 × scope_backend.Storage}
    (hw : ArenaWF self.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_variable self var).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_variable self var).entry q = ok (r, rest)) :
    scope_backend.Storage.free_variable self var = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_variable.eq_body] at h
  unfold scope_backend.Storage.free_variable
  obtain ⟨cached, cachedEq, cachedRun⟩ := body_bind_lift_ok h
  rw [cachedEq, bind_ok]
  obtain ⟨selected, _, checked, finish⟩ := body_bind_ok cachedRun
  cases cached with
  | none =>
    have chosen : Sum.inl () = selected := Result.ok_injective (body_lift_ok checked).1
    rw [← chosen] at finish
    simp only [bind_ok]
    exact (body_lift_ok finish).1
  | some index =>
    obtain ⟨offset, offsetEq, offsetRun⟩ := body_bind_lift_ok checked
    obtain ⟨node, _, nodeRun, checkRun⟩ := body_bind_ok offsetRun
    have nodeEq : scope_backend.Storage.try_packed_uncached self offset = ok node :=
      scope_backend.Storage.try_packed_uncached_src hw.base hq nodeRun
    dsimp only
    rw [offsetEq, bind_ok, nodeEq, bind_ok]
    have checkEq := (body_lift_ok checkRun).1
    rw [checkEq, bind_ok]
    exact (body_lift_ok finish).1

set_option hygiene false in
local macro "packed_lift " value:ident : tactic => `(tactic| (
  obtain ⟨$value, lifted, select⟩ := body_bind_lift_ok select
  rw [lifted, bind_ok]
))

set_option hygiene false in
local macro "packed_read " value:ident kind:term:max wf:term:max : tactic => `(tactic| (
  obtain ⟨$value, mid, read, select⟩ := body_bind_ok select
  have source := arena_index_transfer $kind ($wf).base legal read
  erw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
))

private def SamePackedCase (kind : scope_backend.PackedKind) : Prop :=
  ∀ {s : scope_backend.Storage}
    {p : scope_backend.PackedNode} {other : expr_ast.Node}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool},
    p.kind = kind →
    ArenaWF s.extra → ArenaWF s.level_args →
    ArenaWF s.nats → ArenaWF s.strs →
    AllReplies (LegalReply pureClosures own) q →
    ((Twin.Body.Kernel.scope_backend.Storage.same_packed s p other).eval
      (Twin.Body.Kernel.scope_backend.Storage.same_packed s p other).entry q = ok (out, rest)) →
    s.same_packed p other = ok out

set_option hygiene false in
local macro "same_packed_case" : tactic => `(tactic| (
  intro s p other own q rest out kindIs hextra hlevels hnats hstrs legal run
  rw [Twin.Body.Kernel.scope_backend.Storage.same_packed.eq_body] at run
  rw [Kernel.scope_backend.Storage.same_packed.eq_def]
  obtain ⟨selected, middle, select, finish⟩ := body_bind_ok run
  refine (congrArg (fun x => Std.bind x _) (show _ = ok selected from ?_)).trans ?_
  swap
  · rw [bind_ok]
    exact (body_lift_ok finish).1
  rw [kindIs] at select ⊢
  cases other <;> dsimp only at select ⊢
  all_goals try exact (body_lift_ok select).1
))

private theorem same_packed_bound : SamePackedCase .Bound := by
  same_packed_case

private theorem same_packed_free : SamePackedCase .Free := by
  same_packed_case

private theorem same_packed_sort : SamePackedCase .«Sort» := by
  same_packed_case

private theorem same_packed_const : SamePackedCase .Const := by
  same_packed_case
  case Const nm levels =>
    by_cases different : (p.a != nm) = true
    · rw [ite_eq_left different]
      exact (body_lift_ok ((body_dite_pos different).symm.trans select)).1
    rw [ite_eq_right different]
    replace select := (body_dite_neg different).symm.trans select
    packed_lift args
    packed_lift tag
    cases tag with
    | Empty | Single _ => exact (body_lift_ok select).1
    | Pooled offset =>
      dsimp only at select ⊢
      obtain ⟨count, mid, read, select⟩ := body_bind_ok select
      have source := level_args_uncached_wf hlevels legal read
      erw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      packed_lift len
      by_cases wrongLen : (len != args.len) = true
      · rw [ite_eq_left wrongLen]
        exact (body_lift_ok ((body_dite_pos wrongLen).symm.trans select)).1
      rw [ite_eq_right wrongLen]
      replace select := (body_dite_neg wrongLen).symm.trans select
      obtain ⟨sameArgs, midArgs, compare, select⟩ := body_bind_ok select
      rw [scope_backend.Storage.same_packed_loop_src hlevels legal compare, bind_ok]
      exact (body_lift_ok select).1

private theorem same_packed_app : SamePackedCase .App := by
  same_packed_case

private theorem same_packed_lam : SamePackedCase .Lam := by
  same_packed_case

private theorem same_packed_pi : SamePackedCase .Pi := by
  same_packed_case

private theorem same_packed_let : SamePackedCase .Let := by
  same_packed_case
  case Let ty val body =>
    by_cases sameType : p.a = ty
    · rw [ite_eq_left sameType]
      replace select := (body_dite_pos sameType).symm.trans select
      packed_lift offset
      obtain ⟨parts, mid, read, select⟩ := body_bind_ok select
      have source := extra_uncached_wf hextra legal read
      erw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      exact (body_lift_ok select).1
    · rw [ite_eq_right sameType]
      exact (body_lift_ok ((body_dite_neg sameType).symm.trans select)).1

private theorem same_packed_proj : SamePackedCase .Proj := by
  same_packed_case
  case Proj nm index subject =>
    by_cases sameSubject : p.a = subject
    · rw [ite_eq_left sameSubject]
      replace select := (body_dite_pos sameSubject).symm.trans select
      packed_lift offset
      obtain ⟨parts, mid, read, select⟩ := body_bind_ok select
      have source := extra_uncached_wf hextra legal read
      erw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      exact (body_lift_ok select).1
    · rw [ite_eq_right sameSubject]
      exact (body_lift_ok ((body_dite_neg sameSubject).symm.trans select)).1

private theorem same_packed_nat : SamePackedCase .Nat := by
  same_packed_case
  case Nat value =>
    packed_lift offset
    packed_read literal .ArcBigUint hnats
    exact (body_lift_ok select).1

private theorem same_packed_str : SamePackedCase .Str := by
  same_packed_case
  case Str value =>
    packed_lift offset
    packed_read literal .ArcString hstrs
    exact (body_lift_ok select).1

/-- The packed-node comparison reads the source payloads for matching node kinds. -/
theorem scope_backend.Storage.same_packed_src {s : scope_backend.Storage}
    {p : scope_backend.PackedNode} {other : expr_ast.Node}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (hextra : ArenaWF s.extra) (hlevels : ArenaWF s.level_args)
    (hnats : ArenaWF s.nats) (hstrs : ArenaWF s.strs)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.same_packed s p other).eval
      (Twin.Body.Kernel.scope_backend.Storage.same_packed s p other).entry q = ok (out, rest)) :
    s.same_packed p other = ok out := by
  cases kindIs : p.kind with
  | Bound => exact same_packed_bound kindIs hextra hlevels hnats hstrs legal run
  | Free => exact same_packed_free kindIs hextra hlevels hnats hstrs legal run
  | «Sort» => exact same_packed_sort kindIs hextra hlevels hnats hstrs legal run
  | Const => exact same_packed_const kindIs hextra hlevels hnats hstrs legal run
  | App => exact same_packed_app kindIs hextra hlevels hnats hstrs legal run
  | Lam => exact same_packed_lam kindIs hextra hlevels hnats hstrs legal run
  | Pi => exact same_packed_pi kindIs hextra hlevels hnats hstrs legal run
  | Let => exact same_packed_let kindIs hextra hlevels hnats hstrs legal run
  | Proj => exact same_packed_proj kindIs hextra hlevels hnats hstrs legal run
  | Nat => exact same_packed_nat kindIs hextra hlevels hnats hstrs legal run
  | Str => exact same_packed_str kindIs hextra hlevels hnats hstrs legal run

/-- A hint matches when the source's packed cell and payload agree and satisfy the leaf check. -/
theorem scope_backend.Storage.matches_hint_src {s : scope_backend.Storage}
    {id : U32} {node : expr_ast.Node} {leaf : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (hpacked : ArenaWF s.packed) (hextra : ArenaWF s.extra) (hlevels : ArenaWF s.level_args)
    (hnats : ArenaWF s.nats) (hstrs : ArenaWF s.strs)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.matches_hint s id node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.matches_hint s id node leaf).entry q = ok (out, rest)) :
    s.matches_hint id node leaf = ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.matches_hint.eq_body] at run
  rw [Kernel.scope_backend.Storage.matches_hint.eq_def]
  obtain ⟨offset, castRun, run⟩ := body_bind_lift_ok run
  rw [castRun, bind_ok]
  obtain ⟨cell, mid, read, run⟩ := body_bind_ok run
  have cellEq : scope_backend.Storage.try_packed_uncached s offset = ok cell :=
    scope_backend.Storage.try_packed_uncached_src hpacked.base legal read
  rw [cellEq, bind_ok]
  cases cell with
  | none => exact (body_lift_ok run).1
  | some p =>
    dsimp only at run ⊢
    obtain ⟨_, before⟩ := body_prefix _ _ read
    obtain ⟨_, _, compare, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.same_packed_src hextra hlevels hnats hstrs
      (allReplies_suffix (before ▸ legal)) compare, bind_ok]
    exact (body_lift_ok run).1

/-- Replay the candidate scan over the packed hint index, using the same fingerprint and payload reads. -/
theorem scope_backend.Storage.find_hinted_loop0_loop0_src
    {iter : core.iter.adapters.map.Map
      (core.iter.adapters.take_while.TakeWhile (core.slice.iter.ChunksExact U32)
        hint_index.HintIndex.candidates.closure_3)
      hint_index.HintIndex.candidates.closure_4}
    {s : scope_backend.Storage} {hash : U64} {node : expr_ast.Node}
    {leaf : Bool} {own : Option InputId} {q rest : Cursor pureSignature} {out : Unit ⊕ U32}
    (hpacked : ArenaWF s.packed) (hextra : ArenaWF s.extra) (hlevels : ArenaWF s.level_args)
    (hnats : ArenaWF s.nats) (hstrs : ArenaWF s.strs)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0_loop0 iter s hash node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0_loop0 iter s hash node leaf).entry q =
        ok (out, rest)) :
    scope_backend.Storage.find_hinted_loop0_loop0 iter s hash node leaf = ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : _ × scope_backend.Storage × U64 × expr_ast.Node × Bool)
      (cursor : Cursor pureSignature) (result : Unit ⊕ U32) (_ : Cursor pureSignature) :=
    p.2.1 = s →
    AllReplies (LegalReply pureClosures own) cursor →
    scope_backend.Storage.find_hinted_loop0_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok result
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, hash, node, leaf) q out rest run rfl legal
  intro _ ⟨loop, store, hash, node, leaf⟩ callCore ih cursor result tail step sameStore legal
  dsimp only at sameStore
  subst store
  dsimp only at step ⊢
  rw [Kernel.scope_backend.Storage.find_hinted_loop0_loop0.eq_def]
  obtain ⟨⟨candidate, next⟩, nextEq, step⟩ := bind_lift_ok step
  rw [nextEq, bind_ok]
  cases candidate with
  | none => exact (MBody.evalWith_lift_ok step).1
  | some id =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at step ⊢
    obtain ⟨offset, castEq, step⟩ := bind_lift_ok step
    rw [castEq, bind_ok]
    obtain ⟨len, lenEq, step⟩ := bind_lift_ok step
    rw [lenEq, bind_ok]
    by_cases hge : offset ≥ len
    · rw [ite_eq_left hge]
      replace step := (evalWith_dite_pos hge).symm.trans step
      exact ih () (next, s, hash, node, leaf) _ _ _ (MBody.evalWith_call_ok step) rfl legal
    rw [ite_eq_right hge]
    replace step := (evalWith_dite_neg hge).symm.trans step
    obtain ⟨fingerprint, mid, read, step⟩ := bind_body_ok step
    rw [scope_backend.Storage.fingerprint_packed_src hpacked hextra hlevels hnats hstrs legal read, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    by_cases sameHash : fingerprint = hash
    · rw [ite_eq_left sameHash]
      replace step := (evalWith_dite_pos sameHash).symm.trans step
      obtain ⟨matchesNode, mid, read, step⟩ := bind_body_ok step
      rw [scope_backend.Storage.matches_hint_src hpacked hextra hlevels hnats hstrs legal read, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      by_cases sameNode : matchesNode = true
      · rw [ite_eq_left sameNode]
        exact (MBody.evalWith_lift_ok ((evalWith_dite_pos sameNode).symm.trans step)).1
      rw [ite_eq_right sameNode]
      replace step := (evalWith_dite_neg sameNode).symm.trans step
      exact ih () (next, s, hash, node, leaf) _ _ _ (MBody.evalWith_call_ok step) rfl legal
    rw [ite_eq_right sameHash]
    replace step := (evalWith_dite_neg sameHash).symm.trans step
    exact ih () (next, s, hash, node, leaf) _ _ _ (MBody.evalWith_call_ok step) rfl legal

derive_transfer_source Leap.Host.Transfer.ScopeBackendInline.mask_read_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1430974719.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

-- Follow the generated inline body and apply the agreement of each arena read.
open Lean Meta Elab Tactic in
set_option hygiene false in
local elab "inline_agreement" : tactic => do
  let rec prove : Nat → TacticM Unit
    | 0 => throwError "inline body recursion limit"
    | fuel + 1 => withMainContext do
      let goal ← getMainGoal
      let type := (← whnfR (← goal.getType)).consumeMData.headBeta
      unless type.isAppOfArity ``PrefixAgreement 5 do
        throwError "expected inline agreement, got {type.getAppFn} with {type.getAppNumArgs} arguments"
      let core := type.getAppArgs.back!.consumeMData.headBeta
      unless core.isAppOfArity ``Body.eval 4 do
        throwError "expected inline body evaluation, got {core.getAppFn}"
      let body := core.getArg! 2 |>.consumeMData |>.headBeta
      let head := body.getAppFn.constName?.getD .anonymous
      if head == ``Body.lift then
        evalTactic (← `(tactic| exact PrefixAgreement.lift))
      else if head == `Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow then
        evalTactic (← `(tactic| exact scope_backend.Storage.free_slow_flat_src.agreement freeWF.base))
      else if head == `Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_uncached then
        evalTactic (← `(tactic| exact scope_backend.Storage.packed_uncached_src.agreement packedWF.base))
      else if head == `Leap.Host.Twin.Body.Kernel.scope_backend.Storage.wide_masks_uncached then
        evalTactic (← `(tactic| exact scope_backend.Storage.wide_masks_uncached_src.agreement maskWF.base))
      else if (`Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094).isPrefixOf head then
        evalTactic (← `(tactic| exact verified_arena.Arena.index_packed_L000_9_encode_src.agreement packedWF.base))
      else if (`Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1430974719).isPrefixOf head then
        evalTactic (← `(tactic| exact ScopeBackendInline.mask_read_src.agreement maskWF.base))
      else if head == `Leap.Host.Twin.Body.Kernel.scope_backend.Storage.push_binary_inline then
        let binary := mkIdent `binaryInlineAgreement
        evalTactic (← `(tactic| apply $binary <;> assumption))
      else if head == ``Body.bind then
        evalTactic (← `(tactic| apply PrefixAgreement.bind))
        let [first, next] ← getGoals | throwError "expected two inline bind goals"
        setGoals [first]
        prove fuel
        let (locals, next) ← next.introN 4
        let next ← next.clear locals[3]!
        let next ← next.clear locals[2]!
        let next ← next.clear locals[1]!
        setGoals [next]
        prove fuel
      else if head == ``dite then
        evalTactic (← `(tactic| apply PrefixAgreement.dite))
        for branch in ← getGoals do
          let (_, branch) ← branch.intro1P
          setGoals [branch]
          prove fuel
      else
        let reduced ← whnfCore body
        if reduced != body then
          let entry := mkApp2 (mkConst ``Body.entry) core.getAppArgs[0]! core.getAppArgs[1]!
          let core := mkAppN core.getAppFn (core.getAppArgs.set! 2 reduced |>.set! 3 (mkApp entry reduced))
          let type := mkAppN type.getAppFn (type.getAppArgs.set! (type.getAppNumArgs - 1) core)
          setGoals [← goal.change type (checkDefEq := false)]
          prove fuel
        else
          let discrAt ←
            if isCasesOnRecursor (← getEnv) head then
              let .inductInfo family ← getConstInfo head.getPrefix
                | throwError "expected inline case family"
              pure (family.numParams + family.numIndices + 1)
            else if let .recInfo family ← getConstInfo head then
              pure (family.numParams + family.numMotives + family.numMinors + family.numIndices)
            else throwError "unexpected inline operation {head}"
          let discr := body.getArg! discrAt
          let .fvar id := discr
            | throwError "expected an inline variable to split: {discr}"
          for branch in ← goal.cases id do
            setGoals [branch.mvarId]
            prove fuel
  prove 180

private theorem binaryInlineAgreement
    {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool} {a b : U32}
    {o : Option InputId}
    (packedWF : ArenaWF s.packed) (maskWF : ArenaWF s.wide_masks) (freeWF : ArenaWF s.free_bounds) :
    PureReplyAgreement o ((Twin.Body.Kernel.scope_backend.Storage.push_binary_inline s kind binder a b).eval
      (Twin.Body.Kernel.scope_backend.Storage.push_binary_inline s kind binder a b).entry) := by
  unfold PureReplyAgreement
  rw [Twin.Body.Kernel.scope_backend.Storage.push_binary_inline.eq_body]
  inline_agreement

/-- Replay the packed-node, mask and free-bound reads while assembling an inline binary node. -/
theorem scope_backend.Storage.push_binary_inline_src
    {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool} {a b : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option (Option U32) × scope_backend.Storage}
    (packedWF : ArenaWF s.packed) (maskWF : ArenaWF s.wide_masks)
    (freeWF : ArenaWF s.free_bounds)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.push_binary_inline s kind binder a b).eval
      (Twin.Body.Kernel.scope_backend.Storage.push_binary_inline s kind binder a b).entry q = Result.ok (out, rest)) :
    s.push_binary_inline kind binder a b = Result.ok out := by
  exact PrefixAgreement.source_eq
    (Twin.Body.Kernel.scope_backend.Storage.push_binary_inline.recovers s kind binder a b)
    (binaryInlineAgreement packedWF maskWF freeWF) run legal

/-- Replay the optional inline construction of a node and its storage writeback. -/
theorem scope_backend.Storage.try_push_inline_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option (Option U32) × scope_backend.Storage}
    (packedWF : ArenaWF s.packed) (maskWF : ArenaWF s.wide_masks)
    (freeWF : ArenaWF s.free_bounds)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.try_push_inline s node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.try_push_inline s node leaf).entry q = Result.ok (out, rest)) :
    s.try_push_inline node leaf = Result.ok out := by
  apply PrefixAgreement.source_eq
    (Twin.Body.Kernel.scope_backend.Storage.try_push_inline.recovers s node leaf) ?_ run legal
  cases node <;> rw [Twin.Body.Kernel.scope_backend.Storage.try_push_inline.eq_body] <;> inline_agreement

/-- A returning pure run of `TermHints::pop` gives the source equation. No flat-base premises are
needed because `PairU32U32` decodes to `.fail .panic`. -/
theorem scope_backend.TermHints.pop_src {hints : scope_backend.TermHints} {tag id : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : Bool × scope_backend.TermHints}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.pop hints tag id).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.pop hints tag id).entry q =
        ok (out, rest)) :
    scope_backend.TermHints.pop hints tag id = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.TermHints.pop.eq_body] at h
  unfold scope_backend.TermHints.pop
  obtain ⟨_, _, headRead, h⟩ := body_bind_ok h
  rw [verified_interner.Interner.get_U32_src (self := hints.heads) (key := tag)
    hq headRead, bind_ok]
  obtain ⟨same, compare, h⟩ := body_bind_lift_ok h
  rw [compare, bind_ok]
  by_cases different : same = true
  · rw [ite_eq_left different]
    exact (body_lift_ok ((body_dite_pos different).symm.trans h)).1
  rw [ite_eq_right different]
  replace h := (body_dite_neg different).symm.trans h
  obtain ⟨_, before⟩ := body_prefix _ _ headRead
  replace hq := allReplies_suffix (before ▸ hq)
  obtain ⟨older, _, olderRead, h⟩ := body_bind_ok h
  rw [verified_interner.Interner.get_U32_src (self := hints.previous) (key := id)
    hq olderRead, bind_ok]
  obtain ⟨_, before⟩ := body_prefix _ _ olderRead
  replace hq := allReplies_suffix (before ▸ hq)
  cases older with
  | none =>
    dsimp only
    obtain ⟨⟨_, _⟩, _, removed, h⟩ := body_bind_ok h
    have source := verified_interner.Interner.remove_exact.i1859673287_src
      (self := hints.heads) (key := tag) hq removed
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact (body_lift_ok h).1
  | some older =>
    dsimp only
    obtain ⟨_, _, insert, h⟩ := body_bind_ok h
    erw [verified_interner.Interner.insert_U32_src (self := hints.heads)
      (key := tag) (value := older) hq insert, bind_ok]
    obtain ⟨_, before⟩ := body_prefix _ _ insert
    replace hq := allReplies_suffix (before ▸ hq)
    obtain ⟨⟨_, _⟩, _, removed, h⟩ := body_bind_ok h
    have source := verified_interner.Interner.remove_exact.i1859673287_src
      (self := hints.previous) (key := id) hq removed
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact (body_lift_ok h).1

/-- Replay the newest-first hint removals in `rewind_loop`. -/
theorem scope_backend.Storage.rewind_loop_src
    {s : scope_backend.Storage} {sc : scope_backend.StorageCheckpoint} {keep id : Usize}
    {out : Sum scope_backend.Storage scope_backend.Storage}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hpacked : ArenaWF s.packed) (hextra : ArenaWF s.extra) (hlevels : ArenaWF s.level_args)
    (hnats : ArenaWF s.nats) (hstrs : ArenaWF s.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.rewind_loop s sc keep id).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.rewind_loop s sc keep id).entry q =
        ok (out, rest)) :
    scope_backend.Storage.rewind_loop s sc keep id = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.rewind_loop.eq_body] at h
  let spec (_ : Unit)
      (p : scope_backend.Storage × scope_backend.StorageCheckpoint × Usize × Usize)
      (q : Cursor pureSignature) (out : Sum scope_backend.Storage scope_backend.Storage)
      (_ : Cursor pureSignature) : Prop :=
    let (s, sc, keep, id) := p
    ArenaWF s.packed → ArenaWF s.extra → ArenaWF s.level_args → ArenaWF s.nats →
      ArenaWF s.strs →
      AllReplies (LegalReply pureClosures own) q →
      s.rewind_loop sc keep id = ok out
  refine Body.mutual_spec (σ := pureSignature) (I := Unit)
    (In := fun _ => scope_backend.Storage × scope_backend.StorageCheckpoint × Usize × Usize)
    (Out := fun _ => Sum scope_backend.Storage scope_backend.Storage)
    (spec := spec) _ ?_ () (s, sc, keep, id) q out rest h
    hpacked hextra hlevels hnats hstrs hq
  intro _ ⟨s, sc, keep, id⟩ cc ih q out rest run
    hpacked hextra hlevels hnats hstrs hq
  rw [scope_backend.Storage.rewind_loop.eq_def]
  by_cases removing : id > sc.packed
  · rw [ite_eq_left removing]
    replace run := (evalWith_dite_pos removing).symm.trans run
    obtain ⟨next, sub, run⟩ := bind_lift_ok run
    rw [sub, bind_ok]
    obtain ⟨index, castIndex, run⟩ := bind_lift_ok run
    rw [castIndex, bind_ok]
    obtain ⟨_, _, fingerprint, run⟩ := bind_body_ok run
    rw [scope_backend.Storage.fingerprint_packed_src hpacked hextra hlevels hnats hstrs hq
      fingerprint, bind_ok]
    obtain ⟨_, before⟩ := body_prefix _ _ fingerprint
    replace hq := allReplies_suffix (before ▸ hq)
    obtain ⟨_, castTag, run⟩ := bind_lift_ok run
    rw [castTag, bind_ok]
    obtain ⟨index', castAgain, run⟩ := bind_lift_ok run
    have sameIndex : index' = index := Result.ok_injective (castAgain.symm.trans castIndex)
    subst index'
    obtain ⟨⟨good, hints'⟩, _, pop, run⟩ := bind_body_ok run
    have popped := scope_backend.TermHints.pop_src hq pop
    simp only [popped, bind_ok, Aeneas.Std.uncurry_apply_pair]
    by_cases removed : good = true
    · rw [ite_eq_left removed]
      replace run := (evalWith_dite_pos removed).symm.trans run
      obtain ⟨_, before⟩ := body_prefix _ _ pop
      exact ih () ({ s with hints := hints' }, sc, keep, next) _ _ _ (MBody.evalWith_call_ok run)
        hpacked hextra hlevels hnats hstrs (allReplies_suffix (before ▸ hq))
    · rw [ite_eq_right removed]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg removed).symm.trans run)).1
  · rw [ite_eq_right removing]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg removing).symm.trans run)).1

/-- A returning pure run of `Storage::find_hinted_loop0` gives the source equation. -/
theorem scope_backend.Storage.find_hinted_loop0_src
    {next : Option U32} {s : scope_backend.Storage} {hash : U64} {includeBase leaf : Bool}
    {node : expr_ast.Node} {own : Option InputId} {q rest : Cursor pureSignature}
    {out : Option U32}
    (hpacked : ArenaWF s.packed) (hextra : ArenaWF s.extra) (hlevels : ArenaWF s.level_args)
    (hnats : ArenaWF s.nats) (hstrs : ArenaWF s.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0
        next s hash includeBase node leaf).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0
        next s hash includeBase node leaf).entry q = ok (out, rest)) :
    scope_backend.Storage.find_hinted_loop0 next s hash includeBase node leaf = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0.eq_body] at h
  let spec : (i : Unit) →
      (Option U32 × scope_backend.Storage × U64 × Bool × expr_ast.Node × Bool) →
      Cursor pureSignature → Option U32 → Cursor pureSignature → Prop :=
    fun _ p q out _ =>
      ArenaWF p.2.1.packed → ArenaWF p.2.1.extra → ArenaWF p.2.1.level_args →
        ArenaWF p.2.1.nats → ArenaWF p.2.1.strs →
        AllReplies (LegalReply pureClosures own) q →
        scope_backend.Storage.find_hinted_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2 = ok out
  refine Body.mutual_spec (σ := pureSignature) (I := Unit)
    (In := fun _ => Option U32 × scope_backend.Storage × U64 × Bool × expr_ast.Node × Bool)
    (Out := fun _ => Option U32)
    (spec := spec) _ ?_ () (next, s, hash, includeBase, node, leaf) q out rest h
    hpacked hextra hlevels hnats hstrs hq
  intro _ ⟨next', s', hash', hInclude', node', leaf'⟩ callCore ih q' out' rest' run'
    hpacked' hextra' hlevels' hnats' hstrs' legal'
  dsimp only at run' ⊢
  rw [scope_backend.Storage.find_hinted_loop0.eq_def]
  cases next' with
  | none =>
    cases hInclude' with
    | false =>
      dsimp only at run' ⊢
      exact (MBody.evalWith_lift_ok run').1
    | true =>
      dsimp only at run' ⊢
      obtain ⟨entry, read, run'⟩ := bind_lift_ok run'
      rw [read, bind_ok]
      cases entry with
      | none => exact (MBody.evalWith_lift_ok run').1
      | some val =>
        dsimp only at run' ⊢
        obtain ⟨index, deref, run'⟩ := bind_lift_ok run'
        obtain ⟨iter, candidates, run'⟩ := bind_lift_ok run'
        obtain ⟨found, _, search, run'⟩ := bind_body_ok run'
        have source := scope_backend.Storage.find_hinted_loop0_loop0_src
          hpacked' hextra' hlevels' hnats' hstrs' legal' search
        simp only [↓reduceIte, deref, candidates, source, bind_ok]
        exact (MBody.evalWith_lift_ok run').1
  | some id =>
    dsimp only at run' ⊢
    obtain ⟨matched, midMatch, check, run'⟩ := bind_body_ok run'
    rw [scope_backend.Storage.matches_hint_src hpacked' hextra' hlevels'
      hnats' hstrs' legal' check, bind_ok]
    by_cases found : matched = true
    · rw [ite_eq_left found]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos found).symm.trans run')).1
    · rw [ite_eq_right found]
      replace run' := (evalWith_dite_neg found).symm.trans run'
      obtain ⟨_, preMatch⟩ := body_prefix _ _ check
      have legalMatch := allReplies_suffix (preMatch ▸ legal')
      obtain ⟨nextId, midNext, get, run'⟩ := bind_body_ok run'
      rw [verified_interner.Interner.get_U32_src legalMatch get, bind_ok]
      obtain ⟨_, preNext⟩ := body_prefix _ _ get
      exact ih () (nextId, s', hash', hInclude', node', leaf') _ _ _
        (MBody.evalWith_call_ok run') hpacked' hextra' hlevels' hnats' hstrs'
        (allReplies_suffix (preNext ▸ legalMatch))

/-- A returning pure run of `Storage::find_hinted` gives the source equation. -/
theorem scope_backend.Storage.find_hinted_src
    {s : scope_backend.Storage} {hash : U64} {includeBase leaf : Bool}
    {node : expr_ast.Node} {own : Option InputId} {q rest : Cursor pureSignature}
    {out : Option U32}
    (hpacked : ArenaWF s.packed) (hextra : ArenaWF s.extra) (hlevels : ArenaWF s.level_args)
    (hnats : ArenaWF s.nats) (hstrs : ArenaWF s.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.find_hinted
        s hash includeBase node leaf).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.find_hinted
        s hash includeBase node leaf).entry q = ok (out, rest)) :
    scope_backend.Storage.find_hinted s hash includeBase node leaf = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.scope_backend.Storage.find_hinted.eq_body] at h
  rw [scope_backend.Storage.find_hinted.eq_def]
  obtain ⟨tag, cast, h⟩ := body_bind_lift_ok h
  rw [cast, bind_ok]
  obtain ⟨next, mid, get, h⟩ := body_bind_ok h
  have source :
      (if includeBase then
        verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads tag
      else
        verified_interner.Interner.get_local U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 s.hints.heads tag) = ok next := by
    by_cases hInclude : includeBase = true
    · rw [ite_eq_left hInclude]
      exact verified_interner.Interner.get_U32_src hq ((body_dite_pos hInclude).symm.trans get)
    · rw [ite_eq_right hInclude]
      exact (body_lift_ok ((body_dite_neg hInclude).symm.trans get)).1
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ get
  exact scope_backend.Storage.find_hinted_loop0_src hpacked hextra hlevels hnats hstrs
    (allReplies_suffix (pre ▸ hq)) h

end Leap.Host.Transfer
