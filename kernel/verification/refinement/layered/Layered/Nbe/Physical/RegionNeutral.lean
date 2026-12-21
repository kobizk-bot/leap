import Layered.Nbe.Physical.RegionClosure

/-! # Reinstalling neutral applications

The head keeps its class even when the world has grown. Its spine is
re-interned using exactly the remapped argument sequence. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {v w sp : U32}
  {h k : nbe.Head} {args : Slice nbe.V}

theorem saved_spine {r : Rd} {node : nbe.Spine} {last}
    (stored : r.s.spines.val[sp.val]? = some node)
    (endPos : nbe.Spine.«end» node = ok last)
    (range : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V) r.s.spine_args
      { start := UScalar.cast .Usize node.start, «end» := last } = ok args) :
    SpineHandles r sp args.val := by
  obtain ⟨_, bound, values⟩ := vec_index_range_spec range
  rw [spine_end_val endPos] at bound
  rw [spine_end_val endPos, cast_u32_usize_val] at values
  rw [values]
  refine ⟨node, stored, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · intro i hi
    rw [List.length_take, List.length_drop] at hi
    rw [List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]

theorem resolved_reads {R S : Rd} {xs ys : List nbe.V} {codes : List CVal}
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys)
    (source : List.Forall₂ (ReadsVal R) xs codes) : List.Forall₂ (ReadsVal S) ys codes := by
  induction copies generalizing codes with
  | nil => cases source; exact .nil
  | cons copy _ ih =>
    cases source with
    | cons read reads => exact .cons (copy.read read) (ih reads)

theorem copy_usable {R S : Rd} {xs ys : List nbe.V} {origin : LocalOrigin}
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys)
    (usable : ∀ x ∈ xs, UsableBy origin (G.handles.val x)) :
    ∀ y ∈ ys, UsableBy origin (H.handles.val y) := by
  intro y mem
  have found := List.mem_map_of_mem (f := H.handles.val) mem
  rw [CopiedVal.origins copies] at found
  obtain ⟨x, hit, eq⟩ := List.mem_map.mp found
  exact eq ▸ usable x hit

theorem neutral_alloc {original : List nbe.V} {head : CHead} {codes : List CVal}
    (before : Inv W G Δ old) (current : Inv W H Δ en)
    (slot : (EngineRd old).slotVal v = some (.Neutral h sp))
    (stored : SpineHandles (EngineRd old) sp original)
    (hd : Reads (EngineRd old) .head h head)
    (read : Reads (EngineRd old) .spine sp codes)
    (copied : CopiedHead (EngineRd old) (EngineRd en) G H h k)
    (classFits : ∀ n ls c, k = .Const n ls c → W.ClassFits n c)
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) original args.val)
    (call : nbe.Engine.neutral_apply_head en k args = ok (w, out)) :
    ValResult W Δ old en G H v iter out iter w := by
  have routed : nbe.Engine.neutral_apply_slice en k 0#u32 args = ok (w, out) := by
    rw [neutral_apply_slice_route]
    simpa only [nbe.Engine.neutral_apply_slice_inner, ↓reduceIte] using call
  obtain ⟨other, stored', vals⟩ := SpineHandles.of_reads read
  cases stored.functional stored'
  have extra := resolved_reads copies vals
  have newHead := copied.2.1 _ hd
  have zero : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero current.cache.spines0
  have zeroSpine : SpineHandles (EngineRd en) 0#u32 [] := SpineHandles.zero current.cache.spines0
  obtain ⟨origin, usable, headCh⟩ := before.neuOrigin v _ _ _ slot stored
  have compat : ∀ u ∈ [] ++ args.val,
      UsableBy (((headOrigin H (EngineRd en) k).join (LocalOrigin.joinList ([].map H.handles.val))).join
        (LocalOrigin.joinList (args.val.map H.handles.val))) (H.handles.val u) := by
    rw [List.nil_append, copied.1, CopiedVal.origins copies]
    simp only [List.map_nil, LocalOrigin.joinList, LocalOrigin.join_independent_right]
    rw [← origin]
    exact copy_usable copies usable
  obtain ⟨J, post, result, eq⟩ :=
    current.of_neutral_apply_slice newHead zero zeroSpine extra classFits (copied.2.2 headCh) compat routed
  have shape := (neutral_apply_head_spec current.clearable
    (fun f active => (current.intern f active).ready.neus) ⟨_, current.cache.spines0⟩
    newHead extra call).2.2.2.1
  refine ⟨rfl, by rw [shape], J, post, ?_, _, .neutral slot hd read, ?_⟩
  · rw [eq, origin, copied.1, CopiedVal.origins copies]
    simp only [List.map_nil, LocalOrigin.joinList, LocalOrigin.join_independent_right]
  · simpa only [List.nil_append] using result

theorem CursorOK.resolveArgs {refs : alloc.vec.Vec nbe.region.ValRef}
    {original : List nbe.V} {resolved : alloc.vec.Vec nbe.V}
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (snap : Snapshot W Δ old start G frame)
    (plan : List.Forall₂ (Planned frame.vals_mark (ValueAt xs)) original refs.val)
    (call : nbe.region.resolve_values refs (alloc.vec.Vec.deref vs) = ok resolved) :
    List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) original resolved.val :=
  resolve_copies (fun _ lt => (snap.vals _ lt).mono state.post.ext state.post.ghost)
    (fun _ _ _ src hit => state.vals.read src (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hit)) plan call

def resolveHead (vs : alloc.vec.Vec U32) (iter : Cursor) (eh : nbe.region.EvacHead) :
    Result (Cursor × nbe.Head) :=
  match eh with
  | .Const n ls c => ok (iter, .Const n ls c)
  | .Var lv ty => do
    let x ← match ty with
      | .Pre x => ok x
      | .Plan i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) vs i
    ok (iter, .Var lv x)
  | .Local lid => ok (iter, .Local lid)
  | .Let v tv => do
    let x ← match v with
      | .Pre x => ok x
      | .Plan j => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) vs j
    let y ← match tv with
      | .Pre y => ok y
      | .Plan j => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) vs j
    ok (iter, .Let x y)
  | .Proj n i recv => do
    let x ← match recv with
      | .Pre x => ok x
      | .Plan j => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) vs j
    ok (iter, .Proj n i x)
  | .Stuck fn => do
    let x ← match fn with
      | .Pre x => ok x
      | .Plan j => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) vs j
    ok (iter, .Stuck x)

theorem resolve_head {eh head}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (slot : (EngineRd old).slotVal v = some (.Neutral h sp))
    (hd : Reads (EngineRd old) .head h head)
    (plan : Head (input old frame) xs h eh)
    (call : resolveHead vs iter eh = ok (rest, k)) :
    rest = iter ∧ CopiedHead (EngineRd old) (EngineRd en) G H h k ∧
      ∀ n ls c, k = .Const n ls c → W.ClassFits n c := by
  cases plan with
  | const =>
    cases Result.ok_injective call
    refine ⟨rfl, .const _ _ _ (fun _ h => state.post.ext.lvls (snap.lists _ _ h)), ?_⟩
    exact fun n ls c eq => snap.valid.valsClass _ _ _ n ls c slot eq
  | localHead =>
    cases Result.ok_injective call
    cases hd with
    | loc stored _ =>
      obtain ⟨read, headLt, typeLt⟩ := snap.locals _ _ stored
      exact ⟨rfl, .loc stored (state.post.ext.locals _ _ read)
        ((snap.vals _ headLt).mono state.post.ext state.post.ghost)
        ((snap.vals _ typeLt).mono state.post.ext state.post.ghost),
        fun _ _ _ eq => nomatch eq⟩
  | var ref =>
    unfold resolveHead at call
    obtain ⟨_, read, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, .rigid _ (state.resolveVal snap ref read), fun _ _ _ eq => nomatch eq⟩
  | proj ref =>
    unfold resolveHead at call
    obtain ⟨_, read, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, .proj _ _ (state.resolveVal snap ref read), fun _ _ _ eq => nomatch eq⟩
  | stuck ref =>
    unfold resolveHead at call
    obtain ⟨_, read, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, .stuck (state.resolveVal snap ref read), fun _ _ _ eq => nomatch eq⟩
  | letVal refV refT =>
    unfold resolveHead at call
    obtain ⟨_, readV, call⟩ := bind_eq_ok call
    obtain ⟨_, readT, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, .letVal (state.resolveVal snap refV readV) (state.resolveVal snap refT readT),
      fun _ _ _ eq => nomatch eq⟩

end Layered.Nbe.Physical.Region
