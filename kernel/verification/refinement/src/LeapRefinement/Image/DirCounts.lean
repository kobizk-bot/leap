module

public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.TableCapacity
public import LeapRefinement.Models.Host
public import LeapRefinement.Image.WriterSource

/-!
# The directory checks of the fresh branch's stream

`EncodeDirChecks` is the statement that the fresh branch's stream passes the loader's directory
checks (`FreshWriter`'s `hchk`), for an input whose four counted arenas have lengths within `usize`.

Each loop of the fresh branch appends a fixed number of bytes per record to its section and
leaves the others: sixteen per packed node, with at most one free-name and one free-bound pair per
node (`write_packed_nodes_fresh_count`), eight per `EXTRA` pair, four per `LEVEL_ARGS` word, eight
per `WIDE_MASKS` word, twelve per `NATS`, `STRS` and level record, thirty-two per name
(`write_*_fresh_count`), and one word per hint key with the final offset at the end
(`hint_table_loop_count`). A table over `n` hashes has at least sixteen slots, a power of two, at
most half full (`table_capacity`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

def EncodeDirChecks : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode' wi si input (Slice.from [] (by simp)) (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    Leap.EndStatement.arenaLen input.t.scope.packed ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.scope.extra ≤ U32.max →
    Leap.EndStatement.arenaLen input.t.scope.level_args < 2 ^ 31 →
    Leap.EndStatement.arenaLen input.t.scope.wide_masks < 2 ^ 31 →
    Leap.EndStatement.arenaLen input.t.scope.nats ≤ U32.max →
    Leap.EndStatement.arenaLen input.t.scope.strs ≤ U32.max →
    Leap.EndStatement.arenaLen input.t.u.levels ≤ Usize.max →
    Leap.EndStatement.arenaLen input.env.names ≤ Usize.max →
    0 < Leap.EndStatement.arenaLen input.t.u.levels → 0 < Leap.EndStatement.arenaLen input.env.names →
    ∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)

variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem array3_slice_length (a : Array U32 3#usize) : (Array.to_slice a).val.length = 3 := by
  simp [Array.to_slice]

theorem array8_slice_length (a : Array U32 8#usize) : (Array.to_slice a).val.length = 8 := by
  simp [Array.to_slice]

theorem array1_slice_length (a : Array U32 1#usize) : (Array.to_slice a).val.length = 1 := by
  simp [Array.to_slice]

/-- `write_levels`' loop appends twelve bytes per level to `LEVELS`, and keeps the hash vector's
length. -/
theorem write_levels_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) out' lh'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh = Result.ok (Sum.inl (out', lh')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧ lh'.val.length = lh.val.length ∧
        (∀ j, j ≠ Kernel.flat.LEVELS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.LEVELS.val - 1)).length =
          (secView done cur (Kernel.flat.LEVELS.val - 1)).length + 12 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh out' lh' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, rfl, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y, bk⟩, hix, h⟩ := bind_eq_ok h
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, hl2, ho2, hn2⟩ := ih _ _ _ _ _ _ _ hx1 h
      obtain ⟨-, hback⟩ := vec_index_mut_spec hix
      refine ⟨d2, c2, hx2, by rw [hl2, hback, List.length_set], fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array3_slice_length a, hst, hen]
      omega

/-- `write_levels` of a fresh image: twelve bytes per level, and one hash per level. -/
theorem write_levels_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {v : alloc.vec.Vec U32} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_levels wi si out inp none = Result.ok (.Ok v, out')) :
    ∃ n done' cur', Kernel.verified_arena.Arena.len inp.t.u.levels = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.LEVELS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.LEVELS.val - 1)).length =
        (secView done cur (Kernel.flat.LEVELS.val - 1)).length + 12 * n.val ∧
      v.val.length = n.val := by
  unfold Kernel.snapshot.encode.write_levels at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  obtain ⟨lh, hlh, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with ⟨out2, lh2⟩ | ⟨r, o⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, hl1, ho1, hn1⟩ := write_levels_loop_count hs _ _ _ _ _ _ _ hx hs1
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 n rfl
    rw [hlh, WP.spec_ok] at hsp
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_, ?_⟩
    · rw [hn1]; simp
    · rw [hl1, hsp.1, List.length_replicate]
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := write_levels_loop_frame hs _ _ _ _ hs1
    cases he

/-- `write_names`' loop appends thirty-two bytes per name to `NAMES`, and keeps the hash vectors'
lengths. -/
theorem write_names_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools)
      (nh dh : alloc.vec.Vec U32) out' pool' nh' dh' (done : List (List U8)) (cur : List U8),
      WriterAt abs out done cur →
      Kernel.snapshot.encode.write_names_loop wi si iter out inp pool nh dh = Result.ok (Sum.inl (out', pool', nh', dh')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧ nh'.val.length = nh.val.length ∧ dh'.val.length = dh.val.length ∧
        (∀ j, j ≠ Kernel.flat.NAMES.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.NAMES.val - 1)).length =
          (secView done cur (Kernel.flat.NAMES.val - 1)).length + 32 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_names_loop
  intro f ih iter out pool nh dh out' pool' nh' dh' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, rfl, rfl, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨pool1, tag, pre, component⟩, -, h⟩ := bind_eq_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨display, pool2⟩, -, h⟩ := bind_eq_ok h
    iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y, bk⟩, hix, h⟩ := bind_eq_ok h
      iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y1, bk1⟩, hix1, h⟩ := bind_eq_ok h
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, hl2, hl3, ho2, hn2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hx1 h
      obtain ⟨-, hback⟩ := vec_index_mut_spec hix
      obtain ⟨-, hback1⟩ := vec_index_mut_spec hix1
      refine ⟨d2, c2, hx2, by rw [hl2, hback, List.length_set], by rw [hl3, hback1, List.length_set],
        fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array8_slice_length, hst, hen]
      omega

/-- `write_names` of a fresh image over `tn` names: thirty-two bytes per name, and one name hash
and one display hash per name. -/
theorem write_names_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize}
    {nh dh : alloc.vec.Vec U32} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_names wi si out inp none pool tn = Result.ok (.Ok (nh, dh), out', pool')) :
    ∃ done' cur', WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.NAMES.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.NAMES.val - 1)).length =
        (secView done cur (Kernel.flat.NAMES.val - 1)).length + 32 * tn.val ∧
      nh.val.length = tn.val ∧ dh.val.length = tn.val := by
  unfold Kernel.snapshot.encode.write_names at h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, hs0⟩ := bind_eq_ok hs0
  obtain ⟨v1, hv1, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with ⟨out2, pool2, nh2, dh2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, hl1, hl2, ho1, hn1⟩ := write_names_loop_count hs _ _ _ _ _ _ _ _ _ _ _ hx hs1
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hv, WP.spec_ok] at hsp
    have hsp1 := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hv1, WP.spec_ok] at hsp1
    refine ⟨d1, c1, hx1, ho1, ?_, ?_, ?_⟩
    · rw [hn1]; simp
    · rw [hl1, hsp.1, List.length_replicate]
    · rw [hl2, hsp1.1, List.length_replicate]
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := write_names_loop_frame hs _ _ _ _ _ _ hs1
    cases he

theorem hint_table_loop_count (hs : SinkFollows wi si abs) {wi1 : Kernel.core.io.write.Write W}
    {si1 : Kernel.core.io.seek.Seek W} :
    ∀ (back : Kernel.snapshot.encode.write_hints_fresh.closure_3 W → Usize) (out : Kernel.flat.writer.Writer W)
      (bl : Kernel.snapshot.encode.write_hints_fresh.closure_3 W) (buf : alloc.vec.Vec U32) (offset : U32)
      (iter : core.ops.range.Range U32) (val : U32) out' x (done : List (List U8)) (cur : List U8),
      WriterAt abs out done cur →
      Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop wi si wi1 si1 back out bl buf
        offset iter = Result.ok (.Ok val, out', x) →
      ∃ done' cur' ws, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.HINT_TABLE.val - 1 → secView done' cur' j = secView done cur j) ∧
        secView done' cur' (Kernel.flat.HINT_TABLE.val - 1) =
          secView done cur (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 (buf.val ++ ws ++ [val]) ∧
        ws.length = iter.end.val - iter.start.val := by
  partial_induct Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop
  intro f ih back out bl buf offset iter val out' x done cur hx h
  simp only at h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_u32_spec hnx
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok u =>
      simp only at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨rfl, rfl, -⟩ := hh
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      refine ⟨d1, c1, [], hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, by simp; omega⟩
      rw [hv1, ite_eq_left rfl]
      simp [alloc.vec.Vec.deref, Slice.from_val, Leap.Refinement.Models.vec_push_val hb1]
    | Err e =>
      simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some nk =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1 buf2 d1 c1, s1 = Sum.inl (out1, buf2, iter1) ∧ WriterAt abs out1 d1 c1 ∧
        (∀ j, j ≠ Kernel.flat.HINT_TABLE.val - 1 → secView d1 c1 j = secView done cur j) ∧
        secView d1 c1 (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf2.val =
          secView done cur (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf1.val) ∨
        (∃ e rest, s1 = Sum.inr (.Err e, rest)) := by
      split at hs1
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          simp only at hs1
          obtain ⟨buf2, hb2, hs1⟩ := bind_eq_ok hs1
          cases u
          obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
          simp only [alloc.vec.Vec.clear] at hb2
          cases Result.ok_injective hb2
          refine Or.inl ⟨out1, _, d1, c1, (Result.ok_injective hs1).symm, hx1,
            fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
          rw [hv1, ite_eq_left rfl]
          simp [alloc.vec.Vec.deref, Slice.from_val, leBytes32]
        | Err e =>
          simp only at hs1
          exact Or.inr ⟨_, _, (Result.ok_injective hs1).symm⟩
      · exact Or.inl ⟨out, _, done, cur, (Result.ok_injective hs1).symm, hx, fun _ _ => rfl, rfl⟩
    rcases h1 with ⟨out1, buf2, d1, c1, rfl, hx1, ho1, hv1⟩ | ⟨e, rest, rfl⟩
    · simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨offset1, -, h⟩ := bind_eq_ok h
      obtain ⟨d2, c2, ws, hx2, ho2, hv2, hl2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, offset :: ws, hx2, fun j hj => by rw [ho2 j hj, ho1 j hj], ?_, ?_⟩
      · have key := hv1
        rw [Leap.Refinement.Models.vec_push_val hb1] at key
        rw [hv2]
        calc _ = (secView d1 c1 (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf2.val) ++ leBytes32 (ws ++ [val]) := by
              simp [leBytes32_append, List.append_assoc]
          _ = _ := by rw [key]; simp [leBytes32]
      · rw [List.length_cons, hl2, hst, hen]; omega
    · simp only at h
      exact absurd (Result.ok_injective h) (by simp)

theorem u64s_view (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U64} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧
      ∀ j, secView done' cur' j = if j = id.val - 1 then secView done cur j ++ leBytes64 words.val else secView done cur j := by
  obtain ⟨hge, -, hx'⟩ := writer_u64s hs hx h
  exact ⟨_, _, hx', fun j => secView_put hge j⟩

theorem array2_slice_length (a : Array U32 2#usize) : (Array.to_slice a).val.length = 2 := by
  simp [Array.to_slice]

theorem array1_u64_slice_length (a : Array U64 1#usize) : (Array.to_slice a).val.length = 1 := by
  simp [Array.to_slice]

/-- `write_extra`'s loop appends 8 bytes per record to `EXTRA` and leaves the other sections. -/
theorem write_extra_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) out'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_extra_loop wi si iter out inp = Result.ok (Sum.inl out') →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.EXTRA.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.EXTRA.val - 1)).length =
          (secView done cur (Kernel.flat.EXTRA.val - 1)).length + 8 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_extra_loop
  intro f ih iter out out' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨pair, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := ih _ _ _ _ _ hx1 h
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array2_slice_length pair, hst, hen]
      omega

/-- `write_extra` of a fresh image: 8 bytes per record to `EXTRA`. -/
theorem write_extra_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_extra wi si out inp none = Result.ok (.Ok (), out')) :
    ∃ n done' cur', Kernel.scope_backend.Storage.extra_len inp.t.scope = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.EXTRA.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.EXTRA.val - 1)).length =
        (secView done cur (Kernel.flat.EXTRA.val - 1)).length + 8 * n.val := by
  unfold Kernel.snapshot.encode.write_extra at h
  simp only [Std.bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with out2 | ⟨r, o⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, ho1, hn1⟩ := write_extra_loop_count hs _ _ _ _ _ hx hs1
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_⟩
    rw [hn1]; simp
  · cases Result.ok_injective h
    have := write_extra_loop_frame hs _ _ _ hs1
    exact absurd rfl this

/-- `write_level_args`'s loop appends 4 bytes per record to `LEVEL_ARGS` and leaves the other sections. -/
theorem write_level_args_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) out'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_level_args_loop wi si iter out inp = Result.ok (Sum.inl out') →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.LEVEL_ARGS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.LEVEL_ARGS.val - 1)).length =
          (secView done cur (Kernel.flat.LEVEL_ARGS.val - 1)).length + 4 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_level_args_loop
  intro f ih iter out out' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨word, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := ih _ _ _ _ _ hx1 h
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array1_slice_length, hst, hen]
      omega

/-- `write_level_args` of a fresh image: 4 bytes per record to `LEVEL_ARGS`. -/
theorem write_level_args_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_level_args wi si out inp none = Result.ok (.Ok (), out')) :
    ∃ n done' cur', Kernel.scope_backend.Storage.level_args_len inp.t.scope = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.LEVEL_ARGS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.LEVEL_ARGS.val - 1)).length =
        (secView done cur (Kernel.flat.LEVEL_ARGS.val - 1)).length + 4 * n.val := by
  unfold Kernel.snapshot.encode.write_level_args at h
  simp only [Std.bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with out2 | ⟨r, o⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, ho1, hn1⟩ := write_level_args_loop_count hs _ _ _ _ _ hx hs1
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_⟩
    rw [hn1]; simp
  · cases Result.ok_injective h
    have := write_level_args_loop_frame hs _ _ _ hs1
    exact absurd rfl this

/-- `write_wide_masks`'s loop appends 8 bytes per record to `WIDE_MASKS` and leaves the other sections. -/
theorem write_wide_masks_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) out'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_wide_masks_loop wi si iter out inp = Result.ok (Sum.inl out') →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.WIDE_MASKS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.WIDE_MASKS.val - 1)).length =
          (secView done cur (Kernel.flat.WIDE_MASKS.val - 1)).length + 8 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_wide_masks_loop
  intro f ih iter out out' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨word, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨d1, c1, hx1, hv1⟩ := u64s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := ih _ _ _ _ _ hx1 h
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes64_length, array1_u64_slice_length, hst, hen]
      omega

/-- `write_wide_masks` of a fresh image: 8 bytes per record to `WIDE_MASKS`. -/
theorem write_wide_masks_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_wide_masks wi si out inp none = Result.ok (.Ok (), out')) :
    ∃ n done' cur', Kernel.scope_backend.Storage.wide_masks_len inp.t.scope = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.WIDE_MASKS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.WIDE_MASKS.val - 1)).length =
        (secView done cur (Kernel.flat.WIDE_MASKS.val - 1)).length + 8 * n.val := by
  unfold Kernel.snapshot.encode.write_wide_masks at h
  simp only [Std.bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with out2 | ⟨r, o⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, ho1, hn1⟩ := write_wide_masks_loop_count hs _ _ _ _ _ hx hs1
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_⟩
    rw [hn1]; simp
  · cases Result.ok_injective h
    have := write_wide_masks_loop_frame hs _ _ _ hs1
    exact absurd rfl this

/-- `write_nats`'s loop appends 12 bytes per record to `NATS` and leaves the other sections. -/
theorem write_nats_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) out' pool'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_nats_loop wi si iter out inp pool = Result.ok (Sum.inl (out', pool')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.NATS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.NATS.val - 1)).length =
          (secView done cur (Kernel.flat.NATS.val - 1)).length + 12 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_nats_loop
  intro f ih iter out pool out' pool' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨nat, -, h⟩ := bind_eq_ok h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨bu, -, h⟩ := bind_eq_ok h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := ih _ _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array3_slice_length rec, hst, hen]
      omega

/-- `write_nats` of a fresh image: 12 bytes per record to `NATS`. -/
theorem write_nats_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_nats wi si out inp none pool = Result.ok (.Ok (), out', pool')) :
    ∃ n done' cur', Kernel.scope_backend.Storage.nats_len inp.t.scope = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.NATS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.NATS.val - 1)).length =
        (secView done cur (Kernel.flat.NATS.val - 1)).length + 12 * n.val := by
  unfold Kernel.snapshot.encode.write_nats at h
  simp only [Std.bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with ⟨out2, pool2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, ho1, hn1⟩ := write_nats_loop_count hs _ _ _ _ _ _ _ hx hs1
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_⟩
    rw [hn1]; simp
  · cases Result.ok_injective h
    have := write_nats_loop_frame hs _ _ _ _ hs1
    exact absurd rfl this

/-- `write_strs`'s loop appends 12 bytes per record to `STRS` and leaves the other sections. -/
theorem write_strs_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) out' pool'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_strs_loop wi si iter out inp pool = Result.ok (Sum.inl (out', pool')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.STRS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.STRS.val - 1)).length =
          (secView done cur (Kernel.flat.STRS.val - 1)).length + 12 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_strs_loop
  intro f ih iter out pool out' pool' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨text, -, h⟩ := bind_eq_ok h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨s, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := ih _ _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array3_slice_length rec, hst, hen]
      omega

/-- `write_strs` of a fresh image: 12 bytes per record to `STRS`. -/
theorem write_strs_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_strs wi si out inp none pool = Result.ok (.Ok (), out', pool')) :
    ∃ n done' cur', Kernel.scope_backend.Storage.strs_len inp.t.scope = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.STRS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.STRS.val - 1)).length =
        (secView done cur (Kernel.flat.STRS.val - 1)).length + 12 * n.val := by
  unfold Kernel.snapshot.encode.write_strs at h
  simp only [Std.bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rcases s1 with ⟨out2, pool2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, hx1, ho1, hn1⟩ := write_strs_loop_count hs _ _ _ _ _ _ _ hx hs1
    refine ⟨n, d1, c1, hn, hx1, ho1, ?_⟩
    rw [hn1]; simp
  · cases Result.ok_injective h
    have := write_strs_loop_frame hs _ _ _ _ hs1
    exact absurd rfl this

theorem array4_slice_length (a : Array U32 4#usize) : (Array.to_slice a).val.length = 4 := by
  simp [Array.to_slice]

/-- `write_packed_nodes`' loop appends sixteen bytes per node to `PACKED_NODES`, and at most one
pair of words per node to each of the free-name and free-bound vectors. -/
theorem write_packed_nodes_loop1_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (fn fb : alloc.vec.Vec U32)
      out' fn' fb' (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_packed_nodes_loop1 wi si iter out inp fn fb = Result.ok (Sum.inl (out', fn', fb')) →
      ∃ done' cur' a b, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.PACKED_NODES.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.PACKED_NODES.val - 1)).length =
          (secView done cur (Kernel.flat.PACKED_NODES.val - 1)).length + 16 * (iter.end.val - iter.start.val) ∧
        fn'.val.length = fn.val.length + 2 * a ∧ fb'.val.length = fb.val.length + 2 * b ∧
        a ≤ iter.end.val - iter.start.val ∧ b ≤ iter.end.val - iter.start.val := by
  partial_induct Kernel.snapshot.encode.write_packed_nodes_loop1
  intro f ih iter out fn fb out' fn' fb' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    cases Result.ok_injective h
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, 0, 0, hx, fun _ _ => rfl, by omega, by simp, by simp, by omega, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨fn1, iter2⟩, hfn, h⟩ := bind_eq_ok h
    have hfn' : (fn1.val.length = fn.val.length ∨ fn1.val.length = fn.val.length + 2) ∧ iter2 = iter1 := by
      split at hfn
      · iterate 3 obtain ⟨_, -, hfn⟩ := bind_eq_ok hfn
        obtain ⟨v, hv, hfn⟩ := bind_eq_ok hfn
        cases Result.ok_injective hfn
        refine ⟨?_, rfl⟩
        split at hv
        · iterate 2 obtain ⟨_, -, hv⟩ := bind_eq_ok hv
          obtain ⟨s, hs, hv⟩ := bind_eq_ok hv
          simp only [lift] at hs
          cases Result.ok_injective hs
          right
          rw [Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hv]
          simp [Array.to_slice]
        · cases Result.ok_injective hv
          exact Or.inl rfl
      · cases Result.ok_injective hfn
        exact ⟨Or.inl rfl, rfl⟩
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨fb1, hfb, h⟩ := bind_eq_ok h
    have hfb' : fb1.val.length = fb.val.length ∨ fb1.val.length = fb.val.length + 2 := by
      split at hfb
      · iterate 4 obtain ⟨_, -, hfb⟩ := bind_eq_ok hfb
        obtain ⟨s, hs, hfb⟩ := bind_eq_ok hfb
        simp only [lift] at hs
        cases Result.ok_injective hs
        right
        rw [Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hfb]
        simp [Array.to_slice]
      · cases Result.ok_injective hfb
        exact Or.inl rfl
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, hloop⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective hloop
    | Ok u =>
      cases u
      obtain ⟨hfn1, hit⟩ := hfn'
      rw [hit] at hloop
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, a2, b2, hx2, ho2, hn2, hl2, hk2, ha2, hb2⟩ := ih _ _ _ _ _ _ _ _ _ hx1 hloop
      rw [hst, hen] at ha2 hb2
      have hF : ∀ j, j ≠ Kernel.flat.PACKED_NODES.val - 1 → secView d2 c2 j = secView done cur j :=
        fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj]
      have hL : (secView d2 c2 (Kernel.flat.PACKED_NODES.val - 1)).length =
          (secView done cur (Kernel.flat.PACKED_NODES.val - 1)).length + 16 * (iter.end.val - iter.start.val) := by
        rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, array4_slice_length a, hst, hen]
        omega
      refine ⟨d2, c2, a2 + (fn1.val.length - fn.val.length) / 2, b2 + (fb1.val.length - fb.val.length) / 2,
        hx2, hF, hL, ?_, ?_, ?_, ?_⟩ <;> rcases hfn1 with e1 | e1 <;> rcases hfb' with e2 | e2 <;> omega

/-- `write_packed_nodes` of a fresh image: sixteen bytes per node to `PACKED_NODES`, and at most one
free-name pair and one free-bound pair per node. -/
theorem write_packed_nodes_fresh_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {free : alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : Kernel.snapshot.encode.write_packed_nodes wi si out inp none = Result.ok (.Ok free, out')) :
    ∃ st n done' cur' a b, Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t = Result.ok st ∧
      Kernel.scope_backend.Storage.node_len st = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ Kernel.flat.PACKED_NODES.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (Kernel.flat.PACKED_NODES.val - 1)).length =
        (secView done cur (Kernel.flat.PACKED_NODES.val - 1)).length + 16 * n.val ∧
      free.1.val.length = 2 * a ∧ free.2.val.length = 2 * b ∧ a ≤ n.val ∧ b ≤ n.val := by
  unfold Kernel.snapshot.encode.write_packed_nodes at h
  simp only [Std.bind_ok] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  rcases s2 with ⟨out2, fn2, fb2⟩ | ⟨r, o⟩
  · cases Result.ok_injective h
    obtain ⟨d1, c1, a, b, hx1, ho1, hn1, hl1, hk1, ha, hb⟩ :=
      write_packed_nodes_loop1_count hs _ _ _ _ _ _ _ _ _ hx hs2
    refine ⟨st, n, d1, c1, a, b, hst, hn, hx1, ho1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hn1]; simp
    · rw [hl1]; simp [alloc.vec.Vec.new]
    · rw [hk1]; simp [alloc.vec.Vec.new]
    · simpa using ha
    · simpa using hb
  · cases Result.ok_injective h
    have := write_packed_nodes_loop1_frame hs _ _ _ _ _ hs2
    obtain ⟨e, he⟩ := this
    cases he

end Leap.Image
