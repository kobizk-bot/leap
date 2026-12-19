module

public import LeapRefinement.Image.DeclRecord

/-!
# The section writers of the fresh encoder

Each section writer of `encode`'s fresh branch changes only its own sections of the writer's view
(`SecFrame`), and those that extend the pool extend it (`PoolExt`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

section frames
theorem sec_PACKED_NODES_val : Kernel.flat.PACKED_NODES.val = 1 := by unfold Kernel.flat.PACKED_NODES; rfl
theorem sec_EXTRA_val : Kernel.flat.EXTRA.val = 2 := by unfold Kernel.flat.EXTRA; rfl
theorem sec_LEVEL_ARGS_val : Kernel.flat.LEVEL_ARGS.val = 3 := by unfold Kernel.flat.LEVEL_ARGS; rfl
theorem sec_WIDE_MASKS_val : Kernel.flat.WIDE_MASKS.val = 4 := by unfold Kernel.flat.WIDE_MASKS; rfl
theorem sec_NATS_val : Kernel.flat.NATS.val = 5 := by unfold Kernel.flat.NATS; rfl
theorem sec_STRS_val : Kernel.flat.STRS.val = 6 := by unfold Kernel.flat.STRS; rfl
theorem sec_LEVELS_val : Kernel.flat.LEVELS.val = 7 := by unfold Kernel.flat.LEVELS; rfl
theorem sec_NAMES_val : Kernel.flat.NAMES.val = 8 := by unfold Kernel.flat.NAMES; rfl
theorem sec_DECLS_val : Kernel.flat.DECLS.val = 9 := by unfold Kernel.flat.DECLS; rfl
theorem sec_WORDS_val : Kernel.flat.WORDS.val = 10 := by unfold Kernel.flat.WORDS; rfl
theorem sec_BYTES_val : Kernel.flat.BYTES.val = 11 := by unfold Kernel.flat.BYTES; rfl
theorem sec_HINTS_val : Kernel.flat.HINTS.val = 12 := by unfold Kernel.flat.HINTS; rfl
theorem sec_HINT_TABLE_val : Kernel.flat.HINT_TABLE.val = 13 := by unfold Kernel.flat.HINT_TABLE; rfl
theorem sec_LEVEL_TABLE_val : Kernel.flat.LEVEL_TABLE.val = 14 := by unfold Kernel.flat.LEVEL_TABLE; rfl
theorem sec_NAME_TABLE_val : Kernel.flat.NAME_TABLE.val = 15 := by unfold Kernel.flat.NAME_TABLE; rfl
theorem sec_DISPLAY_TABLE_val : Kernel.flat.DISPLAY_TABLE.val = 16 := by unfold Kernel.flat.DISPLAY_TABLE; rfl
theorem sec_DECL_INDEX_val : Kernel.flat.DECL_INDEX.val = 17 := by unfold Kernel.flat.DECL_INDEX; rfl
theorem sec_FREE_NAMES_val : Kernel.flat.FREE_NAMES.val = 18 := by unfold Kernel.flat.FREE_NAMES; rfl
theorem sec_FREE_BOUNDS_val : Kernel.flat.FREE_BOUNDS.val = 19 := by unfold Kernel.flat.FREE_BOUNDS; rfl
theorem sec_BOOTSTRAP_val : Kernel.flat.BOOTSTRAP.val = 20 := by unfold Kernel.flat.BOOTSTRAP; rfl

variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem u32s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U32} (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u32s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, ite_eq_right hj]⟩

theorem u64s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U64} (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u64s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, ite_eq_right hj]⟩

theorem SecFrame.same {S : Nat → Prop} {x y z : Kernel.flat.writer.Writer W}
    (h : SecFrame abs S x y) (h' : SecFrame abs S y z) : SecFrame abs S x z :=
  (h.trans h').mono fun _ h => h.elim id id

theorem words_ext {p p' : Kernel.snapshot.encode.Pools} {s : Slice U32} {r : U32 × U32}
    (h : Kernel.snapshot.encode.Pools.impl.words p s = Result.ok (r, p')) : PoolExt p p' := by
  obtain ⟨st, n⟩ := r
  obtain ⟨-, -, hb, hbb, hby, hw, -⟩ := pools_words h
  exact ⟨hb, hbb, by rw [hw]; exact List.prefix_append _ _, by rw [hby]⟩

theorem bytes_ext {p p' : Kernel.snapshot.encode.Pools} {s : Slice U8} {a : Std.Array U32 3#usize}
    (h : Kernel.snapshot.encode.Pools.impl.bytes p s = Result.ok (a, p')) : PoolExt p p' := by
  obtain ⟨-, -, -, -, -, -, hb, hbb, hw, hby⟩ := pools_bytes h
  exact ⟨hb, hbb, by rw [hw], by rw [hby]; exact List.prefix_append _ _⟩

/-- `write_extra`'s loop writes only `EXTRA`, and stops early only on a write error. -/
theorem write_extra_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) s,
      Kernel.snapshot.encode.write_extra_loop wi si iter out inp = Result.ok s →
      match s with
      | .inl out' => SecFrame abs (· = Kernel.flat.EXTRA.val - 1) out out'
      | .inr (r, _) => r ≠ .Ok () := by
  partial_induct Kernel.snapshot.encode.write_extra_loop
  intro f ih iter out s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact SecFrame.refl _ _
  | some i1 =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      simp
    | Ok u =>
      cases u
      have := ih _ _ _ h
      split at this
      · exact (u32s_frame hs hw).same this
      · exact this

/-- `write_extra` over a fresh image writes only `EXTRA`. -/
theorem write_extra_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W}
    (h : Kernel.snapshot.encode.write_extra wi si out inp none = Result.ok (.Ok (), out')) :
    SecFrame abs (· = Kernel.flat.EXTRA.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_extra at h
  simp only [Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_extra_loop_frame hs _ _ s1 hs1
  rcases s1 with out2 | ⟨r, o⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    exact absurd rfl this

/-- `write_level_args`'s loop writes only `LEVEL_ARGS`, and stops early only on a write error. -/
theorem write_level_args_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) s,
      Kernel.snapshot.encode.write_level_args_loop wi si iter out inp = Result.ok s →
      match s with
      | .inl out' => SecFrame abs (· = Kernel.flat.LEVEL_ARGS.val - 1) out out'
      | .inr (r, _) => r ≠ .Ok () := by
  partial_induct Kernel.snapshot.encode.write_level_args_loop
  intro f ih iter out s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact SecFrame.refl _ _
  | some i1 =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      simp
    | Ok u =>
      cases u
      have := ih _ _ _ h
      split at this
      · exact (u32s_frame hs hw).same this
      · exact this

/-- `write_level_args` over a fresh image writes only `LEVEL_ARGS`. -/
theorem write_level_args_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W}
    (h : Kernel.snapshot.encode.write_level_args wi si out inp none = Result.ok (.Ok (), out')) :
    SecFrame abs (· = Kernel.flat.LEVEL_ARGS.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_level_args at h
  simp only [Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_level_args_loop_frame hs _ _ s1 hs1
  rcases s1 with out2 | ⟨r, o⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    exact absurd rfl this

/-- `write_wide_masks`'s loop writes only `WIDE_MASKS`, and stops early only on a write error. -/
theorem write_wide_masks_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) s,
      Kernel.snapshot.encode.write_wide_masks_loop wi si iter out inp = Result.ok s →
      match s with
      | .inl out' => SecFrame abs (· = Kernel.flat.WIDE_MASKS.val - 1) out out'
      | .inr (r, _) => r ≠ .Ok () := by
  partial_induct Kernel.snapshot.encode.write_wide_masks_loop
  intro f ih iter out s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact SecFrame.refl _ _
  | some i1 =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      simp
    | Ok u =>
      cases u
      have := ih _ _ _ h
      split at this
      · exact (u64s_frame hs hw).same this
      · exact this

/-- `write_wide_masks` over a fresh image writes only `WIDE_MASKS`. -/
theorem write_wide_masks_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W}
    (h : Kernel.snapshot.encode.write_wide_masks wi si out inp none = Result.ok (.Ok (), out')) :
    SecFrame abs (· = Kernel.flat.WIDE_MASKS.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_wide_masks at h
  simp only [Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_wide_masks_loop_frame hs _ _ s1 hs1
  rcases s1 with out2 | ⟨r, o⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    exact absurd rfl this

/-- `write_nats`'s loop writes only `NATS` and extends the pool, and stops early only on a write
error. -/
theorem write_nats_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W)
      (pool : Kernel.snapshot.encode.Pools) s,
      Kernel.snapshot.encode.write_nats_loop wi si iter out inp pool = Result.ok s →
      match s with
      | .inl (out', pool') => SecFrame abs (· = Kernel.flat.NATS.val - 1) out out' ∧ PoolExt pool pool'
      | .inr (r, _, _) => r ≠ .Ok () := by
  partial_induct Kernel.snapshot.encode.write_nats_loop
  intro f ih iter out pool s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨SecFrame.refl _ _, PoolExt.refl _⟩
  | some i1 =>
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      simp
    | Ok u =>
      cases u
      have := ih _ _ _ _ h
      split at this
      · exact ⟨(u32s_frame hs hw).same this.1, (bytes_ext hb).trans this.2⟩
      · exact this

/-- `write_nats` over a fresh image writes only `NATS` and extends the pool. -/
theorem write_nats_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools}
    (h : Kernel.snapshot.encode.write_nats wi si out inp none pool = Result.ok (.Ok (), out', pool')) :
    SecFrame abs (· = Kernel.flat.NATS.val - 1) out out' ∧ PoolExt pool pool' := by
  unfold Kernel.snapshot.encode.write_nats at h
  simp only [Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_nats_loop_frame hs _ _ _ s1 hs1
  rcases s1 with ⟨out2, pool2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    exact absurd rfl this

/-- `write_strs`'s loop writes only `STRS` and extends the pool, and stops early only on a write
error. -/
theorem write_strs_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W)
      (pool : Kernel.snapshot.encode.Pools) s,
      Kernel.snapshot.encode.write_strs_loop wi si iter out inp pool = Result.ok s →
      match s with
      | .inl (out', pool') => SecFrame abs (· = Kernel.flat.STRS.val - 1) out out' ∧ PoolExt pool pool'
      | .inr (r, _, _) => r ≠ .Ok () := by
  partial_induct Kernel.snapshot.encode.write_strs_loop
  intro f ih iter out pool s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨SecFrame.refl _ _, PoolExt.refl _⟩
  | some i1 =>
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      simp
    | Ok u =>
      cases u
      have := ih _ _ _ _ h
      split at this
      · exact ⟨(u32s_frame hs hw).same this.1, (bytes_ext hb).trans this.2⟩
      · exact this

/-- `write_strs` over a fresh image writes only `STRS` and extends the pool. -/
theorem write_strs_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools}
    (h : Kernel.snapshot.encode.write_strs wi si out inp none pool = Result.ok (.Ok (), out', pool')) :
    SecFrame abs (· = Kernel.flat.STRS.val - 1) out out' ∧ PoolExt pool pool' := by
  unfold Kernel.snapshot.encode.write_strs at h
  simp only [Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_strs_loop_frame hs _ _ _ s1 hs1
  rcases s1 with ⟨out2, pool2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    exact absurd rfl this

/-- `write_levels`'s loop writes only `LEVELS`, and stops early only on a write error. -/
theorem write_levels_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh = Result.ok s →
      match s with
      | .inl (out', _) => SecFrame abs (· = Kernel.flat.LEVELS.val - 1) out out'
      | .inr (r, _) => ∃ e, r = .Err e := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact SecFrame.refl _ _
  | some i1 =>
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨e, rfl⟩
    | Ok u =>
      cases u
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      have := ih _ _ _ _ h
      split at this
      · exact (u32s_frame hs hw).same this
      · exact this

/-- `write_levels` over a fresh image writes only `LEVELS`. -/
theorem write_levels_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {lh : alloc.vec.Vec U32}
    (h : Kernel.snapshot.encode.write_levels wi si out inp none = Result.ok (.Ok lh, out')) :
    SecFrame abs (· = Kernel.flat.LEVELS.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_levels at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  obtain ⟨v, -, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_levels_loop_frame hs _ _ _ s1 hs1
  rcases s1 with ⟨out2, lh2⟩ | ⟨r, o⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := this
    cases he

/-- `write_names`'s loop writes only `NAMES` and extends the pool, and stops early only on a write
error. -/
theorem write_names_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W)
      (pool : Kernel.snapshot.encode.Pools) (nh dh : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_names_loop wi si iter out inp pool nh dh = Result.ok s →
      match s with
      | .inl (out', pool', _, _) =>
        SecFrame abs (· = Kernel.flat.NAMES.val - 1) out out' ∧ PoolExt pool pool'
      | .inr (r, _, _) => ∃ e, r = .Err e := by
  partial_induct Kernel.snapshot.encode.write_names_loop
  intro f ih iter out pool nh dh s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨SecFrame.refl _ _, PoolExt.refl _⟩
  | some i =>
    iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨pool1, tag, pre, component⟩, hm, h⟩ := bind_eq_ok h
    have hp1 : PoolExt pool pool1 := by
      split at hm
      · cases Result.ok_injective hm
        exact PoolExt.refl _
      · obtain ⟨_, -, hm⟩ := bind_eq_ok hm
        obtain ⟨_, -, hm⟩ := bind_eq_ok hm
        obtain ⟨⟨a2, pool2⟩, hb, hm⟩ := bind_eq_ok hm
        cases Result.ok_injective hm
        exact bytes_ext hb
      · obtain ⟨_, -, hm⟩ := bind_eq_ok hm
        obtain ⟨⟨a2, pool2⟩, hb, hm⟩ := bind_eq_ok hm
        cases Result.ok_injective hm
        exact bytes_ext hb
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨display, pool2⟩, hb, h⟩ := bind_eq_ok h
    iterate 7 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨e, rfl⟩
    | Ok u =>
      cases u
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      have := ih _ _ _ _ _ _ h
      split at this
      · exact ⟨(u32s_frame hs hw).same this.1, hp1.trans ((bytes_ext hb).trans this.2)⟩
      · exact this

/-- `write_names` over a fresh image writes only `NAMES` and extends the pool. -/
theorem write_names_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize}
    {hashes : alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h : Kernel.snapshot.encode.write_names wi si out inp none pool tn = Result.ok (.Ok hashes, out', pool')) :
    SecFrame abs (· = Kernel.flat.NAMES.val - 1) out out' ∧ PoolExt pool pool' := by
  unfold Kernel.snapshot.encode.write_names at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  obtain ⟨v, -, hs0⟩ := bind_eq_ok hs0
  obtain ⟨v1, -, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_names_loop_frame hs _ _ _ _ _ s1 hs1
  rcases s1 with ⟨out2, pool2, nh2, dh2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := this
    cases he

/-- `write_packed_nodes`'s loop writes only `PACKED_NODES`, and stops early only on a write error. -/
theorem write_packed_nodes_loop1_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (fn fb : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_packed_nodes_loop1 wi si iter out inp fn fb = Result.ok s →
      match s with
      | .inl (out', _, _) => SecFrame abs (· = Kernel.flat.PACKED_NODES.val - 1) out out'
      | .inr (r, _) => ∃ e, r = .Err e := by
  partial_induct Kernel.snapshot.encode.write_packed_nodes_loop1
  intro f ih iter out fn fb s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact SecFrame.refl _ _
  | some i1 =>
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨fn1, iter2⟩, -, h⟩ := bind_eq_ok h
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨e, rfl⟩
    | Ok u =>
      cases u
      have := ih _ _ _ _ _ h
      split at this
      · exact (u32s_frame hs hw).same this
      · exact this

/-- `write_packed_nodes` over a fresh image writes only `PACKED_NODES`. -/
theorem write_packed_nodes_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {free : alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h : Kernel.snapshot.encode.write_packed_nodes wi si out inp none = Result.ok (.Ok free, out')) :
    SecFrame abs (· = Kernel.flat.PACKED_NODES.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_packed_nodes at h
  simp only [Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_packed_nodes_loop1_frame hs _ _ _ _ s1 hs1
  rcases s1 with ⟨out2, fn2, fb2⟩ | ⟨r, o⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := this
    cases he

/-- `write_decls`'s loop writes only `DECLS` and extends the pool, and stops early only on a write
error. -/
theorem write_decls_loop0_frame (hs : SinkFollows wi si abs)
    {decls : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × Kernel.storage.producer.SortedSource))
      (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools) (w : Usize)
      (idx : alloc.vec.Vec U32) s,
      Kernel.snapshot.encode.write_decls_loop0 wi si iter out pool w idx decls = Result.ok s →
      match s with
      | .inl (out', pool', _) =>
        SecFrame abs (· = Kernel.flat.DECLS.val - 1) out out' ∧ PoolExt pool pool'
      | .inr (r, _, _) => ∃ e, r = .Err e := by
  partial_induct Kernel.snapshot.encode.write_decls_loop0
  intro f ih iter out pool w idx s h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨SecFrame.refl _ _, PoolExt.refl _⟩
  | some p =>
    obtain ⟨nm, source⟩ := p
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, hrec, h⟩ := bind_eq_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨e, rfl⟩
    | Ok u =>
      cases u
      have := ih _ _ _ _ _ _ h
      split at this
      · exact ⟨(u32s_frame hs hw).same this.1, (decl_record_reads hrec).1.trans this.2⟩
      · exact this

/-- `write_decls` over a fresh image writes only `DECLS` and extends the pool. -/
theorem write_decls_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input}
    {out out' : Kernel.flat.writer.Writer W} {pool pool' : Kernel.snapshot.encode.Pools} {tn : Usize}
    {idx : alloc.vec.Vec U32}
    (h : Kernel.snapshot.encode.write_decls wi si out inp none pool tn = Result.ok (.Ok idx, out', pool')) :
    SecFrame abs (· = Kernel.flat.DECLS.val - 1) out out' ∧ PoolExt pool pool' := by
  unfold Kernel.snapshot.encode.write_decls at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have := write_decls_loop0_frame hs _ _ _ _ _ s1 hs1
  rcases s1 with ⟨out2, pool2, idx2⟩ | ⟨r, o, p⟩
  · cases Result.ok_injective h
    exact this
  · cases Result.ok_injective h
    obtain ⟨e, he⟩ := this
    cases he

theorem table_loop_frame (hs : SinkFollows wi si abs) {wi1 : Kernel.core.io.write.Write W}
    {si1 : Kernel.core.io.seek.Seek W} :
    ∀ (back : Kernel.snapshot.encode.write_hints_fresh.closure_3 W → Usize) (out : Kernel.flat.writer.Writer W)
      (bl : Kernel.snapshot.encode.write_hints_fresh.closure_3 W) (buf : alloc.vec.Vec U32) (offset : U32)
      (iter : core.ops.range.Range U32) (val : U32) out' x,
      Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop wi si wi1 si1 back out bl buf
        offset iter = Result.ok (.Ok val, out', x) →
      SecFrame abs (· = Kernel.flat.HINT_TABLE.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop
  intro f ih back out bl buf offset iter val out' x h
  simp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok u =>
      simp only at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq] at hh
      obtain ⟨-, rfl, -⟩ := hh
      cases u
      exact u32s_frame hs hw
    | Err e =>
      simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some nk =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1 rest, s1 = Sum.inl (out1, rest) ∧
        SecFrame abs (· = Kernel.flat.HINT_TABLE.val - 1) out out1) ∨
        (∃ e rest, s1 = Sum.inr (.Err e, rest)) := by
      split at hs1
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          simp only at hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          cases u
          exact Or.inl ⟨out1, _, (Result.ok_injective hs1).symm, u32s_frame hs hw⟩
        | Err e =>
          simp only at hs1
          exact Or.inr ⟨_, _, (Result.ok_injective hs1).symm⟩
      · exact Or.inl ⟨out, _, (Result.ok_injective hs1).symm, SecFrame.refl _ _⟩
    rcases h1 with ⟨out1, rest, rfl, hf⟩ | ⟨e, rest, rfl⟩
    · simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      exact hf.same (ih _ _ _ _ _ _ _ _ _ h)
    · simp only [uncurry_apply_pair] at h
      exact absurd (Result.ok_injective h) (by simp)

theorem hints_loop_frame (hs : SinkFollows wi si abs) {tk : U32} {entries : alloc.vec.Vec (U32 × U64 × U32)} :
    ∀ (iter : core.slice.iter.Iter (U32 × U64 × U32)) (out : Kernel.flat.writer.Writer W)
      (buf : alloc.vec.Vec U32) out',
      Kernel.snapshot.encode.write_hints_fresh_loop1 wi si iter out tk entries buf = Result.ok (.Ok (), out') →
      SecFrame abs (fun j => j = Kernel.flat.HINTS.val - 1 ∨ j = Kernel.flat.HINT_TABLE.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.write_hints_fresh_loop1
  intro f ih iter out buf out' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1, s1 = Sum.inl out1 ∧ SecFrame abs (· = Kernel.flat.HINTS.val - 1) out out1) ∨
        (∃ e out1, s1 = Sum.inr (.Err e, out1)) := by
      split at hs1
      · exact Or.inl ⟨out, (Result.ok_injective hs1).symm, SecFrame.refl _ _⟩
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          cases u
          exact Or.inl ⟨out1, (Result.ok_injective hs1).symm, u32s_frame hs hw⟩
        | Err e => exact Or.inr ⟨e, out1, (Result.ok_injective hs1).symm⟩
    rcases h1 with ⟨out1, rfl, hf⟩ | ⟨e, out1, rfl⟩
    · simp only at h
      obtain ⟨⟨r, out2, ⟨ei, cx⟩⟩, ht, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
      | Ok val =>
        have hout : out2 = out' := by
          change (if ei = alloc.vec.Vec.len entries then
              (do
                let left_val ← lift (UScalar.cast .Usize val)
                if left_val = alloc.vec.Vec.len entries then Result.ok (core.result.Result.Ok (), out2)
                else do
                  let _ ← core.fmt.Arguments.from_str (toStr "hint directory total mismatch")
                  Result.fail Error.panic)
            else do
              let _ ← core.fmt.Arguments.from_str (toStr "a hinted node's key beyond the index")
              Result.fail Error.panic) = Result.ok (.Ok (), out') at h
          split at h
          · simp only [lift, Std.bind_ok] at h
            split at h
            · exact (Prod.mk.inj (Result.ok_injective h)).2
            · obtain ⟨_, -, h⟩ := bind_eq_ok h
              exact absurd h (by simp)
          · obtain ⟨_, -, h⟩ := bind_eq_ok h
            exact absurd h (by simp)
        subst hout
        unfold Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3 at ht
        simp only [uncurry_apply_pair] at ht
        obtain ⟨⟨r1, out3, bk⟩, hl, ht⟩ := bind_eq_ok ht
        simp only [uncurry_apply_pair] at ht
        have hh := Result.ok_injective ht
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, -⟩ := hh
        exact (hf.mono fun j hj => Or.inl hj).same
          ((table_loop_frame hs _ _ _ _ _ _ _ _ _ hl).mono fun j hj => Or.inr hj)
    · simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some t =>
    obtain ⟨t0, hash, id⟩ := t
    simp only [uncurry_apply_pair, lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok u =>
        simp only at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases u
        exact ((u32s_frame hs hw).mono fun j hj => Or.inl hj).same (ih _ _ _ _ h)
      | Err e =>
        simp only at h
        exact absurd (Result.ok_injective h) (by simp)
    · exact ih _ _ _ _ h

theorem hints_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} {nc mc tk : U32}
    {out out' : Kernel.flat.writer.Writer W}
    (h : Kernel.snapshot.encode.write_hints_fresh wi si out inp nc mc tk = Result.ok (.Ok (), out')) :
    SecFrame abs (fun j => j = Kernel.flat.HINTS.val - 1 ∨ j = Kernel.flat.HINT_TABLE.val - 1) out out' := by
  unfold Kernel.snapshot.encode.write_hints_fresh at h
  iterate 9 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact hints_loop_frame hs _ _ _ _ h


/-- Section `j` of a finished writer's stream is its view of section `j`. -/
theorem closedSecs_getD {done : List (List U8)} {cur : List U8} (hle : done.length ≤ 20)
    {j : Nat} (hj : j < 20) :
    (closedSecs done cur).getD j List.nil = secView done cur j := by
  unfold closedSecs openAt secView
  by_cases h1 : done.length + 1 < 21
  · rw [ite_eq_left h1]
    simp only
    by_cases hj1 : j < done.length
    · rw [dite_eq_left hj1, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_left hj1, List.getElem?_eq_getElem hj1]
      rfl
    · rw [dite_eq_right hj1]
      by_cases hj2 : j = done.length
      · subst hj2
        simp
      · rw [ite_eq_right hj2, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega)]
        simp only [List.singleton_append, List.getElem?_cons]
        rw [ite_eq_right (by omega)]
        simp only [List.getElem?_replicate]
        split <;> rfl
  · rw [ite_eq_right h1]
    have h20 : done.length = 20 := by omega
    simp only
    rw [dite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

end frames

end Leap.Image
