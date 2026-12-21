import Layered.Terms.Push
import SessionTheory.ListLemmas

/-!
# Universe Arguments of a Packed `Const` Cell

`Storage::const_universe_args_from_packed` reads a `Const` cell's universe arguments, inline or from
the pooled `level_args` arena, as the list `constLevels` decodes.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem mapM_option_forall₂ {α β : Type} (g : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM g = some ys → List.Forall₂ (fun x y => g x = some y) xs ys
  | [], ys, h => by simp at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    exact .cons hy (mapM_option_forall₂ g xs ys' hys')

theorem vec_push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = Result.ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
  · exact absurd h fail_not_ok

theorem universeArgsOfList_toList {ls : List U32} {us : expr_ast.universe_args.UniverseArgs}
    (h : universeArgsOfList ls = some us) : UniverseArgs.toList us = ls := by
  unfold universeArgsOfList at h
  split at h
  · cases h; rename_i hl; subst hl; rfl
  · split at h
    · cases h; simp [UniverseArgs.toList, alloc.vec.Vec.val, Slice.from_val]
    · cases h

theorem smallvec_push_val {v w : smallvec.SmallVec (Array U32 4#usize) U32} {x : U32}
    (h : smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray U32) v x = Result.ok w) :
    w.data.val = v.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_val hd

theorem smallvec_with_capacity_val {n : Usize} {v : smallvec.SmallVec (Array U32 4#usize) U32}
    (h : smallvec.SmallVec.with_capacity (ArrayT4.Insts.SmallvecArray U32) n = Result.ok v) : v.data.val = [] := by
  unfold smallvec.SmallVec.with_capacity at h
  obtain ⟨sz, -, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

theorem level_args_loop_spec {s : scope_backend.Storage} {off len : Usize} {ls : List U32}
    (hw : ArenaWF s.level_args) (hlb : arenaLen s.level_args < 2 ^ 31)
    (hlen : ls.length = len.val)
    (hcell : ∀ j (hj : j < ls.length), arenaCell s.level_args (off.val + 1 + j) = some ls[j]) :
    ∀ (k : Nat) (out res : smallvec.SmallVec (Array U32 4#usize) U32) (i : Usize),
      len.val - i.val = k → i.val ≤ len.val →
      scope_backend.Storage.level_args_at_loop s off len out i = Result.ok res →
      res.data.val = out.data.val ++ ls.drop i.val
  | 0, out, res, i, hk, hi, h => by
    unfold scope_backend.Storage.level_args_at_loop at h
    have hn : ¬ i < len := fun hlt => by have : i.val < len.val := hlt; omega
    rw [ite_eq_right hn] at h
    cases Result.ok_injective h
    have : ls.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | k + 1, out, res, i, hk, hi, h => by
    unfold scope_backend.Storage.level_args_at_loop at h
    have hlt : i < len := by change i.val < len.val; omega
    rw [ite_eq_left hlt] at h
    simp only [lift, bind_ok] at h
    obtain ⟨x, hx, hB⟩ := bind_eq_ok h
    obtain ⟨out1, hout1, hC⟩ := bind_eq_ok hB
    have hiL : i.val < ls.length := by omega
    have hc := hcell i.val hiL
    have hlt2 : off.val + 1 + i.val < arenaLen s.level_args := ArenaWF.some_lt hw hc
    have hu := u32_max_le_usize_max
    have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    have h1v : (1#usize : Usize).val = 1 := rfl
    have h1 : (Usize.wrapping_add off 1#usize).val = off.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
    have h2 : (Usize.wrapping_add (Usize.wrapping_add off 1#usize) i).val = off.val + 1 + i.val := by
      rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rw [h1]; omega), h1]
    have hx' := hw.arenaCell_of_level_args_uncached hx
    rw [h2, hc] at hx'
    cases hx'
    have hi4 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
    have ih := level_args_loop_spec hw hlb hlen hcell k _ _ _ (by rw [hi4]; omega) (by rw [hi4]; omega) hC
    rw [ih, hi4, smallvec_push_val hout1, List.drop_eq_getElem_cons hiL]
    simp

theorem const_universe_args_spec {s : scope_backend.Storage} {p : scope_backend.PackedNode}
    {ls : List U32} {sv : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF s.level_args) (hlb : arenaLen s.level_args < 2 ^ 31)
    (hcl : constLevels s p = some ls)
    (h : scope_backend.Storage.const_universe_args_from_packed s p = Result.ok sv) : sv.data.val = ls := by
  unfold scope_backend.Storage.const_universe_args_from_packed at h
  obtain ⟨clt, hclt, h⟩ := bind_eq_ok h
  cases clt with
  | Empty =>
    have h0 := dcl_empty hclt
    unfold smallvec.SmallVec.new at h
    cases Result.ok_injective h
    simp only [constLevels, h0, ↓reduceIte, Option.some.injEq] at hcl
    subst hcl; rfl
  | Single l =>
    obtain ⟨h0, hwd, hl⟩ := dcl_single hclt
    obtain ⟨out, hout, h⟩ := bind_eq_ok h
    unfold smallvec.SmallVec.new at hout
    cases Result.ok_injective hout
    rw [smallvec_push_val h]
    simp only [constLevels, h0, hwd, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq] at hcl
    subst hcl; subst hl; rfl
  | Pooled off =>
    obtain ⟨h0, hz, hoff⟩ := dcl_pooled hclt
    unfold scope_backend.Storage.level_args_at at h
    obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨out, hout, h⟩ := bind_eq_ok h
    have hc0 := hw.arenaCell_of_level_args_uncached hn0
    simp only [constLevels, h0, hz, ↓reduceIte, ne_eq, not_true_eq_false, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hcl
    obtain ⟨len, hlenc, hmap⟩ := hcl
    rw [← hoff, hc0] at hlenc
    cases hlenc
    have hf := mapM_option_forall₂ _ _ _ hmap
    have hlen : ls.length = (UScalar.cast .Usize n0 : Usize).val := by
      rw [← hf.length_eq, List.length_range, cast_usize_val]
    have hcell : ∀ j (hj : j < ls.length), arenaCell s.level_args (off.val + 1 + j) = some ls[j] := by
      intro j hj
      have := List.Forall₂.getElem hf j (by rw [List.length_range]; rw [hlen, cast_usize_val] at hj; exact hj) hj
      simpa [hoff] using this
    have hres := level_args_loop_spec hw hlb hlen hcell _ out sv 0#usize rfl (by simp) h
    rw [hres, smallvec_with_capacity_val hout]
    simp

/-- The packed reader passes the decoded level arguments to its continuation. -/
theorem with_const_universe_args_spec {R F : Type} {inst : core.ops.function.FnOnce F (Slice U32) R}
    {s : scope_backend.Storage} {e : U32} {f : F} {r : R} {p : scope_backend.PackedNode} {ls : List U32}
    (hw : TermStoreWF s) (hp : arenaCell s.packed e.val = some p) (hls : constLevels s p = some ls)
    (h : scope_backend.Storage.with_const_universe_args inst s e f = Result.ok r) :
    ∃ args, args.val = ls ∧ inst.call_once f args = Result.ok r := by
  unfold scope_backend.Storage.with_const_universe_args at h
  simp only [lift, bind_ok] at h
  obtain ⟨p', hp', h⟩ := bind_eq_ok h
  have hPacked := hw.packed.arenaCell_of_packed_uncached hp'
  rw [cast_usize_val, hp] at hPacked
  cases hPacked
  unfold scope_backend.Storage.with_const_universe_args_from_packed at h
  obtain ⟨tag, htag, h⟩ := bind_eq_ok h
  cases tag with
  | Empty =>
    simp only [constLevels, dcl_empty htag, ↓reduceIte, Option.some.injEq] at hls
    subst ls
    refine ⟨(Std.Array.empty U32).to_slice, rfl, ?_⟩
    simpa only [lift, bind_ok] using h
  | Single l =>
    obtain ⟨hn, hw, hl⟩ := dcl_single htag
    simp only [constLevels, hn, hw, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq] at hls
    subst ls; subst hl
    refine ⟨(Array.make 1#usize [p.b &&& 2147483647#u32] (by simp)).to_slice, rfl, ?_⟩
    simpa only [lift, bind_ok] using h
  | Pooled offset =>
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨args, hargs, h⟩ := bind_eq_ok h
    have hv' : scope_backend.Storage.const_universe_args_from_packed s p = Result.ok v := by
      unfold scope_backend.Storage.const_universe_args_from_packed
      rw [htag, bind_ok]
      exact hv
    unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hargs
    cases Result.ok_injective hargs
    exact ⟨_, const_universe_args_spec hw.level_args hw.levelArgsBound hls hv', h⟩

/-- Scalar views decode without reading a side arena. -/
theorem view_node_scalar_cell {s : scope_backend.Storage} {e : U32} {view : scope_backend.NodeView}
    (hp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = Result.ok view) :
    match view with
    | .Bound i => termCell s e.val = some (.Bound i)
    | .Free i => termCell s e.val = some (.Free i)
    | .«Sort» i => termCell s e.val = some (.«Sort» i)
    | _ => True := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp', h⟩ := bind_eq_ok h
  have hcell := hp.arenaCell_of_packed_uncached hp'
  rw [cast_usize_val] at hcell
  cases hk : p.kind <;> simp only [hk] at h
  case Bound | Free | «Sort» =>
    cases Result.ok_injective h
    simp only [termCell_eq, hcell, Option.bind_some, packedTerm, hk]
  case Let | Proj =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    trivial
  all_goals cases Result.ok_injective h; trivial

private theorem level_args_loop_of_ok {s : scope_backend.Storage} {off len : Usize}
    (hw : ArenaWF s.level_args) (bounded : arenaLen s.level_args < 2 ^ 31) :
    ∀ (k : Nat) (i : Usize) (out res : smallvec.SmallVec (Array U32 4#usize) U32),
      len.val - i.val = k → i.val ≤ len.val → off.val + 1 + i.val ≤ 2 ^ 31 →
      scope_backend.Storage.level_args_at_loop s off len out i = .ok res →
      ∃ tail, res.data.val = out.data.val ++ tail ∧
        (List.range' i.val k).mapM (fun j => arenaCell s.level_args (off.val + 1 + j)) = some tail
  | 0, i, out, res, rem, inRange, _, run => by
    unfold scope_backend.Storage.level_args_at_loop at run
    have done : ¬ i < len := fun h => by have : i.val < len.val := h; omega
    rw [ite_eq_right done] at run
    cases Result.ok_injective run
    exact ⟨List.nil, by simp, by simp⟩
  | k + 1, i, out, res, rem, inRange, address, run => by
    unfold scope_backend.Storage.level_args_at_loop at run
    have more : i < len := by change i.val < len.val; omega
    simp only [more, ite_true, lift, bind_ok] at run
    obtain ⟨x, read, run⟩ := bind_eq_ok run
    obtain ⟨out1, push, run⟩ := bind_eq_ok run
    have maxFits := u32_max_le_usize_max
    have u32Max : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    have one : (1#usize).val = 1 := rfl
    have start : (Usize.wrapping_add off 1#usize).val = off.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
    have index : (Usize.wrapping_add (Usize.wrapping_add off 1#usize) i).val = off.val + 1 + i.val := by
      rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rw [start]; omega), start]
    have cell : arenaCell s.level_args (off.val + 1 + i.val) = some x :=
      index ▸ hw.arenaCell_of_level_args_uncached read
    have hit := hw.some_lt cell
    have next : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
    obtain ⟨tail, dataEq, cells⟩ := level_args_loop_of_ok hw bounded k _ out1 res
      (by rw [next]; omega) (by rw [next]; omega) (by rw [next]; omega) run
    refine ⟨x :: tail, by rw [dataEq, smallvec_push_val push]; simp, ?_⟩
    rw [next] at cells
    simp only [List.range'_succ, List.mapM_cons, cell, cells]
    rfl

/-- A successful constant-argument read decodes the pooled, inline, or empty arguments. -/
theorem const_universe_args_of_ok {s : scope_backend.Storage} {p : scope_backend.PackedNode}
    {sv : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF s.level_args) (bounded : arenaLen s.level_args < 2 ^ 31)
    (run : scope_backend.Storage.const_universe_args_from_packed s p = Result.ok sv) :
    constLevels s p = some sv.data.val := by
  unfold scope_backend.Storage.const_universe_args_from_packed at run
  obtain ⟨format, decoded, run⟩ := bind_eq_ok run
  cases format with
  | Empty =>
    have zero := dcl_empty decoded
    unfold smallvec.SmallVec.new at run
    cases Result.ok_injective run
    simp [constLevels, zero]
  | Single l =>
    obtain ⟨nonzero, wide, lEq⟩ := dcl_single decoded
    obtain ⟨out, empty, run⟩ := bind_eq_ok run
    unfold smallvec.SmallVec.new at empty
    cases Result.ok_injective empty
    rw [smallvec_push_val run]
    simp [constLevels, nonzero, wide, lEq]
  | Pooled off =>
    obtain ⟨nonzero, narrow, offEq⟩ := dcl_pooled decoded
    unfold scope_backend.Storage.level_args_at at run
    obtain ⟨len, lengthRead, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    obtain ⟨out, capacity, run⟩ := bind_eq_ok run
    have read := hw.arenaCell_of_level_args_uncached lengthRead
    have inRange := hw.some_lt read
    obtain ⟨tail, dataEq, cells⟩ := level_args_loop_of_ok hw bounded
      (len := UScalar.cast .Usize len) _ 0#usize out sv rfl (by simp)
      (by have z : (0#usize).val = 0 := rfl; omega) run
    have zero : (0#usize).val = 0 := rfl
    rw [dataEq, smallvec_with_capacity_val capacity, List.nil_append]
    simp only [constLevels, nonzero, narrow, ↓reduceIte, ne_eq, not_true_eq_false, Option.bind_eq_bind,
      ← offEq, read, Option.bind_some]
    simpa only [zero, cast_usize_val, Nat.sub_zero, List.range_eq_range'] using cells

end Layered.Check
