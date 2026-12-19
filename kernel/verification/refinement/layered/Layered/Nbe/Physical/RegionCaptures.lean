import Layered.Nbe.Physical.RegionNeutral

/-! # Physical captures in a sparse environment

The source slice and the frame index describe the captures in increasing
order of set bits. The two descriptions agree even for inline data. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe.Physical.Region

variable {R S : Rd} {G H : Ghost} {a b : Rd.EnvCore} {xs ys : List nbe.V}

structure Captures (R : Rd) (a : Rd.EnvCore) (xs : List nbe.V) : Prop where
  length : xs.length = (maskIndices 64 a.presence.val).length
  atBit : ∀ i, a.presence.val.testBit i = true →
    frameValue R.s a.region i = xs[bitsBelow a.presence.val i]?

theorem bit_lt {m : U64} {i} (bit : m.val.testBit i = true) : i < 64 := by
  by_contra h
  have large : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)
  have no := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.hBounds large)
  exact absurd (no.symm.trans bit) (by decide)

theorem Captures.read (layout : Captures R a xs) {i} (bit : a.presence.val.testBit i = true)
    (k : Nat) (hk : k < xs.length) (index : bitsBelow a.presence.val i = k) :
    frameValue R.s a.region i = some (xs[k]'hk) := by
  rw [layout.atBit i bit, index, List.getElem?_eq_getElem hk]

theorem Captures.unique (first : Captures R a xs) (second : Captures R a ys) : xs = ys := by
  apply List.ext_getElem (first.length.trans second.length.symm)
  intro k hk hk'
  have present := List.getElem?_eq_getElem (first.length ▸ hk :
    k < (maskIndices 64 a.presence.val).length)
  have bit := (maskIndices_mem.mp (List.mem_of_getElem? present)).2
  have idx := bitsBelow_maskIndices present
  exact Option.some.inj ((first.read bit k hk idx).symm.trans (second.read bit k hk' idx))

theorem Captures.pairs (first : Captures R a xs) (second : Captures S b ys)
    (same : b.presence = a.presence) (copies : List.Forall₂ (CopiedVal R S G H) xs ys) :
    CapturePairs R S G H a.region b.region := by
  intro i bit
  change a.presence.val.testBit i = true at bit
  have k := (List.getElem?_eq_some_iff.mp (maskIndices_at (bit_lt bit) bit)).1
  have xi := k.trans_eq first.length.symm
  have yi := xi.trans_eq copies.length_eq
  exact ⟨_, _, first.read bit _ xi rfl, second.read (i := i) (by rw [same]; exact bit)
    _ yi (by rw [same]), copies.getElem _ xi yi⟩

theorem Captures.inline (R : Rd) (a : Rd.EnvCore) (pow : a.presence.val.isPowerOfTwo) :
    Captures R a [a.value] := by
  refine ⟨(u64_isPowerOfTwo_iff_len_one.mp pow).symm, ?_⟩
  intro i bit
  obtain ⟨j, eq⟩ := pow
  rw [eq, Nat.testBit_two_pow] at bit
  cases decide_eq_true_eq.mp bit
  have rank := bitsBelow_maskIndices (show (maskIndices 64 a.presence.val)[0]? = some i by
    rw [eq, maskIndices_pow2 (bit_lt (m := a.presence) (i := i) (by rw [eq]; simp))]; rfl)
  rw [eq] at rank
  simp only [frameValue, Rd.EnvCore.region, eq, ↓reduceIte, rank, List.getElem?_cons_zero]

theorem Captures.packed (len : xs.length = (maskIndices 64 a.presence.val).length)
    (many : xs.length ≠ 1)
    (stored : ∀ k (hk : k < xs.length), R.s.frame_values.val[a.frame_start.val + k]? =
      some (xs[k]'hk)) : Captures R a xs := by
  refine ⟨len, ?_⟩
  intro i bit
  have ne : a.presence.val ≠ 2 ^ i := fun eq =>
    many (len.trans (u64_isPowerOfTwo_iff_len_one.mp ⟨i, eq⟩))
  have hk := (List.getElem?_eq_some_iff.mp (maskIndices_at (bit_lt bit) bit)).1.trans_eq len.symm
  simp only [frameValue, Rd.EnvCore.region, ne, ↓reduceIte, List.getElem?_eq_getElem hk]
  exact stored _ hk

theorem Captures.indexed (len : xs.length = (maskIndices 64 a.presence.val).length)
    (stored : FrameStorage R a xs) : Captures R a xs := by
  rcases stored with ⟨one, rfl, _⟩ | ⟨many, array⟩
  · exact .inline R a (u64_isPowerOfTwo_iff_len_one.mpr (len.symm.trans one))
  · exact .packed len many (fun i hi => (array i hi).1)

variable {s : Input} {items : List Source} {node : nbe.EnvNode} {n : U32}
  {refs : alloc.vec.Vec nbe.region.ValRef}

theorem Cells.unpack (plan : Cells s items node n refs) :
    ∃ start values, nbe.EnvNode.frame_start node = ok start ∧
      List.Forall₂ (Planned s.vals (ValueAt items)) values refs.val ∧ values.length = n.val ∧
      ∀ k (hk : k < values.length), s.store.frame_values.val[start.val + k]? = some (values[k]'hk) := by
  obtain ⟨start, values, read, slice, copies⟩ := plan
  obtain ⟨lower, _, len, value⟩ := vec_index_range_eq_k slice
  rw [usize_wrapping_add_val_of_le _ _ lower, cast_u32_usize_val, cast_u32_usize_val] at len
  rw [cast_u32_usize_val] at value
  exact ⟨start, values.val, read, copies, by omega, value⟩

theorem Cells.dense (plan : Cells s items node node.len refs)
    (dense : isDenseFrameWord (frameWord node.link) = true) :
    ∃ values, List.Forall₂ (Planned s.vals (ValueAt items)) values refs.val ∧
      values.length = node.len.val ∧ ∀ k (hk : k < values.length),
      denseFrameValue s.store (frameWord node.link) k = some (values[k]'hk) := by
  obtain ⟨_, values, start, copies, len, stored⟩ := plan.unpack
  rw [env_node_frame_start_spec start dense, dense_word_clear_mask (dense_word_ge_mask dense)] at stored
  exact ⟨values, copies, len, stored⟩

theorem SparseCells.unpack (plan : SparseCells s items node refs) (same : s.store = R.s)
    (frame : frameWord node.link ≠ nbe.NONE)
    (sparse : isDenseFrameWord (frameWord node.link) = false) :
    ∃ values, List.Forall₂ (Planned s.vals (ValueAt items)) values refs.val ∧
      Captures R (Rd.EnvCore.ofNode node) values := by
  cases plan with
  | single pow cell singleton =>
    exact ⟨[node.value], by rw [singleton]; exact .cons cell .nil,
      .inline _ _ ((u64_is_power_of_two_eq pow).mp rfl)⟩
  | empty zero nil =>
    refine ⟨[], by rw [nil]; exact .nil, .packed ?_ (by decide) (by intro i hi; simp at hi)⟩
    change 0 = (maskIndices 64 node.presence.val).length
    rw [zero]; decide
  | packed pow _ count cells =>
    obtain ⟨_, values, start, copies, len, stored⟩ := cells.unpack
    rw [env_node_sparse_frame_start_spec start frame sparse, same] at stored
    have length := len.trans (u64_count_ones_eq_maskIndices_len count)
    refine ⟨_, copies, .packed length ?_ stored⟩
    intro one
    exact Bool.false_ne_true ((u64_is_power_of_two_eq pow).mpr
      (u64_isPowerOfTwo_iff_len_one.mpr (length.symm.trans one)))

end Layered.Nbe.Physical.Region
