import Layered.Nbe.Physical.RegionWalkCheckpoint

/-! # The portions of trails that survive a checkpoint -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

theorem next_mem {α : Type} {it rest : core.slice.iter.Iter α} {x : α}
    (call : core.slice.iter.IteratorSliceIter.next it = ok (some x, rest)) :
    it.slice.val.drop it.i = x :: rest.slice.val.drop rest.i := by
  unfold core.slice.iter.IteratorSliceIter.next at call
  split at call
  · rename_i bound
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    cases Option.some.inj eq
    have lt : it.i < it.slice.val.length := by simpa [Slice.len] using bound
    exact List.drop_eq_getElem_cons lt
  · cases (Prod.mk.inj (Result.ok_injective call)).1

theorem push_preserves {A α : Type} {inst : smallvec.Array A α}
    {v w : smallvec.SmallVec A α} {x : α} {P : α → Prop}
    (push : smallvec.SmallVec.push inst v x = ok w)
    (prior : ∀ a ∈ v.data.val, P a) (add : P x) : ∀ a ∈ w.data.val, P a := by
  unfold smallvec.SmallVec.push at push
  obtain ⟨_, save, push⟩ := bind_eq_ok push
  cases Result.ok_injective push
  dsimp only
  rw [vec_push save]
  intro a mem
  rw [List.mem_append, List.mem_singleton] at mem
  rcases mem with prev | rfl
  · exact prior _ prev
  · exact add

theorem trail_filter {e v scan owned trail entry cur tortoise power steps mark e1 c}
    {P : nbe.V → Prop} :
    ∀ iter acc out kept,
    nbe.Engine.whnf_walk_inner_loop0_loop0 iter e v scan owned trail entry cur tortoise power
      steps mark acc e1 c = ok (out, kept) →
    (∀ a ∈ acc.data.val, P a) →
    (∀ a ∈ iter.slice.val.drop iter.i, a.val < mark.val → P a) →
    out = e ∧ ∀ a ∈ kept.data.val, P a := by
  partial_induct nbe.Engine.whnf_walk_inner_loop0_loop0
  intro loop ih iter acc out kept call valid rest
  dsimp only at call
  obtain ⟨⟨item, it⟩, step, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl, valid⟩
  | some node =>
    rw [next_mem step, List.forall_mem_cons] at rest
    change (if node < mark then do
      let more ← smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray nbe.V) acc node
      loop it more
      else loop it acc) = ok (out, kept) at call
    split at call
    · rename_i lt
      obtain ⟨_, push, call⟩ := bind_eq_ok call
      exact ih _ _ _ _ call (push_preserves push valid (rest.1 lt)) rest.2
    · exact ih _ _ _ _ call valid rest.2

theorem word_bounds {key : U64} {limit : U32}
    (hi : UScalar.cast .U32 (UScalar.wrapping_shr_IScalar key 32#i32) < limit)
    (lo : UScalar.cast .U32 key < limit) :
    key.val / 2 ^ 32 < limit.val ∧ key.val % 2 ^ 32 < limit.val := by
  change ((key.bv >>> (32 : Nat)).setWidth 32).toNat < limit.val at hi
  change (key.bv.setWidth 32).toNat < limit.val at lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hi
  rw [BitVec.toNat_setWidth] at lo
  have bound : key.bv.toNat < 2 ^ 64 := key.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  exact ⟨hi, lo⟩

theorem visited_filter {e x y eager owned visited entry unfolded mark e1 c s s1 s2 e2 c1 s3 s4 s5 e3 c2}
    {P : U64 → Prop} :
    ∀ iter acc out kept,
    nbe.Engine.conv_inner_loop0_loop0 iter e x y eager owned visited entry unfolded mark acc e1 c s s1 s2
      e2 c1 s3 s4 s5 e3 c2 = ok (out, kept) →
    (∀ k ∈ acc.data.val, P k) →
    (∀ k ∈ iter.slice.val.drop iter.i, k.val / 2 ^ 32 < mark.val → k.val % 2 ^ 32 < mark.val → P k) →
    out = e ∧ ∀ k ∈ kept.data.val, P k := by
  partial_induct nbe.Engine.conv_inner_loop0_loop0
  intro loop ih iter acc out kept call valid rest
  dsimp only at call
  obtain ⟨⟨item, it⟩, step, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl, valid⟩
  | some key =>
    rw [next_mem step, List.forall_mem_cons] at rest
    simp only [lift, bind_ok] at call
    change (if UScalar.cast .U32 (UScalar.wrapping_shr_IScalar key 32#i32) < mark then
      if UScalar.cast .U32 key < mark then do
        let more ← smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray U64) acc key
        loop it more
      else loop it acc
      else loop it acc) = ok (out, kept) at call
    split at call
    · rename_i hi
      split at call
      · rename_i lo
        obtain ⟨_, push, call⟩ := bind_eq_ok call
        obtain ⟨h, l⟩ := word_bounds hi lo
        exact ih _ _ _ _ call (push_preserves push valid (rest.1 h l)) rest.2
      · exact ih _ _ _ _ call valid rest.2
    · exact ih _ _ _ _ call valid rest.2

end Layered.Nbe.Physical.Region
