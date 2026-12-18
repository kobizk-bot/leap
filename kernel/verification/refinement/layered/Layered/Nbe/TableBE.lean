import Layered.Nbe.TableHas

/-!
# Open-Addressing Table Lookup and Insertion Preservation (`TableBE`)

Open-addressing lookup and insertion preservation lemmas for
`table.Table.{get_loop, insert_loop, insert}` (empty-first check order and fused single-pass
`insert_loop`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Successful table reads of non-sentinel keys return occupied pairs. -/
theorem table_get_loop_has (t : table.Table T) (key : U64) (mask : Usize)
    (hne : key ≠ core.num.U64.MAX) : ∀ i v,
    table.Table.get_loop t key mask i (memoKeyWords key) = ok (some v) → TableHas t key v := by
  partial_induct table.Table.get_loop
  intro loop ih i v h
  obtain ⟨slot, hi, h⟩ := bind_eq_ok h
  simp only [table_key_eq, bind_ok, decide_eq_true_eq] at h
  obtain ⟨step, hs, h⟩ := bind_eq_ok h
  split at hs
  · cases Result.ok_injective hs
    cases Result.ok_injective h
  · split at hs
    · rename_i hk
      cases Result.ok_injective hs
      cases Result.ok_injective h
      cases slot
      cases hk
      exact ⟨List.mem_of_getElem? (vec_index hi), hne⟩
    · obtain ⟨j, hj, hs⟩ := bind_eq_ok hs
      obtain ⟨j', hj', hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact ih _ _ h

/-- Successful table reads of non-sentinel keys are covered by the cache invariant. -/
theorem table_get_has {t : table.Table T} {key v}
    (hne : key ≠ core.num.U64.MAX) (h : table.Table.get C D t key = ok (some v)) :
    TableHas t key v := by
  unfold table.Table.get at h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨mask, hm, h⟩ := bind_eq_ok h
    obtain ⟨home, hh, h⟩ := bind_eq_ok h
    simp only [memo_key_words_read, bind_ok] at h
    exact table_get_loop_has t key mask hne home v h

/-- Every occupied pair after `insert_loop` is the inserted pair or an old pair. -/
theorem table_insert_loop_has (t : table.Table T) (key : U64) (x : T) (mask : Usize) :
    ∀ i t', table.Table.insert_loop C D t key x mask i (memoKeyWords key) = ok t' →
      ∀ k y, TableHas t' k y → (k = key ∧ y = x) ∨ TableHas t k y := by
  partial_induct table.Table.insert_loop
  intro loop ih i t' h k y hk
  obtain ⟨slot, hi, h⟩ := bind_eq_ok h
  simp only [table_key_eq, bind_ok, decide_eq_true_eq] at h
  split at h
  · exact insert_at_has (C := C) (D := D) h hk
  · split at h
    · rename_i same
      obtain ⟨⟨s1, back⟩, hmut, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hread : t.slots.val[i.val]? = some s1 := by
        simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at hmut
        obtain ⟨found, foundCall, returned⟩ := bind_eq_ok hmut
        have exactRead : t.slots.val[i.val]? = some found := by
          simp only [alloc.vec.Vec.index_usize] at foundCall
          split at foundCall <;> simp_all
        have eq := congrArg Prod.fst (Result.ok_injective returned)
        change found = s1 at eq
        rwa [eq] at exactRead
      have hslot : s1 = slot := Option.some.inj (hread.symm.trans (vec_index hi))
      rcases vec_index_mut_mem hmut _ _ hk.1 with new | old
      · exact Or.inl ⟨memo_key_words_inj ((congrArg table.Slot.key new).trans (hslot ▸ same)),
          congrArg table.Slot.value new⟩
      · exact Or.inr ⟨old, hk.2⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ h k y hk

/-- Every occupied pair after insertion is the inserted pair or an old pair. -/
theorem table_insert_has {t t' : table.Table T} {key x}
    (h : table.Table.insert C D t key x = ok t') {k y} (hk : TableHas t' k y) :
    (k = key ∧ y = x) ∨ TableHas t k y := by
  unfold table.Table.insert at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨home, -, h⟩ := bind_eq_ok h
  simp only [memo_key_words_read, bind_ok] at h
  have hsub : ∀ k y, TableHas t1 k y → TableHas t k y := by
    split at ht1
    · exact fun k y h' => grow_has ht1 h'
    · cases Result.ok_injective ht1; exact fun _ _ h' => h'
  exact (table_insert_loop_has (C := C) (D := D) t1 key x mask home t' h k y hk).elim
    Or.inl (fun hh => Or.inr (hsub _ _ hh))

end Layered.Nbe
