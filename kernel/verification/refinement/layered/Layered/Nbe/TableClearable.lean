import Layered.Nbe.TableBE
import LeapRefinement.Models.Host

/-!
# Table Clearability, Length Preservation, and `match_capacity` (`TableClearable`)

Clearability, length preservation, and `match_capacity` lemmas for `table.Table` and its
fused `table.Table.insert_loop`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe

/-- The table's length counter counts its occupied slots. -/
def TableClearable {α : Type} (t : table.Table α) : Prop :=
  t.len.val = tableOccupied t.slots.val

private theorem TableClearable.vacant {α : Type} {t : table.Table α}
    (ready : TableClearable t) (zero : t.len = 0#usize) :
    ∀ x ∈ t.slots.val, x.key = table.EMPTY := by
  have empty : tableOccupied t.slots.val = 0 := by rw [← ready, zero]; rfl
  intro x hx
  simpa using List.countP_eq_zero.mp empty x hx

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Growing a table keeps the occupied-slot counter. -/
theorem grow_len {t t' : table.Table T} (h : table.Table.grow C D t = ok t') :
    t'.len = t.len := (table_grow_counter h).1

/-- Rehashing a consistent table preserves the counter invariant. -/
theorem TableClearable.grow {t t' : table.Table T} (ready : TableClearable t)
    (h : table.Table.grow C D t = ok t') : TableClearable t' := by
  obtain ⟨len, count⟩ := table_grow_counter h
  unfold TableClearable
  rw [len, count]
  exact ready

/-- Matching capacity retains the old entries' meaning and creates no new entries. -/
theorem table_match_capacity_spec (working : table.Table T) : ∀ before after,
    table.Table.match_capacity C D before working = ok after →
    after.len = before.len ∧ ∀ k v, TableHas after k v → TableHas before k v := by
  simp only [table.Table.match_capacity]
  partial_induct table.Table.match_capacity_loop
  intro loop ih before after called
  dsimp only at called
  split at called
  · obtain ⟨grown, grew, called⟩ := bind_eq_ok called
    obtain ⟨count, retained⟩ := ih grown after called
    exact ⟨count.trans (grow_len grew), fun k v found => grow_has grew (retained k v found)⟩
  · cases Result.ok_injective called
    exact ⟨rfl, fun _ _ found => found⟩

/-- Probing keeps the occupied-slot counter, including a possible rehash. -/
theorem probe_len {t t' : table.Table T} {key p}
    (h : table.Table.probe C D t key = ok (p, t')) : t'.len = t.len := by
  unfold table.Table.probe at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  iterate 4 obtain ⟨x, _, h⟩ := bind_eq_ok h
  have he := Result.ok_injective h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  split at ht1
  · exact grow_len ht1
  · cases Result.ok_injective ht1; rfl

/-- A probe preserves table consistency. -/
theorem TableClearable.probe {t t' : table.Table T} {key p} (ready : TableClearable t)
    (h : table.Table.probe C D t key = ok (p, t')) : TableClearable t' := by
  unfold table.Table.probe at h
  obtain ⟨t1, grew, h⟩ := bind_eq_ok h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  split at grew
  · exact ready.grow grew
  · cases Result.ok_injective grew
    exact ready

/-- A write of a live key into a vacant slot consumes one slot of capacity. -/
theorem TableClearable.insert_at {t t' : table.Table T} {slot key x} {old : table.Slot T}
    (ready : TableClearable t) (vacant : t.slots.val[slot.val]? = some old) (empty : old.key = table.EMPTY)
    (live : key ≠ core.num.U64.MAX) (h : table.Table.insert_at C D t slot key x = ok t') :
    TableClearable t' := by
  unfold table.Table.insert_at at h
  simp only [memo_key_words_read, lift, bind_ok] at h
  obtain ⟨⟨old', back⟩, write, h⟩ := bind_eq_ok h
  cases Option.some.inj ((vec_index_mut_val write).1.symm.trans vacant)
  cases Result.ok_injective h
  have nonblank : memoKeyWords key ≠ table.EMPTY := fun eq =>
    live (memo_key_words_inj (eq.trans memo_key_words_empty.symm))
  have count := vec_index_mut_countP (fun p => decide (p.key ≠ table.EMPTY))
    (y := ⟨memoKeyWords key, x⟩) write
  change tableOccupied (back ⟨memoKeyWords key, x⟩).val =
    tableOccupied t.slots.val - (if decide (old.key ≠ table.EMPTY) then 1 else 0) +
      (if decide (memoKeyWords key ≠ table.EMPTY) then 1 else 0) at count
  have added : tableOccupied (back ⟨memoKeyWords key, x⟩).val = tableOccupied t.slots.val + 1 := by
    rw [count]
    simp [empty, nonblank]
  have fit : tableOccupied (back ⟨memoKeyWords key, x⟩).val ≤ Usize.max :=
    List.countP_le_length.trans (back ⟨memoKeyWords key, x⟩).property
  change (t.len.wrapping_add 1#usize).val = tableOccupied (back ⟨memoKeyWords key, x⟩).val
  have oldSize : t.len.val < Usize.max := by
    unfold TableClearable at ready
    omega
  rw [usize_wrapping_succ_val t.len oldSize (Nat.le_refl _), added, ready]

/-- The fused `insert_loop` preserves `TableClearable`. -/
theorem TableClearable.insert_loop (t : table.Table T) (key : U64) (x : T) (mask : Usize)
    (ready : TableClearable t) (live : key ≠ core.num.U64.MAX) :
    ∀ i t', table.Table.insert_loop C D t key x mask i (memoKeyWords key) = ok t' →
      TableClearable t' := by
  partial_induct table.Table.insert_loop
  intro loop ih i t' h
  obtain ⟨slot, hi, h⟩ := bind_eq_ok h
  simp only [table_key_eq, bind_ok, decide_eq_true_eq] at h
  split at h
  · rename_i empty
    exact ready.insert_at (vec_index hi) empty live h
  · split at h
    · obtain ⟨⟨old, back⟩, write, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have count := vec_index_mut_countP (fun p => decide (p.key ≠ table.EMPTY))
        (y := { old with value := x }) write
      have including : (if decide (old.key ≠ table.EMPTY) then 1 else 0) ≤ tableOccupied t.slots.val := by
        obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp (vec_index_mut_val write).1
        rw [← read]
        exact List.boole_getElem_le_countP (p := fun s => decide (s.key ≠ table.EMPTY)) bound
      change t.len.val = tableOccupied (back { old with value := x }).val
      change tableOccupied (back { old with value := x }).val =
        tableOccupied t.slots.val - (if decide (old.key ≠ table.EMPTY) then 1 else 0) +
          (if decide (old.key ≠ table.EMPTY) then 1 else 0) at count
      unfold TableClearable at ready
      omega
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ h

/-- Inserting or overwriting an entry preserves physical table consistency. -/
theorem TableClearable.insert {t t' : table.Table T} {key x} (ready : TableClearable t)
    (live : key ≠ core.num.U64.MAX)
    (h : table.Table.insert C D t key x = ok t') : TableClearable t' := by
  unfold table.Table.insert at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨home, -, h⟩ := bind_eq_ok h
  simp only [memo_key_words_read, bind_ok] at h
  have ready1 : TableClearable t1 := by
    split at ht1
    · exact ready.grow ht1
    · cases Result.ok_injective ht1; exact ready
  exact TableClearable.insert_loop (C := C) (D := D) t1 key x mask ready1 live home t' h

/-- `clear_loop` sets every slot's key to `table.EMPTY`. -/
theorem clear_loop_empty {α : Type} :
    ∀ (iter : core.slice.iter.IterMut (table.Slot α))
      (back : core.slice.iter.IterMut (table.Slot α) → core.slice.iter.IterMut (table.Slot α))
      (res : core.slice.iter.IterMut (table.Slot α)),
      (∀ im : core.slice.iter.IterMut (table.Slot α),
        (∀ j (hj : j < im.slice.val.length), iter.i ≤ j → (im.slice.val[j]'hj).key = table.EMPTY) →
        ∀ slot ∈ (back im).slice.val, slot.key = table.EMPTY) →
      table.Table.clear_loop iter back = ok res →
      ∀ slot ∈ res.slice.val, slot.key = table.EMPTY := by
  partial_induct table.Table.clear_loop
  intro loop ih iter back res hback h
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    simp only [bind_ok] at h
    refine ih _ _ res ?_ h
    intro im him
    apply hback
    intro j hj hge
    dsimp only at hj ⊢
    simp only [Slice.setAtNat, Slice.from_val] at hj ⊢
    by_cases hji : iter.i = j
    · subst hji; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne hji]
      exact him j (by simpa [List.length_set] using hj) (show iter.i + 1 ≤ j by omega)
  · rename_i hge
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply hback
    intro j hj hij
    dsimp only at hj
    have hlen : iter.slice.val.length = iter.slice.len := rfl
    omega

/-- Clearing a consistent table leaves its slots vacant. -/
private theorem table_clear_vacant {α : Type} {copy : core.marker.Copy α} {default : core.default.Default α}
    {t t' : table.Table α} (hr : TableClearable t)
    (h : table.Table.clear copy default t = ok t') :
    t'.len = 0#usize ∧ ∀ x ∈ t'.slots.val, x.key = table.EMPTY := by
  unfold table.Table.clear at h
  split at h
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr shrunk =>
      cases Result.ok_injective h
      split at hs
      · obtain ⟨i2, -, hs⟩ := bind_eq_ok hs
        dsimp only at hs
        split at hs
        · cases Result.ok_injective hs
          exact ⟨rfl, by simp [alloc.vec.Vec.new]⟩
        · cases Result.ok_injective hs
      · cases Result.ok_injective hs
    | inl u =>
      obtain ⟨⟨iter, into_back⟩, hiter, h⟩ := bind_eq_ok h
      obtain ⟨res, hres, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
        core.slice.Slice.iter_mut at hiter
      simp only [bind_ok] at hiter
      have hpair := Result.ok_injective hiter
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hempty := clear_loop_empty _ _ _
        (fun im him slot hmem => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
          exact him j hj (Nat.zero_le _)) hres
      exact ⟨rfl, hempty⟩
  · cases Result.ok_injective h
    have zero : t.len = 0#usize := by scalar_tac
    exact ⟨zero, hr.vacant zero⟩

/-- Clearing a consistent table removes every occupied slot. -/
theorem table_clear_empty {α : Type} {copy : core.marker.Copy α} {default : core.default.Default α}
    {t t' : table.Table α} (ready : TableClearable t)
    (h : table.Table.clear copy default t = ok t') : ∀ k x, ¬ TableHas t' k x := by
  intro k x ⟨member, distinct⟩
  have empty := (table_clear_vacant ready h).2 ⟨memoKeyWords k, x⟩ member
  exact distinct (memo_key_words_inj (empty.trans memo_key_words_empty.symm))

/-- Clearing a consistent table preserves its physical consistency. -/
theorem TableClearable.clear {t t' : table.Table T} (ready : TableClearable t)
    (h : table.Table.clear C D t = ok t') : TableClearable t' := by
  obtain ⟨zero, empty⟩ := table_clear_vacant ready h
  change t'.len.val = tableOccupied t'.slots.val
  rw [zero]
  symm
  exact List.countP_eq_zero.mpr (fun x hx => by simp [empty x hx])

/-- A default table has no occupied entries. -/
theorem table_default_empty {t : table.Table T}
    (h : table.Table.Insts.CoreDefaultDefault.default C D = ok t) : ∀ k v, ¬ TableHas t k v := by
  unfold table.Table.Insts.CoreDefaultDefault.default at h
  obtain ⟨x, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp [TableHas, alloc.vec.Vec.new]

theorem TableClearable.default {t : table.Table T}
    (h : table.Table.Insts.CoreDefaultDefault.default C D = ok t) : TableClearable t := by
  unfold table.Table.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl


end Layered.Nbe
