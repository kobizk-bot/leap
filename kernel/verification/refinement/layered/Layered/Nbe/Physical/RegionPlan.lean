import Layered.Nbe.TableHas
import LeapRefinement.Models.Host

/-! # References in the reduction copy plan

A plan reference either retains a prefix handle or names a particular earlier
plan item. The order and multiplicity of the input handles are preserved. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

abbrev Index := std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global

theorem plan_index_mem {index : Index} {v : U32} {i : Usize}
    (call : nbe.region.plan_index index v = ok i) : (v, i) ∈ index.contents.entries := by
  unfold nbe.region.plan_index at call
  obtain ⟨entry, get, call⟩ := bind_eq_ok call
  cases entry with
  | none => simp [core.option.Option.expect, ofOption] at call
  | some j =>
    cases Result.ok_injective call
    have borrow : KernelModel.BorrowSpec (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 id :=
      ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩
    have spec := KernelModel.map_get_spec core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 id borrow index v
    rw [get, WP.spec_ok] at spec
    obtain ⟨⟨k, _⟩, found, rfl⟩ := Option.map_eq_some_iff.mp spec.symm
    have key : k = v := by simpa using List.find?_some found
    exact key ▸ List.mem_of_find?_eq_some found

/-- Only references issued for a given input slot can stand for that slot. -/
def Planned (mark : Usize) (atIndex : nbe.V → Usize → Prop) (v : nbe.V) : nbe.region.ValRef → Prop
  | .Pre w => UScalar.cast .Usize v < mark ∧ v = w
  | .Plan i => atIndex v i

private theorem plan_values_loop {index : Index} {mark : Usize} {atIndex : nbe.V → Usize → Prop}
    (known : ∀ v i, (v, i) ∈ index.contents.entries → atIndex v i) :
    ∀ iter refs out, nbe.region.plan_values_loop index iter mark refs = ok out →
      ∃ rest, out.val = refs.val ++ rest ∧
        List.Forall₂ (Planned mark atIndex) (iter.slice.val.drop iter.i) rest := by
  partial_induct nbe.region.plan_values_loop
  intro loop ih iter refs out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold core.slice.iter.IteratorSliceIter.next at step
  split at step
  · rename_i bound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨ref, planned, call⟩ := bind_eq_ok call
    obtain ⟨more, pushed, call⟩ := bind_eq_ok call
    obtain ⟨rest, eq, tail⟩ := ih _ _ _ call
    have lt : iter.i < iter.slice.val.length := by simpa [Slice.len] using bound
    rw [List.drop_eq_getElem_cons lt]
    refine ⟨ref :: rest, by rw [eq, vec_push pushed, List.append_assoc]; rfl, .cons ?_ tail⟩
    split at planned
    · cases Result.ok_injective planned
      exact ⟨by assumption, rfl⟩
    · obtain ⟨i, hit, planned⟩ := bind_eq_ok planned
      cases Result.ok_injective planned
      exact known _ _ (plan_index_mem hit)
  · rename_i done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    have endOfInput : iter.slice.val.length ≤ iter.i := by simpa [Slice.len] using done
    rw [List.drop_eq_nil_of_le endOfInput]
    exact ⟨[], (List.append_nil _).symm, .nil⟩

theorem plan_values {index : Index} {mark : Usize} {atIndex : nbe.V → Usize → Prop}
    {values : Slice nbe.V} {out : alloc.vec.Vec nbe.region.ValRef}
    (known : ∀ v i, (v, i) ∈ index.contents.entries → atIndex v i)
    (call : nbe.region.plan_values values mark index = ok out) :
    List.Forall₂ (Planned mark atIndex) values.val out.val := by
  unfold nbe.region.plan_values at call
  obtain ⟨iter, start, call⟩ := bind_eq_ok call
  cases Result.ok_injective start
  obtain ⟨_, eq, matches'⟩ := plan_values_loop known _ _ _ call
  rw [eq]
  exact matches'

def Resolved (installed : Slice nbe.V) : nbe.region.ValRef → nbe.V → Prop
  | .Pre v, w => v = w
  | .Plan i, w => installed.val[i.val]? = some w

theorem planned_resolved {mark : Usize} {atIndex : nbe.V → Usize → Prop} {installed : Slice nbe.V}
    {copy : nbe.V → nbe.V → Prop} {v w : nbe.V} {ref : nbe.region.ValRef}
    (kept : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (moved : ∀ x i y, atIndex x i → installed.val[i.val]? = some y → copy x y)
    (plan : Planned mark atIndex v ref) (read : Resolved installed ref w) : copy v w := by
  cases ref with
  | Pre x =>
    obtain ⟨lt, rfl⟩ := plan
    exact (show v = w from read) ▸ kept v lt
  | Plan i => exact moved v i w plan read

private theorem resolve_loop (installed : Slice nbe.V) :
    ∀ iter values out, nbe.region.resolve_values_loop installed iter values = ok out →
      ∃ rest, out.val = values.val ++ rest ∧ List.Forall₂ (Resolved installed) iter.val rest := by
  partial_induct nbe.region.resolve_values_loop
  intro loop ih iter values out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · rename_i empty
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    rw [empty]
    exact ⟨[], (List.append_nil _).symm, .nil⟩
  · rename_i ref tail cons
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨w, read, call⟩ := bind_eq_ok call
    obtain ⟨more, pushed, call⟩ := bind_eq_ok call
    obtain ⟨rest, eq, matches'⟩ := ih _ _ _ call
    rw [cons]
    refine ⟨w :: rest, by rw [eq, vec_push pushed, List.append_assoc]; rfl, .cons ?_ ?_⟩
    · cases ref with
      | Pre v => exact Result.ok_injective read
      | Plan i =>
        change Slice.index_usize installed i = ok w at read
        unfold Slice.index_usize at read
        cases hit : installed[i]? with
        | none => rw [hit] at read; exact absurd read (by simp)
        | some y =>
          rw [hit] at read
          cases Result.ok_injective read
          exact hit
    · simpa only [alloc.vec.Vec.from_val] using matches'

theorem resolve_values {installed : Slice nbe.V} {refs : alloc.vec.Vec nbe.region.ValRef}
    {out : alloc.vec.Vec nbe.V} (call : nbe.region.resolve_values refs installed = ok out) :
    List.Forall₂ (Resolved installed) refs.val out.val := by
  unfold nbe.region.resolve_values at call
  obtain ⟨iter, start, call⟩ := bind_eq_ok call
  cases Result.ok_injective start
  obtain ⟨_, eq, matches'⟩ := resolve_loop _ _ _ _ call
  rw [eq]
  exact matches'

theorem resolve_ordered {mark : Usize} {atIndex : nbe.V → Usize → Prop} {installed : Slice nbe.V}
    {copy : nbe.V → nbe.V → Prop} {xs : List nbe.V} {refs : List nbe.region.ValRef}
    {out : List nbe.V}
    (kept : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (moved : ∀ x i y, atIndex x i → installed.val[i.val]? = some y → copy x y)
    (plan : List.Forall₂ (Planned mark atIndex) xs refs)
    (resolved : List.Forall₂ (Resolved installed) refs out) : List.Forall₂ copy xs out := by
  suffices ∀ vs rs ws, List.Forall₂ (Planned mark atIndex) vs rs →
      List.Forall₂ (Resolved installed) rs ws → List.Forall₂ copy vs ws from
    this xs refs out plan resolved
  intro vs rs ws left
  induction left generalizing ws with
  | nil => intro right; cases right; exact .nil
  | cons h _ ih =>
    intro right
    cases right with
    | cons h' tail => exact .cons (planned_resolved kept moved h h') (ih _ tail)

/-- A successful resolution preserves the pointwise copy relation on the whole
vector, including duplicated references and mixed prefix/suffix dependencies. -/
theorem resolve_copies {mark : Usize} {atIndex : nbe.V → Usize → Prop} {installed : Slice nbe.V}
    {copy : nbe.V → nbe.V → Prop} {xs : List nbe.V} {refs : alloc.vec.Vec nbe.region.ValRef}
    {out : alloc.vec.Vec nbe.V}
    (kept : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (moved : ∀ x i y, atIndex x i → installed.val[i.val]? = some y → copy x y)
    (plan : List.Forall₂ (Planned mark atIndex) xs refs.val)
    (call : nbe.region.resolve_values refs installed = ok out) : List.Forall₂ copy xs out.val := by
  exact resolve_ordered kept moved plan (resolve_values call)

/-- Only the owner's live roots are returned to its caller. The remainder is
reserved for the retention hints and scratch entries. -/
theorem live_prefix {copy : nbe.V → nbe.V → Prop} {live extra output : List nbe.V}
    (h : List.Forall₂ copy (live ++ extra) output) :
    List.Forall₂ copy live (output.take live.length) ∧ List.Forall₂ copy extra (output.drop live.length) := by
  induction live generalizing output with
  | nil => exact ⟨.nil, h⟩
  | cons x xs ih =>
    cases h with
    | cons head tail =>
      obtain ⟨first, last⟩ := ih tail
      exact ⟨.cons head first, last⟩

/-- A plan stamp names an actual old edge. Neither the order of the work
list nor a retention hint needs to certify anything about that edge. -/
def Stamp (mark : Usize) (atIndex : nbe.V → Usize → Prop) (edge : nbe.V → nbe.V → Prop)
    (pair : Usize × nbe.region.ValRef) : Prop :=
  ∃ x y, edge x y ∧ atIndex x pair.1 ∧ Planned mark atIndex y pair.2

theorem plan_stamps {index : Index} {mark : Usize} {atIndex : nbe.V → Usize → Prop}
    {edge : nbe.V → nbe.V → Prop}
    (known : ∀ v i, (v, i) ∈ index.contents.entries → atIndex v i) :
    ∀ iter acc out, nbe.region.Engine.evacuate_loop1 iter mark index acc = ok out →
      (∀ pair ∈ iter.val, edge pair.1 pair.2) →
      (∀ pair ∈ acc.val, Stamp mark atIndex edge pair) →
      ∀ pair ∈ out.val, Stamp mark atIndex edge pair := by
  partial_induct nbe.region.Engine.evacuate_loop1
  intro loop ih iter acc out call pending stamps
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    exact stamps
  · rename_i pair tail cons
    obtain ⟨x, y⟩ := pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    rw [cons] at pending
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨target, ref, call⟩ := bind_eq_ok call
    obtain ⟨i, hit, call⟩ := bind_eq_ok call
    obtain ⟨more, pushed, call⟩ := bind_eq_ok call
    refine ih _ _ _ call (fun p h => pending p (List.mem_cons_of_mem _ (by simpa only [alloc.vec.Vec.from_val] using h))) ?_
    intro p mem
    rw [vec_push pushed, List.mem_append, List.mem_singleton] at mem
    rcases mem with prev | rfl
    · exact stamps _ prev
    refine ⟨x, y, pending _ List.mem_cons_self, known _ _ (plan_index_mem hit), ?_⟩
    split at ref
    · cases Result.ok_injective ref
      exact ⟨by assumption, rfl⟩
    · obtain ⟨j, hit', ref⟩ := bind_eq_ok ref
      cases Result.ok_injective ref
      exact known _ _ (plan_index_mem hit')

/-- The selected cache operation is determined by the reinstalled slot.
Its justification needs the old edge and both copy witnesses. -/
theorem reinstall_stamps {mark : Usize} {atIndex : nbe.V → Usize → Prop}
    {edge copy : nbe.V → nbe.V → Prop} {installed : alloc.vec.Vec nbe.V}
    {inv : nbe.Engine → Prop}
    (kept : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (moved : ∀ x i y, atIndex x i → installed.val[i.val]? = some y → copy x y)
    (write : ∀ e f a b v t slot, inv e → edge a b → copy a v → copy b t →
      e.s.vals.val[(UScalar.cast .Usize v).val]? = some slot → slot.whnf_or_domain = nbe.NONE →
      (match slot.val with
       | .Neutral _ _ => nbe.region.Engine.set_whnf e v t
       | _ => nbe.region.Engine.set_domain e v t) = ok f → inv f) :
    ∀ iter e out, nbe.region.Engine.reinstall_plan_loop1 iter e installed = ok out →
      inv e → (∀ pair ∈ iter.val, Stamp mark atIndex edge pair) → inv out := by
  partial_induct nbe.region.Engine.reinstall_plan_loop1
  intro loop ih iter e out call start valid
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    exact start
  · rename_i pair tail cons
    obtain ⟨i, target⟩ := pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    rw [cons] at valid
    obtain ⟨a, b, old, src, dst⟩ := valid _ List.mem_cons_self
    have rest : ∀ pair ∈ tail, Stamp mark atIndex edge pair :=
      fun pair h => valid pair (List.mem_cons_of_mem _ h)
    obtain ⟨v, read, call⟩ := bind_eq_ok call
    obtain ⟨t, read', call⟩ := bind_eq_ok call
    have source := moved a i v src (vec_index read)
    have result : copy b t := by
      refine planned_resolved (installed := alloc.vec.Vec.deref installed) kept (by simpa [alloc.vec.Vec.deref] using moved) dst ?_
      cases target with
      | Pre w => exact Result.ok_injective read'
      | Plan j => simpa [Resolved, alloc.vec.Vec.deref] using vec_index read'
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨slot, hit, call⟩ := bind_eq_ok call
    split at call
    · rename_i empty
      obtain ⟨_, cast, call⟩ := bind_eq_ok call
      cases Result.ok_injective cast
      obtain ⟨slot', hit', call⟩ := bind_eq_ok call
      rw [hit] at hit'
      cases Result.ok_injective hit'
      obtain ⟨flag, kind, call⟩ := bind_eq_ok call
      have update := fun f => write e f a b v t slot start old source result (vec_index hit) empty
      cases hv : slot.val <;> rw [hv] at kind update <;> cases Result.ok_injective kind <;>
        simp only [↓reduceIte, Bool.false_eq_true] at call <;>
        obtain ⟨f, applied, call⟩ := bind_eq_ok call <;> exact ih _ _ _ call (update f applied) (by simpa only [alloc.vec.Vec.from_val] using rest)
    · exact ih _ _ _ call start (by simpa only [alloc.vec.Vec.from_val] using rest)

/-- A fingerprint can select an existing hint. It cannot change the value
paired with that hint, even when two fingerprints collide. -/
private theorem redo_loop (seen : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (frame : nbe.region.RegionFrame) :
    ∀ iter roots pinned out keys,
      nbe.region.redo_roots_loop0 iter seen frame roots pinned = ok (out, keys) →
      ∃ kept : List (U64 × nbe.V), (∀ p ∈ kept, p ∈ iter.slice.val) ∧
        out.val = roots.val ++ kept.map Prod.snd ∧ keys.val = pinned.val ++ kept.map Prod.fst := by
  partial_induct nbe.region.redo_roots_loop0
  intro loop ih iter roots pinned out keys call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, next, call⟩ := bind_eq_ok call
  unfold core.slice.iter.IteratorSliceIter.next at next
  split at next
  · rename_i bound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨more, pushed, call⟩ := bind_eq_ok call
        obtain ⟨fps, recorded, call⟩ := bind_eq_ok call
        obtain ⟨kept, valid, eq, eq'⟩ := ih _ _ _ _ _ call
        refine ⟨iter.slice[iter.i]'bound :: kept, ?_, ?_, ?_⟩
        · intro p h
          rcases List.mem_cons.mp h with rfl | mem
          · exact List.getElem_mem _
          · exact valid _ mem
        · rw [eq, vec_push pushed, List.append_assoc]; rfl
        · rw [eq', vec_push recorded, List.append_assoc]; rfl
      · have recStep := ih _ _ _ _ _ call; exact recStep
    · have recStep := ih _ _ _ _ _ call; exact recStep
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨[], by simp, (List.append_nil _).symm, (List.append_nil _).symm⟩

theorem redo_roots {seen frame roots keys seen' out}
    (call : nbe.region.redo_roots seen frame roots = ok (keys, seen', out)) :
    ∃ kept : List (U64 × nbe.V), (∀ p ∈ kept, p ∈ frame.scratch.expensive_whnf.val) ∧
      out.val = roots.val ++ kept.map Prod.snd ∧ keys.val = kept.map Prod.fst := by
  unfold nbe.region.redo_roots at call
  obtain ⟨_, iter, call⟩ := bind_eq_ok call
  cases Result.ok_injective iter
  obtain ⟨⟨values, pinned⟩, selected, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨rfl, eq⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact redo_loop _ _ _ _ _ _ _ selected

theorem append_targets :
    ∀ iter roots out, nbe.region.Engine.transfer_region_loop0 iter roots = ok out →
      out.val = roots.val ++ (iter.slice.val.drop iter.i).map Prod.snd := by
  partial_induct nbe.region.Engine.transfer_region_loop0
  intro loop ih iter roots out call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, next, call⟩ := bind_eq_ok call
  unfold core.slice.iter.IteratorSliceIter.next at next
  split at next
  · rename_i bound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
    obtain ⟨more, pushed, call⟩ := bind_eq_ok call
    have lt : iter.i < iter.slice.val.length := by simpa [Slice.len] using bound
    rw [ih _ _ _ call, vec_push pushed, List.append_assoc, List.drop_eq_getElem_cons lt]
    rfl
  · rename_i done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
    cases Result.ok_injective call
    have le : iter.slice.val.length ≤ iter.i := by simpa [Slice.len] using done
    rw [List.drop_eq_nil_of_le le, List.map_nil, List.append_nil]

end Layered.Nbe.Physical.Region
