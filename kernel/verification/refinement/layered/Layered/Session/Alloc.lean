import Layered.Session.Core
import Layered.Check.MapFlat

/-!
# The physical core at allocation

A fresh input satisfies `InputCore` with no rows and no open frames: its environment holds only the root name, its term arena is empty and its level arena holds only `Zero`, its module views and fingerprint caches are empty, and no table is packed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

private theorem arena_default_inMemory {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ arenaLen a = 0 ∧ (∀ i, arenaCell a i = none) ∧ a.base.flat = none := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have hlen : arenaLen {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } = 0 := by
    simp [arenaLen, alloc.sync.Arc.new, alloc.vec.Vec.new]
  have hwf : InMemoryArenaWF {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } :=
    ⟨rfl, by simp [alloc.sync.Arc.new, alloc.vec.Vec.new], by rw [hlen]; omega⟩
  refine ⟨hwf, hlen, fun i => ?_, rfl⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.sync.Arc.new, alloc.vec.Vec.new]

theorem arena_default_empty {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    ArenaWF a ∧ arenaLen a = 0 ∧ ∀ i, arenaCell a i = none := by
  obtain ⟨hwf, hlen, hnone, -⟩ := arena_default_inMemory h
  exact ⟨ArenaWF.of_inMemory hwf, hlen, hnone⟩

theorem terms_new_map_flat {t : term.Terms} (ht : term.Terms.new = Result.ok t) :
    t.u.map.base.flat = none := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  iterate 3 obtain ⟨_, _, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  unfold term.Universes.Insts.CoreDefaultDefault.default at hu
  obtain ⟨a, _, hu⟩ := bind_eq_ok hu
  obtain ⟨i, hi, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨_, u'⟩, hlv, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  rw [universes_level_flat hlv]
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at hi
  obtain ⟨m, hm, hi⟩ := bind_eq_ok hi
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  exact (mapEmpty_default hm).1.1

theorem owner_default_idle {o : storage.packed.OwnerMap}
    (h : storage.packed.OwnerMap.Insts.CoreDefaultDefault.default = Result.ok o) :
    o.base = none ∧ o.«local».contents.entries = [] ∧ o.len = 0#usize ∧ o.undo = none := by
  unfold storage.packed.OwnerMap.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hb hu
  cases Result.ok_injective hb
  cases Result.ok_injective hu
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem owner_idle_len {o : storage.packed.OwnerMap} (hb : o.base = none)
    (he : o.«local».contents.entries = []) : storage.packed.OwnerMap.impl.len o = Result.ok 0#usize := by
  unfold storage.packed.OwnerMap.impl.len
  simp only [core.option.Option.is_none, hb, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len, he]
  rfl

theorem owner_idle_get {o : storage.packed.OwnerMap} (hb : o.base = none)
    (he : o.«local».contents.entries = []) (n : U32) :
    storage.packed.OwnerMap.lookup_entry o n = Result.ok none := by
  unfold storage.packed.OwnerMap.lookup_entry
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [he, hb, core.option.Option.as_ref]

/-- Default module views mask no partial definition. -/
theorem views_default_partial {mv : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok mv) :
    mv.partial_definitions.val = [] := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at h
  iterate 18 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv2
  cases Result.ok_injective hv2
  rfl

theorem views_default_idle {mv : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok mv) :
    mv.current = none ∧ MapEmpty mv.«local» ∧ MapEmpty mv.minted ∧
    MapEmpty mv.copies ∧ mv.copies.undo = none ∧ MapEmpty mv.copy_of ∧ mv.copy_of.undo = none ∧
    mv.owners.base = none ∧ mv.owners.«local».contents.entries = [] ∧ mv.owners.len = 0#usize ∧
    mv.owners.undo = none := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨om, hom, h⟩ := bind_eq_ok h
  iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨_, copyOfAt, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨_, localAt, h⟩ := bind_eq_ok h
  obtain ⟨_, mintedAt, h⟩ := bind_eq_ok h
  iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
  cases Result.ok_injective ho
  obtain ⟨copyEmpty, copyUndo⟩ := mapEmpty_default copyOfAt
  obtain ⟨hm4E, hm4U⟩ := mapEmpty_default hm4
  obtain ⟨hob, hol, hon, hou⟩ := owner_default_idle hom
  exact ⟨rfl, (mapEmpty_default localAt).1, (mapEmpty_default mintedAt).1, hm4E, hm4U, copyEmpty, copyUndo, hob, hol, hon, hou⟩

theorem anonymous_not_fixed : Lean.Name.anonymous ∉ fixedSpellings := by
  simp [fixedSpellings]

end Layered.Session
