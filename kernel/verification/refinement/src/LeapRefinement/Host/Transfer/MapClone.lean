module

public import LeapRefinement.Models.Host
import all Aeneas.Std.Core.Core

/-!
# `storage.Map.clone` returns its argument

`alloc.sync.Arc.make_mut` (`models/KernelModel/Std.lean:923`) at `env.rs:860, 866, 892, 908` is no
host site: its reply is a function of the value, and the clone it may take is `Map::clone` on
`Map U32 (Arc Decl)` or `Map (Arc Str) U32`, which returns its argument over the linked
`HashMap::clone` and `HashSet::clone` models (`models/KernelModel/Collections.lean`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel

namespace Leap.Host.Transfer

theorem hashMap_clone_eq {K V S A : Type} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (cs : core.clone.Clone S) (ca : core.clone.Clone A)
    (hck : ∀ k, ck.clone k = Result.ok k) (hcv : ∀ v, cv.clone v = Result.ok v)
    (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca m = Result.ok m := by
  obtain ⟨⟨c', b'⟩, h, hc, -⟩ := Leap.Refinement.Models.hashMap_clone_spec ck cv cs ca hck hcv m
  obtain ⟨c, b⟩ := m
  simp only at hc
  subst hc
  exact h

theorem hashSet_clone_eq {T S A : Type} (ct : core.clone.Clone T) (cs : core.clone.Clone S)
    (ca : core.clone.Clone A) (hct : ∀ x, ct.clone x = Result.ok x)
    (s : std.collections.hash.set.HashSet T S A) :
    std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone ct cs ca s = Result.ok s := by
  unfold std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone
  rw [hashMap_clone_eq _ _ _ _ hct (fun _ => rfl), Std.bind_ok]

theorem vec_clone_builtin {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone (BuiltinClone T) v = Result.ok v := by
  unfold alloc.vec.CloneVec.clone
  have hsp := Slice.clone_spec (clone := (BuiltinClone T).clone) (s := v.slice) (fun _ _ => rfl)
  cases hs : Slice.clone (BuiltinClone T).clone v.slice using Result.cases with
  | ret s' =>
    rw [hs, WP.spec_ok] at hsp
    rw [← hsp]; simp
  | vis _ _ => rw [hs] at hsp; simp at hsp
  | div => rw [hs] at hsp; simp at hsp

/-- `Map::clone` with identity key and value clones is the map itself. -/
theorem map_clone_eq {K V : Type} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hck : ∀ k, ck.clone k = Result.ok k) (hcv : ∀ v, cv.clone v = Result.ok v)
    (m : Kernel.storage.Map K V) :
    Kernel.storage.Map.Insts.CoreCloneClone.clone ck cv m = Result.ok m := by
  unfold Kernel.storage.Map.Insts.CoreCloneClone.clone
  have hflat : core.option.Option.Insts.CoreCloneClone.clone
      (core.clone.CloneArc (Kernel.storage.FlatMap K V)) m.flat = Result.ok m.flat := by
    cases m.flat with
    | none => rfl
    | some x =>
      simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone]
  have hundo : core.option.Option.Insts.CoreCloneClone.clone
      (Kernel.storage.MapUndo.Insts.CoreCloneClone ck cv) m.undo = Result.ok m.undo := by
    cases m.undo with
    | none => rfl
    | some u =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone,
        Kernel.storage.MapUndo.Insts.CoreCloneClone.clone,
        lift, core.clone.impls.CloneUsize.clone, Std.bind_ok, vec_clone_builtin]
  rw [hflat, Std.bind_ok, hashMap_clone_eq _ _ _ _ hck hcv, Std.bind_ok,
    hashSet_clone_eq _ _ _ hck, Std.bind_ok, hundo, Std.bind_ok]

/-- `Arc::make_mut` backing lemma for `env.decls : Map U32 (Arc Decl)` (`env.rs:860, 892`). -/
theorem decl_map_clone_eq_self
    (m : storage.Map Std.U32 (alloc.sync.Arc env.Decl)) :
    storage.Map.Insts.CoreCloneClone.clone core.clone.CloneU32 (core.clone.CloneArc env.Decl) m =
      Result.ok m :=
  map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl) m

/-- `Arc::make_mut` backing lemma for `env.name_map : Map (Arc Str) U32` (`env.rs:866, 908`). -/
theorem name_map_clone_eq_self
    (m : storage.Map (alloc.sync.Arc Str) Std.U32) :
    storage.Map.Insts.CoreCloneClone.clone (core.clone.CloneArc Str) core.clone.CloneU32 m =
      Result.ok m :=
  map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl) m

end Leap.Host.Transfer
