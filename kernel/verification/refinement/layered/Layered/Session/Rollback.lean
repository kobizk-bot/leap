import Layered.Session.Transactions
import Layered.Check.MapFlat

/-!
# Idle maps and views across a rollback

Rolling back an idle map or idle module views to a checkpoint taken outside any module drops one empty checkpoint frame.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Rolling back idle views -/

/-- A finite map whose lookups all fail has no entries. -/
theorem fm_entries_nil {K V : Type} [DecidableEq K] {c : KernelModel.FiniteMap K V} (h : ∀ k, fmLook c k = none) :
    c.entries = [] := by
  cases hc : c.entries with
  | nil => rfl
  | cons p ps =>
    have := h p.1
    simp [fmLook, hc] at this

theorem MapIdle.rollback {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 m = Result.ok m') : MapIdle m' k := by
  have hj0 : Journaled m (List.replicate k (mapSnap m) ++ [mapSnap m]) := by
    rw [← List.replicate_succ']; exact h.2.2
  obtain ⟨hj, hs, hfl⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 hj0 hb
  have ho : overlay m' = overlay m := congrArg Prod.fst hs
  have hl : m'.len = m.len := congrArg Prod.snd hs
  have hget : ∀ n, lookupU32Key m' n = lookupU32Key m n := fun n =>
    map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32 ho hfl n
  refine ⟨?_, fun n => by rw [hget]; exact h.2.1 n, by rw [hs]; exact hj⟩
  have h0 := h.1
  unfold mapLen storage.Map.impl.len at h0 ⊢
  rw [hfl]
  cases hf : m.flat with
  | some _ =>
    simp only [hf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [hl]; exact h0
  | none =>
    simp only [hf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      std.collections.hash.map.HashMap.len] at h0 ⊢
    have hlen0 : m.«local».contents.entries = [] := by
      have := congrArg UScalar.val (Result.ok_injective h0)
      simpa using this
    have hlk : fmLook m'.«local».contents = fmLook m.«local».contents := congrArg Prod.fst ho
    have hnil : m'.«local».contents.entries = [] := by
      apply fm_entries_nil
      intro q
      rw [hlk]
      simp [fmLook, hlen0]
    simp only [hnil, List.length_nil]
    rfl
theorem owner_rollback_idle {o o' : storage.packed.OwnerMap} {u : storage.packed.OwnerUndo} {k : Nat}
    (hu : o.undo = some u) (he : u.entries.val = []) (hc : u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize))
    (h : storage.packed.OwnerMap.rollback o = Result.ok o') :
    o'.base = o.base ∧ o'.«local» = o.«local» ∧ o'.len = 0#usize ∧
      match o'.undo with
      | none => k = 0
      | some u' => 0 < k ∧ u'.entries.val = [] ∧ u'.checkpoints.val = List.replicate k (0#usize, 0#usize) := by
  unfold storage.packed.OwnerMap.rollback at h
  rw [hu] at h
  simp only at h
  obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho1⟩ := vec_pop_last hp
  rw [hc, List.replicate_succ', List.getLast?_concat] at ho1
  rw [hc, List.replicate_succ', List.dropLast_concat] at hv
  subst ho1
  obtain ⟨⟨mk, oldLen⟩, hexp, h⟩ := bind_eq_ok h
  simp only [core.option.Option.expect, ofOption] at hexp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hexp).symm
  obtain ⟨⟨hm, ou⟩, hl, h⟩ := bind_eq_ok h
  rw [storage.packed.OwnerMap.rollback_loop.eq_def] at hl
  simp only [alloc.vec.Vec.len, he] at hl
  have hlt : ¬ (Usize.ofNatCore ([] : List (U32 × Option (U32 × U32))).length (by simp) > 0#usize) := by
    simp
  simp only [List.length_nil] at hl
  split at hl
  · rename_i hgt; exact absurd hgt (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      exact hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_, he, hv⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      omega

/-- Rolling back idle views to a mark outside any module drops one empty checkpoint. -/
theorem ViewsIdle.rollback {inp : parse.Input} {k : Nat} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.rollback inp.views t ev mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  unfold parse.views.ModuleViews.rollback at hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨closures, hclosures, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨_, _, _⟩, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨v1, v2, _⟩, hv12, hb⟩ := bind_eq_ok hb
  have hpd : v2.val = [] := by
    split at hv12
    · obtain ⟨_, _, hv12⟩ := bind_eq_ok hv12
      obtain ⟨v4, hv4, hv12⟩ := bind_eq_ok hv12
      cases Result.ok_injective hv12
      unfold alloc.vec.Vec.clear at hv4
      cases Result.ok_injective hv4
      rfl
    · cases Result.ok_injective hv12
      exact h.partialDefs
  obtain ⟨self1, hcv, hb⟩ := bind_eq_ok hb
  have hlocal : mapLen inp.views.«local» = Result.ok 0#usize := h.localMap.1
  have hminted : mapLen inp.views.minted = Result.ok 0#usize := h.minted.1
  unfold parse.views.ModuleViews.clear_view at hcv
  simp only [hlocal, hminted, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcv
  obtain ⟨md, hmd, hcv⟩ := bind_eq_ok hcv
  obtain ⟨_, mintedAt, hcv⟩ := bind_eq_ok hcv
  cases Result.ok_injective hcv
  simp only [hm, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
  cases Result.ok_injective hb
  obtain ⟨mintedEmpty, -⟩ := mapEmpty_default mintedAt
  obtain ⟨hmdE, -⟩ := mapEmpty_default hmd
  have hou := h.ownerUndo
  cases hu : inp.views.owners.undo with
  | none =>
    rw [hu] at hou
    omega
  | some u =>
    rw [hu] at hou
    obtain ⟨-, he, hc⟩ := hou
    obtain ⟨hob, hol, holen, hundo⟩ := owner_rollback_idle hu he hc hom
    exact ⟨h.root, rfl, ⟨hmdE.len, hmdE.get⟩, ⟨mintedEmpty.len, mintedEmpty.get⟩, h.copies.rollback hm3, h.copyOf.rollback hm4,
      by rw [hob]; exact h.ownerBase, by rw [hol]; exact h.ownerEntries, holen,
      owner_idle_len (by rw [hob]; exact h.ownerBase) (by rw [hol]; exact h.ownerEntries),
      owner_idle_get (by rw [hob]; exact h.ownerBase) (by rw [hol]; exact h.ownerEntries), hpd, hundo,
      base_truncate_unpacked hclosures h.closuresUnpacked.1 h.closuresUnpacked.2⟩
end Layered.Session
