import Layered.Check.HasOcc
import Layered.Check.Iter

/-!
# A Constructor's Written Result

`inductive::ind_app` (`inductive.rs:206-232`) reads a written application as one of the block's
types at the block's levels, applied to the given parameters and then to indices free of the block's
types (lab/ideas/kernel-soundness/inductive-admission.md §4).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- `inductive::ind_app` (`inductive.rs:206-232`): an accepted read of `e` as the block type
`inds[i]` gives the decoded head, levels and arity, the parameter arguments are the given parameter
handles, and the index arguments, which it returns, have no occurrence of the block's types. -/
private theorem forall2_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {y : β}, List.Forall₂ R xs ys → y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, _, .nil, h => by cases h
  | _, _, _, .cons hr hrest, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨x, hx, hrx⟩ := forall2_mem_right hrest h
      exact ⟨x, .tail _ hx, hrx⟩

private theorem slice_index_from {s s' : Slice U32} {k : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s { start := k } =
      Result.ok s') : s'.val = s.val.drop k.val := by
  simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h; simp [Slice.drop]
  · simp at h

theorem ind_app_some {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {i : Usize} {idxs : alloc.vec.Vec U32} {raw : RawTerm}
    (hw : TermStoreWF ck.en.t.scope) (hr : RawTermDenotes (termCell ck.en.t.scope) e raw)
    (h : inductive.ind_app ck e inds params levels = Result.ok (some (i, idxs), ck')) :
    ck' = ck ∧ ∃ ind, inds.val[i.val]? = some ind ∧
      (RawTerm.spine raw).1 = .const ind.d.name levels.val ∧
      (RawTerm.spine raw).2.length = params.val.length + ind.indices.val ∧
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) params.val
        ((RawTerm.spine raw).2.take params.val.length) ∧
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) idxs.val
        ((RawTerm.spine raw).2.drop params.val.length) ∧
      ∃ ns : Slice U32, ns.val = inds.val.map (·.d.name) ∧
        ∀ r ∈ (RawTerm.spine raw).2.drop params.val.length,
          ¬ Occ ns.val
            (inductive.literal_has_occ ck.en.env (Array.to_slice term.NAT_LITERAL_NAMES) ns = Result.ok true)
            (inductive.literal_has_occ ck.en.env (Array.to_slice term.STRING_LITERAL_NAMES) ns
              = Result.ok true) r := by
  unfold inductive.ind_app at h
  obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
  obtain ⟨hargsOK, hfh, hfargs⟩ := terms_spine_spec hw.packed hw.extra hr hsp
  simp only [Aeneas.Std.uncurry_apply_pair, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift,
    bind_ok] at h
  obtain ⟨nv, hn, h⟩ := bind_eq_ok h
  obtain ⟨n, hcf⟩ := rawTermDenotes_cell hfh
  have hnv := view_node_cell hw.packed hw.extra hn hcf
  cases nv with
  | Const n1 empty =>
    obtain ⟨packed, ls, us, hp, hls, hus, rfl, hemp⟩ := hnv
    dsimp only at h
    simp only [core.slice.Slice.iter, bind_ok] at h
    obtain ⟨⟨o, it1⟩, hpos, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective h)).1
    | some val =>
    dsimp only at h
    obtain ⟨ind, hind, hname⟩ : ∃ x, inds.val[val.val]? = some x ∧ x.d.name = n1 := by
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position StdModel.position at hpos
      obtain ⟨x, -, hx, hQ⟩ := position_some (Q := fun x : inductive.Ind => x.d.name = n1) (p0 := n1)
        slice_pops (fun x b p' hx => by
          simp only [inductive.ind_app.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut] at hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
          exact ⟨rfl, fun hb => of_decide_eq_true hb⟩) _ _ _ _ _ hpos rfl (by simp [sliceRest])
      exact ⟨x, by simpa [sliceRest] using hx, hQ⟩
    obtain ⟨matched, hm, h⟩ := bind_eq_ok h
    have hmatch : matched = true := by
      by_contra hfalse
      simp only [hfalse, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    simp only [hmatch, ↓reduceIte] at h
    rw [hmatch] at hm
    have hlv : UniverseArgs.toList us = levels.val := by
      rw [universeArgsOfList_toList hus]
      by_cases he : empty = true
      · simp only [he, ↓reduceIte, core.slice.Slice.is_empty] at hm
        rw [hemp he]
        have hlen : levels.val.length = 0 := by
          simpa [Slice.length] using Result.ok_injective hm
        exact (List.length_eq_zero_iff.mp hlen).symm
      · simp only [he] at hm
        obtain ⟨source, hsource, hcmp⟩ := with_const_universe_args_spec hw hp hls hm
        rw [← hsource]
        apply slice_u32_ne_false
        change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 source levels = Result.ok true at hcmp
        change (do
          let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 source levels
          Result.ok (!b)) = Result.ok false
        simp only [hcmp, bind_ok, Bool.not_true]
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hs2v := args_deref hargsOK hs2
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4' : inds.val[val.val]? = some i4 := Leap.Refinement.Levels.slice_index_val hi4
    rw [hind] at hi4'
    cases hi4'
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    rename_i hlen
    have hlen5 : s2.val.length = (params.len.wrapping_add ind.indices).val := by
      simpa using hlen
    rw [hs2, bind_ok] at h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hs3Spec : s3.val = s2.val.take params.val.length ∧ params.val.length ≤ s2.val.length := by
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
        core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs3
      split at hs3
      · rename_i hbound
        cases Result.ok_injective hs3
        exact ⟨by simp [List.slice, Slice.len], by simpa [Slice.len] using hbound⟩
      · simp at hs3
    obtain ⟨hs3v, paramsFit⟩ := hs3Spec
    have hlenv : (argsVal args).length = params.val.length + ind.indices.val := by
      rw [← hs2v, hlen5]
      exact Leap.Refinement.Models.usize_wrapping_add_val_of_le _ _ (hlen5 ▸ paramsFit)
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    rename_i hb1f
    have hpv : s3.val = params.val :=
      slice_u32_ne_false (by rw [← (show b1 = false by simpa using hb1f)]; exact hb1)
    simp only [core.iter.traits.iterator.Iterator.map.default, bind_ok] at h
    obtain ⟨names, hnames, h⟩ := bind_eq_ok h
    have hnv : names.val = inds.val.map (·.d.name) := by
      unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
        alloc.vec.FromIteratorVec.from_iter at hnames
      simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hnames
      obtain ⟨l, hl, hnames⟩ := bind_eq_ok hnames
      have hl' := iterToList_spec (map_pops
        (f := inductive.ind_app.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
        (g := fun _ (x : inductive.Ind) => x.d.name)
        (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
          (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
      split at hnames
      · cases Result.ok_injective hnames
        rw [alloc.vec.Vec.from_val, hl']
        simp [sliceRest]
      · simp at hnames
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    have hs4v := slice_index_from hs4
    obtain ⟨⟨b2, it2⟩, hany, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    rename_i hb2f
    have hb2 : b2 = false := by simpa using hb2f
    subst hb2
    have hocc : ∀ x ∈ s4.val, inductive.has_occ ck.en.t ck.en.env x
        (alloc.vec.Vec.deref names) = ok false := by
      intro x hx
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at hany
      exact any_false (Q := fun x => inductive.has_occ ck.en.t ck.en.env x
          (alloc.vec.Vec.deref names) = ok false) (p0 := (ck.en.t, ck.en.env, names))
        slice_pops (fun x b p' hx => by
          simp only [inductive.ind_app.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut,
            Aeneas.Std.uncurry_apply_pair] at hx
          obtain ⟨b', hb', hx⟩ := bind_eq_ok hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
          exact ⟨rfl, fun hb => hb ▸ hb'⟩) _ _ _ hany rfl x (by simpa [sliceRest] using hx)
    obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
    have hs5v := slice_index_from hs5
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hvv : v.val = s5.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s5 (fun _ _ => rfl)
      rw [hv, WP.spec_ok] at hsp
      rw [hsp]; rfl
    obtain ⟨hpair, hck⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
    have hsh : (RawTerm.spine raw).1 = .const ind.d.name levels.val := by
      have hrawHead := raw_inv hcf hfh
      change (RawTerm.spine raw).1 = .const n1 (UniverseArgs.toList us) at hrawHead
      simpa only [hname, hlv] using hrawHead
    refine ⟨hck.symm, ind, hind, hsh, by rw [← hfargs.length_eq]; exact hlenv, ?_, ?_,
      alloc.vec.Vec.deref names, by simp [alloc.vec.Vec.deref, hnv], fun r hr' => ?_⟩
    · have ht := List.forall₂_take params.val.length hfargs
      rw [← hs2v, ← hs3v, hpv] at ht
      exact ht
    · rw [hvv, hs5v, hs2v]; exact List.forall₂_drop _ hfargs
    · have hd := List.forall₂_drop params.val.length hfargs
      obtain ⟨x, hx, hrx⟩ := forall2_mem_right hd hr'
      have hx' : x ∈ s4.val := by rw [hs4v, hs2v]; exact hx
      exact has_occ_false hw hrx (hocc x hx')
  | _ => dsimp only at h; cases (Prod.mk.inj (Result.ok_injective h)).1


end Layered.Check
