module

public import LeapRefinement.Image.WriterSource
public import LeapRefinement.Models.Host

/-!
# An uncached read is the arena's cell

Under the arena's layout, the family premises of its cache and the validity of a prefix record's
page, the entry `Arena::get_uncached` reads is the cell `arenaCell` reads (`uncached_agrees`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement Leap.Refinement.Models Leap.Refinement.Fixpoint

theorem arenaCell_of_try_get {T : Type} [ArenaRecord T] {a : Kernel.verified_arena.Arena T} {i : Usize} {v : T}
    (h : Kernel.verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok (some v)) :
    arenaCell a i.val = some v := by
  unfold arenaCell
  have hi : i.val ≤ Usize.max := by scalar_tac
  simp only [hi, ↓reduceDIte]
  have hidx : Usize.ofNatCore i.val (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega) = i := by
    apply UScalar.eq_of_val_eq; simp
  rw [hidx]
  have hex : ∃ o : Option T, Kernel.verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok o := ⟨_, h⟩
  simp only [hex, ↓reduceDIte]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans h)

/-- Every cache of one `Pages.new` family reads the family's image. -/
theorem pagesHandle_image {T : Type} {inst : Kernel.storage.PageRecord T}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize} {p : Kernel.storage.page_cache.Pages T}
    (h : PagesHandle inst image len p) : (alloc.sync.Arc.deref p.cache).image = image := by
  induction h with
  | new hp =>
    unfold Kernel.storage.page_cache.Pages.new at hp
    obtain ⟨c, hc, hp⟩ := bind_eq_ok hp
    simp only [lift, Std.bind_ok] at hp
    cases Result.ok_injective hp
    unfold Kernel.storage.page_cache.Cache.new at hc
    obtain ⟨_, -, hc⟩ := bind_eq_ok hc
    obtain ⟨_, -, hc⟩ := bind_eq_ok hc
    unfold Kernel.storage.page_cache.Cache.new_empty at hc
    iterate 7 obtain ⟨_, -, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    rfl
  | share _ hq ih =>
    unfold Kernel.storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
      Kernel.storage.page_cache.Pages.share at hq
    simp only [lift, alloc.sync.Arc.clone, Std.bind_ok] at hq
    cases Result.ok_injective hq
    exact ih
  | renewed _ hq ih =>
    unfold Kernel.storage.page_cache.Pages.renewed at hq
    simp only [lift, alloc.sync.Arc.clone, Std.bind_ok] at hq
    obtain ⟨c2, hc2, hq⟩ := bind_eq_ok hq
    cases Result.ok_injective hq
    unfold Kernel.storage.page_cache.Cache.new_empty at hc2
    iterate 7 obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
    cases Result.ok_injective hc2
    exact ih
  | trim _ hq ih =>
    unfold Kernel.storage.page_cache.Pages.trim at hq
    simp only [alloc.sync.Arc.get_mut.eq_source, alloc.sync.Arc.get_mut.source, Std.bind_ok] at hq
    obtain ⟨c1, hc1, hq⟩ := bind_eq_ok hq
    cases Result.ok_injective hq
    unfold Kernel.storage.page_cache.Cache.trim at hc1
    iterate 4 obtain ⟨_, -, hc1⟩ := bind_eq_ok hc1
    obtain ⟨_, -, hc1⟩ := bind_eq_ok hc1
    cases Result.ok_injective hc1
    exact ih

/-- An uncached decode in a cache of one family is the family's decoding. -/
theorem decode_uncached_eq {T : Type} {inst : Kernel.storage.PageRecord T}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize} {p : Kernel.storage.page_cache.Pages T}
    (h : PagesHandle inst image len p) (i : Usize) :
    Kernel.storage.page_cache.Pages.decode_uncached inst p i = inst.decode image i := by
  unfold Kernel.storage.page_cache.Pages.decode_uncached Kernel.storage.page_cache.Cache.decode_uncached
  simp only [lift, Std.bind_ok]
  rw [← pagesHandle_image h]
  rfl

theorem uncached_agrees : UncachedAgrees := by
  intro T _ image len a i v hwf hprov hret hreads hpage hu
  apply arenaCell_of_try_get
  obtain ⟨er, hg, ha⟩ := hu
  unfold Kernel.storage.producer.Arena.get_uncached at hg
  simp only [Kernel.verified_arena.Arena.base_len, Kernel.verified_arena.Arena.impl.base, lift,
    alloc.sync.Arc.deref, Std.bind_ok, Kernel.storage.Base.impl.len] at hg
  unfold Kernel.verified_arena.Arena.try_get Kernel.storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, Std.bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val]
  have hsize : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hiv : i.val ≤ Usize.max := by scalar_tac
  have hlv : a.base.len.val ≤ Usize.max := by scalar_tac
  have hb := hwf.bounded
  split at hg
  · rename_i hlt
    have hlt : i.val < a.base.len.val := hlt
    have hwrap : (core.num.Usize.wrapping_sub i a.base.len).val = i.val + (Usize.max + 1) - a.base.len.val := by
      rw [core.num.Usize.wrapping_sub_val_eq, hsize]
      rw [show i.val + (Usize.max + 1 - a.base.len.val) = i.val + (Usize.max + 1) - a.base.len.val by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have htail : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none :=
      List.getElem?_eq_none (by rw [hwrap]; omega)
    unfold Kernel.storage.producer.Base.get_uncached at hg
    simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, Std.bind_ok] at hg
    split at hg
    · rename_i hnone
      simp only [htail]
      cases hfl : a.base.flat with
      | none =>
        simp only [hfl, core.option.Option.as_ref, core.option.Option.expect, ofOption, Std.bind_ok] at hg
        simp at hg
      | some fl =>
        simp only [hfl, core.option.Option.as_ref, core.option.Option.expect, ofOption, Std.bind_ok] at hg
        split at hg
        · rename_i hge
          obtain ⟨o2, ho2, hg⟩ := bind_eq_ok hg
          cases o2 with
          | none => simp at hg
          | some t =>
            simp only [Std.bind_ok] at hg
            cases Result.ok_injective hg
            simp only [Kernel.storage.producer.EntryRef.as_ref] at ha
            cases Result.ok_injective ha
            exact ho2
        · rename_i hp
          cases hpg : fl.pages with
          | none =>
            simp only [hpg] at hg
            simp at hg
          | some p =>
            simp only [hpg, Std.bind_ok] at hg
            obtain ⟨t, ht, hg⟩ := bind_eq_ok hg
            cases Result.ok_injective hg
            simp only [Kernel.storage.producer.EntryRef.as_ref] at ha
            cases Result.ok_injective ha
            have hpl : i.val < fl.prefix_len.val := by
              have : ¬ i ≥ fl.prefix_len := hp
              rw [ge_iff_le, UScalar.le_equiv] at this
              omega
            have hsl := hwf.sealed fl hfl
            obtain ⟨pageLen, hpageLen, hpos, hil, hw, vs, hvs⟩ := hpage fl hfl hpl
            have hh := hprov fl p hfl hpg
            rw [decode_uncached_eq hh] at ht
            have hget := (get_eq_ok_iff hpageLen hpos (hret p hh) (hreads p hh) i hil hw _).mpr ⟨⟨vs, hvs⟩, ht⟩
            unfold Kernel.storage.Base.get_packed
            simp only [core.option.Option.as_ref, hfl, Std.bind_ok]
            have hns : ¬ i ≥ fl.sealed_len := by
              intro hc; have : fl.sealed_len.val ≤ i.val := hc; omega
            have hpl' : i < fl.prefix_len := hpl
            simp only [hns, ↓reduceIte, hpl', hpg, hget, Std.bind_ok]
    · rename_i value hsome
      cases Result.ok_injective hg
      simp only [Kernel.storage.producer.EntryRef.as_ref] at ha
      cases Result.ok_injective ha
      simp only [hsome]
  · rename_i hge
    have hge' : a.base.len.val ≤ i.val := Nat.le_of_not_lt hge
    obtain ⟨t, ht, hg⟩ := bind_eq_ok hg
    cases Result.ok_injective hg
    simp only [Kernel.storage.producer.EntryRef.as_ref] at ha
    cases Result.ok_injective ha
    unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Kernel.verified_arena.Arena.get at ht
    simp only [alloc.sync.Arc.deref, lift, Std.bind_ok] at ht
    obtain ⟨o, ho, ht⟩ := bind_eq_ok ht
    cases o with
    | none => simp [core.option.Option.expect, ofOption] at ht
    | some t' =>
      simp only [core.option.Option.expect, ofOption] at ht
      cases Result.ok_injective ht
      unfold Kernel.storage.Base.get_with_tail at ho
      simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, Std.bind_ok, lift] at ho
      exact ho

end Leap.Image
