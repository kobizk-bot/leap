module

public import LeapRefinement.Decode
public import LeapRefinement.Models.Host
public import LeapRefinement.Host.PageLayout

/-!
# Page-cache source-device pinning (`arenaCell` pinning lemma)

On the source side, `OnceLock.{new, get_or_init, get_mut, take}` and `Mutex.{new, lock}` in
`generated/Kernel/FunsExternal.lean` are untrusted proof devices banned from every generated body
core and arm equation. `arenaCell` (`LeapRefinement.Decode`, through `verified_arena.Arena.try_get`
on a packed base) is the one end-statement definition that reaches these devices.

This file proves, with zero sorries and zero assumptions on the host cells:
- `cache_new_layoutOK` and `pages_new_layoutOK`: every `Cache.new` / `Pages.new` satisfies
  `CacheLayoutOK` (empty `parked` map in `residents.init` and exact `div_ceil` page/superblock
  counts).
- `pages_get_eq_decode`: whenever `Pages.get` returns `ok v` on a cache with empty `parked` map,
  `PageRecord.decode` on the backing `flat.Image` returns `ok v` (unconditionally, with no
  assumption on `decoded_bytes`).
- `pages_get_of_decode`: conversely, when `CacheLayoutOK` holds, `i < len`, `page_start + pageLen` is
  representable, every entry of `i`'s page decodes, and `PageRecord.decoded_bytes` returns on
  slices of decoded elements, `Pages.get` returns `ok (f i.val)`.
- `arenaCell_packed_eq_of_some` and `arenaCell_packed_eq_decode`: the corresponding soundness and
  pinning equalities for `arenaCell` on a packed `verified_arena.Arena`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Leap.Host.Transfer

theorem usize_max_lt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private lemma usize_size_eq : UScalar.size UScalarTy.Usize = Usize.max + 1 := by
  simp only [UScalar.size, Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private lemma usize_val_le_max (x : Usize) : x.val ≤ Usize.max := by
  have := x.hBounds
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at this ⊢
  omega

private lemma usize_mod_val (x y : Usize) (hy : y.val ≠ 0) :
    ∃ r : Usize, x % y = ok r ∧ r.val = x.val % y.val := by
  have hsp := UScalar.rem_spec (x := x) (y := y) hy
  cases hr : x % y using Result.cases with
  | ret r =>
    rw [hr, WP.spec_ok] at hsp
    exact ⟨r, rfl, hsp⟩
  | vis _ _ => rw [hr] at hsp; simp at hsp
  | div => rw [hr] at hsp; simp at hsp

private lemma usize_div_val (x y : Usize) (hy : y.val ≠ 0) :
    ∃ q : Usize, x / y = ok q ∧ q.val = x.val / y.val :=
  UScalar.div_spec (x := x) (y := y) hy

private lemma usize_wrapping_mul_val (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    (Usize.wrapping_mul x y).val = x.val * y.val := by
  have hs := usize_size_eq
  rw [Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

private lemma usize_wrapping_add_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  have hs := usize_size_eq
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

private lemma usize_wrapping_sub_val (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  have hs := usize_size_eq
  have hxb := usize_val_le_max x
  have hyb := usize_val_le_max y
  rw [Usize.wrapping_sub_val_eq]
  have h1 : x.val + (UScalar.size UScalarTy.Usize - y.val) =
      UScalar.size UScalarTy.Usize + (x.val - y.val) := by omega
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private lemma usize_wrapping_sub_underflow (x y : Usize) (h : x.val < y.val) :
    (Usize.wrapping_sub x y).val = Usize.max + 1 - (y.val - x.val) := by
  have hs := usize_size_eq
  have hyb := usize_val_le_max y
  rw [Usize.wrapping_sub_val_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma usize_min_val (x y : Usize) :
    (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases hlt : y < x
  · simp only [hlt, ↓reduceIte]
    have : y.val < x.val := hlt
    omega
  · simp only [hlt, ↓reduceIte]
    have : x.val ≤ y.val := Nat.le_of_not_lt hlt
    omega

private lemma super_pages_val : storage.page_cache.SUPER_PAGES.val = 64 := by
  unfold storage.page_cache.SUPER_PAGES; decide

private lemma usize_div_ne_zero {x d q : Usize} (h : x / d = ok q) : d.val ≠ 0 := by
  intro hz
  have h0 : d = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
  rw [h0] at h
  simp [HDiv.hDiv, UScalar.div] at h

private lemma div_ceil_val {x d q : Usize}
    (h : core.num.Usize.div_ceil x d = ok q) :
    0 < d.val ∧ q.val = (x.val + d.val - 1) / d.val := by
  unfold core.num.Usize.div_ceil at h
  obtain ⟨quot, hquot, h⟩ := bind_eq_ok h
  obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
  have hdnz : d.val ≠ 0 := usize_div_ne_zero hquot
  have hdpos : 0 < d.val := Nat.pos_of_ne_zero hdnz
  obtain ⟨q', hq', hqval⟩ := usize_div_val x d hdnz
  obtain ⟨r', hr', hrval⟩ := usize_mod_val x d hdnz
  rw [hquot] at hq'; cases Result.ok_injective hq'
  rw [hrem] at hr'; cases Result.ok_injective hr'
  have hdm := Nat.div_add_mod x.val d.val
  have hrmlt : x.val % d.val < d.val := Nat.mod_lt x.val hdpos
  by_cases hz : rem = 0#usize
  · rw [ite_eq_left hz] at h
    cases Result.ok_injective h
    have hrv : x.val % d.val = 0 := by rw [← hrval, hz]; decide
    have hx : x.val + d.val - 1 = (d.val - 1) + d.val * (x.val / d.val) := by omega
    rw [hx, Nat.add_mul_div_left _ _ hdpos, Nat.div_eq_of_lt (by omega)]
    exact ⟨hdpos, by omega⟩
  · rw [ite_eq_right hz] at h
    have hrv : x.val % d.val ≠ 0 := by
      intro h0
      apply hz
      apply UScalar.eq_of_val_eq
      have : (0#usize : Usize).val = 0 := by decide
      omega
    have hdge2 : 2 ≤ d.val := by
      by_contra hlt
      have : d.val = 1 := by omega
      rw [this, Nat.mod_one] at hrv
      exact hrv rfl
    have h2le : 2 ≤ Usize.max := by
      simp only [Usize.max, Usize.numBits]
      cases System.Platform.numBits_eq <;> simp_all
    have hxb := usize_val_le_max x
    have hqle : x.val / d.val ≤ x.val / 2 := Nat.div_le_div_left hdge2 (by omega)
    have h1v : (1#usize : Usize).val = 1 := by decide
    have hmax_eq : UScalar.max UScalarTy.Usize = Usize.max := by
      simp only [UScalar.max, Usize.max, UScalarTy.numBits, Usize.numBits]
    have hsum : quot.val + (1#usize : Usize).val ≤ UScalar.max UScalarTy.Usize := by
      rw [hmax_eq, hqval, h1v]; omega
    have hsp := UScalar.add_spec (x := quot) (y := 1#usize) hsum
    rw [h, WP.spec_ok] at hsp
    have hx : x.val + d.val - 1 = (x.val % d.val - 1) + d.val * (x.val / d.val + 1) := by
      have : d.val * (x.val / d.val + 1) = d.val * (x.val / d.val) + d.val := Nat.mul_succ _ _
      omega
    rw [hx, Nat.add_mul_div_left _ _ hdpos, Nat.div_eq_of_lt (by omega)]
    exact ⟨hdpos, by omega⟩

private lemma div_ceil_64_val {x q : Usize}
    (h : core.num.Usize.div_ceil x 64#usize = ok q) :
    q.val = (x.val + 63) / 64 := by
  have h64 : (64#usize : Usize).val = 64 := by decide
  have ⟨_, hq⟩ := div_ceil_val h
  rw [h64] at hq
  omega

private lemma range_next_usize_exists (iter : core.ops.range.Range Usize) :
    ∃ p, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok p := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hsp
  cases hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter using Result.cases with
  | ret p => exact ⟨p, rfl⟩
  | vis _ _ => rw [hn] at hsp; simp at hsp
  | div => rw [hn] at hsp; simp at hsp

private lemma vec_push_exists {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hcap : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hsp := alloc.vec.Vec.push_spec (v := v) (x := x) hcap
  cases hp : alloc.vec.Vec.push v x using Result.cases with
  | ret v' =>
    exact ⟨v', rfl, vec_push_val hp⟩
  | vis _ _ => rw [hp] at hsp; simp at hsp
  | div => rw [hp] at hsp; simp at hsp

private lemma extendLoop_map_range_len {F B : Type}
    (fnMut : core.ops.function.FnMut F Usize B)
    (hfn : ∀ f i, ∃ b f', fnMut.call_mut f i = ok (b, f'))
    (iter : core.ops.range.Range Usize) (f : F) (acc : alloc.vec.Vec B)
    (hcap : acc.val.length + (iter.end.val - iter.start.val) ≤ Usize.max) :
    ∃ res, StdModel.extendLoop
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnMut)
        ⟨iter, f⟩ acc = ok res ∧
      res.val.length = acc.val.length + (iter.end.val - iter.start.val) := by
  generalize hn : iter.end.val - iter.start.val = n
  induction n generalizing iter f acc with
  | zero =>
    have hge : iter.end.val ≤ iter.start.val := by omega
    obtain ⟨⟨o, iter'⟩, hnext⟩ := range_next_usize_exists iter
    obtain ⟨rfl, rfl⟩ := (range_next_usize_spec hnext).2 hge
    refine ⟨acc, ?_, by omega⟩
    rw [StdModel.extendLoop.eq_def]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      core.iter.traits.iterator.IteratorRange, hnext]
  | succ k ih =>
    have hlt : iter.start.val < iter.end.val := by omega
    obtain ⟨⟨o, iter'⟩, hnext⟩ := range_next_usize_exists iter
    obtain ⟨rfl, hstart', hend'⟩ := (range_next_usize_spec hnext).1 hlt
    obtain ⟨b, f', hcall⟩ := hfn f iter.start
    obtain ⟨acc1, hpush, hacc1⟩ := vec_push_exists acc b (by omega)
    have hacc1_len : acc1.val.length = acc.val.length + 1 := by
      rw [hacc1, List.length_append]; simp
    have hsub' : iter'.end.val - iter'.start.val = k := by rw [hend']; omega
    obtain ⟨res, hres, hlen⟩ := ih iter' f' acc1 (by omega) hsub'
    refine ⟨res, ?_, by omega⟩
    have hstep :
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnMut
          ⟨iter, f⟩ = ok (some b, ⟨iter', f'⟩) := by
      simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
        StdModel.mapIterator, StdModel.mapNext,
        core.iter.traits.iterator.IteratorRange, hnext, hcall]
    rw [StdModel.extendLoop.eq_def]
    change (do
      let (item, self) ←
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnMut ⟨iter, f⟩
      match item with
      | none => ok acc
      | some x => do
        let acc ← acc.push x
        StdModel.extendLoop
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnMut)
          self acc) = ok res
    rw [hstep, bind_ok]
    change (do
      let acc ← acc.push b
      StdModel.extendLoop
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnMut)
        { iter := iter', f := f' } acc) = ok res
    rw [hpush, bind_ok]
    exact hres

private lemma extendLoop_map_range_len_eq {F B : Type}
    (fnMut : core.ops.function.FnMut F Usize B)
    (hfn : ∀ f i, ∃ b f', fnMut.call_mut f i = ok (b, f'))
    (iter : core.ops.range.Range Usize) (f : F) (acc res : alloc.vec.Vec B)
    (hcap : acc.val.length + (iter.end.val - iter.start.val) ≤ Usize.max)
    (h : StdModel.extendLoop
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnMut)
        ⟨iter, f⟩ acc = ok res) :
    res.val.length = acc.val.length + (iter.end.val - iter.start.val) := by
  obtain ⟨res', hres', hlen⟩ := extendLoop_map_range_len fnMut hfn iter f acc hcap
  rw [h] at hres'
  cases Result.ok_injective hres'
  exact hlen

/-- `Cache.new_empty` establishes empty `parked` and super-block count over `num_pages`. -/
theorem cache_new_empty_layoutOK {T : Type} {image : alloc.sync.Arc flat.Image} {len num_pages : Usize}
    {c : storage.page_cache.Cache T}
    (h : storage.page_cache.Cache.new_empty T image len num_pages = ok c) :
    CacheEmptyParked c ∧ c.image = image ∧ c.len = len ∧ c.num_pages = num_pages ∧
      c.cache.val.length = (num_pages.val + 63) / 64 := by
  unfold storage.page_cache.Cache.new_empty at h
  obtain ⟨num_super, hns, h⟩ := bind_eq_ok h
  obtain ⟨vd, _, h⟩ := bind_eq_ok h
  obtain ⟨vd1, _, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨m, hm_eq, h⟩ := bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hns_val : num_super.val = (num_pages.val + 63) / 64 := by
    unfold storage.page_cache.SUPER_PAGES at hns
    exact div_ceil_64_val hns
  have hm_parked : m.init.parked.contents.entries = [] := by
    simp only [std.sync.poison.mutex.Mutex.new.eq_source, std.sync.poison.mutex.Mutex.new.source] at hm_eq
    cases Result.ok_injective hm_eq
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hs_len : s.val.length = num_super.val := by
    simp only [core.iter.traits.iterator.Iterator.map.default] at hm1
    cases Result.ok_injective hm1
    simp only [core.iter.traits.iterator.Iterator.collect.default,
      BoxSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hs
    obtain ⟨v, hv, hs_ok⟩ := bind_eq_ok hs
    cases Result.ok_injective hs_ok
    have h0 : (0#usize : Usize).val = 0 := by decide
    have hnsb := usize_val_le_max num_super
    have hnew : (alloc.vec.Vec.new
      (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock (Slice T))))).val.length = 0 := rfl
    have hv_len := extendLoop_map_range_len_eq
      (storage.page_cache.Cache.new_empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOnceLockBoxSliceOnceLockBoxSlice T)
      (fun _ _ => ⟨⟨0⟩, (), by
        simp [storage.page_cache.Cache.new_empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOnceLockBoxSliceOnceLockBoxSlice.call_mut,
          std.sync.once_lock.OnceLock.new.eq_source, std.sync.once_lock.OnceLock.new.source]⟩)
      { start := 0#usize, «end» := num_super } () (.new _) v
      (by
        change (alloc.vec.Vec.new _).val.length + (num_super.val - (0#usize : Usize).val) ≤ Usize.max
        rw [hnew, h0]; omega) hv
    change v.val.length = num_super.val
    rw [hv_len]
    change (alloc.vec.Vec.new _).val.length + (num_super.val - (0#usize : Usize).val) = num_super.val
    rw [hnew, h0]; omega
  exact ⟨hm_parked, rfl, rfl, rfl, by rw [hs_len, hns_val]⟩

/-- `Cache.new` establishes `CacheLayoutOK` (empty `parked` map and exact `div_ceil` counts) at `inst.PAGE`. -/
theorem cache_new_layoutOK {T : Type} (inst : storage.PageRecord T)
    {image : alloc.sync.Arc flat.Image} {len : Usize}
    {c : storage.page_cache.Cache T}
    (h : storage.page_cache.Cache.new inst image len = ok c) :
    ∃ pageLen : Usize, inst.PAGE = ok pageLen ∧ 0 < pageLen.val ∧ CacheLayoutOK pageLen.val c := by
  unfold storage.page_cache.Cache.new at h
  obtain ⟨pageLen, hpage, h⟩ := bind_eq_ok h
  obtain ⟨num_pages, hnp, h⟩ := bind_eq_ok h
  obtain ⟨hpos, hnp_val⟩ := div_ceil_val hnp
  obtain ⟨hpark, _, hlen, hnp_eq, hsup⟩ := cache_new_empty_layoutOK h
  exact ⟨pageLen, hpage, hpos, ⟨hpark, by rw [hnp_eq, hlen, hnp_val], by rw [hnp_eq, hsup]⟩⟩

/-- `Pages.new` establishes `CacheLayoutOK` on its underlying `Cache` at `inst.PAGE`. -/
theorem pages_new_layoutOK {T : Type} (inst : storage.PageRecord T)
    {image : alloc.sync.Arc flat.Image} {len : Usize}
    {p : storage.page_cache.Pages T}
    (h : storage.page_cache.Pages.new inst image len = ok p) :
    ∃ pageLen : Usize, inst.PAGE = ok pageLen ∧ 0 < pageLen.val ∧ CacheLayoutOK pageLen.val p.cache := by
  unfold storage.page_cache.Pages.new at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  cases Result.ok_injective h
  exact cache_new_layoutOK inst hc

/-- Soundness of `Cache.decode_page_loop`: every entry appended beyond `acc` was produced by
`PageRecord.decode` on the corresponding range index. -/
theorem decode_page_loop_sound {T : Type} (inst : storage.PageRecord T)
    (iter : core.ops.range.Range Usize) (c : storage.page_cache.Cache T)
    (acc res : alloc.vec.Vec T)
    (h : storage.page_cache.Cache.decode_page_loop inst iter c acc = ok res) :
    (∀ k, k < acc.val.length → res.val[k]? = acc.val[k]?) ∧
    (∀ k x, acc.val.length ≤ k → res.val[k]? = some x →
      ∃ idx : Usize, idx.val = iter.start.val + (k - acc.val.length) ∧
        idx.val < iter.end.val ∧
        inst.decode c.image idx = ok x) := by
  let motive : (core.ops.range.Range Usize → alloc.vec.Vec T → Result (alloc.vec.Vec T)) → Prop :=
    fun f => ∀ iter acc res, f iter acc = ok res →
      (∀ k, k < acc.val.length → res.val[k]? = acc.val[k]?) ∧
      (∀ k x, acc.val.length ≤ k → res.val[k]? = some x →
        ∃ idx : Usize, idx.val = iter.start.val + (k - acc.val.length) ∧
          idx.val < iter.end.val ∧
          inst.decode c.image idx = ok x)
  have hfix : motive (fun iter => storage.page_cache.Cache.decode_page_loop inst iter c) := by
    refine storage.page_cache.Cache.decode_page_loop.fixpoint_induct inst c motive ?_ ?_
    · dsimp only [motive]
      apply Lean.Order.admissible_pi_apply (fun (iter : core.ops.range.Range Usize) (g : alloc.vec.Vec T → Result (alloc.vec.Vec T)) =>
        ∀ acc res, g acc = ok res →
          (∀ k, k < acc.val.length → res.val[k]? = acc.val[k]?) ∧
          (∀ k x, acc.val.length ≤ k → res.val[k]? = some x →
            ∃ idx : Usize, idx.val = iter.start.val + (k - acc.val.length) ∧
              idx.val < iter.end.val ∧
              inst.decode c.image idx = ok x))
      intro iter
      apply Lean.Order.admissible_pi_apply (fun (acc : alloc.vec.Vec T) (r : Result (alloc.vec.Vec T)) =>
        ∀ res, r = ok res →
          (∀ k, k < acc.val.length → res.val[k]? = acc.val[k]?) ∧
          (∀ k x, acc.val.length ≤ k → res.val[k]? = some x →
            ∃ idx : Usize, idx.val = iter.start.val + (k - acc.val.length) ∧
              idx.val < iter.end.val ∧
              inst.decode c.image idx = ok x))
      intro acc
      apply Lean.Order.admissible_pi
      intro res
      exact admissible_eq_ok _ _
    · intro f ih iter acc res hstep
      obtain ⟨⟨o, iter1⟩, hnext, hstep⟩ := bind_eq_ok hstep
      cases o with
      | none =>
        cases Result.ok_injective hstep
        refine ⟨fun _ _ => rfl, fun k x hle hget => ?_⟩
        rw [List.getElem?_eq_none hle] at hget
        cases hget
      | some i =>
        have hlt : iter.start.val < iter.end.val := by
          by_contra hge
          have ⟨hnone, _⟩ := (range_next_usize_spec hnext).2 (Nat.le_of_not_lt hge)
          cases hnone
        obtain ⟨hi_eq, hstart1, hend1⟩ := (range_next_usize_spec hnext).1 hlt
        cases Option.some.inj hi_eq
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hstep
        obtain ⟨t, hdec, hstep⟩ := bind_eq_ok hstep
        obtain ⟨values1, hpush, hstep⟩ := bind_eq_ok hstep
        have hv1 : values1.val = acc.val ++ [t] := vec_push_val hpush
        obtain ⟨hpref, htail⟩ := ih iter1 values1 res hstep
        constructor
        · intro k hk
          have hk1 : k < values1.val.length := by rw [hv1, List.length_append]; simp; omega
          rw [hpref k hk1, hv1, List.getElem?_append_left hk]
        · intro k x hle hget
          by_cases heq : k = acc.val.length
          · subst heq
            have hk1 : acc.val.length < values1.val.length := by
              rw [hv1, List.length_append]; simp
            have hgot := hpref acc.val.length hk1
            rw [hget, hv1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hgot
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hgot
            subst hgot
            exact ⟨iter.start, by omega, hlt, hdec⟩
          · have hle1 : values1.val.length ≤ k := by rw [hv1, List.length_append]; simp; omega
            obtain ⟨idx, hidx_val, hidx_lt, hidx_dec⟩ := htail k x hle1 hget
            exact ⟨idx, by rw [hv1, List.length_append] at hidx_val; simp at hidx_val; omega,
              by rw [hend1] at hidx_lt; exact hidx_lt, hidx_dec⟩
  exact hfix iter acc res h

/-- Completeness of `Cache.decode_page_loop`: when every index in `[iter.start, iter.end)` decodes
via `f` and the total length fits in `Usize`, the loop returns `acc ++ map f [start .. end)`. -/
theorem decode_page_loop_complete {T : Type} (inst : storage.PageRecord T)
    (iter : core.ops.range.Range Usize) (c : storage.page_cache.Cache T)
    (acc : alloc.vec.Vec T) (f : Nat → T)
    (hcap : acc.val.length + (iter.end.val - iter.start.val) ≤ Usize.max)
    (hdec : ∀ idx : Usize, iter.start.val ≤ idx.val → idx.val < iter.end.val →
      inst.decode c.image idx = ok (f idx.val)) :
    ∃ res, storage.page_cache.Cache.decode_page_loop inst iter c acc = ok res ∧
      res.val = acc.val ++
        (List.range (iter.end.val - iter.start.val)).map (fun j => f (iter.start.val + j)) := by
  generalize hn : iter.end.val - iter.start.val = n
  induction n generalizing iter acc with
  | zero =>
    have hge : iter.end.val ≤ iter.start.val := by omega
    obtain ⟨⟨o, iter1⟩, hnext⟩ := range_next_usize_exists iter
    obtain ⟨rfl, rfl⟩ := (range_next_usize_spec hnext).2 hge
    refine ⟨acc, ?_, by simp⟩
    rw [storage.page_cache.Cache.decode_page_loop.eq_def]
    simp [hnext]
  | succ k ih =>
    have hlt : iter.start.val < iter.end.val := by omega
    obtain ⟨⟨o, iter1⟩, hnext⟩ := range_next_usize_exists iter
    obtain ⟨rfl, hstart1, hend1⟩ := (range_next_usize_spec hnext).1 hlt
    have hdec0 : inst.decode c.image iter.start = ok (f iter.start.val) :=
      hdec iter.start (Nat.le_refl _) hlt
    obtain ⟨acc1, hpush, hacc1⟩ := vec_push_exists acc (f iter.start.val) (by omega)
    have hacc1_len : acc1.val.length = acc.val.length + 1 := by
      rw [hacc1, List.length_append]; simp
    have hsub' : iter1.end.val - iter1.start.val = k := by rw [hend1]; omega
    obtain ⟨res, hres, hval⟩ := ih iter1 acc1
      (by omega)
      (fun idx hlo hhi => hdec idx (by omega) (by rw [← hend1]; exact hhi))
      hsub'
    refine ⟨res, ?_, ?_⟩
    · rw [storage.page_cache.Cache.decode_page_loop.eq_def]
      simp [hnext, lift, alloc.sync.Arc.deref, hdec0, hpush, hres]
    · rw [hval, hacc1, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.append_assoc, List.singleton_append]
      congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      congr 1
      omega

private lemma unwrap_ok_eq {T E : Type} (inst : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok x) = ok x := rfl

private lemma hashmap_remove_empty {K V S A Q H : Type}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (bh : core.hash.BuildHasher S H)
    (bor : core.borrow.Borrow K Q) (hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q)
    (hemp : m.contents.entries = []) :
    std.collections.hash.map.HashMap.remove eqK hashK bh bor hashQ eqQ m q = ok (none, m) := by
  simp [std.collections.hash.map.HashMap.remove, hemp, KernelModel.FiniteMap.search]

private lemma vec_with_capacity_val {T : Type} (n : Usize) :
    (alloc.vec.Vec.with_capacity T n).val = [] := rfl

/-- Soundness of `Cache.decode_page` under an empty initial `parked` map: every element in the
returned page slice comes from `PageRecord.decode` on the backing image. -/
theorem cache_decode_page_sound {T : Type} (inst : storage.PageRecord T)
    {c : storage.page_cache.Cache T} {page pageLen : Usize} {values : Slice T}
    (hpage : inst.PAGE = ok pageLen)
    (hparked : CacheEmptyParked c)
    (h : storage.page_cache.Cache.decode_page inst c page = ok values) :
    ∀ k x, values.val[k]? = some x →
      ∃ idx : Usize, idx.val = (Usize.wrapping_mul page pageLen).val + k ∧
        inst.decode c.image idx = ok x := by
  unfold storage.page_cache.Cache.decode_page at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  simp only [std.sync.poison.mutex.Mutex.lock.eq_source, std.sync.poison.mutex.Mutex.lock.source] at hr; cases Result.ok_injective hr
  obtain ⟨res0, hres0, h⟩ := bind_eq_ok h
  simp only [unwrap_ok_eq] at hres0; cases Result.ok_injective hres0
  obtain ⟨⟨r1, back⟩, hdm, h⟩ := bind_eq_ok h
  simp only [std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut] at hdm
  cases Result.ok_injective hdm
  obtain ⟨⟨parked, hm⟩, hrem, h⟩ := bind_eq_ok h
  rw [hashmap_remove_empty _ _ _ _ _ _ _ _ hparked] at hrem
  cases Result.ok_injective hrem
  simp only [storage.page_cache.unlock.eq_source, storage.page_cache.unlock.source, core.mem.drop, bind_ok, lift,
    hpage] at h
  obtain ⟨values1, hloop, h⟩ := bind_eq_ok h
  simp only [alloc.vec.Vec.into_boxed_slice, bind_ok] at h
  obtain ⟨bytes, _, h⟩ := bind_eq_ok h
  simp only [std.sync.poison.mutex.Mutex.lock.eq_source, std.sync.poison.mutex.Mutex.lock.source, unwrap_ok_eq,
    std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.collections.vec_deque.VecDeque.push_back, bind_ok] at h
  cases Result.ok_injective h
  have hsound := (decode_page_loop_sound inst _ c _ values1 hloop).2
  intro k x hget
  obtain ⟨idx, hidx_val, _, hidx_dec⟩ := hsound k x (by simp [vec_with_capacity_val]) hget
  simp only [vec_with_capacity_val, List.length_nil, Nat.sub_zero] at hidx_val
  exact ⟨idx, hidx_val, hidx_dec⟩

/-- Completeness of `Cache.decode_page` under an empty initial `parked` map. -/
theorem cache_decode_page_complete {T : Type} (inst : storage.PageRecord T)
    {c : storage.page_cache.Cache T} {page pageLen : Usize} {f : Nat → T}
    (hpage : inst.PAGE = ok pageLen)
    (hparked : CacheEmptyParked c)
    (hrep : page.val * pageLen.val + pageLen.val ≤ Usize.max)
    (hdec : ∀ idx : Usize, page.val * pageLen.val ≤ idx.val →
      idx.val < min (page.val * pageLen.val + pageLen.val) c.len.val →
      inst.decode c.image idx = ok (f idx.val))
    (hbytes : ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode c.image idx = ok x) →
      ∃ b, inst.decoded_bytes s = ok b) :
    ∃ values, storage.page_cache.Cache.decode_page inst c page = ok values ∧
      values.val = (List.range (min (page.val * pageLen.val + pageLen.val) c.len.val - page.val * pageLen.val)).map
        (fun j => f (page.val * pageLen.val + j)) := by
  have hstart : (Usize.wrapping_mul page pageLen).val = page.val * pageLen.val :=
    usize_wrapping_mul_val page pageLen (by omega)
  have hadd : (Usize.wrapping_add (Usize.wrapping_mul page pageLen) pageLen).val =
      page.val * pageLen.val + pageLen.val := by
    rw [usize_wrapping_add_val _ _ (by rw [hstart]; omega), hstart]
  have hend : (core.cmp.impls.OrdUsize.min
      (Usize.wrapping_add (Usize.wrapping_mul page pageLen) pageLen) c.len).val =
      min (page.val * pageLen.val + pageLen.val) c.len.val := by
    rw [usize_min_val, hadd]
  let capArg := Usize.wrapping_sub
    (core.cmp.impls.OrdUsize.min
      (Usize.wrapping_add (Usize.wrapping_mul page pageLen) pageLen) c.len)
    (Usize.wrapping_mul page pageLen)
  have hcap0 : (alloc.vec.Vec.with_capacity T capArg).val = [] := vec_with_capacity_val capArg
  obtain ⟨values1, hloop, hval⟩ := decode_page_loop_complete inst
    { start := Usize.wrapping_mul page pageLen,
      «end» := core.cmp.impls.OrdUsize.min
        (Usize.wrapping_add (Usize.wrapping_mul page pageLen) pageLen) c.len }
    c (alloc.vec.Vec.with_capacity T capArg) f
    (by
      have hlen0 : (alloc.vec.Vec.with_capacity T capArg).val.length = 0 := by
        rw [hcap0]; rfl
      change (alloc.vec.Vec.with_capacity T capArg).val.length + (_ - _) ≤ Usize.max
      rw [hlen0, hstart, hend]; omega)
    (fun idx hlo hhi => hdec idx (by rw [← hstart]; exact hlo) (by rw [← hend]; exact hhi))
  have hvals : values1.val = (List.range (min (page.val * pageLen.val + pageLen.val) c.len.val - page.val * pageLen.val)).map
      (fun j => f (page.val * pageLen.val + j)) := by
    rw [hval, hcap0, List.nil_append, hstart, hend]
  obtain ⟨bytes, hbytes_eq⟩ := hbytes values1.slice (by
    intro x hx
    have hx' : x ∈ values1.val := hx
    rw [hvals, List.mem_map] at hx'
    obtain ⟨j, hj, rfl⟩ := hx'
    rw [List.mem_range] at hj
    have hb : page.val * pageLen.val + j ≤ Usize.max := by omega
    refine ⟨Usize.ofNatCore (page.val * pageLen.val + j) (Nat.lt_of_le_of_lt hb usize_max_lt_pow), ?_⟩
    have := hdec (Usize.ofNatCore (page.val * pageLen.val + j) (Nat.lt_of_le_of_lt hb usize_max_lt_pow))
      (by simp) (by simp; omega)
    simpa using this)
  refine ⟨values1.slice, ?_, ?_⟩
  · unfold storage.page_cache.Cache.decode_page
    have hrem := hashmap_remove_empty core.cmp.EqUsize Usize.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket Usize) Usize.Insts.CoreHashHash core.cmp.EqUsize
      c.residents.init.parked page hparked
    simp [std.sync.poison.mutex.Mutex.lock.eq_source, std.sync.poison.mutex.Mutex.lock.source, unwrap_ok_eq,
      std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
      storage.page_cache.unlock.eq_source, storage.page_cache.unlock.source, core.mem.drop, lift,
      alloc.vec.Vec.into_boxed_slice, alloc.collections.vec_deque.VecDeque.push_back,
      hrem, hpage]
    dsimp only [capArg] at hloop
    rw [hloop, bind_ok, hbytes_eq, bind_ok]
  · exact hvals

/-- Unconditional soundness of `Pages.get` under an empty initial `parked` map: any value
returned by `Pages.get` at index `i` is the exact value of `PageRecord.decode` on the backing
`flat.Image` at `i`. Needs no assumption on `decoded_bytes` or `CacheLayoutOK`. -/
theorem pages_get_eq_decode {T : Type} (inst : storage.PageRecord T)
    {p : storage.page_cache.Pages T} {i : Usize} {v : T}
    (hparked : PagesEmptyParked p)
    (hget : storage.page_cache.Pages.get inst p i = ok v) :
    inst.decode p.cache.image i = ok v := by
  unfold storage.page_cache.Pages.get storage.page_cache.Cache.get at hget
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at hget
  obtain ⟨pageLen, hpageLen, hget⟩ := bind_eq_ok hget
  obtain ⟨page, hpage, hget⟩ := bind_eq_ok hget
  obtain ⟨super_idx, _, hget⟩ := bind_eq_ok hget
  obtain ⟨sub_idx, _, hget⟩ := bind_eq_ok hget
  obtain ⟨ol, _, hget⟩ := bind_eq_ok hget
  obtain ⟨sub, _, hget⟩ := bind_eq_ok hget
  obtain ⟨ol1, _, hget⟩ := bind_eq_ok hget
  obtain ⟨values, hvalues, hget⟩ := bind_eq_ok hget
  obtain ⟨pageLen2, hpageLen2, hget⟩ := bind_eq_ok hget
  rw [hpageLen] at hpageLen2; cases Result.ok_injective hpageLen2
  obtain ⟨rem, hrem, hget⟩ := bind_eq_ok hget
  simp only [std.sync.once_lock.OnceLock.get_or_init.eq_source, std.sync.once_lock.OnceLock.get_or_init.source,
    storage.page_cache.Cache.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSlice.call_once] at hvalues
  have hdnz : pageLen.val ≠ 0 := usize_div_ne_zero hpage
  obtain ⟨q, hq, hqval⟩ := usize_div_val i pageLen hdnz
  obtain ⟨r, hr, hrval⟩ := usize_mod_val i pageLen hdnz
  rw [hpage] at hq; cases Result.ok_injective hq
  rw [hrem] at hr; cases Result.ok_injective hr
  have hidx_get : values.val[rem.val]? = some v := by
    obtain ⟨hlt, hv⟩ := slice_index_val hget
    rw [List.getElem?_eq_getElem hlt, hv]
  obtain ⟨idx, hidx_val, hidx_dec⟩ := cache_decode_page_sound inst hpageLen hparked hvalues rem.val v hidx_get
  have hstart : (Usize.wrapping_mul page pageLen).val = page.val * pageLen.val := by
    apply usize_wrapping_mul_val
    have hib := usize_val_le_max i
    have hmul : i.val / pageLen.val * pageLen.val ≤ i.val := Nat.div_mul_le_self i.val pageLen.val
    rw [hqval]; omega
  have hidx_eq : idx = i := by
    apply UScalar.eq_of_val_eq
    rw [hidx_val, hstart, hqval, hrval]
    have := Nat.div_add_mod i.val pageLen.val
    have : i.val / pageLen.val * pageLen.val = pageLen.val * (i.val / pageLen.val) := Nat.mul_comm _ _
    omega
  rwa [hidx_eq] at hidx_dec

/-- Completeness of `Pages.get` matching `PagesHostReads`: when `CacheLayoutOK` holds at `pageLen`, `i < len`,
`page_start + pageLen` is representable, every index on `i`'s page decodes via `f`, and
`PageRecord.decoded_bytes` returns on slices of decoded elements (`decodedBytes_of_decoded`), `Pages.get` returns
`ok (f i.val)`. -/
theorem pages_get_of_decode {T : Type} (inst : storage.PageRecord T)
    {p : storage.page_cache.Pages T} {i pageLen : Usize} {f : Nat → T}
    (hpageLen : inst.PAGE = ok pageLen)
    (hpos : 0 < pageLen.val)
    (hlay : CacheLayoutOK pageLen.val p.cache)
    (hi : i.val < p.cache.len.val)
    (hrep : (i.val / pageLen.val) * pageLen.val + pageLen.val ≤ Usize.max)
    (hdec : ∀ idx : Usize, (i.val / pageLen.val) * pageLen.val ≤ idx.val →
      idx.val < min ((i.val / pageLen.val) * pageLen.val + pageLen.val) p.cache.len.val →
      inst.decode p.cache.image idx = ok (f idx.val))
    (hbytes : ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode p.cache.image idx = ok x) →
      ∃ b, inst.decoded_bytes s = ok b) :
    storage.page_cache.Pages.get inst p i = ok (f i.val) := by
  have hsuper_c : storage.page_cache.SUPER_PAGES.val = 64 := super_pages_val
  obtain ⟨page, hpage, hpage_val⟩ := usize_div_val i pageLen (by omega)
  obtain ⟨super_idx, hsuper, hsuper_val⟩ :=
    usize_div_val page storage.page_cache.SUPER_PAGES (by rw [hsuper_c]; omega)
  obtain ⟨sub_idx, hsub_idx, hsub_idx_val⟩ :=
    usize_mod_val page storage.page_cache.SUPER_PAGES (by rw [hsuper_c]; omega)
  obtain ⟨rem, hrem, hrem_val⟩ := usize_mod_val i pageLen (by omega)
  rw [hsuper_c] at hsuper_val hsub_idx_val
  have hpage_lt : page.val < p.cache.num_pages.val := by
    rw [hlay.numPages, hpage_val]
    have hdiv : i.val / pageLen.val * pageLen.val ≤ i.val := Nat.div_mul_le_self i.val pageLen.val
    have hle : (i.val / pageLen.val + 1) * pageLen.val ≤ p.cache.len.val + pageLen.val - 1 := by
      rw [Nat.succ_mul]; omega
    have hlt := Nat.div_le_div_right (c := pageLen.val) hle
    rw [Nat.mul_div_cancel _ hpos] at hlt
    omega
  have hsuper_lt : super_idx.val < p.cache.cache.val.length := by
    rw [hlay.numSuper, hsuper_val]; omega
  have hol_ok : Slice.index_usize p.cache.cache super_idx =
      ok (p.cache.cache.val[super_idx.val]'hsuper_lt) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem hsuper_lt]
  have hbase_val : (Usize.wrapping_mul super_idx storage.page_cache.SUPER_PAGES).val =
      super_idx.val * 64 := by
    rw [usize_wrapping_mul_val super_idx storage.page_cache.SUPER_PAGES (by
      rw [hsuper_c, hsuper_val]
      have hpb := usize_val_le_max page
      omega), hsuper_c]
  have hrem_pages_val : (Usize.wrapping_sub p.cache.num_pages
      (Usize.wrapping_mul super_idx storage.page_cache.SUPER_PAGES)).val =
      p.cache.num_pages.val - super_idx.val * 64 := by
    rw [usize_wrapping_sub_val _ _ (by rw [hbase_val, hsuper_val]; omega), hbase_val]
  have hcount_val : (core.cmp.impls.OrdUsize.min
      (Usize.wrapping_sub p.cache.num_pages
        (Usize.wrapping_mul super_idx storage.page_cache.SUPER_PAGES))
      storage.page_cache.SUPER_PAGES).val =
      min (p.cache.num_pages.val - super_idx.val * 64) 64 := by
    rw [usize_min_val, hrem_pages_val, hsuper_c]
  let count := core.cmp.impls.OrdUsize.min
    (Usize.wrapping_sub p.cache.num_pages
      (Usize.wrapping_mul super_idx storage.page_cache.SUPER_PAGES))
    storage.page_cache.SUPER_PAGES
  have h0 : (0#usize : Usize).val = 0 := by decide
  have hnew0 : (alloc.vec.Vec.new (std.sync.once_lock.OnceLock (Slice T))).val.length = 0 := rfl
  obtain ⟨sub_vec, hsub_vec, hsub_len⟩ := extendLoop_map_range_len
    (storage.page_cache.Cache.get.closure.closure'.Insts.CoreOpsFunctionFnMutTupleUsizeOnceLockBoxSlice inst)
    (fun _ _ => ⟨⟨0⟩, (), by
      simp [storage.page_cache.Cache.get.closure.closure'.Insts.CoreOpsFunctionFnMutTupleUsizeOnceLockBoxSlice.call_mut,
        std.sync.once_lock.OnceLock.new.eq_source, std.sync.once_lock.OnceLock.new.source]⟩)
    { start := 0#usize, «end» := count }
    () (.new _)
    (by
      have hcb := usize_val_le_max count
      change (alloc.vec.Vec.new _).val.length + (count.val - (0#usize : Usize).val) ≤ Usize.max
      rw [hnew0, h0]; omega)
  have hsub_idx_lt : sub_idx.val < sub_vec.slice.val.length := by
    change sub_idx.val < sub_vec.val.length
    rw [hsub_len]
    change sub_idx.val < (alloc.vec.Vec.new _).val.length + (count.val - (0#usize : Usize).val)
    rw [hnew0, h0]
    have hc : count.val = min (p.cache.num_pages.val - super_idx.val * 64) 64 := hcount_val
    omega
  have hol1_ok : Slice.index_usize sub_vec.slice sub_idx =
      ok (sub_vec.slice.val[sub_idx.val]'hsub_idx_lt) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem hsub_idx_lt]
  obtain ⟨values, hdecode, hvalues_val⟩ := cache_decode_page_complete inst hpageLen hlay.emptyParked
    (by rw [hpage_val]; exact hrep)
    (fun idx hlo hhi => hdec idx (by rw [← hpage_val]; exact hlo) (by rw [← hpage_val]; exact hhi))
    hbytes
  have hdm : i.val / pageLen.val * pageLen.val + i.val % pageLen.val = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val pageLen.val
  have hrmlt : i.val % pageLen.val < pageLen.val := Nat.mod_lt i.val hpos
  have hrem_lt : rem.val < values.val.length := by
    rw [hvalues_val, List.length_map, List.length_range, hpage_val, hrem_val]
    omega
  have hval_at : values.val[rem.val]'hrem_lt = f i.val := by
    have hget : values.val[rem.val]? = some (f i.val) := by
      rw [hvalues_val, List.getElem?_map,
        List.getElem?_range (by rw [hpage_val, hrem_val]; omega)]
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      rw [hpage_val, hrem_val]
      omega
    have hget' : values.val[rem.val]? = some (values.val[rem.val]'hrem_lt) :=
      List.getElem?_eq_getElem hrem_lt
    rw [hget'] at hget
    exact Option.some.inj hget
  unfold storage.page_cache.Pages.get storage.page_cache.Cache.get
  simp only [lift, alloc.sync.Arc.deref, bind_ok, hpageLen, hpage, hsuper, hsub_idx, hol_ok,
    std.sync.once_lock.OnceLock.get_or_init.eq_source, std.sync.once_lock.OnceLock.get_or_init.source,
    storage.page_cache.Cache.get.closure.Insts.CoreOpsFunctionFnOnceTupleBoxSliceOnceLockBoxSlice.call_once,
    core.iter.traits.iterator.Iterator.map.default,
    core.iter.traits.iterator.Iterator.collect.default,
    BoxSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    storage.page_cache.Cache.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSlice.call_once]
  change (do
    let sub ← (do
      let v ← StdModel.extendLoop
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          (storage.page_cache.Cache.get.closure.closure'.Insts.CoreOpsFunctionFnMutTupleUsizeOnceLockBoxSlice inst))
        ⟨{ start := 0#usize, «end» := count }, ()⟩ (.new _)
      ok v.slice)
    let ol1 ← Slice.index_usize sub sub_idx
    let values ← storage.page_cache.Cache.decode_page inst p.cache page
    let i3 ← i % pageLen
    Slice.index_usize values i3) = ok (f i.val)
  rw [hsub_vec]
  simp only [bind_ok, hol1_ok, hdecode, hrem]
  simp [Slice.index_usize, List.getElem?_eq_getElem hrem_lt, hval_at]

/-- `pages_get_of_decode` at one decoded record: on a cache in `Cache::new`'s layout, an in-bounds read whose page
end is representable, whose page decodes and whose decoded slices have a `decoded_bytes`, returns the record decoded
at its index. -/
theorem pages_get_of_decoded {T : Type} (inst : storage.PageRecord T) {p : storage.page_cache.Pages T}
    {i pageLen : Usize} {r : T}
    (hpageLen : inst.PAGE = ok pageLen)
    (hpos : 0 < pageLen.val)
    (hr : inst.decode p.cache.image i = ok r)
    (hlay : CacheLayoutOK pageLen.val p.cache)
    (hi : i.val < p.cache.len.val)
    (hrep : (i.val / pageLen.val) * pageLen.val + pageLen.val ≤ Usize.max)
    (hpage : ∀ idx : Usize, (i.val / pageLen.val) * pageLen.val ≤ idx.val →
      idx.val < min ((i.val / pageLen.val) * pageLen.val + pageLen.val) p.cache.len.val →
      ∃ v, inst.decode p.cache.image idx = ok v)
    (hbytes : ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode p.cache.image idx = ok x) →
      ∃ b, inst.decoded_bytes s = ok b) :
    storage.page_cache.Pages.get inst p i = ok r := by
  classical
  have : Nonempty T := ⟨r⟩
  let f : Nat → T := fun n =>
    if hn : ∃ v, ∃ idx : Usize, idx.val = n ∧ inst.decode p.cache.image idx = ok v then Classical.choose hn
    else Classical.ofNonempty
  have hf : ∀ idx : Usize, (∃ v, inst.decode p.cache.image idx = ok v) →
      inst.decode p.cache.image idx = ok (f idx.val) := by
    intro idx ⟨v, hv⟩
    have hex : ∃ v, ∃ idx' : Usize, idx'.val = idx.val ∧ inst.decode p.cache.image idx' = ok v := ⟨v, idx, rfl, hv⟩
    simp only [f, hex, ↓reduceDIte]
    obtain ⟨idx', hval, hdec'⟩ := Classical.choose_spec hex
    obtain rfl : idx' = idx := UScalar.eq_of_val_eq hval
    exact hdec'
  have hget := pages_get_of_decode inst hpageLen hpos hlay hi hrep (fun idx h1 h2 => hf idx (hpage idx h1 h2)) hbytes
  have hfi : f i.val = r := Result.ok_injective ((hf i ⟨r, hr⟩).symm.trans hr)
  rw [hfi] at hget
  exact hget

/-- On a packed `verified_arena.Arena` in its packed prefix (`i < fl.prefix_len`,
`i < fl.sealed_len`, `i < a.base.len`, `a.base.values = []`, `arenaLen a ≤ Usize.max`),
`Arena.try_get` reduces directly to `Pages.get`. -/
theorem arena_try_get_packed_prefix {α : Type} (inst : storage.PageRecord α)
    {a : verified_arena.Arena α} {fl : storage.Flat α} {p : storage.page_cache.Pages α}
    {idx : Usize}
    (hvals : a.base.values.val = [])
    (hflat : a.base.flat = some fl)
    (hpages : fl.pages = some p)
    (hlen : a.base.len.val + a.tail.val.length ≤ Usize.max)
    (hi_base : idx.val < a.base.len.val)
    (hi_sealed : idx.val < fl.sealed_len.val)
    (hi_prefix : idx.val < fl.prefix_len.val) :
    verified_arena.Arena.try_get inst a idx =
      (do let t ← storage.page_cache.Pages.get inst p idx; ok (some t)) := by
  have hsub : (core.num.Usize.wrapping_sub idx a.base.len).val = Usize.max + 1 - (a.base.len.val - idx.val) :=
    usize_wrapping_sub_underflow idx a.base.len hi_base
  have htail_none : (alloc.vec.Vec.deref a.tail).val[(core.num.Usize.wrapping_sub idx a.base.len).val]? = none := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    exact List.getElem?_eq_none (by omega)
  have hvals_none : (alloc.vec.Vec.deref a.base.values).val[idx.val]? = none := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hvals, List.getElem?_nil]
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail storage.Base.get_packed
  simp only [lift, alloc.sync.Arc.deref, bind_ok, slice_get_usize_spec, hvals_none, htail_none,
    core.option.Option.as_ref, hflat, hpages]
  have hnot_ge : ¬ (idx ≥ fl.sealed_len) := by
    intro hge; exact Nat.not_le.mpr hi_sealed hge
  have hlt_pref : idx < fl.prefix_len := hi_prefix
  simp [hnot_ge, hlt_pref]

/-- Unconditional soundness of `arenaCell` on a packed `verified_arena.Arena` prefix: whenever
`arenaCell a i = some v`, the backing `flat.Image` decodes `i` to `v` (zero `decoded_bytes`
assumption). -/
theorem arenaCell_packed_eq_of_some {α : Type} [ArenaRecord α]
    {a : verified_arena.Arena α} {fl : storage.Flat α} {p : storage.page_cache.Pages α}
    {i : Nat} {v : α}
    (hvals : a.base.values.val = [])
    (hflat : a.base.flat = some fl)
    (hpages : fl.pages = some p)
    (hparked : PagesEmptyParked p)
    (hlen : a.base.len.val + a.tail.val.length ≤ Usize.max)
    (hi_base : i < a.base.len.val)
    (hi_sealed : i < fl.sealed_len.val)
    (hi_prefix : i < fl.prefix_len.val)
    (hcell : arenaCell a i = some v) :
    ArenaRecord.record.decode p.cache.image
      (Usize.ofNatCore i (Nat.lt_of_le_of_lt (by have := usize_val_le_max a.base.len; omega) usize_max_lt_pow)) =
      ok v := by
  have hi_le : i ≤ Usize.max := by have := usize_val_le_max a.base.len; omega
  let idx : Usize := Usize.ofNatCore i (Nat.lt_of_le_of_lt hi_le usize_max_lt_pow)
  have htry := arena_try_get_packed_prefix ArenaRecord.record hvals hflat hpages hlen
    (idx := idx) (by simpa [idx] using hi_base) (by simpa [idx] using hi_sealed)
    (by simpa [idx] using hi_prefix)
  unfold arenaCell at hcell
  rw [dite_eq_left hi_le] at hcell
  dsimp only at hcell
  split_ifs at hcell with hex
  have hch : verified_arena.Arena.try_get ArenaRecord.record a idx = ok (some v) := by
    have hspec := Classical.choose_spec hex
    rwa [hcell] at hspec
  rw [htry] at hch
  obtain ⟨t, hget, hok⟩ := bind_eq_ok hch
  have htv := Option.some.inj (Result.ok_injective hok)
  subst htv
  exact pages_get_eq_decode ArenaRecord.record hparked hget

/-- Pinning lemma for `arenaCell` on a packed `verified_arena.Arena` prefix:
when `p.cache` satisfies `CacheLayoutOK` (in particular, empty initial `parked` map as produced by
`Cache.new`), `i` lies in the packed prefix with `page_start + pageLen.val ≤ Usize.max`, every entry on
`i`'s page decodes via `f`, and `ArenaRecord.record.decoded_bytes` returns on slices of decoded elements, `arenaCell a i`
is pinned to `some (f i)`. -/
theorem arenaCell_packed_eq_decode {α : Type} [ArenaRecord α]
    {a : verified_arena.Arena α} {fl : storage.Flat α} {p : storage.page_cache.Pages α}
    {i : Nat} {pageLen : Usize} {f : Nat → α}
    (hpageLen : (ArenaRecord.record (α := α)).PAGE = ok pageLen)
    (hpos : 0 < pageLen.val)
    (hvals : a.base.values.val = [])
    (hflat : a.base.flat = some fl)
    (hpages : fl.pages = some p)
    (hlay : CacheLayoutOK pageLen.val p.cache)
    (hlen : a.base.len.val + a.tail.val.length ≤ Usize.max)
    (hi_base : i < a.base.len.val)
    (hi_sealed : i < fl.sealed_len.val)
    (hi_prefix : i < fl.prefix_len.val)
    (hi_cache : i < p.cache.len.val)
    (hrep : (i / pageLen.val) * pageLen.val + pageLen.val ≤ Usize.max)
    (hdec : ∀ idx : Usize, (i / pageLen.val) * pageLen.val ≤ idx.val →
      idx.val < min ((i / pageLen.val) * pageLen.val + pageLen.val) p.cache.len.val →
      ArenaRecord.record.decode p.cache.image idx = ok (f idx.val))
    (hbytes : ∀ s : Slice α, (∀ x ∈ s.val, ∃ idx, ArenaRecord.record.decode p.cache.image idx = ok x) →
      ∃ b, ArenaRecord.record.decoded_bytes s = ok b) :
    arenaCell a i = some (f i) := by
  have hi_le : i ≤ Usize.max := by have := usize_val_le_max a.base.len; omega
  let idx : Usize := Usize.ofNatCore i (Nat.lt_of_le_of_lt hi_le usize_max_lt_pow)
  have htry : verified_arena.Arena.try_get ArenaRecord.record a idx = ok (some (f i)) := by
    rw [arena_try_get_packed_prefix ArenaRecord.record hvals hflat hpages hlen
      (idx := idx) (by simpa [idx] using hi_base) (by simpa [idx] using hi_sealed)
      (by simpa [idx] using hi_prefix)]
    have hpg := pages_get_of_decode ArenaRecord.record (p := p) (i := idx) (f := f)
      hpageLen hpos hlay (by simpa [idx] using hi_cache) (by simpa [idx] using hrep)
      (by simpa [idx] using hdec) hbytes
    simp [hpg, idx]
  unfold arenaCell
  rw [dite_eq_left hi_le]
  have hex : ∃ o : Option α, verified_arena.Arena.try_get ArenaRecord.record a idx = ok o :=
    ⟨some (f i), htry⟩
  rw [dite_eq_left hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans htry)

end Leap.Host.Transfer
