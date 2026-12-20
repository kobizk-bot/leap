module

public import LeapRefinement.Terms.Arena
public import LeapRefinement.Host.Transfer.PageCache

/-!
# Arenas in memory or over a mapped prefix

`arenaCell` reads an arena through the extracted `Arena.try_get`, which serves a materialised value
or decodes a paged prefix of a mapped image. `ArenaWF` is the well-formedness that holds for both
representations: every cell below the arena's length reads, none past it, and a mapped base decodes
its prefix consistently. `arenaVals` lists the cells in order; for an in-memory arena it is the
base's values followed by the tail.
-/

@[expose] public section

namespace Leap.Refinement.Terms

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models

/-- A page cache whose reads below its length return the image's records: laid out as `Cache::new` lays it out
at `inst.PAGE`, every record below its length decodes, the end of every page below it is representable, and,
when it holds a record, `decoded_bytes` returns on slices of decoded records (the cache counts decoded bytes
when it caches a page). -/
structure PagesReadOK {T : Type} (inst : storage.PageRecord T) (pg : storage.page_cache.Pages T) : Prop where
  hasPage : ∃ pageLen : Usize, inst.PAGE = .ok pageLen ∧ 0 < pageLen.val ∧
    Leap.Host.CacheLayoutOK pageLen.val pg.cache ∧
    (∀ i : Usize, i.val < pg.cache.len.val → (i.val / pageLen.val) * pageLen.val + pageLen.val ≤ Usize.max)
  decodes : ∀ i : Usize, i.val < pg.cache.len.val → ∃ v, inst.decode pg.cache.image i = .ok v
  bytes : 0 < pg.cache.len.val → ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode pg.cache.image idx = .ok x) →
    ∃ n, inst.decoded_bytes s = .ok n

/-- Below its length, a cache whose reads return the image's records reads the decoded record. -/
theorem PagesReadOK.get {T : Type} {inst : storage.PageRecord T} {pg : storage.page_cache.Pages T}
    (h : PagesReadOK inst pg) {i : Usize} (hi : i.val < pg.cache.len.val) :
    ∃ v, inst.decode pg.cache.image i = .ok v ∧ storage.page_cache.Pages.get inst pg i = .ok v := by
  obtain ⟨pageLen, hpage, hpos, hlay, hrep⟩ := h.hasPage
  obtain ⟨v, hv⟩ := h.decodes i hi
  exact ⟨v, hv, Leap.Host.Transfer.pages_get_of_decoded inst hpage hpos hv hlay hi (hrep i hi)
    (fun idx _ h2 => h.decodes idx (Nat.lt_of_lt_of_le h2 (Nat.min_le_right _ _))) (h.bytes (by omega))⟩

/-- An empty cache in `Cache::new`'s layout reads as the image's records, at every record kind. -/
theorem PagesReadOK.of_empty {T : Type} (inst : storage.PageRecord T) {pg : storage.page_cache.Pages T}
    {pageLen : Usize} (hpage : inst.PAGE = .ok pageLen) (hpos : 0 < pageLen.val)
    (hlay : Leap.Host.CacheLayoutOK pageLen.val pg.cache) (h0 : pg.cache.len.val = 0) : PagesReadOK inst pg where
  hasPage := ⟨pageLen, hpage, hpos, hlay, fun _ hi => absurd hi (by omega)⟩
  decodes i hi := absurd hi (by omega)
  bytes hpos := absurd hpos (by omega)

/-- A cache over the same image and length, preserving `CacheLayoutOK` at every page length, reads as the original does. -/
theorem PagesReadOK.of_same {T : Type} {inst : storage.PageRecord T} {pg pg' : storage.page_cache.Pages T}
    (h : PagesReadOK inst pg) (him : pg'.cache.image = pg.cache.image) (hl : pg'.cache.len = pg.cache.len)
    (hlay : ∀ L, Leap.Host.CacheLayoutOK L pg.cache → Leap.Host.CacheLayoutOK L pg'.cache) : PagesReadOK inst pg' where
  hasPage :=
    let ⟨pageLen, hpage, hpos, hl0, hrep⟩ := h.hasPage
    ⟨pageLen, hpage, hpos, hlay pageLen.val hl0, fun i hi => hrep i (by rw [← hl]; exact hi)⟩
  decodes i hi := by rw [him]; exact h.decodes i (by rw [← hl]; exact hi)
  bytes hpos := by rw [him]; exact h.bytes (by rw [← hl]; exact hpos)

/-- Chunks that tile `[s, e)`: each starts where the previous one ends. -/
def ChunksTile {T : Type} : Nat → List (storage.Chunk T) → Nat → Prop
  | s, [], e => s = e
  | s, c :: cs, e => c.start.val = s ∧ ChunksTile (s + c.values.val.length) cs e

theorem ChunksTile.le {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)}, ChunksTile s cs e → s ≤ e
  | _, _, [], h => Nat.le_of_eq h
  | _, _, _ :: _, ⟨_, h⟩ => Nat.le_trans (Nat.le_add_right _ _) (ChunksTile.le h)

theorem ChunksTile.start_ge {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)}, ChunksTile s cs e →
    ∀ c ∈ cs, s ≤ c.start.val
  | _, _, [], _, _, hc => absurd hc List.not_mem_nil
  | _, _, d :: _, ⟨hd, h⟩, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_of_eq hd.symm
    · exact Nat.le_trans (Nat.le_add_right _ _) (ChunksTile.start_ge h c hc)

theorem ChunksTile.append {T : Type} : ∀ {s m : Nat} {cs : List (storage.Chunk T)} (c : storage.Chunk T),
    ChunksTile s cs m → c.start.val = m → ChunksTile s (cs ++ [c]) (m + c.values.val.length)
  | _, _, [], c, h, hc => by
    simp only [ChunksTile] at h; subst h
    exact ⟨hc, rfl⟩
  | _, _, _ :: _, c, ⟨hd, h⟩, hc => ⟨hd, ChunksTile.append c h hc⟩

/-- In a tiling of `[s, e)`, every index in `[s, e)` has a cut `k` (`0 < k ≤ cs.length`):
the chunks starting at or before `i` are the first `k`, and chunk `k - 1` covers `i`. -/
theorem ChunksTile.cut_bounds {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)} {i : Nat},
    ChunksTile s cs e → s ≤ i → i < e →
    ∃ k, ∃ _hk : 0 < k ∧ k ≤ cs.length,
      (∀ (j : Nat) (hj : j < cs.length), (cs[j].start.val ≤ i ↔ j < k)) ∧
      cs[k - 1].start.val ≤ i ∧ i < cs[k - 1].start.val + cs[k - 1].values.val.length
  | _, _, [], _, h, hs, hi => by simp only [ChunksTile] at h; omega
  | s, e, c :: cs, i, ⟨hc, h⟩, hs, hi => by
    by_cases hin : i < s + c.values.val.length
    · refine ⟨1, ⟨by omega, by simp⟩, fun j hj => ?_, by simp [hc, hs], by simp [hc, hin]⟩
      cases j with
      | zero => simp [hc, hs]
      | succ j =>
        have := ChunksTile.start_ge h _ (List.getElem_mem (l := cs) (n := j) (by simpa using hj))
        simp only [List.getElem_cons_succ]
        omega
    · obtain ⟨k, ⟨hk0, hkl⟩, hcut, hle, hlt⟩ := ChunksTile.cut_bounds h (by omega) hi
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨k' + 2, ⟨by omega, by simp; omega⟩, fun j hj => ?_, by simpa using hle, by simpa using hlt⟩
      cases j with
      | zero => simp [hc, hs]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have := hcut j (by simpa using hj)
        omega

/-- Flat-backed `storage.Base T` well-formedness (`storage.rs`, `storage/page_cache.rs`):
materialized values fit within `b.len` and fill it when the base is not flat; a flat base holds no materialized values, its prefix and
sealed bounds are ordered, its tail holds exactly the records from `sealed_len` to `len`, a non-empty
prefix has pages, whose length is the prefix length and whose reads return the image's records (`PagesReadOK`), and
its sealed chunks tile `[prefix_len, sealed_len)`. -/
structure FlatBaseOK {T : Type} (inst : storage.PageRecord T) (b : storage.Base T) : Prop where
  valuesLe : b.values.val.length ≤ b.len.val
  memLen : b.flat = none → b.values.val.length = b.len.val
  flatOK : ∀ fl, b.flat = some fl →
    fl.prefix_len.val ≤ fl.sealed_len.val ∧
    fl.sealed_len.val ≤ b.len.val ∧
    fl.sealed_len.val + fl.tail.val.length = b.len.val ∧
    b.values.val = [] ∧
    (0 < fl.prefix_len.val → fl.pages.isSome) ∧
    (∀ pg, fl.pages = some pg → pg.cache.len.val = fl.prefix_len.val ∧ PagesReadOK inst pg) ∧
    ChunksTile fl.prefix_len.val fl.chunks.val fl.sealed_len.val

/-- Below the prefix length a well-formed flat base reads the record its pages decode from the image. -/
theorem FlatBaseOK.get_prefix {T : Type} {inst : storage.PageRecord T} {b : storage.Base T}
    (hb : FlatBaseOK inst b) {fl : storage.Flat T} (hf : b.flat = some fl) {pg : storage.page_cache.Pages T}
    (hpg : fl.pages = some pg) {i : Usize} (hi : i.val < fl.prefix_len.val) :
    ∃ v, inst.decode pg.cache.image i = .ok v ∧ storage.Base.get inst b i = .ok (some v) := by
  obtain ⟨hps, -, -, hv0, -, hpages, -⟩ := hb.flatOK fl hf
  obtain ⟨hcl, hread⟩ := hpages pg hpg
  obtain ⟨v, hv, hpv⟩ := hread.get (show i.val < pg.cache.len.val by omega)
  refine ⟨v, hv, ?_⟩
  unfold storage.Base.get storage.Base.get_packed
  simp [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, hv0, hf, hpg,
    core.option.Option.as_ref, core.option.Option.is_none, hpv,
    show ¬ fl.sealed_len.val ≤ i.val by omega, hi]

private theorem usize_wrapping_sub_val {a b : Usize} (hle : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.bv.isLt
  have hb : b.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact b.bv.isLt
  change (UScalar.wrapping_sub a b).val = _
  rw [UScalar.wrapping_sub_val_eq,
    show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem flat_partition_point_eq {T : Type} (inst : storage.PageRecord T)
    (chunks : alloc.vec.Vec (storage.Chunk T)) (i : Usize) (k : Nat)
    (hkl : k ≤ chunks.val.length)
    (hcut : ∀ j (hj : j < chunks.val.length), chunks.val[j].start.val ≤ i.val ↔ j < k) :
    ∃ r,
      core.slice.Slice.partition_point
        (storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool inst)
        (alloc.vec.Vec.deref chunks) i = .ok r ∧ r.val = k := by
  have hderefVal : (alloc.vec.Vec.deref chunks).val = chunks.val := by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  refine StdModel.partitionPoint_cut _ (alloc.vec.Vec.deref chunks) i
    ⟨k, Nat.lt_succ_of_le (by rw [hderefVal]; exact hkl)⟩ (fun p => p = i) rfl (fun p hp j => ?_)
  rw [hp]
  refine ⟨i, ?_, rfl⟩
  change storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool.call_mut
    inst i (alloc.vec.Vec.deref chunks).val[j.val] = .ok (decide (j.val < k), i)
  unfold storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool.call_mut
  have hj : j.val < chunks.val.length := by rw [← hderefVal]; exact j.isLt
  have hel : (alloc.vec.Vec.deref chunks).val[j.val] = chunks.val[j.val] := by simp [hderefVal]
  have hiff : ((alloc.vec.Vec.deref chunks).val[j.val].start ≤ i) ↔ j.val < k := by
    rw [hel]; simpa [UScalar.le_equiv] using hcut j.val hj
  simp [hiff]

/-- Between the prefix and sealed lengths, a well-formed flat base reads from its tiling chunks. -/
theorem FlatBaseOK.get_chunk {T : Type} {inst : storage.PageRecord T} {b : storage.Base T}
    (hb : FlatBaseOK inst b) {fl : storage.Flat T} (hf : b.flat = some fl)
    (i : Usize) (hlo : fl.prefix_len.val ≤ i.val) (hhi : i.val < fl.sealed_len.val) :
    ∃ v, storage.Base.get inst b i = .ok (some v) := by
  obtain ⟨-, -, -, hv0, -, -, htile⟩ := hb.flatOK fl hf
  obtain ⟨k, ⟨hk0, hkl⟩, hcut, hle, hlt⟩ := ChunksTile.cut_bounds htile hlo hhi
  obtain ⟨r, hr, hrval⟩ := flat_partition_point_eq inst fl.chunks i k hkl hcut
  have hsub : ∃ val1 : Usize, Usize.checked_sub r 1#usize = some val1 ∧ val1.val = k - 1 := by
    have hcs := Usize.checked_sub_bv_spec r 1#usize
    cases hco : Usize.checked_sub r 1#usize with
    | none =>
      simp only [hco] at hcs
      have h1 : (1#usize).val = 1 := rfl
      omega
    | some val1 =>
      simp only [hco] at hcs
      have h1 : (1#usize).val = 1 := rfl
      exact ⟨val1, rfl, by omega⟩
  obtain ⟨val1, hval1, hval1Eq⟩ := hsub
  have hidxLt : val1.val < fl.chunks.val.length := by omega
  have hvecIdx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (storage.Chunk T))
      fl.chunks val1 = .ok fl.chunks.val[val1.val] := by
    simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
      Slice.getElem?_Usize_eq]
    have hslice : fl.chunks.slice.val = fl.chunks.val := rfl
    rw [hslice, List.getElem?_eq_getElem hidxLt]
  have hchunkEq : fl.chunks.val[val1.val] = fl.chunks.val[k - 1] := by congr 1
  have hwsub : (Std.Usize.wrapping_sub i fl.chunks.val[k - 1].start).val =
      i.val - fl.chunks.val[k - 1].start.val := usize_wrapping_sub_val hle
  refine ⟨fl.chunks.val[k - 1].values.val[i.val - fl.chunks.val[k - 1].start.val]'(by omega), ?_⟩
  unfold storage.Base.get storage.Base.get_packed
  dsimp only
  have hvalsNone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.deref b.values) i = .ok none := by
    simp [alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, hv0]
  rw [hvalsNone, bind_ok]
  simp only [hf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    core.option.Option.as_ref, bind_ok, ge_iff_le,
    show ¬ fl.sealed_len ≤ i by rw [UScalar.le_equiv]; omega,
    show ¬ i < fl.prefix_len by rw [UScalar.lt_equiv]; omega]
  rw [hr, bind_ok, lift, hval1, bind_ok]
  simp only [hvecIdx, bind_ok, lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref,
    Slice.from_val, slice_get_usize_spec, hchunkEq, hwsub]
  rw [List.getElem?_eq_getElem (by omega)]

/-- `Base::from_packed` over pages whose length is the base's and whose reads return the image's records gives a
well-formed flat base. -/
theorem FlatBaseOK.of_from_packed {T : Type} {inst : storage.PageRecord T} {len : Usize}
    {p : storage.page_cache.Pages T} {b : storage.Base T}
    (h : storage.Base.from_packed inst len p = Result.ok b) (hl : p.cache.len = len) (hp : PagesReadOK inst p) :
    FlatBaseOK inst b := by
  unfold storage.Base.from_packed at h
  cases Result.ok_injective h
  refine ⟨by simp [alloc.vec.Vec.new], (by intro h; cases h), fun fl hfl => ?_⟩
  cases hfl
  refine ⟨Nat.le_refl _, Nat.le_refl _, by simp [alloc.vec.Vec.new], rfl, fun _ => rfl,
    fun pg hpg => ?_, rfl⟩
  cases hpg
  exact ⟨by rw [hl], hp⟩

/-- A base thawed over an image (`snapshot::thaw::base`: fresh pages over the image, then
`Base::from_packed`) is well formed when every record below its length decodes from the image, the
end of every page below its length is representable, and the record type's `decoded_bytes` returns on
decoded slices (the page cache counts decoded bytes when it caches a page). -/
theorem FlatBaseOK.thaw_base {T : Type} {inst : storage.PageRecord T} {image : alloc.sync.Arc flat.Image}
    {len pageLen : Usize} {b : storage.Base T} (h : snapshot.thaw.base inst image len = Result.ok b)
    (hpage : inst.PAGE = .ok pageLen)
    (hdec : ∀ i : Usize, i.val < len.val → ∃ v, inst.decode image i = .ok v)
    (hrep : ∀ i : Usize, i.val < len.val → (i.val / pageLen.val) * pageLen.val + pageLen.val ≤ Usize.max)
    (hbytes : ∀ s : Slice T, (∀ x ∈ s.val, ∃ idx, inst.decode image idx = .ok x) →
      ∃ n, inst.decoded_bytes s = .ok n) :
    FlatBaseOK inst b := by
  unfold snapshot.thaw.base at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨pl, hpl, hpos, hlay⟩ := Leap.Host.Transfer.pages_new_layoutOK inst hp
  rw [hpage] at hpl; cases Result.ok_injective hpl
  have hfields : p.cache.len = len ∧ p.cache.image = image := by
    unfold storage.page_cache.Pages.new at hp
    obtain ⟨c, hc, hp⟩ := bind_eq_ok hp
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hp
    cases Result.ok_injective hp
    unfold storage.page_cache.Cache.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨_, him, hl, _, _⟩ := Leap.Host.Transfer.cache_new_empty_layoutOK hc
    exact ⟨hl, him⟩
  obtain ⟨hl, him⟩ := hfields
  exact FlatBaseOK.of_from_packed h hl
    { hasPage := ⟨pageLen, hpage, hpos, hlay, fun i hi => hrep i (by rw [← hl]; exact hi)⟩
      decodes := fun i hi => by rw [him]; exact hdec i (by rw [← hl]; exact hi)
      bytes := fun _ => by rw [him]; exact hbytes }

/-- An arena whose cells below its length read, in memory or from a mapped prefix, whose cells
past it are empty, and whose length is representable. -/
structure ArenaWF {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : Prop where
  cells : ∀ i < arenaLen a, ∃ x, arenaCell a i = some x
  past : ∀ i, arenaLen a ≤ i → arenaCell a i = none
  base : FlatBaseOK ArenaRecord.record a.base
  bounded : arenaLen a ≤ Usize.max

/-- The arena's cells, in order. -/
noncomputable def arenaVals {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : List α :=
  (List.range (arenaLen a)).filterMap (arenaCell a)

private theorem usize_max_lt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private theorem ofNatCore_eq (i : Usize) (p : i.val < 2 ^ UScalarTy.Usize.numBits) :
    Usize.ofNatCore i.val p = i :=
  UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq p)

/-- A successful `try_get` at `i` is what `arenaCell` reads at `i`. -/
theorem arenaCell_of_try_get {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize}
    {o : Option α} (h : verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok o) :
    arenaCell a i.val = o := by
  unfold arenaCell
  have hi : i.val ≤ Usize.max := by scalar_tac
  have hex : ∃ o', verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok o' := ⟨o, h⟩
  simp only [hi, ↓reduceDIte, ofNatCore_eq, hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans h)

/-- Arenas whose `try_get` agrees at every handle of value `n` read the same cell at `n`. -/
theorem arenaCell_congr {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α} {n : Nat}
    (h : ∀ idx : Usize, idx.val = n → verified_arena.Arena.try_get ArenaRecord.record a idx =
      verified_arena.Arena.try_get ArenaRecord.record b idx) :
    arenaCell a n = arenaCell b n := by
  unfold arenaCell
  by_cases hn : n ≤ Usize.max
  · simp only [hn, ↓reduceDIte]
    generalize_proofs p
    rw [h _ (Usize.ofNatCore_val_eq p)]
  · simp [hn]

theorem arenaCell_of_gt_max {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) {i : Nat}
    (hi : ¬ i ≤ Usize.max) : arenaCell a i = none := by
  unfold arenaCell
  simp [hi]

private theorem filterMap_range {α : Type} (f : Nat → Option α) :
    ∀ n, (∀ i < n, (f i).isSome) →
      ((List.range n).filterMap f).length = n ∧ ∀ j < n, ((List.range n).filterMap f)[j]? = f j
  | 0, _ => by simp
  | n + 1, hf => by
    obtain ⟨hl, hg⟩ := filterMap_range f n (fun i hi => hf i (by omega))
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hf n (by omega))
    rw [List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, hx]
    refine ⟨by simp [hl], fun j hj => ?_⟩
    by_cases hjn : j < n
    · rw [List.getElem?_append_left (by omega), hg j hjn]
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right (by omega)]
      simp [hl, hx]

/-- Past an arena's length nothing reads, in memory or from a mapped base whose flat tail ends at
the base's length. -/
theorem arenaCell_past {α : Type} [ArenaRecord α] {inst : storage.PageRecord α}
    {a : verified_arena.Arena α} (hb : FlatBaseOK inst a.base) {i : Nat} (hi : arenaLen a ≤ i) :
    arenaCell a i = none := by
  by_cases hmax : i ≤ Usize.max
  · have hlt : i < 2 ^ UScalarTy.Usize.numBits := by have := usize_max_lt; omega
    have hv := Usize.ofNatCore_val_eq hlt
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
    have hvl := hb.valuesLe
    have hlen : a.base.len.val ≤ Usize.max := by scalar_tac
    have hsub : ∀ n : Usize, n.val ≤ i →
        (core.num.Usize.wrapping_sub (Usize.ofNatCore i hlt) n).val = i - n.val := by
      intro n hn
      have hn' : n.val ≤ Usize.max := by scalar_tac
      rw [core.num.Usize.wrapping_sub_val_eq, hv, show i + (UScalar.size .Usize - n.val) =
        (i - n.val) + UScalar.size .Usize by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hc := arenaCell_of_try_get (a := a) (i := Usize.ofNatCore i hlt) (o := none) (by
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail
      simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
        Slice.from_val, hv, List.getElem?_eq_none (show a.base.values.val.length ≤ i by omega),
        hsub a.base.len (by omega), List.getElem?_eq_none (show a.tail.val.length ≤ i - a.base.len.val by omega)]
      unfold storage.Base.get_packed
      cases hf : a.base.flat with
      | none => simp [core.option.Option.as_ref]
      | some fl =>
        obtain ⟨-, hsl, htl, -⟩ := hb.flatOK fl hf
        have hge : fl.sealed_len ≤ Usize.ofNatCore i hlt := by
          rw [UScalar.le_equiv, hv]; omega
        simp only [core.option.Option.as_ref, bind_ok, ge_iff_le, hge, ↓reduceIte, lift,
          alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec]
        have hw2 : (Usize.wrapping_sub (Usize.ofNatCore i hlt) fl.sealed_len).val =
            i - fl.sealed_len.val := hsub fl.sealed_len (by omega)
        rw [List.getElem?_eq_none (by omega)])
    rwa [hv] at hc
  · exact arenaCell_of_gt_max a hmax

theorem ArenaWF.of_inMemory {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : InMemoryArenaWF a) : ArenaWF a where
  cells i hi := by
    rw [arenaCell_eq_append h]
    have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by simp [arenaLen, h.baseLen]
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  past _ hi := arenaCell_none_of_ge h hi
  bounded := h.bounded
  base := ⟨by rw [h.baseLen], fun _ => h.baseLen.symm, fun fl hfl => by rw [h.unpacked] at hfl; cases hfl⟩

theorem arenaVals_length {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) : (arenaVals a).length = arenaLen a :=
  (filterMap_range (arenaCell a) (arenaLen a) fun i hi => by
    obtain ⟨x, hx⟩ := h.cells i hi
    simp [hx]).1

theorem arenaCell_eq_vals {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) (i : Nat) : arenaCell a i = (arenaVals a)[i]? := by
  by_cases hi : i < arenaLen a
  · exact ((filterMap_range (arenaCell a) (arenaLen a) fun i hi => by
      obtain ⟨x, hx⟩ := h.cells i hi
      simp [hx]).2 i hi).symm
  · rw [h.past i (by omega), List.getElem?_eq_none (by rw [arenaVals_length h]; omega)]

theorem arenaVals_of_inMemory {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : InMemoryArenaWF a) : arenaVals a = a.base.values.val ++ a.tail.val := by
  apply List.ext_getElem?
  intro j
  rw [← arenaCell_eq_vals (ArenaWF.of_inMemory h), arenaCell_eq_append h]

/-- A well-formed arena with no mapped prefix is in memory. -/
theorem InMemoryArenaWF.of_wf {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} (h : ArenaWF a)
    (hflat : a.base.flat = none) : InMemoryArenaWF a :=
  ⟨hflat, (h.base.memLen hflat).symm, h.bounded⟩

/-- `verified_arena.Arena.push` on a well-formed arena, in memory or mapped: it stays well formed,
extends the arena by one cell holding `value`, and keeps every other cell. -/
theorem arena_push_wf {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {value : α}
    (hwf : ArenaWF a) (hbound : arenaLen a < Usize.max)
    (h : verified_arena.Arena.push a value = Result.ok a') :
    ArenaWF a' ∧
    ArenaExtends a a' ∧
    arenaLen a' = arenaLen a + 1 ∧
    arenaCell a' (arenaLen a) = some value ∧
    ∀ i, i ≠ arenaLen a → arenaCell a' i = arenaCell a i := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, hret⟩ := bind_eq_ok h
  have hval : v.val = a.tail.val ++ [value] := vec_push_val hv
  cases Result.ok_injective hret
  have hvl : a.base.values.val.length ≤ a.base.len.val := hwf.base.valuesLe
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  -- `try_get` after the push differs from before only at `arenaLen a`
  have key : ∀ idx : Usize, verified_arena.Arena.try_get ArenaRecord.record { a with tail := v } idx =
      if idx.val = arenaLen a then Result.ok (some value)
      else verified_arena.Arena.try_get ArenaRecord.record a idx := by
    intro idx
    have hidx : idx.val ≤ Usize.max := by scalar_tac
    have hlen : a.base.len.val ≤ Usize.max := by scalar_tac
    have hw : (core.num.Usize.wrapping_sub idx a.base.len).val =
        (idx.val + (UScalar.size .Usize - a.base.len.val)) % UScalar.size .Usize :=
      core.num.Usize.wrapping_sub_val_eq idx a.base.len
    unfold verified_arena.Arena.try_get storage.Base.get_with_tail
    simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
      Slice.from_val, hval]
    by_cases he : idx.val = arenaLen a
    · have hnone : a.base.values.val[idx.val]? = none := List.getElem?_eq_none (by omega)
      have hj : (core.num.Usize.wrapping_sub idx a.base.len).val = a.tail.val.length := by
        rw [hw, show idx.val + (UScalar.size .Usize - a.base.len.val) =
          (idx.val - a.base.len.val) + UScalar.size .Usize by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [he] at hnone
      simp only [he, hnone, hj, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      cases hvi : a.base.values.val[idx.val]? with
      | some x => rfl
      | none =>
        have hvi' : a.base.len.val ≤ idx.val ∨ idx.val < a.base.len.val := by omega
        have hj : (core.num.Usize.wrapping_sub idx a.base.len).val ≠ a.tail.val.length := by
          rw [hw]
          rcases hvi' with hle | hlt
          · rw [show idx.val + (UScalar.size .Usize - a.base.len.val) =
              (idx.val - a.base.len.val) + UScalar.size .Usize by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simp only
        rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
        · rw [List.getElem?_append_left hlt]
        · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem?_eq_none (by omega)]
  have hother : ∀ i, i ≠ arenaLen a → arenaCell { a with tail := v } i = arenaCell a i := by
    intro i hi
    exact arenaCell_congr fun idx hidx => by rw [key, ite_eq_right_iff.mpr (fun h => absurd (hidx ▸ h) hi)]
  have hnew : arenaCell { a with tail := v } (arenaLen a) = some value := by
    have hlt : arenaLen a < 2 ^ UScalarTy.Usize.numBits := by have := usize_max_lt; omega
    have hv := Usize.ofNatCore_val_eq hlt
    have hc := arenaCell_of_try_get (a := { a with tail := v }) (i := Usize.ofNatCore (arenaLen a) hlt)
      (o := some value) (by rw [key, ite_eq_left_iff.mpr (fun h => absurd hv h)])
    rwa [hv] at hc
  have hlen' : arenaLen { a with tail := v } = arenaLen a + 1 := by
    simp [arenaLen, hval]; omega
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, hwf.base, by rw [hlen']; omega⟩, fun i x hx => ?_, hlen', hnew, hother⟩
  · by_cases he : i = arenaLen a
    · exact ⟨_, he ▸ hnew⟩
    · rw [hother i he]; exact hwf.cells i (by omega)
  · rw [hother i (by omega)]; exact hwf.past i (by omega)
  · have he : i ≠ arenaLen a := fun he => by rw [he, hwf.past _ (Nat.le_refl _)] at hx; cases hx
    rw [hother i he]; exact hx

/-- An arena extending another is at least as long. -/
theorem arenaLen_le_of_extends_wf {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (hx : ArenaExtends a b) : arenaLen a ≤ arenaLen b := by
  by_contra hlt
  obtain ⟨x, hxa⟩ := ha.cells (arenaLen b) (by omega)
  have hxb := hx _ _ hxa
  rw [hb.past _ (Nat.le_refl _)] at hxb
  cases hxb

/-- A cell that reads lies below the arena's length. -/
theorem ArenaWF.some_lt {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} (h : ArenaWF a)
    {i : Nat} {x : α} (hx : arenaCell a i = some x) : i < arenaLen a := by
  by_contra hge
  rw [h.past i (Nat.le_of_not_lt hge)] at hx
  cases hx

open Aeneas.Std Result Leap.Host in
/-- The default arena is well formed. Its base is `Base::new` over empty values and its tail is empty,
so the length is zero: nothing reads below it and nothing reads past it. -/
theorem arena_default_wf {T : Type} [ArenaRecord T] {ar : verified_arena.Arena T}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default T = ok ar) : ArenaWF ar := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨arc, harc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold storage.Base.new at hb
  cases Result.ok_injective hb
  unfold alloc.sync.Arc.new at harc
  simp only [lift] at harc
  cases Result.ok_injective harc
  have hbase : FlatBaseOK ArenaRecord.record
      ({ values := (alloc.vec.Vec.new T), len := 0#usize, flat := none } : storage.Base T) := by
    constructor <;> simp
  refine ⟨?_, ?_, hbase, ?_⟩
  · intro i hi; simp [arenaLen] at hi
  · intro i hi; exact arenaCell_past hbase (by simp [arenaLen])
  · simp [arenaLen]

/-! ### Uncached reads agree with `Base::get` and `arenaCell` -/

/-- On a well-formed flat base, `Base::get_uncached` agrees with `Base::get` on every returning read. -/
theorem FlatBaseOK.get_uncached_eq_get {T : Type} {inst : storage.PageRecord T} {b : storage.Base T}
    (hb : FlatBaseOK inst b) {i : Usize} {er : storage.producer.EntryRef T} {v : T}
    (hu : storage.producer.Base.get_uncached inst b i = Result.ok er)
    (hr : storage.producer.EntryRef.as_ref er = Result.ok v) :
    storage.Base.get inst b i = Result.ok (some v) := by
  unfold storage.producer.Base.get_uncached at hu
  simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, bind_ok] at hu
  unfold storage.Base.get
  simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, bind_ok]
  cases hval : b.values.val[i.val]? with
  | some x =>
    simp only [hval] at hu
    cases Result.ok_injective hu
    simp only [storage.producer.EntryRef.as_ref] at hr
    cases Result.ok_injective hr
    simp
  | none =>
    simp only [hval] at hu
    cases hfl : b.flat with
    | none =>
      simp [hfl, core.option.Option.as_ref, core.option.Option.expect, Result.ofOption] at hu
    | some fl =>
      simp only [hfl, core.option.Option.as_ref, core.option.Option.expect, Result.ofOption, bind_ok] at hu
      by_cases hge : i ≥ fl.prefix_len
      · simp only [hge, ↓reduceIte] at hu
        obtain ⟨o2, ho2, hu⟩ := bind_eq_ok hu
        cases o2 with
        | none => simp at hu
        | some t =>
          simp only [bind_ok] at hu
          cases Result.ok_injective hu
          simp only [storage.producer.EntryRef.as_ref] at hr
          cases Result.ok_injective hr
          simp [ho2]
      · simp only [hge, ↓reduceIte] at hu
        cases hpg : fl.pages with
        | none =>
          simp [hpg] at hu
        | some pg =>
          simp only [hpg, bind_ok] at hu
          obtain ⟨t, ht, hu⟩ := bind_eq_ok hu
          cases Result.ok_injective hu
          simp only [storage.producer.EntryRef.as_ref] at hr
          cases Result.ok_injective hr
          unfold storage.page_cache.Pages.decode_uncached storage.page_cache.Cache.decode_uncached at ht
          simp only [lift, alloc.sync.Arc.deref, bind_ok] at ht
          have hlt : i.val < fl.prefix_len.val := by
            rw [ge_iff_le, UScalar.le_equiv] at hge; omega
          obtain ⟨hps, -, -, -, -, hpages, -⟩ := hb.flatOK fl hfl
          obtain ⟨hlen, hread⟩ := hpages pg hpg
          obtain ⟨w, hdec, hget⟩ := hread.get (show i.val < pg.cache.len.val by omega)
          rw [ht] at hdec
          cases Result.ok_injective hdec
          unfold storage.Base.get_packed
          simp [core.option.Option.as_ref, hfl, hpg, hget,
            show ¬ fl.sealed_len.val ≤ i.val by omega, hlt]

/-- On a well-formed arena, any returning `Arena::get_uncached` read equals `arenaCell`. -/
theorem ArenaWF.arenaCell_of_get_uncached {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : ArenaWF a) {i : Usize} {er : storage.producer.EntryRef α} {v : α}
    (hu : storage.producer.Arena.get_uncached ArenaRecord.record a i = Result.ok er)
    (hr : storage.producer.EntryRef.as_ref er = Result.ok v) :
    arenaCell a i.val = some v := by
  unfold storage.producer.Arena.get_uncached at hu
  simp only [verified_arena.Arena.base_len, verified_arena.Arena.impl.base, lift,
    alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at hu
  by_cases hlt : i < a.base.len
  · simp only [hlt, ↓reduceIte] at hu
    have hbg := hwf.base.get_uncached_eq_get hu hr
    have hi_lt : i.val < a.base.len.val := hlt
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have hlen : a.base.len.val + a.tail.val.length ≤ Usize.max := hwf.bounded
    have hsub : (core.num.Usize.wrapping_sub i a.base.len).val = Usize.max + 1 - (a.base.len.val - i.val) := by
      rw [core.num.Usize.wrapping_sub_val_eq, hm]
      have hxb : a.base.len.val ≤ Usize.max := by scalar_tac
      have hlt' : i.val + (Usize.max + 1 - a.base.len.val) < Usize.max + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt']; omega
    have htail : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none :=
      List.getElem?_eq_none (by omega)
    apply arenaCell_of_try_get
    unfold verified_arena.Arena.try_get storage.Base.get_with_tail
    simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val]
    unfold storage.Base.get at hbg
    simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, bind_ok] at hbg
    cases hval : a.base.values.val[i.val]? with
    | some x =>
      simp only [hval] at hbg ⊢
      exact hbg
    | none =>
      simp only [hval, htail] at hbg ⊢
      cases hfl : a.base.flat with
      | none =>
        simp [hfl, core.option.Option.is_none] at hbg
      | some fl =>
        simp only [hfl, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hbg
        exact hbg
  · simp only [hlt, ↓reduceIte] at hu
    obtain ⟨t, ht, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    simp only [storage.producer.EntryRef.as_ref] at hr
    cases Result.ok_injective hr
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at ht
    simp only [alloc.sync.Arc.deref, lift, bind_ok] at ht
    obtain ⟨o, ho, ht⟩ := bind_eq_ok ht
    cases o with
    | none => simp [core.option.Option.expect, Result.ofOption] at ht
    | some x =>
      simp only [core.option.Option.expect, Result.ofOption] at ht
      cases Result.ok_injective ht
      exact arenaCell_of_try_get (by unfold verified_arena.Arena.try_get; simp [lift, alloc.sync.Arc.deref, ho])

/-- On a well-formed arena, every in-bounds cell is read by `Arena::get_uncached` with the same value. -/
theorem ArenaWF.get_uncached_of_arenaCell {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : ArenaWF a) {i : Usize} {v : α}
    (hc : arenaCell a i.val = some v) :
    ∃ er, storage.producer.Arena.get_uncached ArenaRecord.record a i = Result.ok er ∧
      storage.producer.EntryRef.as_ref er = Result.ok v := by
  have hi_len : i.val < arenaLen a := hwf.some_lt hc
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hbounded : a.base.len.val + a.tail.val.length ≤ Usize.max := hwf.bounded
  unfold storage.producer.Arena.get_uncached
  simp only [verified_arena.Arena.base_len, verified_arena.Arena.impl.base, lift,
    alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len]
  by_cases hlt : i < a.base.len
  · simp only [hlt, ↓reduceIte]
    have hi_base : i.val < a.base.len.val := hlt
    have hsub : (core.num.Usize.wrapping_sub i a.base.len).val = Usize.max + 1 - (a.base.len.val - i.val) := by
      rw [core.num.Usize.wrapping_sub_val_eq, hm]
      have hxb : a.base.len.val ≤ Usize.max := by scalar_tac
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have htail : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none :=
      List.getElem?_eq_none (by omega)
    unfold storage.producer.Base.get_uncached
    simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, bind_ok]
    cases hval : a.base.values.val[i.val]? with
    | some x =>
      have htry : verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok (some x) := by
        unfold verified_arena.Arena.try_get storage.Base.get_with_tail
        simp [alloc.sync.Arc.deref, lift, slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, hval]
      have hxv : x = v := Option.some.inj ((arenaCell_of_try_get htry).symm.trans hc)
      subst hxv
      exact ⟨.Borrowed x, rfl, rfl⟩
    | none =>
      cases hfl : a.base.flat with
      | none =>
        have hml := hwf.base.memLen hfl
        have : a.base.values.val[i.val]? ≠ none := by
          rw [List.getElem?_eq_getElem (by omega)]; simp
        exact absurd hval this
      | some fl =>
        simp only [core.option.Option.as_ref, core.option.Option.expect, Result.ofOption, bind_ok]
        obtain ⟨hps, hsl, htl, hv0, hpos_pg, hpages, htile⟩ := hwf.base.flatOK fl hfl
        by_cases hge : i ≥ fl.prefix_len
        · simp only [hge, ↓reduceIte]
          have hi_ge : fl.prefix_len.val ≤ i.val := hge
          have hpk : ∃ w, storage.Base.get_packed ArenaRecord.record a.base i = Result.ok (some w) := by
            by_cases hs : i.val < fl.sealed_len.val
            · obtain ⟨w, hw⟩ := hwf.base.get_chunk hfl i hi_ge hs
              unfold storage.Base.get at hw
              simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, hv0,
                List.getElem?_nil, bind_ok, hfl, core.option.Option.is_none, Option.isNone_some,
                Bool.false_eq_true, ↓reduceIte] at hw
              exact ⟨w, hw⟩
            · have hge_s : fl.sealed_len ≤ i := by rw [UScalar.le_equiv]; omega
              have hwsub : (Usize.wrapping_sub i fl.sealed_len).val = i.val - fl.sealed_len.val :=
                usize_wrapping_sub_val (by omega)
              refine ⟨fl.tail.val[i.val - fl.sealed_len.val]'(by omega), ?_⟩
              unfold storage.Base.get_packed
              simp only [core.option.Option.as_ref, hfl, bind_ok, ge_iff_le, hge_s, ↓reduceIte,
                lift, alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec, hwsub]
              rw [List.getElem?_eq_getElem (by omega)]
          obtain ⟨w, hw⟩ := hpk
          have htry : verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok (some w) := by
            unfold verified_arena.Arena.try_get storage.Base.get_with_tail
            simp only [alloc.sync.Arc.deref, lift, slice_get_usize_spec, alloc.vec.Vec.deref,
              Slice.from_val, hval, bind_ok, htail, hw]
          have hwv : w = v := Option.some.inj ((arenaCell_of_try_get htry).symm.trans hc)
          subst hwv
          exact ⟨.Borrowed w, by simp [hw], rfl⟩
        · simp only [hge, ↓reduceIte]
          have hi_pref : i.val < fl.prefix_len.val := by
            rw [ge_iff_le, UScalar.le_equiv] at hge; omega
          obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (hpos_pg (by omega))
          obtain ⟨w, hdec, hget⟩ := hwf.base.get_prefix hfl hpg hi_pref
          have htry : verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok (some w) := by
            unfold verified_arena.Arena.try_get storage.Base.get_with_tail
            unfold storage.Base.get at hget
            simp only [slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, hval, bind_ok,
              hfl, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hget
            simp only [alloc.sync.Arc.deref, lift, slice_get_usize_spec, alloc.vec.Vec.deref,
              Slice.from_val, hval, bind_ok, htail, hget]
          have hwv : w = v := Option.some.inj ((arenaCell_of_try_get htry).symm.trans hc)
          subst hwv
          exact ⟨.Owned w, by
            simp [hpg, storage.page_cache.Pages.decode_uncached, storage.page_cache.Cache.decode_uncached,
              lift, alloc.sync.Arc.deref, hdec], rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hi_ge : a.base.len.val ≤ i.val := Nat.le_of_not_lt hlt
    have hvl : a.base.values.val.length ≤ a.base.len.val := hwf.base.valuesLe
    have hval_none : a.base.values.val[i.val]? = none := List.getElem?_eq_none (by omega)
    have hwsub : (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val :=
      usize_wrapping_sub_val hi_ge
    have hlt_tail : i.val - a.base.len.val < a.tail.val.length := by
      change i.val < a.base.len.val + a.tail.val.length at hi_len; omega
    let x := a.tail.val[i.val - a.base.len.val]'hlt_tail
    have htail_some : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = some x := by
      rw [hwsub, List.getElem?_eq_getElem hlt_tail]
    have htry : verified_arena.Arena.try_get ArenaRecord.record a i = Result.ok (some x) := by
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail
      simp only [alloc.sync.Arc.deref, lift, slice_get_usize_spec, alloc.vec.Vec.deref,
        Slice.from_val, hval_none, bind_ok, htail_some]
    have hxv : x = v := Option.some.inj ((arenaCell_of_try_get htry).symm.trans hc)
    subst hxv
    have hidx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a i = Result.ok x := by
      unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
      unfold verified_arena.Arena.try_get at htry
      simp only [alloc.sync.Arc.deref, lift, bind_ok] at htry ⊢
      rw [htry]
      simp only [bind_ok, core.option.Option.expect, Result.ofOption]
    exact ⟨.Borrowed x, by simp [hidx], rfl⟩

/-- On a well-formed `packed` arena, `Storage::packed_uncached` agrees with `arenaCell`. -/
theorem ArenaWF.arenaCell_of_packed_uncached {sc : scope_backend.Storage} (hwf : ArenaWF sc.packed)
    {i : Usize} {v : scope_backend.PackedNode}
    (h : scope_backend.Storage.packed_uncached sc i = Result.ok v) :
    arenaCell sc.packed i.val = some v := by
  unfold scope_backend.Storage.packed_uncached at h
  obtain ⟨er, her, hr⟩ := bind_eq_ok h
  exact hwf.arenaCell_of_get_uncached her hr

/-- On a well-formed `packed` arena, `Storage::packed_uncached` succeeds at every `arenaCell` hit. -/
theorem ArenaWF.packed_uncached_of_arenaCell {sc : scope_backend.Storage} (hwf : ArenaWF sc.packed)
    {i : Usize} {v : scope_backend.PackedNode}
    (hc : arenaCell sc.packed i.val = some v) :
    scope_backend.Storage.packed_uncached sc i = Result.ok v := by
  obtain ⟨er, her, hr⟩ := hwf.get_uncached_of_arenaCell hc
  unfold scope_backend.Storage.packed_uncached
  erw [her, bind_ok, hr]

/-- On a well-formed `packed` arena, `Storage::try_packed_uncached` equals `ok (arenaCell sc.packed i.val)`
for every index `i` (returning `ok none` out of range and `ok (some v)` in range). -/
theorem ArenaWF.try_packed_uncached_eq {sc : scope_backend.Storage} (hwf : ArenaWF sc.packed) (i : Usize) :
    scope_backend.Storage.try_packed_uncached sc i = Result.ok (arenaCell sc.packed i.val) := by
  unfold scope_backend.Storage.try_packed_uncached
  have hlen : verified_arena.Arena.len sc.packed =
      Result.ok (Usize.ofNatCore (arenaLen sc.packed) (Nat.lt_of_le_of_lt hwf.bounded usize_max_lt)) := by
    unfold verified_arena.Arena.len storage.Base.impl.len
    simp only [lift, alloc.sync.Arc.deref, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Usize.ofNatCore_val_eq, Usize.wrapping_add_val_eq]
    have hlt : sc.packed.base.len.val + (alloc.vec.Vec.len sc.packed.tail).val < UScalar.size .Usize := by
      have hm : UScalar.size .Usize = Usize.max + 1 := by
        simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
        have : 0 < 2 ^ Usize.numBits := by positivity
        omega
      have hb : sc.packed.base.len.val + sc.packed.tail.val.length ≤ Usize.max := hwf.bounded
      have htl : (alloc.vec.Vec.len sc.packed.tail).val = sc.packed.tail.val.length := alloc.vec.Vec.len_val _
      omega
    rw [Nat.mod_eq_of_lt hlt, alloc.vec.Vec.len_val]
    rfl
  rw [hlen, bind_ok]
  by_cases hge : arenaLen sc.packed ≤ i.val
  · have hge' : i ≥ Usize.ofNatCore (arenaLen sc.packed) (Nat.lt_of_le_of_lt hwf.bounded usize_max_lt) := by
      rw [ge_iff_le, UScalar.le_equiv, Usize.ofNatCore_val_eq]; exact hge
    simp only [hge', ↓reduceIte, hwf.past i.val hge]
  · have hlt : i.val < arenaLen sc.packed := by omega
    have hnot : ¬ (i ≥ Usize.ofNatCore (arenaLen sc.packed) (Nat.lt_of_le_of_lt hwf.bounded usize_max_lt)) := by
      rw [ge_iff_le, UScalar.le_equiv, Usize.ofNatCore_val_eq]; omega
    simp only [hnot, ↓reduceIte]
    obtain ⟨v, hv⟩ := hwf.cells i.val hlt
    obtain ⟨er, her, hr⟩ := hwf.get_uncached_of_arenaCell hv
    erw [her, bind_ok, hr, bind_ok, hv]

/-- On a well-formed `extra` arena, `Storage::extra_uncached` agrees with `arenaCell`. -/
theorem ArenaWF.arenaCell_of_extra_uncached {sc : scope_backend.Storage} (hwf : ArenaWF sc.extra)
    {i : Usize} {v : Array U32 2#usize}
    (h : scope_backend.Storage.extra_uncached sc i = Result.ok v) :
    arenaCell sc.extra i.val = some v := by
  unfold scope_backend.Storage.extra_uncached at h
  obtain ⟨er, her, hr⟩ := bind_eq_ok h
  exact hwf.arenaCell_of_get_uncached her hr

/-- On a well-formed `extra` arena, `Storage::extra_uncached` succeeds at every `arenaCell` hit. -/
theorem ArenaWF.extra_uncached_of_arenaCell {sc : scope_backend.Storage} (hwf : ArenaWF sc.extra)
    {i : Usize} {v : Array U32 2#usize}
    (hc : arenaCell sc.extra i.val = some v) :
    scope_backend.Storage.extra_uncached sc i = Result.ok v := by
  obtain ⟨er, her, hr⟩ := hwf.get_uncached_of_arenaCell hc
  unfold scope_backend.Storage.extra_uncached
  erw [her, bind_ok, hr]

/-- On a well-formed `level_args` arena, `Storage::level_args_uncached` agrees with `arenaCell`. -/
theorem ArenaWF.arenaCell_of_level_args_uncached {sc : scope_backend.Storage} (hwf : ArenaWF sc.level_args)
    {i : Usize} {v : U32}
    (h : scope_backend.Storage.level_args_uncached sc i = Result.ok v) :
    arenaCell sc.level_args i.val = some v := by
  unfold scope_backend.Storage.level_args_uncached at h
  obtain ⟨er, her, hr⟩ := bind_eq_ok h
  exact hwf.arenaCell_of_get_uncached her hr

/-- On a well-formed `level_args` arena, `Storage::level_args_uncached` succeeds at every `arenaCell` hit. -/
theorem ArenaWF.level_args_uncached_of_arenaCell {sc : scope_backend.Storage} (hwf : ArenaWF sc.level_args)
    {i : Usize} {v : U32}
    (hc : arenaCell sc.level_args i.val = some v) :
    scope_backend.Storage.level_args_uncached sc i = Result.ok v := by
  obtain ⟨er, her, hr⟩ := hwf.get_uncached_of_arenaCell hc
  unfold scope_backend.Storage.level_args_uncached
  erw [her, bind_ok, hr]

/-- On a well-formed `wide_masks` arena, `Storage::wide_masks_uncached` agrees with `arenaCell`. -/
theorem ArenaWF.arenaCell_of_wide_masks_uncached {sc : scope_backend.Storage} (hwf : ArenaWF sc.wide_masks)
    {i : Usize} {v : U64}
    (h : scope_backend.Storage.wide_masks_uncached sc i = Result.ok v) :
    arenaCell sc.wide_masks i.val = some v := by
  unfold scope_backend.Storage.wide_masks_uncached at h
  obtain ⟨er, her, hr⟩ := bind_eq_ok h
  exact hwf.arenaCell_of_get_uncached her hr

/-- On a well-formed `wide_masks` arena, `Storage::wide_masks_uncached` succeeds at every `arenaCell` hit. -/
theorem ArenaWF.wide_masks_uncached_of_arenaCell {sc : scope_backend.Storage} (hwf : ArenaWF sc.wide_masks)
    {i : Usize} {v : U64}
    (hc : arenaCell sc.wide_masks i.val = some v) :
    scope_backend.Storage.wide_masks_uncached sc i = Result.ok v := by
  obtain ⟨er, her, hr⟩ := hwf.get_uncached_of_arenaCell hc
  unfold scope_backend.Storage.wide_masks_uncached
  erw [her, bind_ok, hr]

end Leap.Refinement.Terms
