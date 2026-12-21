module

public import LeapRefinement.Image.DecodeAgrees
public import LeapRefinement.Image.DeclTotal
public import LeapRefinement.Image.PageCache

/-!
# The declaration lookup of a loaded image

For an input `from_image` returned over a loaded image, `lookupDeclInMap` on its declarations is
the reading's `mappedBase` at every key (`decls_lookup`), under the page cache's two premises for
the declaration cache.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement

/-- The declaration page record. -/
noncomputable abbrev DeclInst := Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

theorem observe_nonreturn {α : Type} {r : Result (Option α)} (h : ∀ x, r ≠ Result.ok x) :
    observe r = .nonreturn := by
  unfold observe
  split
  · rename_i hm; exact absurd (Result.match.isOk.mp hm) (h _)
  · rename_i hm; exact absurd (Result.match.isOk.mp hm) (h _)
  · rfl

theorem observe_ok {α : Type} (o : Option α) :
    observe (Result.ok o) = match o with | some v => .present v | none => .absent := by
  cases o
  · exact observe_absent.mpr rfl
  · exact observe_present.mpr rfl

theorem mapM_ok_of {α β : Type} {f : α → Result β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = Result.ok y) → ∃ ys, l.mapM f = Result.ok ys
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨y, hy⟩ := h a (by simp)
    obtain ⟨ys, hys⟩ := mapM_ok_of (l := l) (fun x hx => h x (by simp [hx]))
    exact ⟨y :: ys, by rw [List.mapM_cons, hy, bind_tc_ok, hys, bind_tc_ok]; rfl⟩

theorem ok_of_mapM {α β : Type} {f : α → Result β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = Result.ok ys → ∀ x ∈ l, ∃ y, f x = Result.ok y
  | [], _, _, x, hx => by cases hx
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨zs, hzs, -⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact ok_of_mapM hzs x hx

/-- A declaration record decodes in Rust exactly when the reading decodes it. -/
theorem decode_ok_iff (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (j : Usize) :
    (∃ v, DeclInst.decode img j = Result.ok v) ↔ (decodeDecl (bytesOf all) d j.val).isSome := by
  have hm := decl_matches w64 hL j
  change (∃ v, Kernel.snapshot.decode.decode_decl_entry img j = Result.ok v) ↔ _
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy, -⟩ := hm.1 v hv
    obtain ⟨kr, hkr, -⟩ := Option.bind_eq_some_iff.mp hy
    simp [hkr]
  · intro hs
    obtain ⟨kr, hkr⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨dk, hdk⟩ := (declK_total w64 _ d _).holds kr hkr
    obtain ⟨v, hv, -⟩ := hm.2 (kr.1, dk) (by rw [hkr]; simp [hdk])
    exact ⟨v, hv⟩

theorem decls_lookup (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image img threads = Result.ok (.Ok input))
    (hpages : ∀ n pages, Kernel.flat.Image.records img Kernel.flat.DECLS = Result.ok n →
      PagesReturn DeclInst img n pages ∧ PagesHostReads DeclInst img n pages)
    (k : U32) :
    observe (lookupDeclInMap input.env.decls k) = mappedBase (bytesOf all) d k := by
  obtain ⟨n, pages, b, di, hn, hp, hb, hdi, hm⟩ := from_image_decl_pages h
  have hL' := hL
  obtain ⟨mapped, f, hread, hd, himg⟩ := hL'
  obtain ⟨n', hn', hnv⟩ := spec_eq_ok (records_spec mapped all hread hd himg Kernel.flat.DECLS
    (by rw [DECLS_val]; decide) (by rw [DECLS_val]; decide))
  rw [hn] at hn'
  cases Result.ok_injective hn'
  rw [DECLS_val] at hnv
  obtain ⟨di', hdi', hspec⟩ := spec_eq_ok (denseIndex_spec mapped all hread hd himg)
  rw [hdi] at hdi'
  cases Result.ok_injective hdi'
  obtain ⟨ws, hws, hwsl, hwsv⟩ := spec_eq_ok hspec
  unfold Kernel.storage.Base.from_packed at hb
  cases Result.ok_injective hb
  unfold Kernel.storage.Map.from_mapped_dense Kernel.storage.Map.from_lookup at hm
  simp only [Kernel.storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at hm
  rw [← Result.ok_injective hm]
  unfold lookupDeclInMap Kernel.storage.Map.get
  simp only [std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.empty,
    KernelModel.FiniteMap.search, Std.bind_ok, Option.map_none, core.option.Option.is_none,
    std.collections.hash.set.HashSet.contains, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_some]
  unfold Kernel.storage.Map.get_base
  simp only [core.option.Option.as_ref, Std.bind_ok, lift, alloc.sync.Arc.deref, hws,
    Kernel.U32.Insts.Leap_kernelStorageStableHash.dense_id, core.slice.Slice.get,
    core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, u32_usize_cast_val w64]
  have hcount : (d.hi DECL_INDEX - d.lo DECL_INDEX) / 4 = d.countOf DECL_INDEX := by
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left]
    rw [show widths.getD (DECL_INDEX - 1) 0 = 4 from rfl]; omega
  unfold mappedBase baseDecl
  rw [← hcount, ← hwsl]
  by_cases hk : k.val < ws.val.length
  swap
  · rw [List.getElem?_eq_none (by omega), ite_eq_right hk, observe_ok]
  rw [List.getElem?_eq_getElem hk, ite_eq_left hk]
  have hv := hwsv k.val hk
  rw [getElem!_pos ws.val k.val hk] at hv
  rw [hv]
  generalize ws.val[k.val] = v2 at hv ⊢
  simp only
  by_cases h0 : v2.val = 0
  · rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [h0]; rfl)), h0, observe_ok]
  obtain ⟨id, hid⟩ : ∃ id, v2.val = id + 1 := ⟨v2.val - 1, by omega⟩
  rw [ite_eq_right (fun h => h0 (by rw [h]; rfl)), hid]
  simp only
  have hidv : (Usize.wrapping_sub (UScalar.cast .Usize v2) 1#usize).val = id := by
    have := usize_size_64 w64
    rw [Usize.wrapping_sub_val_eq, u32_usize_cast_val w64, hid, this]
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1]
    have := v2.hBounds
    simp only [UScalarTy.numBits] at this
    omega
  generalize Usize.wrapping_sub (UScalar.cast .Usize v2) 1#usize = iu at hidv ⊢
  subst hidv
  unfold Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index Kernel.storage.Base.get
    Kernel.storage.Base.get_packed
  have hnil : ∀ (T : Type) (i : Usize), core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.new T).deref i = Result.ok none := by
    intro T i
    simp [core.slice.Slice.get, alloc.vec.Vec.deref, Slice.getElem?_Usize_eq, Slice.from_val]
  simp only [hnil, Std.bind_ok, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
    ite_false, core.option.Option.as_ref]
  unfold pageGet
  by_cases hin : iu.val < n.val
  swap
  · rw [ite_eq_left (by simp only [ge_iff_le, UScalar.le_equiv]; omega)]
    simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption, Std.bind_fail]
    rw [ite_eq_right (by rw [← hnv]; exact hin)]
    exact observe_nonreturn (fun x hx => by simp at hx)
  rw [ite_eq_right (by simp only [ge_iff_le, UScalar.le_equiv]; omega),
    ite_eq_left (by simp only [UScalar.lt_equiv]; omega), ite_eq_left (by rw [← hnv]; exact hin)]
  -- the page bound
  have hD := rangeOf_le hd (id := DECLS) (by decide) (by decide)
  rw [bytesOf_size] at hD
  have hlen := Slice.length_ineq all
  have hmax := usize_max_64 w64
  have hcD : (d.rangeOf DECLS).2 = (d.rangeOf DECLS).1 + d.countOf DECLS * 32 := by
    simp only [Directory.rangeOf]; rfl
  have hwrap : iu.val / 4 * 4 + 4 ≤ Usize.max := by omega
  have hdeclPage : DeclInst.PAGE = Result.ok 4#usize := by
    change Result.ok Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord.PAGE = Result.ok 4#usize
    simp [Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord.PAGE]
  have h4val : (4#usize : Usize).val = 4 := by decide
  obtain ⟨hret, hreads⟩ := hpages n pages hn
  have hiff := get_eq_ok_iff hdeclPage (by rw [h4val]; omega) (hret hp) (hreads hp) iu hin
    (by rw [h4val]; exact hwrap)
  -- every record of the page decodes exactly when the reading's page does
  have hpage : (∃ vs, pageValues DeclInst (4#usize : Usize).val img n.val iu.val = Result.ok vs) ↔
      ((List.range (min (d.countOf DECLS) (iu.val / 4 * 4 + 4) -
        iu.val / 4 * 4)).all fun j =>
          (decodeDecl (bytesOf all) d (iu.val / 4 * 4 + j)).isSome) = true := by
    simp only [pageValues, pageRecords, h4val, ← hnv, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨vs, hvs⟩ j hj
      obtain ⟨y, hy⟩ := ok_of_mapM hvs (iu.val / 4 * 4 + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      have hb : iu.val / 4 * 4 + j < 2 ^ UScalarTy.Usize.numBits := by
        simp only [UScalarTy.numBits, w64]; omega
      rw [dite_eq_left hb] at hy
      have := (decode_ok_iff w64 hL (UScalar.ofNatCore _ hb)).mp ⟨y, hy⟩
      rwa [UScalar.ofNatCore_val_eq] at this
    · intro hall
      apply mapM_ok_of
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hj
      have hb : iu.val / 4 * 4 + j < 2 ^ UScalarTy.Usize.numBits := by
        simp only [UScalarTy.numBits, w64]; omega
      rw [dite_eq_left hb]
      apply (decode_ok_iff w64 hL (UScalar.ofNatCore _ hb)).mpr
      rw [UScalar.ofNatCore_val_eq]
      exact hall j hj
  by_cases hall : ((List.range (min (d.countOf DECLS) (iu.val / 4 * 4 + 4) -
      iu.val / 4 * 4)).all fun j =>
        (decodeDecl (bytesOf all) d (iu.val / 4 * 4 + j)).isSome) = true
  swap
  · rw [ite_eq_right hall]
    apply observe_nonreturn
    intro x hx
    obtain ⟨kv, hkv, -⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hx
    obtain ⟨o, ho, -⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hkv
    obtain ⟨t, ht, -⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ho
    exact hall (hpage.mp ((hiff t).mp ht).1)
  rw [ite_eq_left hall]
  -- the record itself
  have hsome : (decodeDecl (bytesOf all) d iu.val).isSome := by
    have hj := (List.all_eq_true.mp hall) (iu.val % 4) (by
      rw [List.mem_range]; omega)
    have : iu.val / 4 * 4 + iu.val % 4 = iu.val := by
      omega
    rwa [this] at hj
  obtain ⟨⟨k', row⟩, hkr⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨dk, hdk⟩ := (declK_total w64 _ d _).holds _ hkr
  obtain ⟨v, hv, hvr⟩ := (decl_matches w64 hL iu).2 (k', dk) (by rw [hkr]; simp [hdk])
  have hget := (hiff v).mpr ⟨hpage.mpr hall, hv⟩
  rw [hget, hkr]
  obtain ⟨key, dv⟩ := v
  obtain ⟨hkey, hdv⟩ := hvr
  simp only at hkey hdv
  subst hdv
  simp only [Std.bind_ok, core.option.Option.expect, ofOption, uncurry_apply_pair,
    core.borrow.Borrow.Blanket.borrow', core.cmp.impls.PartialEqShared.eq]
  by_cases hkk : k' = k.val
  · have hk : key = k := UScalar.eq_of_val_eq (by rw [hkey, hkk])
    rw [ite_eq_left hkk, ite_eq_left (by simp [core.cmp.impls.PartialEqU32.eq, hk]), observe_ok]
    simp only [hdk]
  · have hk : key ≠ k := fun h => hkk (by rw [← hkey, h])
    rw [ite_eq_right hkk, ite_eq_right (by simp [core.cmp.impls.PartialEqU32.eq, hk]), observe_ok]

end Leap.Image
