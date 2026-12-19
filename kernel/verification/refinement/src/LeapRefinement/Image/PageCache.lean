module

public import Kernel

/-!
# The page cache's return and host-read contracts

A `storage::page_cache::Pages<T>` cache over `len` records reads record `i` from its page, the
records `i / 64 * 64 … min(len, i / 64 * 64 + 64) - 1`, which `decode_page` decodes in order and
then charges with `decoded_bytes` (`storage/page_cache.rs`). A warm hit reuses an earlier decoding
of the same page, and a parked page is the same allocation of the same cache.

Two predicates relate one cache to its `PageRecord` decoder:
- `PagesReturnAt`, the return-value rule: a returning `get` read an in-range record whose page
  decodes, and returns that record's decoding.
- `PagesHostReadsAt`, the host-read rule: an in-range record whose page decodes and whose page
  start plus 64 is representable is read, and its page's charge returns.

`PagesReturn` and `PagesHostReads` are these rules at a cache `Pages.new` returned. `PagesHandle`
is the caches derived from one `Pages.new` call by successful calls of `share`, `renewed`, and
`trim`. `PagesFamilyReturn` and `PagesFamilyHostReads` are the rules at every such cache.
`get_eq_ok_iff` is the rules' consequence for an in-range record.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- The records of record `i`'s page in a cache over `len` records with `pageLen` records per page, in order. -/
def pageRecords (pageLen len i : Nat) : List Nat :=
  (List.range (min len (i / pageLen * pageLen + pageLen) - i / pageLen * pageLen)).map (i / pageLen * pageLen + ·)

/-- Record `i`'s page decoded in order, as `decode_page` decodes it. -/
def pageValues {T : Type} (inst : Kernel.storage.PageRecord T) (pageLen : Nat)
    (image : alloc.sync.Arc Kernel.flat.Image) (len i : Nat) : Result (List T) :=
  (pageRecords pageLen len i).mapM fun k =>
    if h : k < 2 ^ UScalarTy.Usize.numBits then inst.decode image (UScalar.ofNatCore k h)
    else fail .panic

/-- The return rule at one cache: a returning `get` read an in-range record whose page decodes, and
returns that record's decoding. -/
def PagesReturnAt {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : Kernel.storage.page_cache.Pages T) : Prop :=
  ∀ (i : Usize) (v : T), Kernel.storage.page_cache.Pages.get inst pages i = ok v →
    i.val < len.val ∧ (∃ p : Usize, inst.PAGE = ok p ∧ ∃ vs, pageValues inst p.val image len.val i.val = ok vs) ∧
      inst.decode image i = ok v

/-- The host-read rule at one cache: an in-range record whose page decodes and whose page start
plus `pageLen` is representable is read, and the charge of its decoded page returns. -/
def PagesHostReadsAt {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : Kernel.storage.page_cache.Pages T) : Prop :=
  ∀ (p : Usize), inst.PAGE = ok p → 0 < p.val →
    ∀ i : Usize, i.val < len.val → i.val / p.val * p.val + p.val ≤ Usize.max →
      ∀ vs, pageValues inst p.val image len.val i.val = ok vs →
        (∀ s : Slice T, s.val = vs → ∃ n, inst.decoded_bytes s = ok n) ∧
          ∃ v, Kernel.storage.page_cache.Pages.get inst pages i = ok v

/-- The return rule of a cache `Pages.new` returned. -/
def PagesReturn {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : Kernel.storage.page_cache.Pages T) : Prop :=
  Kernel.storage.page_cache.Pages.new inst image len = ok pages → PagesReturnAt inst image len pages

/-- The host-read rule of a cache `Pages.new` returned. -/
def PagesHostReads {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : Kernel.storage.page_cache.Pages T) : Prop :=
  Kernel.storage.page_cache.Pages.new inst image len = ok pages →
    PagesHostReadsAt inst image len pages

/-- The caches of one `Pages.new` call: the cache it returned, a handle the `share` closure gives
on one of them (the same decode cache), the cache `renewed` gives (a new empty decode cache over
the same image, record count and decoder dictionary), and the cache a returning `trim` gives (the
same decode cache with page slots emptied or parked). -/
inductive PagesHandle {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) :
    Kernel.storage.page_cache.Pages T → Prop
  | new {p} : Kernel.storage.page_cache.Pages.new inst image len = ok p → PagesHandle inst image len p
  | share {p q} : PagesHandle inst image len p →
      Kernel.storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
        () p = ok q →
      PagesHandle inst image len q
  | renewed {p q} : PagesHandle inst image len p →
      Kernel.storage.page_cache.Pages.renewed p = ok q → PagesHandle inst image len q
  | trim {p q} {limit : Usize} : PagesHandle inst image len p →
      Kernel.storage.page_cache.Pages.trim p limit = ok q → PagesHandle inst image len q

/-- The return rule at every cache of one `Pages.new` call. -/
def PagesFamilyReturn {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) : Prop :=
  ∀ pages : Kernel.storage.page_cache.Pages T, PagesHandle inst image len pages →
    PagesReturnAt inst image len pages

/-- The host-read rule at every cache of one `Pages.new` call, per cache: caches that share one
decode cache share its residents' lock and page slots. -/
def PagesFamilyHostReads {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) : Prop :=
  ∀ pages : Kernel.storage.page_cache.Pages T, PagesHandle inst image len pages →
    PagesHostReadsAt inst image len pages

/-- Under both rules at a cache, an in-range record is read exactly when its page decodes, as its
decoding. -/
theorem get_eq_ok_iff {T : Type} {inst : Kernel.storage.PageRecord T}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize}
    {pages : Kernel.storage.page_cache.Pages T} {p : Usize}
    (hp : inst.PAGE = ok p) (hpos : 0 < p.val)
    (hret : PagesReturnAt inst image len pages) (hreads : PagesHostReadsAt inst image len pages)
    (i : Usize) (hi : i.val < len.val) (hwrap : i.val / p.val * p.val + p.val ≤ Usize.max) (v : T) :
    Kernel.storage.page_cache.Pages.get inst pages i = ok v ↔
      (∃ vs, pageValues inst p.val image len.val i.val = ok vs) ∧ inst.decode image i = ok v := by
  constructor
  · intro h
    obtain ⟨_, ⟨p', hp', hvs⟩, hdec⟩ := hret i v h
    rw [hp] at hp'; cases Result.ok_injective hp'
    exact ⟨hvs, hdec⟩
  · rintro ⟨⟨vs, hvs⟩, hdec⟩
    obtain ⟨-, w, hw⟩ := hreads p hp hpos i hi hwrap vs hvs
    obtain ⟨-, -, hdw⟩ := hret i w hw
    rw [hdec] at hdw
    rw [hw, Result.ok_injective hdw]

end Leap.Image
