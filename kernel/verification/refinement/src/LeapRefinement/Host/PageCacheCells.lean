module

public import LeapRefinement.Host.PagesPred
public import LeapRefinement.Host.ResourceReplay
public import LeapRefinement.Host.ProcessStart
public import LeapRefinement.Host.Twin.Program
public import LeapRefinement.Host.Transfer.PageCache

/-!
# Page-cache cell invariants and replay preservation

Defines:
1. `DecodedPageOK`: every entry of a decoded page slice comes from `PageRecord.decode` on the
   backing image at the wrapping page offset; proves `decodedPageOK_get`, `decodeUncached_eq_decode`,
   and `decodedPageOK_replyOK`.
2. `PageTags`, `CacheTagged`, `PagesValid`, and monotonicity under tag extension (`PageTags.Le`).
3. `ResidentsParkedOK` and `KernelModel.FiniteMap` / `HashMap.{default, remove, insert}` lemmas.
4. `PageCellsInv` and `ResidentsHolderNormal`: host-level cell invariants over `OnceLockState`,
   `StdMutexState (.residents _)`, and `WorkerHeap` channel queues, with step-level preservation
   across `CellEffect` / `SiteEffect`.
-/

@[expose] public section

namespace Leap.Host.PagesRel

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.Generated Leap.Statement Leap.EndStatement

/-! ### 1. Decoded pages and `ReplyOK.pagesGet` -/

/-- Every entry `values[j]` in a decoded page slice equals `k.record.decode img idx` at
`idx = (page * k.pageLen) % Usize.size + j`. -/
def DecodedPageOK (k : PageRecordKind) (img : alloc.sync.Arc flat.Image) (page : Nat)
    (values : Slice k.Elem) : Prop :=
  ∀ j x, values.val[j]? = some x →
    ∃ idx : Usize, idx.val = (page * k.pageLen) % UScalar.size UScalarTy.Usize + j ∧
      k.record.decode img idx = ok x

private lemma usize_size_eq : UScalar.size UScalarTy.Usize = Usize.max + 1 := by
  simp only [UScalar.size, Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private lemma usize_val_le_max (x : Usize) : x.val ≤ Usize.max := by
  have := x.hBounds
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at this ⊢
  omega

theorem usize_div_val (x y : Usize) (hy : y.val ≠ 0) :
    ∃ q : Usize, x / y = ok q ∧ q.val = x.val / y.val :=
  UScalar.div_spec (x := x) (y := y) hy

theorem usize_mod_val (x y : Usize) (hy : y.val ≠ 0) :
    ∃ r : Usize, x % y = ok r ∧ r.val = x.val % y.val := by
  have hsp := UScalar.rem_spec (x := x) (y := y) hy
  cases hr : x % y using Result.cases with
  | ret r =>
    rw [hr, WP.spec_ok] at hsp
    exact ⟨r, rfl, hsp⟩
  | vis _ _ => rw [hr] at hsp; simp at hsp
  | div => rw [hr] at hsp; simp at hsp

/-- Indexing a decoded page for `i / k.pageLen` at `i % k.pageLen` yields `k.record.decode img i`. -/
theorem decodedPageOK_get {k : PageRecordKind} {img : alloc.sync.Arc flat.Image}
    {i rem : Usize} {values : Slice k.Elem} {v : k.Elem}
    (hpage : DecodedPageOK k img (i.val / k.pageLen) values)
    (hrem : rem.val = i.val % k.pageLen)
    (hidx : Slice.index_usize values rem = ok v) :
    k.record.decode img i = ok v := by
  have hget : values.val[rem.val]? = some v := by
    obtain ⟨hlt, hv⟩ := Leap.Refinement.Models.slice_index_val hidx
    rw [List.getElem?_eq_getElem hlt, hv]
  obtain ⟨idx, hidx_val, hdec⟩ := hpage rem.val v hget
  have hs := usize_size_eq
  have hi := usize_val_le_max i
  have hdiv : i.val / k.pageLen * k.pageLen ≤ i.val := Nat.div_mul_le_self i.val k.pageLen
  have hmul_lt : (i.val / k.pageLen) * k.pageLen < UScalar.size UScalarTy.Usize := by omega
  rw [Nat.mod_eq_of_lt hmul_lt, hrem] at hidx_val
  have hdm : i.val / k.pageLen * k.pageLen + i.val % k.pageLen = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val k.pageLen
  have heq : idx = i := UScalar.eq_of_val_eq (by omega)
  rwa [heq] at hdec

private theorem eval_body_lift_eq {σ : Signature} {α : Type} {r : Result α} {v : α}
    (h : r = ok v) : (Body.lift (σ := σ) r).eval (Body.lift (σ := σ) r).entry [] = ok (v, []) := by
  have hev : (Body.lift (σ := σ) r).eval (Body.lift (σ := σ) r).entry = liftCore r := by
    funext q
    exact (Body.lift_eval (σ := σ) r).symm ▸ rfl
  rw [hev]
  unfold liftCore
  rw [h, bind_ok]

private theorem decode_uncached_ok {k : PageRecordKind} {p : storage.page_cache.Pages k.Elem}
    {i : Usize} {v : k.Elem} (hdec : k.record.decode p.cache.image i = ok v) :
    storage.page_cache.Pages.decode_uncached k.record p i = ok v := by
  unfold storage.page_cache.Pages.decode_uncached storage.page_cache.Cache.decode_uncached
  simp only [lift, alloc.sync.Arc.deref, bind_ok]
  exact hdec

/-- Every `pureClosures.decodeUncached k` is a pure `Body.lift` of `k.record.decode`, so any
successful `k.record.decode p.cache.image i = ok v` evaluates `decodeUncached` on the empty
cursor to `ok (v, [])`. -/
theorem decodeUncached_eq_decode (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem)
    (i : Usize) (v : k.Elem) (hdec : k.record.decode p.cache.image i = ok v) :
    pureClosures.decodeUncached k p i [] = ok (v, []) := by
  have hdu := decode_uncached_ok hdec
  cases k <;> exact eval_body_lift_eq hdu

/-- Whenever `k.record.decode p.cache.image i = ok v`, the coarse `.pagesGet k` reply satisfies
`ReplyOK pureClosures`. -/
theorem decodedPageOK_replyOK {k : PageRecordKind} {p : storage.page_cache.Pages k.Elem}
    {i : Usize} {v : k.Elem} (hdec : k.record.decode p.cache.image i = ok v)
    (own : Option InputId) (s : ReplyState) (tk : Nat) :
    ReplyOK pureClosures own s ⟨.pagesGet k, (p, i), v, tk⟩ s :=
  .pagesGet .nil (decodeUncached_eq_decode k p i v hdec)

/-! ### 2. Monotone page-cell provenance tags (`PageTags`) -/

/-- Monotone provenance tags for `.residents` mutex cells, `.super` OnceLock cells, and `.page`
OnceLock cells. Each host cell ID is allocated once from its global counter, so its tag never
changes once assigned. -/
structure PageTags where
  resTag : Nat → Option (PageRecordKind × alloc.sync.Arc flat.Image)
  superTag : Nat → Option (PageRecordKind × alloc.sync.Arc flat.Image × Nat)
  pageTag : Nat → Option (PageRecordKind × alloc.sync.Arc flat.Image × Nat)

def PageTags.empty : PageTags := ⟨fun _ => none, fun _ => none, fun _ => none⟩

/-- Tag-table extension order. -/
def PageTags.Le (t₁ t₂ : PageTags) : Prop :=
  (∀ id v, t₁.resTag id = some v → t₂.resTag id = some v) ∧
  (∀ id v, t₁.superTag id = some v → t₂.superTag id = some v) ∧
  (∀ id v, t₁.pageTag id = some v → t₂.pageTag id = some v)

theorem PageTags.Le.refl (t : PageTags) : t.Le t :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem PageTags.Le.trans {t₁ t₂ t₃ : PageTags} (h₁ : t₁.Le t₂) (h₂ : t₂.Le t₃) : t₁.Le t₃ :=
  ⟨fun id v h => h₂.1 id v (h₁.1 id v h),
   fun id v h => h₂.2.1 id v (h₁.2.1 id v h),
   fun id v h => h₂.2.2 id v (h₁.2.2 id v h)⟩

def PageTags.setRes (t : PageTags) (id : Nat) (v : PageRecordKind × alloc.sync.Arc flat.Image) : PageTags :=
  { t with resTag := fun id' => if id' = id then some v else t.resTag id' }

def PageTags.setSuper (t : PageTags) (id : Nat) (v : PageRecordKind × alloc.sync.Arc flat.Image × Nat) : PageTags :=
  { t with superTag := fun id' => if id' = id then some v else t.superTag id' }

def PageTags.setPage (t : PageTags) (id : Nat) (v : PageRecordKind × alloc.sync.Arc flat.Image × Nat) : PageTags :=
  { t with pageTag := fun id' => if id' = id then some v else t.pageTag id' }

theorem PageTags.le_setRes {t : PageTags} {id : Nat} {v} (hnone : t.resTag id = none) :
    t.Le (t.setRes id v) := by
  refine ⟨fun id' w h => ?_, fun _ _ h => h, fun _ _ h => h⟩
  dsimp only [setRes]
  split
  · rename_i heq; subst heq; rw [hnone] at h; cases h
  · exact h

theorem PageTags.le_setSuper {t : PageTags} {id : Nat} {v} (hnone : t.superTag id = none) :
    t.Le (t.setSuper id v) := by
  refine ⟨fun _ _ h => h, fun id' w h => ?_, fun _ _ h => h⟩
  dsimp only [setSuper]
  split
  · rename_i heq; subst heq; rw [hnone] at h; cases h
  · exact h

theorem PageTags.le_setPage {t : PageTags} {id : Nat} {v} (hnone : t.pageTag id = none) :
    t.Le (t.setPage id v) := by
  refine ⟨fun _ _ h => h, fun _ _ h => h, fun id' w h => ?_⟩
  dsimp only [setPage]
  split
  · rename_i heq; subst heq; rw [hnone] at h; cases h
  · exact h

/-- A `Cache T` is tagged under `tags` when its residents mutex and every superblock OnceLock slot
carry matching image and index tags. -/
def CacheTagged (tags : PageTags) {T : Type} (c : storage.page_cache.Cache T) : Prop :=
  (∃ k, tags.resTag c.residents.cell = some (k, c.image)) ∧
  ∀ j, (hj : j < c.cache.val.length) →
    ∃ k, tags.superTag c.cache.val[j].cell = some (k, c.image, j)

/-- The concrete `PagesPred` indexed by `PageTags`. -/
def PagesValid (tags : PageTags) : PagesPred :=
  fun p => CacheTagged tags p.cache

theorem CacheTagged.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) {T : Type}
    {c : storage.page_cache.Cache T} (hc : CacheTagged t₁ c) : CacheTagged t₂ c :=
  ⟨let ⟨k, hk⟩ := hc.1; ⟨k, hle.1 _ _ hk⟩,
   fun j hj => let ⟨k, hk⟩ := hc.2 j hj; ⟨k, hle.2.1 _ _ hk⟩⟩

theorem PagesValid.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) :
    PagesPred.Le (PagesValid t₁) (PagesValid t₂) :=
  fun _ hp => CacheTagged.mono hle hp

/-! ### 3. `ResidentsParkedOK` and `HashMap` lemmas -/

/-- Every parked page `(p, vals)` in `r.parked` is validly decoded for `(k, img, p.val)`. -/
def ResidentsParkedOK (k : PageRecordKind) (img : alloc.sync.Arc flat.Image)
    (r : storage.page_cache.Residents k.Elem) : Prop :=
  ∀ p v, (p, v) ∈ r.parked.contents.entries → DecodedPageOK k img p.val v

theorem finiteMap_search_usize_blanket {V : Type} {q : Usize} {xs : List (Usize × V)}
    {found : Option (Usize × V)}
    (h : KernelModel.FiniteMap.search (core.borrow.Borrow.Blanket Usize) core.cmp.EqUsize q xs = ok found) :
    ∀ p, found = some p → p ∈ xs ∧ p.1 = q := by
  induction xs generalizing found with
  | nil =>
    simp only [KernelModel.FiniteMap.search] at h
    cases Result.ok_injective h
    intro _ hsome; cases hsome
  | cons hd tl ih =>
    simp only [KernelModel.FiniteMap.search, core.borrow.Borrow.Blanket,
      core.borrow.Borrow.Blanket.borrow', core.cmp.EqUsize, core.cmp.PartialEqUsize,
      bind_ok] at h
    by_cases heq : hd.1 = q
    · have hdec : (decide (hd.1 = q)) = true := decide_eq_true heq
      simp only [hdec, ↓reduceIte] at h
      cases Result.ok_injective h
      intro p hp
      cases Option.some.inj hp
      exact ⟨List.mem_cons_self, heq⟩
    · have hdec : (decide (hd.1 = q)) = false := decide_eq_false heq
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h
      intro p hp
      obtain ⟨hmem, h1⟩ := ih h p hp
      exact ⟨List.mem_cons_of_mem _ hmem, h1⟩

theorem finiteMap_search_usize_id {V : Type} {q : Usize} {xs : List (Usize × V)}
    {found : Option (Usize × V)}
    (h : KernelModel.FiniteMap.search ⟨fun k => ok k⟩ core.cmp.EqUsize q xs = ok found) :
    ∀ p, found = some p → p ∈ xs ∧ p.1 = q :=
  finiteMap_search_usize_blanket h

theorem residentsParkedOK_of_empty (k : PageRecordKind) (img : alloc.sync.Arc flat.Image)
    {r : storage.page_cache.Residents k.Elem} (he : r.parked.contents.entries = []) :
    ResidentsParkedOK k img r := by
  intro p v hmem
  rw [he] at hmem
  cases hmem

theorem residentsParkedOK_remove {k : PageRecordKind} {img : alloc.sync.Arc flat.Image}
    {r : storage.page_cache.Residents k.Elem} {page : Usize}
    {o : Option (Slice k.Elem)}
    {hm : std.collections.hash.map.HashMap Usize (Slice k.Elem) rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hr : ResidentsParkedOK k img r)
    (hrem : std.collections.hash.map.HashMap.remove core.cmp.EqUsize
      Usize.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket Usize) Usize.Insts.CoreHashHash
      core.cmp.EqUsize r.parked page = ok (o, hm)) :
    (∀ p v, (p, v) ∈ hm.contents.entries → DecodedPageOK k img p.val v) ∧
    (∀ vals, o = some vals → DecodedPageOK k img page.val vals) := by
  unfold std.collections.hash.map.HashMap.remove at hrem
  obtain ⟨found, hsearch, hrem⟩ := bind_eq_ok hrem
  cases found with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrem)
    exact ⟨hr, fun _ h => by cases h⟩
  | some kv =>
    obtain ⟨hmem, hkey⟩ := finiteMap_search_usize_blanket hsearch kv rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrem)
    refine ⟨?_, ?_⟩
    · intro p v hpv
      simp only [KernelModel.FiniteMap.erase, List.mem_filter] at hpv
      exact hr p v hpv.1
    · intro vals hvals
      cases Option.some.inj hvals
      rw [← hkey]
      exact hr kv.1 kv.2 hmem

theorem residentsParkedOK_insert {k : PageRecordKind} {img : alloc.sync.Arc flat.Image}
    {r : storage.page_cache.Residents k.Elem} {page : Usize} {vals : Slice k.Elem}
    {o : Option (Slice k.Elem)}
    {hm : std.collections.hash.map.HashMap Usize (Slice k.Elem) rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hr : ResidentsParkedOK k img r)
    (hvals : DecodedPageOK k img page.val vals)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqUsize
      Usize.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      r.parked page vals = ok (o, hm)) :
    ∀ p v, (p, v) ∈ hm.contents.entries → DecodedPageOK k img p.val v := by
  unfold std.collections.hash.map.HashMap.insert at hins
  obtain ⟨found, hsearch, hins⟩ := bind_eq_ok hins
  cases found with
  | none =>
    obtain ⟨m', hwc, hins⟩ := bind_eq_ok hins
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hins)
    unfold KernelModel.withContents at hwc
    by_cases hlen : (r.parked.contents.put page vals).entries.length ≤ Usize.max
    · rw [dite_eq_left hlen] at hwc
      cases Result.ok_injective hwc
      intro p v hpv
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.mem_cons,
        List.mem_filter] at hpv
      rcases hpv with ⟨rfl, rfl⟩ | ⟨hmem, _⟩
      · exact hvals
      · exact hr p v hmem
    · rw [dite_eq_right hlen] at hwc
      simp at hwc
  | some kv =>
    have hkey : kv.1 = page := (finiteMap_search_usize_id hsearch kv rfl).2
    obtain ⟨m', hwc, hins⟩ := bind_eq_ok hins
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hins)
    unfold KernelModel.withContents at hwc
    by_cases hlen : (r.parked.contents.put kv.1 vals).entries.length ≤ Usize.max
    · rw [dite_eq_left hlen] at hwc
      cases Result.ok_injective hwc
      intro p v hpv
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.mem_cons,
        List.mem_filter] at hpv
      rcases hpv with ⟨rfl, rfl⟩ | ⟨hmem, _⟩
      · rwa [hkey]
      · exact hr p v hmem
    · rw [dite_eq_right hlen] at hwc
      simp at hwc

/-! ### 4. Global cell invariant `PageCellsInv` and `CellEffect` preservation -/

/-- Host-level cell invariant over page-cache cells (`.residents` mutexes, `.super`/`.page`
OnceLocks) and worker-pool FIFO channels. -/
structure PageCellsInv {p : Nat} (tags : PageTags) (s : CellState p) : Prop where
  resFresh : ∀ id, s.stdMutexes.nextId ≤ id → tags.resTag id = none
  superFresh : ∀ id, s.onceLocks.nextId ≤ id → tags.superTag id = none
  pageFresh : ∀ id, s.onceLocks.nextId ≤ id → tags.pageTag id = none
  resEntryFresh : ∀ k id, s.stdMutexes.nextId ≤ id → s.stdMutexes.entries (.residents k) id = none
  olEntryFresh : ∀ k lv id, s.onceLocks.nextId ≤ id → s.onceLocks.entries k lv id = none
  resAlloc : ∀ k id cell, s.stdMutexes.entries (.residents k) id = some cell →
    ∃ img, tags.resTag id = some (k, img)
  resInv : ∀ k id cell img, s.stdMutexes.entries (.residents k) id = some cell →
    cell.poisoned = false → tags.resTag id = some (k, img) →
    ResidentsParkedOK k img cell.value
  superAlloc : ∀ k id cell, s.onceLocks.entries k .super id = some cell →
    ∃ img si, tags.superTag id = some (k, img, si)
  superInv : ∀ k id cell img si sub, s.onceLocks.entries k .super id = some cell →
    tags.superTag id = some (k, img, si) → cell.value = some sub →
    ∀ j, (hj : j < sub.val.length) → tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j)
  pageAlloc : ∀ k id cell, s.onceLocks.entries k .page id = some cell →
    ∃ img pg, tags.pageTag id = some (k, img, pg)
  pageInv : ∀ k id cell img pg vals, s.onceLocks.entries k .page id = some cell →
    tags.pageTag id = some (k, img, pg) → cell.value = some vals →
    DecodedPageOK k img pg vals
  heapMsgs : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
    s.heap.read ⟨.channel, cid, .fifo kind⟩ = some ch →
    ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value

/-- `PageCellsInv` holds at any process start (`ProcessStart`). -/
theorem PageCellsInv.of_start {A : ABI} {p : Nat} {code : CodeTable A} {s : Resources code p}
    {pub0 : A.State} (hs : ProcessStart s pub0) : PageCellsInv PageTags.empty s.cells where
  resFresh _ _ := rfl
  superFresh _ _ := rfl
  pageFresh _ _ := rfl
  resEntryFresh _ _ _ := by rw [hs.stdMutexes]; rfl
  olEntryFresh _ _ _ _ := by rw [hs.onceLocks]; rfl
  resAlloc _ _ _ h := by rw [hs.stdMutexes] at h; cases h
  resInv _ _ _ _ h := by rw [hs.stdMutexes] at h; cases h
  superAlloc _ _ _ h := by rw [hs.onceLocks] at h; cases h
  superInv _ _ _ _ _ _ h := by rw [hs.onceLocks] at h; cases h
  pageAlloc _ _ _ h := by rw [hs.onceLocks] at h; cases h
  pageInv _ _ _ _ _ _ h := by rw [hs.onceLocks] at h; cases h
  heapMsgs kind cid ch hread := by
    unfold Heap.read at hread
    rw [hs.heap.1 .channel cid (by intro h; cases h)] at hread
    cases hread

/-- Replacing fields of `CellState` other than `stdMutexes`, `onceLocks`, and `heap` preserves
`PageCellsInv`. -/
theorem PageCellsInv.of_eq {p : Nat} {tags : PageTags} {s t : CellState p}
    (hs : PageCellsInv tags s)
    (hm : t.stdMutexes = s.stdMutexes)
    (ho : t.onceLocks = s.onceLocks)
    (hh : t.heap = s.heap) : PageCellsInv tags t where
  resFresh := hm ▸ hs.resFresh
  superFresh := ho ▸ hs.superFresh
  pageFresh := ho ▸ hs.pageFresh
  resEntryFresh := hm ▸ hs.resEntryFresh
  olEntryFresh := ho ▸ hs.olEntryFresh
  resAlloc := hm ▸ hs.resAlloc
  resInv := hm ▸ hs.resInv
  superAlloc := ho ▸ hs.superAlloc
  superInv := ho ▸ hs.superInv
  pageAlloc := ho ▸ hs.pageAlloc
  pageInv := ho ▸ hs.pageInv
  heapMsgs := hh ▸ hs.heapMsgs

/-- Updating only `heap` while keeping `heapMsgs` preserves `PageCellsInv`. -/
theorem PageCellsInv.of_heap {p : Nat} {tags : PageTags} {s t : CellState p}
    (hs : PageCellsInv tags s)
    (hm : t.stdMutexes = s.stdMutexes)
    (ho : t.onceLocks = s.onceLocks)
    (hh : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      t.heap.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value) : PageCellsInv tags t where
  resFresh := hm ▸ hs.resFresh
  superFresh := ho ▸ hs.superFresh
  pageFresh := ho ▸ hs.pageFresh
  resEntryFresh := hm ▸ hs.resEntryFresh
  olEntryFresh := ho ▸ hs.olEntryFresh
  resAlloc := hm ▸ hs.resAlloc
  resInv := hm ▸ hs.resInv
  superAlloc := ho ▸ hs.superAlloc
  superInv := ho ▸ hs.superInv
  pageAlloc := ho ▸ hs.pageAlloc
  pageInv := ho ▸ hs.pageInv
  heapMsgs := hh

/-! #### `StdMutexState` and `OnceLockState` helper lemmas -/

theorem StdMutexState.set_entries_eq {p : Nat} (s : StdMutexState p) (m : MutexKind) (id : Nat)
    (v : Option (Mutex p m.Value)) :
    (s.set m id v).entries m id = v := by
  simp [StdMutexState.set]

theorem StdMutexState.set_entries_ne {p : Nat} {s : StdMutexState p} {m m' : MutexKind}
    {id id' : Nat} {v : Option (Mutex p m.Value)} (hne : m' ≠ m ∨ id' ≠ id) :
    (s.set m id v).entries m' id' = s.entries m' id' := by
  unfold StdMutexState.set
  rcases hne with hm | hid
  · simp [hm]
  · by_cases hm : m' = m
    · subst hm; simp [hid]
    · simp [hm]

theorem OnceLockState.set_entries_eq {p : Nat} (s : OnceLockState p) (k : PageRecordKind)
    (lv : OnceLockLevel) (id : Nat) (v : Option (OnceLockCell p (lv.Value k))) :
    (s.set k lv id v).entries k lv id = v := by
  simp [OnceLockState.set]

theorem OnceLockState.set_entries_ne {p : Nat} {s : OnceLockState p}
    {k k' : PageRecordKind} {lv lv' : OnceLockLevel} {id id' : Nat}
    {v : Option (OnceLockCell p (lv.Value k))} (hne : k' ≠ k ∨ lv' ≠ lv ∨ id' ≠ id) :
    (s.set k lv id v).entries k' lv' id' = s.entries k' lv' id' := by
  unfold OnceLockState.set
  rcases hne with hk | hlv | hid
  · simp [hk]
  · by_cases hk : k' = k
    · subst hk; simp [hlv]
    · simp [hk]
  · by_cases hk : k' = k
    · subst hk
      by_cases hlv : lv' = lv
      · subst hlv; simp [hid]
      · simp [hlv]
    · simp [hk]

/-! #### `WorkerHeap` `heapMsgs` preservation lemmas -/

private theorem heap_read_fifo_allocate_nonchannel {p : Nat} (h : WorkerHeap p)
    (k : IdKind) (hk : k ≠ .channel) (tag : WorkerCell k) (v : WorkerCell.Value p tag)
    (kind : MessageKind) (cid : ResourceId p .channel) :
    (h.allocate k tag v).2.read ⟨.channel, cid, .fifo kind⟩ =
      h.read ⟨.channel, cid, .fifo kind⟩ := by
  unfold Heap.allocate Heap.read
  rw [Heap.setEntry_away _ _ _ _ _ _ (.inl hk)]

private theorem heap_read_fifo_replace_nonchannel {p : Nat} {h h' : WorkerHeap p}
    {key : CellKey p (workerCells p)} (hk : key.kind ≠ .channel) {v : WorkerCell.Value p key.tag}
    (hrep : h.replace key v = some h')
    (kind : MessageKind) (cid : ResourceId p .channel) :
    h'.read ⟨.channel, cid, .fifo kind⟩ = h.read ⟨.channel, cid, .fifo kind⟩ :=
  Heap.read_after_replace_away hrep ⟨.channel, cid, .fifo kind⟩ (.inl hk)

private theorem heap_read_fifo_remove_nonchannel {p : Nat} {h h' : WorkerHeap p}
    {key : CellKey p (workerCells p)} (hk : key.kind ≠ .channel) {old : WorkerCell.Value p key.tag}
    (hrem : h.remove key = some (old, h'))
    (kind : MessageKind) (cid : ResourceId p .channel) :
    h'.read ⟨.channel, cid, .fifo kind⟩ = h.read ⟨.channel, cid, .fifo kind⟩ :=
  (Heap.remove_cells hrem).2.2 ⟨.channel, cid, .fifo kind⟩ (.inl hk)

private theorem heap_read_fifo_replace_ne_kind {p : Nat} {h upd : WorkerHeap p}
    {k kind : MessageKind} {cid : ResourceId p .channel} {v : Channel p k.Msg}
    {ch : Channel p kind.Msg} (hk : kind ≠ k)
    (hrep : h.replace (WorkerHeap.fifo k cid) v = some upd)
    (hread : upd.read ⟨.channel, cid, .fifo kind⟩ = some ch) : False := by
  unfold Heap.replace at hrep
  obtain ⟨_, _, hrep⟩ := Option.bind_eq_some_iff.mp hrep
  cases Option.some.inj hrep
  unfold Heap.read at hread
  change (h.setEntry .channel cid (some ⟨.fifo k, v⟩)).entry .channel cid >>= _ = some ch at hread
  rw [Heap.setEntry_here] at hread
  have hne : WorkerCell.fifo k ≠ WorkerCell.fifo kind := by intro h; cases h; exact hk rfl
  dsimp only [Bind.bind, Option.bind] at hread
  rw [dite_eq_right hne] at hread
  cases hread

theorem heapMsgs_createChannel {p : Nat} {tags : PageTags} {h : WorkerHeap p}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (k : MessageKind) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      (h.createChannel k).2.2.2.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  intro kind cid ch hread m hm_in
  unfold WorkerHeap.createChannel at hread
  dsimp only at hread
  have hstep1 := heap_read_fifo_allocate_nonchannel
    ((h.allocate .channel (.fifo k) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).2.allocate
      .endpoint (.endpoint k .sender) (h.allocate .channel (.fifo k) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).1).2
    .endpoint (by intro hc; cases hc) (.endpoint k .receiver)
    (h.allocate .channel (.fifo k) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).1 kind cid
  rw [hstep1] at hread
  have hstep2 := heap_read_fifo_allocate_nonchannel
    (h.allocate .channel (.fifo k) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).2
    .endpoint (by intro hc; cases hc) (.endpoint k .sender)
    (h.allocate .channel (.fifo k) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).1 kind cid
  rw [hstep2] at hread
  by_cases hser : cid.serial = h.next .channel
  · have hcid : cid = ⟨h.next .channel⟩ := by cases cid; cases hser; rfl
    subst hcid
    by_cases hk : kind = k
    · subst hk
      have hr0 := Heap.read_allocated h .channel (.fifo kind)
        ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩
      change (h.allocate .channel (.fifo kind)
        ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).2.read
        ⟨.channel, ⟨h.next .channel⟩, .fifo kind⟩ = some _ at hr0
      rw [hr0] at hread
      cases Option.some.inj hread
      cases hm_in
    · unfold Heap.allocate Heap.read at hread
      rw [Heap.setEntry_here] at hread
      dsimp only at hread
      have hne : WorkerCell.fifo k ≠ WorkerCell.fifo kind := by intro h; cases h; exact hk rfl
      simp [hne] at hread
  · unfold Heap.allocate Heap.read at hread
    rw [Heap.setEntry_away _ _ _ _ _ _ (.inr (Ne.symm hser))] at hread
    exact hm kind cid ch hread m hm_in

theorem heapMsgs_cloneSender {p : Nat} {tags : PageTags} {h h' : WorkerHeap p}
    {k : MessageKind} {tx fresh : ResourceId p .endpoint}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (hcl : h.cloneSender k tx = some (fresh, h')) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  unfold WorkerHeap.cloneSender at hcl
  obtain ⟨chan, _, hcl⟩ := Option.bind_eq_some_iff.mp hcl
  obtain ⟨c, hc_read, hcl⟩ := Option.bind_eq_some_iff.mp hcl
  obtain ⟨c', hc_cl, hcl⟩ := Option.bind_eq_some_iff.mp hcl
  obtain ⟨upd, hrep, hcl⟩ := Option.bind_eq_some_iff.mp hcl
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hcl)
  unfold Channel.cloneSender at hc_cl
  simp only [Option.pure_def, Option.bind_eq_bind, guard] at hc_cl
  split at hc_cl
  · cases Option.some.inj hc_cl
    intro kind cid ch hread m hm_in
    by_cases hser : chan.serial = cid.serial
    · have hcid : cid = chan := by cases cid; cases chan; cases hser; rfl
      subst hcid
      by_cases hk : kind = k
      · subst hk
        have hrr : upd.read (WorkerHeap.fifo kind cid) = some ch := hread
        rw [Heap.read_after_replace hrep] at hrr
        cases Option.some.inj hrr
        exact hm kind cid c hc_read m hm_in
      · exact (heap_read_fifo_replace_ne_kind hk hrep hread).elim
    · have hrr := Heap.read_after_replace_away hrep ⟨.channel, cid, .fifo kind⟩ (.inr hser)
      rw [hrr] at hread
      unfold Heap.read at hread
      rw [Heap.setEntry_away _ _ _ _ _ _ (.inl (by intro hc; cases hc))] at hread
      exact hm kind cid ch hread m hm_in
  · cases hc_cl

theorem heapMsgs_send {p : Nat} {tags : PageTags} {h h' : WorkerHeap p}
    {k : MessageKind} {tx : ResourceId p .endpoint} {pos : Nat} {v : k.Msg} {out}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (hv : MsgOK (PagesValid tags) k v)
    (hsnd : h.send k tx pos v = some (out, h')) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  unfold WorkerHeap.send at hsnd
  obtain ⟨chan, _, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨c, hc_read, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨⟨rep, c'⟩, hc_snd, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨upd, hrep, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hsnd)
  intro kind cid ch hread m hm_in
  by_cases hser : chan.serial = cid.serial
  · have hcid : cid = chan := by cases cid; cases chan; cases hser; rfl
    subst hcid
    by_cases hk : kind = k
    · subst hk
      have hrr : upd.read (WorkerHeap.fifo kind cid) = some ch := hread
      rw [Heap.read_after_replace hrep] at hrr
      cases Option.some.inj hrr
      unfold Channel.send at hc_snd
      simp only [Option.pure_def, Option.bind_eq_bind, guard] at hc_snd
      split at hc_snd
      · split at hc_snd
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc_snd)
          simp only [List.mem_append, List.mem_singleton] at hm_in
          rcases hm_in with hin | rfl
          · exact hm kind cid c hc_read m hin
          · exact hv
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc_snd)
          exact hm kind cid c hc_read m hm_in
      · cases hc_snd
    · exact (heap_read_fifo_replace_ne_kind hk hrep hread).elim
  · have hrr := Heap.read_after_replace_away hrep ⟨.channel, cid, .fifo kind⟩ (.inr hser)
    rw [hrr] at hread
    exact hm kind cid ch hread m hm_in

theorem heapMsgs_receive {p : Nat} {tags : PageTags} {h h' : WorkerHeap p}
    {k : MessageKind} {rx : ResourceId p .endpoint} {got}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (hrcv : h.receive k rx = some (got, h')) :
    (∀ sent, got = some sent → MsgOK (PagesValid tags) k sent.value) ∧
    (∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value) := by
  unfold WorkerHeap.receive at hrcv
  obtain ⟨chan, _, hrcv⟩ := Option.bind_eq_some_iff.mp hrcv
  obtain ⟨c, hc_read, hrcv⟩ := Option.bind_eq_some_iff.mp hrcv
  obtain ⟨⟨got', c'⟩, hc_rcv, hrcv⟩ := Option.bind_eq_some_iff.mp hrcv
  obtain ⟨upd, hrep, hrcv⟩ := Option.bind_eq_some_iff.mp hrcv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrcv)
  constructor
  · intro sent hsent
    subst hsent
    obtain ⟨_, rest, hq, _⟩ := Channel.receive_message.mp hc_rcv
    exact hm k chan c hc_read sent (hq ▸ List.mem_cons_self)
  · intro kind cid ch hread m hm_in
    by_cases hser : chan.serial = cid.serial
    · have hcid : cid = chan := by cases cid; cases chan; cases hser; rfl
      subst hcid
      by_cases hk : kind = k
      · subst hk
        have hrr : upd.read (WorkerHeap.fifo kind cid) = some ch := hread
        rw [Heap.read_after_replace hrep] at hrr
        cases Option.some.inj hrr
        cases got' with
        | some sent =>
          obtain ⟨_, rest, hq, rfl⟩ := Channel.receive_message.mp hc_rcv
          exact hm kind cid c hc_read m (hq ▸ List.mem_cons_of_mem _ hm_in)
        | none =>
          obtain ⟨_, _, _, rfl⟩ := Channel.receive_disconnected.mp hc_rcv
          exact hm kind cid ch hc_read m hm_in
      · exact (heap_read_fifo_replace_ne_kind hk hrep hread).elim
    · have hrr := Heap.read_after_replace_away hrep ⟨.channel, cid, .fifo kind⟩ (.inr hser)
      rw [hrr] at hread
      exact hm kind cid ch hread m hm_in

theorem heapMsgs_dropEnd {p : Nat} {tags : PageTags} {h h' : WorkerHeap p}
    {k : MessageKind} {role : EndRole} {id : ResourceId p .endpoint} {drops}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (hdrop : h.dropEnd k role id = some (drops, h')) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  unfold WorkerHeap.dropEnd at hdrop
  obtain ⟨⟨chan, h1⟩, hrem, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
  obtain ⟨c, hc_read, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
  have hc_read0 : h.read (WorkerHeap.fifo k chan) = some c := by
    have hr := heap_read_fifo_remove_nonchannel (by intro hc; cases hc) hrem k chan
    exact hr.symm.trans hc_read
  cases role with
  | sender =>
    dsimp only at hdrop
    obtain ⟨c', hc_op, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
    obtain ⟨⟨_, c''⟩, hpure, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hpure)
    obtain ⟨upd, hrep, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hdrop)
    unfold Channel.dropSender at hc_op
    simp only [Option.pure_def, Option.bind_eq_bind, guard] at hc_op
    split at hc_op
    · cases Option.some.inj hc_op
      intro kind cid ch hread m hm_in
      by_cases hser : chan.serial = cid.serial
      · have hcid : cid = chan := by cases cid; cases chan; cases hser; rfl
        subst hcid
        by_cases hk : kind = k
        · subst hk
          have hrr : upd.read (WorkerHeap.fifo kind cid) = some ch := hread
          rw [Heap.read_after_replace hrep] at hrr
          cases Option.some.inj hrr
          exact hm kind cid c hc_read0 m hm_in
        · exact (heap_read_fifo_replace_ne_kind hk hrep hread).elim
      · have hrr := Heap.read_after_replace_away hrep ⟨.channel, cid, .fifo kind⟩ (.inr hser)
        rw [hrr] at hread
        rw [heap_read_fifo_remove_nonchannel (by intro hc; cases hc) hrem] at hread
        exact hm kind cid ch hread m hm_in
    · cases hc_op
  | receiver =>
    dsimp only at hdrop
    obtain ⟨⟨toDrop, c'⟩, hc_op, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
    obtain ⟨upd, hrep, hdrop⟩ := Option.bind_eq_some_iff.mp hdrop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hdrop)
    unfold Channel.dropReceiver at hc_op
    simp only [Option.pure_def, Option.bind_eq_bind, guard] at hc_op
    split at hc_op
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc_op)
      intro kind cid ch hread m hm_in
      by_cases hser : chan.serial = cid.serial
      · have hcid : cid = chan := by cases cid; cases chan; cases hser; rfl
        subst hcid
        by_cases hk : kind = k
        · subst hk
          have hrr : upd.read (WorkerHeap.fifo kind cid) = some ch := hread
          rw [Heap.read_after_replace hrep] at hrr
          cases Option.some.inj hrr
          cases hm_in
        · exact (heap_read_fifo_replace_ne_kind hk hrep hread).elim
      · have hrr := Heap.read_after_replace_away hrep ⟨.channel, cid, .fifo kind⟩ (.inr hser)
        rw [hrr] at hread
        rw [heap_read_fifo_remove_nonchannel (by intro hc; cases hc) hrem] at hread
        exact hm kind cid ch hread m hm_in
    · cases hc_op

theorem heapMsgs_scopePush {p : Nat} {tags : PageTags} {h h' : WorkerHeap p}
    {lane heart depth flag gid}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (hsp : h.scopePush lane heart depth flag = some (gid, h')) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  unfold WorkerHeap.scopePush at hsp
  obtain ⟨tls, _, hsp⟩ := Option.bind_eq_some_iff.mp hsp
  obtain ⟨_, _, hsp⟩ := Option.bind_eq_some_iff.mp hsp
  obtain ⟨upd, hrep, hsp⟩ := Option.bind_eq_some_iff.mp hsp
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
  intro kind cid ch hread
  rw [heap_read_fifo_replace_nonchannel (by intro hc; cases hc) hrep] at hread
  unfold Heap.read at hread
  rw [Heap.setEntry_away _ _ _ _ _ _ (.inl (by intro hc; cases hc))] at hread
  exact hm kind cid ch hread

theorem heapMsgs_scopePop {p : Nat} {tags : PageTags} {h h' : WorkerHeap p} {lane gid}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value)
    (hsp : h.scopePop lane gid = some h') :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  unfold WorkerHeap.scopePop at hsp
  obtain ⟨tls, _, hsp⟩ := Option.bind_eq_some_iff.mp hsp
  cases hgs : tls.guards with
  | nil => simp [hgs] at hsp
  | cons cur rem =>
    simp only [hgs] at hsp
    by_cases hcur : cur = gid
    · simp only [hcur, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hsp
      obtain ⟨⟨restore, rel⟩, hrem, hsp⟩ := Option.bind_eq_some_iff.mp hsp
      by_cases hln : restore.lane = lane
      · simp only [hln, ↓reduceIte, Option.bind_some] at hsp
        intro kind cid ch hread
        rw [heap_read_fifo_replace_nonchannel (by intro hc; cases hc) hsp] at hread
        rw [heap_read_fifo_remove_nonchannel (by intro hc; cases hc) hrem] at hread
        exact hm kind cid ch hread
      · simp [hln] at hsp
    · simp [hcur, guard] at hsp

/-! #### `PageCellsInv` step lemmas for page-cache and mutex/OnceLock operations -/

/-- Allocation of a `.residents k` mutex extends `tags` with `resTag nextId = some (k, img)`. -/
theorem PageCellsInv.step_mutexNew_residents {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.mutexNew (.residents k))}
    {reply : Generated.Reply (.mutexNew (.residents k))} {tk : Nat} {preds : List Nat}
    (img : alloc.sync.Arc flat.Image)
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.mutexNew (.residents k), arg, reply, tk⟩ t preds)
    (hparked : ResidentsParkedOK k img arg) :
    let tags' := tags.setRes s.stdMutexes.nextId (k, img)
    tags.Le tags' ∧ reply.cell = s.stdMutexes.nextId ∧ tags'.resTag reply.cell = some (k, img) ∧
      PageCellsInv tags' t := by
  obtain ⟨hrep, ht, -⟩ := heff
  have hcell : reply.cell = s.stdMutexes.nextId := by rw [hrep]
  have hle : tags.Le (tags.setRes s.stdMutexes.nextId (k, img)) :=
    PageTags.le_setRes (hs.resFresh _ (Nat.le_refl _))
  have hm_eq : t.stdMutexes = s.stdMutexes.alloc (.residents k) arg := by rw [ht]
  have ho_eq : t.onceLocks = s.onceLocks := by rw [ht]
  have hh_eq : t.heap = s.heap := by rw [ht]
  refine ⟨hle, hcell, by simp [PageTags.setRes, hcell], ?_⟩
  constructor
  · intro id hid
    rw [hm_eq] at hid
    dsimp only [StdMutexState.alloc, StdMutexState.set] at hid
    dsimp only [PageTags.setRes]
    rw [ite_eq_right (by omega)]
    exact hs.resFresh id (by omega)
  · intro id hid
    exact hs.superFresh id (ho_eq ▸ hid)
  · intro id hid
    exact hs.pageFresh id (ho_eq ▸ hid)
  · intro k' id hid
    rw [hm_eq] at hid ⊢
    dsimp only [StdMutexState.alloc] at hid ⊢
    rw [StdMutexState.set_entries_ne (.inr (by omega))]
    exact hs.resEntryFresh k' id (by omega)
  · exact ho_eq ▸ hs.olEntryFresh
  · intro k' id cell hent
    rw [hm_eq] at hent
    dsimp only [StdMutexState.alloc] at hent
    by_cases h1 : k' = k ∧ id = s.stdMutexes.nextId
    · rcases h1 with ⟨rfl, rfl⟩
      exact ⟨img, by simp [PageTags.setRes]⟩
    · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ s.stdMutexes.nextId := by
        by_cases hk : k' = k
        · right; intro hid; exact h1 ⟨hk, hid⟩
        · left; intro hm; cases hm; exact hk rfl
      rw [StdMutexState.set_entries_ne hne] at hent
      obtain ⟨img', himg'⟩ := hs.resAlloc k' id cell hent
      exact ⟨img', hle.1 id _ himg'⟩
  · intro k' id cell img' hent hpois htag
    rw [hm_eq] at hent
    dsimp only [StdMutexState.alloc] at hent
    by_cases hid : id = s.stdMutexes.nextId
    · subst hid
      by_cases hk : k' = k
      · subst hk
        rw [StdMutexState.set_entries_eq] at hent
        cases Option.some.inj hent
        simp only [PageTags.setRes, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htag
        rw [← htag.2]
        exact hparked
      · rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h; exact hk rfl))] at hent
        rw [hs.resEntryFresh k' _ (Nat.le_refl _)] at hent
        cases hent
    · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ s.stdMutexes.nextId := .inr hid
      rw [StdMutexState.set_entries_ne hne] at hent
      simp only [PageTags.setRes, ite_eq_right hid] at htag
      exact hs.resInv k' id cell img' hent hpois htag
  · exact ho_eq ▸ hs.superAlloc
  · exact ho_eq ▸ hs.superInv
  · exact ho_eq ▸ hs.pageAlloc
  · exact ho_eq ▸ hs.pageInv
  · intro kind cid ch hread m hm_in
    exact MsgOK.mono (PagesValid.mono hle) (hs.heapMsgs kind cid ch (hh_eq ▸ hread) m hm_in)

/-- Allocation of a `(k, .super)` OnceLock extends `tags` with `superTag nextId = some (k, img, si)`. -/
theorem PageCellsInv.step_onceLockNew_super {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.onceLockNew k .super)}
    {reply : Generated.Reply (.onceLockNew k .super)} {tk : Nat} {preds : List Nat}
    (img : alloc.sync.Arc flat.Image) (si : Nat)
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.onceLockNew k .super, arg, reply, tk⟩ t preds) :
    let tags' := tags.setSuper s.onceLocks.nextId (k, img, si)
    tags.Le tags' ∧ reply.cell = s.onceLocks.nextId ∧ tags'.superTag reply.cell = some (k, img, si) ∧
      PageCellsInv tags' t := by
  obtain ⟨hrep, ht, -⟩ := heff
  have hcell : reply.cell = s.onceLocks.nextId := by rw [hrep]
  have hle : tags.Le (tags.setSuper s.onceLocks.nextId (k, img, si)) :=
    PageTags.le_setSuper (hs.superFresh _ (Nat.le_refl _))
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq : t.onceLocks = s.onceLocks.alloc k .super := by rw [ht]
  have hh_eq : t.heap = s.heap := by rw [ht]
  refine ⟨hle, hcell, by simp [PageTags.setSuper, hcell], ?_⟩
  constructor
  · exact hm_eq ▸ hs.resFresh
  · intro id hid
    rw [ho_eq] at hid
    dsimp only [OnceLockState.alloc, OnceLockState.set] at hid
    dsimp only [PageTags.setSuper]
    rw [ite_eq_right (by omega)]
    exact hs.superFresh id (by omega)
  · intro id hid
    rw [ho_eq] at hid
    dsimp only [OnceLockState.alloc, OnceLockState.set] at hid
    exact hs.pageFresh id (by omega)
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    dsimp only [OnceLockState.alloc] at hid ⊢
    rw [OnceLockState.set_entries_ne (.inr (.inr (by omega)))]
    exact hs.olEntryFresh k' lv' id (by omega)
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell hent
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    by_cases hid : id = s.onceLocks.nextId
    · subst hid
      by_cases hk : k' = k
      · subst hk
        exact ⟨img, si, by simp [PageTags.setSuper]⟩
      · rw [OnceLockState.set_entries_ne (.inl hk)] at hent
        rw [hs.olEntryFresh k' .super _ (Nat.le_refl _)] at hent
        cases hent
    · rw [OnceLockState.set_entries_ne (.inr (.inr hid))] at hent
      obtain ⟨img', si', htag⟩ := hs.superAlloc k' id cell hent
      exact ⟨img', si', hle.2.1 id _ htag⟩
  · intro k' id cell img' si' sub hent htag hval
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    by_cases hid : id = s.onceLocks.nextId
    · subst hid
      by_cases hk : k' = k
      · subst hk
        rw [OnceLockState.set_entries_eq] at hent
        cases Option.some.inj hent
        cases hval
      · rw [OnceLockState.set_entries_ne (.inl hk)] at hent
        rw [hs.olEntryFresh k' .super _ (Nat.le_refl _)] at hent
        cases hent
    · rw [OnceLockState.set_entries_ne (.inr (.inr hid))] at hent
      simp only [PageTags.setSuper, ite_eq_right hid] at htag
      exact hs.superInv k' id cell img' si' sub hent htag hval
  · intro k' id cell hent
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at hent
    exact hs.pageAlloc k' id cell hent
  · intro k' id cell img' pg' vals hent htag hval
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at hent
    exact hs.pageInv k' id cell img' pg' vals hent htag hval
  · intro kind cid ch hread m hm_in
    exact MsgOK.mono (PagesValid.mono hle) (hs.heapMsgs kind cid ch (hh_eq ▸ hread) m hm_in)

/-- Allocation of a `(k, .page)` OnceLock extends `tags` with `pageTag nextId = some (k, img, pg)`. -/
theorem PageCellsInv.step_onceLockNew_page {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.onceLockNew k .page)}
    {reply : Generated.Reply (.onceLockNew k .page)} {tk : Nat} {preds : List Nat}
    (img : alloc.sync.Arc flat.Image) (pg : Nat)
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.onceLockNew k .page, arg, reply, tk⟩ t preds) :
    let tags' := tags.setPage s.onceLocks.nextId (k, img, pg)
    tags.Le tags' ∧ reply.cell = s.onceLocks.nextId ∧ tags'.pageTag reply.cell = some (k, img, pg) ∧
      PageCellsInv tags' t := by
  obtain ⟨hrep, ht, -⟩ := heff
  have hcell : reply.cell = s.onceLocks.nextId := by rw [hrep]
  have hle : tags.Le (tags.setPage s.onceLocks.nextId (k, img, pg)) :=
    PageTags.le_setPage (hs.pageFresh _ (Nat.le_refl _))
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq : t.onceLocks = s.onceLocks.alloc k .page := by rw [ht]
  have hh_eq : t.heap = s.heap := by rw [ht]
  refine ⟨hle, hcell, by simp [PageTags.setPage, hcell], ?_⟩
  constructor
  · exact hm_eq ▸ hs.resFresh
  · intro id hid
    rw [ho_eq] at hid
    dsimp only [OnceLockState.alloc, OnceLockState.set] at hid
    exact hs.superFresh id (by omega)
  · intro id hid
    rw [ho_eq] at hid
    dsimp only [OnceLockState.alloc, OnceLockState.set] at hid
    dsimp only [PageTags.setPage]
    rw [ite_eq_right (by omega)]
    exact hs.pageFresh id (by omega)
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    dsimp only [OnceLockState.alloc] at hid ⊢
    rw [OnceLockState.set_entries_ne (.inr (.inr (by omega)))]
    exact hs.olEntryFresh k' lv' id (by omega)
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell hent
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at hent
    exact hs.superAlloc k' id cell hent
  · intro k' id cell img' si' sub hent htag hval j hj
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at hent
    exact hle.2.2 _ _ (hs.superInv k' id cell img' si' sub hent htag hval j hj)
  · intro k' id cell hent
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    by_cases hid : id = s.onceLocks.nextId
    · subst hid
      by_cases hk : k' = k
      · subst hk
        exact ⟨img, pg, by simp [PageTags.setPage]⟩
      · rw [OnceLockState.set_entries_ne (.inl hk)] at hent
        rw [hs.olEntryFresh k' .page _ (Nat.le_refl _)] at hent
        cases hent
    · rw [OnceLockState.set_entries_ne (.inr (.inr hid))] at hent
      obtain ⟨img', pg', htag⟩ := hs.pageAlloc k' id cell hent
      exact ⟨img', pg', hle.2.2 id _ htag⟩
  · intro k' id cell img' pg' vals hent htag hval
    rw [ho_eq] at hent
    dsimp only [OnceLockState.alloc] at hent
    by_cases hid : id = s.onceLocks.nextId
    · subst hid
      by_cases hk : k' = k
      · subst hk
        rw [OnceLockState.set_entries_eq] at hent
        cases Option.some.inj hent
        cases hval
      · rw [OnceLockState.set_entries_ne (.inl hk)] at hent
        rw [hs.olEntryFresh k' .page _ (Nat.le_refl _)] at hent
        cases hent
    · rw [OnceLockState.set_entries_ne (.inr (.inr hid))] at hent
      simp only [PageTags.setPage, ite_eq_right hid] at htag
      exact hs.pageInv k' id cell img' pg' vals hent htag hval
  · intro kind cid ch hread m hm_in
    exact MsgOK.mono (PagesValid.mono hle) (hs.heapMsgs kind cid ch (hh_eq ▸ hread) m hm_in)

/-- Locking a `.residents k` mutex preserves `PageCellsInv` and, when unpoisoned (`.Ok guard`),
delivers `ResidentsParkedOK k img guard.val` for the cell's tagged image. -/
theorem PageCellsInv.step_mutexLock_residents {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.mutexLock (.residents k))}
    {reply : Generated.Reply (.mutexLock (.residents k))} {tk : Nat} {preds : List Nat}
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.mutexLock (.residents k), arg, reply, tk⟩ t preds) :
    (∀ guard img, reply = .Ok guard → tags.resTag arg.cell = some (k, img) →
      guard.cell = arg.cell ∧ ResidentsParkedOK k img guard.val) ∧
    (∃ img, tags.resTag arg.cell = some (k, img)) ∧
    PageCellsInv tags t := by
  obtain ⟨cell, poisoned, val, cell', hent, hacq, hrep, ht, -⟩ := heff
  unfold Mutex.acquire at hacq
  simp only [Option.pure_def, Option.bind_eq_bind, guard] at hacq
  split at hacq
  · obtain ⟨hpv, rfl⟩ := Prod.mk.inj (Option.some.inj hacq)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
    have halloc := hs.resAlloc k arg.cell cell hent
    have hm_eq := congrArg CellState.stdMutexes ht; dsimp only at hm_eq
    have ho_eq : t.onceLocks = s.onceLocks := by rw [ht]
    have hh_eq : t.heap = s.heap := by rw [ht]
    refine ⟨?_, halloc, ?_⟩
    · intro guard img hok htag
      rw [hrep] at hok
      cases hpois : cell.poisoned with
      | true => simp [hpois] at hok
      | false =>
        simp only [hpois, Bool.false_eq_true, ↓reduceIte] at hok
        cases core.result.Result.Ok.inj hok
        exact ⟨rfl, hs.resInv k arg.cell cell img hent hpois htag⟩
    · constructor
      · exact (by rw [hm_eq]; rfl : t.stdMutexes.nextId = s.stdMutexes.nextId) ▸ hs.resFresh
      · exact ho_eq ▸ hs.superFresh
      · exact ho_eq ▸ hs.pageFresh
      · intro k' id hid
        rw [hm_eq] at hid ⊢
        have hid' : s.stdMutexes.nextId ≤ id := hid
        have hne : id ≠ arg.cell := by
          intro heq; subst heq
          have := hs.resEntryFresh k arg.cell hid'
          rw [this] at hent; cases hent
        rw [StdMutexState.set_entries_ne (.inr hne)]
        exact hs.resEntryFresh k' id hid'
      · exact ho_eq ▸ hs.olEntryFresh
      · intro k' id c' h'
        rw [hm_eq] at h'
        by_cases h1 : k' = k ∧ id = arg.cell
        · rcases h1 with ⟨rfl, rfl⟩; exact halloc
        · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ arg.cell := by
            by_cases hk : k' = k
            · right; intro hid; exact h1 ⟨hk, hid⟩
            · left; intro hm; cases hm; exact hk rfl
          rw [StdMutexState.set_entries_ne hne] at h'
          exact hs.resAlloc k' id c' h'
      · intro k' id c' img' h' hpois htag
        rw [hm_eq] at h'
        by_cases h1 : k' = k ∧ id = arg.cell
        · rcases h1 with ⟨rfl, rfl⟩
          rw [StdMutexState.set_entries_eq] at h'
          cases Option.some.inj h'
          exact hs.resInv k' arg.cell cell img' hent hpois htag
        · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ arg.cell := by
            by_cases hk : k' = k
            · right; intro hid; exact h1 ⟨hk, hid⟩
            · left; intro hm; cases hm; exact hk rfl
          rw [StdMutexState.set_entries_ne hne] at h'
          exact hs.resInv k' id c' img' h' hpois htag
      · exact ho_eq ▸ hs.superAlloc
      · exact ho_eq ▸ hs.superInv
      · exact ho_eq ▸ hs.pageAlloc
      · exact ho_eq ▸ hs.pageInv
      · exact hh_eq ▸ hs.heapMsgs
  · cases hacq

/-- Unlocking a `.residents k` mutex preserves `PageCellsInv` when the written value satisfies
`ResidentsParkedOK`. -/
theorem PageCellsInv.step_mutexUnlock_residents {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.mutexUnlock (.residents k))}
    {reply : Generated.Reply (.mutexUnlock (.residents k))} {tk : Nat} {preds : List Nat}
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.mutexUnlock (.residents k), arg, reply, tk⟩ t preds)
    (hparked : ∀ img, tags.resTag arg.cell = some (k, img) → ResidentsParkedOK k img arg.val) :
    PageCellsInv tags t := by
  obtain ⟨cell, cell', hent, hrel, ht, -⟩ := heff
  unfold Mutex.release at hrel
  cases hhold : cell.holder with
  | none => simp [hhold] at hrel
  | some hp =>
    simp only [hhold, Option.pure_def, Option.bind_eq_bind, Option.bind_some, guard] at hrel
    split at hrel
    · cases Option.some.inj hrel
      have halloc := hs.resAlloc k arg.cell cell hent
      have hm_eq := congrArg CellState.stdMutexes ht; dsimp only at hm_eq
      have ho_eq : t.onceLocks = s.onceLocks := by rw [ht]
      have hh_eq : t.heap = s.heap := by rw [ht]
      constructor
      · exact (by rw [hm_eq]; rfl : t.stdMutexes.nextId = s.stdMutexes.nextId) ▸ hs.resFresh
      · exact ho_eq ▸ hs.superFresh
      · exact ho_eq ▸ hs.pageFresh
      · intro k' id hid
        rw [hm_eq] at hid ⊢
        have hid' : s.stdMutexes.nextId ≤ id := hid
        have hne : id ≠ arg.cell := by
          intro heq; subst heq
          have := hs.resEntryFresh k arg.cell hid'
          rw [this] at hent; cases hent
        rw [StdMutexState.set_entries_ne (.inr hne)]
        exact hs.resEntryFresh k' id hid'
      · exact ho_eq ▸ hs.olEntryFresh
      · intro k' id c' h'
        rw [hm_eq] at h'
        by_cases h1 : k' = k ∧ id = arg.cell
        · rcases h1 with ⟨rfl, rfl⟩; exact halloc
        · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ arg.cell := by
            by_cases hk : k' = k
            · right; intro hid; exact h1 ⟨hk, hid⟩
            · left; intro hm; cases hm; exact hk rfl
          rw [StdMutexState.set_entries_ne hne] at h'
          exact hs.resAlloc k' id c' h'
      · intro k' id c' img' h' hpois htag
        rw [hm_eq] at h'
        by_cases h1 : k' = k ∧ id = arg.cell
        · rcases h1 with ⟨rfl, rfl⟩
          rw [StdMutexState.set_entries_eq] at h'
          cases Option.some.inj h'
          exact hparked img' htag
        · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ arg.cell := by
            by_cases hk : k' = k
            · right; intro hid; exact h1 ⟨hk, hid⟩
            · left; intro hm; cases hm; exact hk rfl
          rw [StdMutexState.set_entries_ne hne] at h'
          exact hs.resInv k' id c' img' h' hpois htag
      · exact ho_eq ▸ hs.superAlloc
      · exact ho_eq ▸ hs.superInv
      · exact ho_eq ▸ hs.pageAlloc
      · exact ho_eq ▸ hs.pageInv
      · exact hh_eq ▸ hs.heapMsgs
    · cases hrel

/-- Every live `.residents` mutex holder was acquired with `onEntry = false`, so `.unwindMutex`
poisons it unconditionally. -/
def ResidentsHolderNormal {p : Nat} (s : CellState p) : Prop :=
  ∀ k id cell owner onEntry,
    s.stdMutexes.entries (.residents k) id = some cell →
    cell.holder = some (owner, onEntry) → onEntry = false

theorem PageCellsInv.step_unwindMutex_residents {p : Nat} {tags : PageTags} {s t : CellState p}
    {k : PageRecordKind} {cellId : Nat} {val : (MutexKind.residents k).Value}
    {lane : ResourceId p .lane} {ticket : ResourceId p .invocation} {pos : Nat}
    (hs : PageCellsInv tags s)
    (hnorm : ResidentsHolderNormal s)
    (heff : ∃ cell cell', s.stdMutexes.entries (.residents k) cellId = some cell ∧
      cell.release (lane, ticket) pos true val = some cell' ∧
      t = { s with draws := t.draws, stdMutexes := s.stdMutexes.set (.residents k) cellId (some cell') }) :
    PageCellsInv tags t := by
  obtain ⟨cell, cell', hent, hrel, ht⟩ := heff
  unfold Mutex.release at hrel
  cases hhold : cell.holder with
  | none => simp [hhold] at hrel
  | some hp =>
    obtain ⟨holder, onEntry⟩ := hp
    have hon : onEntry = false := hnorm k cellId cell holder onEntry hent hhold
    subst hon
    simp only [hhold, Option.pure_def, Option.bind_eq_bind, Option.bind_some, guard] at hrel
    split at hrel
    · cases Option.some.inj hrel
      have halloc := hs.resAlloc k cellId cell hent
      have hm_eq := congrArg CellState.stdMutexes ht; dsimp only at hm_eq
      have ho_eq : t.onceLocks = s.onceLocks := by rw [ht]
      have hh_eq : t.heap = s.heap := by rw [ht]
      constructor
      · exact (by rw [hm_eq]; rfl : t.stdMutexes.nextId = s.stdMutexes.nextId) ▸ hs.resFresh
      · exact ho_eq ▸ hs.superFresh
      · exact ho_eq ▸ hs.pageFresh
      · intro k' id hid
        rw [hm_eq] at hid ⊢
        have hid' : s.stdMutexes.nextId ≤ id := hid
        have hne : id ≠ cellId := by
          intro heq; subst heq
          have := hs.resEntryFresh k id hid'
          rw [this] at hent; cases hent
        rw [StdMutexState.set_entries_ne (.inr hne)]
        exact hs.resEntryFresh k' id hid'
      · exact ho_eq ▸ hs.olEntryFresh
      · intro k' id c' h'
        rw [hm_eq] at h'
        by_cases h1 : k' = k ∧ id = cellId
        · rcases h1 with ⟨rfl, rfl⟩; exact halloc
        · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ cellId := by
            by_cases hk : k' = k
            · right; intro hid; exact h1 ⟨hk, hid⟩
            · left; intro hm; cases hm; exact hk rfl
          rw [StdMutexState.set_entries_ne hne] at h'
          exact hs.resAlloc k' id c' h'
      · intro k' id c' img' h' hpois htag
        rw [hm_eq] at h'
        by_cases h1 : k' = k ∧ id = cellId
        · rcases h1 with ⟨rfl, rfl⟩
          rw [StdMutexState.set_entries_eq] at h'
          cases Option.some.inj h'
          simp at hpois
        · have hne : MutexKind.residents k' ≠ MutexKind.residents k ∨ id ≠ cellId := by
            by_cases hk : k' = k
            · right; intro hid; exact h1 ⟨hk, hid⟩
            · left; intro hm; cases hm; exact hk rfl
          rw [StdMutexState.set_entries_ne hne] at h'
          exact hs.resInv k' id c' img' h' hpois htag
      · exact ho_eq ▸ hs.superAlloc
      · exact ho_eq ▸ hs.superInv
      · exact ho_eq ▸ hs.pageAlloc
      · exact ho_eq ▸ hs.pageInv
      · exact hh_eq ▸ hs.heapMsgs
    · cases hrel

/-- Initializing a `.super` OnceLock preserves `PageCellsInv` when all sub-cells are tagged. -/
theorem PageCellsInv.step_onceLockInit_super {p : Nat} {tags : PageTags} {s t : CellState p}
    {k : PageRecordKind} {ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)}
    {sub : OnceLockLevel.super.Value k}
    (hs : PageCellsInv tags s)
    (hent : s.onceLocks.entries k .super ol.cell = some ⟨none, none⟩)
    (ht : t = { s with draws := t.draws, onceLocks := s.onceLocks.set k .super ol.cell (some ⟨some sub, none⟩) })
    (hsub : ∀ img si, tags.superTag ol.cell = some (k, img, si) →
      ∀ j, (hj : j < sub.val.length) → tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j)) :
    PageCellsInv tags t := by
  have halloc := hs.superAlloc k ol.cell ⟨none, none⟩ hent
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq : t.onceLocks = s.onceLocks.set k .super ol.cell (some ⟨some sub, none⟩) := by rw [ht]
  have hh_eq : t.heap = s.heap := by rw [ht]
  constructor
  · exact hm_eq ▸ hs.resFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.superFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.pageFresh
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    have hid' : s.onceLocks.nextId ≤ id := hid
    have hne : id ≠ ol.cell := by
      intro heq; subst heq
      have := hs.olEntryFresh k .super ol.cell hid'
      rw [this] at hent; cases hent
    rw [OnceLockState.set_entries_ne (.inr (.inr hne))]
    exact hs.olEntryFresh k' lv' id hid'
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell h'
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = ol.cell
    · rcases h1 with ⟨rfl, rfl⟩; exact halloc
    · have hne : k' ≠ k ∨ OnceLockLevel.super ≠ OnceLockLevel.super ∨ id ≠ ol.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.superAlloc k' id cell h'
  · intro k' id cell img' si' sub' h' htag hval
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = ol.cell
    · rcases h1 with ⟨rfl, rfl⟩
      rw [OnceLockState.set_entries_eq] at h'
      cases Option.some.inj h'
      cases Option.some.inj hval
      exact hsub img' si' htag
    · have hne : k' ≠ k ∨ OnceLockLevel.super ≠ OnceLockLevel.super ∨ id ≠ ol.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.superInv k' id cell img' si' sub' h' htag hval
  · intro k' id cell h'
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.pageAlloc k' id cell h'
  · intro k' id cell img' pg' vals h' htag hval
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.pageInv k' id cell img' pg' vals h' htag hval
  · exact hh_eq ▸ hs.heapMsgs

/-- Initializing a `.page` OnceLock preserves `PageCellsInv` when the page slice satisfies
`DecodedPageOK`. -/
theorem PageCellsInv.step_onceLockInit_page {p : Nat} {tags : PageTags} {s t : CellState p}
    {k : PageRecordKind} {ol : std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)}
    {vals : OnceLockLevel.page.Value k}
    (hs : PageCellsInv tags s)
    (hent : s.onceLocks.entries k .page ol.cell = some ⟨none, none⟩)
    (ht : t = { s with draws := t.draws, onceLocks := s.onceLocks.set k .page ol.cell (some ⟨some vals, none⟩) })
    (hvals : ∀ img pg, tags.pageTag ol.cell = some (k, img, pg) → DecodedPageOK k img pg vals) :
    PageCellsInv tags t := by
  have halloc := hs.pageAlloc k ol.cell ⟨none, none⟩ hent
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq : t.onceLocks = s.onceLocks.set k .page ol.cell (some ⟨some vals, none⟩) := by rw [ht]
  have hh_eq : t.heap = s.heap := by rw [ht]
  constructor
  · exact hm_eq ▸ hs.resFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.superFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.pageFresh
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    have hid' : s.onceLocks.nextId ≤ id := hid
    have hne : id ≠ ol.cell := by
      intro heq; subst heq
      have := hs.olEntryFresh k .page ol.cell hid'
      rw [this] at hent; cases hent
    rw [OnceLockState.set_entries_ne (.inr (.inr hne))]
    exact hs.olEntryFresh k' lv' id hid'
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell h'
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.superAlloc k' id cell h'
  · intro k' id cell img' si' sub' h' htag hval
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.superInv k' id cell img' si' sub' h' htag hval
  · intro k' id cell h'
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = ol.cell
    · rcases h1 with ⟨rfl, rfl⟩; exact halloc
    · have hne : k' ≠ k ∨ OnceLockLevel.page ≠ OnceLockLevel.page ∨ id ≠ ol.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.pageAlloc k' id cell h'
  · intro k' id cell img' pg' vals' h' htag hval
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = ol.cell
    · rcases h1 with ⟨rfl, rfl⟩
      rw [OnceLockState.set_entries_eq] at h'
      cases Option.some.inj h'
      cases Option.some.inj hval
      exact hvals img' pg' htag
    · have hne : k' ≠ k ∨ OnceLockLevel.page ≠ OnceLockLevel.page ∨ id ≠ ol.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.pageInv k' id cell img' pg' vals' h' htag hval
  · exact hh_eq ▸ hs.heapMsgs

/-- `onceLockGetMut` preserves `PageCellsInv` and extracts the `.page` tags of any `some sub`
returned. -/
theorem PageCellsInv.step_onceLockGetMut {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.onceLockGetMut k)}
    {reply : Generated.Reply (.onceLockGetMut k)} {tk : Nat} {preds : List Nat}
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.onceLockGetMut k, arg, reply, tk⟩ t preds) :
    reply.2 = (fun _ => arg) ∧
    (∃ img si, tags.superTag arg.cell = some (k, img, si)) ∧
    (∀ sub img si, reply.1 = some sub → tags.superTag arg.cell = some (k, img, si) →
      ∀ j, (hj : j < sub.val.length) → tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j)) ∧
    PageCellsInv tags t := by
  obtain ⟨hent, hback, ht, -⟩ := heff
  have halloc := hs.superAlloc k arg.cell _ hent
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq := congrArg CellState.onceLocks ht; dsimp only at ho_eq
  have hh_eq : t.heap = s.heap := by rw [ht]
  refine ⟨hback, halloc, fun sub img si hval htag => hs.superInv k arg.cell _ img si sub hent htag hval, ?_⟩
  constructor
  · exact hm_eq ▸ hs.resFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.superFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.pageFresh
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    have hid' : s.onceLocks.nextId ≤ id := hid
    have hne : id ≠ arg.cell := by
      intro heq; subst heq
      have := hs.olEntryFresh k .super arg.cell hid'
      rw [this] at hent; cases hent
    rw [OnceLockState.set_entries_ne (.inr (.inr hne))]
    exact hs.olEntryFresh k' lv' id hid'
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell h'
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = arg.cell
    · rcases h1 with ⟨rfl, rfl⟩; exact halloc
    · have hne : k' ≠ k ∨ OnceLockLevel.super ≠ OnceLockLevel.super ∨ id ≠ arg.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.superAlloc k' id cell h'
  · intro k' id cell img' si' sub' h' htag hval
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = arg.cell
    · rcases h1 with ⟨rfl, rfl⟩
      rw [OnceLockState.set_entries_eq] at h'
      cases Option.some.inj h'
      exact hs.superInv k' arg.cell _ img' si' sub' hent htag hval
    · have hne : k' ≠ k ∨ OnceLockLevel.super ≠ OnceLockLevel.super ∨ id ≠ arg.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.superInv k' id cell img' si' sub' h' htag hval
  · intro k' id cell h'
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.pageAlloc k' id cell h'
  · intro k' id cell img' pg' vals h' htag hval
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.pageInv k' id cell img' pg' vals h' htag hval
  · exact hh_eq ▸ hs.heapMsgs

/-- `onceLockGetMutBack` preserves `PageCellsInv` when any written `some sub` has properly tagged
`.page` cells. -/
theorem PageCellsInv.step_onceLockGetMutBack {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.onceLockGetMutBack k)}
    {reply : Generated.Reply (.onceLockGetMutBack k)} {tk : Nat} {preds : List Nat}
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.onceLockGetMutBack k, arg, reply, tk⟩ t preds)
    (hsub : ∀ sub img si, arg.2 = some sub → tags.superTag reply.cell = some (k, img, si) →
      ∀ j, (hj : j < sub.val.length) → tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j)) :
    PageCellsInv tags t := by
  obtain ⟨_, ⟨held, hent⟩, ht, -⟩ := heff
  have halloc := hs.superAlloc k reply.cell _ hent
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq := congrArg CellState.onceLocks ht; dsimp only at ho_eq
  have hh_eq : t.heap = s.heap := by rw [ht]
  constructor
  · exact hm_eq ▸ hs.resFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.superFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.pageFresh
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    have hid' : s.onceLocks.nextId ≤ id := hid
    have hne : id ≠ reply.cell := by
      intro heq; subst heq
      have := hs.olEntryFresh k .super reply.cell hid'
      rw [this] at hent; cases hent
    rw [OnceLockState.set_entries_ne (.inr (.inr hne))]
    exact hs.olEntryFresh k' lv' id hid'
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell h'
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = reply.cell
    · rcases h1 with ⟨rfl, rfl⟩; exact halloc
    · have hne : k' ≠ k ∨ OnceLockLevel.super ≠ OnceLockLevel.super ∨ id ≠ reply.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.superAlloc k' id cell h'
  · intro k' id cell img' si' sub' h' htag hval
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = reply.cell
    · rcases h1 with ⟨rfl, rfl⟩
      rw [OnceLockState.set_entries_eq] at h'
      cases Option.some.inj h'
      exact hsub sub' img' si' hval htag
    · have hne : k' ≠ k ∨ OnceLockLevel.super ≠ OnceLockLevel.super ∨ id ≠ reply.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.superInv k' id cell img' si' sub' h' htag hval
  · intro k' id cell h'
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.pageAlloc k' id cell h'
  · intro k' id cell img' pg' vals h' htag hval
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.pageInv k' id cell img' pg' vals h' htag hval
  · exact hh_eq ▸ hs.heapMsgs

/-- `onceLockTake` preserves `PageCellsInv` (clearing the `.page` cell to `none`) and extracts
`DecodedPageOK` for any `some vals` returned. -/
theorem PageCellsInv.step_onceLockTake {p : Nat} {tags : PageTags} {s t : CellState p}
    {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {k : PageRecordKind} {arg : Generated.Arg (.onceLockTake k)}
    {reply : Generated.Reply (.onceLockTake k)} {tk : Nat} {preds : List Nat}
    (hs : PageCellsInv tags s)
    (heff : SiteEffect owner tls pos s ⟨.onceLockTake k, arg, reply, tk⟩ t preds) :
    reply.2 = arg ∧
    (∃ img pg, tags.pageTag arg.cell = some (k, img, pg)) ∧
    (∀ vals img pg, reply.1 = some vals → tags.pageTag arg.cell = some (k, img, pg) →
      DecodedPageOK k img pg vals) ∧
    PageCellsInv tags t := by
  obtain ⟨hent, hback, ht, -⟩ := heff
  have halloc := hs.pageAlloc k arg.cell _ hent
  have hm_eq : t.stdMutexes = s.stdMutexes := by rw [ht]
  have ho_eq := congrArg CellState.onceLocks ht; dsimp only at ho_eq
  have hh_eq : t.heap = s.heap := by rw [ht]
  refine ⟨hback, halloc, fun vals img pg hval htag => hs.pageInv k arg.cell _ img pg vals hent htag hval, ?_⟩
  constructor
  · exact hm_eq ▸ hs.resFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.superFresh
  · exact (by rw [ho_eq]; rfl : t.onceLocks.nextId = s.onceLocks.nextId) ▸ hs.pageFresh
  · exact hm_eq ▸ hs.resEntryFresh
  · intro k' lv' id hid
    rw [ho_eq] at hid ⊢
    have hid' : s.onceLocks.nextId ≤ id := hid
    have hne : id ≠ arg.cell := by
      intro heq; subst heq
      have := hs.olEntryFresh k .page arg.cell hid'
      rw [this] at hent; cases hent
    rw [OnceLockState.set_entries_ne (.inr (.inr hne))]
    exact hs.olEntryFresh k' lv' id hid'
  · exact hm_eq ▸ hs.resAlloc
  · exact hm_eq ▸ hs.resInv
  · intro k' id cell h'
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.superAlloc k' id cell h'
  · intro k' id cell img' si' sub' h' htag hval
    rw [ho_eq] at h'
    rw [OnceLockState.set_entries_ne (.inr (.inl (by intro h; cases h)))] at h'
    exact hs.superInv k' id cell img' si' sub' h' htag hval
  · intro k' id cell h'
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = arg.cell
    · rcases h1 with ⟨rfl, rfl⟩; exact halloc
    · have hne : k' ≠ k ∨ OnceLockLevel.page ≠ OnceLockLevel.page ∨ id ≠ arg.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.pageAlloc k' id cell h'
  · intro k' id cell img' pg' vals' h' htag hval
    rw [ho_eq] at h'
    by_cases h1 : k' = k ∧ id = arg.cell
    · rcases h1 with ⟨rfl, rfl⟩
      rw [OnceLockState.set_entries_eq] at h'
      cases Option.some.inj h'
      cases hval
    · have hne : k' ≠ k ∨ OnceLockLevel.page ≠ OnceLockLevel.page ∨ id ≠ arg.cell := by
        by_cases hk : k' = k
        · right; right; intro hid; exact h1 ⟨hk, hid⟩
        · left; exact hk
      rw [OnceLockState.set_entries_ne hne] at h'
      exact hs.pageInv k' id cell img' pg' vals' h' htag hval
  · exact hh_eq ▸ hs.heapMsgs

/-- `ResidentsHolderNormal` holds at process start and is preserved by every `CellEffect`. -/
theorem ResidentsHolderNormal.of_start {A : ABI} {p : Nat} {code : CodeTable A} {s : Resources code p}
    {pub0 : A.State} (hs : ProcessStart s pub0) : ResidentsHolderNormal s.cells := by
  intro k id cell _ _ hent
  rw [hs.stdMutexes] at hent; cases hent

private theorem residentsHolderNormal_of_stdMutexes_eq {p : Nat} {s t : CellState p}
    (h : t.stdMutexes = s.stdMutexes) (hs : ResidentsHolderNormal s) : ResidentsHolderNormal t := by
  intro k id cell own onE hent hhold
  rw [h] at hent
  exact hs k id cell own onE hent hhold

theorem ResidentsHolderNormal.of_siteEffect {p : Nat} {owner : Activation p} {tls : ThreadLocal p}
    {pos : Nat} {s t : CellState p} {r : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s r t preds) (hs : ResidentsHolderNormal s) :
    ResidentsHolderNormal t := by
  obtain ⟨site, arg, val, tk⟩ := r
  cases site with
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ | channelNew _ =>
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.2.1]) hs
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.2.2.1]) hs
  | atomicUpdate | mappedAligned | storeSize | decodedBytes _
  | arcStrongCount _ | arcPtrEqImage
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.1]) hs
  | send _ =>
    obtain ⟨_, _⟩ := arg
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | recv _ =>
    obtain ⟨_, _, -, -, ht⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | senderClone _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | spawn =>
    obtain ⟨_, _⟩ := arg
    cases val with
    | Ok _ => exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.2.1]) hs
    | Err _ => exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.1]) hs
  | processId | fileOpen | fileSyncAll | fsRename | removeFile
  | bufNew | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | mutexNew m =>
    cases m with
    | idle =>
      intro k id cell own onE hent hhold
      rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩
      · have hm := congrArg CellState.stdMutexes ht; dsimp only at hm
        rw [hm] at hent
        split at hent
        · exact hs k id cell own onE hent hhold
        · rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at hent
          exact hs k id cell own onE hent hhold
      · have hm := congrArg CellState.stdMutexes ht; dsimp only at hm
        rw [hm] at hent
        dsimp only [StdMutexState.allocPrivateIdle] at hent
        rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at hent
        exact hs k id cell own onE hent hhold
    | staging =>
      have hm := congrArg CellState.stdMutexes heff.2.1; dsimp only at hm
      intro k id cell own onE hent hhold
      rw [hm] at hent
      split at hent
      · exact hs k id cell own onE hent hhold
      · rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at hent
        exact hs k id cell own onE hent hhold
    | claimQueue | handle =>
      have hm := congrArg CellState.stdMutexes heff.2.1; dsimp only at hm
      intro k id cell own onE hent hhold
      rw [hm] at hent
      dsimp only [StdMutexState.alloc] at hent
      rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at hent
      exact hs k id cell own onE hent hhold
    | residents k0 =>
      have hm := congrArg CellState.stdMutexes heff.2.1; dsimp only at hm
      intro k id cell own onE hent hhold
      rw [hm] at hent
      dsimp only [StdMutexState.alloc] at hent
      by_cases h1 : k = k0 ∧ id = s.stdMutexes.nextId
      · rcases h1 with ⟨rfl, rfl⟩
        rw [StdMutexState.set_entries_eq] at hent
        cases Option.some.inj hent
        cases hhold
      · have hne : MutexKind.residents k ≠ MutexKind.residents k0 ∨ id ≠ s.stdMutexes.nextId := by
          by_cases hk : k = k0
          · right; intro hid; exact h1 ⟨hk, hid⟩
          · left; intro hm; cases hm; exact hk rfl
        rw [StdMutexState.set_entries_ne hne] at hent
        exact hs k id cell own onE hent hhold
  | mutexLock m =>
    obtain ⟨cell0, pois, v0, cell', hent0, hacq, -, ht, -⟩ := heff
    have hm : t.stdMutexes = s.stdMutexes.set m arg.cell (some cell') := by rw [ht]
    unfold Mutex.acquire at hacq
    simp only [Option.pure_def, Option.bind_eq_bind, guard] at hacq
    split at hacq
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hacq)
      intro k id cell own onE hent hhold
      rw [hm] at hent
      by_cases h1 : MutexKind.residents k = m ∧ id = arg.cell
      · rcases h1 with ⟨rfl, rfl⟩
        rw [StdMutexState.set_entries_eq] at hent
        cases Option.some.inj hent
        exact (Prod.mk.inj (Option.some.inj hhold)).2.symm
      · have hne : MutexKind.residents k ≠ m ∨ id ≠ arg.cell := by
          by_cases hmk : MutexKind.residents k = m
          · right; intro hid; exact h1 ⟨hmk, hid⟩
          · left; exact hmk
        rw [StdMutexState.set_entries_ne hne] at hent
        exact hs k id cell own onE hent hhold
    · cases hacq
  | mutexUnlock m =>
    obtain ⟨cell0, cell', hent0, hrel, ht, -⟩ := heff
    have hm : t.stdMutexes = s.stdMutexes.set m arg.cell (some cell') := by rw [ht]
    unfold Mutex.release at hrel
    cases hhold0 : cell0.holder with
    | none => simp [hhold0] at hrel
    | some hp =>
      simp only [hhold0, Option.pure_def, Option.bind_eq_bind, Option.bind_some, guard] at hrel
      split at hrel
      · cases Option.some.inj hrel
        intro k id cell own onE hent hhold
        rw [hm] at hent
        by_cases h1 : MutexKind.residents k = m ∧ id = arg.cell
        · rcases h1 with ⟨rfl, rfl⟩
          rw [StdMutexState.set_entries_eq] at hent
          cases Option.some.inj hent
          cases hhold
        · have hne : MutexKind.residents k ≠ m ∨ id ≠ arg.cell := by
            by_cases hmk : MutexKind.residents k = m
            · right; intro hid; exact h1 ⟨hmk, hid⟩
            · left; exact hmk
          rw [StdMutexState.set_entries_ne hne] at hent
          exact hs k id cell own onE hent hhold
      · cases hrel
  | mutexIntoInner =>
    obtain ⟨_, -, -, -, ht, -⟩ := heff
    have hm : t.stdMutexes = s.stdMutexes.set .handle arg.cell none := by rw [ht]
    intro k id cell own onE hent hhold
    rw [hm] at hent
    rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at hent
    exact hs k id cell own onE hent hhold

theorem ResidentsHolderNormal.of_cellEffect {A : ABI} {p pos : Nat} {s t : CellState p}
    {l : Label A p} {preds : List Nat}
    (heff : CellEffect s l pos t preds) (hs : ResidentsHolderNormal s) :
    ResidentsHolderNormal t := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | envFile _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | returnSite _ =>
    obtain ⟨_, -, heff⟩ := heff
    exact ResidentsHolderNormal.of_siteEffect heff hs
  | unwindMutex m cid val =>
    obtain ⟨_, -, cell0, cell', _, hrel, ht, -⟩ := heff
    have hm : t.stdMutexes = s.stdMutexes.set m cid (some cell') := by rw [ht]
    unfold Mutex.release at hrel
    cases hhold0 : cell0.holder with
    | none => simp [hhold0] at hrel
    | some hp =>
      simp only [hhold0, Option.pure_def, Option.bind_eq_bind, Option.bind_some, guard] at hrel
      split at hrel
      · cases Option.some.inj hrel
        intro k id cell own onE hent hhold
        rw [hm] at hent
        by_cases h1 : MutexKind.residents k = m ∧ id = cid
        · rcases h1 with ⟨rfl, rfl⟩
          rw [StdMutexState.set_entries_eq] at hent
          cases Option.some.inj hent
          cases hhold
        · have hne : MutexKind.residents k ≠ m ∨ id ≠ cid := by
            by_cases hmk : MutexKind.residents k = m
            · right; intro hid; exact h1 ⟨hmk, hid⟩
            · left; exact hmk
          rw [StdMutexState.set_entries_ne hne] at hent
          exact hs k id cell own onE hent hhold
      · cases hrel
  | worker _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | pushScope _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, ht, _⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, -, _, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | poll f _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases f with
    | allocated _ => exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.2.1]) hs
    | never => exact residentsHolderNormal_of_stdMutexes_eq (by rw [heff.1]) hs
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ | leaveThread _
  | beginStagedDrop _ _ | endStagedDrop _ _ | leaveUnwoundSite _ _ _ | leaveUnwoundABI _ _ | leaveUnwoundThread _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, -, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs
  | dropBuffer _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact residentsHolderNormal_of_stdMutexes_eq (by rw [ht]) hs

end Leap.Host.PagesRel
