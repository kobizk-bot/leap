module

public import Kernel

/-! The layout `Cache::new` gives a page cache (`storage/page_cache.rs`). The simple host's page rules and the
page-cache source lemmas state it. -/

@[expose] public section

open Aeneas Aeneas.Std Kernel

namespace Leap.Host

/-- No page is resident when the cache is created: the payload the residents mutex was created with has an empty
`parked` map. The extraction models a `Mutex` by a handle and the payload it was created with; `Cache::decode_page`
looks a page up in that `parked` map before decoding it. -/
def CacheEmptyParked {T : Type} (c : storage.page_cache.Cache T) : Prop :=
  c.residents.init.parked.contents.entries = []

/-- The `Pages` wrapper's underlying cache has no page resident at creation. -/
def PagesEmptyParked {T : Type} (p : storage.page_cache.Pages T) : Prop :=
  CacheEmptyParked p.cache

/-- The layout `Cache::new` gives a cache over `len` records with `pageLen` records per page: no page resident
at creation, `⌈len / pageLen⌉` pages, and one slot for each run of 64 pages. -/
structure CacheLayoutOK {T : Type} (pageLen : Nat) (c : storage.page_cache.Cache T) : Prop where
  emptyParked : CacheEmptyParked c
  numPages : c.num_pages.val = (c.len.val + pageLen - 1) / pageLen
  numSuper : c.cache.val.length = (c.num_pages.val + 63) / 64

end Leap.Host
