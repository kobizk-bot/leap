module

public import LeapRefinement.Host.PageCacheCells
public import LeapRefinement.Host.PagesRelCoarse
public import LeapRefinement.Host.SessionPoolBody
public import LeapRefinement.Host.SessionPoolCells
public import LeapRefinement.Host.EntrySameHistories
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.SiteCode
public import LeapRefinement.Host.FinePages
meta import LeapRefinement.Host.ReadsCores
meta import LeapRefinement.Host.DerivePagesRel

/-!
# Polymorphic page-cache operation lemmas and `Body.RelOK` expansion bridge

Provides:
1. `Body.stepsTo_to_eval` connecting realized `StepsTo` runs to `Body.eval`.
2. Polymorphic `Body` templates for the 7 page-cache `Twin.fineOp` operations and 2 `OnceLock`
   initializers over `k : PageRecordKind` (zero monomorphization hashes), with definitional
   equalities `Twin.fineOp ... = ...Body` and `onceLockInitCode ... = ...Body`.
3. `ReadsWithin` exclusion lemmas for page-cache and channel sites across `Twin.fineOp`,
   `siteEntryCode`, `stagedDropEntryCode`, and `threadEntryCode` (`serveLoop_stepsTo_workRun`).
4. Per-operation prefix (`StepsTo`) and completion (`eval`) invariants proved polymorphically over
   `k : PageRecordKind`.
-/

@[expose] public section

namespace Leap.Host.PagesRel

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.Generated Leap.Host.Transfer
open Leap.Host.FinePages Leap.Statement Leap.EndStatement

/-! ### 1. `StepsTo` to `Body.eval` bridge -/

/-- Any `StepsTo` ending at a `.done v` frame evaluates `b.eval` to `ok (v, mid)`. -/
theorem Body.stepsTo_to_eval {σ : Signature} {α : Type} (b : Body σ α) :
    ∀ {f g : b.Frame} {q mid : Cursor σ} {v : α},
      StepsTo b.step f q g mid → b.next g = .done v → b.eval f q = ok (v, mid) := by
  intro f g q mid v h
  induction h with
  | refl f q =>
    intro hd
    change repeatCore b.step f q = ok (v, q)
    rw [repeatCore]
    simp [Body.step, hd, pureCore]
  | @step f f₁ g q q₁ mid h1 _ ih =>
    intro hd
    change repeatCore b.step f q = ok (v, mid)
    rw [repeatCore]
    simpa [h1, Body.eval] using ih hd

/-! ### 2. Polymorphic templates for page-cache and `catchWorker` fine bodies -/

/-- Generated site corresponding to each `CatchKind`. -/
def catchGenSite : CatchKind → Generated.Site
  | .workerCursor => .catchWorker_parse_worker_entry_0
  | .workerShared => .catchWorker_parse_worker_entry_1
  | .recheck => .catchWorker_parse_Input_recheck_0

theorem twin_fineOp_catchWorker_workerCursor_eq (s : parse.WorkerState parse.Cursor)
    (o : parse.Progress) (f : Unit) :
    Twin.fineOp (.catchWorker .workerCursor) (s, o, f) =
      Body.read (σ := Generated.signature) .catchWorker_parse_worker_entry_0 (s, o, f) := rfl

theorem twin_fineOp_catchWorker_workerShared_eq (s : parse.WorkerState parse.Shared)
    (o : parse.Progress) (f : Unit) :
    Twin.fineOp (.catchWorker .workerShared) (s, o, f) =
      Body.read (σ := Generated.signature) .catchWorker_parse_worker_entry_1 (s, o, f) := rfl

theorem twin_fineOp_catchWorker_recheck_eq (s : parse.RecheckState)
    (o : parse.Progress) (f : Unit) :
    Twin.fineOp (.catchWorker .recheck) (s, o, f) =
      Body.read (σ := Generated.signature) .catchWorker_parse_Input_recheck_0 (s, o, f) := rfl

/-- Shared `OnceLock::new` collection loop used by `pagesNew`, `pagesRenewed`, and
`onceLockInitCode k .super`. -/
noncomputable def onceLockVecLoopM (k : PageRecordKind) (lv : OnceLockLevel) :
    ∀ _ : Unit,
      core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit ×
        alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)) →
      MBody Generated.signature Unit
        (fun _ => core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit ×
          alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)))
        (fun _ => alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)))
        (alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k))) :=
  fun _ p =>
    ((MBody.lift ((core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize).next p.1.iter)).bind
      fun a =>
      Option.casesOn a.1
        (MBody.lift (ok (none, { iter := a.2, f := p.1.f })))
        fun _ =>
        (MBody.ofBody ((Body.read (Generated.Site.onceLockNew k lv) ()).bind fun ol =>
          Body.lift (ok (ol, p.1.f)))).bind fun a_1 =>
          MBody.lift (let (y, nextF) := a_1; ok (some y, { iter := a.2, f := nextF }))).bind
      fun a =>
      Option.casesOn a.1 (MBody.lift (ok p.2)) fun val =>
        (MBody.lift (p.2.push val)).bind fun acc =>
          MBody.call () (a.2, acc)

/-- Polymorphic template for `Twin.fineOp (.pagesShare k) p`. -/
noncomputable def pagesShareBody (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  Body.lift (storage.page_cache.Pages.share p)

/-- Polymorphic template for `Twin.fineOp (.pagesIsShared k) p`. -/
noncomputable def pagesIsSharedBody (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature Bool :=
  (Body.read (σ := Generated.signature) (.arcStrongCount (.cache k)) p.cache).bind fun (i : Usize) =>
    Body.lift (ok (decide (i > 1#usize)))

/-- Polymorphic template for `Twin.fineOp (.pagesBytes k) p`. -/
noncomputable def pagesBytesBody (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature Usize :=
  (Body.lift (lift p.cache.deref)).bind fun c =>
    (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) c.residents).bind
      fun (r : core.result.Result (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
            (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
      (Body.lift (core.result.Result.unwrap
        (std.sync.poison.PoisonError.Insts.CoreFmtDebug
          (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))) r)).bind
        fun residents =>
        (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref residents)).bind
          fun r1 =>
          (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k)) residents).bind
            fun (_ : Unit) => Body.lift (ok r1.bytes)

def isPureDecodeLoop : PageRecordKind → Bool
  | .PairU32ArcInstalled | .PairU32ArcStr | .PairU32U32 | .PairU32VecU32
  | .VecU32 | .VecU64 | .OptionArcStr => true
  | _ => false

/-- Polymorphic template for `Twin.fineOp (.pagesGet k) (p, i)`. -/
noncomputable def pagesGetBody (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (i : Usize) : Body Generated.signature k.Elem :=
  (Body.lift (lift p.cache.deref)).bind fun c =>
    (Body.lift k.record.PAGE).bind fun i1 =>
      (Body.lift (i / i1)).bind fun page =>
        (Body.lift (page / storage.page_cache.SUPER_PAGES)).bind fun super_idx =>
          (Body.lift (page % storage.page_cache.SUPER_PAGES)).bind fun sub_idx =>
            (Body.lift (c.cache.index_usize super_idx)).bind fun ol =>
              (Body.read (σ := Generated.signature) (.onceLockGetOrInit k .super) (ol, super_idx, c)).bind
                fun (sub : OnceLockLevel.super.Value k) =>
                (Body.lift (sub.index_usize sub_idx)).bind fun ol1 =>
                  (Body.read (σ := Generated.signature) (.onceLockGetOrInit k .page) (ol1, c, page)).bind
                    fun (values : OnceLockLevel.page.Value k) =>
                    if isPureDecodeLoop k then
                      Body.lift do
                        let i2 ← k.record.PAGE
                        let i3 ← i % i2
                        values.index_usize i3
                    else
                      (Body.lift k.record.PAGE).bind fun i2 =>
                        Body.lift do
                          let i3 ← i % i2
                          values.index_usize i3

/-- Polymorphic template for `Cache::new_empty` shared by `pagesNew` and `pagesRenewed`. -/
noncomputable def cacheNewEmptyBody (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len num_pages : Usize) :
    Body Generated.signature (storage.page_cache.Cache k.Elem) :=
  (Body.lift (core.num.Usize.div_ceil num_pages storage.page_cache.SUPER_PAGES)).bind fun num_super =>
    (Body.lift (alloc.collections.vec_deque.VecDequeTGlobal.new (Usize × Usize))).bind fun vd =>
      (Body.lift (alloc.collections.vec_deque.VecDequeTGlobal.new (Usize × Usize))).bind fun vd1 =>
        (Body.lift (std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
          Usize (Slice k.Elem) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault)).bind fun hm =>
          (Body.read (σ := Generated.signature) (.mutexNew (.residents k))
            { bytes := 0#usize, active := vd, probation := vd1,
              probation_bytes := 0#usize, parked := hm }).bind
            fun (m : std.sync.poison.mutex.Mutex (storage.page_cache.Residents k.Elem)) =>
            (Body.lift (ok (core.iter.adapters.map.Map.mk
              (core.ops.range.Range.mk 0#usize num_super) ()))).bind fun m1 =>
              ((Body.lift (ok m1)).bind fun it =>
                (Body.mutual (onceLockVecLoopM k .super) ()
                  (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))).bind
                  fun v => Body.lift (ok v.slice)).bind fun s =>
                Body.lift (ok (storage.page_cache.Cache.mk m img len num_pages s))

/-- Polymorphic template for `Cache::new`. -/
noncomputable def cacheNewBody (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    Body Generated.signature (storage.page_cache.Cache k.Elem) :=
  (Body.lift k.record.PAGE).bind fun i =>
    (Body.lift (core.num.Usize.div_ceil len i)).bind fun num_pages =>
      cacheNewEmptyBody k img len num_pages

/-- Polymorphic template for `Twin.fineOp (.pagesNew k) (img, len)`. -/
noncomputable def pagesNewBody (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  (cacheNewBody k img len).bind fun c =>
    Body.lift do
      let a ← lift (alloc.sync.Arc.new c)
      ok { cache := a }

/-- Polymorphic template for `Twin.fineOp (.pagesRenewed k) p`. -/
noncomputable def pagesRenewedBody (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  (Body.lift (lift p.cache.deref)).bind fun c =>
    (Body.lift (lift c.image.clone)).bind fun a =>
      (Body.lift (lift p.cache.deref)).bind fun c1 =>
        (Body.lift (lift p.cache.deref)).bind fun c2 =>
          (cacheNewEmptyBody k a c1.len c2.num_pages).bind fun c3 =>
            Body.lift do
              let a1 ← lift (alloc.sync.Arc.new c3)
              ok { cache := a1 }

/-- Polymorphic template for `take_slot` inside `pagesTrim`. -/
noncomputable def takeSlotBody (k : PageRecordKind)
    (cache : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
    (page : Usize) :
    Body Generated.signature
      (Option (Slice k.Elem) × Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :=
  (Body.lift (page / storage.page_cache.SUPER_PAGES)).bind fun i =>
    (Body.lift (cache.index_mut_usize i)).bind fun a =>
      (Body.read (σ := Generated.signature) (.onceLockGetMut k) a.1).bind
        fun (a_3 : Option (OnceLockLevel.super.Value k) ×
          (Option (OnceLockLevel.super.Value k) → std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) =>
        Option.casesOn a_3.1
          ((Body.read (σ := Generated.signature) (.onceLockGetMutBack k) (a_3.2, none)).bind
            fun (a_4 : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) =>
            Body.lift (have cache1 := a.2 a_4; ok (none, cache1)))
          fun val =>
          (Body.lift (page % storage.page_cache.SUPER_PAGES)).bind fun i1 =>
            (Body.lift (val.index_mut_usize i1)).bind fun a_4 =>
              (Body.read (σ := Generated.signature) (.onceLockTake k) a_4.1).bind
                fun (a_5 : Option (OnceLockLevel.page.Value k) ×
                  std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)) =>
                (Body.read (σ := Generated.signature) (.onceLockGetMutBack k) (a_3.2, some (a_4.2 a_5.2))).bind
                  fun (a_6 : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) =>
                  Body.lift (have cache1 := a.2 a_6; ok (a_5.1, cache1))

/-- First loop of `trim_residents` (`trim_residents_loop0`). -/
noncomputable def trimLoop0M (k : PageRecordKind) :
    ∀ _ : Unit,
      storage.page_cache.Residents k.Elem ×
        Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize →
      MBody Generated.signature Unit
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize)
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
        (storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :=
  fun _ p =>
    if _ : p.1.bytes > p.2.2 then
      (MBody.lift p.1.probation.pop_front).bind fun a =>
        Option.casesOn a.1
          ((MBody.lift p.1.active.pop_front).bind fun a_1 =>
            (MBody.lift (core.option.Option.unwrap a_1.1)).bind fun a_2 =>
              (MBody.ofBody (takeSlotBody k p.2.1 a_2.1)).bind fun a_3 =>
                (MBody.lift (lift (p.1.bytes.wrapping_sub a_2.2))).bind fun i =>
                  MBody.call ()
                    ({ bytes := i, active := a_1.2, probation := a.2,
                       probation_bytes := p.1.probation_bytes, parked := p.1.parked },
                     a_3.2, p.2.2))
          fun val =>
          (MBody.lift (lift (p.1.probation_bytes.wrapping_sub val.2))).bind fun i =>
            (MBody.lift (std.collections.hash.map.HashMap.remove core.cmp.EqUsize
              Usize.Insts.CoreHashHash
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
              (core.borrow.Borrow.Blanket Usize)
              Usize.Insts.CoreHashHash core.cmp.EqUsize p.1.parked val.1)).bind fun a_1 =>
              if _ : core.option.Option.is_none a_1.1 = true then
                (MBody.lift (p.1.active.push_back val)).bind fun vd1 =>
                  MBody.call ()
                    ({ bytes := p.1.bytes, active := vd1, probation := a.2,
                       probation_bytes := i, parked := a_1.2 },
                     p.2.1, p.2.2)
              else
                (MBody.lift (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
                  MBody.call ()
                    ({ bytes := i1, active := p.1.active, probation := a.2,
                       probation_bytes := i, parked := a_1.2 },
                     p.2.1, p.2.2)
    else MBody.lift (ok (p.1, p.2.1))

/-- Second loop of `trim_residents` (`trim_residents_loop1`). -/
noncomputable def trimLoop1M (k : PageRecordKind) :
    ∀ _ : Unit,
      storage.page_cache.Residents k.Elem ×
        Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize →
      MBody Generated.signature Unit
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize)
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
        (storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :=
  fun _ p =>
    if _ : p.1.probation_bytes < p.2.2 then
      (MBody.lift p.1.active.pop_front).bind fun a =>
        (MBody.lift (core.option.Option.unwrap a.1)).bind fun a_1 =>
          (MBody.ofBody (takeSlotBody k p.2.1 a_1.1)).bind fun a_2 =>
            (MBody.lift (core.option.Option.unwrap a_2.1)).bind fun values =>
              (MBody.lift (std.collections.hash.map.HashMap.insert core.cmp.EqUsize
                Usize.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                p.1.parked a_1.1 values)).bind fun a_3 =>
                (MBody.lift (p.1.probation.push_back (a_1.1, a_1.2))).bind fun vd1 =>
                  (MBody.lift (lift (p.1.probation_bytes.wrapping_add a_1.2))).bind fun i =>
                    MBody.call ()
                      ({ bytes := p.1.bytes, active := a.2, probation := vd1,
                         probation_bytes := i, parked := a_3.2 },
                       a_2.2, p.2.2)
    else MBody.lift (ok (p.1, p.2.1))

/-- Polymorphic template for `Twin.fineOp (.pagesTrim k) (p, lim)`. -/
noncomputable def pagesTrimBody (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (lim : Usize) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  (Body.read (σ := Generated.signature) (.exclusive (.pageCache k)) p.cache).bind
    fun (a : Option (storage.page_cache.Cache k.Elem) ×
      (Option (storage.page_cache.Cache k.Elem) → alloc.sync.Arc (storage.page_cache.Cache k.Elem))) =>
    Option.casesOn a.1
      (Body.lift (have a := a.2 none; ok { cache := a }))
      fun val =>
      ((Body.read (σ := Generated.signature) (.mutexLock (.residents k)) val.residents).bind
        fun (r : core.result.Result (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
          (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
        (Body.lift (core.result.Result.unwrap
          (std.sync.poison.PoisonError.Insts.CoreFmtDebug
            (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))) r)).bind
          fun residents =>
          (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
            residents)).bind fun a =>
            ((Body.mutual (trimLoop0M k) () (a.1, val.cache, lim)).bind fun a =>
              (Body.lift (a.1.bytes / 4#usize)).bind fun target =>
                Body.mutual (trimLoop1M k) () (a.1, a.2, target)).bind fun a_1 =>
              (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k)) (a.2 a_1.1)).bind
                fun (_ : Unit) =>
                Body.lift (ok (storage.page_cache.Cache.mk val.residents val.image
                  val.len val.num_pages a_1.2))).bind fun cache1 =>
        Body.lift (have a := a.2 (some cache1); ok { cache := a })

/-- Polymorphic template for `onceLockInitCode k .super f`. -/
noncomputable def onceLockInitSuperBody (k : PageRecordKind)
    (f : OnceLockLevel.super.Closure k) : Body Generated.signature (OnceLockLevel.super.Value k) :=
  (Body.lift (lift (f.1.wrapping_mul storage.page_cache.SUPER_PAGES))).bind fun base =>
    (Body.lift (lift (f.2.num_pages.wrapping_sub base))).bind fun i1 =>
      (Body.lift (lift (core.cmp.impls.OrdUsize.min i1 storage.page_cache.SUPER_PAGES))).bind fun count =>
        (Body.lift (ok (core.iter.adapters.map.Map.mk
          (core.ops.range.Range.mk 0#usize count) ()))).bind fun m =>
          (Body.lift (ok m)).bind fun it =>
            (Body.mutual (onceLockVecLoopM k .page) ()
              (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)))).bind
              fun v => Body.lift (ok v.slice)

/-- Decode loop inside `onceLockInitCode k .page`. -/
noncomputable def decodePageLoopM (k : PageRecordKind) :
    ∀ _ : Unit,
      core.ops.range.Range Usize × storage.page_cache.Cache k.Elem × alloc.vec.Vec k.Elem →
      MBody Generated.signature Unit
        (fun _ => core.ops.range.Range Usize × storage.page_cache.Cache k.Elem × alloc.vec.Vec k.Elem)
        (fun _ => alloc.vec.Vec k.Elem)
        (alloc.vec.Vec k.Elem) :=
  fun _ p =>
    (MBody.lift (core.iter.range.IteratorRange.next core.iter.range.StepUsize p.1)).bind fun a =>
      Option.casesOn a.1 (MBody.lift (ok p.2.2)) fun val =>
        (MBody.lift (lift p.2.1.image.deref)).bind fun i1 =>
          (MBody.lift (k.record.decode i1 val)).bind fun t =>
            (MBody.lift (p.2.2.push t)).bind fun values1 =>
              MBody.call () (a.2, p.2.1, values1)

/-- Polymorphic template for `onceLockInitCode k .page f`. -/
noncomputable def onceLockInitPageBody (k : PageRecordKind)
    (f : OnceLockLevel.page.Closure k) : Body Generated.signature (OnceLockLevel.page.Value k) :=
  (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) f.1.residents).bind
    fun (r : core.result.Result (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
    (Body.lift (core.result.Result.unwrap
      (std.sync.poison.PoisonError.Insts.CoreFmtDebug
        (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))) r)).bind
      fun residents =>
      (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
        residents)).bind fun a =>
        (Body.lift (std.collections.hash.map.HashMap.remove core.cmp.EqUsize
          Usize.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.Borrow.Blanket Usize) Usize.Insts.CoreHashHash
          core.cmp.EqUsize a.1.parked f.2)).bind fun a_1 =>
          (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k))
            (a.2 (storage.page_cache.Residents.mk a.1.bytes a.1.active a.1.probation
              a.1.probation_bytes a_1.2))).bind fun (_ : Unit) =>
            Option.casesOn a_1.1
              ((Body.lift k.record.PAGE).bind fun i =>
                (Body.lift (lift (f.2.wrapping_mul i))).bind fun start =>
                  (Body.lift k.record.PAGE).bind fun i1 =>
                    (Body.lift (lift (start.wrapping_add i1))).bind fun i2 =>
                      (Body.lift (lift (core.cmp.impls.OrdUsize.min i2 f.1.len))).bind fun endPos =>
                        (Body.lift (lift (endPos.wrapping_sub start))).bind fun i3 =>
                          ((if isPureDecodeLoop k then
                              Body.lift (storage.page_cache.Cache.decode_page_loop k.record
                                (core.ops.range.Range.mk start endPos) f.1
                                (alloc.vec.Vec.with_capacity k.Elem i3))
                            else
                              Body.mutual (decodePageLoopM k) ()
                                (core.ops.range.Range.mk start endPos, f.1,
                                  alloc.vec.Vec.with_capacity k.Elem i3))).bind fun values1 =>
                        (Body.lift (alloc.vec.Vec.into_boxed_slice alloc.alloc.Global values1)).bind
                          fun values2 =>
                          (Body.read (σ := Generated.signature) (.decodedBytes k) values2).bind
                            fun (bytes : Usize) =>
                            (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) f.1.residents).bind
                              fun (r2 : core.result.Result
                                (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
                                (std.sync.poison.PoisonError
                                  (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
                              (Body.lift (core.result.Result.unwrap
                                (std.sync.poison.PoisonError.Insts.CoreFmtDebug
                                  (std.sync.poison.mutex.MutexGuard
                                    (storage.page_cache.Residents k.Elem))) r2)).bind fun residents2 =>
                                (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
                                  residents2)).bind fun a =>
                                  (Body.lift (lift (a.1.bytes.wrapping_add bytes))).bind fun i2 =>
                                    (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
                                      (a.2 (storage.page_cache.Residents.mk i2 a.1.active
                                        a.1.probation a.1.probation_bytes a.1.parked)))).bind fun a =>
                                      (Body.lift (a.1.active.push_back (f.2, bytes))).bind fun vd =>
                                        (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k))
                                          (a.2 (storage.page_cache.Residents.mk a.1.bytes vd
                                            a.1.probation a.1.probation_bytes a.1.parked))).bind fun (_ : Unit) =>
                                          Body.lift (ok values2))
              fun val => Body.lift (ok val)

theorem twin_fineOp_pagesShare_eq (k : PageRecordKind) (p : PureSite.Arg (.pagesShare k)) :
    Twin.fineOp (.pagesShare k) p = pagesShareBody k p := by
  cases k <;> rfl

theorem twin_fineOp_pagesIsShared_eq (k : PageRecordKind) (p : PureSite.Arg (.pagesIsShared k)) :
    Twin.fineOp (.pagesIsShared k) p = pagesIsSharedBody k p := by
  cases k <;> rfl

theorem twin_fineOp_pagesBytes_eq (k : PageRecordKind) (p : PureSite.Arg (.pagesBytes k)) :
    Twin.fineOp (.pagesBytes k) p = pagesBytesBody k p := by
  cases k <;> rfl

theorem twin_fineOp_pagesGet_eq (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (i : Usize) :
    Twin.fineOp (.pagesGet k) (p, i) = pagesGetBody k p i := by
  cases k <;> rfl

theorem twin_fineOp_pagesNew_eq (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    Twin.fineOp (.pagesNew k) (img, len) = pagesNewBody k img len := by
  cases k <;> (dsimp only [Twin.fineOp]; gen_body_rfl)

theorem twin_fineOp_pagesRenewed_eq (k : PageRecordKind)
    (p : PureSite.Arg (.pagesRenewed k)) :
    Twin.fineOp (.pagesRenewed k) p = pagesRenewedBody k p := by
  cases k <;> (dsimp only [Twin.fineOp]; gen_body_rfl)

theorem twin_fineOp_pagesTrim_eq (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (lim : Usize) :
    Twin.fineOp (.pagesTrim k) (p, lim) = pagesTrimBody k p lim := by
  cases k <;> (dsimp only [Twin.fineOp]; gen_body_rfl)

theorem onceLockInitCode_super_eq (k : PageRecordKind) (f : OnceLockLevel.super.Closure k) :
    onceLockInitCode k .super f = onceLockInitSuperBody k f := by
  cases k <;> (dsimp only [onceLockInitCode]; gen_body_rfl)

theorem onceLockInitCode_page_eq (k : PageRecordKind) (f : OnceLockLevel.page.Closure k) :
    onceLockInitCode k .page f = onceLockInitPageBody k f := by
  cases k <;> (dsimp only [onceLockInitCode]; gen_body_rfl)

/-! ### 3. `ReadsWithin` exclusion lemmas across `Twin.fineOp`, sites, and worker threads -/

/-- Page-cache cell and channel sites whose replay steps require invariant tracking. -/
def isPageCellSite : Generated.Site → Bool
  | .mutexNew (.residents _) | .mutexUnlock (.residents _)
  | .onceLockNew _ _ | .onceLockGetOrInit _ _ | .onceLockGetMutBack _ => true
  | _ => false

/-- Tracked page-cache, channel-send, and catch-worker sites. -/
def isTrackedPageSite : Generated.Site → Bool
  | .mutexNew (.residents _) | .mutexUnlock (.residents _)
  | .onceLockNew _ _ | .onceLockGetOrInit _ _ | .onceLockGetMutBack _
  | .send _
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1
  | .catchWorker_parse_Input_recheck_0 => true
  | _ => false

private theorem onceLockVecLoopM_readsWithin (k : PageRecordKind) (lv : OnceLockLevel) (p) :
    (onceLockVecLoopM k lv () p).ReadsWithin (fun (s : Generated.Site) => s = .onceLockNew k lv) := by
  unfold onceLockVecLoopM
  refine .bind (.bind (.lift _) fun a => ?_) fun b => ?_
  · cases a.1 with
    | none => exact .lift _
    | some _ => exact .bind (.ofBody (.bind (.read (σ := Generated.signature) (P := fun s => s = .onceLockNew k lv) rfl _) fun _ => .lift _)) fun _ => .lift _
  · cases b.1 with
    | none => exact .lift _
    | some _ => exact .bind (.lift _) fun _ => .call () _

private theorem cacheNewEmptyBody_readsWithin (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len num_pages : Usize) :
    (cacheNewEmptyBody k img len num_pages).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) := by
  unfold cacheNewEmptyBody
  refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun _ =>
    .bind (.lift _) fun _ => .bind (.bind (.lift _) fun _ => .bind (.block ?_ () _) fun _ => .lift _) fun _ =>
    .lift _
  intro u p; cases u
  exact (onceLockVecLoopM_readsWithin k .super p).mono (fun _ hs => Or.inr hs)

private theorem cacheNewBody_readsWithin (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    (cacheNewBody k img len).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) := by
  unfold cacheNewBody
  exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => cacheNewEmptyBody_readsWithin k img len _

private theorem takeSlotBody_readsWithin (k : PageRecordKind) (cache) (page : Usize) :
    (takeSlotBody k cache page).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold takeSlotBody
  refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun a => ?_
  cases a.1 with
  | none => exact .bind (.read (Or.inr (Or.inr rfl)) _) fun _ => .lift _
  | some _ =>
    exact .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.read (Or.inr (Or.inl rfl)) _) fun _ =>
      .bind (.read (Or.inr (Or.inr rfl)) _) fun _ => .lift _

private theorem trimLoop0M_readsWithin (k : PageRecordKind) (p) :
    (trimLoop0M k () p).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold trimLoop0M
  split
  · refine .bind (.lift _) fun a => ?_
    cases a.1 with
    | none =>
      refine .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
        .bind (.ofBody (takeSlotBody_readsWithin k _ _)) fun _ =>
        .bind (.lift _) fun _ => .call () _
    | some _ =>
      refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => ?_
      split
      · exact .bind (.lift _) fun _ => .call () _
      · exact .bind (.lift _) fun _ => .call () _
  · exact .lift _

private theorem trimLoop1M_readsWithin (k : PageRecordKind) (p) :
    (trimLoop1M k () p).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold trimLoop1M
  split
  · refine .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.ofBody (takeSlotBody_readsWithin k _ _)) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .call () _
  · exact .lift _

theorem pagesShareBody_readsWithin (k : PageRecordKind) (p) :
    (pagesShareBody k p).ReadsWithin (fun (_ : Generated.Site) => False) :=
  .lift _

theorem pagesIsSharedBody_readsWithin (k : PageRecordKind) (p) :
    (pagesIsSharedBody k p).ReadsWithin (fun (s : Generated.Site) => s = .arcStrongCount (.cache k)) := by
  unfold pagesIsSharedBody
  exact .bind (.read (σ := Generated.signature) (P := fun s => s = .arcStrongCount (.cache k)) rfl _) fun _ => .lift _

theorem pagesBytesBody_readsWithin (k : PageRecordKind) (p) :
    (pagesBytesBody k p).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexLock (.residents k) ∨ s = .mutexUnlock (.residents k)) :=
  .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.read (Or.inr rfl) _) fun _ => .lift _

theorem pagesGetBody_readsWithin (k : PageRecordKind) (p i) :
    (pagesGetBody k p i).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetOrInit k .super ∨ s = .onceLockGetOrInit k .page) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.read (Or.inl rfl) _) fun _ =>
    .bind (.lift _) fun _ => .bind (.read (Or.inr rfl) _) fun _ => by
      split
      · exact .lift _
      · exact .bind (.lift _) fun _ => .lift _

theorem pagesNewBody_readsWithin (k : PageRecordKind) (img len) :
    (pagesNewBody k img len).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) :=
  .bind (cacheNewBody_readsWithin k img len) fun _ => .lift _

theorem pagesRenewedBody_readsWithin (k : PageRecordKind) (p) :
    (pagesRenewedBody k p).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (cacheNewEmptyBody_readsWithin k _ _ _) fun _ => .lift _

theorem pagesTrimBody_readsWithin (k : PageRecordKind) (p lim) :
    (pagesTrimBody k p lim).ReadsWithin
      (fun (s : Generated.Site) => s = .exclusive (.pageCache k) ∨ s = .mutexLock (.residents k) ∨
        s = .mutexUnlock (.residents k) ∨ s = .onceLockGetMut k ∨
        s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold pagesTrimBody
  refine .bind (.read (Or.inl rfl) _) fun a => ?_
  cases a.1 with
  | none => exact .lift _
  | some _ =>
    refine .bind (.bind (.read (Or.inr (Or.inl rfl)) _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.bind (.block ?_ () _) fun _ => .bind (.lift _) fun _ => .block ?_ () _) fun _ =>
      .bind (.read (Or.inr (Or.inr (Or.inl rfl))) _) fun _ => .lift _) fun _ => .lift _
    · intro u q; cases u
      exact (trimLoop0M_readsWithin k q).mono (fun _ hs => Or.inr (Or.inr (Or.inr hs)))
    · intro u q; cases u
      exact (trimLoop1M_readsWithin k q).mono (fun _ hs => Or.inr (Or.inr (Or.inr hs)))

theorem onceLockInitSuper_readsOnly (k : PageRecordKind) (f : OnceLockLevel.super.Closure k) :
    (onceLockInitCode k .super f).ReadsWithin (fun (s : Generated.Site) => s = .onceLockNew k .page) := by
  rw [onceLockInitCode_super_eq]
  unfold onceLockInitSuperBody
  refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.block ?_ () _) fun _ => .lift _
  intro u p; cases u
  exact onceLockVecLoopM_readsWithin k .page p

theorem onceLockInitPage_readsOnly (k : PageRecordKind) (f : OnceLockLevel.page.Closure k) :
    (onceLockInitCode k .page f).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexLock (.residents k) ∨ s = .mutexUnlock (.residents k) ∨
        s = .decodedBytes k) := by
  rw [onceLockInitCode_page_eq]
  unfold onceLockInitPageBody
  refine .bind (.read (Or.inl rfl) _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun a_1 => .bind (.read (Or.inr (Or.inl rfl)) _) fun _ => ?_
  cases a_1.1 with
  | some _ => exact .lift _
  | none =>
    refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind ?_ fun _ =>
      .bind (.lift _) fun _ => .bind (.read (Or.inr (Or.inr rfl)) _) fun _ =>
      .bind (.read (Or.inl rfl) _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.read (Or.inr (Or.inl rfl)) _) fun _ =>
      .lift _
    split
    · exact .lift _
    · refine .block ?_ () _
      intro u p; cases u
      unfold decodePageLoopM
      refine .bind (.lift _) fun a => ?_
      cases a.1 with
      | none => exact .lift _
      | some _ =>
        exact .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
          .bind (.lift _) fun _ => .call () _

/-- Non-page `PureSite` keys (every key except `pages*`). -/
def isPagePureSite : PureSite → Bool
  | .pagesNew _ | .pagesGet _ | .pagesTrim _ | .pagesShare _
  | .pagesRenewed _ | .pagesBytes _ | .pagesIsShared _ => true
  | _ => false

theorem fineOp_nonPage_noPageCell (key : PureSite) (arg : PureSite.Arg key)
    (hk : isPagePureSite key = false) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => isPageCellSite s = false) := by
  cases key with
  | pagesNew _ | pagesGet _ | pagesTrim _ | pagesShare _
  | pagesRenewed _ | pagesBytes _ | pagesIsShared _ => cases hk
  | vecCapacity c => cases c <;> reads_within
  | mapCapacity c => cases c <;> reads_within
  | catchWorker c => cases c <;> reads_within
  | arcGetMut c => cases c <;> reads_within
  | arcStrongCount c => cases c <;> reads_within
  | _ => reads_within

theorem fineOp_noMutexNew_residents (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesNew k) (h2 : key ≠ .pagesRenewed k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .mutexNew (.residents k)) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg
    rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h; exact h1 rfl
      · cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h; exact h2 rfl
      · cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockNew_super (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesNew k) (h2 : key ≠ .pagesRenewed k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockNew k .super) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg
    rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h
      · cases h; exact h1 rfl
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h
      · cases h; exact h2 rfl
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockNew_page (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockNew k .page) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noMutexUnlock_residents (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesBytes k) (h2 : key ≠ .pagesTrim k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .mutexUnlock (.residents k)) := by
  cases key with
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h
      · cases h; exact h1 rfl
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h
      · cases h
      · cases h
      · cases h; exact h2 rfl
      · cases h
      · cases h
      · cases h
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockGetOrInit (k : PageRecordKind) (lv : OnceLockLevel)
    (key : PureSite) (arg : PureSite.Arg key) (h1 : key ≠ .pagesGet k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockGetOrInit k lv) := by
  cases key with
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases h <;> exact h1 rfl
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockGetMutBack (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesTrim k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockGetMutBack k) := by
  cases key with
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h; exact h1 rfl
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noSendResult (key : PureSite) (arg : PureSite.Arg key) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | catchWorker c => cases c <;> reads_within
  | arcGetMut c => cases c <;> reads_within
  | vecCapacity c => cases c <;> reads_within
  | mapCapacity c => cases c <;> reads_within
  | arcStrongCount c => cases c <;> reads_within
  | _ => reads_within

theorem fineOp_noCatchWorker (ck : CatchKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .catchWorker ck) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ catchGenSite ck) := by
  cases key with
  | catchWorker ck' =>
    have hne : ck' ≠ ck := fun he => h1 (he ▸ rfl)
    cases ck' with
    | workerCursor =>
      obtain ⟨s, o, f⟩ := arg; rw [twin_fineOp_catchWorker_workerCursor_eq]
      exact .read (by cases ck <;> first | exact absurd rfl hne | (intro h; cases h)) _
    | workerShared =>
      obtain ⟨s, o, f⟩ := arg; rw [twin_fineOp_catchWorker_workerShared_eq]
      exact .read (by cases ck <;> first | exact absurd rfl hne | (intro h; cases h)) _
    | recheck =>
      obtain ⟨s, o, f⟩ := arg; rw [twin_fineOp_catchWorker_recheck_eq]
      exact .read (by cases ck <;> first | exact absurd rfl hne | (intro h; cases h)) _
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases ck <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; cases ck <;> cases hs
  | arcGetMut c => cases c <;> cases ck <;> reads_within
  | vecCapacity c => cases c <;> cases ck <;> reads_within
  | mapCapacity c => cases c <;> cases ck <;> reads_within
  | arcStrongCount c => cases c <;> cases ck <;> reads_within
  | _ => cases ck <;> reads_within

theorem stagedDrop_noTrackedPageSite (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin
      (fun s => isTrackedPageSite s = false) := by
  reads_within

theorem atomicUpdate_noTrackedPageSite {A : ABI} (a : Generated.Arg .atomicUpdate) :
    (siteEntryCode (A := A) .atomicUpdate a).body.ReadsWithin
      (fun s => isTrackedPageSite s = false) := by
  intro f k' a' res _ hn
  cases f with
  | none =>
    simp only [siteEntryCode, drawEntryCode] at hn
    cases hn
    rfl
  | some _ => simp [siteEntryCode, drawEntryCode] at hn

/-- Sites that `deliver` can read after `Work.run` completes. -/
def isDeliverTailSite : Generated.Site → Bool
  | .mutexNew .idle | .mutexLock .idle | .mutexUnlock .idle
  | .senderClone .task | .send .result => true
  | _ => false

private theorem body_next_bind_inr_read {σ : Signature} {α β : Type} {b : Body σ α} {g : α → Body σ β}
    {a : α} {gf : (g a).Frame} {k : σ.Site} {arg : σ.Arg k} {res}
    (hr : (b.bind g).next (.inr ⟨a, gf⟩) = .read k arg res) :
    ∃ res', (g a).next gf = .read k arg res' := by
  simp only [Body.bind] at hr
  cases hgn : (g a).next gf with
  | read k' a' r' =>
    rw [hgn] at hr; simp only [Next.translate] at hr
    cases hr
    exact ⟨r', rfl⟩
  | _ => rw [hgn] at hr; simp [Next.translate] at hr

private theorem deliver_stepsTo_tracked {task : parse.checkers.Task} {c : parse.checkers.Checkers}
    {th : parse.checkers.Thread} {q mid : Cursor Generated.signature}
    {fr : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).Frame}
    (h : StepsTo (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).step
      (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).entry q fr mid)
    {k : Generated.Site} {a : Generated.Arg k} {resFn}
    (hk : isDeliverTailSite k = false)
    (hr : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).next fr = .read k a resFn) :
    ∃ (bf : (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).Frame) (res_w : _),
      StepsTo (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).step
        (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).entry q bf mid ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).next bf = .read k a res_w := by
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.deliver at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨⟨res0, reusable⟩, q1, gf1, rfl, _, h2⟩
  · simp only [Body.bind] at hr
    cases hwn : (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).next bf with
    | read k' a' r' =>
      simp only [hwn, Next.translate] at hr
      cases hr
      exact ⟨bf, r', h1, hwn⟩
    | _ => simp [hwn, Next.translate] at hr
  · obtain ⟨_, hgn⟩ := body_next_bind_inr_read hr
    have htrue : isDeliverTailSite k = true :=
      h2.readsWithin (P := fun s => isDeliverTailSite s = true) (by cases reusable <;> reads_within) hgn
    rw [hk] at htrue
    cases htrue

/-- Any read in `threadEntryCode` of a site other than `.recv .task` and `isDeliverTailSite`
(in particular every tracked page site, `.send .task`, and every `.catchWorker_*`) occurs inside
`Work.run work` for a received `.Ok (.Check work tx)` task in `q`. -/
theorem serveLoop_stepsTo_workRun {A : ABI} {start : ThreadStart}
    {q mid : Cursor Generated.signature}
    {fr : (threadEntryCode (A := A) start).body.Frame}
    (h : StepsTo (threadEntryCode (A := A) start).body.step
      (threadEntryCode (A := A) start).body.entry q fr mid)
    {k : Generated.Site} {a : Generated.Arg k} {resFn}
    (hnot_recv : k ≠ .recv .task)
    (hnot_tail : isDeliverTailSite k = false)
    (hr : (threadEntryCode (A := A) start).body.next fr = .read k a resFn) :
    ∃ (queue : std.sync.mpsc.Receiver parse.checkers.Task) (work : parse.Work)
      (tx : std.sync.mpsc.Sender WorkerValue) (t_rv : Nat)
      (u q_work : Cursor Generated.signature)
      (bf : (Leap.Host.Generated.Body.Kernel.parse.Work.run work).Frame) (res_w : _),
      ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ ∈ q ∧
      q = u ++ ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ :: q_work ∧
      StepsTo (Leap.Host.Generated.Body.Kernel.parse.Work.run work).step
        (Leap.Host.Generated.Body.Kernel.parse.Work.run work).entry q_work bf mid ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run work).next bf = .read k a res_w := by
  let M : ∀ _ : Unit,
      std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread →
      MBody Generated.signature Unit
        (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
        (fun _ => Unit) Unit :=
    fun _ p =>
      (MBody.ofBody (Body.read (σ := Generated.signature) (.recv .task) p.1)).bind fun a =>
      ((core.result.Result.casesOn a
        (fun a =>
          (MBody.ofBody (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver a p.2.1 p.2.2)).bind fun a =>
          MBody.lift (if a = true then ok (Sum.inr (p.1, p.2.1, p.2.2)) else ok (Sum.inl ())))
        (fun _ => MBody.lift (ok (Sum.inl ()))) :
        MBody Generated.signature Unit
          (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
          (fun _ => Unit)
          (Unit ⊕ (std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)))).bind fun a =>
      Sum.casesOn a (fun _ => MBody.lift (ok ())) (fun val => MBody.call () (val.1, val.2.1, val.2.2))
  have htr : ∀ p, (M () p).TailRec := fun p => by
    refine .bind (MBody.noCall_ofBody _) fun ra => .bind ?_ fun s => ?_
    · cases ra with
      | Err _ => exact MBody.noCall_ofBody _
      | Ok _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
    · cases s with
      | inl _ => exact .lift _
      | inr _ => exact .call _
  have hmut := StepsTo.of_mutual_tail (M := M) htr
    (fun _ _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) trivial h
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, hqc_suf, _, hms⟩ | ⟨v, hdv, _⟩
  · change (Body.mutual M () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    cases hn : (M () arg).next frame with
    | read k0 a0 r0 =>
      rw [hn] at hr
      cases hr
      dsimp only at hms
      rcases MSteps.of_bind hms with ⟨f1, rfl, _⟩ | ⟨ra, f1', q1, f2, rfl, hs_rv, hd_rv, h2⟩
      · cases f1 <;> simp [M, MBody.bind, MBody.ofBody, Body.read, Next.toMNext, MNext.translate] at hn
        cases hn
        exact absurd rfl hnot_recv
      rcases StepsTo.of_read (MSteps.of_ofBody hs_rv) with ⟨rfl, _⟩ | ⟨v_rv, t_rv, rfl, hqc_eq⟩
      · simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      subst hd_rv
      rcases MSteps.of_bind h2 with ⟨f2', rfl, h2'⟩ | ⟨s, _, q2, f3, rfl, _, _, h3⟩
      · cases v_rv with
        | Err _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h2'
          simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | Ok task =>
          rcases MSteps.of_bind h2' with ⟨bf, rfl, hdel⟩ | ⟨b_del, _, _, _, rfl, _, _, h_del⟩
          · simp only [M, MBody.bind, MBody.ofBody] at hn
            cases hdn : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task arg.2.1 arg.2.2).next bf with
            | read kd ad rd =>
              rw [hdn] at hn
              simp only [Next.toMNext, MNext.translate] at hn
              cases hn
              obtain ⟨bfw, rwFn, hstw, hnw⟩ :=
                deliver_stepsTo_tracked (MSteps.of_ofBody hdel) hnot_tail hdn
              obtain ⟨work, tx⟩ := task
              obtain ⟨u0, hu0⟩ := hqc_suf
              refine ⟨arg.1, work, tx, t_rv, u0,
                q1, bfw, rwFn, ?_, ?_, hstw, hnw⟩
              · rw [← hu0, hqc_eq]
                exact List.mem_append_right u0 List.mem_cons_self
              · rw [← hu0, hqc_eq]
            | _ =>
              rw [hdn] at hn
              simp [Next.toMNext, MNext.translate] at hn
          · obtain ⟨rfl, _⟩ := MSteps.of_lift h_del
            cases b_del <;> simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
      · cases s with
        | inl _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h3
          simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | inr _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_call h3
          simp [M, MBody.bind, MBody.call, MNext.translate] at hn
    | done _ =>
      rw [hn] at hr
      cases cont <;> simp at hr
    | _ => rw [hn] at hr; cases hr
  · change (Body.mutual M () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    rw [hdv] at hr
    cases cont <;> simp at hr

/-! ### 4. Polymorphic prefix (`StepsTo`) and completion (`eval`) invariants for page-cache ops -/

/-- Boolean test for `.onceLockNew k lv`. -/
def isOnceLockNewSite (k : PageRecordKind) (lv : OnceLockLevel) : Generated.Site → Bool
  | .onceLockNew k' lv' =>
      (match k', k with
       | .ArrayU322, .ArrayU322 | .PairArcStrU32, .PairArcStrU32
       | .PairNameKeyU32, .PairNameKeyU32 | .PairU32ArcDecl, .PairU32ArcDecl
       | .PairU32ArcInstalled, .PairU32ArcInstalled | .PairU32ArcStr, .PairU32ArcStr
       | .PairU32U32, .PairU32U32 | .PairU32VecU32, .PairU32VecU32
       | .PairUnivU32, .PairUnivU32 | .U32, .U32 | .U64, .U64
       | .ArcBigUint, .ArcBigUint | .ArcStr, .ArcStr | .ArcString, .ArcString
       | .VecU32, .VecU32 | .VecU64, .VecU64 | .OptionArcStr, .OptionArcStr
       | .NameKey, .NameKey | .Univ, .Univ | .PackedNode, .PackedNode => true
       | _, _ => false) &&
      (match lv', lv with
       | .super, .super | .page, .page => true
       | _, _ => false)
  | _ => false

theorem isOnceLockNewSite_self (k : PageRecordKind) (lv : OnceLockLevel) :
    isOnceLockNewSite k lv (.onceLockNew k lv) = true := by
  cases k <;> cases lv <;> rfl

/-- Count `.onceLockNew k lv` replies in a cursor prefix. -/
def countOnceLockNew (k : PageRecordKind) (lv : OnceLockLevel) :
    Cursor Generated.signature → Nat
  | [] => 0
  | r :: rs =>
      (if isOnceLockNewSite k lv r.site then 1 else 0) + countOnceLockNew k lv rs

theorem countOnceLockNew_append (k : PageRecordKind) (lv : OnceLockLevel)
    (xs ys : Cursor Generated.signature) :
    countOnceLockNew k lv (xs ++ ys) =
      countOnceLockNew k lv xs + countOnceLockNew k lv ys := by
  induction xs with
  | nil => simp [countOnceLockNew]
  | cons x xs ih => simp [countOnceLockNew, ih, Nat.add_assoc]

theorem stepsTo_read_of_eq {σ : Signature} {α : Type} {b₁ b₂ : Body σ α} (hb : b₁ = b₂)
    {q mid : Cursor σ} {fr : b₁.Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (h : StepsTo b₁.step b₁.entry q fr mid) (hr : b₁.next fr = .read k a res) :
    ∃ (fr₂ : b₂.Frame) (res₂ : _),
      StepsTo b₂.step b₂.entry q fr₂ mid ∧ b₂.next fr₂ = .read k a res₂ := by
  subst hb
  exact ⟨fr, res, h, hr⟩

theorem eval_of_eq {σ : Signature} {α : Type} {b₁ b₂ : Body σ α} (hb : b₁ = b₂)
    {q mid : Cursor σ} {v : α}
    (hev : b₁.eval b₁.entry q = ok (v, mid)) :
    b₂.eval b₂.entry q = ok (v, mid) := by
  subst hb
  exact hev

private lemma kind_page_spec (k : PageRecordKind) :
    ∃ p : Usize, k.record.PAGE = ok p ∧ p.val = k.pageLen ∧ p.val ≠ 0 := by
  cases k <;>
    exact ⟨_, rfl, rfl, by
      try rw [ArrayU322.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairArcStrU32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairNameKeyU32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairU32ArcStr.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairU32U32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairU32VecU32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [PairUnivU32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [U32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [U64.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [alloc.vec.VecU32.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [env.NameKey.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [level_ast.Univ.Insts.Leap_kernelStoragePageRecord.PAGE]
      try rw [scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord.PAGE]
      decide⟩

private lemma super_pages_val_eq_64 : storage.page_cache.SUPER_PAGES.val = 64 := by
  simp [storage.page_cache.SUPER_PAGES]

theorem body_lift_next_read_false {σ : Signature} {α : Type} {r : Result α} {f : (Body.lift (σ := σ) r).Frame}
    {k : σ.Site} {a : σ.Arg k} {res}
    (hr : (Body.lift (σ := σ) r).next f = .read k a res) : False := by
  cases f
  cases r using Result.cases with
  | ret _ => simp [Body.lift] at hr
  | vis _ _ => simp [Body.lift] at hr
  | div => simp [Body.lift] at hr

theorem result_fail_ne_ok {α : Type} {e : Error} {v : α} (h : Result.fail e = ok v) : False := by
  have hsp : WP.spec (ok v) (fun _ => True) := by rw [WP.spec_ok]; trivial
  rw [← h] at hsp
  simp at hsp

theorem mbody_bind_inl_done_false {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {f : m₁.Frame} {v : β}
    (h : (m₁.bind m₂).next (.inl f) = .done v) : False := by
  simp only [MBody.bind] at h
  cases hn : m₁.next f <;> rw [hn] at h <;> simp [MNext.translate] at h

theorem mbody_noCall_bind_inl_call_false {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {f : m₁.Frame} {j : I} {a : In j} {res}
    (hnc : ∀ f' j' a' res', m₁.next f' ≠ .call j' a' res')
    (h : (m₁.bind m₂).next (.inl f) = .call j a res) : False := by
  simp only [MBody.bind] at h
  cases hn : m₁.next f with
  | call j' a' r' => exact hnc f j' a' r' hn
  | _ => rw [hn] at h; simp [MNext.translate] at h

theorem mbody_bind_inr_done {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {a : α} {f : (m₂ a).Frame} {v : β}
    (h : (m₁.bind m₂).next (.inr ⟨a, f⟩) = .done v) : (m₂ a).next f = .done v := by
  simp only [MBody.bind] at h
  cases hn : (m₂ a).next f with
  | done v' => rw [hn] at h; simp only [MNext.translate] at h; cases h; rfl
  | _ => rw [hn] at h; simp [MNext.translate] at h

theorem mbody_bind_inr_call {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {a : α} {f : (m₂ a).Frame}
    {j : I} {arg : In j} {res}
    (h : (m₁.bind m₂).next (.inr ⟨a, f⟩) = .call j arg res) :
    ∃ res', (m₂ a).next f = .call j arg res' := by
  simp only [MBody.bind] at h
  cases hn : (m₂ a).next f with
  | call j' a' r' => rw [hn] at h; simp only [MNext.translate] at h; cases h; exact ⟨r', rfl⟩
  | _ => rw [hn] at h; simp [MNext.translate] at h

theorem mbody_lift_call_false {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {r : Result α} {f : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).Frame}
    {j : I} {a : In j} {res}
    (h : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).next f = .call j a res) :
    False := by
  cases f
  cases r using Result.cases <;> simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h

theorem mbody_lift_done_ok {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {r : Result α} {v : α}
    (h : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).next () = .done v) :
    r = ok v := by
  cases r using Result.cases with
  | ret x =>
    simp only [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h
    cases h; rfl
  | vis _ _ => simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h
  | div => simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h

theorem StepsTo.of_bind_lift_read {σ : Signature} {α β : Type} {r : Result α} {g : α → Body σ β}
    {q mid : Cursor σ} {fr : ((Body.lift r).bind g).Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (h : StepsTo ((Body.lift r).bind g).step ((Body.lift r).bind g).entry q fr mid)
    (hr : ((Body.lift r).bind g).next fr = .read k a res) :
    ∃ (v : α) (gf : (g v).Frame) (res_g : _),
      r = ok v ∧ fr = .inr ⟨v, gf⟩ ∧
      StepsTo (g v).step (g v).entry q gf mid ∧ (g v).next gf = .read k a res_g := by
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨v, q₁, gf, rfl, hev, h2⟩
  · cases bf
    simp only [Body.bind, Body.lift] at hr
    cases r using Result.cases <;> simp [Next.translate] at hr
  · obtain ⟨hrv, hq1⟩ := glift_ok hev
    subst hq1
    obtain ⟨r', hgn⟩ := body_next_bind_inr_read hr
    exact ⟨v, gf, r', hrv, rfl, h2, hgn⟩

theorem StepsTo.of_bind_read_step {σ : Signature} {β : Type} {k₀ : σ.Site} {a₀ : σ.Arg k₀}
    {g : σ.Reply k₀ → Body σ β} {q mid : Cursor σ}
    {fr : ((Body.read k₀ a₀).bind g).Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (h : StepsTo ((Body.read k₀ a₀).bind g).step ((Body.read k₀ a₀).bind g).entry q fr mid)
    (hr : ((Body.read k₀ a₀).bind g).next fr = .read k a res) :
    (fr = .inl none ∧ q = mid ∧ k = k₀ ∧ HEq a a₀) ∨
    ∃ (v : σ.Reply k₀) (t : Nat) (q₁ : Cursor σ) (gf : (g v).Frame) (res_g : _),
      q = ⟨k₀, a₀, v, t⟩ :: q₁ ∧ fr = .inr ⟨v, gf⟩ ∧
      StepsTo (g v).step (g v).entry q₁ gf mid ∧ (g v).next gf = .read k a res_g := by
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨v, q₁, gf, rfl, hev, h2⟩
  · rcases StepsTo.of_read h1 with ⟨rfl, hqm⟩ | ⟨v, t, rfl, _⟩
    · simp only [Body.bind, Body.read, Next.translate] at hr
      cases hr
      exact .inl ⟨rfl, hqm.symm, rfl, HEq.rfl⟩
    · simp [Body.bind, Body.read, Next.translate] at hr
  · obtain ⟨t, hq⟩ := FinePages.gread_ok hev
    obtain ⟨r', hgn⟩ := body_next_bind_inr_read hr
    exact .inr ⟨v, t, q₁, gf, r', hq, rfl, h2, hgn⟩

theorem StepsTo.of_bind_read_ne {σ : Signature} {β : Type} {k₀ : σ.Site} {a₀ : σ.Arg k₀}
    {g : σ.Reply k₀ → Body σ β} {q mid : Cursor σ}
    {fr : ((Body.read k₀ a₀).bind g).Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (hne : k ≠ k₀)
    (h : StepsTo ((Body.read k₀ a₀).bind g).step ((Body.read k₀ a₀).bind g).entry q fr mid)
    (hr : ((Body.read k₀ a₀).bind g).next fr = .read k a res) :
    ∃ (v : σ.Reply k₀) (t : Nat) (q₁ : Cursor σ) (gf : (g v).Frame) (res_g : _),
      q = ⟨k₀, a₀, v, t⟩ :: q₁ ∧ fr = .inr ⟨v, gf⟩ ∧
      StepsTo (g v).step (g v).entry q₁ gf mid ∧ (g v).next gf = .read k a res_g := by
  rcases StepsTo.of_bind_read_step h hr with ⟨-, -, hk, -⟩ | h2
  · exact absurd hk hne
  · exact h2

/-! #### Shared `onceLockVecLoopM` invariant -/

private theorem mbody_ofBody_done {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {b : Body σ α} {f : b.Frame} {v : α}
    (h : (MBody.ofBody (I := I) (In := In) (Out := Out) b).next f = .done v) :
    b.next f = .done v := by
  dsimp only [MBody.ofBody] at h
  cases hgn : b.next f <;> rw [hgn] at h <;> cases h
  rfl

private theorem vec_push_val_of_ok {α : Type} {v acc : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok acc) :
    acc.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [alloc.vec.Vec.from, Slice.from, alloc.vec.Vec.val, Slice.val,
      Data.ListN.ListN.from_to_inverse, List.concat_eq_append]
  · exact (result_fail_ne_ok h).elim

private theorem onceLockVecLoopM_tailRec (k : PageRecordKind) (lv : OnceLockLevel) (p) :
    (onceLockVecLoopM k lv () p).TailRec := by
  unfold onceLockVecLoopM
  refine .bind (MBody.noCall_bind (MBody.noCall_ofBody _) fun a => ?_) fun b => ?_
  · cases a.1 with
    | none => exact MBody.noCall_ofBody _
    | some _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
  · cases b.1 with
    | none => exact .lift _
    | some _ => exact .bind (MBody.noCall_ofBody _) fun _ => .call _

private theorem list_getElem_push_all {α : Type} {xs : List α} {x : α} {P : α → Nat → Prop}
    (hxs : ∀ j (hj : j < xs.length), P xs[j] j) (hx : P x xs.length) :
    ∀ j (hj : j < (xs ++ [x]).length), P (xs ++ [x])[j] j := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt]
    exact hxs j hlt
  · have heq : j = xs.length := by omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp [hx]

/-- Any returning run of `onceLockVecLoopM k lv` produces a `Vec` whose `j`-th element satisfies
`Tag _ j`, provided each `.onceLockNew k lv` reply at `countOnceLockNew` offset `n` satisfies
`Tag _ n`. -/
theorem onceLockVecLoop_eval (k : PageRecordKind) (lv : OnceLockLevel)
    (Tag : std.sync.once_lock.OnceLock (lv.Value k) → Nat → Prop)
    {it : core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit}
    {q : Cursor Generated.signature}
    {v : alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k))}
    (hev : (Body.mutual (onceLockVecLoopM k lv) ()
      (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (lv.Value k)))).eval
      (Body.mutual (onceLockVecLoopM k lv) ()
        (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (lv.Value k)))).entry q = ok (v, []))
    (htag : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k lv, (), ol, t⟩ :: suf →
      Tag ol (countOnceLockNew k lv pre₁)) :
    ∀ j (hj : j < v.val.length), Tag v.val[j] j := by
  obtain ⟨fr, hst, hdone⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev
  let Inv : (core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit ×
      alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k))) →
      Cursor Generated.signature → Prop :=
    fun p qc =>
      (∃ pre, q = pre ++ qc ∧ countOnceLockNew k lv pre = p.2.val.length) ∧
      (∀ j (hj : j < p.2.val.length), Tag p.2.val[j] j)
  let Qv : alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)) → Prop :=
    fun out => ∀ j (hj : j < out.val.length), Tag out.val[j] j
  have hmut := StepsTo.of_mutual_tail (M := onceLockVecLoopM k lv)
    (onceLockVecLoopM_tailRec k lv) Inv Qv
    (by
      intro p qc f₁ q' arg' _ hInv hms hcall
      obtain ⟨⟨pre, hq_eq, hcnt⟩, hall⟩ := hInv
      unfold onceLockVecLoopM at hms hcall
      rcases MSteps.of_bind hms with ⟨fA, rfl, _⟩ | ⟨b, fA', qA, fB, rfl, hA, hdA, hB⟩
      · refine (mbody_noCall_bind_inl_call_false ?_ hcall).elim
        exact MBody.noCall_bind (MBody.noCall_ofBody _) fun a => by
          cases a.1 with
          | none => exact MBody.noCall_ofBody _
          | some _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
      obtain ⟨_, hcallB⟩ := mbody_bind_inr_call hcall
      rcases MSteps.of_bind hA with ⟨f1, rfl, _⟩ | ⟨a, f1', q1, f2, rfl, h1, hd1, h2⟩
      · exact (mbody_bind_inl_done_false hdA).elim
      have hdA' := mbody_bind_inr_done hdA
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
      have _ := mbody_lift_done_ok hd1
      obtain ⟨a1, a2⟩ := a
      cases a1 with
      | none =>
        dsimp only at h2 hdA'
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h2
        have hb_eq := Result.ok_injective (mbody_lift_done_ok hdA')
        subst hb_eq
        obtain ⟨rfl, _⟩ := MSteps.of_lift hB
        exact (mbody_lift_call_false hcallB).elim
      | some idx =>
        dsimp only at h2 hdA'
        rcases MSteps.of_bind h2 with ⟨f3, rfl, _⟩ | ⟨a1, f3', q3, f4, rfl, h3, hd3, h4⟩
        · exact (mbody_bind_inl_done_false hdA').elim
        have hdA'' := mbody_bind_inr_done hdA'
        have h3b := MSteps.of_ofBody h3
        let b3 : Body Generated.signature (std.sync.once_lock.OnceLock (lv.Value k) × Unit) :=
          (Body.read (σ := Generated.signature) (.onceLockNew k lv) ()).bind fun ol =>
            Body.lift (ok (ol, p.1.f))
        have hev3 : b3.eval b3.entry q1 = ok (a1, q3) :=
          Body.stepsTo_to_eval b3 h3b (mbody_ofBody_done hd3)
        obtain ⟨ol, mid1, hread_ol, hlift_ol⟩ := gbind_ok hev3
        obtain ⟨t, hq1_eq⟩ := FinePages.gread_ok hread_ol
        obtain ⟨ha1_eq, hmid1⟩ := glift_ok hlift_ol
        subst hmid1
        cases Result.ok_injective ha1_eq
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h4
        have hb_eq := Result.ok_injective (mbody_lift_done_ok hdA'')
        subst hb_eq
        rcases MSteps.of_bind hB with ⟨f5, rfl, _⟩ | ⟨acc, f5', q5, f6, rfl, h5, hd5, h6⟩
        · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcallB).elim
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h5
        have hpush := mbody_lift_done_ok hd5
        obtain ⟨rfl, rfl⟩ := MSteps.of_call h6
        obtain ⟨_, hcallC⟩ := mbody_bind_inr_call hcallB
        simp only [MBody.call] at hcallC
        cases hcallC
        let ol' : std.sync.once_lock.OnceLock (lv.Value k) := ol
        have hval_push : acc.val = p.2.val ++ [ol'] := vec_push_val_of_ok hpush
        have hol_tag : Tag ol' p.2.val.length := by
          rw [← hcnt]
          exact htag pre ol' t q' (hq_eq.trans (congrArg (pre ++ ·) hq1_eq))
        refine ⟨⟨pre ++ [⟨.onceLockNew k lv, (), ol', t⟩], ?_, ?_⟩, ?_⟩
        · rw [hq_eq, hq1_eq, List.append_assoc]; rfl
        · rw [countOnceLockNew_append, hcnt, hval_push, List.length_append, List.length_singleton]
          simp [countOnceLockNew, isOnceLockNewSite_self]
        · rw [hval_push]
          exact list_getElem_push_all hall hol_tag)
    (by
      intro p qc f₁ q' out hInv hms hd
      obtain ⟨-, hall⟩ := hInv
      unfold onceLockVecLoopM at hms hd
      rcases MSteps.of_bind hms with ⟨fA, rfl, _⟩ | ⟨b, fA', qA, fB, rfl, _, _, hB⟩
      · exact (mbody_bind_inl_done_false hd).elim
      have hdB := mbody_bind_inr_done hd
      obtain ⟨b1, b2⟩ := b
      cases b1 with
      | none =>
        dsimp only at hB hdB
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift hB
        cases Result.ok_injective (mbody_lift_done_ok hdB)
        exact hall
      | some val =>
        dsimp only at hB hdB
        rcases MSteps.of_bind hB with ⟨f5, rfl, _⟩ | ⟨acc, f5', q5, f6, rfl, _, _, h6⟩
        · exact (mbody_bind_inl_done_false hdB).elim
        · obtain ⟨rfl, rfl⟩ := MSteps.of_call h6
          have hdC := mbody_bind_inr_done hdB
          simp [MBody.call] at hdC)
    ⟨⟨[], rfl, rfl⟩, fun _ hj => by simp [alloc.vec.Vec.new] at hj⟩
    hst
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, _, hInv, hms⟩ | ⟨out, hdv, hQv⟩
  · change (Body.mutual (onceLockVecLoopM k lv) () _).next ⟨(), arg, frame, cont⟩ = _ at hdone
    dsimp only [Body.mutual] at hdone
    cases hmn : (onceLockVecLoopM k lv () arg).next frame with
    | done out =>
      rw [hmn] at hdone
      cases cont with
      | nil =>
        simp only at hdone; cases hdone
        obtain ⟨-, hall⟩ := hInv
        dsimp only at hms
        unfold onceLockVecLoopM at hms hmn
        rcases MSteps.of_bind hms with ⟨fA, rfl, _⟩ | ⟨b, _, _, fB, rfl, _, _, hB⟩
        · exact (mbody_bind_inl_done_false hmn).elim
        have hmnB := mbody_bind_inr_done hmn
        obtain ⟨b1, b2⟩ := b
        cases b1 with
        | none =>
          dsimp only at hB hmnB
          obtain ⟨rfl, rfl⟩ := MSteps.of_lift hB
          cases Result.ok_injective (mbody_lift_done_ok hmnB)
          exact hall
        | some _ =>
          dsimp only at hB hmnB
          rcases MSteps.of_bind hB with ⟨f5, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h6⟩
          · exact (mbody_bind_inl_done_false hmnB).elim
          · obtain ⟨rfl, rfl⟩ := MSteps.of_call h6
            have hmnC := mbody_bind_inr_done hmnB
            simp [MBody.call] at hmnC
      | cons _ _ => simp at hdone
    | _ => rw [hmn] at hdone; cases hdone
  · change (Body.mutual (onceLockVecLoopM k lv) () _).next ⟨(), arg, frame, cont⟩ = _ at hdone
    dsimp only [Body.mutual] at hdone
    rw [hdv] at hdone
    cases cont with
    | nil => simp only at hdone; cases hdone; exact hQv
    | cons _ _ => simp at hdone

/-! #### `cacheNewBody`, `pagesNew`, `pagesRenewed`, and `onceLockInitSuper` -/

theorem cacheNewEmptyBody_stepsTo_mutexNew (k : PageRecordKind)
    {img : alloc.sync.Arc flat.Image} {len num_pages : Usize}
    {q mid : Cursor Generated.signature} {fr : (cacheNewEmptyBody k img len num_pages).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (cacheNewEmptyBody k img len num_pages).step (cacheNewEmptyBody k img len num_pages).entry q fr mid)
    (hr : (cacheNewEmptyBody k img len num_pages).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k img arg := by
  unfold cacheNewEmptyBody at h hr
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨vd, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨vd1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨hm, _, _, hhm, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨m, t, q1, gf, res_g, -, rfl, h2, hr2⟩
  · cases eq_of_heq harg_eq
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    simp only [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok] at hhm
    cases Result.ok_injective hhm
    exact residentsParkedOK_of_empty k img rfl
  · have hs : Generated.Site.mutexNew (.residents k) = .onceLockNew k .super :=
      h2.readsWithin (P := fun (s : Generated.Site) => s = .onceLockNew k .super)
        (.bind (.lift _) fun _ => .bind (.bind (.lift _) fun _ =>
          .bind (.block (fun u p => by cases u; exact onceLockVecLoopM_readsWithin k .super p) () _)
            fun _ => .lift _) fun _ => .lift _) hr2
    cases hs

theorem cacheNewBody_stepsTo_mutexNew (k : PageRecordKind)
    {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q mid : Cursor Generated.signature} {fr : (cacheNewBody k img len).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (cacheNewBody k img len).step (cacheNewBody k img len).entry q fr mid)
    (hr : (cacheNewBody k img len).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k img arg := by
  unfold cacheNewBody at h hr
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  exact cacheNewEmptyBody_stepsTo_mutexNew k h hr

theorem cacheNewEmptyBody_eval (k : PageRecordKind)
    {tags : PageTags} {img : alloc.sync.Arc flat.Image} {len num_pages : Usize}
    {q : Cursor Generated.signature} {c : storage.page_cache.Cache k.Elem}
    (hev : (cacheNewEmptyBody k img len num_pages).eval (cacheNewEmptyBody k img len num_pages).entry q = ok (c, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, img))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, img, countOnceLockNew k .super pre₁)) :
    c.image = img ∧ CacheTagged tags c := by
  unfold cacheNewEmptyBody at hev
  obtain ⟨num_super, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨vd, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨vd1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨hm, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨m, q1, hrm, hev⟩ := gbind_ok hev
  obtain ⟨tm, hq_eq⟩ := FinePages.gread_ok hrm
  have hm_tag : tags.resTag m.cell = some (k, img) := hres _ m tm q1 hq_eq
  obtain ⟨m1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨s, q2, hs_ev, hc_ev⟩ := gbind_ok hev
  obtain ⟨hc_ok, hq2⟩ := glift_ok hc_ev
  subst hq2
  cases Result.ok_injective hc_ok
  obtain ⟨it, _, hs_ev⟩ := gbind_lift_ok hs_ev
  obtain ⟨v, q3, hv_ev, hslice_ev⟩ := gbind_ok hs_ev
  obtain ⟨hslice_ok, hq3⟩ := glift_ok hslice_ev
  subst hq3
  cases Result.ok_injective hslice_ok
  have hvec := onceLockVecLoop_eval k .super
    (fun ol j => tags.superTag ol.cell = some (k, img, j)) hv_ev
    (fun pre₁ ol t suf hq1 => by
      have hfull : q = (⟨.mutexNew (.residents k),
          { bytes := 0#usize, active := vd, probation := vd1, probation_bytes := 0#usize, parked := hm },
          m, tm⟩ :: pre₁) ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf := by
        rw [hq_eq, hq1]; rfl
      have hst := hsup _ ol t suf hfull
      simpa [countOnceLockNew, isOnceLockNewSite] using hst)
  exact ⟨rfl, ⟨k, hm_tag⟩, fun j hj => ⟨k, hvec j hj⟩⟩

theorem cacheNewBody_eval (k : PageRecordKind)
    {tags : PageTags} {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q : Cursor Generated.signature} {c : storage.page_cache.Cache k.Elem}
    (hev : (cacheNewBody k img len).eval (cacheNewBody k img len).entry q = ok (c, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, img))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, img, countOnceLockNew k .super pre₁)) :
    c.image = img ∧ CacheTagged tags c := by
  unfold cacheNewBody at hev
  obtain ⟨_, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨_, _, hev⟩ := gbind_lift_ok hev
  exact cacheNewEmptyBody_eval k hev hres hsup

theorem pagesNew_stepsTo_mutexNew (k : PageRecordKind)
    {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesNew k) (img, len)).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (Twin.fineOp (.pagesNew k) (img, len)).step
      (Twin.fineOp (.pagesNew k) (img, len)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesNew k) (img, len)).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k img arg := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesNew_eq k img len) h hr
  unfold pagesNewBody at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨c, q1, gf, rfl, _, h2⟩
  · simp only [Body.bind] at hr
    cases hcn : (cacheNewBody k img len).next bf with
    | read k' a' r' =>
      rw [hcn] at hr; simp only [Next.translate] at hr; cases hr
      exact cacheNewBody_stepsTo_mutexNew k h1 hcn
    | _ => rw [hcn] at hr; simp [Next.translate] at hr
  · obtain ⟨_, hr2⟩ := body_next_bind_inr_read hr
    exact (body_lift_next_read_false hr2).elim

theorem pagesNew_eval (k : PageRecordKind)
    {tags : PageTags} {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (hev : (Twin.fineOp (.pagesNew k) (img, len)).eval
      (Twin.fineOp (.pagesNew k) (img, len)).entry q = ok (r, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, img))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, img, countOnceLockNew k .super pre₁)) :
    CacheTagged tags r.cache := by
  have hev := eval_of_eq (twin_fineOp_pagesNew_eq k img len) hev
  unfold pagesNewBody at hev
  obtain ⟨c, q1, hc_ev, hr_ev⟩ := gbind_ok hev
  obtain ⟨hr_ok, hq1⟩ := glift_ok hr_ev
  subst hq1
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hr_ok
  cases Result.ok_injective hr_ok
  exact (cacheNewBody_eval k hc_ev hres hsup).2

theorem pagesRenewed_stepsTo_mutexNew (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesRenewed k) p).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (Twin.fineOp (.pagesRenewed k) p).step
      (Twin.fineOp (.pagesRenewed k) p).entry q fr mid)
    (hr : (Twin.fineOp (.pagesRenewed k) p).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k p.cache.image arg := by
  obtain ⟨fr', res', h0, hr0⟩ := stepsTo_read_of_eq (twin_fineOp_pagesRenewed_eq k p) h hr
  unfold pagesRenewedBody at h0 hr0
  obtain ⟨c, _, _, hc, rfl, h1, hr1⟩ := StepsTo.of_bind_lift_read h0 hr0
  obtain ⟨a, _, _, ha, rfl, h2, hr2⟩ := StepsTo.of_bind_lift_read h1 hr1
  obtain ⟨c1, _, _, hc1, rfl, h3, hr3⟩ := StepsTo.of_bind_lift_read h2 hr2
  obtain ⟨c2, _, _, hc2, rfl, h4, hr4⟩ := StepsTo.of_bind_lift_read h3 hr3
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hc ha hc1 hc2
  have hc_eq : p.cache = c := Result.ok_injective hc
  have ha_eq : c.image = a := Result.ok_injective ha
  have hc1_eq : p.cache = c1 := Result.ok_injective hc1
  have hc2_eq : p.cache = c2 := Result.ok_injective hc2
  subst hc_eq; subst ha_eq; subst hc1_eq; subst hc2_eq
  rcases StepsTo.of_bind h4 with ⟨bf, rfl, h5⟩ | ⟨c3, q1, gf, rfl, _, h5⟩
  · simp only [Body.bind] at hr4
    cases hcn : (cacheNewEmptyBody k p.cache.image p.cache.len p.cache.num_pages).next bf with
    | read k' a' r' =>
      rw [hcn] at hr4; simp only [Next.translate] at hr4; cases hr4
      exact cacheNewEmptyBody_stepsTo_mutexNew k h5 hcn
    | _ => rw [hcn] at hr4; simp [Next.translate] at hr4
  · obtain ⟨_, hr5⟩ := body_next_bind_inr_read hr4
    exact (body_lift_next_read_false hr5).elim

theorem pagesRenewed_eval (k : PageRecordKind)
    {tags : PageTags} {p : storage.page_cache.Pages k.Elem}
    {q : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (hev : (Twin.fineOp (.pagesRenewed k) p).eval
      (Twin.fineOp (.pagesRenewed k) p).entry q = ok (r, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, p.cache.image))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, p.cache.image, countOnceLockNew k .super pre₁)) :
    CacheTagged tags r.cache := by
  have hev := eval_of_eq (twin_fineOp_pagesRenewed_eq k p) hev
  unfold pagesRenewedBody at hev
  obtain ⟨c, hc, hev⟩ := gbind_lift_ok hev
  obtain ⟨a, ha, hev⟩ := gbind_lift_ok hev
  obtain ⟨c1, hc1, hev⟩ := gbind_lift_ok hev
  obtain ⟨c2, hc2, hev⟩ := gbind_lift_ok hev
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hc ha hc1 hc2
  cases Result.ok_injective hc; cases Result.ok_injective ha
  cases Result.ok_injective hc1; cases Result.ok_injective hc2
  obtain ⟨c3, q1, hc_ev, hr_ev⟩ := gbind_ok hev
  obtain ⟨hr_ok, hq1⟩ := glift_ok hr_ev
  subst hq1
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hr_ok
  cases Result.ok_injective hr_ok
  exact (cacheNewEmptyBody_eval k hc_ev hres hsup).2

theorem onceLockInitSuper_eval (k : PageRecordKind)
    {tags : PageTags} {si : Usize} {c : storage.page_cache.Cache k.Elem}
    {q : Cursor Generated.signature} {sub : OnceLockLevel.super.Value k}
    (hev : (onceLockInitCode k .super (si, c)).eval
      (onceLockInitCode k .super (si, c)).entry q = ok (sub, []))
    (hpg : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .page, (), ol, t⟩ :: suf →
      tags.pageTag ol.cell = some (k, c.image, si.val * 64 + countOnceLockNew k .page pre₁)) :
    ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, c.image, si.val * 64 + j) := by
  have hev := eval_of_eq (onceLockInitCode_super_eq k (si, c)) hev
  unfold onceLockInitSuperBody at hev
  obtain ⟨base, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨i1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨count, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨m, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨it, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨v, q1, hv_ev, hs_ev⟩ := gbind_ok hev
  obtain ⟨hs_ok, hq1⟩ := glift_ok hs_ev
  subst hq1
  cases Result.ok_injective hs_ok
  exact onceLockVecLoop_eval k .page
    (fun ol j => tags.pageTag ol.cell = some (k, c.image, si.val * 64 + j)) hv_ev hpg

/-! #### `pagesShare`, `pagesBytes`, and `pagesGet` -/

theorem pagesShare_eval (k : PageRecordKind)
    {p r : storage.page_cache.Pages k.Elem} {q : Cursor Generated.signature}
    (hev : (Twin.fineOp (.pagesShare k) p).eval
      (Twin.fineOp (.pagesShare k) p).entry q = ok (r, [])) :
    r = p := by
  have hev := eval_of_eq (twin_fineOp_pagesShare_eq k p) hev
  unfold pagesShareBody at hev
  obtain ⟨hs, -⟩ := glift_ok hev
  unfold storage.page_cache.Pages.share at hs
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
  cases Result.ok_injective hs
  rfl

theorem pagesBytes_stepsTo_unlock (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesBytes k) p).Frame}
    {g : Generated.Arg (.mutexUnlock (.residents k))} {res}
    (h : StepsTo (Twin.fineOp (.pagesBytes k) p).step
      (Twin.fineOp (.pagesBytes k) p).entry q fr mid)
    (hr : (Twin.fineOp (.pagesBytes k) p).next fr = .read (.mutexUnlock (.residents k)) g res) :
    ∃ t, ⟨.mutexLock (.residents k), p.cache.residents, .Ok g, t⟩ ∈ q := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesBytes_eq k p) h hr
  unfold pagesBytesBody at h hr
  obtain ⟨c, _, _, hc, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  simp only [lift, alloc.sync.Arc.deref] at hc
  cases Result.ok_injective hc
  obtain ⟨r, t, q1, _, _, hq, rfl, h, hr⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
  obtain ⟨residents, _, _, hunw, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨r1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨_, _, _, gf, _, -, rfl, h2, hr2⟩
  · cases eq_of_heq harg_eq
    cases r with
    | Ok g0 =>
      simp only [core.result.Result.unwrap] at hunw
      cases Result.ok_injective hunw
      exact ⟨t, hq ▸ List.mem_cons_self⟩
    | Err _ =>
      simp only [core.result.Result.unwrap] at hunw
      exact (result_fail_ne_ok hunw).elim
  · exact (body_lift_next_read_false hr2).elim

private theorem pagesGet_tail_next_read_false (b : Bool) (k : PageRecordKind)
    (values : OnceLockLevel.page.Value k) (i : Usize)
    {q mid : Cursor Generated.signature}
    {fr : (if b then Body.lift (do let i2 ← k.record.PAGE; let i3 ← i % i2; values.index_usize i3)
      else (Body.lift k.record.PAGE).bind fun i2 =>
        Body.lift (do let i3 ← i % i2; values.index_usize i3)).Frame}
    {s : Generated.Site} {a : Generated.signature.Arg s} {res}
    (h : StepsTo (if b then Body.lift (do let i2 ← k.record.PAGE; let i3 ← i % i2; values.index_usize i3)
      else (Body.lift k.record.PAGE).bind fun i2 =>
        Body.lift (do let i3 ← i % i2; values.index_usize i3)).step
      (if b then Body.lift (do let i2 ← k.record.PAGE; let i3 ← i % i2; values.index_usize i3)
      else (Body.lift k.record.PAGE).bind fun i2 =>
        Body.lift (do let i3 ← i % i2; values.index_usize i3)).entry q fr mid)
    (hr : (if b then Body.lift (do let i2 ← k.record.PAGE; let i3 ← i % i2; values.index_usize i3)
      else (Body.lift k.record.PAGE).bind fun i2 =>
        Body.lift (do let i3 ← i % i2; values.index_usize i3)).next fr = .read s a res) : False := by
  cases b with
  | true => exact body_lift_next_read_false hr
  | false =>
    obtain ⟨_, _, _, _, rfl, _, hr'⟩ := StepsTo.of_bind_lift_read h hr
    exact body_lift_next_read_false hr'

private theorem pagesGet_tail_eval (b : Bool) (k : PageRecordKind)
    (values : OnceLockLevel.page.Value k) (i : Usize)
    {q : Cursor Generated.signature} {reply : k.Elem}
    (hev : (if b then Body.lift (do let i2 ← k.record.PAGE; let i3 ← i % i2; values.index_usize i3)
      else (Body.lift k.record.PAGE).bind fun i2 =>
        Body.lift (do let i3 ← i % i2; values.index_usize i3)).eval
      (if b then Body.lift (do let i2 ← k.record.PAGE; let i3 ← i % i2; values.index_usize i3)
      else (Body.lift k.record.PAGE).bind fun i2 =>
        Body.lift (do let i3 ← i % i2; values.index_usize i3)).entry q = ok (reply, [])) :
    ∃ pgLen2, k.record.PAGE = ok pgLen2 ∧ ∃ rem, i % pgLen2 = ok rem ∧
      Slice.index_usize values rem = ok reply ∧ q = [] := by
  cases b with
  | true =>
    obtain ⟨hfin, hq⟩ := glift_ok hev
    obtain ⟨pgLen2, hpgLen2, hfin⟩ := bind_eq_ok hfin
    obtain ⟨rem, hrem, hidx⟩ := bind_eq_ok hfin
    exact ⟨pgLen2, hpgLen2, rem, hrem, hidx, hq.symm⟩
  | false =>
    obtain ⟨pgLen2, hpgLen2, hev⟩ := gbind_lift_ok hev
    obtain ⟨hfin, hq⟩ := glift_ok hev
    obtain ⟨rem, hrem, hidx⟩ := bind_eq_ok hfin
    exact ⟨pgLen2, hpgLen2, rem, hrem, hidx, hq.symm⟩

theorem pagesGet_stepsTo_super (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesGet k) (p, i)).Frame}
    {ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)}
    {si : Usize} {c : storage.page_cache.Cache k.Elem} {res}
    (h : StepsTo (Twin.fineOp (.pagesGet k) (p, i)).step
      (Twin.fineOp (.pagesGet k) (p, i)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesGet k) (p, i)).next fr =
      .read (.onceLockGetOrInit k .super) (ol, (si, c)) res) :
    c = p.cache ∧ ∃ (hlt : si.val < p.cache.cache.val.length), p.cache.cache.val[si.val] = ol := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesGet_eq k p i) h hr
  unfold pagesGetBody at h hr
  obtain ⟨c0, _, _, hc0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨page, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨super_idx, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨sub_idx, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨ol0, _, _, hol0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨sub, _, _, _, _, -, rfl, h, hr⟩
  · cases eq_of_heq harg_eq
    obtain ⟨hlt, hget⟩ := Leap.Refinement.Models.slice_index_val hol0
    exact ⟨rfl, hlt, hget.symm⟩
  · obtain ⟨ol1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
    obtain ⟨_, _, _, gf, _, -, rfl, h2, hr2⟩ :=
      StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
    exact (pagesGet_tail_next_read_false (isPureDecodeLoop k) k _ i h2 hr2).elim

theorem pagesGet_stepsTo_page (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesGet k) (p, i)).Frame}
    {ol1 : std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)}
    {c : storage.page_cache.Cache k.Elem} {page : Usize} {res}
    (h : StepsTo (Twin.fineOp (.pagesGet k) (p, i)).step
      (Twin.fineOp (.pagesGet k) (p, i)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesGet k) (p, i)).next fr =
      .read (.onceLockGetOrInit k .page) (ol1, (c, page)) res) :
    c = p.cache ∧
    ∃ (ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))
      (si sub_idx : Usize) (sub : OnceLockLevel.super.Value k) (t₁ : Nat),
      q = ⟨.onceLockGetOrInit k .super, (ol, (si, p.cache)), sub, t₁⟩ :: mid ∧
      si.val = page.val / 64 ∧ sub_idx.val = page.val % 64 ∧
      (∃ (h1 : si.val < p.cache.cache.val.length), p.cache.cache.val[si.val] = ol) ∧
      (∃ (h2 : sub_idx.val < sub.val.length), sub.val[sub_idx.val] = ol1) := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesGet_eq k p i) h hr
  unfold pagesGetBody at h hr
  obtain ⟨c0, _, _, hc0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨pg0, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨super_idx, _, _, hdiv, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨sub_idx, _, _, hmod, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨ol0, _, _, hol0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨sub, t₁, q1, _, _, hq, rfl, h, hr⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
  obtain ⟨ol1', _, _, hol1, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, hq1_mid, -, harg_eq⟩ | ⟨_, _, _, gf, _, -, rfl, h2, hr2⟩
  · cases eq_of_heq harg_eq
    have hsp : storage.page_cache.SUPER_PAGES.val ≠ 0 := by rw [super_pages_val_eq_64]; decide
    obtain ⟨qdiv, hqdiv, hqdiv_v⟩ := usize_div_val page storage.page_cache.SUPER_PAGES hsp
    rw [hqdiv] at hdiv; cases Result.ok_injective hdiv
    obtain ⟨rmod, hrmod, hrmod_v⟩ := usize_mod_val page storage.page_cache.SUPER_PAGES hsp
    rw [hrmod] at hmod; cases Result.ok_injective hmod
    rw [super_pages_val_eq_64] at hqdiv_v hrmod_v
    obtain ⟨h1, hg1⟩ := Leap.Refinement.Models.slice_index_val hol0
    obtain ⟨h2, hg2⟩ := Leap.Refinement.Models.slice_index_val hol1
    exact ⟨rfl, ol0, super_idx, sub_idx, sub, t₁, hq1_mid ▸ hq, hqdiv_v, hrmod_v,
      ⟨h1, hg1.symm⟩, ⟨h2, hg2.symm⟩⟩
  · exact (pagesGet_tail_next_read_false (isPureDecodeLoop k) k _ i h2 hr2).elim

theorem pagesGet_eval (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q : Cursor Generated.signature} {reply : k.Elem}
    (hev : (Twin.fineOp (.pagesGet k) (p, i)).eval
      (Twin.fineOp (.pagesGet k) (p, i)).entry q = ok (reply, [])) :
    ∃ (ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))
      (si : Usize) (sub : OnceLockLevel.super.Value k)
      (ol1 : std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k))
      (page : Usize) (values : OnceLockLevel.page.Value k)
      (rem : Usize) (t₁ t₂ : Nat),
      q = [⟨.onceLockGetOrInit k .super, (ol, (si, p.cache)), sub, t₁⟩,
           ⟨.onceLockGetOrInit k .page, (ol1, (p.cache, page)), values, t₂⟩] ∧
      page.val = i.val / k.pageLen ∧ rem.val = i.val % k.pageLen ∧
      Slice.index_usize values rem = ok reply := by
  have hev := eval_of_eq (twin_fineOp_pagesGet_eq k p i) hev
  unfold pagesGetBody at hev
  obtain ⟨c0, hc0, hev⟩ := gbind_lift_ok hev
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨pgLen, hpgLen, hev⟩ := gbind_lift_ok hev
  obtain ⟨page, hpg, hev⟩ := gbind_lift_ok hev
  obtain ⟨si, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨sub_idx, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨ol, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨sub, q1, hsup, hev⟩ := gbind_ok hev
  obtain ⟨t₁, hq_eq⟩ := FinePages.gread_ok hsup
  obtain ⟨ol1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨values, q2, hpage, hev⟩ := gbind_ok hev
  obtain ⟨t₂, hq1_eq⟩ := FinePages.gread_ok hpage
  obtain ⟨pgLen2, hpgLen2, rem, hrem, hidx, hq2⟩ :=
    pagesGet_tail_eval (isPureDecodeLoop k) k values i hev
  subst hq2
  obtain ⟨pSpec, hpSpec, hpVal, hpNz⟩ := kind_page_spec k
  rw [hpSpec] at hpgLen hpgLen2
  cases Result.ok_injective hpgLen
  cases Result.ok_injective hpgLen2
  obtain ⟨qdiv, hqdiv, hqdiv_v⟩ := usize_div_val i pgLen hpNz
  rw [hqdiv] at hpg; cases Result.ok_injective hpg
  obtain ⟨rmod, hrmod, hrmod_v⟩ := usize_mod_val i pgLen hpNz
  rw [hrmod] at hrem; cases Result.ok_injective hrem
  rw [hpVal] at hqdiv_v hrmod_v
  exact ⟨ol, si, sub, ol1, page, values, rem, t₁, t₂, by rw [hq_eq, hq1_eq], hqdiv_v, hrmod_v, hidx⟩


/-! ### 5. `onceLockInitPage` prefix and completion invariants -/

private theorem usize_wrapping_mul_val (x y : Usize) :
    (x.wrapping_mul y).val = (x.val * y.val) % UScalar.size UScalarTy.Usize := by
  change (UScalar.mk (x.bv * y.bv) : Usize).val = (x.val * y.val) % UScalar.size UScalarTy.Usize
  simp only [UScalar.val, UScalar.size, BitVec.toNat_mul]

private theorem range_usize_next_ok {r r' : core.ops.range.Range Usize} {opt : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (opt, r')) :
    (opt = none ∧ r' = r) ∨
    (opt = some r.start ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end ∧ r.start.val < r.end.val) := by
  by_cases hlt : r.start.val < r.end.val
  · have hsp := core.iter.range.IteratorRange.next_UScalar_some_spec
      (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
      (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ => rfl) (fun _ _ => rfl) r hlt
    change core.iter.range.IteratorRange.next core.iter.range.StepUsize r ⦃ _ => _ ⦄ at hsp
    rw [h, WP.spec_ok] at hsp
    exact Or.inr ⟨hsp.1, hsp.2.1, hsp.2.2, hlt⟩
  · have hsp := core.iter.range.IteratorRange.next_UScalar_none_spec
      (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
      (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ _ => rfl) r (Nat.le_of_not_lt hlt)
    change core.iter.range.IteratorRange.next core.iter.range.StepUsize r ⦃ _ => _ ⦄ at hsp
    rw [h, WP.spec_ok] at hsp
    exact Or.inl hsp

private theorem decoded_push_ok {k : PageRecordKind} {img : alloc.sync.Arc flat.Image}
    {start : Nat} {acc acc' : alloc.vec.Vec k.Elem} {idx : Usize} {t : k.Elem}
    (hacc : ∀ j x, acc.val[j]? = some x →
      ∃ i : Usize, i.val = start + j ∧ k.record.decode img i = ok x)
    (hidx : idx.val = start + acc.val.length)
    (hdec : k.record.decode img idx = ok t)
    (hpush : acc.push t = ok acc') :
    ∀ j x, acc'.val[j]? = some x →
      ∃ i : Usize, i.val = start + j ∧ k.record.decode img i = ok x := by
  have hval := vec_push_val_of_ok hpush
  intro j x hjx
  rw [hval] at hjx
  by_cases hlt : j < acc.val.length
  · rw [List.getElem?_append_left hlt] at hjx
    exact hacc j x hjx
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hjx
    have hj0 : j - acc.val.length = 0 := by
      cases hdiff : j - acc.val.length with
      | zero => rfl
      | succ d => rw [hdiff] at hjx; simp at hjx
    rw [hj0] at hjx
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hjx
    subst hjx
    have hjeq : j = acc.val.length := by omega
    subst hjeq
    exact ⟨idx, hidx, hdec⟩

private theorem decode_page_loop_ok (k : PageRecordKind) (c : storage.page_cache.Cache k.Elem)
    (start : Nat) :
    ∀ n (r : core.ops.range.Range Usize) (acc out : alloc.vec.Vec k.Elem),
      r.end.val - r.start.val = n →
      r.start.val = start + acc.val.length →
      (∀ j x, acc.val[j]? = some x →
        ∃ i : Usize, i.val = start + j ∧ k.record.decode c.image i = ok x) →
      storage.page_cache.Cache.decode_page_loop k.record r c acc = ok out →
      ∀ j x, out.val[j]? = some x →
        ∃ i : Usize, i.val = start + j ∧ k.record.decode c.image i = ok x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r acc out hn hst hacc hloop
    unfold storage.page_cache.Cache.decode_page_loop at hloop
    obtain ⟨⟨opt, r1⟩, hnext, hrest⟩ := bind_eq_ok hloop
    rcases range_usize_next_ok hnext with ⟨rfl, rfl⟩ | ⟨rfl, hr1_st, hr1_end, hlt⟩
    · cases Result.ok_injective hrest
      exact hacc
    · obtain ⟨i1, hi1, hrest⟩ := bind_eq_ok hrest
      simp only [lift, alloc.sync.Arc.deref] at hi1
      cases Result.ok_injective hi1
      obtain ⟨t, ht, hrest⟩ := bind_eq_ok hrest
      obtain ⟨acc1, hpush, hrec⟩ := bind_eq_ok hrest
      have hlen1 : acc1.val.length = acc.val.length + 1 := by
        rw [vec_push_val_of_ok hpush, List.length_append, List.length_singleton]
      exact ih (r1.end.val - r1.start.val) (by rw [hr1_end]; omega)
        r1 acc1 out rfl (by omega) (decoded_push_ok hacc hst ht hpush) hrec

private theorem decodePageLoopM_tailRec (k : PageRecordKind) (p) :
    (decodePageLoopM k () p).TailRec := by
  unfold decodePageLoopM
  refine .bind (MBody.noCall_ofBody _) fun a => ?_
  cases a.1 with
  | none => exact .lift _
  | some _ =>
    exact .bind (MBody.noCall_ofBody _) fun _ =>
      .bind (MBody.noCall_ofBody _) fun _ =>
        .bind (MBody.noCall_ofBody _) fun _ => .call _

private theorem result_div_ne_ok {α : Type} {v : α} (h : (Result.div : Result α) = ok v) : False := by
  simp at h

private theorem StepsTo.eq_cursor_of_noRead {σ : Signature} {α : Type} {b : Body σ α}
    (hrw : b.ReadsWithin (fun _ => False)) :
    ∀ {f g : b.Frame} {q mid : Cursor σ},
      b.Reaches f → StepsTo b.step f q g mid → q = mid := by
  intro f g q mid hr h
  induction h with
  | refl _ _ => rfl
  | @step f f₁ g q q₁ mid hs _ ih =>
    unfold Body.step at hs
    cases hnf : b.next f with
    | reduce next =>
      rw [hnf] at hs
      simp only [pureCore] at hs
      obtain ⟨hsum, hq⟩ := Prod.mk.inj (Result.ok_injective hs)
      cases Sum.inr.inj hsum
      exact hq.trans (ih (Body.Reaches.reduce hr hnf))
    | read k a res => exact (hrw f k a res hr hnf).elim
    | done _ =>
      rw [hnf] at hs
      simp only [pureCore] at hs
      obtain ⟨hsum, _⟩ := Prod.mk.inj (Result.ok_injective hs)
      cases hsum
    | fail _ => rw [hnf] at hs; exact (result_fail_ne_ok hs).elim
    | unwind _ => rw [hnf] at hs; exact (result_fail_ne_ok hs).elim
    | abort _ => rw [hnf] at hs; exact (result_fail_ne_ok hs).elim
    | diverge => rw [hnf] at hs; exact (result_div_ne_ok hs).elim

private theorem mutual_tail_done {σ : Signature} {In Out : Unit → Type}
    {M : ∀ i : Unit, In i → MBody σ Unit In Out (Out i)}
    (htail : ∀ (x : In ()), (M () x).TailRec)
    (Inv : In () → Cursor σ → Prop) (InvOut : Out () → Prop)
    (hcall : ∀ x q mf q' x' res, Inv x q → MSteps (M () x) (M () x).entry q mf q' →
      (M () x).next mf = .call () x' res → Inv x' q')
    (hdone : ∀ x q mf q' v, Inv x q → MSteps (M () x) (M () x).entry q mf q' →
      (M () x).next mf = .done v → InvOut v)
    {x₀ : In ()} {q_orig : Cursor σ} (hinv₀ : Inv x₀ q_orig)
    {fr : (Body.mutual M () x₀).Frame} {mid : Cursor σ} {v : Out ()}
    (hst : StepsTo (Body.mutual M () x₀).step (Body.mutual M () x₀).entry q_orig fr mid)
    (hd : (Body.mutual M () x₀).next fr = .done v) :
    InvOut v := by
  have hmut := StepsTo.of_mutual_tail (M := M) htail Inv InvOut hcall hdone hinv₀ hst
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, _, hInv, hms⟩ | ⟨out, hdv, hQv⟩
  · change (Body.mutual M () _).next ⟨(), arg, frame, cont⟩ = _ at hd
    dsimp only [Body.mutual] at hd
    cases hmn : (M () arg).next frame with
    | done out =>
      rw [hmn] at hd
      cases cont with
      | nil => simp only at hd; cases hd; exact hdone arg qc frame mid v hInv hms hmn
      | cons _ _ => simp at hd
    | _ => rw [hmn] at hd; cases hd
  · change (Body.mutual M () _).next ⟨(), arg, frame, cont⟩ = _ at hd
    dsimp only [Body.mutual] at hd
    rw [hdv] at hd
    cases cont with
    | nil => simp only at hd; cases hd; exact hQv
    | cons _ _ => simp at hd

private theorem mutual_tail_read {σ : Signature} {In Out : Unit → Type}
    {M : ∀ i : Unit, In i → MBody σ Unit In Out (Out i)}
    (htail : ∀ (x : In ()), (M () x).TailRec)
    (Inv : In () → Cursor σ → Prop) (InvOut : Out () → Prop)
    (hcall : ∀ x q mf q' x' res, Inv x q → MSteps (M () x) (M () x).entry q mf q' →
      (M () x).next mf = .call () x' res → Inv x' q')
    (hdone : ∀ x q mf q' v, Inv x q → MSteps (M () x) (M () x).entry q mf q' →
      (M () x).next mf = .done v → InvOut v)
    {x₀ : In ()} {q_orig : Cursor σ} (hinv₀ : Inv x₀ q_orig)
    {fr : (Body.mutual M () x₀).Frame} {mid : Cursor σ}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (hst : StepsTo (Body.mutual M () x₀).step (Body.mutual M () x₀).entry q_orig fr mid)
    (hr : (Body.mutual M () x₀).next fr = .read site arg res) :
    ∃ (q_cur : Cursor σ) (res' : σ.Reply site → (M () fr.arg).Frame),
      q_cur <:+ q_orig ∧ Inv fr.arg q_cur ∧
      MSteps (M () fr.arg) (M () fr.arg).entry q_cur fr.frame mid ∧
      (M () fr.arg).next fr.frame = .read site arg res' := by
  have hmut := StepsTo.of_mutual_tail (M := M) htail Inv InvOut hcall hdone hinv₀ hst
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, xarg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, hsuf, hInv, hms⟩ | ⟨out, hdv, _⟩
  · change (Body.mutual M () _).next ⟨(), xarg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    cases hmn : (M () xarg).next frame with
    | read s a r =>
      rw [hmn] at hr
      cases hr
      exact ⟨qc, r, hsuf, hInv, hms, rfl⟩
    | done _ =>
      rw [hmn] at hr
      cases cont <;> simp at hr
    | _ => rw [hmn] at hr; cases hr
  · change (Body.mutual M () _).next ⟨(), xarg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    rw [hdv] at hr
    cases cont <;> simp at hr

private theorem decodePageLoopM_noRead (k : PageRecordKind) (r c acc) :
    (Body.mutual (decodePageLoopM k) () (r, c, acc)).ReadsWithin (fun _ => False) := by
  apply Body.ReadsWithin.block
  intro u p; cases u
  unfold decodePageLoopM
  refine .bind (.lift _) fun a => ?_
  cases a.1 with
  | none => exact .lift _
  | some _ =>
    exact .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ =>
        .bind (.lift _) fun _ => .call () _

private theorem decodePageLoopM_eval (k : PageRecordKind) (c : storage.page_cache.Cache k.Elem)
    (start : Nat) (r : core.ops.range.Range Usize) (acc out : alloc.vec.Vec k.Elem)
    (q mid : Cursor Generated.signature)
    (hst : r.start.val = start + acc.val.length)
    (hacc : ∀ j x, acc.val[j]? = some x →
      ∃ i : Usize, i.val = start + j ∧ k.record.decode c.image i = ok x)
    (hev : (Body.mutual (decodePageLoopM k) () (r, c, acc)).eval
      (Body.mutual (decodePageLoopM k) () (r, c, acc)).entry q = ok (out, mid)) :
    q = mid ∧
    ∀ j x, out.val[j]? = some x →
      ∃ i : Usize, i.val = start + j ∧ k.record.decode c.image i = ok x := by
  obtain ⟨fr, hst_to, hdone⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev
  have hq_mid : q = mid := StepsTo.eq_cursor_of_noRead (decodePageLoopM_noRead k r c acc) .entry hst_to
  let Inv : (core.ops.range.Range Usize × storage.page_cache.Cache k.Elem × alloc.vec.Vec k.Elem) →
      Cursor Generated.signature → Prop :=
    fun p _ =>
      p.2.1 = c ∧ p.1.start.val = start + p.2.2.val.length ∧
      (∀ j x, p.2.2.val[j]? = some x →
        ∃ i : Usize, i.val = start + j ∧ k.record.decode c.image i = ok x)
  let Qv : alloc.vec.Vec k.Elem → Prop :=
    fun v =>
      ∀ j x, v.val[j]? = some x →
        ∃ i : Usize, i.val = start + j ∧ k.record.decode c.image i = ok x
  refine ⟨hq_mid, mutual_tail_done (M := decodePageLoopM k) (decodePageLoopM_tailRec k) Inv Qv ?_ ?_ ⟨rfl, hst, hacc⟩ hst_to hdone⟩
  · intro p qc f₁ q' arg' _ hInv hms hcall
    obtain ⟨hc_eq, hst_p, hacc_p⟩ := hInv
    unfold decodePageLoopM at hms hcall
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨a, _, _, f2, rfl, h1, hd1, h2⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall).elim
    obtain ⟨_, hcall2⟩ := mbody_bind_inr_call hcall
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
    have hnext := mbody_lift_done_ok hd1
    obtain ⟨opt, r1⟩ := a
    rcases range_usize_next_ok hnext with ⟨rfl, rfl⟩ | ⟨rfl, hr1_st, _, _⟩
    · obtain ⟨rfl, _⟩ := MSteps.of_lift h2
      exact (mbody_lift_call_false hcall2).elim
    · rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨i1, _, _, f3, rfl, h3, hd3, h4⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall2).elim
      obtain ⟨_, hcall4⟩ := mbody_bind_inr_call hcall2
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h3
      have hi1 := mbody_lift_done_ok hd3
      simp only [lift, alloc.sync.Arc.deref] at hi1
      cases Result.ok_injective hi1
      rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨t, _, _, f5, rfl, h5, hd5, h6⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall4).elim
      obtain ⟨_, hcall6⟩ := mbody_bind_inr_call hcall4
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h5
      have ht := mbody_lift_done_ok hd5
      rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨acc1, _, _, f7, rfl, h7, hd7, h8⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall6).elim
      obtain ⟨_, hcall8⟩ := mbody_bind_inr_call hcall6
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h7
      have hpush := mbody_lift_done_ok hd7
      obtain ⟨rfl, rfl⟩ := MSteps.of_call h8
      cases hcall8
      have hlen1 : acc1.val.length = p.2.2.val.length + 1 := by
        rw [vec_push_val_of_ok hpush, List.length_append, List.length_singleton]
      subst hc_eq
      exact ⟨rfl, by rw [hr1_st, hst_p, hlen1]; omega, decoded_push_ok hacc_p hst_p ht hpush⟩
  · intro p qc f₁ q' res' hInv hms hdn
    obtain ⟨_, _, hacc_p⟩ := hInv
    unfold decodePageLoopM at hms hdn
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨a, _, _, f2, rfl, h1, hd1, h2⟩
    · exact (mbody_bind_inl_done_false hdn).elim
    have hdn2 := mbody_bind_inr_done hdn
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
    have hnext := mbody_lift_done_ok hd1
    obtain ⟨opt, r1⟩ := a
    rcases range_usize_next_ok hnext with ⟨rfl, rfl⟩ | ⟨rfl, _, _, _⟩
    · obtain ⟨rfl, rfl⟩ := MSteps.of_lift h2
      cases Result.ok_injective (mbody_lift_done_ok hdn2)
      exact hacc_p
    · rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h4⟩
      · exact (mbody_bind_inl_done_false hdn2).elim
      have hdn4 := mbody_bind_inr_done hdn2
      rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h6⟩
      · exact (mbody_bind_inl_done_false hdn4).elim
      have hdn6 := mbody_bind_inr_done hdn4
      rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
      · exact (mbody_bind_inl_done_false hdn6).elim
      have hdn8 := mbody_bind_inr_done hdn6
      obtain ⟨rfl, rfl⟩ := MSteps.of_call h8
      cases hdn8

private theorem decodePageBranch_eval (k : PageRecordKind) (c : storage.page_cache.Cache k.Elem)
    (page : Usize) {pgLen start endPos i1 : Usize} {q mid : Cursor Generated.signature}
    {values1 : alloc.vec.Vec k.Elem}
    (hpg : k.record.PAGE = ok pgLen)
    (hstart : start = page.wrapping_mul pgLen)
    (hev : (if isPureDecodeLoop k then
              Body.lift (σ := Generated.signature) (storage.page_cache.Cache.decode_page_loop k.record
                (core.ops.range.Range.mk start endPos) c (alloc.vec.Vec.with_capacity k.Elem i1))
            else
              Body.mutual (decodePageLoopM k) ()
                (core.ops.range.Range.mk start endPos, c, alloc.vec.Vec.with_capacity k.Elem i1)).eval
          (if isPureDecodeLoop k then
              Body.lift (σ := Generated.signature) (storage.page_cache.Cache.decode_page_loop k.record
                (core.ops.range.Range.mk start endPos) c (alloc.vec.Vec.with_capacity k.Elem i1))
            else
              Body.mutual (decodePageLoopM k) ()
                (core.ops.range.Range.mk start endPos, c, alloc.vec.Vec.with_capacity k.Elem i1)).entry q =
          ok (values1, mid)) :
    q = mid ∧ DecodedPageOK k c.image page.val values1.slice := by
  obtain ⟨pSpec, hpSpec, hpVal, _⟩ := kind_page_spec k
  rw [hpSpec] at hpg; cases Result.ok_injective hpg
  have hst_val : start.val = (page.val * k.pageLen) % UScalar.size UScalarTy.Usize := by
    rw [hstart, usize_wrapping_mul_val, hpVal]
  have hwc_val : (alloc.vec.Vec.with_capacity k.Elem i1).val = [] := rfl
  have hacc0 : ∀ j x, (alloc.vec.Vec.with_capacity k.Elem i1).val[j]? = some x →
      ∃ i : Usize, i.val = start.val + j ∧ k.record.decode c.image i = ok x := by
    intro j x h; simp [hwc_val] at h
  have hst0 : (core.ops.range.Range.mk start endPos).start.val =
      start.val + (alloc.vec.Vec.with_capacity k.Elem i1).val.length := by
    simp [hwc_val]
  revert hev
  cases isPureDecodeLoop k with
  | true =>
    intro hev
    obtain ⟨hloop, hq⟩ := glift_ok hev
    have hdec := decode_page_loop_ok k c start.val _ _ _ _ rfl hst0 hacc0 hloop
    refine ⟨hq.symm, fun j x hjx => ?_⟩
    obtain ⟨idx, hidx, hd⟩ := hdec j x hjx
    exact ⟨idx, by rw [← hst_val]; exact hidx, hd⟩
  | false =>
    intro hev
    obtain ⟨hq, hdec⟩ := decodePageLoopM_eval k c start.val _ _ _ _ _ hst0 hacc0 hev
    refine ⟨hq, fun j x hjx => ?_⟩
    obtain ⟨idx, hidx, hd⟩ := hdec j x hjx
    exact ⟨idx, by rw [← hst_val]; exact hidx, hd⟩

private theorem decodePageBranch_noRead (k : PageRecordKind) (c : storage.page_cache.Cache k.Elem)
    (start endPos i1 : Usize) {q mid : Cursor Generated.signature}
    {fr} {site : Generated.Site} {arg : Generated.Arg site} {res}
    (h : StepsTo (if isPureDecodeLoop k then
              Body.lift (σ := Generated.signature) (storage.page_cache.Cache.decode_page_loop k.record
                (core.ops.range.Range.mk start endPos) c (alloc.vec.Vec.with_capacity k.Elem i1))
            else
              Body.mutual (decodePageLoopM k) ()
                (core.ops.range.Range.mk start endPos, c, alloc.vec.Vec.with_capacity k.Elem i1)).step
          (if isPureDecodeLoop k then
              Body.lift (σ := Generated.signature) (storage.page_cache.Cache.decode_page_loop k.record
                (core.ops.range.Range.mk start endPos) c (alloc.vec.Vec.with_capacity k.Elem i1))
            else
              Body.mutual (decodePageLoopM k) ()
                (core.ops.range.Range.mk start endPos, c, alloc.vec.Vec.with_capacity k.Elem i1)).entry q fr mid)
    (hr : (if isPureDecodeLoop k then
              Body.lift (σ := Generated.signature) (storage.page_cache.Cache.decode_page_loop k.record
                (core.ops.range.Range.mk start endPos) c (alloc.vec.Vec.with_capacity k.Elem i1))
            else
              Body.mutual (decodePageLoopM k) ()
                (core.ops.range.Range.mk start endPos, c, alloc.vec.Vec.with_capacity k.Elem i1)).next fr =
          .read site arg res) : False := by
  have hrw : (if isPureDecodeLoop k then
              Body.lift (σ := Generated.signature) (storage.page_cache.Cache.decode_page_loop k.record
                (core.ops.range.Range.mk start endPos) c (alloc.vec.Vec.with_capacity k.Elem i1))
            else
              Body.mutual (decodePageLoopM k) ()
                (core.ops.range.Range.mk start endPos, c, alloc.vec.Vec.with_capacity k.Elem i1)).ReadsWithin (fun _ => False) := by
    cases isPureDecodeLoop k with
    | true => exact .lift _
    | false => exact decodePageLoopM_noRead k _ _ _
  exact StepsTo.readsWithin hrw h hr

private theorem body_bind_inl_read {σ : Signature} {α β : Type}
    {m : Body σ α} {g : α → Body σ β} {f : m.Frame}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (m.bind g).next (.inl f) = .read site arg res) :
    ∃ res', m.next f = .read site arg res' := by
  dsimp only [Body.bind] at h
  cases hm : m.next f with
  | read s a r => rw [hm] at h; cases h; exact ⟨r, rfl⟩
  | _ => rw [hm] at h; cases h

private theorem body_bind_inr_read {σ : Signature} {α β : Type}
    {m : Body σ α} {g : α → Body σ β} {a : α} {f : (g a).Frame}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (m.bind g).next (.inr ⟨a, f⟩) = .read site arg res) :
    ∃ res', (g a).next f = .read site arg res' := by
  dsimp only [Body.bind] at h
  cases hg : (g a).next f with
  | read s a' r => rw [hg] at h; cases h; exact ⟨r, rfl⟩
  | _ => rw [hg] at h; cases h

private theorem deref_mut_eq_ok {T : Type} {g : std.sync.poison.mutex.MutexGuard T}
    {a : T × (T → std.sync.poison.mutex.MutexGuard T)}
    (h : std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut g = ok a) :
    a = (g.val, fun v => { g with val := v }) :=
  (Result.ok_injective h).symm

private noncomputable abbrev onceLockInitPageTail (k : PageRecordKind)
    (c : storage.page_cache.Cache k.Elem) (page : Usize) (values2 : Slice k.Elem) :
    Body Generated.signature (Slice k.Elem) :=
  (Body.read (σ := Generated.signature) (.decodedBytes k) values2).bind
    fun (bytes : Usize) =>
    (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) c.residents).bind
      fun (r2 : core.result.Result
        (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
        (std.sync.poison.PoisonError
          (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
      (Body.lift (core.result.Result.unwrap
        (std.sync.poison.PoisonError.Insts.CoreFmtDebug
          (std.sync.poison.mutex.MutexGuard
            (storage.page_cache.Residents k.Elem))) r2)).bind fun residents2 =>
        (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
          residents2)).bind fun a =>
          (Body.lift (lift (a.1.bytes.wrapping_add bytes))).bind fun i2 =>
            (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
              (a.2 (storage.page_cache.Residents.mk i2 a.1.active
                a.1.probation a.1.probation_bytes a.1.parked)))).bind fun a =>
              (Body.lift (a.1.active.push_back (page, bytes))).bind fun vd =>
                (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k))
                  (a.2 (storage.page_cache.Residents.mk a.1.bytes vd
                    a.1.probation a.1.probation_bytes a.1.parked))).bind fun (_ : Unit) =>
                  Body.lift (ok values2)

private theorem onceLockInitPage_none_unlock (k : PageRecordKind)
    {c : storage.page_cache.Cache k.Elem} {page : Usize}
    {q q2 mid : Cursor Generated.signature} {values2 : Slice k.Elem}
    {fr : (onceLockInitPageTail k c page values2).Frame}
    {g : Generated.Arg (.mutexUnlock (.residents k))} {res}
    (hsuf : q2 <:+ q)
    (h11 : StepsTo (onceLockInitPageTail k c page values2).step
      (onceLockInitPageTail k c page values2).entry q2 fr mid)
    (hr11 : (onceLockInitPageTail k c page values2).next fr =
      .read (.mutexUnlock (.residents k)) g res)
    (hlock : ∀ g₀ t, ⟨.mutexLock (.residents k), c.residents, .Ok g₀, t⟩ ∈ q →
      g₀.cell = c.residents.cell ∧ ResidentsParkedOK k c.image g₀.val) :
    g.cell = c.residents.cell ∧ ResidentsParkedOK k c.image g.val := by
  obtain ⟨bytes, t₃, q4, _, _, hq4, rfl, h12, hr12⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h11 hr11
  obtain ⟨r2, t₄, q5, _, _, hq5, rfl, h13, hr13⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h12 hr12
  obtain ⟨g₂, _, _, hunwrap2, rfl, h14, hr14⟩ := StepsTo.of_bind_lift_read h13 hr13
  cases r2 with
  | Err e => simp only [core.result.Result.unwrap] at hunwrap2; exact (result_fail_ne_ok hunwrap2).elim
  | Ok g₂' =>
    simp only [core.result.Result.unwrap] at hunwrap2
    cases Result.ok_injective hunwrap2
    have hmem₂ : ⟨.mutexLock (.residents k), c.residents, .Ok g₂, t₄⟩ ∈ q :=
      hsuf.subset (by rw [hq4, hq5]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hcell₂, hok₂⟩ := hlock g₂ t₄ hmem₂
    obtain ⟨a2, _, _, hderef2, rfl, h15, hr15⟩ := StepsTo.of_bind_lift_read h14 hr14
    have ha2_eq := deref_mut_eq_ok hderef2
    subst ha2_eq
    obtain ⟨i2, _, _, _, rfl, h16, hr16⟩ := StepsTo.of_bind_lift_read h15 hr15
    obtain ⟨a3, _, _, hderef3, rfl, h17, hr17⟩ := StepsTo.of_bind_lift_read h16 hr16
    have ha3_eq := deref_mut_eq_ok hderef3
    subst ha3_eq
    obtain ⟨vd, _, _, _, rfl, h18, hr18⟩ := StepsTo.of_bind_lift_read h17 hr17
    rcases StepsTo.of_bind_read_step h18 hr18 with ⟨rfl, -, -, harg_eq⟩ | ⟨_, _, _, _, _, -, rfl, _, hr19⟩
    · cases eq_of_heq harg_eq
      exact ⟨hcell₂, hok₂⟩
    · exact (body_lift_next_read_false hr19).elim

/-- Every `.mutexUnlock (.residents k)` issued by `onceLockInitCode k .page (c, page)` preserves
`ResidentsParkedOK k c.image` and unlocks `c.residents.cell`, provided every prior
`.mutexLock (.residents k)` reply on `c.residents` in `q` carried `c.residents.cell` and a
`ResidentsParkedOK k c.image` map. -/
theorem onceLockInitPage_stepsTo_unlock (k : PageRecordKind)
    {c : storage.page_cache.Cache k.Elem} {page : Usize}
    {q mid : Cursor Generated.signature}
    {fr : (onceLockInitCode k .page (c, page)).Frame}
    {g : Generated.Arg (.mutexUnlock (.residents k))} {res}
    (h : StepsTo (onceLockInitCode k .page (c, page)).step
      (onceLockInitCode k .page (c, page)).entry q fr mid)
    (hr : (onceLockInitCode k .page (c, page)).next fr =
      .read (.mutexUnlock (.residents k)) g res)
    (hlock : ∀ g₀ t, ⟨.mutexLock (.residents k), c.residents, .Ok g₀, t⟩ ∈ q →
      g₀.cell = c.residents.cell ∧ ResidentsParkedOK k c.image g₀.val) :
    g.cell = c.residents.cell ∧ ResidentsParkedOK k c.image g.val := by
  obtain ⟨fr', res', h0, hr0⟩ := stepsTo_read_of_eq (onceLockInitCode_page_eq k (c, page)) h hr
  unfold onceLockInitPageBody at h0 hr0
  obtain ⟨r, t₁, q1, _, _, hq1, rfl, h1, hr1⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h0 hr0
  obtain ⟨g₀, _, _, hunwrap, rfl, h2, hr2⟩ := StepsTo.of_bind_lift_read h1 hr1
  cases r with
  | Err e => simp only [core.result.Result.unwrap] at hunwrap; exact (result_fail_ne_ok hunwrap).elim
  | Ok g₀' =>
    simp only [core.result.Result.unwrap] at hunwrap
    cases Result.ok_injective hunwrap
    obtain ⟨hcell₀, hok₀⟩ := hlock g₀ t₁ (hq1 ▸ List.mem_cons_self)
    obtain ⟨a, _, _, hderef, rfl, h3, hr3⟩ := StepsTo.of_bind_lift_read h2 hr2
    have ha_eq := deref_mut_eq_ok hderef
    subst ha_eq
    obtain ⟨⟨opt1, parked1⟩, _, _, hrem, rfl, h4, hr4⟩ := StepsTo.of_bind_lift_read h3 hr3
    rcases StepsTo.of_bind_read_step h4 hr4 with ⟨rfl, -, -, harg_eq⟩ | ⟨u, t₂, q2, _, _, hq2, rfl, h5, hr5⟩
    · cases eq_of_heq harg_eq
      exact ⟨hcell₀, (residentsParkedOK_remove hok₀ hrem).1⟩
    · cases opt1 with
      | some val =>
        exact (body_lift_next_read_false hr5).elim
      | none =>
        obtain ⟨pgLen, _, _, hpgLen, rfl, h5a, hr5a⟩ := StepsTo.of_bind_lift_read h5 hr5
        obtain ⟨start, _, _, hst, rfl, h6, hr6⟩ := StepsTo.of_bind_lift_read h5a hr5a
        cases Result.ok_injective hst
        obtain ⟨_, _, _, _, rfl, h6a, hr6a⟩ := StepsTo.of_bind_lift_read h6 hr6
        obtain ⟨i, _, _, _, rfl, h7, hr7⟩ := StepsTo.of_bind_lift_read h6a hr6a
        obtain ⟨endPos, _, _, _, rfl, h8, hr8⟩ := StepsTo.of_bind_lift_read h7 hr7
        obtain ⟨i1, _, _, _, rfl, h9, hr9⟩ := StepsTo.of_bind_lift_read h8 hr8
        rcases StepsTo.of_bind h9 with ⟨fl, rfl, hfl⟩ | ⟨values1, q3, f3, rfl, hev_l, h10⟩
        · obtain ⟨_, hrf⟩ := body_bind_inl_read hr9
          exact (decodePageBranch_noRead k c _ endPos i1 hfl hrf).elim
        · obtain ⟨_, hr10⟩ := body_bind_inr_read hr9
          obtain ⟨values2, _, _, _, rfl, h11, hr11⟩ := StepsTo.of_bind_lift_read h10 hr10
          have hq3_eq : q2 = q3 := (decodePageBranch_eval k c page hpgLen rfl hev_l).1
          have hsuf : q3 <:+ q := by
            rw [← hq3_eq, hq1, hq2]
            exact ⟨[_, _], rfl⟩
          exact onceLockInitPage_none_unlock k hsuf h11 hr11 hlock

/-- Any returning run of `onceLockInitCode k .page (c, page)` produces a slice satisfying
`DecodedPageOK k c.image page.val`, provided every `.mutexLock (.residents k)` reply in `q`
carried a `ResidentsParkedOK k c.image` map. -/
theorem onceLockInitPage_eval (k : PageRecordKind)
    {c : storage.page_cache.Cache k.Elem} {page : Usize}
    {q : Cursor Generated.signature} {vals : OnceLockLevel.page.Value k}
    (hev : (onceLockInitCode k .page (c, page)).eval
      (onceLockInitCode k .page (c, page)).entry q = ok (vals, []))
    (hlock : ∀ g₀ t, ⟨.mutexLock (.residents k), c.residents, .Ok g₀, t⟩ ∈ q →
      ResidentsParkedOK k c.image g₀.val) :
    DecodedPageOK k c.image page.val vals := by
  have hev0 := eval_of_eq (onceLockInitCode_page_eq k (c, page)) hev
  unfold onceLockInitPageBody at hev0
  obtain ⟨r, q1, hread1, hev1⟩ := gbind_ok hev0
  obtain ⟨t₁, hq1⟩ := FinePages.gread_ok hread1
  obtain ⟨g₀, hunwrap, hev2⟩ := gbind_lift_ok hev1
  cases r with
  | Err e => simp only [core.result.Result.unwrap] at hunwrap; exact (result_fail_ne_ok hunwrap).elim
  | Ok g₀' =>
    simp only [core.result.Result.unwrap] at hunwrap
    cases Result.ok_injective hunwrap
    have hok₀ : ResidentsParkedOK k c.image g₀.val :=
      hlock g₀ t₁ (hq1 ▸ List.mem_cons_self)
    obtain ⟨a, hderef, hev3⟩ := gbind_lift_ok hev2
    have ha_eq := deref_mut_eq_ok hderef
    subst ha_eq
    obtain ⟨⟨opt1, parked1⟩, hrem, hev4⟩ := gbind_lift_ok hev3
    obtain ⟨_, q2, _, hev5⟩ := gbind_ok hev4
    cases opt1 with
    | some val =>
      obtain ⟨hv, _⟩ := glift_ok hev5
      cases Result.ok_injective hv
      exact (residentsParkedOK_remove hok₀ hrem).2 vals rfl
    | none =>
      obtain ⟨pgLen, hpgLen, hev5a⟩ := gbind_lift_ok hev5
      obtain ⟨start, hst, hev6⟩ := gbind_lift_ok hev5a
      cases Result.ok_injective hst
      obtain ⟨_, _, hev6a⟩ := gbind_lift_ok hev6
      obtain ⟨i, _, hev⟩ := gbind_lift_ok hev6a
      obtain ⟨endPos, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨i1, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨values1, q3, hdec_ev, hev⟩ := gbind_ok hev
      have hdec := (decodePageBranch_eval k c page hpgLen rfl hdec_ev).2
      obtain ⟨values2, hbox, hev⟩ := gbind_lift_ok hev
      simp only [alloc.vec.Vec.into_boxed_slice] at hbox
      cases Result.ok_injective hbox
      obtain ⟨bytes, q4, _, hev⟩ := gbind_ok hev
      obtain ⟨r2, q5, _, hev⟩ := gbind_ok hev
      obtain ⟨g₂, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨a2, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨i2, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨a3, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨vd, _, hev⟩ := gbind_lift_ok hev
      obtain ⟨_, q6, _, hev⟩ := gbind_ok hev
      obtain ⟨hv, _⟩ := glift_ok hev
      cases Result.ok_injective hv
      exact hdec

/-! ### 6. `take_slot` and `pagesTrim` prefix and completion invariants -/

private theorem slice_index_mut_val {α : Type} {s : Slice α} {i : Usize}
    {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize s i = ok (x, back)) :
    ∃ (hlt : i.val < s.val.length), s.val[i.val] = x ∧ back = Slice.set s i ∧ back x = s := by
  unfold Slice.index_mut_usize at h
  obtain ⟨x', hx', hok⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  obtain ⟨hlt, hget⟩ := Leap.Refinement.Models.slice_index_val hx'
  refine ⟨hlt, hget.symm, rfl, ?_⟩
  have : Inhabited α := ⟨x'⟩
  have hup := Slice.update_index_eq α s i hlt
  rwa [← hget] at hup

/-- Hypotheses on the page-cache OnceLock replies appearing in a cursor `q` of `takeSlotBody` or
`pagesTrimBody`. -/
def TrimCursorOK (tags : PageTags) (k : PageRecordKind) (q : Cursor Generated.signature) : Prop :=
  (∀ ol opt back t, ⟨.onceLockGetMut k, ol, (opt, back), t⟩ ∈ q →
    back = (fun _ => ol) ∧
    (∃ img si, tags.superTag ol.cell = some (k, img, si)) ∧
    (∀ sub img si, opt = some sub → tags.superTag ol.cell = some (k, img, si) →
      ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j))) ∧
  (∀ ol1 opt ol1' t, ⟨.onceLockTake k, ol1, (opt, ol1'), t⟩ ∈ q →
    ol1' = ol1 ∧
    (∀ vals img pg, opt = some vals → tags.pageTag ol1.cell = some (k, img, pg) →
      DecodedPageOK k img pg vals)) ∧
  (∀ back opt ol' t, ⟨.onceLockGetMutBack k, (back, opt), ol', t⟩ ∈ q →
    ol' = back opt)

theorem TrimCursorOK.of_suffix {tags : PageTags} {k : PageRecordKind} {q₁ q₂ : Cursor Generated.signature}
    (h : TrimCursorOK tags k q₂) (hsuf : q₁ <:+ q₂) : TrimCursorOK tags k q₁ :=
  ⟨fun ol opt back t hm => h.1 ol opt back t (hsuf.subset hm),
   fun ol1 opt ol1' t hm => h.2.1 ol1 opt ol1' t (hsuf.subset hm),
   fun back opt ol' t hm => h.2.2 back opt ol' t (hsuf.subset hm)⟩

private theorem takeSlotBody_stepsTo_getMutBack (tags : PageTags) (k : PageRecordKind)
    {cache : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))} {page : Usize}
    {q mid : Cursor Generated.signature} {fr : (takeSlotBody k cache page).Frame}
    {back : Option (OnceLockLevel.super.Value k) → std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)}
    {opt : Option (OnceLockLevel.super.Value k)} {res}
    (hc : TrimCursorOK tags k q)
    (h : StepsTo (takeSlotBody k cache page).step (takeSlotBody k cache page).entry q fr mid)
    (hr : (takeSlotBody k cache page).next fr = .read (.onceLockGetMutBack k) (back, opt) res) :
    ∀ sub img' si, opt = some sub → tags.superTag (back opt).cell = some (k, img', si) →
      ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img', si * 64 + j) := by
  unfold takeSlotBody at h hr
  obtain ⟨i, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨a, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨⟨opt3, back3⟩, t₁, q1, _, _, hq1, rfl, h, hr⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
  obtain ⟨hback_eq, _, hsub_tags⟩ := hc.1 a.1 opt3 back3 t₁ (hq1 ▸ List.mem_cons_self)
  cases opt3 with
  | none =>
    rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨_, _, _, _, _, -, rfl, _, hr2⟩
    · cases eq_of_heq harg_eq
      intro _ _ _ h; cases h
    · exact (body_lift_next_read_false hr2).elim
  | some val =>
    obtain ⟨i1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
    obtain ⟨a_4, _, _, hmut1, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
    obtain ⟨-, -, -, hset1⟩ := slice_index_mut_val hmut1
    obtain ⟨⟨opt5, ol5⟩, t₂, q2, _, _, hq2, rfl, h, hr⟩ :=
      StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
    have ha5_eq := (hc.2.1 a_4.1 opt5 ol5 t₂ (by rw [hq1, hq2]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
    rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨_, _, _, _, _, -, rfl, _, hr2⟩
    · cases eq_of_heq harg_eq
      intro sub img' si hsub htag
      cases Option.some.inj hsub
      rw [ha5_eq, hset1]
      rw [hback_eq] at htag
      exact hsub_tags val img' si rfl htag
    · exact (body_lift_next_read_false hr2).elim

private theorem takeSlotBody_eval (tags : PageTags) (k : PageRecordKind)
    {img : alloc.sync.Arc flat.Image}
    {cache : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))} {page : Usize}
    {q mid : Cursor Generated.signature}
    {optVals : Option (Slice k.Elem)}
    {cache' : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))}
    (hcache : ∀ j (hj : j < cache.val.length), ∃ k', tags.superTag cache.val[j].cell = some (k', img, j))
    (hc : TrimCursorOK tags k q)
    (hev : (takeSlotBody k cache page).eval (takeSlotBody k cache page).entry q =
      ok ((optVals, cache'), mid)) :
    mid <:+ q ∧ cache' = cache ∧
    (∀ vals, optVals = some vals → DecodedPageOK k img page.val vals) := by
  unfold takeSlotBody at hev
  obtain ⟨i, hdiv, hev⟩ := gbind_lift_ok hev
  obtain ⟨a, hmut, hev⟩ := gbind_lift_ok hev
  obtain ⟨hlt, hget, -, hset⟩ := slice_index_mut_val hmut
  obtain ⟨⟨opt3, back3⟩, q1, hread1, hev⟩ := gbind_ok hev
  obtain ⟨t₁, hq1⟩ := FinePages.gread_ok hread1
  obtain ⟨hback_eq, ⟨img_ol, si_ol, htag_ol_k⟩, hsub_tags⟩ := hc.1 a.1 opt3 back3 t₁ (hq1 ▸ List.mem_cons_self)
  have hsp : storage.page_cache.SUPER_PAGES.val ≠ 0 := by rw [super_pages_val_eq_64]; decide
  obtain ⟨qdiv, hqdiv, hqdiv_v⟩ := usize_div_val page storage.page_cache.SUPER_PAGES hsp
  rw [hqdiv] at hdiv; cases Result.ok_injective hdiv
  rw [super_pages_val_eq_64] at hqdiv_v
  cases opt3 with
  | none =>
    obtain ⟨a_4, q2, hread2, hev⟩ := gbind_ok hev
    obtain ⟨t₂, hq2⟩ := FinePages.gread_ok hread2
    have ha4_eq : a_4 = a.1 := by
      have := hc.2.2 back3 none a_4 t₂ (by rw [hq1, hq2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hback_eq] at this; exact this
    obtain ⟨hok, hq_mid⟩ := glift_ok hev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    subst hq_mid
    refine ⟨by rw [hq1, hq2]; exact ⟨[_, _], rfl⟩, by rw [ha4_eq, hset], fun _ h => by cases h⟩
  | some val =>
    obtain ⟨i1, hmod, hev⟩ := gbind_lift_ok hev
    obtain ⟨rmod, hrmod, hrmod_v⟩ := usize_mod_val page storage.page_cache.SUPER_PAGES hsp
    rw [hrmod] at hmod; cases Result.ok_injective hmod
    rw [super_pages_val_eq_64] at hrmod_v
    obtain ⟨a_4, hmut1, hev⟩ := gbind_lift_ok hev
    obtain ⟨hlt1, hget1, -, -⟩ := slice_index_mut_val hmut1
    obtain ⟨⟨opt5, ol5⟩, q2, hread2, hev⟩ := gbind_ok hev
    obtain ⟨t₂, hq2⟩ := FinePages.gread_ok hread2
    obtain ⟨-, hdec5⟩ := hc.2.1 a_4.1 opt5 ol5 t₂ (by rw [hq1, hq2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨a_6, q3, hread3, hev⟩ := gbind_ok hev
    obtain ⟨t₃, hq3⟩ := FinePages.gread_ok hread3
    have ha6_eq : a_6 = a.1 := by
      have := hc.2.2 back3 (some (a_4.2 ol5)) a_6 t₃
        (by rw [hq1, hq2, hq3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hback_eq] at this; exact this
    obtain ⟨hok, hq_mid⟩ := glift_ok hev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    subst hq_mid
    refine ⟨by rw [hq1, hq2, hq3]; exact ⟨[_, _, _], rfl⟩, by rw [ha6_eq, hset], fun vals hvs => ?_⟩
    obtain ⟨k', htag_ol_k'⟩ := hcache i.val hlt
    rw [hget] at htag_ol_k'
    have htag_eq := Option.some.inj (htag_ol_k.symm.trans htag_ol_k')
    have himg_eq : img_ol = img := (Prod.mk.inj (Prod.mk.inj htag_eq).2).1
    have hsi_eq : si_ol = i.val := (Prod.mk.inj (Prod.mk.inj htag_eq).2).2
    have htag_ol1 : tags.pageTag a_4.1.cell = some (k, img, i.val * 64 + i1.val) := by
      rw [← hget1]
      exact hsub_tags val img i.val rfl (by rwa [← himg_eq, ← hsi_eq]) i1.val hlt1
    have hpg_eq : i.val * 64 + i1.val = page.val := by omega
    rw [hpg_eq] at htag_ol1
    exact hdec5 vals img page.val hvs htag_ol1

private theorem trimLoop0M_tailRec (k : PageRecordKind) (p) :
    (trimLoop0M k () p).TailRec := by
  unfold trimLoop0M
  split
  · refine .bind (MBody.noCall_ofBody _) fun a => ?_
    cases a.1 with
    | none =>
      exact .bind (MBody.noCall_ofBody _) fun _ =>
        .bind (MBody.noCall_ofBody _) fun _ =>
          .bind (MBody.noCall_ofBody _) fun _ =>
            .bind (MBody.noCall_ofBody _) fun _ => .call _
    | some _ =>
      exact .bind (MBody.noCall_ofBody _) fun _ =>
        .bind (MBody.noCall_ofBody _) fun a_1 => by
          split
          · exact .bind (MBody.noCall_ofBody _) fun _ => .call _
          · exact .bind (MBody.noCall_ofBody _) fun _ => .call _
  · exact .lift _

private theorem trimLoop1M_tailRec (k : PageRecordKind) (p) :
    (trimLoop1M k () p).TailRec := by
  unfold trimLoop1M
  split
  · exact .bind (MBody.noCall_ofBody _) fun _ =>
      .bind (MBody.noCall_ofBody _) fun _ =>
        .bind (MBody.noCall_ofBody _) fun _ =>
          .bind (MBody.noCall_ofBody _) fun _ =>
            .bind (MBody.noCall_ofBody _) fun _ =>
              .bind (MBody.noCall_ofBody _) fun _ =>
                .bind (MBody.noCall_ofBody _) fun _ => .call _
  · exact .lift _

private theorem mbody_lift_read_false {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {r : Result α} {f : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).Frame}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).next f = .read site arg res) : False := by
  cases r <;> simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h

private theorem mbody_call_read_false {σ : Signature} {I : Type} {In Out : I → Type}
    {i : I} {a : In i} {f : (MBody.call (σ := σ) (In := In) (Out := Out) i a).Frame}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (MBody.call (σ := σ) (In := In) (Out := Out) i a).next f = .read site arg res) : False := by
  cases f <;> simp [MBody.call] at h

private theorem mbody_bind_inl_read {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m : MBody σ I In Out α} {g : α → MBody σ I In Out β} {f : m.Frame}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (m.bind g).next (.inl f) = .read site arg res) :
    ∃ res', m.next f = .read site arg res' := by
  dsimp only [MBody.bind] at h
  cases hm : m.next f with
  | read s a r => rw [hm] at h; cases h; exact ⟨r, rfl⟩
  | _ => rw [hm] at h; cases h

private theorem mbody_bind_inr_read {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m : MBody σ I In Out α} {g : α → MBody σ I In Out β} {a : α} {f : (g a).Frame}
    {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (m.bind g).next (.inr ⟨a, f⟩) = .read site arg res) :
    ∃ res', (g a).next f = .read site arg res' := by
  dsimp only [MBody.bind] at h
  cases hg : (g a).next f with
  | read s a' r => rw [hg] at h; cases h; exact ⟨r, rfl⟩
  | _ => rw [hg] at h; cases h

private theorem mbody_ofBody_read {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {b : Body σ α} {f : b.Frame} {site : σ.Site} {arg : σ.Arg site} {res}
    (h : (MBody.ofBody (I := I) (In := In) (Out := Out) b).next f = .read site arg res) :
    ∃ res', b.next f = .read site arg res' := by
  dsimp only [MBody.ofBody] at h
  cases hb : b.next f with
  | read s a r =>
    rw [hb] at h
    dsimp only [Next.toMNext] at h
    cases h
    exact ⟨res, rfl⟩
  | _ =>
    rw [hb] at h
    dsimp only [Next.toMNext] at h
    cases h

private abbrev TrimLoopOut (k : PageRecordKind) : Unit → Type :=
  fun _ => storage.page_cache.Residents k.Elem ×
    Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))

private abbrev TrimLoopIn (k : PageRecordKind) : Unit → Type :=
  fun _ => storage.page_cache.Residents k.Elem ×
    Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize

private theorem trimLoop0M_some_hcall (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
    (p : TrimLoopIn k ())
    (prob2 : alloc.collections.vec_deque.VecDeque (Usize × Usize) alloc.alloc.Global)
    (val : Usize × Usize) (i : Usize)
    (parked2 : std.collections.hash.map.HashMap Usize (Slice k.Elem) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (qc : Cursor Generated.signature)
    (mf : (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).Frame)
    (q' : Cursor Generated.signature) (p' : TrimLoopIn k ()) (res)
    (hca : p.2.1 = cache0) (hc : TrimCursorOK tags k qc)
    (hres' : ResidentsParkedOK k img (storage.page_cache.Residents.mk p.1.bytes p.1.active prob2 i parked2))
    (hms : MSteps (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2))
      (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).entry qc mf q')
    (hcall : (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).next mf = .call () p' res) :
    p'.2.1 = cache0 ∧ ResidentsParkedOK k img p'.1 ∧ TrimCursorOK tags k q' := by
  cases b
  · rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨i1, _, _, f7, rfl, h7, _, h8⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall).elim
    obtain ⟨_, hcall8⟩ := mbody_bind_inr_call hcall
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h7
    obtain ⟨rfl, rfl⟩ := MSteps.of_call h8
    cases hcall8
    exact ⟨hca, hres', hc⟩
  · rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨vd1, _, _, f7, rfl, h7, _, h8⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall).elim
    obtain ⟨_, hcall8⟩ := mbody_bind_inr_call hcall
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h7
    obtain ⟨rfl, rfl⟩ := MSteps.of_call h8
    cases hcall8
    exact ⟨hca, hres', hc⟩

private theorem trimLoop0M_some_hdone (k : PageRecordKind)
    (p : TrimLoopIn k ())
    (prob2 : alloc.collections.vec_deque.VecDeque (Usize × Usize) alloc.alloc.Global)
    (val : Usize × Usize) (i : Usize)
    (parked2 : std.collections.hash.map.HashMap Usize (Slice k.Elem) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (qc : Cursor Generated.signature)
    (mf : (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).Frame)
    (q' : Cursor Generated.signature) (v : TrimLoopOut k ())
    (hms : MSteps (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2))
      (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).entry qc mf q')
    (hdn : (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).next mf = .done v) :
    False := by
  cases b
  · rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
    · exact mbody_bind_inl_done_false hdn
    have hdn8 := mbody_bind_inr_done hdn
    obtain ⟨rfl, rfl⟩ := MSteps.of_call h8
    cases hdn8
  · rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
    · exact mbody_bind_inl_done_false hdn
    have hdn8 := mbody_bind_inr_done hdn
    obtain ⟨rfl, rfl⟩ := MSteps.of_call h8
    cases hdn8

private theorem trimLoop0M_some_hread (k : PageRecordKind)
    (p : TrimLoopIn k ())
    (prob2 : alloc.collections.vec_deque.VecDeque (Usize × Usize) alloc.alloc.Global)
    (val : Usize × Usize) (i : Usize)
    (parked2 : std.collections.hash.map.HashMap Usize (Slice k.Elem) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (qc : Cursor Generated.signature)
    (mf : (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).Frame)
    (mid : Cursor Generated.signature) (site : Generated.Site) (arg : Generated.Arg site) (res)
    (hms : MSteps (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2))
      (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).entry qc mf mid)
    (hr : (if _ : b = true then
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (p.1.active.push_back val)).bind fun vd1 =>
          MBody.call () (storage.page_cache.Residents.mk p.1.bytes vd1 prob2 i parked2, p.2.1, p.2.2)
      else
        (MBody.lift (σ := Generated.signature) (I := Unit) (In := TrimLoopIn k) (Out := TrimLoopOut k)
          (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
          MBody.call () (storage.page_cache.Residents.mk i1 p.1.active prob2 i parked2, p.2.1, p.2.2)).next mf = .read site arg res) :
    False := by
  cases b
  · rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
    · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr; exact mbody_lift_read_false hr'
    · obtain ⟨_, hr'⟩ := mbody_bind_inr_read hr; exact mbody_call_read_false hr'
  · rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
    · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr; exact mbody_lift_read_false hr'
    · obtain ⟨_, hr'⟩ := mbody_bind_inr_read hr; exact mbody_call_read_false hr'

private theorem trimLoop0M_hcall (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
    (hcache : ∀ j (hj : j < cache0.val.length), ∃ k', tags.superTag cache0.val[j].cell = some (k', img, j)) :
    ∀ p qc mf q' p' res,
      (p.2.1 = cache0 ∧ ResidentsParkedOK k img p.1 ∧ TrimCursorOK tags k qc) →
      MSteps (trimLoop0M k () p) (trimLoop0M k () p).entry qc mf q' →
      (trimLoop0M k () p).next mf = .call () p' res →
      (p'.2.1 = cache0 ∧ ResidentsParkedOK k img p'.1 ∧ TrimCursorOK tags k q') := by
  intro p qc mf q' p' res ⟨hca, hres, hc⟩ hms hcall
  unfold trimLoop0M at mf res hms hcall
  revert mf res hms hcall
  by_cases hgt : p.1.bytes > p.2.2
  · rw [dite_eq_left hgt]
    intro mf res hms hcall
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨⟨oa, prob2⟩, _, _, f2, rfl, h1, hd1, h2⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall).elim
    obtain ⟨_, hcall2⟩ := mbody_bind_inr_call hcall
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
    cases oa with
    | none =>
      rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨a_1, _, _, f3, rfl, h3, hd3, h4⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall2).elim
      obtain ⟨_, hcall4⟩ := mbody_bind_inr_call hcall2
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h3
      rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨a_2, _, _, f5, rfl, h5, hd5, h6⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall4).elim
      obtain ⟨_, hcall6⟩ := mbody_bind_inr_call hcall4
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h5
      rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨a_3, _, q7, f7, rfl, h7, hd7, h8⟩
      · exact (mbody_noCall_bind_inl_call_false (MBody.noCall_ofBody _) hcall6).elim
      obtain ⟨_, hcall8⟩ := mbody_bind_inr_call hcall6
      have hev7 := Body.stepsTo_to_eval _ (MSteps.of_ofBody h7) (mbody_ofBody_done hd7)
      obtain ⟨hsuf7, hca7, _⟩ := takeSlotBody_eval tags k (hca ▸ hcache) hc hev7
      rcases MSteps.of_bind h8 with ⟨_, rfl, _⟩ | ⟨i, _, _, f9, rfl, h9, hd9, h10⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall8).elim
      obtain ⟨_, hcall10⟩ := mbody_bind_inr_call hcall8
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h9
      obtain ⟨rfl, rfl⟩ := MSteps.of_call h10
      cases hcall10
      exact ⟨hca7.trans hca, hres, hc.of_suffix hsuf7⟩
    | some val =>
      rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨i, _, _, f3, rfl, h3, hd3, h4⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall2).elim
      obtain ⟨_, hcall4⟩ := mbody_bind_inr_call hcall2
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h3
      rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨a_1, _, _, f5, rfl, h5, hd5, h6⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall4).elim
      obtain ⟨_, hcall6⟩ := mbody_bind_inr_call hcall4
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h5
      have hrem := mbody_lift_done_ok hd5
      have hres' : ResidentsParkedOK k img (storage.page_cache.Residents.mk p.1.bytes p.1.active
          prob2 i a_1.2) :=
        (residentsParkedOK_remove hres hrem).1
      exact trimLoop0M_some_hcall tags k img cache0 p prob2 val i a_1.2
        (core.option.Option.is_none a_1.1) _ f5 q' p' _ hca hc hres' h6 hcall6
  · rw [dite_eq_right hgt]
    intro mf res hms hcall
    obtain ⟨rfl, _⟩ := MSteps.of_lift hms
    exact (mbody_lift_call_false hcall).elim

private theorem trimLoop0M_hdone (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :
    ∀ p qc mf q' v,
      (p.2.1 = cache0 ∧ ResidentsParkedOK k img p.1 ∧ TrimCursorOK tags k qc) →
      MSteps (trimLoop0M k () p) (trimLoop0M k () p).entry qc mf q' →
      (trimLoop0M k () p).next mf = .done v →
      (v.2 = cache0 ∧ ResidentsParkedOK k img v.1) := by
  intro p qc mf q' v ⟨hca, hres, _⟩ hms hdn
  unfold trimLoop0M at mf hms hdn
  revert mf hms hdn
  by_cases hgt : p.1.bytes > p.2.2
  · rw [dite_eq_left hgt]
    intro mf hms hdn
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨⟨oa, prob2⟩, _, _, f2, rfl, _, _, h2⟩
    · exact (mbody_bind_inl_done_false hdn).elim
    have hdn2 := mbody_bind_inr_done hdn
    cases oa with
    | none =>
      rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h4⟩
      · exact (mbody_bind_inl_done_false hdn2).elim
      have hdn4 := mbody_bind_inr_done hdn2
      rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h6⟩
      · exact (mbody_bind_inl_done_false hdn4).elim
      have hdn6 := mbody_bind_inr_done hdn4
      rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
      · exact (mbody_bind_inl_done_false hdn6).elim
      have hdn8 := mbody_bind_inr_done hdn6
      rcases MSteps.of_bind h8 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h10⟩
      · exact (mbody_bind_inl_done_false hdn8).elim
      have hdn10 := mbody_bind_inr_done hdn8
      obtain ⟨rfl, rfl⟩ := MSteps.of_call h10
      cases hdn10
    | some val =>
      rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨i, _, _, _, rfl, _, _, h4⟩
      · exact (mbody_bind_inl_done_false hdn2).elim
      have hdn4 := mbody_bind_inr_done hdn2
      rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨a_1, _, _, f6, rfl, _, _, h6⟩
      · exact (mbody_bind_inl_done_false hdn4).elim
      have hdn6 := mbody_bind_inr_done hdn4
      exact (trimLoop0M_some_hdone k p prob2 val i a_1.2
        (core.option.Option.is_none a_1.1) _ f6 q' v h6 hdn6).elim
  · rw [dite_eq_right hgt]
    intro mf hms hdn
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift hms
    cases Result.ok_injective (mbody_lift_done_ok hdn)
    exact ⟨hca, hres⟩

private theorem trimLoop0M_hread (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :
    ∀ p qc mf mid back opt res,
      (p.2.1 = cache0 ∧ ResidentsParkedOK k img p.1 ∧ TrimCursorOK tags k qc) →
      MSteps (trimLoop0M k () p) (trimLoop0M k () p).entry qc mf mid →
      (trimLoop0M k () p).next mf = .read (.onceLockGetMutBack k) (back, opt) res →
      ∀ sub img' si, opt = some sub → tags.superTag (back opt).cell = some (k, img', si) →
        ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img', si * 64 + j) := by
  intro p qc mf mid back opt res ⟨_, _, hc⟩ hms hr
  unfold trimLoop0M at mf res hms hr
  revert mf res hms hr
  by_cases hgt : p.1.bytes > p.2.2
  · rw [dite_eq_left hgt]
    intro mf res hms hr
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨⟨oa, prob2⟩, _, _, f2, rfl, h1, _, h2⟩
    · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr; exact (mbody_lift_read_false hr').elim
    · obtain ⟨_, hr2⟩ := mbody_bind_inr_read hr
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
      cases oa with
      | none =>
        rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, h3, _, h4⟩
        · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr2; exact (mbody_lift_read_false hr').elim
        obtain ⟨_, hr4⟩ := mbody_bind_inr_read hr2
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h3
        rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨a_2, _, _, _, rfl, h5, _, h6⟩
        · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr4; exact (mbody_lift_read_false hr').elim
        obtain ⟨_, hr6⟩ := mbody_bind_inr_read hr4
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h5
        rcases MSteps.of_bind h6 with ⟨f7, rfl, h7⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
        · obtain ⟨_, hr7⟩ := mbody_bind_inl_read hr6
          obtain ⟨_, hr7'⟩ := mbody_ofBody_read hr7
          exact takeSlotBody_stepsTo_getMutBack tags k hc (MSteps.of_ofBody h7) hr7'
        · obtain ⟨_, hr8⟩ := mbody_bind_inr_read hr6
          rcases MSteps.of_bind h8 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h10⟩
          · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr8; exact (mbody_lift_read_false hr').elim
          · obtain ⟨_, hr10⟩ := mbody_bind_inr_read hr8
            exact (mbody_call_read_false hr10).elim
      | some val =>
        rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨i, _, _, _, rfl, _, _, h4⟩
        · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr2; exact (mbody_lift_read_false hr').elim
        obtain ⟨_, hr4⟩ := mbody_bind_inr_read hr2
        rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨a_1, _, _, f6, rfl, _, _, h6⟩
        · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr4; exact (mbody_lift_read_false hr').elim
        obtain ⟨_, hr6⟩ := mbody_bind_inr_read hr4
        exact (trimLoop0M_some_hread k p prob2 val i a_1.2
          (core.option.Option.is_none a_1.1) _ f6 mid _ _ _ h6 hr6).elim
  · rw [dite_eq_right hgt]
    intro mf res hms hr
    exact (mbody_lift_read_false hr).elim

private theorem trimLoop1M_hcall (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
    (hcache : ∀ j (hj : j < cache0.val.length), ∃ k', tags.superTag cache0.val[j].cell = some (k', img, j)) :
    ∀ p qc mf q' p' res,
      (p.2.1 = cache0 ∧ ResidentsParkedOK k img p.1 ∧ TrimCursorOK tags k qc) →
      MSteps (trimLoop1M k () p) (trimLoop1M k () p).entry qc mf q' →
      (trimLoop1M k () p).next mf = .call () p' res →
      (p'.2.1 = cache0 ∧ ResidentsParkedOK k img p'.1 ∧ TrimCursorOK tags k q') := by
  intro p qc mf q' p' res ⟨hca, hres, hc⟩ hms hcall
  unfold trimLoop1M at mf res hms hcall
  revert mf res hms hcall
  by_cases hlt : p.1.probation_bytes < p.2.2
  · rw [dite_eq_left hlt]
    intro mf res hms hcall
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨a, _, _, _, rfl, h1, _, h2⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall).elim
    obtain ⟨_, hcall2⟩ := mbody_bind_inr_call hcall
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
    rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨a_1, _, _, _, rfl, h3, _, h4⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall2).elim
    obtain ⟨_, hcall4⟩ := mbody_bind_inr_call hcall2
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h3
    rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨a_2, _, q5, _, rfl, h5, hd5, h6⟩
    · exact (mbody_noCall_bind_inl_call_false (MBody.noCall_ofBody _) hcall4).elim
    obtain ⟨_, hcall6⟩ := mbody_bind_inr_call hcall4
    have hev5 := Body.stepsTo_to_eval _ (MSteps.of_ofBody h5) (mbody_ofBody_done hd5)
    obtain ⟨hsuf5, hca5, hdec5⟩ := takeSlotBody_eval tags k (hca ▸ hcache) hc hev5
    rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨values, _, _, _, rfl, h7, hd7, h8⟩
    · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall6).elim
    obtain ⟨_, hcall8⟩ := mbody_bind_inr_call hcall6
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h7
    have hunw := mbody_lift_done_ok hd7
    cases hopt2 : a_2.1 with
    | none => rw [hopt2] at hunw; simp only [core.option.Option.unwrap] at hunw; exact (result_fail_ne_ok hunw).elim
    | some v2 =>
      rw [hopt2] at hunw; simp only [core.option.Option.unwrap] at hunw
      cases Result.ok_injective hunw
      have hdec_v := hdec5 values hopt2
      rcases MSteps.of_bind h8 with ⟨_, rfl, _⟩ | ⟨a_3, _, _, _, rfl, h9, hd9, h10⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall8).elim
      obtain ⟨_, hcall10⟩ := mbody_bind_inr_call hcall8
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h9
      have hins := mbody_lift_done_ok hd9
      have hres' : ResidentsParkedOK k img (storage.page_cache.Residents.mk p.1.bytes a.2 p.1.probation
          p.1.probation_bytes a_3.2) :=
        residentsParkedOK_insert hres hdec_v hins
      rcases MSteps.of_bind h10 with ⟨_, rfl, _⟩ | ⟨vd1, _, _, _, rfl, h11, _, h12⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall10).elim
      obtain ⟨_, hcall12⟩ := mbody_bind_inr_call hcall10
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h11
      rcases MSteps.of_bind h12 with ⟨_, rfl, _⟩ | ⟨i, _, _, _, rfl, h13, _, h14⟩
      · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcall12).elim
      obtain ⟨_, hcall14⟩ := mbody_bind_inr_call hcall12
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h13
      obtain ⟨rfl, rfl⟩ := MSteps.of_call h14
      cases hcall14
      exact ⟨hca5.trans hca, hres', hc.of_suffix hsuf5⟩
  · rw [dite_eq_right hlt]
    intro mf res hms hcall
    obtain ⟨rfl, _⟩ := MSteps.of_lift hms
    exact (mbody_lift_call_false hcall).elim

private theorem trimLoop1M_hdone (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :
    ∀ p qc mf q' v,
      (p.2.1 = cache0 ∧ ResidentsParkedOK k img p.1 ∧ TrimCursorOK tags k qc) →
      MSteps (trimLoop1M k () p) (trimLoop1M k () p).entry qc mf q' →
      (trimLoop1M k () p).next mf = .done v →
      (v.2 = cache0 ∧ ResidentsParkedOK k img v.1) := by
  intro p qc mf q' v ⟨hca, hres, _⟩ hms hdn
  unfold trimLoop1M at mf hms hdn
  revert mf hms hdn
  by_cases hlt : p.1.probation_bytes < p.2.2
  · rw [dite_eq_left hlt]
    intro mf hms hdn
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h2⟩
    · exact (mbody_bind_inl_done_false hdn).elim
    have hdn2 := mbody_bind_inr_done hdn
    rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h4⟩
    · exact (mbody_bind_inl_done_false hdn2).elim
    have hdn4 := mbody_bind_inr_done hdn2
    rcases MSteps.of_bind h4 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h6⟩
    · exact (mbody_bind_inl_done_false hdn4).elim
    have hdn6 := mbody_bind_inr_done hdn4
    rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
    · exact (mbody_bind_inl_done_false hdn6).elim
    have hdn8 := mbody_bind_inr_done hdn6
    rcases MSteps.of_bind h8 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h10⟩
    · exact (mbody_bind_inl_done_false hdn8).elim
    have hdn10 := mbody_bind_inr_done hdn8
    rcases MSteps.of_bind h10 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h12⟩
    · exact (mbody_bind_inl_done_false hdn10).elim
    have hdn12 := mbody_bind_inr_done hdn10
    rcases MSteps.of_bind h12 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h14⟩
    · exact (mbody_bind_inl_done_false hdn12).elim
    have hdn14 := mbody_bind_inr_done hdn12
    obtain ⟨rfl, rfl⟩ := MSteps.of_call h14
    cases hdn14
  · rw [dite_eq_right hlt]
    intro mf hms hdn
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift hms
    cases Result.ok_injective (mbody_lift_done_ok hdn)
    exact ⟨hca, hres⟩

private theorem trimLoop1M_hread (tags : PageTags) (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image)
    (cache0 : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :
    ∀ p qc mf mid back opt res,
      (p.2.1 = cache0 ∧ ResidentsParkedOK k img p.1 ∧ TrimCursorOK tags k qc) →
      MSteps (trimLoop1M k () p) (trimLoop1M k () p).entry qc mf mid →
      (trimLoop1M k () p).next mf = .read (.onceLockGetMutBack k) (back, opt) res →
      ∀ sub img' si, opt = some sub → tags.superTag (back opt).cell = some (k, img', si) →
        ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img', si * 64 + j) := by
  intro p qc mf mid back opt res ⟨_, _, hc⟩ hms hr
  unfold trimLoop1M at mf res hms hr
  revert mf res hms hr
  by_cases hlt : p.1.probation_bytes < p.2.2
  · rw [dite_eq_left hlt]
    intro mf res hms hr
    rcases MSteps.of_bind hms with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, h1, _, h2⟩
    · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr; exact (mbody_lift_read_false hr').elim
    obtain ⟨_, hr2⟩ := mbody_bind_inr_read hr
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
    rcases MSteps.of_bind h2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, h3, _, h4⟩
    · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr2; exact (mbody_lift_read_false hr').elim
    obtain ⟨_, hr4⟩ := mbody_bind_inr_read hr2
    obtain ⟨rfl, rfl⟩ := MSteps.of_lift h3
    rcases MSteps.of_bind h4 with ⟨f5, rfl, h5⟩ | ⟨_, _, _, _, rfl, _, _, h6⟩
    · obtain ⟨_, hr5⟩ := mbody_bind_inl_read hr4
      obtain ⟨_, hr5'⟩ := mbody_ofBody_read hr5
      exact takeSlotBody_stepsTo_getMutBack tags k hc (MSteps.of_ofBody h5) hr5'
    · obtain ⟨_, hr6⟩ := mbody_bind_inr_read hr4
      rcases MSteps.of_bind h6 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h8⟩
      · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr6; exact (mbody_lift_read_false hr').elim
      obtain ⟨_, hr8⟩ := mbody_bind_inr_read hr6
      rcases MSteps.of_bind h8 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h10⟩
      · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr8; exact (mbody_lift_read_false hr').elim
      obtain ⟨_, hr10⟩ := mbody_bind_inr_read hr8
      rcases MSteps.of_bind h10 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h12⟩
      · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr10; exact (mbody_lift_read_false hr').elim
      obtain ⟨_, hr12⟩ := mbody_bind_inr_read hr10
      rcases MSteps.of_bind h12 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h14⟩
      · obtain ⟨_, hr'⟩ := mbody_bind_inl_read hr12; exact (mbody_lift_read_false hr').elim
      obtain ⟨_, hr14⟩ := mbody_bind_inr_read hr12
      exact (mbody_call_read_false hr14).elim
  · rw [dite_eq_right hlt]
    intro mf res hms hr
    exact (mbody_lift_read_false hr).elim

/-- Every `.onceLockGetMutBack k` issued by `Twin.fineOp (.pagesTrim k) (p, lim)` writes back a
super-page sub-slice whose `.page` cells remain tagged with `(k, img, si * 64 + j)`. -/
theorem pagesTrim_stepsTo_getMutBack (tags : PageTags) (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {lim : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesTrim k) (p, lim)).Frame}
    {back : Option (OnceLockLevel.super.Value k) → std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)}
    {opt : Option (OnceLockLevel.super.Value k)} {res}
    (hp : CacheTagged tags p.cache)
    (hexcl : ∀ reply t, ⟨.exclusive (.pageCache k), p.cache, reply, t⟩ ∈ q → ArcReplyOK p.cache reply)
    (hlock : ∀ g₀ t, ⟨.mutexLock (.residents k), p.cache.residents, .Ok g₀, t⟩ ∈ q →
      ResidentsParkedOK k p.cache.image g₀.val)
    (hc : TrimCursorOK tags k q)
    (h : StepsTo (Twin.fineOp (.pagesTrim k) (p, lim)).step
      (Twin.fineOp (.pagesTrim k) (p, lim)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesTrim k) (p, lim)).next fr =
      .read (.onceLockGetMutBack k) (back, opt) res) :
    ∀ sub img' si, opt = some sub → tags.superTag (back opt).cell = some (k, img', si) →
      ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img', si * 64 + j) := by
  rcases p with ⟨pc⟩
  obtain ⟨fr', res', h0, hr0⟩ := stepsTo_read_of_eq (twin_fineOp_pagesTrim_eq k ⟨pc⟩ lim) h hr
  unfold pagesTrimBody at h0 hr0
  obtain ⟨⟨oa, aback⟩, t₁, q1, _, _, hq1, rfl, h1, hr1⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h0 hr0
  have harc := hexcl (oa, aback) t₁ (hq1 ▸ List.mem_cons_self)
  cases oa with
  | none =>
    exact (body_lift_next_read_false hr1).elim
  | some val =>
    have hval_eq : val = pc := (harc.1 val rfl).1
    subst val
    rcases StepsTo.of_bind h1 with ⟨fl, rfl, hfl⟩ | ⟨_, _, _, rfl, _, _⟩
    · obtain ⟨_, hrf0⟩ := body_bind_inl_read hr1
      obtain ⟨r, t₂, q2, _, _, hq2, rfl, hfl1, hrf1⟩ :=
        StepsTo.of_bind_read_ne (by intro hc; cases hc) hfl hrf0
      obtain ⟨g₀, _, _, hunw, rfl, hfl2, hrf2⟩ := StepsTo.of_bind_lift_read hfl1 hrf1
      cases r with
      | Err e => simp only [core.result.Result.unwrap] at hunw; exact (result_fail_ne_ok hunw).elim
      | Ok g₀' =>
        simp only [core.result.Result.unwrap] at hunw
        cases Result.ok_injective hunw
        have hok₀ := hlock g₀ t₂ (by rw [hq1, hq2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨a_d, _, _, hderef, rfl, hfl3, hrf3⟩ := StepsTo.of_bind_lift_read hfl2 hrf2
        have had_eq := deref_mut_eq_ok hderef
        subst had_eq
        have hc2 : TrimCursorOK tags k q2 := hc.of_suffix (by rw [hq1, hq2]; exact ⟨[_, _], rfl⟩)
        rcases StepsTo.of_bind hfl3 with ⟨fL, rfl, hfL⟩ | ⟨_, _, _, rfl, _, hU⟩
        · obtain ⟨_, hrL⟩ := body_bind_inl_read hrf3
          rcases StepsTo.of_bind hfL with ⟨f0, rfl, hf0⟩ | ⟨a0, q3, f1, rfl, hev0, hf1⟩
          · obtain ⟨_, hr0'⟩ := body_bind_inl_read hrL
            obtain ⟨qc, _, _, hInv, hms, hmn⟩ :=
              mutual_tail_read (trimLoop0M_tailRec k) _ _
                (trimLoop0M_hcall tags k pc.image pc.cache hp.2)
                (trimLoop0M_hdone tags k pc.image pc.cache)
                ⟨rfl, hok₀, hc2⟩ hf0 hr0'
            exact trimLoop0M_hread tags k pc.image pc.cache _ _ _ _ _ _ _ hInv hms hmn
          · obtain ⟨_, hr1'⟩ := body_bind_inr_read hrL
            obtain ⟨f0', hf0, hd0⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev0
            have h0_out := mutual_tail_done (trimLoop0M_tailRec k) _ _
              (trimLoop0M_hcall tags k pc.image pc.cache hp.2)
              (trimLoop0M_hdone tags k pc.image pc.cache)
              ⟨rfl, hok₀, hc2⟩ hf0 hd0
            have hsuf3 : q3 <:+ q2 := StepsTo.suffix hf0
            obtain ⟨target, _, _, _, rfl, hf1', hrL'⟩ := StepsTo.of_bind_lift_read hf1 hr1'
            obtain ⟨qc, _, _, hInv, hms, hmn⟩ :=
              mutual_tail_read (trimLoop1M_tailRec k) _ _
                (trimLoop1M_hcall tags k pc.image pc.cache hp.2)
                (trimLoop1M_hdone tags k pc.image pc.cache)
                ⟨h0_out.1, h0_out.2, hc2.of_suffix hsuf3⟩ hf1' hrL'
            exact trimLoop1M_hread tags k pc.image pc.cache _ _ _ _ _ _ _ hInv hms hmn
        · obtain ⟨_, hrU⟩ := body_bind_inr_read hrf3
          obtain ⟨_, _, _, _, _, -, rfl, _, hr_fin⟩ :=
            StepsTo.of_bind_read_ne (by intro hc; cases hc) hU hrU
          exact (body_lift_next_read_false hr_fin).elim
    · obtain ⟨_, hr_fin⟩ := body_bind_inr_read hr1
      exact (body_lift_next_read_false hr_fin).elim

/-- Every `.mutexUnlock (.residents k)` issued by `Twin.fineOp (.pagesTrim k) (p, lim)` unlocks
`p.cache.residents.cell` and preserves `ResidentsParkedOK k p.cache.image`. -/
theorem pagesTrim_stepsTo_unlock (tags : PageTags) (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {lim : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesTrim k) (p, lim)).Frame}
    {g : Generated.Arg (.mutexUnlock (.residents k))} {res}
    (hp : CacheTagged tags p.cache)
    (hexcl : ∀ reply t, ⟨.exclusive (.pageCache k), p.cache, reply, t⟩ ∈ q → ArcReplyOK p.cache reply)
    (hlock : ∀ g₀ t, ⟨.mutexLock (.residents k), p.cache.residents, .Ok g₀, t⟩ ∈ q →
      g₀.cell = p.cache.residents.cell ∧ ResidentsParkedOK k p.cache.image g₀.val)
    (hc : TrimCursorOK tags k q)
    (h : StepsTo (Twin.fineOp (.pagesTrim k) (p, lim)).step
      (Twin.fineOp (.pagesTrim k) (p, lim)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesTrim k) (p, lim)).next fr =
      .read (.mutexUnlock (.residents k)) g res) :
    g.cell = p.cache.residents.cell ∧ ResidentsParkedOK k p.cache.image g.val := by
  rcases p with ⟨pc⟩
  obtain ⟨fr', res', h0, hr0⟩ := stepsTo_read_of_eq (twin_fineOp_pagesTrim_eq k ⟨pc⟩ lim) h hr
  unfold pagesTrimBody at h0 hr0
  obtain ⟨⟨oa, aback⟩, t₁, q1, _, _, hq1, rfl, h1, hr1⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h0 hr0
  have harc := hexcl (oa, aback) t₁ (hq1 ▸ List.mem_cons_self)
  cases oa with
  | none =>
    exact (body_lift_next_read_false hr1).elim
  | some val =>
    have hval_eq : val = pc := (harc.1 val rfl).1
    subst val
    rcases StepsTo.of_bind h1 with ⟨fl, rfl, hfl⟩ | ⟨_, _, _, rfl, _, _⟩
    · obtain ⟨_, hrf0⟩ := body_bind_inl_read hr1
      obtain ⟨r, t₂, q2, _, _, hq2, rfl, hfl1, hrf1⟩ :=
        StepsTo.of_bind_read_ne (by intro hc; cases hc) hfl hrf0
      obtain ⟨g₀, _, _, hunw, rfl, hfl2, hrf2⟩ := StepsTo.of_bind_lift_read hfl1 hrf1
      cases r with
      | Err e => simp only [core.result.Result.unwrap] at hunw; exact (result_fail_ne_ok hunw).elim
      | Ok g₀' =>
        simp only [core.result.Result.unwrap] at hunw
        cases Result.ok_injective hunw
        obtain ⟨hcell₀, hok₀⟩ := hlock g₀ t₂ (by rw [hq1, hq2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨a_d, _, _, hderef, rfl, hfl3, hrf3⟩ := StepsTo.of_bind_lift_read hfl2 hrf2
        have had_eq := deref_mut_eq_ok hderef
        subst had_eq
        have hc2 : TrimCursorOK tags k q2 := hc.of_suffix (by rw [hq1, hq2]; exact ⟨[_, _], rfl⟩)
        rcases StepsTo.of_bind hfl3 with ⟨fL, rfl, hfL⟩ | ⟨a_1, q4, fU, rfl, hevL, hU⟩
        · obtain ⟨_, hrL⟩ := body_bind_inl_read hrf3
          have hrw_both :
              ((Body.mutual (trimLoop0M k) () (g₀.val, pc.cache, lim)).bind fun a =>
                (Body.lift (a.1.bytes / 4#usize)).bind fun target =>
                  Body.mutual (trimLoop1M k) () (a.1, a.2, target)).ReadsWithin
                (fun (s : Generated.Site) =>
                  s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) :=
            .bind (.block (fun _ p0 => trimLoop0M_readsWithin k p0) () _) fun _ =>
              .bind (.lift _) fun _ =>
                .block (fun _ p1 => trimLoop1M_readsWithin k p1) () _
          have hs := StepsTo.readsWithin hrw_both hfL hrL
          rcases hs with h | h | h <;> cases h
        · obtain ⟨_, hrU⟩ := body_bind_inr_read hrf3
          obtain ⟨a0, q3, hev0, hev1⟩ := gbind_ok hevL
          obtain ⟨f0', hf0, hd0⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev0
          have h0_out := mutual_tail_done (trimLoop0M_tailRec k) _ _
            (trimLoop0M_hcall tags k pc.image pc.cache hp.2)
            (trimLoop0M_hdone tags k pc.image pc.cache)
            ⟨rfl, hok₀, hc2⟩ hf0 hd0
          obtain ⟨target, _, hev1'⟩ := gbind_lift_ok hev1
          obtain ⟨f1', hf1, hd1⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev1'
          have h1_out := mutual_tail_done (trimLoop1M_tailRec k) _ _
            (trimLoop1M_hcall tags k pc.image pc.cache hp.2)
            (trimLoop1M_hdone tags k pc.image pc.cache)
            ⟨h0_out.1, h0_out.2, hc2.of_suffix (StepsTo.suffix hf0)⟩ hf1 hd1
          rcases StepsTo.of_bind_read_step hU hrU with
            ⟨rfl, -, -, harg_eq⟩ | ⟨_, _, _, _, _, -, rfl, _, hr_fin⟩
          · cases eq_of_heq harg_eq
            exact ⟨hcell₀, h1_out.2⟩
          · exact (body_lift_next_read_false hr_fin).elim
    · obtain ⟨_, hr_fin⟩ := body_bind_inr_read hr1
      exact (body_lift_next_read_false hr_fin).elim

/-- Any returning run of `Twin.fineOp (.pagesTrim k) (p, lim)` returns a `Pages` handle whose
cache still satisfies `CacheTagged tags` (in fact `p' = p`). -/
theorem pagesTrim_eval (tags : PageTags) (k : PageRecordKind)
    {p p' : storage.page_cache.Pages k.Elem} {lim : Usize}
    {q : Cursor Generated.signature}
    (hp : CacheTagged tags p.cache)
    (hexcl : ∀ reply t, ⟨.exclusive (.pageCache k), p.cache, reply, t⟩ ∈ q → ArcReplyOK p.cache reply)
    (hlock : ∀ g₀ t, ⟨.mutexLock (.residents k), p.cache.residents, .Ok g₀, t⟩ ∈ q →
      ResidentsParkedOK k p.cache.image g₀.val)
    (hc : TrimCursorOK tags k q)
    (hev : (Twin.fineOp (.pagesTrim k) (p, lim)).eval
      (Twin.fineOp (.pagesTrim k) (p, lim)).entry q = ok (p', [])) :
    p' = p ∧ CacheTagged tags p'.cache := by
  rcases p with ⟨pc⟩
  have hev0 := eval_of_eq (twin_fineOp_pagesTrim_eq k ⟨pc⟩ lim) hev
  unfold pagesTrimBody at hev0
  obtain ⟨⟨oa, aback⟩, q1, hread1, hev1⟩ := gbind_ok hev0
  obtain ⟨t₁, hq1⟩ := FinePages.gread_ok hread1
  have harc := hexcl (oa, aback) t₁ (hq1 ▸ List.mem_cons_self)
  cases oa with
  | none =>
    obtain ⟨hok, _⟩ := glift_ok hev1
    cases Result.ok_injective hok
    have hb := harc.2 rfl
    dsimp only at hb ⊢
    rw [hb]
    exact ⟨rfl, hp⟩
  | some val =>
    obtain ⟨hval_eq, hback_eq⟩ := harc.1 val rfl
    subst val
    obtain ⟨cache1, q2, hev_in0, hev_out⟩ := gbind_ok hev1
    obtain ⟨r, q3, hread2, hev_in1⟩ := gbind_ok hev_in0
    obtain ⟨t₂, hq2⟩ := FinePages.gread_ok hread2
    obtain ⟨g₀, hunw, hev_in2⟩ := gbind_lift_ok hev_in1
    cases r with
    | Err e => simp only [core.result.Result.unwrap] at hunw; exact (result_fail_ne_ok hunw).elim
    | Ok g₀' =>
      simp only [core.result.Result.unwrap] at hunw
      cases Result.ok_injective hunw
      have hok₀ := hlock g₀ t₂ (by rw [hq1, hq2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨a_d, hderef, hev_in3⟩ := gbind_lift_ok hev_in2
      have had_eq := deref_mut_eq_ok hderef
      subst had_eq
      have hc2 : TrimCursorOK tags k q3 := hc.of_suffix (by rw [hq1, hq2]; exact ⟨[_, _], rfl⟩)
      obtain ⟨a_1, q4, hevL, hev_in4⟩ := gbind_ok hev_in3
      obtain ⟨a0, q5, hev0', hev1'⟩ := gbind_ok hevL
      obtain ⟨f0', hf0, hd0⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev0'
      have h0_out := mutual_tail_done (trimLoop0M_tailRec k) _ _
        (trimLoop0M_hcall tags k pc.image pc.cache hp.2)
        (trimLoop0M_hdone tags k pc.image pc.cache)
        ⟨rfl, hok₀, hc2⟩ hf0 hd0
      obtain ⟨target, _, hev1''⟩ := gbind_lift_ok hev1'
      obtain ⟨f1', hf1, hd1⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev1''
      have h1_out := mutual_tail_done (trimLoop1M_tailRec k) _ _
        (trimLoop1M_hcall tags k pc.image pc.cache hp.2)
        (trimLoop1M_hdone tags k pc.image pc.cache)
        ⟨h0_out.1, h0_out.2, hc2.of_suffix (StepsTo.suffix hf0)⟩ hf1 hd1
      obtain ⟨_, q6, _, hev_in5⟩ := gbind_ok hev_in4
      obtain ⟨hc1_ok, _⟩ := glift_ok hev_in5
      cases Result.ok_injective hc1_ok
      obtain ⟨hp'_ok, _⟩ := glift_ok hev_out
      cases Result.ok_injective hp'_ok
      have hca_eq : storage.page_cache.Cache.mk pc.residents pc.image
          pc.len pc.num_pages a_1.2 = pc := by
        cases pc; simp only [h1_out.1]
      dsimp only at hback_eq ⊢
      rw [hca_eq, hback_eq pc]
      exact ⟨rfl, hp⟩

end Leap.Host.PagesRel
