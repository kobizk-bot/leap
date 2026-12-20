module

public import Kernel
public import LeapRefinement.Host.Recorded
public import LeapRefinement.Host.PageRecordKind
public import LeapRefinement.Host.PageLayout
public import LeapRefinement.Statement.KernelAPI

/-!
# The simple host (`Statement/PureHost.lean`)

The site alphabet of the pure bodies (`PureSite`, `pureSignature`), the rules each site reply obeys (`ReplyOK`,
`SimpleReplies`), and the single-process simple host (`SimpleStep`, `SimpleHost.RunsOf`).

This module imports only the extracted kernel types (`Kernel`), generic recorded-cursor types
(`Host.Recorded`), the page-record enum (`Host.PageRecordKind`), the page-cache layout (`Host.PageLayout`), and the
public API (`Statement.KernelAPI`).
No mutex locks, channels, `OnceLock`, `File::open`, or thread spawn appear in `PureSite`; only the
claim-queue `Mutex::new` called by `dispatch_batch` before `Checkers::run`.

Every reply a rule leaves free (a capacity above length, a limit read, a cancellation poll, a lost worker,
any `Err` of a file operation) can only make the kernel refuse; that is proved by `pure_kernel_sound`, not
assumed as a rule here.
-/

@[expose] public section
noncomputable section

namespace Leap.Statement

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.EndStatement
open Leap.Host.Generated (PageRecordKind)

/-! ### Sites and signature -/

/-- Arena vectors whose allocated capacity a pure body reads. -/
inductive PureVecKind where
  | level | name | nameKey | packed | pair | levelArgs | wideMasks | nats | strs

abbrev PureVecKind.Elem : PureVecKind → Type
  | .level => level_ast.Univ
  | .name => alloc.sync.Arc Str
  | .nameKey => env.NameKey
  | .packed => scope_backend.PackedNode
  | .pair => Array U32 2#usize
  | .levelArgs => U32
  | .wideMasks => U64
  | .nats => alloc.sync.Arc num_bigint.biguint.BigUint
  | .strs => alloc.sync.Arc String

/-- Hash maps whose allocated capacity a pure body reads. -/
inductive PureMapKind where
  | hintTail | cache

abbrev PureMapKind.Key : PureMapKind → Type
  | .hintTail => U32
  | .cache => U128

abbrev PureMapKind.Val : PureMapKind → Type
  | .hintTail => U32
  | .cache => U32

/-- Shared `Arc` payloads on which a pure body calls `Arc::get_mut`.
`page_cache::Cache` is omitted because the page cache is cut at `Pages::*`. -/
inductive PureArcKind where
  | levelInterner | levelBase | nameBase | nameKeyBase | declMap | nameMap
  | packedBase | pairBase | levelArgsBase | wideMasksBase | natsBase | strsBase | hintMap
  | flatLevel | flatDecl | flatName | flatU32 | flatNameKey | flatNativeModule | flatArtifact | flatCopies

abbrev PureArcKind.Val : PureArcKind → Type
  | .levelInterner => storage.Map level_ast.Univ U32
  | .levelBase => storage.Base level_ast.Univ
  | .nameBase => storage.Base (alloc.sync.Arc Str)
  | .nameKeyBase => storage.Base env.NameKey
  | .declMap => storage.Map U32 (alloc.sync.Arc env.Decl)
  | .nameMap => storage.Map (alloc.sync.Arc Str) U32
  | .packedBase => storage.Base scope_backend.PackedNode
  | .pairBase => storage.Base (Array U32 2#usize)
  | .levelArgsBase => storage.Base U32
  | .wideMasksBase => storage.Base U64
  | .natsBase => storage.Base (alloc.sync.Arc num_bigint.biguint.BigUint)
  | .strsBase => storage.Base (alloc.sync.Arc String)
  | .hintMap => storage.Map U32 U32
  | .flatLevel => storage.FlatMap level_ast.Univ U32
  | .flatDecl => storage.FlatMap U32 (alloc.sync.Arc env.Decl)
  | .flatName => storage.FlatMap (alloc.sync.Arc Str) U32
  | .flatU32 => storage.FlatMap U32 U32
  | .flatNameKey => storage.FlatMap env.NameKey U32
  | .flatNativeModule => storage.FlatMap U32 (alloc.sync.Arc Str)
  | .flatArtifact => storage.FlatMap U32 (alloc.sync.Arc parse.artifact.Installed)
  | .flatCopies => storage.FlatMap U32 (alloc.vec.Vec U32)

/-- `FlatMap` payloads on which a pure body calls `Arc::strong_count`. -/
inductive PureFlatMapKind where
  | flatLevel | flatDecl | flatName | flatU32 | flatNameKey | flatNativeModule | flatArtifact | flatCopies

abbrev PureFlatMapKind.Val : PureFlatMapKind → Type
  | .flatLevel => storage.FlatMap level_ast.Univ U32
  | .flatDecl => storage.FlatMap U32 (alloc.sync.Arc env.Decl)
  | .flatName => storage.FlatMap (alloc.sync.Arc Str) U32
  | .flatU32 => storage.FlatMap U32 U32
  | .flatNameKey => storage.FlatMap env.NameKey U32
  | .flatNativeModule => storage.FlatMap U32 (alloc.sync.Arc Str)
  | .flatArtifact => storage.FlatMap U32 (alloc.sync.Arc parse.artifact.Installed)
  | .flatCopies => storage.FlatMap U32 (alloc.vec.Vec U32)

/-- The three monomorphic closures passed to `parse::catch_worker`. -/
inductive CatchKind where
  | workerCursor | workerShared | recheck

/-- Outcome returned by one worker handle of the checker pool. -/
abbrev WorkOutcome :=
  core.result.Result Unit (Usize × KernelError) ×
    nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)

/-- A handle of the worker pool. -/
abbrev WorkHandle := parse.checkers.Handle WorkOutcome

abbrev CatchKind.Arg : CatchKind → Type
  | .workerCursor => parse.WorkerState parse.Cursor × parse.Progress × Unit
  | .workerShared => parse.WorkerState parse.Shared × parse.Progress × Unit
  | .recheck => parse.RecheckState × parse.Progress × Unit

abbrev CatchKind.OkVal : CatchKind → Type
  | .workerCursor => core.result.Result Unit (Usize × KernelError) × nbe.Store × alloc.vec.Vec (Usize × Usize)
  | .workerShared => core.result.Result Unit (Usize × KernelError) × nbe.Store × alloc.vec.Vec (Usize × Usize)
  | .recheck => Option (Usize × KernelError) × nbe.Store

/-- Extracted source function for each `catch_worker` closure. -/
def CatchKind.source : (k : CatchKind) → k.Arg → Result (k.OkVal × parse.Progress)
  | .workerCursor, (s, o, _) => parse.worker_run parse.Cursor.Insts.Leap_kernelParseRanges s o
  | .workerShared, (s, o, _) => parse.worker_run parse.Shared.Insts.Leap_kernelParseRanges s o
  | .recheck, (s, o, _) => parse.recheck_run s o

/-- The sites of the pure host: where a pure body stops and reads its reply from the cursor. -/
inductive PureSite where
  -- Memory
  | vecCapacity (k : PureVecKind)
  | mapCapacity (k : PureMapKind)
  | storeSize
  -- Draw
  | nextCheckpoint
  -- Pool
  | checkersRun
  | handleWait
  | claimRange
  | claimQueueNew
  -- Unwinding
  | catchWorker (k : CatchKind)
  -- Files
  | stagedCreate
  | bufNew
  | bufWriteAll
  | bufStreamPosition
  | bufSeek
  | bufFlush
  | bufIntoInner
  | fileSyncAll
  | fsRename
  /-- `Staged::discard`'s `fs::remove_file`. -/
  | fsRemoveFile
  /-- `STAGING_LOCK` mutex operations in `snapshot::write_bootstrap`. -/
  | stagingLockNew
  | stagingLock
  | stagingUnlock
  -- Mapped image
  | mappedAligned
  -- Reference counting
  | arcGetMut (k : PureArcKind)
  | arcStrongCount (k : PureFlatMapKind)
  | arcPtrEqImage
  | idleMutexNew
  -- Page cache
  | pagesNew (k : PageRecordKind)
  | pagesGet (k : PageRecordKind)
  | pagesTrim (k : PageRecordKind)
  | pagesShare (k : PageRecordKind)
  | pagesRenewed (k : PageRecordKind)
  | pagesBytes (k : PageRecordKind)
  | pagesIsShared (k : PageRecordKind)
  -- Limits and cancellation
  | limitsDeclaring
  | cancelNever
  | cancelPoll

def PureSite.Arg : PureSite → Type
  | .vecCapacity k => alloc.vec.Vec k.Elem
  | .mapCapacity k => std.collections.hash.map.HashMap k.Key k.Val rustc_hash.FxBuildHasher alloc.alloc.Global
  | .storeSize => nbe.Store
  | .nextCheckpoint => core.sync.atomic.Atomic U64 (core.sync.atomic.private.Align8 U64)
  | .checkersRun => parse.checkers.Checkers × parse.Work
  | .handleWait => WorkHandle
  | .claimRange => Slice (std.sync.poison.mutex.Mutex (Usize × Usize)) × Usize
  | .claimQueueNew => Usize × Usize
  | .catchWorker k => k.Arg
  | .stagedCreate => std.path.Path
  | .bufNew => Usize × std.fs.File
  | .bufWriteAll => alloc.io.buffered.bufwriter.BufWriter std.fs.File × Slice U8
  | .bufStreamPosition => alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufSeek => alloc.io.buffered.bufwriter.BufWriter std.fs.File × core.io.seek.SeekFrom
  | .bufFlush => alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufIntoInner => alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .fileSyncAll => std.fs.File
  | .fsRename => std.path.PathBuf × std.path.Path
  | .fsRemoveFile => std.path.PathBuf
  | .stagingLockNew => Unit
  | .stagingLock => std.sync.poison.mutex.Mutex Unit
  | .stagingUnlock => std.sync.poison.mutex.MutexGuard Unit
  | .mappedAligned => Slice U8
  | .arcGetMut k => alloc.sync.Arc k.Val
  | .arcStrongCount k => alloc.sync.Arc k.Val
  | .arcPtrEqImage => alloc.sync.Arc flat.Image × alloc.sync.Arc flat.Image
  | .idleMutexNew => alloc.vec.Vec parse.checkers.Thread
  | .pagesNew _ => alloc.sync.Arc flat.Image × Usize
  | .pagesGet k => storage.page_cache.Pages k.Elem × Usize
  | .pagesTrim k => storage.page_cache.Pages k.Elem × Usize
  | .pagesShare k => storage.page_cache.Pages k.Elem
  | .pagesRenewed k => storage.page_cache.Pages k.Elem
  | .pagesBytes k => storage.page_cache.Pages k.Elem
  | .pagesIsShared k => storage.page_cache.Pages k.Elem
  | .limitsDeclaring => Unit
  | .cancelNever => Unit
  | .cancelPoll => limits.CancelToken

def PureSite.Reply : PureSite → Type
  | .vecCapacity _ => Usize
  | .mapCapacity _ => Usize
  | .storeSize => Usize
  | .nextCheckpoint => Option U64
  | .checkersRun => core.result.Result WorkHandle core.io.error.Error
  | .handleWait => core.result.Result WorkOutcome std.sync.mpsc.RecvError
  | .claimRange => Option (Usize × Usize)
  | .claimQueueNew => std.sync.poison.mutex.Mutex (Usize × Usize)
  | .catchWorker k => core.result.Result k.OkVal Unit × parse.Progress
  | .stagedCreate => core.result.Result (snapshot.Staged × std.fs.File) core.io.error.Error
  | .bufNew => alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufWriteAll => core.result.Result Unit core.io.error.Error × alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufStreamPosition => core.result.Result U64 core.io.error.Error × alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufSeek => core.result.Result U64 core.io.error.Error × alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufFlush => core.result.Result Unit core.io.error.Error × alloc.io.buffered.bufwriter.BufWriter std.fs.File
  | .bufIntoInner => core.result.Result std.fs.File (alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
  | .fileSyncAll => core.result.Result Unit core.io.error.Error
  | .fsRename => core.result.Result Unit core.io.error.Error
  | .fsRemoveFile => core.result.Result Unit core.io.error.Error
  | .stagingLockNew => std.sync.poison.mutex.Mutex Unit
  | .stagingLock => core.result.Result (std.sync.poison.mutex.MutexGuard Unit) (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit))
  | .stagingUnlock => Unit
  | .mappedAligned => Bool
  | .arcGetMut k => Option k.Val × (Option k.Val → alloc.sync.Arc k.Val)
  | .arcStrongCount _ => Usize
  | .arcPtrEqImage => Bool
  | .idleMutexNew => std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread)
  | .pagesNew k => storage.page_cache.Pages k.Elem
  | .pagesGet k => k.Elem
  | .pagesTrim k => storage.page_cache.Pages k.Elem
  | .pagesShare k => storage.page_cache.Pages k.Elem
  | .pagesRenewed k => storage.page_cache.Pages k.Elem
  | .pagesBytes _ => Usize
  | .pagesIsShared _ => Bool
  | .limitsDeclaring => limits.Limits
  | .cancelNever => limits.CancelToken
  | .cancelPoll => Bool × limits.CancelToken

/-- The site signature of the simple host. -/
abbrev pureSignature : Signature := ⟨PureSite, PureSite.Arg, PureSite.Reply⟩

/-- The source call corresponding to each pure site (transparent extracted callee or `FunsExternal` stand-in),
used by `Recovers pureSourceCall` to tie every pure core to `Kernel.Funs`. -/
def pureSourceCall : (k : PureSite) → PureSite.Arg k → Result (PureSite.Reply k)
  | .vecCapacity _, v => alloc.vec.Vec.capacity alloc.alloc.Global v
  | .mapCapacity _, m => std.collections.hash.map.HashMap.capacity m
  | .storeSize, s => nbe.Store.size s
  | .nextCheckpoint, a => parse.transaction.next_checkpoint a
  | .checkersRun, (c, w) => parse.checkers.Checkers.run c w
  | .handleWait, h => parse.checkers.Handle.wait h
  | .claimRange, (qs, id) => parse.claim_range qs id
  | .claimQueueNew, v => std.sync.poison.mutex.Mutex.new v
  | .catchWorker .workerCursor, (s, o, f) =>
      parse.catch_worker (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize parse.Cursor.Insts.Leap_kernelParseRanges) s o f
  | .catchWorker .workerShared, (s, o, f) =>
      parse.catch_worker (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize parse.Shared.Insts.Leap_kernelParseRanges) s o f
  | .catchWorker .recheck, (s, o, f) =>
      parse.catch_worker parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore s o f
  | .stagedCreate, p => snapshot.Staged.create p
  | .bufNew, (n, f) => alloc.io.buffered.bufwriter.BufWriter.with_capacity std.fs.File.Insts.CoreIoWriteWrite n f
  | .bufWriteAll, (w, bs) => alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write_all std.fs.File.Insts.CoreIoWriteWrite w bs
  | .bufStreamPosition, w => alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.stream_position std.fs.File.Insts.CoreIoWriteWrite std.fs.File.Insts.CoreIoSeekSeek w
  | .bufSeek, (w, s) => alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.seek std.fs.File.Insts.CoreIoWriteWrite std.fs.File.Insts.CoreIoSeekSeek w s
  | .bufFlush, w => alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.flush std.fs.File.Insts.CoreIoWriteWrite w
  | .bufIntoInner, w => alloc.io.buffered.bufwriter.BufWriter.into_inner std.fs.File.Insts.CoreIoWriteWrite w
  | .fileSyncAll, f => std.fs.File.sync_all f
  | .fsRename, (a, b) => std.fs.rename (Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath) (Shared0T.Insts.CoreConvertAsRef std.path.Path.Insts.CoreConvertAsRefPath) a b
  | .fsRemoveFile, p => std.fs.remove_file (Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath) p
  | .stagingLockNew, () => std.sync.poison.mutex.Mutex.new ()
  | .stagingLock, m => std.sync.poison.mutex.Mutex.lock m
  | .stagingUnlock, g => storage.page_cache.unlock g
  | .mappedAligned, s => flat.mapped.aligned s
  | .arcGetMut _, a => alloc.sync.Arc.get_mut alloc.alloc.Global a
  | .arcStrongCount _, a => alloc.sync.Arc.strong_count alloc.alloc.Global a
  | .arcPtrEqImage, (a, b) => alloc.sync.Arc.ptr_eq alloc.alloc.Global a b
  | .idleMutexNew, v => std.sync.poison.mutex.Mutex.new v
  | .pagesNew k, (img, len) => storage.page_cache.Pages.new k.record img len
  | .pagesGet k, (p, i) => storage.page_cache.Pages.get k.record p i
  | .pagesTrim _, (p, lim) => storage.page_cache.Pages.trim p lim
  | .pagesShare _, p => storage.page_cache.Pages.share p
  | .pagesRenewed _, p => storage.page_cache.Pages.renewed p
  | .pagesBytes _, p => storage.page_cache.Pages.bytes p
  | .pagesIsShared _, p => storage.page_cache.Pages.is_shared p
  | .limitsDeclaring, () => limits.Limits.declaring
  | .cancelNever, () => limits.CancelToken.never
  | .cancelPoll, t => limits.CancelToken.poll t

/-! ### Simple host reply state and rules (`ReplyOK`, `SimpleReplies`) -/

/-- The temporary file a call writes: its bytes and the writer's position. -/
structure Sink where
  bytes : List U8
  pos : Nat

/-- Write `bs` at the position, zero-filling up to it if `pos > bytes.length`, and advance past them. An empty
write changes nothing. -/
def Sink.write (s : Sink) : List U8 → Sink
  | [] => s
  | bs =>
      let padded := s.bytes ++ List.replicate (s.pos - s.bytes.length) 0#u8
      ⟨padded.take s.pos ++ bs ++ padded.drop (s.pos + bs.length), s.pos + bs.length⟩

/-- Where a seek moves the position, when the target is not before byte 0. -/
def Sink.seek (s : Sink) : core.io.seek.SeekFrom → Option Nat
  | .Start n => some n.val
  | .End d => if 0 ≤ (s.bytes.length : Int) + d.val then some ((s.bytes.length : Int) + d.val).toNat else none
  | .Current d => if 0 ≤ (s.pos : Int) + d.val then some ((s.pos : Int) + d.val).toNat else none

/-- Checkpoint identities drawn so far in the process, each paired with the input it was drawn for. -/
abbrev Draws := List (InputId × U64)

/-- What the simple host tracks along one call's reply cursor. -/
structure ReplyState where
  draws : Draws
  handles : List (WorkHandle × parse.Work)
  staged : Option Sink
  published : Option (List U8)

/-- A drawn identity is nonzero, distinct from every identity drawn in the process, and strictly above every
identity drawn before for the same input; `next_checkpoint` returns the counter's successor, so it is nonzero. -/
def FreshDraw (draws : Draws) (owner : InputId) (o : U64) : Prop :=
  0 < o.val ∧ (∀ p ∈ draws, p.2 ≠ o) ∧ ∀ p ∈ draws, p.1 = owner → p.2 < o

/-- A file operation that succeeds needs the temporary file; one that fails leaves `staged` arbitrary and
`published` unchanged. -/
def FileStep (σ σ' : ReplyState) (ok : Bool) (step : Sink → Option Sink) : Prop :=
  σ'.draws = σ.draws ∧ σ'.handles = σ.handles ∧ σ'.published = σ.published ∧
    (ok = true → ∃ s s', σ.staged = some s ∧ step s = some s' ∧ σ'.staged = some s')

/-- Two page caches over the same image and length, the second laid out as `Cache::new` lays it out whenever the
first is. -/
def SamePages {T : Type} (p p' : storage.page_cache.Pages T) : Prop :=
  p'.cache.image = p.cache.image ∧ p'.cache.len = p.cache.len ∧
    (∀ L, Leap.Host.CacheLayoutOK L p.cache → Leap.Host.CacheLayoutOK L p'.cache)

/-- The pure cores that `ReplyOK` runs recursively: `Work.run`, the three `catch_worker` closures, and
`Pages::decode_uncached`. A pure core is an extracted body with each call at a `PureSite` replaced by a read of its
reply from the cursor; `Recovers pureSourceCall` holds of it, but on its own does not determine it. -/
structure PureClosures where
  workRun : parse.Work → Core pureSignature (WorkOutcome × Bool)
  workRun_recovers : ∀ w, Recovers pureSourceCall (parse.Work.run w) (workRun w)
  catchRun : (k : CatchKind) → k.Arg → Core pureSignature (k.OkVal × parse.Progress)
  catchRun_recovers : ∀ k a, Recovers pureSourceCall (k.source a) (catchRun k a)
  decodeUncached : (k : PageRecordKind) → storage.page_cache.Pages k.Elem → Usize → Core pureSignature k.Elem
  decodeUncached_recovers : ∀ k p i,
    Recovers pureSourceCall (storage.page_cache.Pages.decode_uncached k.record p i) (decodeUncached k p i)

mutual

/-- The rule of one site reply: `r` obeys its site's rule in `σ`, moving to `σ'`.
`owner` is the public input targeted by the call. -/
inductive ReplyOK (closures : PureClosures)
    (owner : Option InputId) : ReplyState → ReplyAt pureSignature → ReplyState → Prop
  -- 1. Memory
  | vecCapacity {σ k a r t} : a.val.length ≤ r.val →
      ReplyOK closures owner σ ⟨.vecCapacity k, a, r, t⟩ σ
  | mapCapacity {σ k a r t} : a.contents.entries.length ≤ r.val →
      ReplyOK closures owner σ ⟨.mapCapacity k, a, r, t⟩ σ
  | storeSize {σ a r t} :
      ReplyOK closures owner σ ⟨.storeSize, a, r, t⟩ σ
  -- 2. Draw
  | drawNone {σ a t} :
      ReplyOK closures owner σ ⟨.nextCheckpoint, a, none, t⟩ σ
  | drawSome {σ a o t i} : owner = some i → FreshDraw σ.draws i o →
      ReplyOK closures owner σ ⟨.nextCheckpoint, a, some o, t⟩
        { σ with draws := (i, o) :: σ.draws }
  -- 3. Pool (no coverage rule: the kernel checks coverage itself in `settle_batch`)
  | runErr {σ a e t} :
      ReplyOK closures owner σ ⟨.checkersRun, a, .Err e, t⟩ σ
  | runOk {σ a h t} : (∀ p ∈ σ.handles, p.1 ≠ h) →
      ReplyOK closures owner σ ⟨.checkersRun, a, .Ok h, t⟩
        { σ with handles := (h, a.2) :: σ.handles }
  | waitLost {σ h work rest e t} : σ.handles.Perm ((h, work) :: rest) →
      ReplyOK closures owner σ ⟨.handleWait, h, .Err e, t⟩ { σ with handles := rest }
  | waitOk {σ h work rest res b q σw t} : σ.handles.Perm ((h, work) :: rest) →
      SimpleReplies closures owner ⟨σ.draws, [], none, none⟩ q σw →
      closures.workRun work q = .ok ((res, b), []) →
      ReplyOK closures owner σ ⟨.handleWait, h, .Ok res, t⟩
        { σ with draws := σw.draws, handles := rest }
  | claimRange {σ a r t} :
      ReplyOK closures owner σ ⟨.claimRange, a, r, t⟩ σ
  | claimQueueNew {σ a r t} :
      ReplyOK closures owner σ ⟨.claimQueueNew, a, r, t⟩ σ
  -- 4. Unwinding (`σ` unchanged on `Err`: the three closures reach no draw, pool or file site)
  | catchOk {σ k a res out' q σ' t} :
      SimpleReplies closures owner σ q σ' →
      closures.catchRun k a q = .ok ((res, out'), []) →
      ReplyOK closures owner σ ⟨.catchWorker k, a, (.Ok res, out'), t⟩ σ'
  | catchErr {σ k a out' t} :
      ReplyOK closures owner σ ⟨.catchWorker k, a, (.Err (), out'), t⟩ σ
  -- 5. Files
  | stagedCreateOk {σ a x t} :
      ReplyOK closures owner σ ⟨.stagedCreate, a, .Ok x, t⟩
        { σ with staged := some ⟨[], 0⟩ }
  | stagedCreateErr {σ σ' a e t} :
      FileStep σ σ' false (fun _ => none) →
      ReplyOK closures owner σ ⟨.stagedCreate, a, .Err e, t⟩ σ'
  | bufNew {σ a r t} :
      ReplyOK closures owner σ ⟨.bufNew, a, r, t⟩ σ
  | bufWriteAll {σ σ' a res w t} :
      FileStep σ σ' (res matches .Ok _) (fun s => some (s.write a.2.val)) →
      ReplyOK closures owner σ ⟨.bufWriteAll, a, (res, w), t⟩ σ'
  | bufStreamPosition {σ σ' a res w t} :
      FileStep σ σ' (res matches .Ok _)
        (fun s => match res with
          | .Ok m => if m.val = s.pos then some s else none
          | .Err _ => none) →
      ReplyOK closures owner σ ⟨.bufStreamPosition, a, (res, w), t⟩ σ'
  | bufSeek {σ σ' a res w t} :
      FileStep σ σ' (res matches .Ok _)
        (fun s => match s.seek a.2, res with
          | some n, .Ok m => if m.val = n then some { s with pos := n } else none
          | _, _ => none) →
      ReplyOK closures owner σ ⟨.bufSeek, a, (res, w), t⟩ σ'
  | bufFlush {σ σ' a res w t} :
      FileStep σ σ' (res matches .Ok _) some →
      ReplyOK closures owner σ ⟨.bufFlush, a, (res, w), t⟩ σ'
  | bufIntoInner {σ σ' a r t} :
      FileStep σ σ' (r matches .Ok _) some →
      ReplyOK closures owner σ ⟨.bufIntoInner, a, r, t⟩ σ'
  | fileSyncAll {σ σ' a r t} :
      FileStep σ σ' (r matches .Ok _) some →
      ReplyOK closures owner σ ⟨.fileSyncAll, a, r, t⟩ σ'
  | renameOk {σ a s t} : σ.staged = some s →
      ReplyOK closures owner σ ⟨.fsRename, a, .Ok (), t⟩
        { σ with staged := none, published := some s.bytes }
  | renameErr {σ σ' a e t} :
      FileStep σ σ' false (fun _ => none) →
      ReplyOK closures owner σ ⟨.fsRename, a, .Err e, t⟩ σ'
  | removeFileOk {σ a t} :
      ReplyOK closures owner σ ⟨.fsRemoveFile, a, .Ok (), t⟩
        { σ with staged := none }
  | removeFileErr {σ σ' a e t} :
      FileStep σ σ' false (fun _ => none) →
      ReplyOK closures owner σ ⟨.fsRemoveFile, a, .Err e, t⟩ σ'
  | stagingLockNew {σ a r t} :
      ReplyOK closures owner σ ⟨.stagingLockNew, a, r, t⟩ σ
  | stagingLock {σ a r t} :
      ReplyOK closures owner σ ⟨.stagingLock, a, r, t⟩ σ
  | stagingUnlock {σ a r t} :
      ReplyOK closures owner σ ⟨.stagingUnlock, a, r, t⟩ σ
  -- 6. Mapped image (`aligned` observes an address, so any answer)
  | mappedAligned {σ a r t} :
      ReplyOK closures owner σ ⟨.mappedAligned, a, r, t⟩ σ
  -- 7. Reference counting
  | arcGetMut {σ k a r t} :
      (∀ x, r.1 = some x → x = a ∧ ∀ y, r.2 (some y) = y) →
      (r.1 = none → r.2 none = a) →
      ReplyOK closures owner σ ⟨.arcGetMut k, a, r, t⟩ σ
  | arcStrongCount {σ k a r t} :
      ReplyOK closures owner σ ⟨.arcStrongCount k, a, r, t⟩ σ
  | arcPtrEqImage {σ a r t} :
      ReplyOK closures owner σ ⟨.arcPtrEqImage, a, r, t⟩ σ
  /-- Coarse mutex read for idle-list creation; the named `Checkers.Own` wrapper is derived from
  the lowered `parse.checkers.pool` body, and positive cell freshness holds on the fresh-allocation
  alternative of `SiteEffect`. -/
  | idleMutexNew {σ a r t} :
      ReplyOK closures owner σ ⟨.idleMutexNew, a, r, t⟩ σ
  -- 8. Page cache
  | pagesNew {σ k a r t} : r.cache.image = a.1 ∧ r.cache.len = a.2 ∧ Leap.Host.CacheLayoutOK k.pageLen r.cache →
      ReplyOK closures owner σ ⟨.pagesNew k, a, r, t⟩ σ
  | pagesGet {σ k a r q σ' t} :
      SimpleReplies closures owner ⟨σ.draws, [], none, none⟩ q σ' →
      closures.decodeUncached k a.1 a.2 q = .ok (r, []) →
      ReplyOK closures owner σ ⟨.pagesGet k, a, r, t⟩ σ
  | pagesTrim {σ k a r t} : SamePages a.1 r →
      ReplyOK closures owner σ ⟨.pagesTrim k, a, r, t⟩ σ
  | pagesShare {σ k a r t} : SamePages a r →
      ReplyOK closures owner σ ⟨.pagesShare k, a, r, t⟩ σ
  | pagesRenewed {σ k a r t} : SamePages a r →
      ReplyOK closures owner σ ⟨.pagesRenewed k, a, r, t⟩ σ
  | pagesBytes {σ k a r t} :
      ReplyOK closures owner σ ⟨.pagesBytes k, a, r, t⟩ σ
  | pagesIsShared {σ k a r t} :
      ReplyOK closures owner σ ⟨.pagesIsShared k, a, r, t⟩ σ
  -- 9. Limits and cancellation
  | limitsDeclaring {σ a r t} :
      ReplyOK closures owner σ ⟨.limitsDeclaring, a, r, t⟩ σ
  | cancelNever {σ a r t} :
      ReplyOK closures owner σ ⟨.cancelNever, a, r, t⟩ σ
  | cancelPoll {σ a r t} :
      ReplyOK closures owner σ ⟨.cancelPoll, a, r, t⟩ σ

/-- A call's reply cursor obeys the simple host's rules: each reply obeys its rule in the state left by the
earlier replies. -/
inductive SimpleReplies (closures : PureClosures)
    (owner : Option InputId) : ReplyState → Cursor pureSignature → ReplyState → Prop
  | nil {σ} : SimpleReplies closures owner σ [] σ
  | cons {σ σ' σ'' r q} :
      ReplyOK closures owner σ r σ' →
      SimpleReplies closures owner σ' q σ'' →
      SimpleReplies closures owner σ (r :: q) σ''

end

/-! ### Single-process simple host (`SimpleStep`, `SimpleHost.RunsOf`) -/

/-- Encode a Lean `String` as an Aeneas UTF-8 `Str` slice. -/
def utf8Slice (s : String) (h : s.toUTF8.size ≤ Usize.max) : Str :=
  Slice.from
    (s.toUTF8.data.toList.map fun b => UScalar.ofNatCore b.toNat b.toBitVec.isLt)
    (by rw [List.length_map, Array.length_toList]; exact h)

/-- Convert a `List U32` into an Aeneas `Vec U32`. -/
def u32Vec (xs : List U32) (h : xs.length ≤ Usize.max) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from xs h

/-- Live public handles of a single session process on the simple host. -/
structure SimpleState where
  inputs : InputId → Option parse.Input
  nextInputId : InputId
  tokens : TokenId → Option parse.transaction.Checkpoint
  nextTokenEvent : Nat

def SimpleState.empty : SimpleState where
  inputs := fun _ => none
  nextInputId := 0
  tokens := fun _ => none
  nextTokenEvent := 0

/-- Between consecutive calls, the caller may drop any subset of its live inputs and checkpoint tokens. -/
def SimpleState.AfterDrops (st pre : SimpleState) : Prop :=
  pre.nextInputId = st.nextInputId ∧
  pre.nextTokenEvent = st.nextTokenEvent ∧
  (∀ i inp, pre.inputs i = some inp → st.inputs i = some inp) ∧
  (∀ t cp, pre.tokens t = some cp → st.tokens t = some cp)

def SimpleState.updateInput (st : SimpleState) (iid : InputId) (inp : parse.Input) : SimpleState :=
  { st with inputs := fun j => if j = iid then some inp else st.inputs j }

def SimpleState.allocInput (st : SimpleState) (inp : parse.Input) : SimpleState :=
  { st with
    inputs := fun j => if j = st.nextInputId then some inp else st.inputs j
    nextInputId := st.nextInputId + 1 }

def SimpleState.allocToken (st : SimpleState) (cp : parse.transaction.Checkpoint) : SimpleState :=
  { st with
    tokens := fun t => if t = (st.nextTokenEvent, 0) then some cp else st.tokens t
    nextTokenEvent := st.nextTokenEvent + 1 }

def SimpleState.dropToken (st : SimpleState) (tid : TokenId) : SimpleState :=
  { st with tokens := fun t => if t = tid then none else st.tokens t }

/-- Resolved entry arguments for each session `Call`. -/
def SimpleArgs : Call → Type
  | .newInput _ => Unit
  | .mkStrName _ _ s => Subtype (fun _ : parse.Input => s.toUTF8.size ≤ Usize.max)
  | .whnfUnder _ ps _ _ | .inferUnder _ ps _ _ | .defEqUnder _ ps _ _ _ =>
      Subtype (fun _ : parse.Input => ps.length ≤ Usize.max)
  | .commitCheckpoint .. | .rollbackCheckpoint .. => parse.Input × parse.transaction.Checkpoint
  | .mkNumName .. | .level .. | .node .. | .declare .. | .flush .. | .checkpoint ..
    | .inspect .. | .viewOp .. | .releaseCheckingMemory .. | .takeRelease .. => parse.Input

/-- Writeback produced by a session `Call` alongside its public return value. -/
def SimpleWriteback (c : Call) (_args : SimpleArgs c) (_ret : CallReturn c) : Type :=
  match c with
  | .inspect .. => Unit
  | .checkpoint .. => parse.Input × core.result.Result parse.transaction.Checkpoint KernelError
  | .newInput .. | .mkStrName .. | .mkNumName .. | .level .. | .node .. | .declare ..
    | .flush .. | .commitCheckpoint .. | .rollbackCheckpoint .. | .whnfUnder .. | .inferUnder ..
    | .defEqUnder .. | .viewOp .. | .releaseCheckingMemory .. | .takeRelease .. => parse.Input

/-- Raw output type of the extracted kernel entry function for each session `Call`. -/
def SimpleOutput : Call → Type
  | .newInput _ => parse.Input
  | .inspect _ op => op.Ret
  | .checkpoint _ => core.result.Result parse.transaction.Checkpoint KernelError × parse.Input
  | c => CallReturn c × parse.Input

def simplePack : (c : Call) → (args : SimpleArgs c) → (ret : CallReturn c) →
    SimpleWriteback c args ret → SimpleOutput c
  | .newInput _, _, _, inp' => inp'
  | .inspect .., _, ret, _ => ret
  | .checkpoint _, _, _, (inp', raw) => (raw, inp')
  | .mkStrName .., _, ret, inp' | .mkNumName .., _, ret, inp' | .level .., _, ret, inp'
  | .node .., _, ret, inp' | .declare .., _, ret, inp' | .flush .., _, ret, inp'
  | .commitCheckpoint .., _, ret, inp' | .rollbackCheckpoint .., _, ret, inp'
  | .whnfUnder .., _, ret, inp' | .inferUnder .., _, ret, inp' | .defEqUnder .., _, ret, inp'
  | .viewOp .., _, ret, inp' | .releaseCheckingMemory .., _, ret, inp' | .takeRelease .., _, ret, inp' =>
      (ret, inp')

/-- The extracted `Kernel.Funs` entry function for each session `Call`. -/
def sessionSourceCall : (c : Call) → SimpleArgs c → Result (SimpleOutput c)
  | .newInput threads, () => parse.Input.new threads
  | .mkStrName _ pfx s, ⟨inp, h⟩ => parse.Input.str_name inp pfx (utf8Slice s h)
  | .mkNumName _ pfx k, inp => parse.Input.num_name inp pfx k
  | .level _ u, inp => parse.Input.level inp u
  | .node _ e, inp => parse.Input.node inp e
  | .declare _ d, inp => declaration.Input.declare inp d
  | .flush _, inp => parse.Input.flush inp
  | .checkpoint _, inp => parse.transaction.Input.checkpoint inp
  | .commitCheckpoint _ _, (inp, cp) => parse.transaction.Input.commit_checkpoint inp cp
  | .rollbackCheckpoint _ _, (inp, cp) => parse.transaction.Input.rollback inp cp
  | .whnfUnder _ ps e n, ⟨inp, h⟩ => parse.query.Input.whnf_under inp (u32Vec ps h) e n
  | .inferUnder _ ps e n, ⟨inp, h⟩ => parse.query.Input.infer_under inp (u32Vec ps h) e n
  | .defEqUnder _ ps a b n, ⟨inp, h⟩ => parse.query.Input.is_def_eq_under inp (u32Vec ps h) a b n
  | .inspect _ (.getDecl n), inp => parse.Input.get_decl inp n
  | .inspect _ (.nameKey n), inp => parse.Input.name_key inp n
  | .inspect _ (.nameText n), inp => parse.Input.name_text inp n
  | .inspect _ .nameCount, inp => parse.Input.name_count inp
  | .inspect _ (.getLevel l), inp => parse.Input.get_level inp l
  | .inspect _ (.getNode e), inp => parse.Input.get_node inp e
  | .inspect _ .termCounts, inp => parse.Input.term_counts inp
  | .inspect _ (.visibleConstant n), inp => parse.views.Input.visible_constant inp n
  | .inspect _ (.declared n), inp => parse.views.Input.declared inp n
  | .inspect _ (.repeated n), inp => parse.views.Input.repeated inp n
  | .inspect _ .viewGeneration, inp => parse.views.Input.view_generation inp
  | .viewOp _ (.declarationName n), inp => parse.views.Input.declaration_name inp n
  | .viewOp _ (.displayName n), inp => parse.views.Input.display_name inp n
  | .releaseCheckingMemory _, inp => parse.Input.release_checking_memory inp
  | .takeRelease _, inp => parse.Input.take_large_checking_release inp

/-- Resolve a session call's handles in `st`. -/
def simpleArgsAt (st : SimpleState) : (c : Call) → Option (SimpleArgs c)
  | .newInput _ => some ()
  | .mkStrName i _ s => do
      let inp ← st.inputs i
      if h : s.toUTF8.size ≤ Usize.max then some ⟨inp, h⟩ else none
  | .whnfUnder i ps _ _ | .inferUnder i ps _ _ | .defEqUnder i ps _ _ _ => do
      let inp ← st.inputs i
      if h : ps.length ≤ Usize.max then some ⟨inp, h⟩ else none
  | .commitCheckpoint i t | .rollbackCheckpoint i t => do
      let inp ← st.inputs i
      let cp ← st.tokens t
      some (inp, cp)
  | .mkNumName i .. | .level i .. | .node i .. | .declare i .. | .flush i
  | .checkpoint i | .inspect i .. | .viewOp i .. | .releaseCheckingMemory i | .takeRelease i =>
      st.inputs i

/-- Update `st` after a session call returns `ret` with writeback `out`.
There is no owner-stack test: the kernel checks ownership itself. -/
def simpleLeaveState (st : SimpleState) : (c : Call) → (args : SimpleArgs c) →
    (ret : CallReturn c) → SimpleWriteback c args ret → Option SimpleState := by
  classical
  exact fun c args ret out => match c, args, ret, out with
  | .newInput _, _, retId, inp' =>
      if retId = st.nextInputId then some (st.allocInput inp') else none
  | .inspect .., _, _, () => some st
  | .checkpoint iid, _, ret, (inp', raw) =>
      match raw, ret with
      | .Ok cp, .Ok tid =>
          if tid = (st.nextTokenEvent, 0) then some ((st.updateInput iid inp').allocToken cp) else none
      | .Err e₁, .Err e₂ =>
          if e₁ = e₂ then some (st.updateInput iid inp') else none
      | _, _ => none
  | .rollbackCheckpoint iid tid, _, _, inp' =>
      some ((st.updateInput iid inp').dropToken tid)
  | .mkStrName iid .., _, _, inp' | .mkNumName iid .., _, _, inp' | .level iid .., _, _, inp'
  | .node iid .., _, _, inp' | .declare iid .., _, _, inp' | .flush iid, _, _, inp'
  | .commitCheckpoint iid _, _, _, inp' | .whnfUnder iid .., _, _, inp' | .inferUnder iid .., _, _, inp'
  | .defEqUnder iid .., _, _, inp' | .viewOp iid .., _, _, inp' | .releaseCheckingMemory iid, _, _, inp'
  | .takeRelease iid, _, _, inp' =>
      some (st.updateInput iid inp')

/-- The pure program of the single-process session interface: the pure core of each call's entry function and the
recursively run cores. `SimpleHost.Runs` is stated for the generated program. -/
structure PureSessionProgram where
  closures : PureClosures
  entry : (c : Call) → SimpleArgs c → Core pureSignature (SimpleOutput c)
  entry_recovers : ∀ c args, Recovers pureSourceCall (sessionSourceCall c args) (entry c args)

/-- A public call step on the simple host: the call's handles resolve in `pre`, its pure entry body runs on
`q` to `(ret, out)`, `q` obeys `SimpleReplies` from `draws` to `draws'` (with empty start/end pool handles),
and `post` is the leave state. -/
inductive SimpleStep (prog : PureSessionProgram)
    (draws : Draws) (pre : SimpleState) (ev : Event) (post : SimpleState) (draws' : Draws) : Prop
  | intro (args : SimpleArgs ev.call) (q : Cursor pureSignature) (out : SimpleWriteback ev.call args ev.ret)
      (staged' : Option Sink) :
      simpleArgsAt pre ev.call = some args →
      prog.entry ev.call args q = .ok (simplePack ev.call args ev.ret out, []) →
      SimpleReplies prog.closures (Call.targetInput ev.call) ⟨draws, [], none, none⟩ q
        ⟨draws', [], staged', none⟩ →
      simpleLeaveState pre ev.call args ev.ret out = some post →
      SimpleStep prog draws pre ev post draws'

/-- A finite sequence of simple-host steps from `(st, draws)` along `tr`, allowing caller handle drops
between consecutive calls. -/
inductive SimpleSteps (prog : PureSessionProgram) :
    SimpleState → Draws → Transcript → Prop
  | nil {st draws} : SimpleSteps prog st draws []
  | cons {st pre post draws draws' ev rest} :
      SimpleState.AfterDrops st pre →
      SimpleStep prog draws pre ev post draws' →
      SimpleSteps prog post draws' rest →
      SimpleSteps prog st draws (ev :: rest)

/-- A single-process transcript produced by `prog` on the simple host, starting from an empty process state. -/
def SimpleHost.RunsOf (prog : PureSessionProgram) (tr : Transcript) : Prop :=
  SimpleSteps prog SimpleState.empty [] tr

end Leap.Statement
