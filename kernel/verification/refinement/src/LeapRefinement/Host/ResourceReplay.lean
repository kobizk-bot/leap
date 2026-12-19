module

public import LeapRefinement.Host.BodyPrefix
public import LeapRefinement.Host.FileRows
public import LeapRefinement.Host.Transfer.Exclusive
import LeapRefinement.Fixpoint

/-! Replay of the checkpoint, channel, lane, scope, flag, thread-start, `OnceLock`, `Mutex` and file components of a
common log. Every `Generated.Site` return carries an explicit contract (no wildcard arm). The synchronization edges
for a lock acquisition, a `Mutex::into_inner` and a channel receive come from the actual cell operation at that
position. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Leap.Host.Transfer (ArcReplyOK)

/-- The closures of the threads `spawn` started, by lane, until the thread enters it. -/
structure ThreadStarts where
  pending : Nat → Option ThreadStart

def ThreadStarts.empty : ThreadStarts := ⟨fun _ => none⟩

def ThreadStarts.set (w : ThreadStarts) (lane : Nat) (v : Option ThreadStart) : ThreadStarts :=
  ⟨fun l => if l = lane then v else w.pending l⟩

/-- Live cell for a `std::sync::OnceLock<T>`, tracking its value and any active exclusive
`get_mut` borrow. -/
structure OnceLockCell (p : Nat) (α : Type) where
  value : Option α
  borrow : Option (Activation p × Bool)

/-- Host cell table for `std::sync::OnceLock` instances. -/
structure OnceLockState (p : Nat) where
  nextId : Nat
  entries : (k : Generated.PageRecordKind) → (l : Generated.OnceLockLevel) →
    Nat → Option (OnceLockCell p (l.Value k))

def OnceLockState.empty {p : Nat} : OnceLockState p := ⟨0, fun _ _ _ => none⟩

noncomputable def OnceLockState.set {p : Nat} (s : OnceLockState p)
    (k : Generated.PageRecordKind) (l : Generated.OnceLockLevel) (id : Nat)
    (v : Option (OnceLockCell p (l.Value k))) : OnceLockState p := by
  classical
  exact
    { nextId := s.nextId
      entries := fun k' l' id' =>
        if hk : k' = k then
          if hl : l' = l then
            if id' = id then hk ▸ hl ▸ v else s.entries k' l' id'
          else s.entries k' l' id'
        else s.entries k' l' id' }

noncomputable def OnceLockState.alloc {p : Nat} (s : OnceLockState p)
    (k : Generated.PageRecordKind) (l : Generated.OnceLockLevel) : OnceLockState p :=
  { (s.set k l s.nextId (some ⟨none, none⟩)) with nextId := s.nextId + 1 }

/-- Host cell table for `std::sync::Mutex` instances, reusing `Leap.Host.Mutex`. -/
structure StdMutexState (p : Nat) where
  nextId : Nat
  entries : (m : Generated.MutexKind) → Nat → Option (Mutex p m.Value)

def StdMutexState.empty {p : Nat} : StdMutexState p := ⟨0, fun _ _ => none⟩

noncomputable def StdMutexState.set {p : Nat} (s : StdMutexState p)
    (m : Generated.MutexKind) (id : Nat)
    (v : Option (Mutex p m.Value)) : StdMutexState p := by
  classical
  exact
    { nextId := s.nextId
      entries := fun m' id' =>
        if hm : m' = m then
          if id' = id then hm ▸ v else s.entries m' id'
        else s.entries m' id' }

noncomputable def StdMutexState.alloc {p : Nat} (s : StdMutexState p)
    (m : Generated.MutexKind) (init : m.Value) : StdMutexState p :=
  { (s.set m s.nextId (some ⟨init, none, false, none⟩)) with nextId := s.nextId + 1 }

/-- Allocate a fresh positive idle-mutex cell (`id = max s.nextId 1 ≥ 1`), reserving cell `0`
for the process static `CHECKERS` even when a private pool is created first from
`StdMutexState.empty`. -/
noncomputable def StdMutexState.allocPrivateIdle {p : Nat} (s : StdMutexState p)
    (init : Generated.MutexKind.idle.Value) : StdMutexState p :=
  let id := max s.nextId 1
  { (s.set .idle id (some ⟨init, none, false, none⟩)) with nextId := id + 1 }

structure CellState (p : Nat) where
  heap : WorkerHeap p
  draws : DrawState p
  threads : ThreadStarts
  onceLocks : OnceLockState p
  stdMutexes : StdMutexState p
  files : FileState

/-- The cells at session start: no heap cell, draw, thread start, `OnceLock` or `Mutex` exists yet. -/
def CellState.empty (p : Nat) : CellState p :=
  ⟨Heap.empty, DrawState.initial p, ThreadStarts.empty, OnceLockState.empty, StdMutexState.empty,
    FileState.empty⟩

/-- Only the linearization and its matched return change the checkpoint component. -/
def DrawAt {A p} (s : DrawState p) (l : Label A p) (t : DrawState p) : Prop :=
  match l.drawEvent with
  | none => t = s
  | some e => DrawStep s e t

/-- The atomic action of a site return: an `AtomicBool::load` of a flag's cell reads that flag. -/
def siteAction {p} (r : ReplyAt Generated.signature) : AtomicAction p :=
  match r with
  | ⟨.atomicBoolLoad, arg, bit, _⟩ =>
      match Flag.ofCell arg.1.cell with
      | some flag => .read flag bit
      | none => .other
  | _ => .other

/-- A fixed label determines the visible atomic action at this position. -/
def Label.action {A p} (l : Label A p) : AtomicAction p :=
  match l.observation with
  | .flagWrite id bit => .write (.allocated id) bit
  | .poll flag _ bit => .read flag bit
  | .returnSite r => siteAction r
  | _ => .other

open Aeneas.Std Kernel in
/-- The cell an `AtomicBool::load` reads is a flag's, and an allocated flag's cell exists. -/
def CellState.FlagLive {p : Nat} (s : CellState p) : Option (Flag p) → Prop
  | some .never => True
  | some (.allocated id) => (s.heap.read ⟨.flag, id, .externalFlag⟩).isSome
  | none => False

open Aeneas.Std Kernel in
/-- `DECLARING.get()` on a lane: the one static key (`limits.DECLARING` is key 0), read as the lane's scoped limits.
The reply's cancellation token is the cell of the lane's flag. -/
def DeclaringReply {p : Nat} (tls : ThreadLocal p)
    (k : std.thread.local.LocalKey (core.cell.Cell limits.Limits)) (l : limits.Limits) : Prop :=
  k.key = 0 ∧ l.heartbeats = tls.limits.heartbeats ∧ l.max_rec_depth = tls.limits.depth ∧
    Flag.ofCell l.cancel.flag.cell = some tls.limits.cancel

open Aeneas.Std Kernel in
/-- The scoped fields of `DECLARING`'s initializer, `Limits { config, ..Limits::none() }`, are a lane's initial scoped
limits (`ThreadEvents.createLane_declaring`): heartbeats, depth and cancellation start as in `Limits::none()`, and the
process `Config` overlays the default `config`, which `DeclaringReply` leaves free. `ScopedLimits.withLimits` follows
`limits::with_limits`, which maps 0 heartbeats to `u64::MAX` and keeps `config`. -/
theorem limitsNone_declaringReply {p : Nat} {tls : ThreadLocal p} {l : limits.Limits}
    (hinit : tls.limits = ScopedLimits.initial p) (h : limits.Limits.none = .ok l) :
    DeclaringReply tls ⟨0⟩ l := by
  unfold limits.Limits.none limits.CancelToken.never limits.NEVER at h
  simp only [bind_ok] at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain rfl := Result.ok_injective h
  unfold DeclaringReply
  rw [hinit]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit, wildcard-free replay transition for every `Generated.Site` return. `draws` is checked separately by `DrawAt`. -/
def SiteEffect {p : Nat} (owner : Activation p) (tls : ThreadLocal p) (pos : Nat)
    (s : CellState p) (r : ReplyAt Generated.signature)
    (t : CellState p) (preds : List Nat) : Prop :=
  match r with
  | ⟨.localKeyGet, k, reply, _⟩ =>
      DeclaringReply tls k reply ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.atomicUpdate, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.atomicBoolLoad, arg, _, _⟩ =>
      -- The bit read is the atomic read `Label.action` records.
      s.FlagLive (Flag.ofCell arg.1.cell) ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.mappedAligned, _, _, _⟩
  | ⟨.arcStrongCount _, _, _, _⟩
  | ⟨.arcPtrEqImage, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.exclusive _, arg, reply, _⟩ =>
      ArcReplyOK arg reply ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.vecCapacity _, arg, reply, _⟩ =>
      arg.val.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.hintTailCapacity, arg, reply, _⟩ =>
      arg.contents.entries.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.cacheCapacity, arg, reply, _⟩ =>
      arg.contents.entries.length ≤ reply.val ∧ t = { s with draws := t.draws } ∧ preds = []
  | ⟨.storeSize, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.decodedBytes _, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.catchWorker_parse_worker_entry_0, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.catchWorker_parse_worker_entry_1, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.catchWorker_parse_Input_recheck_0, _, _, _⟩ =>
      t = { s with draws := t.draws } ∧ preds = []
  | ⟨.onceLockNew k lv, _, reply, _⟩ =>
      reply = ⟨s.onceLocks.nextId⟩ ∧
        t = { s with draws := t.draws, onceLocks := s.onceLocks.alloc k lv } ∧ preds = []
  | ⟨.onceLockGetOrInit k lv, arg, reply, _⟩ =>
      s.onceLocks.entries k lv arg.1.cell = some ⟨some reply, none⟩ ∧
        t = { s with draws := t.draws } ∧ preds = []
  | ⟨.onceLockGetMut k, arg, reply, _⟩ =>
      s.onceLocks.entries k .super arg.cell = some ⟨reply.1, none⟩ ∧
        reply.2 = (fun _ => arg) ∧
        t = { s with
          draws := t.draws
          onceLocks := s.onceLocks.set k .super arg.cell
            (some ⟨reply.1, some (owner, reply.1.isSome)⟩) } ∧
        preds = []
  | ⟨.onceLockGetMutBack k, arg, reply, _⟩ =>
      -- The write-back of the `get_mut` borrow this activation holds: the cell takes the written value and is
      -- released.
      reply = arg.1 arg.2 ∧
        (∃ held, s.onceLocks.entries k .super reply.cell = some ⟨held, some (owner, held.isSome)⟩) ∧
        t = { s with
          draws := t.draws
          onceLocks := s.onceLocks.set k .super reply.cell (some ⟨arg.2, none⟩) } ∧
        preds = []
  | ⟨.onceLockTake k, arg, reply, _⟩ =>
      s.onceLocks.entries k .page arg.cell = some ⟨reply.1, none⟩ ∧
        reply.2 = arg ∧
        t = { s with
          draws := t.draws
          onceLocks := s.onceLocks.set k .page arg.cell (some ⟨none, none⟩) } ∧
        preds = []
  | ⟨.mutexNew .idle, arg, reply, _⟩ =>
      -- Either the process static's idle cell (cell `0`, initialized once and preserving existing contents)
      -- or a fresh unlocked allocation (positive cell `max nextId 1`, leaving cell `0` and all other cells unchanged).
      ((reply = ⟨0, arg⟩ ∧
        t = { s with
          draws := t.draws
          stdMutexes := if (s.stdMutexes.entries .idle 0).isSome then s.stdMutexes
            else s.stdMutexes.set .idle 0 (some ⟨arg, none, false, none⟩) }) ∨
       (reply = ⟨max s.stdMutexes.nextId 1, arg⟩ ∧
        t = { s with
          draws := t.draws
          stdMutexes := s.stdMutexes.allocPrivateIdle arg })) ∧
        preds = []
  | ⟨.mutexNew (.residents k), arg, reply, _⟩ =>
      reply = ⟨s.stdMutexes.nextId, arg⟩ ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.alloc (.residents k) arg } ∧ preds = []
  | ⟨.mutexNew .claimQueue, arg, reply, _⟩ =>
      reply = ⟨s.stdMutexes.nextId, arg⟩ ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.alloc .claimQueue arg } ∧ preds = []
  | ⟨.mutexNew .handle, arg, reply, _⟩ =>
      reply = ⟨s.stdMutexes.nextId, arg⟩ ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.alloc .handle arg } ∧ preds = []
  | ⟨.mutexNew .staging, arg, reply, _⟩ =>
      -- The process-wide `STAGING_LOCK` static (`snapshot.rs:119`), unique `Mutex<()>` by `check-staging-lock.py`:
      -- one cell (id 0), initialized on first evaluation and preserved on every repeated evaluation.
      reply = ⟨0, arg⟩ ∧
        t = { s with
          draws := t.draws
          stdMutexes := if (s.stdMutexes.entries .staging 0).isSome then s.stdMutexes
            else s.stdMutexes.set .staging 0 (some ⟨arg, none, false, none⟩) } ∧
        preds = []
  | ⟨.mutexLock m, arg, reply, _⟩ =>
      ∃ cell poisoned val cell',
        s.stdMutexes.entries m arg.cell = some cell ∧
        cell.acquire (owner.lane, owner.ticket) false = some ((poisoned, val), cell') ∧
        reply = (if poisoned then .Err ⟨⟨arg.cell, val⟩⟩ else .Ok ⟨arg.cell, val⟩) ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.set m arg.cell (some cell') } ∧
        preds = cell.lastRelease.toList
  | ⟨.mutexUnlock m, arg, _, _⟩ =>
      ∃ cell cell',
        s.stdMutexes.entries m arg.cell = some cell ∧
        cell.release (owner.lane, owner.ticket) pos false arg.val = some cell' ∧
        t = { s with
          draws := t.draws
          stdMutexes := s.stdMutexes.set m arg.cell (some cell') } ∧
        preds = []
  | ⟨.mutexIntoInner, arg, reply, _⟩ =>
      -- The cell is consumed; its value comes out, poisoned or not, after its last release.
      ∃ cell, s.stdMutexes.entries .handle arg.cell = some cell ∧ cell.holder = none ∧
        reply = (if cell.poisoned then .Err ⟨cell.value⟩ else .Ok cell.value) ∧
        t = { s with draws := t.draws, stdMutexes := s.stdMutexes.set .handle arg.cell none } ∧
        preds = cell.lastRelease.toList
  | ⟨.channelNew k, _, reply, _⟩ =>
      reply = (⟨(s.heap.createChannel k).2.1.serial⟩, ⟨(s.heap.createChannel k).2.2.1.serial⟩) ∧
        t = { s with draws := t.draws, heap := (s.heap.createChannel k).2.2.2 } ∧ preds = []
  | ⟨.send k, (tx, v), reply, _⟩ =>
      -- A send on a channel whose receiver is gone gives the value back.
      ∃ out heap', s.heap.send k ⟨tx.endpoint⟩ pos v = some (out, heap') ∧
        (match out, reply with
          | .ok (), .Ok () => True
          | .error back, .Err back' => back' = back
          | _, _ => False) ∧
        t = { s with draws := t.draws, heap := heap' } ∧ preds = []
  | ⟨.recv k, rx, reply, _⟩ =>
      -- A receive takes the oldest value sent, after its send; with no value and no sender left, it fails.
      ∃ got heap', s.heap.receive k ⟨rx.endpoint⟩ = some (got, heap') ∧
        (match got, reply with
          | some sent, .Ok v => v = sent.value ∧ preds = [sent.position]
          | none, .Err _ => preds = []
          | _, _ => False) ∧
        t = { s with draws := t.draws, heap := heap' }
  | ⟨.senderClone k, tx, reply, _⟩ =>
      ∃ fresh heap', s.heap.cloneSender k ⟨tx.endpoint⟩ = some (fresh, heap') ∧ reply = ⟨fresh.serial⟩ ∧
        t = { s with draws := t.draws, heap := heap' } ∧ preds = []
  | ⟨.spawn, (_, start), reply, _⟩ =>
      -- A started thread is a fresh lane, which runs the closure (`Entry.thread`); a failed start changes nothing.
      match reply with
      | .Ok handle =>
          handle.lane = s.heap.createLane.1.serial ∧
            t = { s with
              draws := t.draws
              heap := s.heap.createLane.2
              threads := s.threads.set s.heap.createLane.1.serial (some start) } ∧
            preds = []
      | .Err _ => t = { s with draws := t.draws } ∧ preds = []
  | ⟨.processId, arg, reply, _⟩ =>
      ∃ files', FileRow .processId arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.fileOpen, arg, reply, _⟩ =>
      ∃ files', FileRow .fileOpen arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.fileSyncAll, arg, reply, _⟩ =>
      ∃ files', FileRow .fileSyncAll arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.fsRename, arg, reply, _⟩ =>
      ∃ files', FileRow .fsRename arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.removeFile, arg, reply, _⟩ =>
      ∃ files', FileRow .removeFile arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.bufNew, arg, reply, _⟩ =>
      ∃ files', FileRow .bufNew arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.bufWriteAll, arg, reply, _⟩ =>
      ∃ files', FileRow .bufWriteAll arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.bufFlush, arg, reply, _⟩ =>
      ∃ files', FileRow .bufFlush arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.bufSeek, arg, reply, _⟩ =>
      ∃ files', FileRow .bufSeek arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.bufStreamPosition, arg, reply, _⟩ =>
      ∃ files', FileRow .bufStreamPosition arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | ⟨.bufIntoInner, arg, reply, _⟩ =>
      ∃ files', FileRow .bufIntoInner arg reply s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []

/-- Replay the named heap, thread-start, `OnceLock`, `Mutex` and file cells. Every observation and every
`Generated.Site` return has an explicit clause; `draws` and call stacks are checked by `DrawAt` and `ActivationStep`.
Another program's file event moves the file cells alone and needs no lane of this process; every other observation
happens on a lane with its thread-local cell. -/
def CellEffect {A p} (s : CellState p) (l : Label A p) (pos : Nat)
    (t : CellState p) (preds : List Nat) : Prop :=
  match l.observation with
  | .envFile e =>
      ∃ files', FileEnvRow e s.files files' ∧ t = { s with draws := t.draws, files := files' } ∧ preds = []
  | _ =>
  ∃ tls, s.heap.read ⟨.lane, l.activation.lane, .threadLocal⟩ = some tls ∧
    match l.observation with
    | .worker op answer =>
        ∃ effect, op.step l.activation.lane l.activation.ticket pos s.heap = some effect ∧
          effect.reply = answer ∧
          t = { s with draws := t.draws, heap := effect.heap } ∧
          preds = effect.synchronizedFrom
    | .pushScope heart depth flag guardId =>
        ∃ id updated, s.heap.scopePush l.activation.lane heart depth flag = some (id, updated) ∧
          id = guardId ∧ t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .popScope guardId =>
        ∃ updated, s.heap.scopePop l.activation.lane guardId = some updated ∧
          t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .flagWrite id bit =>
        ∃ updated, s.heap.replace ⟨.flag, id, .externalFlag⟩ bit = some updated ∧
          t = { s with draws := t.draws, heap := updated } ∧ preds = []
    | .poll (.allocated id) _ _ =>
        (s.heap.read ⟨.flag, id, .externalFlag⟩).isSome ∧
          t = { s with draws := t.draws } ∧ preds = []
    | .poll .never _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .dropPublic _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .enterABI _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .leaveABI _ _ _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .beginSite _ _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .draw _ _ _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .returnSite r =>
        SiteEffect l.activation tls pos s r t preds
    | .enterThread start =>
        -- A thread enters the closure its `spawn` gave its lane, once.
        s.threads.pending l.activation.lane.serial = some start ∧
          t = { s with draws := t.draws, threads := s.threads.set l.activation.lane.serial none } ∧ preds = []
    | .leaveThread _ =>
        t = { s with draws := t.draws } ∧ preds = []
    | .onceLockInit _ k lv c val =>
        s.onceLocks.entries k lv c.cell = some ⟨none, none⟩ ∧
          t = { s with
            draws := t.draws
            onceLocks := s.onceLocks.set k lv c.cell (some ⟨some val, none⟩) } ∧
          preds = []
    | .unwindMutex m cellId val =>
        ∃ cell cell',
          s.stdMutexes.entries m cellId = some cell ∧
          cell.release (l.activation.lane, l.activation.ticket) pos true val = some cell' ∧
          t = { s with
            draws := t.draws
            stdMutexes := s.stdMutexes.set m cellId (some cell') } ∧
          preds = []
    | .dropBuffer buf handle =>
        ∃ fs', FileState.dropBuffer s.files fs' buf handle ∧ fs'.Fresh ∧
          t = { s with draws := t.draws, files := fs' } ∧ preds = []
    | .beginStagedDrop _ _ | .endStagedDrop _ _ | .leaveUnwoundSite _ _ _ | .leaveUnwoundABI _ _ | .leaveUnwoundThread _ =>
        t = { s with draws := t.draws } ∧ preds = []
    -- Matched above, before the lane's cell is read.
    | .envFile _ => False

/-- Another program's file creation replays on the session's initial cells, before any lane exists. -/
example {A p} (owner : Activation p) (path content : List Aeneas.Std.U8) (pos : Nat) :
    CellEffect (A := A) (CellState.empty p) ⟨owner, .envFile (.create path content)⟩ pos
      { CellState.empty p with
        files := { FileState.empty with
          paths := fun q => if q = path then some 0 else none
          inodes := fun j => if j = 0 then some content else none
          nextInode := 1 } } [] := by
  refine ⟨_, ⟨⟨rfl, rfl⟩, ?_⟩, rfl, rfl⟩
  dsimp only [FileState.Fresh, CellState.empty, FileState.empty]
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i hi
    exact ite_eq_right (by omega)
  · intro q i h
    split at h
    · cases h; omega
    · cases h
  · intro _ _ h
    cases h
  · intro _ _ _ h
    cases h

structure CellStep {A p} (atom : AtomicExecution p) (pos : Nat)
    (s : CellState p) (l : Label A p) (t : CellState p) : Prop where
  draw : DrawAt s.draws l t.draws
  heapAndAtomic : ∃ predecessors, CellEffect s l pos t predecessors ∧
    atom.event pos = some ⟨l.activation.lane, predecessors, l.action⟩
  readSource : ∀ loc src bit, l.observation = .poll loc src bit → atom.source pos = src

theorem CellStep.exclusive_return {A p atom pos s t} {owner : Activation p}
    {k : OpeningArc} {arg reply ticket}
    (h : CellStep (A := A) atom pos s
      ⟨owner, .returnSite ⟨.exclusive k, arg, reply, ticket⟩⟩ t) :
    ArcReplyOK arg reply := by
  obtain ⟨_, ⟨_, _, ok, _, _⟩, _⟩ := h.heapAndAtomic
  exact ok

inductive CellReplay {A p} (atom : AtomicExecution p) :
    Nat → CellState p → List (Label A p) → CellState p → Prop where
  | nil (pos s) : CellReplay atom pos s [] s
  | cons {pos s l t ls u} : CellStep atom pos s l t → CellReplay atom (pos+1) t ls u →
      CellReplay atom pos s (l :: ls) u

theorem CellReplay.drawReplay {A p atom pos s t} {ls : List (Label A p)}
    (h : CellReplay atom pos s ls t) : DrawReplay s.draws (ls.map Label.drawEvent) t.draws := by
  induction h with
  | nil => exact .nil _
  | @cons pos s l t ls u step _ tail =>
    have d := step.draw
    cases e : l.drawEvent with
    | none =>
      have same : t.draws = s.draws := by simpa [DrawAt, e] using d
      simpa only [List.map_cons, e, same] using DrawReplay.skip (same ▸ tail)
    | some event =>
      have one : DrawStep s.draws event t.draws := by simpa [DrawAt, e] using d
      simpa only [List.map_cons, e] using DrawReplay.cons one tail


end Leap.Host.Occurrence
