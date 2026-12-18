module

public import LeapRefinement.Host.ResourceReplay

/-! Typed runtime snapshots and per-activation bind histories at a public boundary. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- Transform the final result of a generated `Body`, keeping every bind step identical. -/
def Body.map {α β : Type} (f : α → β) (b : Body Generated.signature α) : Body Generated.signature β where
  Frame := b.Frame
  entry := b.entry
  next fr := match b.next fr with
    | .reduce fr' => .reduce fr'
    | .read k a cont => .read k a cont
    | .done v => .done (f v)
    | .fail e => .fail e
    | .diverge => .diverge
    | .unwind e => .unwind e
    | .abort e => .abort e

/-- An activation retains its entry operands. The instruction ticket is distinct
from the public or worker activation to which its return is projected. -/
inductive Entry (A : ABI) where
  | abi (call : A.Call) (args : A.Args call)
  | site (k : Generated.Site) (arg : Generated.Arg k)
  | thread (start : ThreadStart)
  | stagedDrop (path : std.path.PathBuf)

def Entry.Return {A} : Entry A → Type
  | .abi c args => (ret : A.Return c) × A.Writeback c args ret
  | .site k _ => Generated.Reply k
  | .thread _ => Unit
  | .stagedDrop _ => Unit

/-- Per-entry code is fixed by the extraction and the ABI specialization. An
observed ABI return is packed with its writeback into the generated result. -/
structure EntryCode {A : ABI} (e : Entry A) where
  Output : Type
  body : Body Generated.signature Output
  pack : e.Return → Output

abbrev CodeTable (A : ABI) := (e : Entry A) → EntryCode e

/-- Whether `k` is a `OnceLock::get_or_init` site, whose initializer closure runs as an
optional derived callee. -/
def isOnceLockGetOrInit : Generated.Site → Bool
  | .onceLockGetOrInit _ _ => true
  | _ => false

/-- Whether `r` is the caught-panic `.Err ()` return of one of the three `catch_worker`
sites. -/
def isCatchErr : ReplyAt Generated.signature → Bool
  | ⟨.catchWorker_parse_worker_entry_0, _, (.Err (), _), _⟩
  | ⟨.catchWorker_parse_worker_entry_1, _, (.Err (), _), _⟩
  | ⟨.catchWorker_parse_Input_recheck_0, _, (.Err (), _), _⟩ => true
  | _ => false

inductive Bracket (A : ABI) (p : Nat) where
  | callerDrop
  | enter (call : A.Call) (args : A.Args call)
  | leave (call : A.Call) (args : A.Args call) (ret : A.Return call)
      (out : A.Writeback call args ret)
  | beginSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  | returnSite (reply : ReplyAt Generated.signature)
  | draw (ticket : ResourceId p .invocation) (arg : Generated.Arg DrawSite) (answer : Option UInt64)
  | enterThread (start : ThreadStart)
  | leaveThread (start : ThreadStart)
  | onceLockInit (ticket : ResourceId p .invocation)
      (k : Generated.PageRecordKind) (l : Generated.OnceLockLevel)
      (cell : std.sync.once_lock.OnceLock (l.Value k)) (val : l.Value k)
  | pushScope
  | dropBuffer (buffer : Nat) (handle : Nat)
  | beginStagedDrop (ticket : ResourceId p .invocation) (path : std.path.PathBuf)
  | endStagedDrop (ticket : ResourceId p .invocation) (path : std.path.PathBuf)
  | unwindMutex (m : Generated.MutexKind) (cellId : Nat)
  | leaveUnwoundSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  | leaveUnwoundABI (call : A.Call) (args : A.Args call)
  | leaveUnwoundThread (start : ThreadStart)

def Label.bracket {A p} (l : Label A p) : Option (Bracket A p) :=
  match l.observation with
  | .dropPublic _ => some .callerDrop
  | .enterABI c a => some (.enter c a)
  | .leaveABI c a r out => some (.leave c a r out)
  | .beginSite t k a => some (.beginSite t k a)
  | .returnSite r => some (.returnSite r)
  | .draw t a answer => some (.draw t a answer)
  | .enterThread start => some (.enterThread start)
  | .leaveThread start => some (.leaveThread start)
  | .onceLockInit t k lv cell val => some (.onceLockInit t k lv cell val)
  | .pushScope .. => some .pushScope
  | .dropBuffer b h => some (.dropBuffer b h)
  | .beginStagedDrop t path => some (.beginStagedDrop t path)
  | .endStagedDrop t path => some (.endStagedDrop t path)
  | .unwindMutex m cid _ => some (.unwindMutex m cid)
  | .leaveUnwoundSite t k a => some (.leaveUnwoundSite t k a)
  | .leaveUnwoundABI c a => some (.leaveUnwoundABI c a)
  | .leaveUnwoundThread start => some (.leaveUnwoundThread start)
  -- `worker` (`dropEnd`) and `popScope` (`Restore::drop`) are destructors allowed on both normal and unwinding
  -- frames; `flagWrite`, `poll` and `envFile` are external/process-level observations.
  | .worker .. | .popScope .. | .flagWrite .. | .poll .. | .envFile _ => none

/-- The typed input consumed by the draw leaf at its atomic operation. These are the
body interpreter's read and resume for one physical label. -/
def drawInputs {p} (t : ResourceId p .invocation) (arg : Generated.Arg DrawSite) (answer : Option UInt64) :
    List BindEvent :=
  [.enter t.serial DrawSite arg, .leave ⟨DrawSite, arg, drawReply answer, t.serial⟩]

def isResourceSite : Generated.Site → Bool
  | .atomicUpdate | .localKeyGet => true
  | _ => false

def Entry.resourceLeaf {A} : Entry A → Bool
  | .site k _ => isResourceSite k
  | _ => false

/-- At its return, declaring reads its reply. A draw has already consumed its counter observation. -/
def returnInputs (r : ReplyAt Generated.signature) : List BindEvent :=
  match r.site with
  | .localKeyGet => [.enter r.ticket r.site r.arg, .leave r]
  | _ => []

def bracketInputs {A p} (leaf : Bool) (who emitter : Activation p) : Option (Bracket A p) → List BindEvent
  | some (.beginSite t k a) => if emitter = who then [.enter t.serial k a] else []
  | some (.returnSite r) =>
    if emitter = who then [.leave r]
    else if leaf && decide (⟨emitter.lane, ⟨r.ticket⟩⟩ = who) then returnInputs r else []
  | some (.draw t a v) => if leaf && decide (⟨emitter.lane, t⟩ = who) then drawInputs t a v else []
  | _ => []

/-- Generated entries consume their children's binds. A resource leaf consumes its own
physical observations, addressed to its lane and ticket. -/
def Entry.events {A p} (e : Entry A) (who : Activation p) (labels : List (Label A p)) : List BindEvent :=
  if e.resourceLeaf then labels.flatMap (fun l => bracketInputs true who l.activation l.bracket)
  else bindEvents who labels

def Entry.cursor {A p} (e : Entry A) (who : Activation p) (labels : List (Label A p)) :
    Cursor Generated.signature :=
  if e.resourceLeaf then (e.events who labels).filterMap BindEvent.reply else cursorFor who labels

/-- Pending destructor tokens owned by a live activation frame: an acquired mutex guard, an unsettled
staging file (`Staged`), or a live `BufWriter<File>` bound to `(buffer, handle)`. -/
inductive DropItem where
  | guard (m : Generated.MutexKind) (cellId : Nat)
  | staged (path : std.path.PathBuf)
  | bufWriter (buffer : Nat) (handle : Nat)

def DropItem.isBufWriter : DropItem → Bool
  | .bufWriter .. => true
  | _ => false

def DropItem.isStagedOrBuf : DropItem → Bool
  | .staged .. | .bufWriter .. => true
  | _ => false

structure Saved {A : ABI} (code : CodeTable A) (p : Nat) where
  activation : Activation p
  parent : Option (Activation p)
  entry : Entry A
  frame : CursorState (code entry).body.Frame
  /-- True once the frame has begun unwinding; normal execution is abandoned while destructors run. -/
  unwinding : Bool := false
  /-- Pending destructor tokens (guards, unsettled `Staged`, live `BufWriter`) that must clear before exit. -/
  drops : List DropItem := []

structure Resources {A : ABI} (code : CodeTable A) (p : Nat) where
  «public» : A.State
  cells : CellState p
  /-- The most recent live activation is first on its lane. -/
  stack : ResourceId p .lane → List (Saved code p)
  nextTicket : Nat

structure Runtime {A : ABI} (code : CodeTable A) (p : Nat) where
  base : Resources code p
  now : Resources code p
  log : List (Label A p)
  atom : AtomicExecution p

/-- A completed body's raw return is checked at the actual entry, on the full
instruction projection for its lane and ticket. -/
def FinishedAt {A p} (code : CodeTable A) (owner : Activation p) (e : Entry A)
    (r : e.Return) (inner : List (Label A p)) : Prop :=
  (code e).body.finished (e.events owner inner) ((code e).pack r)

def SuspendedAt {A p} {code : CodeTable A} (saved : Saved code p) (inner : List (Label A p)) : Prop :=
  BodyPrefix (code saved.entry).body (.running (code saved.entry).body.entry)
    (saved.entry.events saved.activation inner) saved.frame

theorem FinishedAt.eval {A p} {code : CodeTable A} {owner : Activation p}
    {e : Entry A} {r : e.Return} {inner : List (Label A p)}
    (h : FinishedAt code owner e r inner) (suffix : Cursor Generated.signature) :
    (code e).body.eval (code e).body.entry (e.cursor owner inner ++ suffix) =
      .ok ((code e).pack r, suffix) := by
  have run := Body.finished_eval h suffix
  cases leaf : e.resourceLeaf <;> simpa [Entry.cursor, Entry.events, leaf, bindEvents_replies] using run

end Leap.Host.Occurrence
