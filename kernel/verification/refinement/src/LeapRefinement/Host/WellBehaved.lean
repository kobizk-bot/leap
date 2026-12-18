module

public import LeapRefinement.Host.Concurrent

/-!
# Well-behaved hosts and runs on them

A host is what the process's resources may do at each label of its log (`Host`). It is well behaved
(`WellBehavedHost`) when, law group by law group, every transition it allows satisfies the reference rows
(`RefStep`): today's `CellStep`, except that the scoped-limits labels only keep a frame (`LimitsFrame`), since the
in-house limit rows are not std laws. The reference host `refHost` takes exactly the `CellStep` transitions and is
well behaved. A run of build `b` on host `H` (`Run`) records its log and the resources before each label, with one
host step between each adjacent pair.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-! ### Hosts and law groups -/

/-- A host for ABI `A`: which resource transitions it allows at a label in position `pos` of a log whose atomic
execution is `atom`. -/
structure Host (A : ABI) where
  cell : {p : Nat} → AtomicExecution p → (pos : Nat) → CellState p → Label A p → CellState p → Prop

/-- The groups the host's laws fall in. -/
inductive LawGroup where
  /-- Capacities, `Store::size`, `decoded_bytes`, `mapped::aligned`. -/
  | memory
  /-- `thread::Builder::spawn`, thread entry and exit. -/
  | threads
  /-- `catch_unwind` (the three `catch_worker` sites) and mutex poisoning. -/
  | unwinding
  /-- `OnceLock`, `Mutex`, `mpsc` channels, the checkpoint counter. -/
  | sync
  /-- Scoped limits and cancellation. -/
  | limits
  /-- `File`, `BufWriter`, `fs::rename`/`remove_file`, `process::id`. -/
  | files
  /-- `Arc::get_mut`, `Arc::strong_count` and `Arc::ptr_eq`. -/
  | refcount
  /-- Public entries, returns, caller drops and site entries. -/
  | boundary
  deriving DecidableEq

/-- The law group of a site's reply. -/
def _root_.Leap.Host.Generated.Site.group : Site → LawGroup
  | .vecCapacity _ | .hintTailCapacity | .cacheCapacity | .storeSize | .decodedBytes _ | .mappedAligned => .memory
  | .spawn => .threads
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1 | .catchWorker_parse_Input_recheck_0 =>
      .unwinding
  | .onceLockNew _ _ | .onceLockGetOrInit _ _ | .onceLockGetMut _ | .onceLockGetMutBack _ | .onceLockTake _
  | .mutexNew _ | .mutexLock _ | .mutexUnlock _ | .mutexIntoInner
  | .channelNew _ | .send _ | .recv _ | .senderClone _
  | .atomicUpdate => .sync
  | .localKeyGet | .atomicBoolLoad => .limits
  | .processId | .fileOpen | .fileSyncAll | .fsRename | .bufNew | .bufWriteAll | .bufFlush | .bufSeek
  | .bufStreamPosition | .bufIntoInner | .removeFile => .files
  | .exclusive _ | .arcStrongCount _ | .arcPtrEqImage => .refcount

/-- The law group of a label. -/
def _root_.Leap.Host.Occurrence.Label.group {A : ABI} {p : Nat} (l : Label A p) : LawGroup :=
  match l.observation with
  | .dropPublic _ | .enterABI .. | .leaveABI .. | .beginSite .. => .boundary
  | .returnSite r => r.site.group
  | .draw .. | .worker .. | .onceLockInit .. => .sync
  | .pushScope .. | .popScope _ | .flagWrite .. | .poll .. => .limits
  | .enterThread _ | .leaveThread _ => .threads
  | .unwindMutex .. | .beginStagedDrop .. | .endStagedDrop ..
  | .leaveUnwoundSite .. | .leaveUnwoundABI .. | .leaveUnwoundThread .. => .unwinding
  | .dropBuffer .. | .envFile _ => .files

/-! ### The reference rows -/

/-- A heap entry holding limit state for a label on lane `lane`: a scope guard, an external flag, or `lane`'s own
thread-local cell. Another lane's thread-local cell is not one. -/
def LimitEntry {p : Nat} (lane : ResourceId p .lane) (k : IdKind) (id : ResourceId p k) : Prop :=
  k = .scope ∨ k = .flag ∨ (k = .lane ∧ id.serial = lane.serial)

/-- A limits label changes nothing but limit state, constrains no limit value, and synchronizes with nothing. Draws,
threads, `OnceLock`s, mutexes, files and every other heap entry stay. Every allocation counter stays, except that a
scope push allocates exactly the next scope id. A fresh heap stays fresh, so a later allocation never overwrites an
entry. -/
def LimitsFrame {A : ABI} {p : Nat} (s : CellState p) (l : Label A p) (t : CellState p) (preds : List Nat) : Prop :=
  t.draws = s.draws ∧ t.threads = s.threads ∧ t.onceLocks = s.onceLocks ∧ t.stdMutexes = s.stdMutexes ∧
  t.files = s.files ∧ preds = [] ∧
  (∀ k id, ¬ LimitEntry l.activation.lane k id → t.heap.entry k id = s.heap.entry k id) ∧
  (s.heap.Fresh → t.heap.Fresh) ∧
  match l.observation with
  | .pushScope _ _ _ guardId =>
      guardId = ⟨s.heap.next .scope⟩ ∧ t.heap.next .scope = s.heap.next .scope + 1 ∧
        ∀ k, k ≠ .scope → t.heap.next k = s.heap.next k
  | _ => ∀ k, t.heap.next k = s.heap.next k

/-- The reference row of a label: `CellStep`'s, with the limits labels' cell effect weakened to `LimitsFrame`. -/
structure RefStep {A : ABI} {p : Nat} (atom : AtomicExecution p) (pos : Nat)
    (s : CellState p) (l : Label A p) (t : CellState p) : Prop where
  draw : DrawAt s.draws l t.draws
  heapAndAtomic : ∃ predecessors,
    (if l.group = .limits then LimitsFrame s l t predecessors else CellEffect s l pos t predecessors) ∧
    atom.event pos = some ⟨l.activation.lane, predecessors, l.action⟩
  readSource : ∀ loc src bit, l.observation = .poll loc src bit → atom.source pos = src

/-- `H` obeys the reference rows at the labels of group `g`. -/
def Host.Obeys {A : ABI} (H : Host A) (g : LawGroup) : Prop :=
  ∀ {p : Nat} (atom : AtomicExecution p) (pos : Nat) (s : CellState p) (l : Label A p) (t : CellState p),
    l.group = g → H.cell atom pos s l t → RefStep atom pos s l t

/-- A well-behaved host: at the labels of each law group, every transition it allows satisfies the reference row. -/
structure WellBehavedHost {A : ABI} (H : Host A) : Prop where
  memory : H.Obeys .memory
  threads : H.Obeys .threads
  unwinding : H.Obeys .unwinding
  sync : H.Obeys .sync
  limits : H.Obeys .limits
  files : H.Obeys .files
  refcount : H.Obeys .refcount
  boundary : H.Obeys .boundary

/-- The reference host: today's rows. -/
def refHost (A : ABI) : Host A := ⟨fun atom pos s l t => CellStep atom pos s l t⟩

namespace LimitsFrameProof

variable {p : Nat}

theorem replace_eq {h u : WorkerHeap p} {key : CellKey p (workerCells p)} {v : (workerCells p).Value key.tag}
    (hr : h.replace key v = some u) : u = h.setEntry key.kind key.id (some ⟨key.tag, v⟩) := by
  unfold Heap.replace at hr
  cases found : h.read key with
  | none => simp [found] at hr
  | some _ => simp [found] at hr; exact hr.symm

theorem remove_eq {h u : WorkerHeap p} {key : CellKey p (workerCells p)} {o : (workerCells p).Value key.tag}
    (hr : h.remove key = some (o, u)) : u = h.setEntry key.kind key.id none := by
  unfold Heap.remove at hr
  cases found : h.read key with
  | none => simp [found] at hr
  | some _ => simp [found] at hr; exact hr.2.symm

/-- A write at a limit entry leaves every other entry. -/
theorem setEntry_frame {h : WorkerHeap p} {lane : ResourceId p .lane} {k : IdKind} {id : ResourceId p k} {v}
    (hl : LimitEntry lane k id) (k' : IdKind) (id' : ResourceId p k') (hn : ¬ LimitEntry lane k' id') :
    (h.setEntry k id v).entry k' id' = h.entry k' id' := by
  apply Heap.setEntry_away
  by_cases hk : k = k'
  · subst hk
    right
    intro hs
    apply hn
    rcases hl with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h1, hs ▸ h2⟩)
  · exact Or.inl hk

end LimitsFrameProof

open LimitsFrameProof in
/-- `CellStep`'s rows for the scoped-limits labels keep the limits frame. -/
theorem limitsFrame_of_cellEffect {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (hdraw : DrawAt s.draws l t.draws) (hg : l.group = .limits)
    (heff : CellEffect s l pos t preds) : LimitsFrame s l t preds := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | pushScope heart depth flag guardId =>
    obtain ⟨tls, -, heff⟩ := heff
    obtain ⟨id, updated, hpush, rfl, ht, rfl⟩ := heff
    have hd : t.draws = s.draws := by simpa [DrawAt, Label.drawEvent] using hdraw
    have hh : t.heap = updated := congrArg CellState.heap ht
    unfold WorkerHeap.scopePush at hpush
    obtain ⟨tls', htls, hpush⟩ := Option.bind_eq_some_iff.mp hpush
    obtain ⟨_, _, hpush⟩ := Option.bind_eq_some_iff.mp hpush
    obtain ⟨post, hrep, hpush⟩ := Option.bind_eq_some_iff.mp hpush
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpush)
    have hu := replace_eq hrep
    refine ⟨hd, by rw [ht], by rw [ht], by rw [ht], by rw [ht], rfl, ?_, ?_, ?_⟩
    · intro k id hn
      rw [hh, hu, setEntry_frame (Or.inr (Or.inr ⟨rfl, rfl⟩)) k id hn]
      exact setEntry_frame (Or.inl rfl) k id hn
    · intro fresh
      rw [hh]
      exact Heap.replace_fresh (Heap.allocate_fresh fresh _ _ _) hrep
    · refine ⟨rfl, ?_, ?_⟩
      · rw [hh, hu]; simp [Heap.setEntry]
      · intro k hk; rw [hh, hu]; simp [Heap.setEntry, hk]
  | popScope guardId =>
    obtain ⟨tls, -, heff⟩ := heff
    obtain ⟨updated, hpop, ht, rfl⟩ := heff
    have hd : t.draws = s.draws := by simpa [DrawAt, Label.drawEvent] using hdraw
    have hh : t.heap = updated := congrArg CellState.heap ht
    unfold WorkerHeap.scopePop at hpop
    obtain ⟨tls', htls, hpop⟩ := Option.bind_eq_some_iff.mp hpop
    cases hgd : tls'.guards with
    | nil => simp [hgd] at hpop
    | cons current remaining =>
      simp only [hgd] at hpop
      obtain ⟨_, _, hpop⟩ := Option.bind_eq_some_iff.mp hpop
      obtain ⟨⟨restore, released⟩, hrem, hpop⟩ := Option.bind_eq_some_iff.mp hpop
      obtain ⟨_, _, hpop⟩ := Option.bind_eq_some_iff.mp hpop
      have hr := remove_eq hrem
      have hu := replace_eq hpop
      refine ⟨hd, by rw [ht], by rw [ht], by rw [ht], by rw [ht], rfl, ?_, ?_, ?_⟩
      · intro k id hn
        rw [hh, hu, setEntry_frame (Or.inr (Or.inr ⟨rfl, rfl⟩)) k id hn, hr]
        exact setEntry_frame (Or.inl rfl) k id hn
      · intro fresh
        rw [hh]
        exact Heap.replace_fresh (Heap.remove_fresh fresh hrem) hpop
      · intro k; rw [hh, hu, hr]; rfl
  | flagWrite id bit =>
    obtain ⟨tls, -, heff⟩ := heff
    obtain ⟨updated, hrep, ht, rfl⟩ := heff
    have hd : t.draws = s.draws := by simpa [DrawAt, Label.drawEvent] using hdraw
    have hh : t.heap = updated := congrArg CellState.heap ht
    have hu := replace_eq hrep
    refine ⟨hd, by rw [ht], by rw [ht], by rw [ht], by rw [ht], rfl, ?_, ?_, ?_⟩
    · intro k id' hn
      rw [hh, hu]
      exact setEntry_frame (Or.inr (Or.inl rfl)) k id' hn
    · intro fresh
      rw [hh]
      exact Heap.replace_fresh fresh hrep
    · intro k; rw [hh, hu]; rfl
  | poll flag src bit =>
    obtain ⟨tls, -, heff⟩ := heff
    have hd : t.draws = s.draws := by simpa [DrawAt, Label.drawEvent] using hdraw
    have key : t = { s with draws := t.draws } ∧ preds = [] := by
      cases flag with
      | never => exact heff
      | allocated id => exact heff.2
    obtain ⟨ht, rfl⟩ := key
    have hts : t = s := by rw [ht, hd]
    subst hts
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, id, fun _ => rfl⟩
  | returnSite r =>
    obtain ⟨tls, -, heff⟩ := heff
    obtain ⟨site, arg, val, ticket⟩ := r
    cases site <;> simp only [Label.group, Site.group, reduceCtorEq] at hg <;>
    · have hd : t.draws = s.draws := by simpa [DrawAt, Label.drawEvent] using hdraw
      have key : t = { s with draws := t.draws } ∧ preds = [] := by
        exact heff.2
      obtain ⟨ht, rfl⟩ := key
      have hts : t = s := by rw [ht, hd]
      subst hts
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, id, fun _ => rfl⟩
  | _ => simp [Label.group] at hg

/-- Every `CellStep` transition satisfies the reference row. -/
theorem refStep_of_cellStep {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : CellStep atom pos s l t) : RefStep atom pos s l t := by
  obtain ⟨hdraw, ⟨preds, heff, hev⟩, hsrc⟩ := h
  refine ⟨hdraw, ⟨preds, ?_, hev⟩, hsrc⟩
  split
  · exact limitsFrame_of_cellEffect hdraw (by assumption) heff
  · exact heff

/-- The reference host is well behaved. -/
theorem refHost_wellBehaved (A : ABI) : WellBehavedHost (refHost A) := by
  have obeys : ∀ g, (refHost A).Obeys g := fun _ _ _ _ _ _ _ _ hc => refStep_of_cellStep hc
  exact ⟨obeys _, obeys _, obeys _, obeys _, obeys _, obeys _, obeys _, obeys _⟩

/-! ### Runs -/

/-- One step of a run on host `H`: the public state, the resources and the activation stacks move as the label says. -/
structure HostStep {A : ABI} {p : Nat} {code : CodeTable A} (H : Host A) (ops : PublicOps A p)
    (atom : AtomicExecution p) (history : List (Label A p))
    (s : Resources code p) (l : Label A p) (t : Resources code p) : Prop where
  publicEffect : PublicStep ops history s l t
  cells : H.cell atom history.length s.cells l t.cells
  stack : ActivationStep s.activations l t.activations

/-- A run of build `b`'s session process on host `H`: its log, and the resources before each label
(`states 0` at the start, `states log.length` at the end), with one host step between each adjacent pair. -/
structure Run (b : Leap.Statement.BuildIdentity) (H : Host sessionABI) where
  p : Nat
  code : CodeTable sessionABI
  atom : AtomicExecution p
  log : List (Label sessionABI p)
  states : Nat → Resources code p
  step : ∀ (j : Nat) (hj : j < log.length),
    HostStep H (sessionPublicOps p) atom (log.take j) (states j) log[j] (states (j + 1))
  start : ProcessStart (states 0) Leap.Statement.HostState.empty
  pinned : CodePinned code sessionEntryCode

/-- The files of a run before its `j`-th label. -/
def Run.filesAt {b : Leap.Statement.BuildIdentity} {H : Host sessionABI} (r : Run b H) (j : Nat) : FileState :=
  (r.states j).cells.files

/-- The returned public calls of a run, in return order. -/
def Run.transcript {b : Leap.Statement.BuildIdentity} {H : Host sessionABI} (r : Run b H) : Leap.Statement.Transcript :=
  (projectLeaveReturns r.log).map fun x => (⟨x.1, x.2⟩ : Leap.Statement.Event)

/-- The caller of a run respects Rust's ownership discipline at the public boundary. -/
abbrev Run.WellBehavedCaller {b : Leap.Statement.BuildIdentity} {H : Host sessionABI} (r : Run b H) : Prop :=
  Leap.Statement.WellBehavedCaller sessionDiscipline r.log

end Leap.EndStatement
