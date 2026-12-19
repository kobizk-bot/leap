module

public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.WorkerProgram
public import LeapRefinement.Host.SiteCode
import LeapRefinement.Fixpoint

/-!
# The start of a process

What every process run starts from and runs: no activation, each lane's thread-local state at its
initial value and no other heap entry, the checkpoint counter at its initial value, no worker, no
initialised `OnceLock` or `Mutex`; and the code of every entry fixed by the extraction. Shared by the
session and module runtimes.
-/

@[expose] public section

namespace Leap.Host.Occurrence

/-- A lane's thread-local state when the lane starts: default limits, no scope guard. -/
def ThreadLocal.initial (p : Nat) : ThreadLocal p := ⟨ScopedLimits.initial p, []⟩

/-- A lane's initial scoped limits are those of the kernel's `Limits::none()` (`limits.rs`): unbounded heartbeats and
no recursion-depth limit (its cancel token is the flag that never fires, `.never`). The `config` field is not scoped:
`DECLARING`'s initializer takes it from the process. -/
theorem ScopedLimits.initial_none {p : Nat} {l : Kernel.limits.Limits}
    (h : Kernel.limits.Limits.none = Aeneas.Std.Result.ok l) :
    (ScopedLimits.initial p).heartbeats = l.heartbeats ∧ (ScopedLimits.initial p).depth = l.max_rec_depth := by
  unfold Kernel.limits.Limits.none at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- The heap at a process start: each lane present holds its initial thread-local state, there is no other entry,
and every lane present is below the lane counter, so a lane the process starts (`createLane`) is a new one. -/
def HeapAtStart {p : Nat} (h : WorkerHeap p) : Prop :=
  (∀ (k : IdKind) (id : ResourceId p k), k ≠ .lane → h.entry k id = none) ∧
  (∀ id : ResourceId p .lane,
    h.entry .lane id = none ∨ h.entry .lane id = some ⟨.threadLocal, ThreadLocal.initial p⟩) ∧
  h.Fresh

theorem HeapAtStart.empty {p : Nat} : HeapAtStart (Heap.empty : WorkerHeap p) :=
  ⟨fun _ _ _ => rfl, fun _ => .inl rfl, Heap.empty_fresh⟩

/-- Starting a lane by allocation keeps the heap at its start. -/
theorem HeapAtStart.createLane {p : Nat} {h : WorkerHeap p} (hs : HeapAtStart h) :
    HeapAtStart h.createLane.2 := by
  refine ⟨fun k other hk => ?_, fun other => ?_, Heap.allocate_fresh hs.2.2 _ _ _⟩
  · change (h.allocate .lane .threadLocal (ThreadLocal.initial p)).2.entry k other = none
    simp only [Heap.allocate]
    rw [Heap.setEntry_away _ _ _ _ _ _ (.inl (Ne.symm hk))]
    exact hs.1 k other hk
  · change (h.allocate .lane .threadLocal (ThreadLocal.initial p)).2.entry .lane other = none ∨
      (h.allocate .lane .threadLocal (ThreadLocal.initial p)).2.entry .lane other =
        some ⟨.threadLocal, ThreadLocal.initial p⟩
    simp only [Heap.allocate]
    by_cases same : h.next .lane = other.serial
    · have : (⟨h.next .lane⟩ : ResourceId p .lane) = other := by cases other; cases same; rfl
      subst this
      exact .inr (Heap.setEntry_here _ _ _ _)
    · rw [Heap.setEntry_away _ _ _ _ _ _ (.inr same)]
      exact hs.2.1 other

/-- A lane the process starts is none of the lanes present. -/
theorem HeapAtStart.createLane_new {p : Nat} {h : WorkerHeap p} (hs : HeapAtStart h) {id : ResourceId p .lane}
    (present : h.entry .lane id ≠ none) : h.createLane.1 ≠ id := by
  intro same
  apply present
  apply hs.2.2
  rw [← same]
  exact Nat.le_refl _

/-- A process at its start, with public state `pub`. The atomic execution's cancel flags and the
ticket counter are left free: a cancel flag only makes a call refuse, and tickets only keep
activations apart. -/
structure ProcessStart {A : ABI} {code : CodeTable A} {p : Nat} (base : Resources code p)
    (pub : A.State) : Prop where
  act : base.activations = Activations.empty code
  «public» : base.public = pub
  heap : HeapAtStart base.cells.heap
  draws : base.cells.draws = DrawState.initial p
  threads : base.cells.threads = ThreadStarts.empty
  onceLocks : base.cells.onceLocks = OnceLockState.empty
  stdMutexes : base.cells.stdMutexes = StdMutexState.empty
  /-- The files the process finds: any paths, contents, handles and buffers, with fresh counters. -/
  files : base.cells.files.Fresh

/-- The code a process runs: `entry` at the ABI, the generated code of each checking thread's start
closure, and the generated code of every site. -/
structure CodePinned {A : ABI} (code : CodeTable A)
    (entry : (c : A.Call) → (args : A.Args c) → EntryCode (Entry.abi c args)) : Prop where
  abi : ∀ c args, code (.abi c args) = entry c args
  thread : ∀ start, code (.thread start) = threadEntryCode start
  site : ∀ k a, code (.site k a) = siteEntryCode k a
  stagedDrop : ∀ path, code (.stagedDrop path) = stagedDropEntryCode path

end Leap.Host.Occurrence
