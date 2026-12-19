module

public import LeapRefinement.Statement.Runs
public import LeapRefinement.Statement.Soundness
public import LeapRefinement.EndStatement.Statement
public import Model.Host
public import LeapRefinement.Host.WorkerProgram
public import LeapRefinement.Host.RunBridge
import LeapRefinement.Host.SessionPoolCells
import LeapRefinement.Terms.NodeEq
import all Aeneas.Std.Core.Core
import all Aeneas.Std.Scalar.EqOrd
import all Aeneas.Std.Alloc.Vec.IntoIter
meta import Lean

/-!
# Concrete non-vacuity witness decomposition (`NonVacuous (Runs b)`, `kernel-end-statement-leap.md` §1.4 item 0)

Decomposes both concrete witness runs of `NonVacuous (Runs b)` — the 7-call accepting run
(`def D : Type := Prop`, `flush → Ok ()`) and the 5-call rejecting run (`def D : Prop := Prop`,
`flush → Err err`) — directly through `BoundaryReplay` over `Leap.Host.Occurrence` (`BodyEq` +
`RetainedFrame`) via `ExecToSerial` (`Host/Concurrent.lean`), with zero extra premises beyond
`(host : ExtractionAndHostPremises b)`.

Even with `threads = 1` (`workers = 1`), `parse.Input.dispatch_batch` runs a cursor worker through the checking pool
(`Checkers::run`, extracted): the flush creates the task and result channels, starts a checking thread with `spawn` on a
lane the process allocates, sends it the work and receives its outcome. Accordingly, this module builds a serial
runtime on one caller lane (`CallerSerial`) over wildcard-free `QuietCursorOK` (matching `Host/ResourceReplay.lean`'s
`SiteEffect`); the non-flush steps extend it by `callerSerial_snoc_entry`, and the flush steps (`step_flush_good`,
`step_flush_bad`) extend it themselves, with the caller's and the thread's activations replayed together. All
non-flush steps are stated uniformly over `sessionEntryCode` with a `QuietCursorOK` cursor, so they hold identically
whether `str_name`/`level`/`node` use `Body.lift` (`q = []`) or generated cores.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.Host.Transfer (ArcReplyOK)
open Leap.Refinement.Fixpoint (bind_eq_ok)

/-! ### Serial replay helpers over `ExecToSerial` -/

/-- A wildcard-free replayable cursor of immediate sites (`bodySite k = false`) on a lane with
registered `(h, tls)` that leaves all `CellState` tables unchanged (`t = s`), emits `preds = []`,
is not a checkpoint draw, is not a `OnceLock::get_or_init`, is not a `catch_worker` site, reads the lane's limits
at `DECLARING` and polls only `NEVER`, reading `false` (matching `SiteEffect` in `Host/ResourceReplay.lean:132-240` and `siteEntryCode_finished` in
`Host/SiteCode.lean:100`). -/
def QuietCursorOK {p : Nat} (tls : ThreadLocal p)
    (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q,
    match r with
    | ⟨.localKeyGet, k, reply, _⟩ => DeclaringReply tls k reply
    | ⟨.atomicBoolLoad, arg, reply, _⟩ => Flag.ofCell (p := p) arg.1.cell = some .never ∧ reply = false
    | ⟨.exclusive _, arg, reply, _⟩ => ArcReplyOK arg reply
    | ⟨.vecCapacity _, arg, reply, _⟩ => arg.val.length ≤ reply.val
    | ⟨.hintTailCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
    | ⟨.cacheCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
    | ⟨.storeSize, _, _, _⟩ => True
    | ⟨.decodedBytes _, _, _, _⟩ => True
    | _ => False

/-- A serial `ConcurrentRuntime` on a caller lane `lane₀` (registered in `heap`) wires
`code (.thread start) = threadEntryCode start` and `code (.site k a) = siteEntryCode k a`, keeps
`OpenPublic σ.log = []`, `now.public = endState pref`, every logged ticket below `now.nextTicket`, and the caller lane
idle. Because `atom` is not pinned beyond `σ.log.length`, appending a call updates `atom` only at positions
`≥ σ.log.length`. -/
structure CallerSerial (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) where
  serial : ExecToSerial b pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  tls₀Init : tls₀.limits = ScopedLimits.initial σ.p
  cellsEq : σ.now.cells = σ.base.cells
  lane₀Reg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : OpenPublic σ.log = []
  openCallsEmpty : Leap.Statement.OpenCalls σ.log = []
  pubEq : σ.now.public = endState pref
  ticketsBelow : ∀ l ∈ σ.log, l.activation.ticket.serial < σ.now.nextTicket
  liveInputs : ∀ i, (endState pref).inputs i ≠ none → Leap.Statement.Live sessionDiscipline σ.log (.input i)
  liveTokens : ∀ t, (endState pref).tokens t ≠ none → Leap.Statement.Live sessionDiscipline σ.log (.token t)
  noUnwind : ∀ l ∈ σ.log, ∀ c args, l.observation ≠ .leaveUnwoundABI c args
  siteCode : ∀ k a, σ.code (.site k a) = siteEntryCode k a
  threadCode : ∀ start, σ.code (.thread start) = threadEntryCode start
  allIdle : ∀ l, σ.now.stack l = []

/-- The heap of the base runtime: the caller's lane, allocated, so the lanes `spawn` starts come after it. -/
def callerHeap : WorkerHeap 0 := (WorkerHeap.createLane Heap.empty).2

/-- The caller's lane in the base runtime. -/
def callerLane : ResourceId 0 .lane := (WorkerHeap.createLane Heap.empty).1

-- The first lane `spawn` starts from the base runtime is not the caller's.
example : (WorkerHeap.createLane callerHeap).1 ≠ callerLane := by
  simp [callerHeap, callerLane, WorkerHeap.createLane, Heap.allocate, Heap.empty]

-- A lane started from a process start with lanes already present is none of them.
example {h : WorkerHeap 0} (start : HeapAtStart h) {id : ResourceId 0 .lane} (present : h.entry .lane id ≠ none) :
    h.createLane.1 ≠ id :=
  start.createLane_new present

/-- Base caller serial runtime for the empty prefix `[]` (from `b.kernel = extractedImage`), with the caller lane
allocated in the heap and `threadEntryCode` for thread activations. -/
theorem callerSerial_nil {b : BuildIdentity} (hb : b.kernel = extractedImage) :
    ∃ σ : ConcurrentRuntime, Nonempty (CallerSerial b List.nil σ) := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site k a => siteEntryCode k a
    | .thread start => threadEntryCode start
    | .stagedDrop path => stagedDropEntryCode path
  let tls₀ : ThreadLocal 0 := ThreadLocal.initial 0
  let atom : AtomicExecution 0 :=
    { event := fun _ => none, initial := fun _ => none,
      source := fun _ => .initial, modificationBefore := fun _ _ _ => False }
  let r : Resources code 0 :=
    { «public» := HostState.empty
      cells := { CellState.empty 0 with heap := callerHeap }
      stack := fun _ => []
      nextTicket := 0 }
  have hnil : ∀ {α : Type} (pre : List α) (l : α), ¬ (pre ++ [l] <+: []) := by
    intro α pre l h
    have := h.length_le
    simp at this
  let σ : ConcurrentRuntime :=
    { p := 0, code := code, atom := atom, base := r, now := r, log := [],
      replay := .nil _ _,
      start := ⟨rfl, rfl, (HeapAtStart.empty.createLane : HeapAtStart callerHeap), rfl, rfl, rfl, rfl, FileState.empty_fresh⟩,
      pinned := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
      caller := ⟨⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩,
        ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l),
          fun pre l h => absurd h (hnil pre l)⟩,
        fun pre l post h => by simp at h⟩ }
  refine ⟨σ, ⟨⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun pre l h => absurd h (hnil pre l)⟩,
      callerLane, tls₀, rfl, rfl, ?_, rfl, rfl, rfl,
      fun _ h => (nomatch h),
      fun _ h => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ h => (nomatch h),
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  change callerHeap.read ⟨.lane, callerLane, .threadLocal⟩ = some (ThreadLocal.initial 0)
  exact Heap.read_allocated _ _ _ _

/-! #### Serial replay infrastructure -/

/-- Renumber the tickets of bind events so that the `j`-th enter/leave pair carries `T j`. -/
def retickEvents (T : Nat → Nat) : Nat → List BindEvent → List BindEvent
  | _, [] => []
  | j, .enter _ k a :: xs => .enter (T j) k a :: retickEvents T j xs
  | j, .leave r :: xs => .leave { r with ticket := T j } :: retickEvents T (j + 1) xs

/-- The number of returns in a list of bind events. -/
def leaveCount : List BindEvent → Nat
  | [] => 0
  | .enter .. :: xs => leaveCount xs
  | .leave _ :: xs => leaveCount xs + 1

/-- A cursor state with its outstanding ticket renumbered to `T j`. -/
def retickState {F : Type} (T : Nat → Nat) (j : Nat) : CursorState F → CursorState F
  | .running f => .running f
  | .waiting f _ => .waiting f (T j)

/-- Bodies read replies by site, argument and value only, so a prefix run survives renumbering its
tickets. -/
theorem BodyPrefix.retick {α : Type} {b : Body Generated.signature α} {s s' : CursorState b.Frame}
    {xs : List BindEvent} (h : BodyPrefix b s xs s') (T : Nat → Nat) (j : Nat) :
    BodyPrefix b (retickState T j s) (retickEvents T j xs)
      (retickState T (j + leaveCount xs) s') := by
  induction h generalizing j with
  | stop => simpa only [retickEvents, leaveCount, Nat.add_zero] using BodyPrefix.stop _
  | reduce atBind _ ih => exact .reduce atBind (ih j)
  | enter atBind _ ih => exact .enter atBind (ih j)
  | @leave f k a resume t v xs final atBind tail ih =>
    have h := ih (j + 1)
    rw [show j + 1 + leaveCount xs = j + (leaveCount xs + 1) by omega] at h
    exact .leave atBind h

theorem retickEvents_cursorEvents (T : Nat → Nat) (q : Cursor Generated.signature) (j : Nat) :
    retickEvents T j (cursorEvents q) = cursorEvents (reticket T j q) := by
  induction q generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, reticket,
      retickEvents] at ih ⊢
    rw [ih (j + 1)]

/-- Split a prefix run at its first instruction entry. -/
theorem BodyPrefix.split_enter {α : Type} {b : Body Generated.signature α} {s s'' : CursorState b.Frame} {t : Nat}
    {k : Generated.Site} {a : Generated.Arg k} {xs : List BindEvent}
    (h : BodyPrefix b s (.enter t k a :: xs) s'') :
    ∃ g, BodyPrefix b s ([.enter t k a]) (.waiting g t) ∧ BodyPrefix b (.waiting g t) xs s'' := by
  generalize hx : BindEvent.enter t k a :: xs = ys at h
  induction h with
  | stop => cases hx
  | reduce atBind _ ih =>
    obtain ⟨g, h1, h2⟩ := ih hx
    exact ⟨g, .reduce atBind h1, h2⟩
  | enter atBind tail _ =>
    simp only [List.cons.injEq, BindEvent.enter.injEq] at hx
    obtain ⟨⟨rfl, rfl, ha⟩, rfl⟩ := hx
    obtain rfl := eq_of_heq ha
    exact ⟨_, .enter atBind (.stop _), tail⟩
  | leave => cases hx

/-- Split a prefix run waiting on an instruction at its return. -/
theorem BodyPrefix.split_leave {α : Type} {b : Body Generated.signature α} {g : b.Frame} {t : Nat}
    {r : ReplyAt Generated.signature} {xs : List BindEvent} {s'' : CursorState b.Frame}
    (h : BodyPrefix b (.waiting g t) (.leave r :: xs) s'') :
    ∃ s', BodyPrefix b (.waiting g t) ([.leave r]) s' ∧ BodyPrefix b s' xs s'' := by
  cases h with
  | leave atBind tail => exact ⟨_, .leave atBind (.stop _), tail⟩

/-- Equal entry codes evaluate alike. -/
theorem entryEval_congr {A : ABI} {e : Entry A} {E E' : EntryCode e} (h : E = E')
    {q : Cursor Generated.signature} {r : e.Return}
    (run : E'.body.eval E'.body.entry q = .ok (E'.pack r, List.nil)) :
    E.body.eval E.body.entry q = .ok (E.pack r, List.nil) := by
  subst h; exact run

/-- `BoundaryReplay` over `ls` starting at `history` only inspects `atom.event` and `atom.source`
at positions `pos ∈ [history.length, history.length + ls.length)`. Updating `atom` outside that
range preserves the replay verbatim. -/
theorem boundaryReplay_atom_congr {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {atom₁ atom₂ : AtomicExecution p} {history ls : List (Label A p)} {s t : Resources code p}
    (heq : ∀ pos, history.length ≤ pos → pos < history.length + ls.length →
      atom₁.event pos = atom₂.event pos ∧ atom₁.source pos = atom₂.source pos)
    (run : BoundaryReplay ops atom₁ history s ls t) :
    BoundaryReplay ops atom₂ history s ls t := by
  induction run with
  | nil _ _ => exact .nil _ _
  | @cons hist st lab mid rest fin head tail ih =>
    have h0 := heq hist.length (Nat.le_refl _) (by simp)
    have hcells : CellStep atom₂ hist.length st.cells lab mid.cells := by
      refine ⟨head.cells.draw, ?_, ?_⟩
      · obtain ⟨preds, heff, hev⟩ := head.cells.heapAndAtomic
        exact ⟨preds, heff, h0.1 ▸ hev⟩
      · intro loc src bit hobs
        exact h0.2 ▸ head.cells.readSource loc src bit hobs
    refine .cons ⟨head.publicEffect, hcells, head.stack⟩ (ih ?_)
    intro pos h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    exact heq pos (by omega) (by simp; omega)

/-- Every site admitted by `QuietCursorOK` is an immediate (non-body) site. -/
theorem quietCursorOK_bodySite_false {p : Nat} {tls : ThreadLocal p}
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t : Nat}
    (hok : QuietCursorOK tls (List.cons ⟨k, a, v, t⟩ List.nil)) :
    bodySite k = false := by
  have hr := hok _ List.mem_cons_self
  cases k <;> simp [bodySite] at hr ⊢

/-- Every site admitted by `QuietCursorOK` leaves the pending destructor token list unchanged. -/
theorem quietCursorOK_updateDrops {p : Nat} {tls : ThreadLocal p}
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t t' : Nat}
    (hok : QuietCursorOK tls (List.cons ⟨k, a, v, t⟩ List.nil)) (drops : List DropItem) :
    UpdateDrops drops ⟨k, a, v, t'⟩ drops := by
  have hr := hok _ List.mem_cons_self
  cases k <;> simp [UpdateDrops] at hr ⊢

/-- `siteAction` ignores the reply ticket. -/
theorem siteAction_ticket_irrel {p : Nat} {k : Generated.Site} {a : Generated.Arg k}
    {v : Generated.Reply k} (t₁ t₂ : Nat) :
    siteAction (p := p) ⟨k, a, v, t₁⟩ = siteAction (p := p) ⟨k, a, v, t₂⟩ := by
  cases k <;> rfl

/-- Transport `FinishedFrom` across an `EntryCode` equality. -/
theorem finishedFrom_entry_congr {A : ABI} {e : Entry A} {E₁ E₂ : EntryCode e}
    (h : E₁ = E₂) {evs : List BindEvent} {r : e.Return}
    (hfin : FinishedFrom E₂.body (.running E₂.body.entry) evs (E₂.pack r)) :
    FinishedFrom E₁.body (.running E₁.body.entry) evs (E₁.pack r) := by
  subst h; exact hfin

/-- A single reply in `QuietCursorOK` satisfies `CellEffect` leaving the entire 5-field `CellState`
unchanged, with `preds = []`, `drawEvent = none`, `isOnceLockGetOrInit = false`, and
`isCatchErr = false`. -/
theorem quietCursorOK_cellEffect {A : ABI} {p : Nat} {cells : CellState p} {tls : ThreadLocal p}
    {owner : Activation p} (hreg : cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t t' : Nat}
    (hok : QuietCursorOK tls (List.cons ⟨k, a, v, t⟩ List.nil)) (pos : Nat) :
    CellEffect (A := A) cells ⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ pos cells List.nil ∧
    (⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ : Label A p).drawEvent = none ∧
    isOnceLockGetOrInit k = false ∧
    isCatchErr ⟨k, a, v, t'⟩ = false := by
  have hr := hok _ List.mem_cons_self
  cases k with
  | localKeyGet => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | atomicBoolLoad =>
    exact ⟨⟨tls, hreg, by simp [SiteEffect, CellState.FlagLive, hr.1]⟩, rfl, rfl, rfl⟩
  | exclusive _ => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | vecCapacity _ => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | hintTailCapacity => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | cacheCapacity => exact ⟨⟨tls, hreg, hr, rfl, rfl⟩, rfl, rfl, rfl⟩
  | storeSize => exact ⟨⟨tls, hreg, rfl, rfl⟩, rfl, rfl, rfl⟩
  | decodedBytes _ => exact ⟨⟨tls, hreg, rfl, rfl⟩, rfl, rfl, rfl⟩
  | _ => exact hr.elim

/-- Replays a `QuietCursorOK` cursor `q` as consecutive `beginSite`/`returnSite` pairs on any
registered lane, leaving `cells` and `public` unchanged and advancing `nextTicket` by `q.length`.
Used by `callerSerial_snoc_entry`. -/
theorem quiet_pairs_replay {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {lane : ResourceId p .lane} {tls : ThreadLocal p}
    {owner : Activation p} (howner : owner.lane = lane)
    {e : Entry sessionABI} (hleaf : e.resourceLeaf = false)
    (hsite : ∀ k a, code (.site k a) = siteEntryCode k a)
    {R : Resources code p}
    (hreg : R.cells.heap.read ⟨.lane, lane, .threadLocal⟩ = some tls)
    {parent : Option (Activation p)} {restStack : List (Saved code p)}
    {q : Cursor Generated.signature} {j : Nat}
    {s s_end : CursorState (code e).body.Frame} {hist : List (Label sessionABI p)}
    (hatom : ∀ i (hi : i < q.length), atom.event (hist.length + 2 * i) = some ⟨lane, [], .other⟩ ∧
      atom.event (hist.length + 2 * i + 1) = some ⟨lane, [], siteAction q[i]⟩)
    (hcur : QuietCursorOK tls q)
    (hpref : BodyPrefix (code e).body s (cursorEvents (reticket id j q)) s_end) :
    ∃ (labels : List (Label sessionABI p)) (s' : CursorState (code e).body.Frame),
      labels.length = 2 * q.length ∧
      (∀ l ∈ labels, l.activation = owner ∧ l.isABI = false ∧
        ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code e).body s' List.nil s_end ∧
      BoundaryReplay (sessionPublicOps p) atom hist
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s, false, []⟩ :: restStack)
          nextTicket := j }
        labels
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
          nextTicket := j + q.length } := by
  subst howner
  induction q generalizing j s hist with
  | nil =>
    exact ⟨[], s, rfl, (fun _ h => nomatch h), hpref, by simpa using BoundaryReplay.nil _ _⟩
  | cons r rs ih =>
    rcases r with ⟨k, a, v, t⟩
    simp only [reticket, cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, id_eq] at hpref
    obtain ⟨g, hEnter, hAfterEnter⟩ := BodyPrefix.split_enter hpref
    obtain ⟨s₁, hLeave, hTail⟩ := BodyPrefix.split_leave hAfterEnter
    have hcurHead : QuietCursorOK tls (List.cons ⟨k, a, v, t⟩ List.nil) := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hcur _ List.mem_cons_self
    have hcurTail : QuietCursorOK tls rs :=
      fun x hx => hcur x (List.mem_cons_of_mem _ hx)
    have hat0 := hatom 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hat0
    let l₁ : Label sessionABI p := ⟨owner, .beginSite ⟨j⟩ k a⟩
    let l₂ : Label sessionABI p := ⟨owner, .returnSite ⟨k, a, v, j⟩⟩
    let R₀ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane (⟨owner, parent, e, s, false, []⟩ :: restStack)
        nextTicket := j }
    let R₁ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane
          (Saved.start code ⟨owner.lane, ⟨j⟩⟩ (some owner) (.site k a) ::
            ⟨owner, parent, e, .waiting g j, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    let R₂ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane (⟨owner, parent, e, s₁, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    have hstep1 : BoundaryStep (sessionPublicOps p) atom hist R₀ l₁ R₁ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, ?_⟩
        · simpa [l₁, Label.action] using hat0.1
        · intro _ _ _ h; cases h
      · refine ⟨?_, ?_⟩
        · change BracketStep code owner j (Function.update R.stack owner.lane _ owner.lane)
            (some (.beginSite ⟨j⟩ k a)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          rw [Function.update_self, Function.update_self]
          exact .beginSite hleaf rfl hEnter
        · intro l hl
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]
    have hce := quietCursorOK_cellEffect (A := sessionABI) (owner := owner) (t' := j) (hreg) hcurHead (hist.length + 1)
    have hstep2 : BoundaryStep (sessionPublicOps p) atom (hist ++ [l₁]) R₁ l₂ R₂ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨?_, ⟨[], by simpa [List.length_append] using hce.1, ?_⟩, ?_⟩
        · change DrawAt R.cells.draws l₂ R.cells.draws
          unfold DrawAt; rw [hce.2.1]
        · have hact : l₂.action = siteAction ⟨k, a, v, t⟩ := siteAction_ticket_irrel j t
          simpa [l₂, hact, List.length_append] using hat0.2
        · intro _ _ _ h; cases h
      · refine ⟨?_, ?_⟩
        · change BracketStep code owner (j + 1) (Function.update R.stack owner.lane _ owner.lane)
            (some (.returnSite ⟨k, a, v, j⟩)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          rw [Function.update_self, Function.update_self]
          have hfin : FinishedFrom (code (.site k a)).body (.running (code (.site k a)).body.entry)
              (returnInputs ⟨k, a, v, j⟩) ((code (.site k a)).pack v) :=
            finishedFrom_entry_congr (hsite k a)
              (siteEntryCode_finished k a v j (quietCursorOK_bodySite_false hcurHead))
          exact .returnSite hce.2.2.1 hce.2.2.2 hfin hLeave (quietCursorOK_updateDrops hcurHead List.nil)
        · intro l hl
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]
    have hatTail : ∀ i (hi : i < rs.length),
        atom.event ((hist ++ [l₁, l₂]).length + 2 * i) = some ⟨owner.lane, [], .other⟩ ∧
        atom.event ((hist ++ [l₁, l₂]).length + 2 * i + 1) = some ⟨owner.lane, [], siteAction rs[i]⟩ := by
      intro i hi
      have hi' : i + 1 < (⟨k, a, v, t⟩ :: rs).length := Nat.succ_lt_succ hi
      have h := hatom (i + 1) hi'
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    obtain ⟨tailLabels, s', hlen, hmem, hpref', hrep⟩ := ih hcurTail hTail hatTail
    refine ⟨l₁ :: l₂ :: tailLabels, s', by simp [hlen]; omega, ?_, hpref', ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨rfl, rfl, fun _ h => by cases h⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨rfl, rfl, fun _ h => by cases h⟩
        · exact hmem l hl
    · have hrep' : BoundaryReplay (sessionPublicOps p) atom ((hist ++ [l₁]) ++ [l₂]) R₂ tailLabels
          { R with
            stack := Function.update R.stack owner.lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
            nextTicket := j + (rs.length + 1) } := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrep
      exact .cons hstep1 (.cons hstep2 hrep')

private theorem openCalls_append_nonABI {A : ABI} {p : Nat} (xs ls : List (Label A p))
    (h : ∀ l ∈ ls, l.isABI = false) :
    Leap.Statement.OpenCalls (xs ++ ls) = Leap.Statement.OpenCalls xs := by
  induction ls using List.reverseRecOn with
  | nil => simp
  | append_singleton ys l ih =>
    have hno := h l (by simp)
    rw [← List.append_assoc]
    unfold Leap.Statement.OpenCalls
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep : (match l.observation with
      | .enterABI c _ => (l.activation, c) :: Leap.Statement.OpenCalls (xs ++ ys)
      | .leaveABI .. | .leaveUnwoundABI .. =>
          (Leap.Statement.OpenCalls (xs ++ ys)).filter fun x => decide (x.1 ≠ l.activation)
      | _ => Leap.Statement.OpenCalls (xs ++ ys)) = Leap.Statement.OpenCalls (xs ++ ys) := by
      cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢
    change (match l.observation with
      | .enterABI c _ => (l.activation, c) :: Leap.Statement.OpenCalls (xs ++ ys)
      | .leaveABI .. | .leaveUnwoundABI .. =>
          (Leap.Statement.OpenCalls (xs ++ ys)).filter fun x => decide (x.1 ≠ l.activation)
      | _ => Leap.Statement.OpenCalls (xs ++ ys)) = _
    rw [hstep]
    exact ih (fun x hx => h x (List.mem_append_left _ hx))

private theorem openPublic_nonABI_fold {p : Nat} (acc : List (Activation p × ReceiverAccess))
    {ls : List (Label sessionABI p)} (h : ∀ l ∈ ls, l.isABI = false) :
    ls.foldl openPublicStep acc = acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    have hno := h l List.mem_cons_self
    have hstep : openPublicStep acc l = acc := by
      unfold openPublicStep
      cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢
    simp only [List.foldl_cons, hstep]
    exact ih acc (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem projectLeaveReturns_nonABI {p : Nat} {ls : List (Label sessionABI p)}
    (h : ∀ l ∈ ls, l.isABI = false) : projectLeaveReturns ls = [] := by
  unfold projectLeaveReturns
  rw [List.filterMap_eq_nil_iff]
  intro l hl
  have hno := h l hl
  cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢

private theorem sessionArgsAt_uses_present {st : HostState} {c : Call} {args : SessionArgs c}
    (hargs : sessionArgsAt st c = some args) {h : SessionDrop} {u : Leap.Statement.Use}
    (hmem : (h, u) ∈ sessionUses c) :
    match h with
    | .input i => st.inputs i ≠ none
    | .token t => st.tokens t ≠ none := by
  cases c with
  | newInput _ => simp [sessionUses] at hmem
  | commitCheckpoint iid tid =>
    simp only [sessionUses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
  | rollbackCheckpoint iid tid =>
    simp only [sessionUses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
    · intro hnone; simp [sessionArgsAt, hnone] at hargs
  | _ =>
    simp only [sessionUses, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _⟩ := hmem
    intro hnone
    simp [sessionArgsAt, hnone] at hargs

private theorem live_append_call {p : Nat} {log labels : List (Label sessionABI p)}
    {owner : Activation p} {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {h : SessionDrop}
    (hlive : Leap.Statement.Live sessionDiscipline log h)
    (hlabels : ∀ l ∈ labels, l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d)
    (hnotMoved : (h, Leap.Statement.Use.moved) ∉ sessionUses c) :
    Leap.Statement.Live sessionDiscipline
      (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) h := by
  obtain ⟨pre, l, post, rfl, hret, hpost⟩ := hlive
  refine ⟨pre, l, post ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩]),
    by simp [List.append_assoc], hret, ?_⟩
  intro l' hl'
  rcases List.mem_append.mp hl' with hl' | hl'
  · exact hpost l' hl'
  · rcases List.mem_cons.mp hl' with rfl | hl'
    · refine ⟨by simp, fun c' args' hobs => ?_⟩
      cases hobs
      exact hnotMoved
    · rcases List.mem_append.mp hl' with hl' | hl'
      · have ⟨hnoAbi, hnoDrop⟩ := hlabels l' hl'
        refine ⟨hnoDrop h, fun c' args' hobs => ?_⟩
        simp [Label.isABI, hobs] at hnoAbi
      · simp only [List.mem_singleton] at hl'
        subst hl'
        exact ⟨by simp, fun _ _ hobs => by cases hobs⟩

private theorem sessionLeaveState_live {p : Nat} {st post : HostState}
    {log labels : List (Label sessionABI p)}
    {owner : Activation p} {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret}
    (hargs : sessionArgsAt st c = some args)
    (hleave : sessionLeaveState st c args ret out = some post)
    (hlabels : ∀ l ∈ labels, l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d)
    (hIn : ∀ i, st.inputs i ≠ none → Leap.Statement.Live sessionDiscipline log (.input i))
    (hTk : ∀ t, st.tokens t ≠ none → Leap.Statement.Live sessionDiscipline log (.token t)) :
    (∀ i, post.inputs i ≠ none →
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) (.input i)) ∧
    (∀ t, post.tokens t ≠ none →
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) (.token t)) := by
  have hretLive : ∀ h ∈ sessionReturned c ret,
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) h := by
    intro h hh
    refine ⟨log ++ ⟨owner, .enterABI c args⟩ :: labels, ⟨owner, .leaveABI c args ret out⟩, [],
      by simp [List.append_assoc], ⟨c, args, ret, out, rfl, hh⟩, fun _ h => nomatch h⟩
  have hnoMoveInput : ∀ i, (SessionDrop.input i, Leap.Statement.Use.moved) ∉ sessionUses c := by
    intro i; cases c <;> simp [sessionUses]
  have hkeepIn : ∀ i iid inp', post.inputs = setKey st.inputs iid (some inp') →
      (SessionDrop.input iid, Leap.Statement.Use.exclusive) ∈ sessionUses c →
      post.inputs i ≠ none →
      Leap.Statement.Live sessionDiscipline
        (log ++ ⟨owner, .enterABI c args⟩ :: (labels ++ [⟨owner, .leaveABI c args ret out⟩])) (.input i) := by
    intro i iid inp' hpi huse hi
    apply live_append_call (hIn i _) hlabels (hnoMoveInput i)
    by_cases hEq : i = iid
    · subst hEq
      exact sessionArgsAt_uses_present hargs huse
    · rw [hpi] at hi; simpa [setKey, hEq] using hi
  constructor
  · intro i hi
    cases c with
    | newInput _ =>
      simp only [sessionLeaveState] at hleave
      split at hleave
      · rename_i hretEq
        cases hleave
        by_cases hEq : i = st.nextInputId
        · subst hEq; subst hretEq
          exact hretLive (.input _) (by simp [sessionReturned])
        · exact live_append_call (hIn i (by simpa [setKey, hEq] using hi)) hlabels (hnoMoveInput i)
      · cases hleave
    | inspect _ _ =>
      cases hleave
      exact live_append_call (hIn i hi) hlabels (hnoMoveInput i)
    | checkpoint iid =>
      rcases out with ⟨inp', rawRet⟩
      cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at hleave
      · split at hleave
        · cases hleave; exact hkeepIn i iid inp' rfl (by simp [sessionUses]) hi
        · cases hleave
      · cases hleave
      · cases hleave
      · split at hleave
        · cases hleave; exact hkeepIn i iid inp' rfl (by simp [sessionUses]) hi
        · cases hleave
    | commitCheckpoint iid tid =>
      cases ret with
      | Ok u =>
        cases u; simp only [sessionLeaveState] at hleave
        split at hleave
        · split at hleave
          · cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
          · cases hleave
        · cases hleave
      | Err _ =>
        cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
    | rollbackCheckpoint iid tid =>
      cases ret with
      | Ok u =>
        cases u; simp only [sessionLeaveState] at hleave
        split at hleave
        · split at hleave
          · cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
          · cases hleave
        · cases hleave
      | Err _ =>
        cases hleave; exact hkeepIn i iid out rfl (by simp [sessionUses]) hi
    | _ =>
      cases hleave; exact hkeepIn i _ out rfl (by simp [sessionUses]) hi
  · intro t ht
    cases c with
    | newInput _ =>
      simp only [sessionLeaveState] at hleave
      split at hleave
      · cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
      · cases hleave
    | inspect _ _ =>
      cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
    | checkpoint iid =>
      rcases out with ⟨inp', rawRet⟩
      cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at hleave
      · split at hleave
        · rename_i hretEq
          cases hleave
          by_cases hEq : t = (st.nextTokenEvent, 0)
          · subst hEq; subst hretEq
            exact hretLive (.token _) (by simp [sessionReturned])
          · exact live_append_call (hTk t (by simp [setKey, hretEq, hEq] at ht; exact ht)) hlabels (by simp [sessionUses])
        · cases hleave
      · cases hleave
      · cases hleave
      · split at hleave
        · cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
        · cases hleave
    | commitCheckpoint iid tid =>
      cases ret with
      | Ok u =>
        cases u; simp only [sessionLeaveState] at hleave
        split at hleave
        · split at hleave
          · cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
          · cases hleave
        · cases hleave
      | Err _ =>
        cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])
    | rollbackCheckpoint iid tid =>
      have hrb : post.tokens = setKey st.tokens tid none := by
        cases ret with
        | Ok u =>
          cases u; simp only [sessionLeaveState] at hleave
          split at hleave
          · split at hleave
            · cases hleave; rfl
            · cases hleave
          · cases hleave
        | Err _ => cases hleave; rfl
      have hne : t ≠ tid := by
        intro hEq; subst hEq; rw [hrb] at ht; simp [setKey] at ht
      have hst : st.tokens t ≠ none := by rw [hrb] at ht; simpa [setKey, hne] using ht
      exact live_append_call (hTk t hst) hlabels (by simp [sessionUses, hne])
    | _ =>
      cases hleave; exact live_append_call (hTk t ht) hlabels (by simp [sessionUses])

theorem prefix_append_cases {α : Type _} {xs ys pre : List α} {l : α}
    (h : pre ++ [l] <+: xs ++ ys) :
    (pre ++ [l] <+: xs) ∨ ∃ mid, pre = xs ++ mid ∧ mid ++ [l] <+: ys := by
  obtain ⟨rest, hEq⟩ := h
  by_cases hlt : pre.length < xs.length
  · left
    have hlen : (pre ++ [l]).length ≤ xs.length := by simp; omega
    have h2 : pre ++ [l] = xs.take (pre ++ [l]).length := by
      have hEq1 : (pre ++ [l]) ++ rest = xs ++ ys := by simpa [List.append_assoc] using hEq
      have := congrArg (List.take (pre ++ [l]).length) hEq1
      rw [List.take_left, List.take_append_of_le_length hlen] at this
      exact this
    refine ⟨xs.drop (pre ++ [l]).length, ?_⟩
    have h3 : (pre ++ [l]) ++ xs.drop (pre ++ [l]).length = xs.take (pre ++ [l]).length ++ xs.drop (pre ++ [l]).length := by
      rw [← h2]
    exact h3.trans (List.take_append_drop _ xs)
  · right
    have hle : xs.length ≤ pre.length := Nat.le_of_not_lt hlt
    have hxs : pre.take xs.length = xs := by
      have := congrArg (List.take xs.length) hEq
      rw [List.append_assoc, List.take_append_of_le_length hle, List.take_left] at this
      exact this
    have hpre : pre = xs ++ pre.drop xs.length := by
      conv_lhs => rw [← List.take_append_drop xs.length pre]
      rw [hxs]
    refine ⟨pre.drop xs.length, hpre, rest, ?_⟩
    have hEq' : xs ++ (pre.drop xs.length ++ [l] ++ rest) = xs ++ ys := by
      rw [hpre] at hEq
      simpa [List.append_assoc] using hEq
    exact List.append_cancel_left hEq'

/-- The event of a serial call from state `st`: no caller drops between calls, limits are `st`'s,
and `installedDelta` carries the declarations installed by the call (empty for non-declare calls). -/
def serialEvent (st : HostState) (c : Call) (ret : CallReturn c) (post : HostState)
    (installedDelta : List (U32 × Kernel.env.Decl) := []) : CallEvent :=
  ⟨c, st, ret, post, ⟨[], [], st.limits, installedDelta, []⟩⟩

private theorem hostFrameBetween_serialEvent (st : HostState) (c : Call)
    (delta : List (U32 × Kernel.env.Decl)) :
    @HostFrameBetween c st (@HostObs.mk c List.nil List.nil st.limits delta List.nil) st :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Convenience abbreviation: `sessionEntryCode c args` evaluates on `q` to `(ret, out)` with
`QuietCursorOK tls q`. Uniform across both `Body.lift` (`q = []`) and generated cores. -/
def QuietEntryEval {p : Nat} (tls : ThreadLocal p) (c : Call)
    (args : SessionArgs c) (ret : CallReturn c) (out : SessionWriteback c args ret) : Prop :=
  ∃ q : Cursor Generated.signature,
    let entry := sessionEntryCode c args
    entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨ret, out⟩, []) ∧
    QuietCursorOK tls q

/-- Shared single-ABI suffix assembly for extending a `CallerSerial` runtime: given a
`BoundaryReplay` for `l_enter :: (mid ++ [l_leave])` whose interior `mid` labels are non-ABI,
non-`dropPublic`, and never share `j0` on another lane, constructs the full replay,
`WellBehavedCaller`, `ExecToConcurrent`, `SerialLog`, and empty open-call/public/no-unwind
invariants on the appended log. -/
private theorem extendRuntime_of_suffix {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {post : HostState} {delta : List (U32 × Kernel.env.Decl)}
    (hret : RetainedFrame (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out))
    (hargs : sessionArgsAt (endState pref) c = some args)
    {atom' : AtomicExecution σ.p}
    (hatomOld : ∀ pos < σ.log.length, atom'.event pos = σ.atom.event pos)
    (hatomSrc : atom'.source = σ.atom.source)
    {mid : List (Label sessionABI σ.p)} {R_final : Resources σ.code σ.p}
    (hmidNoAbi : ∀ l ∈ mid, l.isABI = false)
    (hmidNoDrop : ∀ l ∈ mid, ∀ d, l.observation ≠ .dropPublic d)
    (hmidTk : ∀ l ∈ mid, l.activation.ticket = ⟨σ.now.nextTicket⟩ →
      l.activation = ⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩)
    (hrepSuffix : BoundaryReplay (sessionPublicOps σ.p) atom' σ.log σ.now
      (⟨⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩, .enterABI c args⟩ ::
        (mid ++ [⟨⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩, .leaveABI c args ret out⟩])) R_final) :
    let suffix : List (Label sessionABI σ.p) :=
      ⟨⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩, .enterABI c args⟩ ::
        (mid ++ [⟨⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩, .leaveABI c args ret out⟩])
    ∃ (hrep : BoundaryReplay (sessionPublicOps σ.p) atom' List.nil σ.base (σ.log ++ suffix) R_final)
      (hcaller : Leap.Statement.WellBehavedCaller sessionDiscipline (σ.log ++ suffix)),
      ExecToConcurrent b (pref ++ [serialEvent (endState pref) c ret post delta])
        { p := σ.p, code := σ.code, atom := atom', base := σ.base, now := R_final,
          log := σ.log ++ suffix, replay := hrep, start := σ.start, pinned := σ.pinned,
          caller := hcaller } ∧
      SerialLog (σ.log ++ suffix) ∧
      OpenPublic (σ.log ++ suffix) = [] ∧
      Leap.Statement.OpenCalls (σ.log ++ suffix) = [] ∧
      (∀ l ∈ σ.log ++ suffix, ∀ c' args', l.observation ≠ .leaveUnwoundABI c' args') := by
  let ev := serialEvent (endState pref) c ret post delta
  let j0 := σ.now.nextTicket
  let owner : Activation σ.p := ⟨hs.lane₀, ⟨j0⟩⟩
  let l_enter : Label sessionABI σ.p := ⟨owner, .enterABI c args⟩
  let l_leave : Label sessionABI σ.p := ⟨owner, .leaveABI c args ret out⟩
  let suffix : List (Label sessionABI σ.p) := l_enter :: (mid ++ [l_leave])
  have hrepOld : BoundaryReplay (sessionPublicOps σ.p) atom' List.nil σ.base σ.log σ.now := by
    refine boundaryReplay_atom_congr (fun pos _ h2 => ?_) σ.replay
    simp only [List.length_nil, Nat.zero_add] at h2
    exact ⟨(hatomOld pos h2).symm, congrFun hatomSrc.symm pos⟩
  have hrepAll : BoundaryReplay (sessionPublicOps σ.p) atom' List.nil σ.base (σ.log ++ suffix) R_final :=
    hrepOld.append (by simpa using hrepSuffix)
  have hOpenCallsMid : Leap.Statement.OpenCalls (σ.log ++ l_enter :: mid) = [(owner, c)] := by
    have hsplit : σ.log ++ l_enter :: mid = (σ.log ++ [l_enter]) ++ mid := by simp [List.append_assoc]
    rw [hsplit, openCalls_append_nonABI _ _ hmidNoAbi]
    have hstep : Leap.Statement.OpenCalls (σ.log ++ [l_enter]) = (owner, c) :: Leap.Statement.OpenCalls σ.log := by
      unfold Leap.Statement.OpenCalls; rw [List.foldl_append]; rfl
    rw [hstep, hs.openCallsEmpty]; rfl
  have hOpenCallsFinal : Leap.Statement.OpenCalls (σ.log ++ suffix) = [] := by
    have hsplit : σ.log ++ suffix = (σ.log ++ l_enter :: mid) ++ [l_leave] := by simp [suffix, List.append_assoc]
    rw [hsplit]
    have hstep : Leap.Statement.OpenCalls ((σ.log ++ l_enter :: mid) ++ [l_leave]) =
        (Leap.Statement.OpenCalls (σ.log ++ l_enter :: mid)).filter (fun x => decide (x.1 ≠ owner)) := by
      unfold Leap.Statement.OpenCalls; rw [List.foldl_append]; rfl
    rw [hstep, hOpenCallsMid]
    change List.filter (fun x : Activation σ.p × Call => decide (x.1 ≠ owner)) ([(owner, c)]) = []
    simp
  have hOpenPubMid : OpenPublic (σ.log ++ l_enter :: mid) = [(owner, receiverAccess c)] := by
    rw [OpenPublic_append]
    simp only [hs.openEmpty, List.foldl_cons, openPublicStep, l_enter]
    exact openPublic_nonABI_fold [(owner, receiverAccess c)] hmidNoAbi
  have hOpenPubFinal : OpenPublic (σ.log ++ suffix) = [] := by
    have hsplit : σ.log ++ suffix = (σ.log ++ l_enter :: mid) ++ [l_leave] := by simp [suffix, List.append_assoc]
    rw [hsplit, OpenPublic_append, hOpenPubMid]
    simp [openPublicStep, l_leave]
  have hSplitPref : ∀ (pre : List (Label sessionABI σ.p)) (l : Label sessionABI σ.p),
      pre ++ [l] <+: σ.log ++ suffix →
      (pre ++ [l] <+: σ.log) ∨
      (pre = σ.log ∧ l = l_enter) ∨
      (l ∈ mid ∧ ∃ m, pre = σ.log ++ l_enter :: m) ∨
      (pre = σ.log ++ l_enter :: mid ∧ l = l_leave) := by
    intro pre l hpref
    rcases prefix_append_cases hpref with h1 | ⟨m0, rfl, h2⟩
    · exact .inl h1
    · cases m0 with
      | nil =>
        obtain ⟨rest, hEq⟩ := h2
        simp only [List.nil_append, List.cons_append, suffix, List.cons.injEq] at hEq
        exact .inr (.inl ⟨by simp, hEq.1⟩)
      | cons x xs =>
        obtain ⟨rest, hEq⟩ := h2
        simp only [List.cons_append, suffix, List.cons.injEq] at hEq
        obtain ⟨rfl, htail⟩ := hEq
        rcases prefix_append_cases (xs := mid) (ys := [l_leave]) ⟨rest, htail⟩ with h3 | ⟨m', rfl, h4⟩
        · obtain ⟨r3, hr3⟩ := h3
          have hlmem : l ∈ mid := by rw [← hr3]; simp
          exact .inr (.inr (.inl ⟨hlmem, xs, rfl⟩))
        · cases m' with
          | nil =>
            obtain ⟨r4, hr4⟩ := h4
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr4
            exact .inr (.inr (.inr ⟨by simp, hr4.1⟩))
          | cons y ys =>
            have hle := h4.length_le
            simp at hle
  have hBorrow : Leap.Statement.CallerBorrowing sessionDiscipline (σ.log ++ suffix) := by
    constructor
    · intro pre l hpref c' args' hobs
      rcases hSplitPref pre l hpref with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.caller.1.1 pre l h1 c' args' hobs
      · cases hobs
        refine ⟨(fun act c0 hmem => by rw [hs.openCallsEmpty] at hmem; cases hmem), fun h u hu => ?_⟩
        refine ⟨?_, fun act c0 hmem => by rw [hs.openCallsEmpty] at hmem; cases hmem⟩
        have hpres := sessionArgsAt_uses_present hargs hu
        cases h with
        | input i => exact hs.liveInputs i hpres
        | token t => exact hs.liveTokens t hpres
      · have := hmidNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
    · intro pre l hpref h hobs
      rcases hSplitPref pre l hpref with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.caller.1.2 pre l h1 h hobs
      · cases hobs
      · exact absurd hobs (hmidNoDrop l hlmem h)
      · cases hobs
  have hPairing : Leap.Statement.CallReturnPairing (σ.log ++ suffix) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pre l hpref c' args' ret' out' hobs
      rcases hSplitPref pre l hpref with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨rfl, rfl⟩
      · exact σ.caller.2.1.1 pre l h1 c' args' ret' out' hobs
      · cases hobs
      · have := hmidNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
        refine ⟨by rw [hOpenCallsMid]; exact List.mem_cons_self,
          σ.log, mid, rfl, fun l' hl' _ => hmidNoAbi l' hl'⟩
    · intro pre l hpref habi pre' l' hpref' htk
      rcases hSplitPref pre l hpref with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨rfl, rfl⟩
      · exact σ.caller.2.1.2.1 pre l h1 habi pre' l' hpref' htk
      · obtain ⟨r', hr'⟩ := hpref'
        have hl'mem : l' ∈ σ.log := by rw [← hr']; simp
        have hlt := hs.ticketsBelow l' hl'mem
        have : l'.activation.ticket.serial = j0 := congrArg ResourceId.serial htk
        omega
      · rw [hmidNoAbi l hlmem] at habi; cases habi
      · obtain ⟨r', hr'⟩ := hpref'
        have hl'mem : l' ∈ σ.log ++ l_enter :: mid := by rw [← hr']; simp
        rcases List.mem_append.mp hl'mem with hlog | hrest
        · have hlt := hs.ticketsBelow l' hlog
          have : l'.activation.ticket.serial = j0 := congrArg ResourceId.serial htk
          omega
        · rcases List.mem_cons.mp hrest with rfl | hlab
          · rfl
          · exact congrArg Activation.lane (hmidTk l' hlab htk)
    · intro pre l hpref c' args' hobs
      rcases hSplitPref pre l hpref with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.caller.2.1.2.2 pre l h1 c' args' hobs
      · cases hobs
      · have := hmidNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
  have hNoUnw : ∀ l ∈ σ.log ++ suffix, ∀ c' args', l.observation ≠ .leaveUnwoundABI c' args' := by
    intro l hl c' args' hobs
    rcases List.mem_append.mp hl with hlog | hsuf
    · exact hs.noUnwind l hlog c' args' hobs
    · rcases List.mem_cons.mp hsuf with rfl | hsuf
      · cases hobs
      · rcases List.mem_append.mp hsuf with hlab | hlv
        · have := hmidNoAbi l hlab; simp [Label.isABI, hobs] at this
        · simp only [List.mem_singleton] at hlv; subst hlv; cases hobs
  have hNoReuse : Leap.Statement.NoReuseAfterUnwind sessionDiscipline (σ.log ++ suffix) := by
    intro pre l post' hEq c' args' hobs
    exact absurd hobs (hNoUnw l (by rw [hEq]; simp) c' args')
  have hSerialLog : SerialLog (σ.log ++ suffix) := by
    intro pre l hpref c' args' hobs
    rcases hSplitPref pre l hpref with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
    · exact hs.serial.2 pre l h1 c' args' hobs
    · exact hs.openEmpty
    · have := hmidNoAbi l hlmem; simp [Label.isABI, hobs] at this
    · cases hobs
  have hprojSuffix : projectLeaveReturns suffix = [⟨c, ret⟩] := by
    have h1 : projectLeaveReturns mid = [] := projectLeaveReturns_nonABI hmidNoAbi
    unfold projectLeaveReturns at h1 ⊢
    simp [suffix, List.filterMap_append, h1, l_enter, l_leave]
  have hprojAll : (pref ++ [ev]).map (fun e => (⟨e.call, e.ret⟩ : (c : Call) × CallReturn c)) =
      projectLeaveReturns (σ.log ++ suffix) := by
    rw [List.map_append, List.map_singleton, hs.serial.1.2.1]
    change projectLeaveReturns σ.log ++ [⟨c, ret⟩] = projectLeaveReturns (σ.log ++ suffix)
    unfold projectLeaveReturns at hprojSuffix ⊢
    rw [List.filterMap_append]; exact congrArg (projectLeaveReturns σ.log ++ ·) hprojSuffix.symm
  have hcaller : Leap.Statement.WellBehavedCaller sessionDiscipline (σ.log ++ suffix) :=
    ⟨hBorrow, hPairing, hNoReuse⟩
  let σ' : ConcurrentRuntime :=
    { p := σ.p, code := σ.code, atom := atom', base := σ.base, now := R_final,
      log := σ.log ++ suffix, replay := hrepAll, start := σ.start, pinned := σ.pinned,
      caller := hcaller }
  have hExecConc : ExecToConcurrent b (pref ++ [ev]) σ' := by
    refine ⟨hs.serial.1.1, hprojAll, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · have hgetk : (pref ++ [ev])[k]'(by simp; omega) = pref[k]'hlt := List.getElem_append_left hlt
      have htakek : (pref ++ [ev]).take k = pref.take k := List.take_append_of_le_length (Nat.le_of_lt hlt)
      obtain ⟨hfb, ownk, priork, innerk, laterk, argsk, outk, hlogk, hlenk, hretk⟩ := hs.serial.1.2.2 k hlt
      dsimp only
      generalize hEvk : (pref ++ [ev])[k]'(by simp; omega) = evk
      rw [hgetk] at hEvk; subst hEvk; rw [htakek]
      refine ⟨hfb, ownk, priork, innerk, laterk ++ suffix, argsk, outk, ?_, hlenk, hretk⟩
      change σ.log ++ suffix = _
      rw [hlogk]; simp [List.append_assoc]
    · have hgetn : (pref ++ [ev])[pref.length]'(by simp) = ev := by simp
      have htaken : (pref ++ [ev]).take pref.length = pref := List.take_left
      dsimp only
      generalize hEvn : (pref ++ [ev])[pref.length]'(by simp) = evn
      rw [hgetn] at hEvn; subst hEvn; rw [htaken]
      refine ⟨hostFrameBetween_serialEvent (endState pref) c delta,
        owner, σ.log, mid, [], args, out, rfl, ?_, hret⟩
      have h1 : projectLeaveReturns mid = [] := projectLeaveReturns_nonABI hmidNoAbi
      have h2 : projectLeaveReturns (σ.log ++ l_enter :: mid) = projectLeaveReturns σ.log := by
        unfold projectLeaveReturns at h1 ⊢
        rw [List.filterMap_append, List.filterMap_cons]
        change (σ.log.filterMap _) ++ (mid.filterMap _) = _
        rw [h1, List.append_nil]
      change (projectLeaveReturns (σ.log ++ l_enter :: mid)).length = pref.length
      rw [h2, ← hs.serial.1.2.1, List.length_map]
  exact ⟨hrepAll, hcaller, hExecConc, hSerialLog, hOpenPubFinal, hOpenCallsFinal, hNoUnw⟩

/-- Appends one quiet serial call event `ev = serialEvent (endState pref) c ret post delta`
(evaluated directly by `QuietEntryEval` with no worker dispatch) to a `CallerSerial` runtime,
updating `atom` only at positions `≥ σ.log.length` and keeping `cells` unchanged and all lanes
idle. -/
theorem callerSerial_snoc_entry {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {post : HostState}
    {delta : List (U32 × Kernel.env.Decl)}
    (hargs : sessionArgsAt (endState pref) c = some args)
    (hleave : sessionLeaveState (endState pref) c args ret out = some post)
    (hret : RetainedFrame (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out))
    (heval : QuietEntryEval hs.tls₀ c args ret out) :
    ∃ (σ' : ConcurrentRuntime), Nonempty (CallerSerial b (pref ++ [serialEvent (endState pref) c ret post delta]) σ') := by
  obtain ⟨q, hEvalSess, hcur⟩ := heval
  let ev := serialEvent (endState pref) c ret post delta
  let n0 := σ.log.length
  let j0 := σ.now.nextTicket
  let owner : Activation σ.p := ⟨hs.lane₀, ⟨j0⟩⟩
  let l_enter : Label sessionABI σ.p := ⟨owner, .enterABI c args⟩
  let l_leave : Label sessionABI σ.p := ⟨owner, .leaveABI c args ret out⟩
  -- 1. Extract the reticketed BodyPrefix directly from QuietEntryEval
  have hEvalCode : (σ.code (.abi c args)).body.eval (σ.code (.abi c args)).body.entry q =
      .ok ((σ.code (.abi c args)).pack ⟨ret, out⟩, List.nil) :=
    entryEval_congr (σ.pinned.abi c args) hEvalSess
  obtain ⟨last, hpref0, hdone⟩ := Body.finished_of_eval hEvalCode
  have hpref : BodyPrefix (σ.code (.abi c args)).body (.running (σ.code (.abi c args)).body.entry)
      (cursorEvents (reticket id (j0 + 1) q)) (.running last) := by
    have hrt := BodyPrefix.retick hpref0 id (j0 + 1)
    rw [retickEvents_cursorEvents] at hrt
    simpa [retickState] using hrt
  -- 2. Extend atom at positions ≥ n0
  let atom' : AtomicExecution σ.p :=
    { event := fun pos =>
        if pos < n0 then σ.atom.event pos
        else if pos = n0 then some ⟨hs.lane₀, [], .other⟩
        else if pos < n0 + 1 + 2 * q.length then
          let d := pos - (n0 + 1)
          if d % 2 = 0 then some ⟨hs.lane₀, [], .other⟩
          else if hi : d / 2 < q.length then some ⟨hs.lane₀, [], siteAction q[d / 2]⟩
          else none
        else if pos = n0 + 1 + 2 * q.length then some ⟨hs.lane₀, [], .other⟩
        else none
      initial := σ.atom.initial
      source := σ.atom.source
      modificationBefore := σ.atom.modificationBefore }
  -- 3. Replay enterABI
  let R_mid : Resources σ.code σ.p :=
    { σ.now with
      stack := Function.update σ.now.stack hs.lane₀ ([Saved.start σ.code owner none (.abi c args)])
      nextTicket := j0 + 1 }
  have hstepEnter : BoundaryStep (sessionPublicOps σ.p) atom' σ.log σ.now l_enter R_mid := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hs.tls₀.limits, ?_, ?_⟩
      · simp [WorkerHeap.declaring, l_enter, owner, hs.lane₀Reg]
      · dsimp only [sessionPublicOps, R_mid]
        rw [hs.pubEq, hargs]
        split
        · rfl
        · contradiction
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simp [atom', n0, l_enter, owner, Label.action]
    · refine ⟨?_, ?_⟩
      · change BracketStep σ.code owner j0 (σ.now.stack hs.lane₀) (some (.enter c args))
          (j0 + 1) (Function.update σ.now.stack hs.lane₀ _ hs.lane₀)
        rw [hs.allIdle hs.lane₀, Function.update_self]
        exact .enter rfl
      · intro l hl
        change Function.update σ.now.stack hs.lane₀ _ l = σ.now.stack l
        exact Function.update_of_ne hl _ _
  -- 4. Replay the quiet site pairs via quiet_pairs_replay
  have hatPairs : ∀ i (hi : i < q.length),
      atom'.event ((σ.log ++ [l_enter]).length + 2 * i) = some ⟨hs.lane₀, [], .other⟩ ∧
      atom'.event ((σ.log ++ [l_enter]).length + 2 * i + 1) = some ⟨hs.lane₀, [], siteAction q[i]⟩ := by
    intro i hi
    have hlen1 : (σ.log ++ [l_enter]).length = n0 + 1 := by simp [n0]
    rw [hlen1]
    constructor
    · have h1 : ¬ (n0 + 1 + 2 * i < n0) := by omega
      have h2 : ¬ (n0 + 1 + 2 * i = n0) := by omega
      have h3 : n0 + 1 + 2 * i < n0 + 1 + 2 * q.length := by omega
      have h4 : (n0 + 1 + 2 * i - (n0 + 1)) % 2 = 0 := by omega
      dsimp only [atom']
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h4]
    · have h1 : ¬ (n0 + 1 + 2 * i + 1 < n0) := by omega
      have h2 : ¬ (n0 + 1 + 2 * i + 1 = n0) := by omega
      have h3 : n0 + 1 + 2 * i + 1 < n0 + 1 + 2 * q.length := by omega
      have h4 : ¬ ((n0 + 1 + 2 * i + 1 - (n0 + 1)) % 2 = 0) := by omega
      have h5 : (n0 + 1 + 2 * i + 1 - (n0 + 1)) / 2 = i := by omega
      dsimp only [atom']
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4]
      rw [dite_eq_left (by omega)]
      have hget : q[(n0 + 1 + 2 * i + 1 - (n0 + 1)) / 2]'(by omega) = q[i]'hi := by
        congr 1
      rw [hget]
  obtain ⟨labels, s', hlabelsLen, hlabelsProp, hprefEnd, hrepPairs⟩ :=
    quiet_pairs_replay (atom := atom') (lane := hs.lane₀) (tls := hs.tls₀) (owner := owner) rfl
      (e := .abi c args) rfl hs.siteCode (R := σ.now) hs.lane₀Reg (parent := none) (restStack := [])
      (q := q) (j := j0 + 1) (hist := σ.log ++ [l_enter]) hatPairs hcur hpref
  -- 5. Replay leaveABI
  let R_beforeLeave : Resources σ.code σ.p :=
    { σ.now with
      stack := Function.update σ.now.stack hs.lane₀ ([⟨owner, none, .abi c args, s', false, []⟩])
      nextTicket := j0 + 1 + q.length }
  let R_final : Resources σ.code σ.p :=
    { σ.now with
      «public» := post
      nextTicket := j0 + 1 + q.length }
  have hstepLeave : BoundaryStep (sessionPublicOps σ.p) atom' ((σ.log ++ [l_enter]) ++ labels)
      R_beforeLeave l_leave R_final := by
    refine ⟨?_, ?_, ?_⟩
    · change sessionLeaveState σ.now.public c args ret out = some post
      rw [hs.pubEq, hleave]
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by dsimp only [l_leave] at h; cases h⟩
      have hlenL : ((σ.log ++ [l_enter]) ++ labels).length = n0 + 1 + 2 * q.length := by
        simp [n0, hlabelsLen]; omega
      rw [hlenL]
      have h1 : ¬ (n0 + 1 + 2 * q.length < n0) := by omega
      have h2 : ¬ (n0 + 1 + 2 * q.length = n0) := by omega
      have h3 : ¬ (n0 + 1 + 2 * q.length < n0 + 1 + 2 * q.length) := by omega
      dsimp only [atom', l_leave, owner, Label.action]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
    · refine ⟨?_, ?_⟩
      · change BracketStep σ.code owner (j0 + 1 + q.length)
          (Function.update σ.now.stack hs.lane₀ _ hs.lane₀)
          (some (.leave c args ret out)) (j0 + 1 + q.length) (σ.now.stack hs.lane₀)
        rw [Function.update_self, hs.allIdle hs.lane₀]
        exact .leave ⟨last, hprefEnd, hdone⟩
      · intro l hl
        change σ.now.stack l = Function.update σ.now.stack hs.lane₀ _ l
        exact (Function.update_of_ne hl _ _).symm
  -- 6. Assemble the extended ConcurrentRuntime via the shared suffix theorem
  have hlabelsNoAbi : ∀ l ∈ labels, l.isABI = false := fun l hl => (hlabelsProp l hl).2.1
  have hlabelsNoDrop : ∀ l ∈ labels, ∀ d, l.observation ≠ .dropPublic d := fun l hl => (hlabelsProp l hl).2.2
  have hlabelsAct : ∀ l ∈ labels, l.activation = owner := fun l hl => (hlabelsProp l hl).1
  obtain ⟨hrepAll, hcaller, hExecConc, hSerialLog, hOpenPubFinal, hOpenCallsFinal, hNoUnw⟩ :=
    extendRuntime_of_suffix hs hret hargs (atom' := atom')
      (fun pos hpos => by dsimp only [atom', n0]; rw [ite_eq_left hpos]) rfl
      hlabelsNoAbi hlabelsNoDrop (fun l hl _ => hlabelsAct l hl)
      (.cons hstepEnter (hrepPairs.append (.cons hstepLeave (.nil _ _))))
  let σ' : ConcurrentRuntime :=
    { p := σ.p, code := σ.code, atom := atom', base := σ.base, now := R_final,
      log := σ.log ++ l_enter :: (labels ++ [l_leave]), replay := hrepAll, start := σ.start,
      pinned := σ.pinned, caller := hcaller }
  have hEndPost : endState (pref ++ [ev]) = post := by
    simp [endState, ev, serialEvent]
  have hLivePost := sessionLeaveState_live (owner := owner) hargs hleave
    (fun l hl => ⟨hlabelsNoAbi l hl, hlabelsNoDrop l hl⟩) hs.liveInputs hs.liveTokens
  have hTickets : ∀ l ∈ σ'.log, l.activation.ticket.serial < σ'.now.nextTicket := by
    intro l hl
    rcases List.mem_append.mp hl with hlog | hsuf
    · have hlt := hs.ticketsBelow l hlog
      change l.activation.ticket.serial < j0 + 1 + q.length
      omega
    · rcases List.mem_cons.mp hsuf with rfl | hsuf
      · change j0 < j0 + 1 + q.length; omega
      · rcases List.mem_append.mp hsuf with hlab | hlv
        · rw [hlabelsAct l hlab]; change j0 < j0 + 1 + q.length; omega
        · simp only [List.mem_singleton] at hlv; subst hlv
          change j0 < j0 + 1 + q.length; omega
  exact ⟨σ', ⟨⟨⟨hExecConc, hSerialLog⟩, hs.lane₀, hs.tls₀, hs.tls₀Init, hs.cellsEq, hs.lane₀Reg,
    hOpenPubFinal, hOpenCallsFinal, hEndPost.symm, hTickets,
    fun i hi => hLivePost.1 i (hEndPost ▸ hi),
    fun t ht => hLivePost.2 t (hEndPost ▸ ht),
    hNoUnw, hs.siteCode, hs.threadCode, hs.allIdle⟩⟩⟩

/-! ### Concrete step evaluations for the two `NonVacuous` witness runs -/

/-- Extracted `Str` for `"D"`. -/
theorem strD_fits : ("D" : String).toUTF8.size ≤ Usize.max := by
  have : ("D" : String).toUTF8.size = 1 := by decide
  rw [this]; scalar_tac

def strD : Str :=
  stringToStr "D" strD_fits

/-- `strName` resolves its receiver and its text's length bound. -/
theorem sessionArgsAt_strName {st : HostState} {i : InputId} {pfx : U32} {str : String} {x : parse.Input}
    (h : st.inputs i = some x) (hs : str.toUTF8.size ≤ Usize.max) :
    sessionArgsAt st (.mkStrName i pfx str) = some ⟨x, hs⟩ := by
  dsimp only [sessionArgsAt]
  rw [h]
  exact dite_eq_left hs


/-! ### Forward evaluation combinators and concrete Steps 1–6 -/

end Leap.Statement
end -- @[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.Host.Transfer (ArcReplyOK)
open Leap.Refinement.Fixpoint (bind_eq_ok)

private theorem frameUpdateInput_setKey (st : HostState) (iid : InputId) (inp' : parse.Input) :
    FrameUpdateInput st { st with inputs := setKey st.inputs iid (some inp') } iid inp' :=
  ⟨fun j => by simp [setKey], rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable section

def oneThread : NonZeroUsize :=
  core.num.nonzero.NonZero.mkUsize ⟨1#usize, by decide⟩

/-! ### Forward quiet evaluation combinators (`QuietEval` and `MQuietEval`) -/

def QuietEval {p : Nat} (tls : ThreadLocal p) {α : Type}
    (b : Body Generated.signature α) (v : α) : Prop :=
  ∀ rest, ∃ used, QuietCursorOK tls used ∧ b.eval b.entry (used ++ rest) = Result.ok (v, rest)

theorem QuietEval.of_eq {p : Nat} {tls : ThreadLocal p} {α : Type}
    {b₁ b₂ : Body Generated.signature α} {v : α} (heq : b₁ = b₂) (hb : QuietEval tls b₂ v) :
    QuietEval tls b₁ v := heq ▸ hb

theorem QuietEval.lift {p : Nat} {tls : ThreadLocal p} {α : Type}
    {m : Aeneas.Std.Result α} {v : α} (hm : m = Result.ok v) :
    QuietEval tls (Body.lift m) v := by
  intro rest
  refine ⟨[], ?_, ?_⟩
  · intro _ hr; cases hr
  · rw [Body.lift_eval]; simp [liftCore, hm, bind_ok]

theorem QuietEval.bind {p : Nat} {tls : ThreadLocal p} {α β : Type}
    {b : Body Generated.signature α} {g : α → Body Generated.signature β} {a : α} {v : β}
    (hb : QuietEval tls b a) (hg : QuietEval tls (g a) v) :
    QuietEval tls (b.bind g) v := by
  intro rest
  obtain ⟨u₂, hq₂, he₂⟩ := hg rest
  obtain ⟨u₁, hq₁, he₁⟩ := hb (u₂ ++ rest)
  refine ⟨u₁ ++ u₂, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hq₁ r h1
    · exact hq₂ r h2
  · rw [List.append_assoc, Body.bind_eval_ok_iff, bindCore, he₁, bind_ok]
    exact he₂

theorem QuietEval.read_exclusive {p : Nat} {tls : ThreadLocal p}
    (tag : OpeningArc) (a : alloc.sync.Arc tag.Value) :
    QuietEval tls (Body.read (σ := Generated.signature) (Site.exclusive tag) a)
      (some a, fun o => match o with | some y => y | none => a) := by
  intro rest
  let rep : Generated.Reply (Site.exclusive tag) :=
    (some a, fun o => match o with | some y => y | none => a)
  refine ⟨[⟨Site.exclusive tag, a, rep, 0⟩], ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨fun x hx => ⟨(Option.some.inj hx).symm, fun y => rfl⟩, fun hn => nomatch hn⟩
  · have := congrFun (Body.read_eval (σ := Generated.signature) (Site.exclusive tag) a)
      ([⟨Site.exclusive tag, a, rep, 0⟩] ++ rest)
    rw [this]; simp [takeReply, rep]; rfl

theorem QuietEval.arcExclusiveMut {p : Nat} {tls : ThreadLocal p}
    (tag : OpeningArc) (a : alloc.sync.Arc tag.Value) (msg : Str) :
    QuietEval tls
      ((Body.read (σ := Generated.signature) (Site.exclusive tag) a).bind fun r =>
        Body.lift
          (let (o, get_mut_back) := r
          do
          let (t, expect_back) ← core.option.Option.expect0Mut1T0 o msg
          Result.ok (t, fun t1 => get_mut_back (expect_back t1))))
      (a, id) := by
  apply QuietEval.bind (QuietEval.read_exclusive tag a)
  exact QuietEval.lift (by
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0, bind_ok]; rfl)

theorem config_default_eq : limits.Config.DEFAULT = Result.ok { nat_max_size := 134217728#u64, rules := () } := by
  unfold limits.Config.DEFAULT limits.DEFAULT_NAT_MAX_SIZE
  have h1 : (128#u64 * 1024#u64 : Result U64) = Result.ok 131072#u64 := by
    have := U64.mul_bv_spec (x := 128#u64) (y := 1024#u64) (by scalar_tac)
    cases hm : (128#u64 * 1024#u64 : Result U64) using Result.cases with
    | ret z => rw [hm] at this; simp at this; congr 1; scalar_tac
    | vis i k => rw [hm] at this; simp at this
    | div => rw [hm] at this; simp at this
  have h2 : (131072#u64 * 1024#u64 : Result U64) = Result.ok 134217728#u64 := by
    have := U64.mul_bv_spec (x := 131072#u64) (y := 1024#u64) (by scalar_tac)
    cases hm : (131072#u64 * 1024#u64 : Result U64) using Result.cases with
    | ret z => rw [hm] at this; simp at this; congr 1; scalar_tac
    | vis i k => rw [hm] at this; simp at this
    | div => rw [hm] at this; simp at this
  simp only [h1, h2, bind_ok]

/-- The limits of the witness run: those of `Limits::none()`, with the default `Config` as the process configuration. -/
def witnessLimits : limits.Limits :=
  { heartbeats := core.num.U64.MAX
    max_rec_depth := 0#u32
    config := { nat_max_size := 134217728#u64, rules := () }
    cancel := { flag := { cell := 1, init := false } } }

theorem limits_none_eq : limits.Limits.none = Result.ok witnessLimits := by
  unfold limits.Limits.none limits.CancelToken.never limits.NEVER witnessLimits
  simp [config_default_eq, bind_ok]

theorem QuietEval.localKeyGet_init {p : Nat} {tls : ThreadLocal p}
    (hinit : tls.limits = ScopedLimits.initial p) :
    QuietEval tls (Body.read (σ := Generated.signature) Site.localKeyGet ⟨0⟩) witnessLimits := by
  intro rest
  refine ⟨[⟨Site.localKeyGet, ⟨0⟩, witnessLimits, 0⟩], ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact limitsNone_declaringReply hinit limits_none_eq
  · have := congrFun (Body.read_eval (σ := Generated.signature) Site.localKeyGet ⟨0⟩)
      ([⟨Site.localKeyGet, ⟨0⟩, witnessLimits, 0⟩] ++ rest)
    rw [this]; simp [takeReply]; rfl

theorem repeatCore_done {σ : Signature} {F α : Type} {step : F → Core σ (Sum α F)}
    {f : F} {q rest : Cursor σ} {v : α} (h : step f q = Result.ok (.inl v, rest)) :
    repeatCore step f q = Result.ok (v, rest) := by
  rw [repeatCore, h, bind_ok]; rfl

theorem repeatCore_more {σ : Signature} {F α : Type} {step : F → Core σ (Sum α F)}
    {f f' : F} {q mid : Cursor σ} (h : step f q = Result.ok (.inr f', mid)) :
    repeatCore step f q = repeatCore step f' mid := by
  rw [repeatCore, h, bind_ok]; rfl

theorem repeatCore_ind {σ : Signature} {F α : Type} (step : F → Core σ (Sum α F))
    (P : F → Cursor σ → α → Cursor σ → Prop)
    (hdone : ∀ f q v rest, step f q = Result.ok (.inl v, rest) → P f q v rest)
    (hmore : ∀ f f' q mid v rest, step f q = Result.ok (.inr f', mid) →
      P f' mid v rest → P f q v rest) :
    ∀ f q v rest, repeatCore step f q = Result.ok (v, rest) → P f q v rest := by
  partial_induct repeatCore
  intro loop ih f q v rest h
  obtain ⟨⟨act, mid⟩, hs, hrest⟩ := bind_eq_ok h
  cases act with
  | inl out =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
    exact hdone f q out mid hs
  | inr f' =>
    exact hmore f f' q mid v rest hs (ih f' mid v rest hrest)

def contAppend {σ : Signature} {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody σ I In Out (Out i)} {i₀ j : I}
    (base : Cont bodies i₀ j) : {c : I} → Cont bodies j c → Cont bodies i₀ c
  | _, .nil => base
  | _, .cons resume tail => .cons resume (contAppend base tail)

def ContPops {σ : Signature} {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i)) {i₀ j : I} (x₀ : In i₀)
    (base : Cont bodies i₀ j) (w : Out j) (mid : Cursor σ) (out : Out i₀) (rest : Cursor σ) : Prop :=
  match base with
  | .nil => w = out ∧ mid = rest
  | .cons resume tail => (Body.mutual bodies i₀ x₀).eval ⟨_, _, resume w, tail⟩ mid = Result.ok (out, rest)

theorem mutual_eval_cont_lift {σ : Signature} {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i))
    {i₀ j : I} {x₀ : In i₀} {a : In j}
    (base : Cont bodies i₀ j) {q mid rest : Cursor σ} {w : Out j} {out : Out i₀}
    (hcal : (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry q = Result.ok (w, mid))
    (hcont : ContPops bodies x₀ base w mid out rest) :
    (Body.mutual bodies i₀ x₀).eval ⟨j, a, (bodies j a).entry, base⟩ q = Result.ok (out, rest) := by
  have hgen : ∀ (fr : CallFrame bodies j) q w mid,
      (Body.mutual bodies j a).eval fr q = Result.ok (w, mid) →
      ContPops bodies x₀ base w mid out rest →
      (Body.mutual bodies i₀ x₀).eval ⟨fr.cur, fr.arg, fr.frame, contAppend base fr.cont⟩ q = Result.ok (out, rest) := by
    refine repeatCore_ind (Body.mutual bodies j a).step
      (fun fr q w mid => ContPops bodies x₀ base w mid out rest →
        (Body.mutual bodies i₀ x₀).eval ⟨fr.cur, fr.arg, fr.frame, contAppend base fr.cont⟩ q = Result.ok (out, rest))
      ?_ ?_
    · intro fr q w mid hs hc
      rcases fr with ⟨c, x, f, k⟩
      unfold Body.step Body.mutual at hs; dsimp only at hs
      cases hn : (bodies c x).next f with
      | reduce f' => simp only [hn] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
      | read _ _ _ => simp only [hn] at hs; obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
      | call _ _ _ => simp only [hn] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
      | done v =>
        simp only [hn] at hs
        cases k with
        | nil =>
          obtain ⟨hw, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hw
          cases base with
          | nil =>
            obtain ⟨rfl, rfl⟩ := hc
            exact repeatCore_done (by unfold Body.step Body.mutual; simp [contAppend, hn]; rfl)
          | cons resume tail =>
            have hstep : (Body.mutual bodies i₀ x₀).step ⟨_, x, f, .cons resume tail⟩ q =
                Result.ok (.inr ⟨_, _, resume w, tail⟩, q) := by
              unfold Body.step Body.mutual; simp [hn]; rfl
            exact (repeatCore_more hstep).trans hc
        | cons _ _ => cases (Prod.mk.inj (Result.ok_injective hs)).1
      | fail _ => simp only [hn] at hs; simp at hs
      | diverge => simp only [hn] at hs; simp at hs
      | unwind _ => simp only [hn] at hs; simp at hs
      | abort _ => simp only [hn] at hs; simp at hs
    · intro fr fr' q mid' w rest' hs ih hc
      rcases fr with ⟨c, x, f, k⟩
      unfold Body.step Body.mutual at hs; dsimp only at hs
      cases hn : (bodies c x).next f with
      | reduce f' =>
        simp only [hn] at hs; obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hfr
        have hstep : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, contAppend base k⟩ q =
            Result.ok (.inr ⟨c, x, f', contAppend base k⟩, q) := by
          unfold Body.step Body.mutual; simp [hn]; rfl
        exact (repeatCore_more hstep).trans (ih hc)
      | read site arg resume =>
        simp only [hn] at hs; obtain ⟨⟨r, mid''⟩, hr, he⟩ := bind_eq_ok hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hfr
        have hstep : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, contAppend base k⟩ q =
            Result.ok (.inr ⟨c, x, resume r, contAppend base k⟩, mid'') := by
          unfold Body.step Body.mutual; simp [hn, bindCore, hr, bind_ok]; rfl
        exact (repeatCore_more hstep).trans (ih hc)
      | call j' arg' resume =>
        simp only [hn] at hs; obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hfr
        have hstep : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, contAppend base k⟩ q =
            Result.ok (.inr ⟨j', arg', (bodies j' arg').entry, .cons resume (contAppend base k)⟩, q) := by
          unfold Body.step Body.mutual; simp [hn]; rfl
        exact (repeatCore_more hstep).trans (ih hc)
      | done v =>
        simp only [hn] at hs
        cases k with
        | nil => cases (Prod.mk.inj (Result.ok_injective hs)).1
        | cons resume tail =>
          obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hfr
          have hstep : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, .cons resume (contAppend base tail)⟩ q =
              Result.ok (.inr ⟨_, _, resume v, contAppend base tail⟩, q) := by
            unfold Body.step Body.mutual; simp [hn]; rfl
          exact (repeatCore_more hstep).trans (ih hc)
      | fail _ => simp only [hn] at hs; simp at hs
      | diverge => simp only [hn] at hs; simp at hs
      | unwind _ => simp only [hn] at hs; simp at hs
      | abort _ => simp only [hn] at hs; simp at hs
  exact hgen (Body.mutual bodies j a).entry q w mid hcal hcont

theorem evalWith_to_mutual {σ : Signature} {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i))
    {i₀ : I} {x₀ : In i₀} {f : (bodies i₀ x₀).Frame} {q rest : Cursor σ} {out : Out i₀}
    (h : (bodies i₀ x₀).evalWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry) f q =
      Result.ok (out, rest)) :
    (Body.mutual bodies i₀ x₀).eval ⟨i₀, x₀, f, .nil⟩ q = Result.ok (out, rest) := by
  refine repeatCore_ind ((bodies i₀ x₀).stepWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry))
    (fun f q out rest => (Body.mutual bodies i₀ x₀).eval ⟨i₀, x₀, f, .nil⟩ q = Result.ok (out, rest))
    ?_ ?_ f q out rest h
  · intro f q out rest hs
    unfold MBody.stepWith at hs
    cases hn : (bodies i₀ x₀).next f with
    | reduce _ => simp only [hn] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
    | read _ _ _ => simp only [hn] at hs; obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
    | call _ _ _ => simp only [hn] at hs; obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
    | done v =>
      simp only [hn] at hs; obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases ho
      exact repeatCore_done (by unfold Body.step Body.mutual; simp [hn]; rfl)
    | fail _ => simp only [hn] at hs; simp at hs
    | diverge => simp only [hn] at hs; simp at hs
    | unwind _ => simp only [hn] at hs; simp at hs
    | abort _ => simp only [hn] at hs; simp at hs
  · intro f f' q mid out rest hs ih
    unfold MBody.stepWith at hs
    cases hn : (bodies i₀ x₀).next f with
    | reduce f'' =>
      simp only [hn] at hs; obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hf
      exact (repeatCore_more (by unfold Body.step Body.mutual; simp [hn]; rfl)).trans ih
    | read site arg resume =>
      simp only [hn] at hs; obtain ⟨⟨r, mid'⟩, hr, he⟩ := bind_eq_ok hs
      obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hf
      exact (repeatCore_more (by unfold Body.step Body.mutual; simp [hn, bindCore, hr, bind_ok]; rfl)).trans ih
    | call j' arg' resume =>
      simp only [hn] at hs; obtain ⟨⟨w, mid'⟩, hw, he⟩ := bind_eq_ok hs
      obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hf
      have hstep : (Body.mutual bodies i₀ x₀).step ⟨i₀, x₀, f, .nil⟩ q =
          Result.ok (.inr ⟨j', arg', (bodies j' arg').entry, .cons resume .nil⟩, q) := by
        unfold Body.step Body.mutual; simp [hn]; rfl
      exact (repeatCore_more hstep).trans (mutual_eval_cont_lift bodies (.cons resume .nil) hw ih)
    | done _ => simp only [hn] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
    | fail _ => simp only [hn] at hs; simp at hs
    | diverge => simp only [hn] at hs; simp at hs
    | unwind _ => simp only [hn] at hs; simp at hs
    | abort _ => simp only [hn] at hs; simp at hs

theorem mbody_evalWith_ofBody {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    (callCore : ∀ i, In i → Core σ (Out i)) (b : Body σ α) :
    (MBody.ofBody (I := I) (In := In) (Out := Out) b).evalWith callCore b.entry = b.eval b.entry := by
  have hstep : (MBody.ofBody (I := I) (In := In) (Out := Out) b).stepWith callCore = b.step := by
    funext f q; unfold MBody.stepWith Body.step MBody.ofBody
    cases hn : b.next f <;> simp [hn, Next.toMNext]
  unfold MBody.evalWith Body.eval; rw [hstep]; rfl

theorem mbody_bind_evalWith_ok {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    (callCore : ∀ i, In i → Core σ (Out i))
    (b : MBody σ I In Out α) (g : α → MBody σ I In Out β)
    {q mid rest : Cursor σ} {a : α} {v : β}
    (hb : b.evalWith callCore b.entry q = Result.ok (a, mid))
    (hg : (g a).evalWith callCore (g a).entry mid = Result.ok (v, rest)) :
    (b.bind g).evalWith callCore (b.bind g).entry q = Result.ok (v, rest) := by
  have hright : ∀ f q v rest, (g a).evalWith callCore f q = Result.ok (v, rest) →
      (b.bind g).evalWith callCore (.inr ⟨a, f⟩) q = Result.ok (v, rest) := by
    refine repeatCore_ind ((g a).stepWith callCore)
      (fun f q v rest => (b.bind g).evalWith callCore (.inr ⟨a, f⟩) q = Result.ok (v, rest))
      ?_ ?_
    · intro f q v rest hs
      unfold MBody.stepWith at hs
      cases hn : (g a).next f <;> simp only [hn] at hs
      · cases (Prod.mk.inj (Result.ok_injective hs)).1
      · obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
      · obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
      · obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hv
        exact repeatCore_done (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate]; rfl)
      · simp at hs
      · simp at hs
      · simp at hs
      · simp at hs
    · intro f f' q m v rest hs ih
      unfold MBody.stepWith at hs
      cases hn : (g a).next f <;> simp only [hn] at hs
      · obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hf
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate]; rfl)).trans ih
      · obtain ⟨⟨_, _⟩, hr, he⟩ := bind_eq_ok hs
        obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hf
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate, bindCore, hr, bind_ok]; rfl)).trans ih
      · obtain ⟨⟨_, _⟩, hw, he⟩ := bind_eq_ok hs
        obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hf
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate, bindCore, hw, bind_ok]; rfl)).trans ih
      · cases (Prod.mk.inj (Result.ok_injective hs)).1
      · simp at hs
      · simp at hs
      · simp at hs
      · simp at hs
  have hleft : ∀ f q a mid, b.evalWith callCore f q = Result.ok (a, mid) →
      (b.bind g).evalWith callCore (.inr ⟨a, (g a).entry⟩) mid = Result.ok (v, rest) →
      (b.bind g).evalWith callCore (.inl f) q = Result.ok (v, rest) := by
    refine repeatCore_ind (b.stepWith callCore)
      (fun f q a mid => (b.bind g).evalWith callCore (.inr ⟨a, (g a).entry⟩) mid = Result.ok (v, rest) →
        (b.bind g).evalWith callCore (.inl f) q = Result.ok (v, rest))
      ?_ ?_
    · intro f q a' mid hs hg'
      unfold MBody.stepWith at hs
      cases hn : b.next f <;> simp only [hn] at hs
      · cases (Prod.mk.inj (Result.ok_injective hs)).1
      · obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
      · obtain ⟨⟨_, _⟩, _, he⟩ := bind_eq_ok hs; cases (Prod.mk.inj (Result.ok_injective he)).1
      · obtain ⟨ha, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases ha
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate]; rfl)).trans hg'
      · simp at hs
      · simp at hs
      · simp at hs
      · simp at hs
    · intro f f' q m a' mid hs ih hg'
      unfold MBody.stepWith at hs
      cases hn : b.next f <;> simp only [hn] at hs
      · obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective hs); cases hf
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate]; rfl)).trans (ih hg')
      · obtain ⟨⟨_, _⟩, hr, he⟩ := bind_eq_ok hs
        obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hf
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate, bindCore, hr, bind_ok]; rfl)).trans (ih hg')
      · obtain ⟨⟨_, _⟩, hw, he⟩ := bind_eq_ok hs
        obtain ⟨hf, rfl⟩ := Prod.mk.inj (Result.ok_injective he); cases hf
        exact (repeatCore_more (by unfold MBody.stepWith MBody.bind; simp [hn, MNext.translate, bindCore, hw, bind_ok]; rfl)).trans (ih hg')
      · cases (Prod.mk.inj (Result.ok_injective hs)).1
      · simp at hs
      · simp at hs
      · simp at hs
      · simp at hs
  exact hleft b.entry q a mid hb (hright (g a).entry mid v rest hg)

def MQuietEval {p : Nat} (tls : ThreadLocal p)
    {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i))
    {α : Type} (m : MBody Generated.signature I In Out α) (v : α) : Prop :=
  ∀ rest, ∃ used, QuietCursorOK tls used ∧
    m.evalWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry) m.entry (used ++ rest) =
      Result.ok (v, rest)

theorem QuietEval.ofMutual {p : Nat} {tls : ThreadLocal p}
    {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {i₀ : I} {x₀ : In i₀} {v : Out i₀}
    (hm : MQuietEval tls bodies (bodies i₀ x₀) v) :
    QuietEval tls (Body.mutual bodies i₀ x₀) v := by
  intro rest
  obtain ⟨used, hq, he⟩ := hm rest
  exact ⟨used, hq, evalWith_to_mutual bodies he⟩

private theorem finCases_step_heq.{u} {n : Nat} {motive : Fin (n + 1) → Sort u}
    (z : motive 0) (s : ∀ i : Fin n, motive i.succ) (k : Nat) (hk : k + 1 < n + 1) :
    HEq (@Fin.cases n motive z s ⟨k + 1, hk⟩) (s ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := HEq.rfl

private theorem finCases_zero_heq.{u} {n : Nat} {motive : Fin (n + 1) → Sort u}
    (z : motive 0) (s : ∀ i : Fin n, motive i.succ) (hk : 0 < n + 1) :
    HEq (@Fin.cases n motive z s ⟨0, hk⟩) z := HEq.rfl

private meta def buildFinCasesHeq (membersConst indexConst : Lean.Name) : Lean.MetaM Lean.Expr := do
  let env ← Lean.getEnv
  let some (.defnInfo mInfo) := env.find? membersConst | throwError "no members"
  let some (.defnInfo iInfo) := env.find? indexConst | throwError "no index"
  let iArgs := iInfo.value.getAppArgs
  let some kInit := iArgs[1]!.nat? | throwError "index not nat lit"
  let mut cur := mInfo.value
  let mut k := kInit
  let mut hk := iArgs[2]!
  let mut proof? : Option Lean.Expr := none
  let mut curType? : Option Lean.Expr := none
  let mut curVal? : Option Lean.Expr := none
  while k > 0 do
    let args := cur.getAppArgs
    let u := cur.getAppFn.constLevels![0]!
    let n := args[0]!
    let motive := args[1]!
    let z := args[2]!
    let s := args[3]!
    let k1 := Lean.mkNatLit (k - 1)
    let step := Lean.mkAppN (Lean.mkConst ``finCases_step_heq (List.cons u List.nil)) #[n, motive, z, s, k1, hk]
    let nextHk := Lean.mkAppN (Lean.mkConst ``Nat.lt_of_succ_lt_succ) #[k1, n, hk]
    let nextFin := Lean.mkAppN (Lean.mkConst ``Fin.mk) #[n, k1, nextHk]
    let nextVal := Lean.mkApp s nextFin
    let nextTy := (Lean.mkApp motive (Lean.mkApp2 (Lean.mkConst ``Fin.succ) n nextFin)).headBeta
    let curFin := Lean.mkAppN (Lean.mkConst ``Fin.mk)
      #[Lean.mkApp2 (Lean.mkConst ``Nat.add) n (Lean.mkNatLit 1),
        Lean.mkApp2 (Lean.mkConst ``Nat.add) k1 (Lean.mkNatLit 1), hk]
    match proof? with
    | none =>
      proof? := some step
      curType? := some (Lean.mkApp motive curFin).headBeta
      curVal? := some (Lean.mkApp cur curFin)
    | some prev =>
      let midTy := (Lean.mkApp motive curFin).headBeta
      let midVal := Lean.mkApp cur curFin
      proof? := some (Lean.mkAppN (Lean.mkConst ``HEq.trans (List.cons u List.nil))
        #[curType?.get!, midTy, nextTy, curVal?.get!, midVal, nextVal, prev, step])
    cur := s
    k := k - 1
    hk := nextHk
  let args := cur.getAppArgs
  let u := cur.getAppFn.constLevels![0]!
  let n := args[0]!
  let motive := args[1]!
  let z := args[2]!
  let s := args[3]!
  let zStep := Lean.mkAppN (Lean.mkConst ``finCases_zero_heq (List.cons u List.nil)) #[n, motive, z, s, hk]
  match proof? with
  | none => return zStep
  | some prev =>
    let zeroFin := Lean.mkAppN (Lean.mkConst ``Fin.mk)
      #[Lean.mkApp2 (Lean.mkConst ``Nat.add) n (Lean.mkNatLit 1), Lean.mkNatLit 0, hk]
    let midTy := (Lean.mkApp motive zeroFin).headBeta
    let midVal := Lean.mkApp cur zeroFin
    let finalTy ← Lean.Meta.inferType z
    return Lean.mkAppN (Lean.mkConst ``HEq.trans (List.cons u List.nil))
      #[curType?.get!, midTy, finalTy, curVal?.get!, midVal, z, prev, zStep]

local elab "fin_cases_member" m:ident idx:ident : tactic => do
  let mName ← Lean.resolveGlobalConstNoOverload m
  let idxName ← Lean.resolveGlobalConstNoOverload idx
  let pf ← buildFinCasesHeq mName idxName
  let goal ← Lean.Elab.Tactic.getMainGoal
  let eqPf ← Lean.Meta.mkAppM ``eq_of_heq #[pf]
  goal.assign (← Lean.Meta.mkAppM ``congrFun #[eqPf])

private theorem QuietEval.ofMutual_eq {p : Nat} {tls : ThreadLocal p}
    {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {i₀ : I} {x₀ : In i₀} {v : Out i₀}
    {m : MBody Generated.signature I In Out (Out i₀)}
    (heq : bodies i₀ x₀ = m)
    (hm : MQuietEval tls bodies m v) :
    QuietEval tls (Body.mutual bodies i₀ x₀) v :=
  QuietEval.ofMutual (heq ▸ hm)

theorem MQuietEval.ofBody {p : Nat} {tls : ThreadLocal p}
    {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α : Type} {b : Body Generated.signature α} {v : α} (hb : QuietEval tls b v) :
    MQuietEval tls bodies (MBody.ofBody b) v := by
  intro rest
  obtain ⟨used, hq, he⟩ := hb rest
  exact ⟨used, hq, (congrFun (mbody_evalWith_ofBody _ b) (used ++ rest)).trans he⟩

theorem MQuietEval.lift {p : Nat} {tls : ThreadLocal p}
    {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α : Type} {m : Aeneas.Std.Result α} {v : α} (hm : m = Result.ok v) :
    MQuietEval tls bodies (MBody.lift m) v :=
  MQuietEval.ofBody (QuietEval.lift hm)

theorem MQuietEval.call {p : Nat} {tls : ThreadLocal p}
    {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {j : I} {a : In j} {v : Out j} (hc : QuietEval tls (Body.mutual bodies j a) v) :
    MQuietEval tls bodies (MBody.call j a) v := by
  intro rest
  obtain ⟨used, hq, he⟩ := hc rest
  refine ⟨used, hq, ?_⟩
  have h1 : (MBody.call j a).stepWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry) none (used ++ rest) =
      Result.ok (.inr (some v), rest) := by
    unfold MBody.stepWith MBody.call
    simp only [bindCore, he, bind_ok, pureCore]; rfl
  have h2 : (MBody.call j a).stepWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry) (some v) rest =
      Result.ok (.inl v, rest) := by
    unfold MBody.stepWith MBody.call; rfl
  exact (repeatCore_more h1).trans (repeatCore_done h2)

theorem MQuietEval.bind {p : Nat} {tls : ThreadLocal p}
    {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α β : Type} {b : MBody Generated.signature I In Out α} {g : α → MBody Generated.signature I In Out β}
    {a : α} {v : β}
    (hb : MQuietEval tls bodies b a) (hg : MQuietEval tls bodies (g a) v) :
    MQuietEval tls bodies (b.bind g) v := by
  intro rest
  obtain ⟨u₂, hq₂, he₂⟩ := hg rest
  obtain ⟨u₁, hq₁, he₁⟩ := hb (u₂ ++ rest)
  refine ⟨u₁ ++ u₂, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hq₁ r h1
    · exact hq₂ r h2
  · rw [List.append_assoc]
    exact mbody_bind_evalWith_ok _ b g he₁ he₂

/-! ### Universal UScalar / Vec / HashMap helpers -/

theorem uscalar_eq_of_val {ty : UScalarTy} {a b : UScalar ty} (h : a.val = b.val) : a = b := by
  cases a with
  | mk bv1 =>
    cases b with
    | mk bv2 =>
      congr 1; exact BitVec.eq_of_toNat_eq h

theorem usize_max_lt_two_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (core.num.Usize.MAX).val = Usize.max := by
    simp only [core.num.Usize.MAX, UScalar.ofNatCore_val_eq]
  have h2 : (core.num.Usize.MAX).val < 2 ^ UScalarTy.Usize.numBits := (core.num.Usize.MAX).bv.isLt
  omega

theorem usize_wrapping_add_eq {a b c : Usize} (h : a.val + b.val = c.val) :
    a.wrapping_add b = c := by
  apply uscalar_eq_of_val
  have h1 : (a.wrapping_add b).val = (a.val + b.val) % (2 ^ UScalarTy.Usize.numBits) := by
    change (a.bv + b.bv).toNat = _; rw [BitVec.toNat_add]; rfl
  have hc : c.val < 2 ^ UScalarTy.Usize.numBits := c.bv.isLt
  rw [h1, h, Nat.mod_eq_of_lt hc]

theorem usize_wrapping_sub_zero (a : Usize) : core.num.Usize.wrapping_sub a 0#usize = a := by
  apply uscalar_eq_of_val
  have h1 : (core.num.Usize.wrapping_sub a 0#usize).val = (a.bv - BitVec.ofNat _ 0).toNat := rfl
  rw [h1, BitVec.sub_zero]; rfl

theorem cast_u32_to_usize_eq {a : U32} {b : Usize} (h : a.val = b.val) :
    UScalar.cast UScalarTy.Usize a = b := by
  apply uscalar_eq_of_val
  have : (UScalar.cast UScalarTy.Usize a).val = a.val := by scalar_tac
  omega

theorem cast_u64_to_usize_eq {a : U64} {b : Usize} (h : a.val = b.val) :
    UScalar.cast UScalarTy.Usize a = b := by
  apply uscalar_eq_of_val
  have h1 : (UScalar.cast UScalarTy.Usize a).val = a.val % (2 ^ UScalarTy.Usize.numBits) := by
    change (BitVec.setWidth UScalarTy.Usize.numBits a.bv).toNat = _
    rw [BitVec.toNat_setWidth]; rfl
  have hb : b.val < 2 ^ UScalarTy.Usize.numBits := b.bv.isLt
  rw [h1, h, Nat.mod_eq_of_lt hb]

theorem cast_usize_to_u32_eq {a : Usize} {b : U32} (h : a.val = b.val) :
    UScalar.cast UScalarTy.U32 a = b := by
  apply uscalar_eq_of_val
  have h1 : (UScalar.cast UScalarTy.U32 a).val = a.val % (2 ^ 32) := by
    change (BitVec.setWidth UScalarTy.U32.numBits a.bv).toNat = _
    rw [BitVec.toNat_setWidth]; rfl
  have hb : b.val < 2 ^ 32 := b.bv.isLt
  rw [h1, h, Nat.mod_eq_of_lt hb]

theorem tryFrom_u64_to_usize_eq {a : U64} {b : Usize} (h : a.val = b.val) :
    core.num.tryFromUScalar UScalarTy.Usize a = Result.ok (.Ok b) := by
  unfold core.num.tryFromUScalar
  have hle : a.val ≤ UScalar.max UScalarTy.Usize := by
    have : b.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
    omega
  simp only [hle, ↓reduceIte, cast_u64_to_usize_eq h]

theorem tryFrom_usize_to_u32_eq {a : Usize} {b : U32} (h : a.val = b.val) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from a = Result.ok (.Ok b) := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  have hle : a.val ≤ UScalar.max UScalarTy.U32 := by
    have : b.val ≤ UScalar.max UScalarTy.U32 := by scalar_tac
    omega
  simp only [hle, ↓reduceIte, cast_usize_to_u32_eq h]

theorem vec_push_eq {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length + 1 ≤ Usize.max) :
    v.push x = Result.ok (alloc.vec.Vec.from (v.val.concat x) (by simp only [List.length_concat]; exact h)) := by
  unfold alloc.vec.Vec.push
  have hc : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp [h]
  rw [dite_eq_left_of_eq_true (eq_true hc)]

theorem withContents_eq {K V S A : Type} (m : std.collections.hash.map.HashMap K V S A)
    (c : KernelModel.FiniteMap K V) (h : c.entries.length ≤ Usize.max) :
    KernelModel.withContents m c = Result.ok { contents := c, sizeBound := h } := by
  unfold KernelModel.withContents
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem vec_new_val (T : Type) : (alloc.vec.Vec.new T).val = [] := by
  unfold alloc.vec.Vec.new alloc.vec.Vec.from; exact Slice.from_val [] _

theorem vec_from_val {T : Type} (xs : List T) (h : xs.length ≤ Usize.max) :
    (alloc.vec.Vec.from xs h).val = xs := by
  unfold alloc.vec.Vec.from; exact Slice.from_val xs h

theorem fresh_label_eq {a b : U64} (h : a.val + 1 = b.val) :
    env.fresh_label a = Result.ok (b, b) := by
  have hsp := U64.checked_add_bv_spec a 1#u64
  have hlt : a.val + (1#u64).val ≤ U64.max := by
    have h1 : (1#u64).val = 1 := rfl
    scalar_tac
  cases hc : U64.checked_add a 1#u64 with
  | none => rw [hc] at hsp; omega
  | some c =>
    rw [hc] at hsp
    have hcb : c = b := by
      cases c; cases b
      simp only [UScalar.mk.injEq]
      apply BitVec.eq_of_toNat_eq
      change (UScalar.mk _ : U64).val = (UScalar.mk _ : U64).val
      have h1 : (1#u64).val = 1 := rfl
      omega
    subst hcb
    unfold env.fresh_label
    simp only [hc, lift, core.option.Option.expect, Result.ofOption, bind_ok]

/-! ### Concrete Step 1–5 structures and proofs -/

def emptyHashMap (K V : Type) : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global :=
  { contents := KernelModel.FiniteMap.empty, sizeBound := by simp [KernelModel.FiniteMap.empty] }

def emptyHashSet (K : Type) : std.collections.hash.set.HashSet K rustc_hash.FxBuildHasher alloc.alloc.Global :=
  { map := emptyHashMap K Unit }

def emptyMap (K V : Type) : storage.Map K V :=
  { flat := none, «local» := emptyHashMap K V, removed := emptyHashSet K, len := 0#usize, undo := none }

def emptyBase (T : Type) : storage.Base T :=
  { values := alloc.vec.Vec.new T, len := 0#usize, flat := none }

def emptyArena (T : Type) : verified_arena.Arena T :=
  { base := emptyBase T, tail := alloc.vec.Vec.new T, «private» := false, leases := 0#usize }

def emptyInterner (K V : Type) : verified_interner.Interner K V :=
  { base := emptyMap K V, tail := emptyHashMap K V, «private» := false, leases := 0#usize }

def emptyCache : verified_cache.Cache := { data := emptyHashMap U128 U32 }

def emptyTermHints : scope_backend.TermHints :=
  { packed := none, heads := emptyInterner U32 U32, previous := emptyInterner U32 U32,
    min_id := core.num.U32.MAX, «private» := false }

def emptyStorage : scope_backend.Storage :=
  { packed := emptyArena scope_backend.PackedNode,
    extra := emptyArena (Std.Array U32 2#usize),
    level_args := emptyArena U32,
    wide_masks := emptyArena U64,
    nats := emptyArena (alloc.sync.Arc num_bigint.biguint.BigUint),
    strs := emptyArena (alloc.sync.Arc String),
    free_bounds := emptyArena (Std.Array U32 2#usize),
    free_tail := alloc.vec.Vec.new U32,
    free_tail_base := core.num.Usize.MAX,
    hints := emptyTermHints,
    free_names := emptyCache,
    subst_cache := emptyCache,
    abstract_cache := emptyCache,
    block_cache := emptyCache,
    values := alloc.vec.Vec.new U32,
    base_len := 0#usize }

def putHashMap {K V : Type}
    (m : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : K) (v : V) (h : (m.contents.put k v).entries.length ≤ Usize.max) :
    std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global :=
  { contents := m.contents.put k v, sizeBound := h }

def singletonHashMap {K V : Type} (k : K) (v : V) :
    std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global :=
  putHashMap (emptyHashMap K V) k v (by
    simp only [emptyHashMap, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, List.filter_nil, List.length_singleton]; scalar_tac)

def singletonMap {K V : Type} (k : K) (v : V) : storage.Map K V :=
  { flat := none, «local» := singletonHashMap k v, removed := emptyHashSet K, len := 0#usize, undo := none }

def pairHashMap {K V : Type} (k₁ : K) (v₁ : V) (k₂ : K) (v₂ : V) :
    std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global :=
  putHashMap (singletonHashMap k₁ v₁) k₂ v₂ (by
    have h1 : ((singletonHashMap k₁ v₁).contents.erase k₂).entries.length ≤
        (singletonHashMap k₁ v₁).contents.entries.length := by
      simp only [KernelModel.FiniteMap.erase]; exact List.length_filter_le _ _
    have h2 : (singletonHashMap k₁ v₁).contents.entries.length = 1 := by
      simp [singletonHashMap, putHashMap, emptyHashMap, KernelModel.FiniteMap.put,
        KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase]
    simp only [KernelModel.FiniteMap.put, List.length_cons]
    have : 2 ≤ Usize.max := by scalar_tac
    omega)

def pairMap {K V : Type} (k₁ : K) (v₁ : V) (k₂ : K) (v₂ : V) : storage.Map K V :=
  { flat := none, «local» := pairHashMap k₁ v₁ k₂ v₂, removed := emptyHashSet K, len := 0#usize, undo := none }

theorem hashMap_default_ok (K V : Type) :
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok (emptyHashMap K V) := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
  simp only [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok]; rfl

theorem hashSet_default_ok (K : Type) :
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default K
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok (emptyHashSet K) := by
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
  rw [hashMap_default_ok, bind_ok]; rfl

theorem storageMap_default_ok (K V : Type) :
    storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok (emptyMap K V) := by
  unfold storage.Map.Insts.CoreDefaultDefault.default
  rw [hashMap_default_ok, bind_ok, hashSet_default_ok, bind_ok]; rfl

theorem arena_default_ok (T : Type) :
    verified_arena.Arena.Insts.CoreDefaultDefault.default T = Result.ok (emptyArena T) := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new
  simp only [bind_ok, lift, alloc.sync.Arc.new]; rfl

theorem interner_default_ok (K V : Type) :
    verified_interner.Interner.Insts.CoreDefaultDefault.default K V = Result.ok (emptyInterner K V) := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default
  rw [storageMap_default_ok, bind_ok]
  simp only [lift, alloc.sync.Arc.new, bind_ok]
  rw [hashMap_default_ok, bind_ok]; rfl

theorem cache_default_ok :
    verified_cache.Cache.Insts.CoreDefaultDefault.default = Result.ok emptyCache := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default
  rw [hashMap_default_ok, bind_ok]; rfl

theorem termHints_default_ok :
    scope_backend.TermHints.Insts.CoreDefaultDefault.default = Result.ok emptyTermHints := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default
  simp only [interner_default_ok, bind_ok]; rfl

theorem storage_default_ok :
    scope_backend.Storage.Insts.CoreDefaultDefault.default = Result.ok emptyStorage := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default
  simp only [arena_default_ok, termHints_default_ok, cache_default_ok, bind_ok]; rfl

def emptyIndexMap : parse.IndexMap :=
  { identity := 0#usize, dense := alloc.vec.Vec.new U32, sparse := emptyHashMap ingest.Index U32, undo := none }

def initIndexMap : parse.IndexMap :=
  { identity := 1#usize, dense := alloc.vec.Vec.new U32, sparse := emptyHashMap ingest.Index U32, undo := none }

theorem indexMap_default_ok :
    parse.IndexMap.Insts.CoreDefaultDefault.default = Result.ok emptyIndexMap := by
  unfold parse.IndexMap.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, hashMap_default_ok,
    core.option.Option.Insts.CoreDefaultDefault.default, core.default.DefaultUsize.default, bind_ok]; rfl

theorem indexMap_init_ok (h1 : (List.cons (ingest.Index.Small 0#u64, 0#u32) List.nil).length = (1#usize).val) :
    parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (ingest.Index × U32) 1#usize)
      (Array.make 1#usize (List.cons (ingest.Index.Small 0#u64, 0#u32) List.nil) h1) =
    Result.ok initIndexMap := by
  unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
  rw [indexMap_default_ok, bind_ok]
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok]
  rw [parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_1]
  have harr : (Array.make 1#usize (List.cons (ingest.Index.Small 0#u64, 0#u32) List.nil) h1).val =
      List.cons (ingest.Index.Small 0#u64, 0#u32) List.nil := by simp [Array.make]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.arrayIterator, StdModel.arrayNext, harr, bind_ok]
  have hins : emptyIndexMap.insert (ingest.Index.Small 0#u64) 0#u32 = Result.ok initIndexMap := by
    unfold parse.IndexMap.insert parse.IndexMap.len parse.IndexMap.push_fresh emptyIndexMap initIndexMap
      Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
      std.collections.hash.map.HashMap.remove KernelModel.FiniteMap.search
    simp only [emptyHashMap, KernelModel.FiniteMap.empty, alloc.vec.Vec.len,
      alloc.vec.Vec.is_empty, lift, bind_ok, KernelModel.FiniteMap.erase]
    rw [tryFrom_u64_to_usize_eq (b := 0#usize) rfl, bind_ok]
    have h00 : Usize.wrapping_add 0#usize
        (Usize.ofNatCore (alloc.vec.Vec.new U32).val.length (by rw [vec_new_val]; simp)) = 0#usize :=
      usize_wrapping_add_eq (by simp only [Usize.ofNatCore_val_eq, vec_new_val]; simp)
    have h01 : Usize.wrapping_add 0#usize 1#usize = 1#usize := usize_wrapping_add_eq (by scalar_tac)
    have hlt : ¬ (0#usize < 0#usize) := by scalar_tac
    have hcast : UScalar.cast UScalarTy.Usize 0#u32 = 0#usize := cast_u32_to_usize_eq rfl
    have hempty : (alloc.vec.Vec.new U32).val.isEmpty = true := by rw [vec_new_val]; rfl
    change (do
      let s ← if 0#usize < Usize.wrapping_add 0#usize (Usize.ofNatCore (alloc.vec.Vec.new U32).val.length (by rw [vec_new_val]; simp)) then _
        else if (0#usize : Usize) = Usize.wrapping_add 0#usize (Usize.ofNatCore (alloc.vec.Vec.new U32).val.length (by rw [vec_new_val]; simp)) then
          do
          let im ← if (alloc.vec.Vec.new U32).val.isEmpty = true then
            if UScalar.cast UScalarTy.Usize 0#u32 = 0#usize then
              Result.ok ({ identity := Usize.wrapping_add 0#usize 1#usize, dense := alloc.vec.Vec.new U32, sparse := emptyHashMap ingest.Index U32, undo := none } : parse.IndexMap)
            else do
              let v ← (alloc.vec.Vec.new U32).push 0#u32
              Result.ok ({ identity := 0#usize, dense := v, sparse := emptyHashMap ingest.Index U32, undo := none } : parse.IndexMap)
          else do
            let v ← (alloc.vec.Vec.new U32).push 0#u32
            Result.ok ({ identity := 0#usize, dense := v, sparse := emptyHashMap ingest.Index U32, undo := none } : parse.IndexMap)
          Result.ok (@Sum.inr ingest.Index parse.IndexMap im)
        else Result.ok (Sum.inl (ingest.Index.Small 0#u64))
      match s with
      | Sum.inl index1 => _
      | Sum.inr im => Result.ok im) = Result.ok initIndexMap
    rw [h00, ite_eq_right (fun h => absurd h hlt)]
    simp only [↓reduceIte, hempty, hcast, h01, bind_ok]; rfl
  change (do
    let result1 ← emptyIndexMap.insert (ingest.Index.Small 0#u64) 0#u32
    parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop
      { iteratorInst := { next := StdModel.arrayNext },
        into_iter := Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter }
      { remaining := [] } result1) = Result.ok initIndexMap
  rw [hins, bind_ok]
  rw [parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_1]
  simp only [StdModel.arrayNext, bind_ok]; rfl

theorem binarySearchAux_total {T : Type} (cmp : T → T → Aeneas.Std.Result Ordering)
    (htot : ∀ a b, ∃ o, cmp a b = Result.ok o) (xs : List T) (target : T) :
    ∀ size base (bound : base + size ≤ xs.length),
      (∃ idx, idx < base + size ∧ StdModel.binarySearchAux cmp xs target base size bound = Result.ok (.Ok idx)) ∨
      (∃ idx, idx ≤ base + size ∧ StdModel.binarySearchAux cmp xs target base size bound = Result.ok (.Err idx)) := by
  intro size
  induction size using Nat.strong_induction_on with
  | ind size ih =>
    intro base bound
    rw [StdModel.binarySearchAux.eq_1]
    split
    · rename_i hempty; subst hempty; exact .inr ⟨base, Nat.le_refl _, rfl⟩
    · split
      · rename_i hne hmore
        have hlt : size - size / 2 < size := by omega
        obtain ⟨ord, hord⟩ := htot xs[base + size / 2] target
        dsimp only; rw [hord, bind_ok]
        split
        · rcases ih (size - size / 2) hlt base (by omega) with ⟨idx, hi, heq⟩ | ⟨idx, hi, heq⟩
          · exact .inl ⟨idx, by omega, heq⟩
          · exact .inr ⟨idx, by omega, heq⟩
        · rcases ih (size - size / 2) hlt (base + size / 2) (by omega) with ⟨idx, hi, heq⟩ | ⟨idx, hi, heq⟩
          · exact .inl ⟨idx, by omega, heq⟩
          · exact .inr ⟨idx, by omega, heq⟩
      · rename_i hne hnotmore
        obtain ⟨ord, hord⟩ := htot xs[base] target
        rw [hord, bind_ok]
        cases ord with
        | eq => exact .inl ⟨base, by omega, rfl⟩
        | lt => exact .inr ⟨base + 1, by omega, rfl⟩
        | gt => exact .inr ⟨base, by omega, rfl⟩

def initContext : synthetic.Context :=
  { generation := 1#u64, names := Array.repeat 25#usize none, known := nbe.Known.NONE, live := false }

theorem context_new_init_ok :
    synthetic.Context.new 1#u64 (Array.repeat 25#usize none) = Result.ok initContext := by
  have hcmp : ∀ a b : Str, ∃ o, (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok o := by
    intro a b; exact ⟨_, rfl⟩
  have h25 : 25 < 2 ^ UScalarTy.Usize.numBits := by
    have hmax : 25 ≤ Usize.max := by scalar_tac
    have := usize_max_lt_two_pow; omega
  have hcall : ∀ s : Str,
      synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
        (Array.repeat 25#usize none) s = Result.ok none := by
    intro s
    unfold synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
      synthetic.position core.slice.Slice.binary_search
    simp only [lift, bind_ok]
    have hlen : (synthetic.SPELLINGS.to_slice : List Str).length = 25 := by
      simp [Array.to_slice, synthetic.SPELLINGS]
    rcases binarySearchAux_total _ hcmp (synthetic.SPELLINGS.to_slice : List Str) s 25 0 (by omega) with
      ⟨idx, hi, heq⟩ | ⟨idx, hi, heq⟩
    · have hheq : StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp
          (synthetic.SPELLINGS.to_slice : List Str) s 0 (synthetic.SPELLINGS.to_slice : List Str).length
          (by omega) = Result.ok (.Ok idx) := by convert heq using 2
      rw [hheq, bind_ok]
      have hlt : idx < 2 ^ UScalarTy.Usize.numBits := by omega
      simp only [hlt, ↓reduceDIte, bind_ok, core.result.Result.ok, core.option.Option.and_then,
        synthetic.Context.new.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once]
      unfold Array.index_usize
      have hget : (Array.repeat 25#usize (none : Option U32))[Usize.ofNatCore idx hlt]? = some none := by
        change (List.replicate (25#usize).val (none : Option U32))[(Usize.ofNatCore idx hlt).val]? = some none
        have hval : (Usize.ofNatCore idx hlt).val = idx := by simp only [Usize.ofNatCore_val_eq]
        have hi' : idx < (25#usize).val := by scalar_tac
        rw [hval, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hi'), List.getElem_replicate]
      rw [hget]
    · have hheq : StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp
          (synthetic.SPELLINGS.to_slice : List Str) s 0 (synthetic.SPELLINGS.to_slice : List Str).length
          (by omega) = Result.ok (.Err idx) := by convert heq using 2
      rw [hheq, bind_ok]
      have hlt : idx < 2 ^ UScalarTy.Usize.numBits := by omega
      simp only [hlt, ↓reduceDIte, bind_ok, core.result.Result.ok, core.option.Option.and_then]
  unfold synthetic.Context.new nbe.Known.resolved
  simp only [hcall, bind_ok]; unfold initContext nbe.Known.NONE; rfl

def emptyOwnerMap : storage.packed.OwnerMap :=
  { base := none, «local» := emptyHashMap U32 (U32 × U32), len := 0#usize, undo := none }

theorem ownerMap_default_ok :
    storage.packed.OwnerMap.Insts.CoreDefaultDefault.default = Result.ok emptyOwnerMap := by
  unfold storage.packed.OwnerMap.Insts.CoreDefaultDefault.default
  simp only [core.option.Option.Insts.CoreDefaultDefault.default, hashMap_default_ok,
    core.default.DefaultUsize.default, bind_ok]; rfl

def emptyModuleViews : parse.views.ModuleViews :=
  { modules := emptyMap U32 U32, ordinals_by_name := emptyMap (alloc.sync.Arc Str) U32,
    names := emptyBase (alloc.sync.Arc Str), parents := emptyBase (alloc.vec.Vec U32),
    closures := emptyBase (alloc.vec.Vec U64), base := 0#usize, owners := emptyOwnerMap,
    native_modules := emptyMap U32 (alloc.sync.Arc Str), native_indices := emptyMap (alloc.sync.Arc Str) U32,
    artifacts := emptyMap U32 (alloc.sync.Arc parse.artifact.Installed),
    identities := emptyBase (Option (alloc.sync.Arc Str)), next_row := 0#u32,
    direct_imports := alloc.vec.Vec.new U32, installed_blocks := alloc.vec.Vec.new (alloc.vec.Vec U32),
    copies := emptyMap U32 (alloc.vec.Vec U32), copy_of := emptyMap U32 U32,
    repeated := emptyBase U32, current := none, «local» := emptyMap U32 U32, minted := emptyMap U32 U32,
    partial_definitions := alloc.vec.Vec.new (alloc.sync.Arc env.Decl),
    generation := 0#u64, read_copy_component := false }

theorem moduleViews_default_ok :
    parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok emptyModuleViews := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default
    storage.Base.Insts.CoreDefaultDefault.default storage.Base.new
  simp only [storageMap_default_ok, ownerMap_default_ok,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    core.default.DefaultUsize.default, core.default.DefaultU32.default,
    core.default.DefaultU64.default, core.default.DefaultBool.default, bind_ok]; rfl

def emptyFingerprints : declaration.identical.Fingerprints :=
  { exprs := emptyHashMap U32 U128, levels := emptyHashMap U32 U128,
    names := emptyHashMap U32 U128, constants := emptyHashMap U32 U128 }

theorem fingerprints_default_ok :
    declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = Result.ok emptyFingerprints := by
  unfold declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default
  simp only [hashMap_default_ok, bind_ok]; rfl

def emptyStreamMemo : parse.StreamMemo :=
  { param_ok := alloc.vec.Vec.new U16, deps_ok := alloc.vec.Vec.new U64 }

theorem streamMemo_default_ok :
    parse.StreamMemo.Insts.CoreDefaultDefault.default = Result.ok emptyStreamMemo := by
  unfold parse.StreamMemo.Insts.CoreDefaultDefault.default alloc.vec.Vec.Insts.CoreDefaultDefault.default
  simp only [bind_ok]; rfl

def initUnivArena : verified_arena.Arena level_ast.Univ :=
  { base := emptyBase level_ast.Univ,
    tail := alloc.vec.Vec.from (List.cons .Zero List.nil) (by simp only [List.length_singleton]; scalar_tac),
    «private» := false, leases := 0#usize }

def initUnivInterner : verified_interner.Interner level_ast.Univ U32 :=
  { base := singletonMap .Zero 0#u32, tail := emptyHashMap level_ast.Univ U32,
    «private» := false, leases := 0#usize }

def initUniverses : term.Universes :=
  { levels := initUnivArena, map := initUnivInterner }

def initTerms : term.Terms :=
  { scope := emptyStorage, u := initUniverses, instantiated := emptyHashMap U32 U32,
    instance_params := alloc.vec.Vec.new U32, instance_levels := alloc.vec.Vec.new U32 }

def emptyStr : Str := toStr ""
def emptyMapLedger : env.MapLedger := { label := 0#u64, holders := alloc.vec.Vec.new (U64 × Usize) }
def label1MapLedger : env.MapLedger := { label := 1#u64, holders := alloc.vec.Vec.new (U64 × Usize) }
def label2MapLedger : env.MapLedger := { label := 2#u64, holders := alloc.vec.Vec.new (U64 × Usize) }

def initEnv : env.Environment :=
  { decls := emptyMap U32 (alloc.sync.Arc env.Decl),
    names := { base := emptyBase (alloc.sync.Arc Str),
               tail := alloc.vec.Vec.from (List.cons emptyStr List.nil) (by simp only [List.length_singleton]; scalar_tac),
               «private» := false, leases := 0#usize },
    name_map := singletonMap emptyStr 0#u32,
    name_keys := { base := emptyBase env.NameKey,
                   tail := alloc.vec.Vec.from (List.cons env.NameKey.Root List.nil) (by simp only [List.length_singleton]; scalar_tac),
                   «private» := false, leases := 0#usize },
    name_intern := singletonMap env.NameKey.Root 0#u32,
    compact_name_intern := none, checking_cache := none,
    decls_ledger := emptyMapLedger, names_ledger := label1MapLedger,
    last_label := 1#u64, saved_decls_undo := 0#usize, written := none }

def witnessInp0 : parse.Input :=
  { t := initTerms, env := initEnv, names := initIndexMap, levels := initIndexMap, exprs := emptyIndexMap,
    count := 0#usize, threads := oneThread, checkers := parse.checkers.Checkers.Process,
    jobs := alloc.vec.Vec.new parse.Job, recording_deps := false, import_hints := true,
    stream_memo := emptyStreamMemo, large_checking_release := false, stores := alloc.vec.Vec.new nbe.Store,
    package_verdicts := (nbe.Known.NONE, emptyHashMap U32 Bool),
    base_verdicts := (nbe.Known.NONE, emptyHashMap U32 Bool),
    context := initContext, generations := 1#u64,
    dependencies := { len := 0#usize, pages := alloc.vec.Vec.new (Option (alloc.vec.Vec Bool)) },
    dep_todo := alloc.vec.Vec.new U32, level_param_ids := emptyHashMap U32 U8,
    level_masks := { len := 0#usize, pages := alloc.vec.Vec.new (Option (alloc.vec.Vec (Option U128))) },
    param_mask_table := alloc.slice.Slice.into_vec
      (Array.make 1#usize (List.cons 0#u128 List.nil) (by simp)).to_slice,
    param_mask_ids := emptyHashMap U128 U16,
    expr_param_ok := { len := 0#usize, pages := alloc.vec.Vec.new (Option (alloc.vec.Vec U16)) },
    param_todo := alloc.vec.Vec.new U32, transaction := none,
    dependency_undo := alloc.vec.Vec.new Usize, transaction_failed := false, string_package := false,
    clique := none, views := emptyModuleViews, fingerprints := emptyFingerprints,
    root := false, root_view := none }

theorem quietEval_initUniverses {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default initUniverses := by
  unfold Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default
  apply QuietEval.bind (QuietEval.lift (arena_default_ok level_ast.Univ))
  apply QuietEval.bind (QuietEval.lift (interner_default_ok level_ast.Univ U32))
  apply QuietEval.bind
  · unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
    apply QuietEval.bind (a := (some 0#u32, initUnivArena, initUnivInterner))
    · apply QuietEval.bind (a := 0#usize)
      · exact QuietEval.lift (by
          simp only [emptyArena, emptyBase, verified_arena.Arena.len, storage.Base.impl.len,
            alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
          exact congrArg Result.ok (usize_wrapping_add_eq (by
            simp only [Usize.ofNatCore_val_eq, vec_new_val]; simp)))
      · apply QuietEval.bind (QuietEval.lift (v := true) (by simp [verified_level_store.fits]))
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        apply QuietEval.bind (a := none)
        · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
          apply QuietEval.bind (QuietEval.lift (v := none) (by
            simp [emptyInterner, emptyHashMap, std.collections.hash.map.HashMap.get,
              KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
          apply QuietEval.bind (QuietEval.lift (v := emptyMap level_ast.Univ U32) (by
            simp [emptyInterner, alloc.sync.Arc.deref, lift]))
          unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
          apply QuietEval.bind (QuietEval.lift (v := none) (by
            simp [emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
              KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
          dsimp only
          rw [dite_eq_left_of_eq_true (by simp [emptyMap, core.option.Option.is_none])]
          exact QuietEval.lift rfl
        · dsimp only
          apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
          dsimp only
          have hne : ¬ (0#usize = core.num.Usize.MAX) := by
            intro heq; simp only [core.num.Usize.MAX] at heq; scalar_tac
          have hgt : ¬ (0#usize > UScalar.cast UScalarTy.Usize core.num.U32.MAX) := by
            simp only [GT.gt, not_lt]; scalar_tac
          rw [dite_eq_right_of_eq_false (eq_false hne)]
          apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize core.num.U32.MAX) rfl)
          rw [dite_eq_right_of_eq_false (eq_false hgt)]
          apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by
            simp only [lift]; exact congrArg Result.ok (cast_usize_to_u32_eq rfl)))
          apply QuietEval.bind (QuietEval.lift (v := initUnivArena) (by
            unfold verified_arena.Arena.push emptyArena initUnivArena
            rw [vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac), bind_ok]; simp))
          apply QuietEval.bind
          · unfold Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Generated.Bodies.L000_10
            have hp : ¬ ((emptyInterner level_ast.Univ U32).private = true) := by simp [emptyInterner]
            rw [dite_eq_right_of_eq_false (eq_false hp)]
            apply QuietEval.bind (QuietEval.lift (v := true) (by
              simp [emptyInterner, emptyHashMap, std.collections.hash.map.HashMap.is_empty,
                KernelModel.FiniteMap.empty]))
            rw [dite_eq_left_of_eq_true (eq_true rfl)]
            have hl : ¬ ((emptyInterner level_ast.Univ U32).leases > 0#usize) := by
              simp [emptyInterner, GT.gt]
            rw [dite_eq_right_of_eq_false (eq_false hl)]
            apply QuietEval.bind (by
              unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Generated.Bodies.L000_10
              exact QuietEval.arcExclusiveMut .levelInterner (emptyMap level_ast.Univ U32) _)
            apply QuietEval.bind
            · unfold Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Generated.Bodies.L000_10
              apply QuietEval.bind (QuietEval.lift (v := Sum.inr (singletonMap level_ast.Univ.Zero 0#u32)) (by
                unfold emptyMap singletonMap singletonHashMap putHashMap std.collections.hash.map.HashMap.insert
                  KernelModel.FiniteMap.search
                simp only [emptyHashMap, KernelModel.FiniteMap.empty, core.option.Option.is_none,
                  Option.isNone, ↓reduceIte, bind_ok]
                rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac),
                  bind_ok, bind_ok]; rfl))
              exact QuietEval.lift rfl
            · exact QuietEval.lift (v := initUnivInterner) rfl
          · exact QuietEval.lift (v := (some 0#u32, initUnivArena, initUnivInterner)) rfl
    · exact QuietEval.lift (v := (0#u32, initUniverses)) (by
        simp [core.option.Option.expect, initUniverses])
  · exact QuietEval.lift (v := initUniverses) rfl

theorem quietEval_terms_new {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls Body.Kernel.term.Terms.new initTerms := by
  unfold Body.Kernel.term.Terms.new Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default
  apply QuietEval.bind (QuietEval.lift storage_default_ok)
  apply QuietEval.bind
  · exact quietEval_initUniverses
  · exact QuietEval.lift (v := initTerms) (by
      simp only [hashMap_default_ok, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]; rfl)

theorem quietEval_env_new {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls Body.Kernel.env.Environment.new initEnv := by
  unfold Body.Kernel.env.Environment.new
  apply QuietEval.bind (QuietEval.lift (v :=
    { decls := emptyMap U32 (alloc.sync.Arc env.Decl), names := emptyArena (alloc.sync.Arc Str),
      name_map := emptyMap (alloc.sync.Arc Str) U32, name_keys := emptyArena env.NameKey,
      name_intern := emptyMap env.NameKey U32, compact_name_intern := none,
      checking_cache := none, decls_ledger := emptyMapLedger,
      names_ledger := emptyMapLedger, last_label := 0#u64, saved_decls_undo := 0#usize, written := none }) (by
    unfold env.Environment.Insts.CoreDefaultDefault.default env.MapLedger.Insts.CoreDefaultDefault.default
      alloc.sync.Arc.default storage.Map.Insts.CoreDefaultDefault
    simp only [storageMap_default_ok, arena_default_ok, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      core.default.DefaultU64.default, core.default.DefaultUsize.default, bind_ok]; rfl))
  apply QuietEval.bind (QuietEval.lift (v := emptyStr) (by
    simp [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, emptyStr]))
  apply QuietEval.bind (QuietEval.lift (v := initEnv.names) (by
    unfold verified_arena.Arena.push emptyArena initEnv
    rw [vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac), bind_ok]; simp))
  apply QuietEval.bind (QuietEval.lift (v := initEnv.name_keys) (by
    unfold verified_arena.Arena.push emptyArena initEnv
    rw [vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac), bind_ok]; simp))
  apply QuietEval.bind (a := singletonMap env.NameKey.Root 0#u32)
  · unfold Body.Kernel.storage.Map.insert.i1874914720.LeapRefinement.Host.Generated.Bodies.L000_1
    apply QuietEval.bind (QuietEval.lift (v := Sum.inr (singletonMap env.NameKey.Root 0#u32)) (by
      unfold emptyMap singletonMap singletonHashMap putHashMap std.collections.hash.map.HashMap.insert
        KernelModel.FiniteMap.search
      simp only [emptyHashMap, KernelModel.FiniteMap.empty, core.option.Option.is_none,
        Option.isNone, ↓reduceIte, bind_ok]
      rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac),
        bind_ok, bind_ok]; rfl))
    exact QuietEval.lift rfl
  · apply QuietEval.bind (QuietEval.lift (v := (emptyMap (alloc.sync.Arc Str) U32, fun m => { initEnv with name_map := m })) (by
      unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut initEnv label1MapLedger
      dsimp only; rw [fresh_label_eq (a := 0#u64) (b := 1#u64) rfl]
      simp only [bind_ok]; rfl))
    apply QuietEval.bind (QuietEval.lift (v := emptyStr) (by
      simp [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, emptyStr]))
    apply QuietEval.bind (a := singletonMap emptyStr 0#u32)
    · unfold Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Generated.Bodies.L000_1
      apply QuietEval.bind (QuietEval.lift (v := Sum.inr (singletonMap emptyStr 0#u32)) (by
        unfold emptyMap singletonMap singletonHashMap putHashMap std.collections.hash.map.HashMap.insert
          KernelModel.FiniteMap.search
        simp only [emptyHashMap, KernelModel.FiniteMap.empty, core.option.Option.is_none,
          Option.isNone, ↓reduceIte, bind_ok]
        rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac),
          bind_ok, bind_ok]; rfl))
      exact QuietEval.lift rfl
    · exact QuietEval.lift rfl

theorem quietEval_newInput {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.Input.new oneThread) witnessInp0 := by
  unfold Body.Kernel.parse.Input.new
  apply QuietEval.bind quietEval_terms_new
  apply QuietEval.bind quietEval_env_new
  exact QuietEval.lift (by
    simp only [indexMap_init_ok, indexMap_default_ok, streamMemo_default_ok, hashMap_default_ok,
      context_new_init_ok, node_memo.NodeMemo.Insts.CoreDefaultDefault.default,
      moduleViews_default_ok, fingerprints_default_ok, lift, alloc.sync.Arc.new, bind_ok]
    rfl)

/-! ### Step 2: `strName 0 "D"` → `(1#u32, witnessInp1)` -/

def nameKeyD : env.NameKey := env.NameKey.Str 0#u32 strD

def env1 : env.Environment :=
  { initEnv with
    names := { base := emptyBase (alloc.sync.Arc Str),
               tail := alloc.vec.Vec.from (List.cons emptyStr (List.cons strD List.nil)) (by simp; scalar_tac),
               «private» := false, leases := 0#usize },
    name_map := pairMap emptyStr 0#u32 strD 1#u32,
    name_keys := { base := emptyBase env.NameKey,
                   tail := alloc.vec.Vec.from (List.cons env.NameKey.Root (List.cons nameKeyD List.nil)) (by simp; scalar_tac),
                   «private» := false, leases := 0#usize },
    name_intern := pairMap env.NameKey.Root 0#u32 nameKeyD 1#u32,
    names_ledger := label2MapLedger,
    last_label := 2#u64 }

def witnessInp1 : parse.Input := { witnessInp0 with env := env1 }

theorem needs_escape_strD : env.needs_escape strD = Result.ok false := by
  have hb : core.str.Str.as_bytes strD = Result.ok (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)) := by
    unfold core.str.Str.as_bytes strD stringToStr; rfl
  unfold env.needs_escape
  rw [hb, bind_ok]
  have hempty : core.slice.Slice.is_empty (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)) = Result.ok false := by
    simp [core.slice.Slice.is_empty, Slice.from_val]
  rw [hempty, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hidx : (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)).index_usize 0#usize = Result.ok 68#u8 := by
    simp [Slice.index_usize, Slice.from_val]
  rw [hidx, bind_ok]
  have hne35 : ¬ (68#u8 = 35#u8) := by decide
  simp only [hne35, ↓reduceIte]
  rw [env.needs_escape_loop.eq_1]
  have hlen : (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)).len = 1#usize := by
    apply uscalar_eq_of_val; simp [Slice.len, Slice.from_val, Usize.ofNatCore_val_eq]
  have hlt01 : 0#usize < 1#usize := by scalar_tac
  have hne46 : ¬ (68#u8 = 46#u8) := by decide
  have hne194 : ¬ (68#u8 = 194#u8) := by decide
  have hadd01 : Usize.wrapping_add 0#usize 1#usize = 1#usize := usize_wrapping_add_eq (by scalar_tac)
  simp only [hlen, hlt01, ↓reduceIte, hidx, bind_ok, hne46, hne194, lift]
  rw [hadd01]
  have hloop1 : env.needs_escape_loop (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)) 1#usize 68#u8 =
      Result.ok (Sum.inr ()) := by
    rw [env.needs_escape_loop.eq_1]
    have hnotlt : ¬ (1#usize < 1#usize) := by scalar_tac
    simp only [hlen, hnotlt, ↓reduceIte]
  change (do let s ← env.needs_escape_loop (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)) 1#usize 68#u8; _) = _
  rw [hloop1]
  exact Aeneas.Std.bind_ok (Sum.inr ()) _

theorem quietEval_strName_D {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.Input.str_name witnessInp0 0#u32 strD) (1#u32, witnessInp1) := by
  unfold Body.Kernel.parse.Input.str_name
  apply QuietEval.bind (a := (1#u32, env1))
  · unfold Body.Kernel.env.Environment.str_name
    apply QuietEval.bind (QuietEval.lift (v := "") (by rfl))
    apply QuietEval.bind (a := (1#u32, env1, ""))
    · unfold Body.Kernel.env.Environment.str_name_in
      apply QuietEval.bind (QuietEval.lift (v := (none, fun _ => none)) (by
        simp [witnessInp0, initEnv, core.option.Option.as_mut]))
      dsimp only
      apply QuietEval.bind (QuietEval.lift (v := strD) (by
        simp [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from]))
      unfold Body.Kernel.env.Environment.intern_name_in
      apply QuietEval.bind (a := 1#usize)
      · exact QuietEval.lift (by
          simp only [witnessInp0, initEnv, emptyBase, verified_arena.Arena.len, storage.Base.impl.len,
            alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
          exact congrArg Result.ok (usize_wrapping_add_eq (by
            simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp)))
      apply QuietEval.bind (QuietEval.lift (tryFrom_usize_to_u32_eq (b := 1#u32) rfl))
      apply QuietEval.bind (QuietEval.lift (v := 1#u32) (by simp [core.result.Result.expect]))
      have hsearchNK : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
          env.NameKey.Insts.CoreCmpEq nameKeyD
          (singletonHashMap env.NameKey.Root 0#u32).contents.entries = Result.ok none := by
        unfold singletonHashMap putHashMap emptyHashMap KernelModel.FiniteMap.search
        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
          List.filter_nil, bind_ok]
        have hne : env.NameKey.Insts.CoreCmpPartialEqNameKey.eq env.NameKey.Root nameKeyD = Result.ok false := by
          unfold env.NameKey.Insts.CoreCmpPartialEqNameKey.eq nameKeyD
          simp [env.NameKey.read_discriminant]
        simp only [env.NameKey.Insts.CoreCmpEq, hne, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
      have hlen2 : (singletonHashMap env.NameKey.Root 0#u32).contents.entries.length + 1 ≤ Usize.max := by
        simp [singletonHashMap, putHashMap, emptyHashMap, KernelModel.FiniteMap.put,
          KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase]; scalar_tac
      let ve0 : std.collections.hash.map.VacantEntry env.NameKey U32 alloc.alloc.Global :=
        { keyValue := nameKeyD, value := none }
      let backEntry : storage.Entry env.NameKey U32 → storage.Map env.NameKey U32 := fun e1 =>
        let ve := match e1 with | storage.Entry.Vacant (storage.VacantEntry.Local ve1) => ve1 | _ => ve0
        let hm := match ve.value with
          | none => singletonHashMap env.NameKey.Root 0#u32
          | some v => { contents := (singletonHashMap env.NameKey.Root 0#u32).contents.put nameKeyD v,
                        sizeBound := by
                          have h1 : ((singletonHashMap env.NameKey.Root 0#u32).contents.erase nameKeyD).entries.length ≤
                              (singletonHashMap env.NameKey.Root 0#u32).contents.entries.length := by
                            simp only [KernelModel.FiniteMap.erase]; exact List.length_filter_le _ _
                          simp only [KernelModel.FiniteMap.put, List.length_cons]; omega }
        { flat := none, «local» := hm, removed := emptyHashSet env.NameKey, len := 0#usize, undo := none }
      apply QuietEval.bind (a := (storage.Entry.Vacant (storage.VacantEntry.Local ve0), backEntry))
      · unfold Body.Kernel.storage.Map.entry.i304760557.LeapRefinement.Host.Generated.Bodies.L001_1
        split
        · split
          · exact QuietEval.lift (by
              unfold witnessInp0 initEnv singletonMap std.collections.hash.map.HashMap.entry
              unfold nameKeyD at hsearchNK
              rw [hsearchNK, bind_ok]
              rw [dite_eq_left_of_eq_true (eq_true hlen2), bind_ok]
              apply congrArg Result.ok; apply Prod.ext
              · rfl
              · funext e1; cases e1 with
                | Occupied _ => rfl
                | Vacant ve => cases ve with
                  | Local v => cases v with | mk kv val => cases val <;> rfl
                  | Overlay _ _ => rfl)
          · rename_i hno; exact absurd rfl hno
        · rename_i hno; exact absurd rfl hno
      dsimp only
      apply QuietEval.bind (QuietEval.lift (v := ((nameKeyD, storage.VacantEntry.Local ve0),
          fun ve => storage.VacantEntry.Local (match ve with | storage.VacantEntry.Local ve2 => ve2 | x => ve0))) (by
        unfold storage.VacantEntry.with_key
        simp [ve0, std.collections.hash.map.VacantEntry.key, env.NameKey.Insts.CoreCloneClone.clone,
          core.clone.impls.CloneU32.clone, nameKeyD, alloc.sync.Arc.clone, lift, bind_ok]
        funext ve; cases ve <;> rfl))
      dsimp only
      apply QuietEval.bind (a := Sum.inl ("", nameKeyD, strD))
      · apply QuietEval.bind (a := (strD, ""))
        · unfold Body.Kernel.env.format_str_display
          rw [dite_eq_left_of_eq_true (eq_true rfl)]
          exact QuietEval.lift (by
            simp only [alloc.sync.Arc.deref, lift, bind_ok, needs_escape_strD,
              Bool.false_eq_true, ↓reduceIte, alloc.sync.Arc.clone])
        · exact QuietEval.lift rfl
      dsimp only
      apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
        simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
      apply QuietEval.bind (QuietEval.lift (v := ()) (by
        unfold massert
        have hne : (1#usize != core.num.Usize.MAX) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq; simp only [core.num.Usize.MAX] at heq; scalar_tac
        simp [hne]))
      apply QuietEval.bind (a := storage.VacantEntry.Local { keyValue := nameKeyD, value := some 1#u32 })
      · unfold Body.Kernel.storage.VacantEntry.insert.i1184086802.LeapRefinement.Host.Generated.Bodies.L001_1
        exact QuietEval.lift (by simp [ve0, std.collections.hash.map.VacantEntry.insert, bind_ok])
      apply QuietEval.bind (a := (1#u32, env1))
      · unfold Body.Kernel.env.Environment.record_new_name
        apply QuietEval.bind (QuietEval.lift (v := env1.name_keys) (by
          unfold witnessInp0 verified_arena.Arena.push initEnv env1
          rw [vec_push_eq (h := by rw [vec_from_val]; simp; scalar_tac), bind_ok]
          simp))
        apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) (by simp))
        dsimp only
        apply QuietEval.bind (QuietEval.lift (v := strD) (by simp [alloc.sync.Arc.clone, lift]))
        apply QuietEval.bind (QuietEval.lift (v := env1.names) (by
          unfold witnessInp0 verified_arena.Arena.push initEnv env1
          rw [vec_push_eq (h := by rw [vec_from_val]; simp; scalar_tac), bind_ok]
          simp))
        apply QuietEval.bind (QuietEval.lift (v := false) (by
          unfold witnessInp0 env.MapLedger.held initEnv label1MapLedger env.MapLedger.entry
          rw [env.MapLedger.entry_loop.eq_1]
          have hlen0 : (alloc.vec.Vec.new (U64 × Usize)).len = 0#usize := by
            apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
          have hlt : ¬ (0#usize < 0#usize) := by scalar_tac
          rw [hlen0, ite_eq_right hlt, bind_ok]; rfl))
        rw [dite_eq_right_of_eq_false (by simp)]
        apply QuietEval.bind (QuietEval.read_exclusive .nameMap (singletonMap emptyStr 0#u32))
        dsimp only
        apply QuietEval.bind (a := (true, pairMap emptyStr 0#u32 strD 1#u32))
        · unfold Body.Kernel.storage.Map.insert_if_absent.i4220855287.LeapRefinement.Host.Generated.Bodies.L000_1
          have hsearchStr : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
              (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) strD
              (singletonHashMap emptyStr 0#u32).contents.entries = Result.ok none := by
            unfold singletonHashMap putHashMap emptyHashMap KernelModel.FiniteMap.search
            simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
              List.filter_nil, bind_ok]
            have hne : alloc.sync.Arc.eq Str.Insts.CoreCmpPartialEqStr emptyStr strD = Result.ok false := by
              have hne_str : emptyStr ≠ strD := by
                intro heq
                have hlen := congrArg (fun s => s.val.length) heq
                simp [emptyStr, strD, stringToStr, toStr, toStrOfLe, Slice.from_val] at hlen
              change Str.Insts.CoreCmpPartialEqStr.eq emptyStr strD = Result.ok false
              unfold Str.Insts.CoreCmpPartialEqStr.eq
              simp [hne_str]
            rw [hne, Aeneas.Std.bind_ok, ite_eq_right (fun h => absurd h Bool.false_ne_true)]; rfl
          have hlen2s : (singletonHashMap emptyStr 0#u32).contents.entries.length + 1 ≤ Usize.max := by
            simp [singletonHashMap, putHashMap, emptyHashMap, KernelModel.FiniteMap.put,
              KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase]; scalar_tac
          apply QuietEval.bind (QuietEval.lift (v := Sum.inr (true, pairMap emptyStr 0#u32 strD 1#u32)) (by
            unfold singletonMap pairMap pairHashMap putHashMap std.collections.hash.map.HashMap.entry
            simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
            rw [hsearchStr, bind_ok, dite_eq_left_of_eq_true (eq_true hlen2s), bind_ok]
            simp only [std.collections.hash.map.VacantEntry.insert, bind_ok]; rfl))
          exact QuietEval.lift rfl
        · exact QuietEval.lift (by
            have hfl := fresh_label_eq (a := 1#u64) (b := 2#u64) rfl
            simp only [witnessInp0, initEnv, env1, label1MapLedger, label2MapLedger, backEntry, hfl, bind_ok]
            rfl)
      · exact QuietEval.lift rfl
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl

/-! ### Step 3: `level (.Succ 0#u32)` → `(1#u32, witnessInp2)` -/

def univArena2 : verified_arena.Arena level_ast.Univ :=
  { base := emptyBase level_ast.Univ,
    tail := alloc.vec.Vec.from (List.cons .Zero (List.cons (.Succ 0#u32) List.nil)) (by simp; scalar_tac),
    «private» := false, leases := 0#usize }

def univInterner2 : verified_interner.Interner level_ast.Univ U32 :=
  { base := pairMap .Zero 0#u32 (.Succ 0#u32) 1#u32, tail := emptyHashMap level_ast.Univ U32,
    «private» := false, leases := 0#usize }

def universes2 : term.Universes :=
  { levels := univArena2, map := univInterner2 }

def terms2 : term.Terms :=
  { initTerms with u := universes2 }

def witnessInp2 : parse.Input := { witnessInp1 with t := terms2 }

theorem quietEval_level_one {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.Input.level witnessInp1 (.Succ 0#u32)) (1#u32, witnessInp2) := by
  unfold Body.Kernel.parse.Input.level Body.Kernel.term.Terms.level
    Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (1#u32, terms2))
  · apply QuietEval.bind (a := (1#u32, universes2))
    · apply QuietEval.bind (a := (some 1#u32, univArena2, univInterner2))
      · apply QuietEval.bind (a := 1#usize)
        · exact QuietEval.lift (by
            unfold witnessInp1 witnessInp0 initTerms initUniverses initUnivArena
              verified_arena.Arena.len storage.Base.impl.len emptyBase
            simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
            exact congrArg Result.ok (usize_wrapping_add_eq (by
              simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp)))
        · apply QuietEval.bind (QuietEval.lift (v := true) (by
            unfold verified_level_store.fits
            simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
            have hlt : 0#usize < 1#usize := by scalar_tac
            rw [decide_eq_true hlt]))
          rw [dite_eq_left rfl]
          apply QuietEval.bind (a := none)
          · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
            apply QuietEval.bind (QuietEval.lift (v := none) (by
              simp [witnessInp1, witnessInp0, initTerms, initUniverses, initUnivInterner, emptyHashMap,
                std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
            apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) (by
              simp [witnessInp1, witnessInp0, initTerms, initUniverses, initUnivInterner, alloc.sync.Arc.deref, lift]))
            unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
            apply QuietEval.bind (QuietEval.lift (v := none) (by
              unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
                KernelModel.FiniteMap.search
              simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
              have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
              simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte,
                KernelModel.FiniteMap.search]; rfl))
            dsimp only
            rw [dite_eq_left_of_eq_true (by simp [singletonMap, core.option.Option.is_none])]
            exact QuietEval.lift rfl
          · dsimp only
            apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
            dsimp only
            have hne : ¬ (1#usize = core.num.Usize.MAX) := by
              intro heq; simp only [core.num.Usize.MAX] at heq; scalar_tac
            have hgt : ¬ (1#usize > UScalar.cast UScalarTy.Usize core.num.U32.MAX) := by
              simp only [GT.gt, not_lt]
              have hc : UScalar.cast UScalarTy.Usize core.num.U32.MAX = Usize.ofNatCore U32.max (by scalar_tac) :=
                cast_u32_to_usize_eq (by simp [core.num.U32.MAX, Usize.ofNatCore_val_eq, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits])
              rw [hc]; scalar_tac
            rw [dite_eq_right_of_eq_false (eq_false hne)]
            apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize core.num.U32.MAX) rfl)
            rw [dite_eq_right_of_eq_false (eq_false hgt)]
            apply QuietEval.bind (QuietEval.lift (v := 1#u32) (by
              simp only [lift]; exact congrArg Result.ok (cast_usize_to_u32_eq rfl)))
            apply QuietEval.bind (QuietEval.lift (v := univArena2) (by
              unfold verified_arena.Arena.push witnessInp1 witnessInp0 initTerms initUniverses initUnivArena univArena2
              rw [vec_push_eq (h := by rw [vec_from_val]; simp; scalar_tac), bind_ok]
              simp))
            apply QuietEval.bind
            · unfold Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Generated.Bodies.L000_10
              split
              · rename_i hp; simp [witnessInp1, witnessInp0, initTerms, initUniverses, initUnivInterner] at hp
              · apply QuietEval.bind (QuietEval.lift (v := true) (by
                  simp [witnessInp1, witnessInp0, initTerms, initUniverses, initUnivInterner, emptyHashMap,
                    std.collections.hash.map.HashMap.is_empty, KernelModel.FiniteMap.empty]))
                split
                · split
                  · rename_i hl; simp [witnessInp1, witnessInp0, initTerms, initUniverses, initUnivInterner, GT.gt] at hl
                  · exact by
                      apply QuietEval.bind (by
                        unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Generated.Bodies.L000_10
                        exact QuietEval.arcExclusiveMut .levelInterner (singletonMap level_ast.Univ.Zero 0#u32) _)
                      apply QuietEval.bind
                      · unfold Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Generated.Bodies.L000_10
                        apply QuietEval.bind (QuietEval.lift (v := Sum.inr (pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32)) (by
                          unfold singletonMap pairMap pairHashMap putHashMap std.collections.hash.map.HashMap.insert
                          simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
                          have hsearch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
                              level_ast.Univ.Insts.CoreCmpEq (.Succ 0#u32)
                              (singletonHashMap level_ast.Univ.Zero 0#u32).contents.entries = Result.ok none := by
                            unfold singletonHashMap putHashMap emptyHashMap KernelModel.FiniteMap.search
                            simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                              List.filter_nil, bind_ok]
                            have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
                            simp only [level_ast.Univ.Insts.CoreCmpEq, hne, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
                          rw [hsearch, bind_ok]
                          rw [withContents_eq _ _ _, bind_ok, bind_ok]; rfl))
                        exact QuietEval.lift rfl
                      · exact QuietEval.lift (v := univInterner2) rfl
                · rename_i hno; exact absurd rfl hno
            · exact QuietEval.lift (v := (some 1#u32, univArena2, univInterner2)) rfl
      · exact QuietEval.lift (v := (1#u32, universes2)) (by
          simp [core.option.Option.expect, universes2])
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl


/-! ### Steps 4 & 5: `node (.Sort 0)` (Prop) and `node (.Sort 1)` (Type) -/

def packedSort (u : U32) : scope_backend.PackedNode :=
  { a := u, b := 0#u32, u := 0#u32, kind := scope_backend.PackedKind.Sort, flags := 0#u8, rng := 0#u16 }

def hashSort0 : U64 :=
  core.num.U64.wrapping_add (core.num.U64.wrapping_mul 3#u64 17380933483125451205#u64) 0#u64

def tagSort0 : U32 := UScalar.cast UScalarTy.U32 hashSort0

def hashSort1 : U64 :=
  core.num.U64.wrapping_add (core.num.U64.wrapping_mul 3#u64 17380933483125451205#u64) 1#u64

def tagSort1 : U32 := UScalar.cast UScalarTy.U32 hashSort1

def scope1 : scope_backend.Storage :=
  { emptyStorage with
    packed := { emptyStorage.packed with
      tail := alloc.vec.Vec.from (List.cons (packedSort 0#u32) List.nil) (by simp; scalar_tac) }
    hints := { emptyStorage.hints with
      heads := { emptyStorage.hints.heads with base := singletonMap tagSort0 0#u32 }
      min_id := 0#u32 } }

def scope2 : scope_backend.Storage :=
  { scope1 with
    packed := { scope1.packed with
      tail := alloc.vec.Vec.from (List.cons (packedSort 0#u32) (List.cons (packedSort 1#u32) List.nil))
        (by simp; scalar_tac) }
    hints := { scope1.hints with
      heads := { scope1.hints.heads with base := pairMap tagSort0 0#u32 tagSort1 1#u32 }
      min_id := 0#u32 } }

def witnessInp3_good : parse.Input :=
  { witnessInp2 with t := { witnessInp2.t with scope := scope1 } }

def witnessInp4_good : parse.Input :=
  { witnessInp3_good with t := { witnessInp3_good.t with scope := scope2 } }

def witnessInp2_bad : parse.Input :=
  { witnessInp1 with t := { witnessInp1.t with scope := scope1 } }

theorem fingerprint_sort0 :
    verified_node_eq.fingerprint (.Sort 0#u32) = Result.ok hashSort0 := by
  unfold verified_node_eq.fingerprint verified_node_eq.mix_hint hashSort0
  have hc : UScalar.cast UScalarTy.U64 0#u32 = 0#u64 := by apply uscalar_eq_of_val; rfl
  simp only [lift, hc, bind_ok]

theorem fingerprint_sort1 :
    verified_node_eq.fingerprint (.Sort 1#u32) = Result.ok hashSort1 := by
  unfold verified_node_eq.fingerprint verified_node_eq.mix_hint hashSort1
  have hc : UScalar.cast UScalarTy.U64 1#u32 = 1#u64 := by apply uscalar_eq_of_val; rfl
  simp only [lift, hc, bind_ok]

theorem arena_try_get_univ0 {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec level_ast.Univ) (h0 : tail.val[0]? = some level_ast.Univ.Zero) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
        { base := emptyBase level_ast.Univ, tail := tail, «private» := false, leases := 0#usize } 0#usize)
      (some level_ast.Univ.Zero) := by
  unfold Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
    Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := emptyBase level_ast.Univ) (by simp [alloc.sync.Arc.deref, lift]))
  apply QuietEval.bind (QuietEval.lift (v := none) (by
    unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref]))
  apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
    unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
  apply QuietEval.bind (QuietEval.lift (v := some level_ast.Univ.Zero) (by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref, h0]))
  exact QuietEval.lift rfl

theorem arena_try_get_univ1 {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec level_ast.Univ) (h1 : tail.val[1]? = some (.Succ 0#u32)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
        { base := emptyBase level_ast.Univ, tail := tail, «private» := false, leases := 0#usize } 1#usize)
      (some (.Succ 0#u32)) := by
  unfold Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
    Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := emptyBase level_ast.Univ) (by simp [alloc.sync.Arc.deref, lift]))
  apply QuietEval.bind (QuietEval.lift (v := none) (by
    unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref]))
  apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
    unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
  apply QuietEval.bind (QuietEval.lift (v := some (.Succ 0#u32)) (by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref, h1]))
  exact QuietEval.lift rfl

theorem quietEval_level_allowed_zero {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec level_ast.Univ) (h0 : tail.val[0]? = some level_ast.Univ.Zero)
    (params : Slice U32) :
    QuietEval tls
      (Body.Kernel.verified_level_scope.allowed
        { base := emptyBase level_ast.Univ, tail := tail, «private» := false, leases := 0#usize } 0#u32 params)
      true := by
  unfold Body.Kernel.verified_level_scope.allowed
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (arena_try_get_univ0 tail h0))
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr true) rfl)
  exact MQuietEval.lift rfl

theorem quietEval_level_allowed_one {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec level_ast.Univ)
    (h0 : tail.val[0]? = some level_ast.Univ.Zero)
    (h1 : tail.val[1]? = some (.Succ 0#u32))
    (params : Slice U32) :
    QuietEval tls
      (Body.Kernel.verified_level_scope.allowed
        { base := emptyBase level_ast.Univ, tail := tail, «private» := false, leases := 0#usize } 1#u32 params)
      true := by
  unfold Body.Kernel.verified_level_scope.allowed
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (arena_try_get_univ1 tail h1))
  dsimp only
  apply MQuietEval.bind (a := Sum.inr true)
  · split
    · apply MQuietEval.bind (MQuietEval.call (v := true) (quietEval_level_allowed_zero tail h0 params))
      exact MQuietEval.lift rfl
    · rename_i hno; exact absurd (by scalar_tac) hno
  · exact MQuietEval.lift rfl

theorem quietEval_find_hinted_none {p : Nat} {tls : ThreadLocal p}
    (s : scope_backend.Storage) (hash : U64) (node : expr_ast.Node) (leaf : Bool)
    (hpacked : s.hints.packed = none) :
    QuietEval tls
      (Body.Kernel.scope_backend.Storage.find_hinted_loop0 none s hash true node leaf)
      none := by
  unfold Body.Kernel.scope_backend.Storage.find_hinted_loop0
  apply QuietEval.ofMutual
  dsimp only
  split
  · apply MQuietEval.bind (MQuietEval.lift (v := none) (by
      simp [hpacked, core.option.Option.as_ref]))
    exact MQuietEval.lift rfl
  · rename_i hno; exact absurd rfl hno

theorem next_index_0 : scope_backend.next_index 0#usize = Result.ok (some 0#u32) := by
  unfold scope_backend.next_index
  rw [tryFrom_usize_to_u32_eq (b := 0#u32) rfl, bind_ok]
  simp only [core.result.Result.ok, bind_ok, core.option.Option.filter,
    scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once]
  have hne : (0#u32 != core.num.U32.MAX) = true := by
    simp only [bne_iff_ne, ne_eq, core.num.U32.MAX, U32.rMax]; intro heq; scalar_tac
  simp [hne]

theorem next_index_1 : scope_backend.next_index 1#usize = Result.ok (some 1#u32) := by
  unfold scope_backend.next_index
  rw [tryFrom_usize_to_u32_eq (b := 1#u32) rfl, bind_ok]
  simp only [core.result.Result.ok, bind_ok, core.option.Option.filter,
    scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once]
  have hne : (1#u32 != core.num.U32.MAX) = true := by
    simp only [bne_iff_ne, ne_eq, core.num.U32.MAX, U32.rMax]; intro heq; scalar_tac
  simp [hne]

theorem quietEval_storage_construct_prop {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec level_ast.Univ)
    (hlen : 0 < tail.val.length)
    (h0 : tail.val[0]? = some level_ast.Univ.Zero) :
    QuietEval tls
      (Body.Kernel.scope_backend.Storage.construct emptyStorage (.Sort 0#u32)
        { base := emptyBase level_ast.Univ, tail := tail, «private» := false, leases := 0#usize })
      (some 0#u32, scope1) := by
  unfold Body.Kernel.scope_backend.Storage.construct
  apply QuietEval.bind (QuietEval.lift (v := Usize.ofNatCore tail.val.length (by scalar_tac)) (by
    unfold verified_arena.Arena.len storage.Base.impl.len emptyBase
    simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
    exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))))
  apply QuietEval.bind (QuietEval.lift (v := true) (by
    unfold verified_leaf_scope.levels_before
    simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
    have hlt : 0#usize < Usize.ofNatCore tail.val.length (by scalar_tac) := by
      change (0#usize).val < (Usize.ofNatCore tail.val.length (by scalar_tac)).val
      rw [Usize.ofNatCore_val_eq]; exact hlen
    rw [decide_eq_true hlt]))
  split
  · apply QuietEval.bind (a := false)
    · unfold Body.Kernel.verified_leaf_scope.parameters
      apply QuietEval.bind (QuietEval.lift (v := (Aeneas.Std.Array.empty U32).to_slice) rfl)
      apply QuietEval.bind (quietEval_level_allowed_zero tail h0 _)
      exact QuietEval.lift rfl
    · unfold Body.Kernel.scope_backend.Storage.node
      dsimp only
      apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
        unfold emptyStorage emptyArena emptyBase verified_arena.Arena.len storage.Base.impl.len
        simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
        exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))))
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_node_eq.children_before; simp [bind_ok]))
      split
      · apply QuietEval.bind (QuietEval.lift (v := hashSort0) (by
          exact fingerprint_sort0))
        apply QuietEval.bind (a := Sum.inl ())
        · split
          · apply QuietEval.bind (QuietEval.lift (v := true) (by
              simp))
            apply QuietEval.bind (a := none)
            · unfold Body.Kernel.scope_backend.Storage.find_hinted
              apply QuietEval.bind (QuietEval.lift (v := tagSort0) rfl)
              apply QuietEval.bind (a := none)
              · split
                · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.lift (v := none) (by
                    simp [emptyStorage, emptyTermHints, emptyInterner, emptyHashMap,
                      std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
                  apply QuietEval.bind (QuietEval.lift (v := emptyMap U32 U32) (by
                    simp [emptyStorage, emptyTermHints, emptyInterner, alloc.sync.Arc.deref, lift]))
                  unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.lift (v := none) (by
                    simp [emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
                      KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
                  split
                  · exact QuietEval.lift rfl
                  · rename_i hno; exact absurd rfl hno
                · rename_i hno; exact absurd rfl hno
              · exact quietEval_find_hinted_none emptyStorage hashSort0 (.Sort 0#u32) false rfl
            · exact QuietEval.lift rfl
          · rename_i hno; exact absurd rfl hno
        · dsimp only
          let s_pushed : scope_backend.Storage :=
            { emptyStorage with
              packed := { emptyStorage.packed with
                tail := alloc.vec.Vec.from (List.cons (packedSort 0#u32) List.nil) (by simp; scalar_tac) } }
          apply QuietEval.bind (a := (some (some 0#u32), s_pushed))
          · unfold Body.Kernel.scope_backend.Storage.try_push_inline
            dsimp only
            apply QuietEval.bind (QuietEval.lift (v := Sum.inl (packedSort 0#u32)) (by
              simp [packedSort, core.convert.num.FromU8Bool.from, lift, bind_ok]))
            exact QuietEval.lift (by
              have hlen0 : emptyStorage.packed.len = Result.ok 0#usize := by
                unfold emptyStorage emptyArena emptyBase verified_arena.Arena.len storage.Base.impl.len
                simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
                exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))
              dsimp only; rw [hlen0, bind_ok, next_index_0, bind_ok]
              have hpush : emptyStorage.packed.push (packedSort 0#u32) = Result.ok s_pushed.packed := by
                unfold verified_arena.Arena.push emptyStorage emptyArena s_pushed
                rw [vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac), bind_ok]
                congr 2
              rw [hpush]; exact bind_ok _ _)
          · dsimp only
            apply QuietEval.bind (QuietEval.lift (v := Sum.inl (s_pushed, 0#u32)) rfl)
            dsimp only
            apply QuietEval.bind (QuietEval.lift (v := tagSort0) rfl)
            apply QuietEval.bind (a := scope1.hints)
            · unfold Body.Kernel.scope_backend.TermHints.insert
              apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by
                have hlt : 0#u32 < core.num.U32.MAX := by simp [core.num.U32.MAX, U32.rMax]
                simp [s_pushed, emptyStorage, emptyTermHints, hlt]))
              apply QuietEval.bind (a := none)
              · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
                apply QuietEval.bind (QuietEval.lift (v := none) (by
                  simp [s_pushed, emptyStorage, emptyTermHints, emptyInterner, emptyHashMap,
                    std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
                apply QuietEval.bind (QuietEval.lift (v := emptyMap U32 U32) (by
                  simp [s_pushed, emptyStorage, emptyTermHints, emptyInterner, alloc.sync.Arc.deref, lift]))
                unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
                apply QuietEval.bind (QuietEval.lift (v := none) (by
                  simp [emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
                    KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
                split
                · exact QuietEval.lift rfl
                · rename_i hno; exact absurd rfl hno
              · dsimp only
                apply QuietEval.bind (a := scope1.hints.heads)
                · unfold Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Generated.Bodies.L000_9
                  split
                  · rename_i hp; simp [s_pushed, emptyStorage, emptyTermHints, emptyInterner] at hp
                  · apply QuietEval.bind (QuietEval.lift (v := true) (by
                      simp [s_pushed, emptyStorage, emptyTermHints, emptyInterner, emptyHashMap,
                        std.collections.hash.map.HashMap.is_empty, KernelModel.FiniteMap.empty]))
                    split
                    · split
                      · rename_i hl; simp [s_pushed, emptyStorage, emptyTermHints, emptyInterner, GT.gt] at hl
                      · apply QuietEval.bind (by
                          unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i1054060982.LeapRefinement.Host.Generated.Bodies.L000_9
                          exact QuietEval.arcExclusiveMut .hintMap (emptyMap U32 U32) _)
                        apply QuietEval.bind (a := singletonMap tagSort0 0#u32)
                        · unfold Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Generated.Bodies.L000_9
                          apply QuietEval.bind (QuietEval.lift (v := Sum.inr (singletonMap tagSort0 0#u32)) (by
                            unfold emptyMap singletonMap singletonHashMap putHashMap emptyHashMap
                              std.collections.hash.map.HashMap.insert KernelModel.FiniteMap.search
                            simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte,
                              KernelModel.FiniteMap.empty, bind_ok]
                            rw [withContents_eq _ _ _, bind_ok, bind_ok]; rfl))
                          exact QuietEval.lift rfl
                        · exact QuietEval.lift (v := scope1.hints.heads) rfl
                    · rename_i hno; exact absurd rfl hno
                · exact QuietEval.lift rfl
            · exact QuietEval.lift rfl
      · rename_i hno; exact absurd rfl hno
  · rename_i hno; exact absurd rfl hno

theorem quietEval_storage_construct_type {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls
      (Body.Kernel.scope_backend.Storage.construct scope1 (.Sort 1#u32) univArena2)
      (some 1#u32, scope2) := by
  unfold Body.Kernel.scope_backend.Storage.construct
  apply QuietEval.bind (QuietEval.lift (v := 2#usize) (by
    unfold univArena2 verified_arena.Arena.len storage.Base.impl.len emptyBase
    simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
    exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))))
  apply QuietEval.bind (QuietEval.lift (v := true) (by
    unfold verified_leaf_scope.levels_before
    simp only [lift, cast_u32_to_usize_eq (a := 1#u32) (b := 1#usize) rfl, bind_ok]
    have hlt : 1#usize < 2#usize := by scalar_tac
    rw [decide_eq_true hlt]))
  split
  · apply QuietEval.bind (a := false)
    · unfold Body.Kernel.verified_leaf_scope.parameters
      apply QuietEval.bind (QuietEval.lift (v := (Aeneas.Std.Array.empty U32).to_slice) rfl)
      apply QuietEval.bind (quietEval_level_allowed_one univArena2.tail
        (by simp [univArena2]) (by simp [univArena2]) _)
      exact QuietEval.lift rfl
    · unfold Body.Kernel.scope_backend.Storage.node
      dsimp only
      apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
        unfold scope1 emptyStorage emptyArena emptyBase verified_arena.Arena.len storage.Base.impl.len
        simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
        exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))))
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_node_eq.children_before; simp [bind_ok]))
      split
      · apply QuietEval.bind (QuietEval.lift (v := hashSort1) (by
          exact fingerprint_sort1))
        apply QuietEval.bind (a := Sum.inl ())
        · split
          · apply QuietEval.bind (QuietEval.lift (v := true) (by
              simp))
            apply QuietEval.bind (a := none)
            · unfold Body.Kernel.scope_backend.Storage.find_hinted
              apply QuietEval.bind (QuietEval.lift (v := tagSort1) rfl)
              apply QuietEval.bind (a := none)
              · split
                · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.lift (v := none) (by
                    simp [scope1, emptyStorage, emptyTermHints, emptyInterner, emptyHashMap,
                      std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
                  apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) (by
                    simp [scope1, emptyStorage, emptyTermHints, emptyInterner, alloc.sync.Arc.deref, lift]))
                  unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.lift (v := none) (by
                    unfold singletonMap singletonHashMap putHashMap emptyHashMap
                      std.collections.hash.map.HashMap.get KernelModel.FiniteMap.search
                    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                      List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
                    have hne : core.cmp.impls.PartialEqU32.eq tagSort0 tagSort1 = false := by
                      unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
                    simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte,
                      KernelModel.FiniteMap.search]; rfl))
                  split
                  · exact QuietEval.lift rfl
                  · rename_i hno; exact absurd rfl hno
                · rename_i hno; exact absurd rfl hno
              · exact quietEval_find_hinted_none scope1 hashSort1 (.Sort 1#u32) false rfl
            · exact QuietEval.lift rfl
          · rename_i hno; exact absurd rfl hno
        · dsimp only
          let s_pushed : scope_backend.Storage :=
            { scope1 with
              packed := { scope1.packed with
                tail := alloc.vec.Vec.from (List.cons (packedSort 0#u32) (List.cons (packedSort 1#u32) List.nil))
                  (by simp; scalar_tac) } }
          apply QuietEval.bind (a := (some (some 1#u32), s_pushed))
          · unfold Body.Kernel.scope_backend.Storage.try_push_inline
            dsimp only
            apply QuietEval.bind (QuietEval.lift (v := Sum.inl (packedSort 1#u32)) (by
              simp [packedSort, core.convert.num.FromU8Bool.from, lift, bind_ok]))
            exact QuietEval.lift (by
              have hlen1 : scope1.packed.len = Result.ok 1#usize := by
                unfold scope1 emptyStorage emptyArena emptyBase verified_arena.Arena.len storage.Base.impl.len
                simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
                exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))
              dsimp only; rw [hlen1, bind_ok, next_index_1, bind_ok]
              have hpush : scope1.packed.push (packedSort 1#u32) = Result.ok s_pushed.packed := by
                unfold verified_arena.Arena.push scope1 emptyStorage emptyArena s_pushed
                rw [vec_push_eq (h := by rw [vec_from_val]; simp; scalar_tac), bind_ok]
                congr 2
              rw [hpush]; exact bind_ok _ _)
          · dsimp only
            apply QuietEval.bind (QuietEval.lift (v := Sum.inl (s_pushed, 1#u32)) rfl)
            dsimp only
            apply QuietEval.bind (QuietEval.lift (v := tagSort1) rfl)
            apply QuietEval.bind (a := scope2.hints)
            · unfold Body.Kernel.scope_backend.TermHints.insert
              apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by
                have hnotlt : ¬ (1#u32 < 0#u32) := by scalar_tac
                simp [s_pushed, scope1, hnotlt]))
              apply QuietEval.bind (a := none)
              · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
                apply QuietEval.bind (QuietEval.lift (v := none) (by
                  simp [s_pushed, scope1, emptyStorage, emptyTermHints, emptyInterner, emptyHashMap,
                    std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
                apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) (by
                  simp [s_pushed, scope1, emptyStorage, emptyTermHints, emptyInterner, alloc.sync.Arc.deref, lift]))
                unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
                apply QuietEval.bind (QuietEval.lift (v := none) (by
                  unfold singletonMap singletonHashMap putHashMap emptyHashMap
                    std.collections.hash.map.HashMap.get KernelModel.FiniteMap.search
                  simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                    List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
                  have hne : core.cmp.impls.PartialEqU32.eq tagSort0 tagSort1 = false := by
                    unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
                  simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte,
                    KernelModel.FiniteMap.search]; rfl))
                split
                · exact QuietEval.lift rfl
                · rename_i hno; exact absurd rfl hno
              · dsimp only
                apply QuietEval.bind (a := scope2.hints.heads)
                · unfold Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Generated.Bodies.L000_9
                  split
                  · rename_i hp; simp [s_pushed, scope1, emptyStorage, emptyTermHints, emptyInterner] at hp
                  · apply QuietEval.bind (QuietEval.lift (v := true) (by
                      simp [s_pushed, scope1, emptyStorage, emptyTermHints, emptyInterner, emptyHashMap,
                        std.collections.hash.map.HashMap.is_empty, KernelModel.FiniteMap.empty]))
                    split
                    · split
                      · rename_i hl; simp [s_pushed, scope1, emptyStorage, emptyTermHints, emptyInterner, GT.gt] at hl
                      · apply QuietEval.bind (by
                          unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i1054060982.LeapRefinement.Host.Generated.Bodies.L000_9
                          exact QuietEval.arcExclusiveMut .hintMap (singletonMap tagSort0 0#u32) _)
                        apply QuietEval.bind (a := pairMap tagSort0 0#u32 tagSort1 1#u32)
                        · unfold Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Generated.Bodies.L000_9
                          apply QuietEval.bind (QuietEval.lift (v := Sum.inr (pairMap tagSort0 0#u32 tagSort1 1#u32)) (by
                            unfold singletonMap pairMap pairHashMap putHashMap std.collections.hash.map.HashMap.insert
                            simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
                            have hsearch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
                                core.cmp.EqU32 tagSort1
                                (singletonHashMap tagSort0 0#u32).contents.entries = Result.ok none := by
                              unfold singletonHashMap putHashMap emptyHashMap KernelModel.FiniteMap.search
                              simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                                List.filter_nil, bind_ok]
                              have hne : core.cmp.impls.PartialEqU32.eq tagSort0 tagSort1 = false := by
                                unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
                              simp only [hne, Bool.false_eq_true, ↓reduceIte,
                                KernelModel.FiniteMap.search]
                            rw [hsearch, bind_ok, withContents_eq _ _ _, bind_ok, bind_ok]; rfl))
                          exact QuietEval.lift rfl
                        · exact QuietEval.lift (v := scope2.hints.heads) rfl
                    · rename_i hno; exact absurd rfl hno
                · exact QuietEval.lift rfl
            · exact QuietEval.lift rfl
      · rename_i hno; exact absurd rfl hno
  · rename_i hno; exact absurd rfl hno

theorem quietEval_node_prop_good {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.Input.node witnessInp2 (.Sort 0#u32)) (0#u32, witnessInp3_good) := by
  unfold Body.Kernel.parse.Input.node
  dsimp only
  apply QuietEval.bind (a := Sum.inr (0#u32, witnessInp3_good))
  · apply QuietEval.bind (a := (0#u32, witnessInp3_good.t))
    · unfold Body.Kernel.term.Terms.node
      apply QuietEval.bind (quietEval_storage_construct_prop univArena2.tail
        (by simp [univArena2])
        (by simp [univArena2]))
      exact QuietEval.lift (by simp [core.option.Option.expect, witnessInp3_good])
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl

theorem quietEval_node_type_good {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.Input.node witnessInp3_good (.Sort 1#u32)) (1#u32, witnessInp4_good) := by
  unfold Body.Kernel.parse.Input.node
  dsimp only
  apply QuietEval.bind (a := Sum.inr (1#u32, witnessInp4_good))
  · apply QuietEval.bind (a := (1#u32, witnessInp4_good.t))
    · unfold Body.Kernel.term.Terms.node
      apply QuietEval.bind quietEval_storage_construct_type
      exact QuietEval.lift (by simp [core.option.Option.expect, witnessInp4_good])
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl

theorem quietEval_node_prop_bad {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.Input.node witnessInp1 (.Sort 0#u32)) (0#u32, witnessInp2_bad) := by
  unfold Body.Kernel.parse.Input.node
  dsimp only
  apply QuietEval.bind (a := Sum.inr (0#u32, witnessInp2_bad))
  · apply QuietEval.bind (a := (0#u32, witnessInp2_bad.t))
    · unfold Body.Kernel.term.Terms.node
      apply QuietEval.bind (quietEval_storage_construct_prop initUnivArena.tail
        (by simp [initUnivArena])
        (by simp [initUnivArena]))
      exact QuietEval.lift (by simp [core.option.Option.expect, witnessInp2_bad])
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl



/-! ### Step 6: `declare` for `def D : Type := Prop` (good) and `def D : Prop := Prop` (bad) -/

def declDef (tyId : U32) : declaration.Declaration :=
  declaration.Declaration.Definition
    { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := tyId }
    0#u32
    env.Hints.Abbrev
    declaration.Safety.Safe

def envDeclDef (tyId : U32) : env.Decl :=
  { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := tyId,
    kind := env.Kind.Definition 0#u32 env.Hints.Abbrev,
    unsafe_ := false, «partial» := false, identity := none }

def env2 (tyId : U32) : env.Environment :=
  { env1 with
    decls := singletonMap 1#u32 (envDeclDef tyId)
    checking_cache := none
    decls_ledger := { env1.decls_ledger with label := 3#u64 }
    last_label := 3#u64 }

def jobDef (tyId : U32) (lim : limits.Limits) : parse.Job :=
  { decl := envDeclDef tyId, value := some 0#u32, «theorem» := false,
    limits := lim, context := witnessInp0.context }

def witnessInp5_good : parse.Input :=
  { witnessInp4_good with
    env := env2 1#u32
    count := 1#usize
    jobs := alloc.vec.Vec.from (List.cons (jobDef 1#u32 witnessLimits) List.nil) (by simp; scalar_tac) }

def witnessInp3_bad : parse.Input :=
  { witnessInp2_bad with
    env := env2 0#u32
    count := 1#usize
    jobs := alloc.vec.Vec.from (List.cons (jobDef 0#u32 witnessLimits) List.nil) (by simp; scalar_tac) }

theorem strD_len_eq : strD.val.length = 1 := by
  simp [strD, stringToStr, Slice.from_val]; decide

theorem dite_apply_prop {α : Type} {P : α → Prop} {c : Prop} [inst : Decidable c]
    {t : c → α} {e : ¬c → α} (ht : ∀ h, P (t h)) (he : ∀ h, P (e h)) :
    P (dite c t e) := by
  cases inst with
  | isTrue h => exact ht h
  | isFalse h => exact he h

theorem toStr_len_ne_one (s : String) (hlen : s.utf8ByteSize ≠ 1) : (toStr s).val.length ≠ 1 := by
  unfold toStr
  apply dite_apply_prop (P := fun x : Str => x.val.length ≠ 1)
  · intro h; simp only [toStrOfLe, Slice.from_val, List.length_map]
    rw [ByteArray.length_toList]; simpa [String.size_toByteArray] using hlen
  · intro h; simp [Slice.from_val]

theorem strD_ne_toStr (s : String) (hlen : s.utf8ByteSize ≠ 1) : strD ≠ toStr s := by
  intro heq
  have h1 := congrArg (fun x : Str => x.val.length) heq
  rw [strD_len_eq] at h1
  exact toStr_len_ne_one s hlen h1.symm

theorem strD_eq_toStr_false (s : String) (hlen : s.utf8ByteSize ≠ 1) :
    Str.Insts.CoreCmpPartialEqStr.eq strD (toStr s) = Result.ok false := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq
  simp [strD_ne_toStr s hlen]

theorem binarySearchAux_err_of_ne {T : Type} (cmp : T → T → Aeneas.Std.Result Ordering)
    (htot : ∀ a b, ∃ o, cmp a b = Result.ok o) (xs : List T) (target : T)
    (hne : ∀ x ∈ xs, cmp x target ≠ Result.ok .eq) :
    ∀ size base (bound : base + size ≤ xs.length),
      ∃ idx, idx ≤ base + size ∧ StdModel.binarySearchAux cmp xs target base size bound = Result.ok (.Err idx) := by
  intro size
  induction size using Nat.strong_induction_on with
  | ind size ih =>
    intro base bound
    rw [StdModel.binarySearchAux.eq_1]
    split
    · exact ⟨base, by omega, rfl⟩
    · split
      · rename_i hne0 hmore
        have hlt : size - size / 2 < size := by omega
        obtain ⟨ord, hord⟩ := htot xs[base + size / 2] target
        dsimp only; rw [hord, bind_ok]
        split
        · rcases ih (size - size / 2) hlt base (by omega) with ⟨idx, hi, heq⟩
          exact ⟨idx, by omega, heq⟩
        · rcases ih (size - size / 2) hlt (base + size / 2) (by omega) with ⟨idx, hi, heq⟩
          exact ⟨idx, by omega, heq⟩
      · rename_i hne0 hnotmore
        have hblt : base < xs.length := by omega
        obtain ⟨ord, hord⟩ := htot xs[base] target
        rw [hord, bind_ok]
        cases ord with
        | eq => exact absurd hord (hne _ (List.getElem_mem hblt))
        | lt => exact ⟨base + 1, by omega, rfl⟩
        | gt => exact ⟨base, by omega, rfl⟩

theorem cmpByteList_eq_len : ∀ (xs ys : List U8), StdModel.cmpByteList xs ys = .eq → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [StdModel.cmpByteList] at h
  | _ :: _, [], h => by simp [StdModel.cmpByteList] at h
  | x :: xs, y :: ys, h => by
    unfold StdModel.cmpByteList at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp [cmpByteList_eq_len xs ys h]

theorem synthetic_position_strD : synthetic.position strD = Result.ok none := by
  unfold synthetic.position core.slice.Slice.binary_search
  simp only [lift, bind_ok]
  have htot : ∀ a b : Str, ∃ o, (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok o := by
    intro a b; exact ⟨_, rfl⟩
  have hne : ∀ x ∈ (synthetic.SPELLINGS.to_slice).val,
      (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp x strD ≠ Result.ok .eq := by
    intro x hx heq
    have hmem : x ∈ synthetic.SPELLINGS.val := by
      simpa [Array.to_slice] using hx
    have hxlen : x.val.length ≠ 1 := by
      have hall : ∀ s ∈ (["And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat",
          "Eq", "Iff", "List", "List.cons", "List.nil", "Nat", "Nat.succ", "Nat.zero",
          "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True",
          "autoParam", "eagerReduce", "optParam", "outParam", "semiOutParam"] : List String),
          (toStr s).val.length ≠ 1 := by
        intro s hs
        exact toStr_len_ne_one s (by revert s; decide)
      have hmap : synthetic.SPELLINGS.val =
          (["And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat",
            "Eq", "Iff", "List", "List.cons", "List.nil", "Nat", "Nat.succ", "Nat.zero",
            "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True",
            "autoParam", "eagerReduce", "optParam", "outParam", "semiOutParam"] : List String).map toStr := by
        unfold synthetic.SPELLINGS; rfl
      rw [hmap] at hmem
      rcases List.mem_map.mp hmem with ⟨s, hs, rfl⟩
      exact hall s hs
    unfold Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd.cmp at heq
    have heq' := Result.ok_injective heq
    have hlen := cmpByteList_eq_len x.val strD.val heq'
    rw [strD_len_eq] at hlen
    exact hxlen hlen
  rcases binarySearchAux_err_of_ne _ htot _ strD hne (synthetic.SPELLINGS.to_slice).val.length 0 (by simp) with ⟨idx, hle, hidx⟩
  rw [hidx, bind_ok]
  have hlt_pow : idx < 2 ^ UScalarTy.Usize.numBits := by
    have hlen25 : (synthetic.SPELLINGS.to_slice).val.length = 25 := by
      simp [Array.to_slice, synthetic.SPELLINGS]
    have h25 : 25 ≤ Usize.max := by scalar_tac
    have := usize_max_lt_two_pow; omega
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true hlt_pow), bind_ok]
  simp only [core.result.Result.ok]

theorem builtins_quotient_name_strD : builtins.quotient_name strD = Result.ok false := by
  unfold builtins.quotient_name
  rw [strD_eq_toStr_false "Quot" (by decide), bind_ok, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  rw [strD_eq_toStr_false "Quot.mk" (by decide), bind_ok, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  rw [strD_eq_toStr_false "Quot.lift" (by decide), bind_ok, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  rw [strD_eq_toStr_false "Quot.ind" (by decide), bind_ok, ite_eq_right (fun h => absurd h Bool.false_ne_true)]

theorem builtins_reserved_shape_strD : builtins.reserved_shape strD = Result.ok none := by
  unfold builtins.reserved_shape
  repeat (rw [strD_eq_toStr_false _ (by decide), bind_ok, ite_eq_right (fun h => absurd h Bool.false_ne_true)])

theorem termsCheckpoint_ne_self (tc : term.TermsCheckpoint) :
    core.cmp.PartialEq.ne.trait_default term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint tc tc =
    Result.ok false := by
  have heq : term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq tc tc ⦃ b => b ↔ tc = tc ⦄ := by
    unfold term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq
      scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq
    simp [bind_ok, WP.spec_ok]
  have hsp := core.cmp.PartialEq.ne.trait_default.spec
    term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint tc tc heq
  cases h : core.cmp.PartialEq.ne.trait_default term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint tc tc with
  | ret b =>
    change _ = Result.ok b at h
    rw [h] at hsp
    have hb := (WP.spec_ok b).mp hsp
    cases b with
    | false => rfl
    | true => exact absurd (hb.mp rfl) (fun hne => hne rfl)
  | vis e k => rw [h] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
  | div => rw [h] at hsp; exact False.elim (WP.spec_div.mp hsp)

theorem quietEval_has_copy_component_D {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.parse.views.has_copy_component env1 1#u32) false := by
  unfold Body.Kernel.parse.views.has_copy_component Body.Kernel.parse.views.has_copy_component_loop
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.ofBody (v := nameKeyD) (by
    unfold Body.Kernel.env.Environment.name_key
      Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Generated.Bodies.L000_0
      Body.Kernel.verified_arena.Arena.get.i3747521414.LeapRefinement.Host.Generated.Bodies.L000_0
      Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
      simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply QuietEval.bind (QuietEval.lift (v := emptyBase env.NameKey) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
    apply QuietEval.bind (a := some nameKeyD)
    · apply QuietEval.bind (QuietEval.lift (v := none) (by
        unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
      apply QuietEval.bind (QuietEval.lift (v := some nameKeyD) (by
        unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])))
  apply MQuietEval.bind (MQuietEval.lift (v := Sum.inl 0#u32) (by
    unfold nameKeyD
    have hcopy : parse.views.COPY = toStr "_leap_copy" := by unfold parse.views.COPY; rfl
    simp only [alloc.sync.Arc.as_ref, lift, bind_ok, hcopy, strD_eq_toStr_false "_leap_copy" (by decide),
      Bool.false_eq_true, ↓reduceIte]))
  dsimp only
  apply MQuietEval.call
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.ofBody (v := env.NameKey.Root) (by
    unfold Body.Kernel.env.Environment.name_key
      Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Generated.Bodies.L000_0
      Body.Kernel.verified_arena.Arena.get.i3747521414.LeapRefinement.Host.Generated.Bodies.L000_0
      Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
      simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply QuietEval.bind (QuietEval.lift (v := emptyBase env.NameKey) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
    apply QuietEval.bind (a := some env.NameKey.Root)
    · apply QuietEval.bind (QuietEval.lift (v := none) (by
        unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
      apply QuietEval.bind (QuietEval.lift (v := some env.NameKey.Root) (by
        unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])))
  apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr false) rfl)
  exact MQuietEval.lift rfl

theorem quietEval_valid_expr_sort {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (e : U32) (u : U32)
    (hbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (hget : inp.t.scope.packed.tail.val[e.val]? = some (packedSort u)) :
    QuietEval tls (Body.Kernel.declaration.Input.valid_expr inp e) (.Ok ()) := by
  have hc : (UScalar.cast UScalarTy.Usize e).val = e.val := by
    have hlt : e.val < 2 ^ System.Platform.numBits := by scalar_tac
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]
  have hltTail : e.val < inp.t.scope.packed.tail.val.length := by
    by_contra hge
    have : inp.t.scope.packed.tail.val[e.val]? = none := List.getElem?_eq_none (by omega)
    rw [this] at hget; cases hget
  have hlen : verified_arena.Arena.len inp.t.scope.packed =
      Result.ok (Usize.ofNatCore inp.t.scope.packed.tail.val.length (by
        have := inp.t.scope.packed.tail.property; scalar_tac)) := by
    unfold verified_arena.Arena.len storage.Base.impl.len
    rw [hbase]
    simp only [emptyBase, alloc.sync.Arc.deref, alloc.vec.Vec.len, lift, bind_ok]
    exact congrArg Result.ok (usize_wrapping_add_eq (by
      have := inp.t.scope.packed.tail.property
      simp [Usize.ofNatCore_val_eq]))
  have htry : QuietEval tls
      (Body.Kernel.scope_backend.Storage.try_packed_uncached
        inp.t.scope (UScalar.cast UScalarTy.Usize e))
      (some (packedSort u)) := by
    unfold Body.Kernel.scope_backend.Storage.try_packed_uncached
    apply QuietEval.bind (QuietEval.lift hlen)
    rw [dite_eq_right (by
      rw [ge_iff_le, UScalar.le_equiv, Usize.ofNatCore_val_eq, hc]; omega)]
    apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort u))
    · unfold Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
      apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
        unfold verified_arena.Arena.base_len storage.Base.impl.len
        rw [hbase]; simp [emptyBase, alloc.sync.Arc.deref, lift]))
      rw [dite_eq_right (by rw [UScalar.lt_equiv]; change ¬ (_ < 0); omega)]
      apply QuietEval.bind (a := packedSort u)
      · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8
          Body.Kernel.verified_arena.Arena.get.i2199408247.LeapRefinement.Host.Generated.Bodies.L000_8
          Body.Kernel.storage.Base.get_with_tail.i3762788263.LeapRefinement.Host.Generated.Bodies.L000_8
        apply QuietEval.bind (QuietEval.lift (v := emptyBase scope_backend.PackedNode) (by
          rw [hbase]; simp [alloc.sync.Arc.deref, lift]))
        apply QuietEval.bind (a := some (packedSort u))
        · apply QuietEval.bind (QuietEval.lift (v := none) (by
            unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
            simp [alloc.vec.Vec.deref]))
          apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) (by
            unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
          apply QuietEval.bind (QuietEval.lift (v := some (packedSort u)) (by
            unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
            simp [alloc.vec.Vec.deref, hc, hget]))
          exact QuietEval.lift rfl
        · exact QuietEval.lift (by simp [core.option.Option.expect])
      · exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref])
  unfold Body.Kernel.declaration.Input.valid_expr
  apply QuietEval.bind (QuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
  apply QuietEval.bind (a := some (.Sort u))
  · unfold Body.Kernel.scope_backend.Storage.try_view_node
    apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
    apply QuietEval.bind htry
    dsimp only
    apply QuietEval.bind (a := scope_backend.NodeView.Sort u)
    · unfold Body.Kernel.scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once
        Body.Kernel.scope_backend.Storage.view_packed
        Body.Kernel.scope_backend.PackedNode.decode_view.i2288779563.LeapRefinement.Host.Generated.Bodies.L002_5
      exact QuietEval.lift rfl
    · exact QuietEval.lift rfl
  · split
    · rename_i hno; simp [core.option.Option.is_none] at hno
    · apply QuietEval.bind (QuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
      apply QuietEval.bind (a := some (scope_backend.Meta.mk 0#u64 0#u16 .Closed 0#u32 false))
      · unfold Body.Kernel.scope_backend.Storage.try_meta_at
        apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
        apply QuietEval.bind htry
        dsimp only
        apply QuietEval.bind (a := scope_backend.Meta.mk 0#u64 0#u16 .Closed 0#u32 false)
        · unfold Body.Kernel.scope_backend.Storage.try_meta_at.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeMeta.call_once
            Body.Kernel.scope_backend.Storage.meta_from_packed
          apply QuietEval.bind (QuietEval.lift (v := 0#u8) (by
            unfold packedSort scope_backend.PackedNode.inline_free scope_backend.FREE_SHIFT
            dsimp only
            exact congrArg Result.ok (by decide)))
          apply QuietEval.bind (QuietEval.lift (v := 2147483648#u32) (by
            unfold scope_backend.WIDE_BIT
            simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
            simp only [UScalarTy.numBits]
            exact congrArg Result.ok (by decide)))
          apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by
            unfold packedSort; simp only [lift]; exact congrArg Result.ok (by decide)))
          split
          · split
            · exact QuietEval.lift (by
                unfold packedSort scope_backend.KeySupport.classify scope_backend.PackedNode.polymorphic
                  scope_backend.FLAG_POLY
                have hfp : (1#u8 <<< 0#i32 : Result U8) = Result.ok 1#u8 := by
                  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
                    UScalarTy.numBits]
                  exact congrArg Result.ok (by decide)
                have h01 : (0#u8 &&& 1#u8) = 0#u8 := by decide
                simp only [core.convert.num.FromU64U32.from, core.convert.num.FromU32U8.from,
                  ↓reduceIte, lift, bind_ok, hfp, h01]
                rfl)
            · rename_i hno; exact absurd (by unfold scope_backend.FREE_SAT; decide) hno
          · rename_i hno; exact absurd rfl hno
        · exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [core.option.Option.is_none])

def NodeMemoSmall (nm : node_memo.NodeMemo Bool) : Prop :=
  nm.pages.val.length = 0 ∨
  (nm.pages.val.length = 1 ∧ ∃ page, nm.pages.val[0]? = some (some page) ∧ page.val.length = 4096)

theorem vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hlt : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = Result.ok v.val[i.val] := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index Slice.index_usize
  dsimp only
  have hget : v.slice[i]? = some v.val[i.val] := by
    change v.slice.val[i.val]? = some v.slice.val[i.val]
    exact List.getElem?_eq_getElem hlt
  rw [hget]

theorem vec_index_mut_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hlt : i.val < v.val.length) :
    ∃ back : T → alloc.vec.Vec T,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
        Result.ok (v.val[i.val], back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
  dsimp only
  have hget : v.slice.index_usize i = Result.ok v.val[i.val] := by
    unfold Slice.index_usize
    have hg : v.slice[i]? = some v.val[i.val] := by
      change v.slice.val[i.val]? = some v.slice.val[i.val]
      exact List.getElem?_eq_getElem hlt
    rw [hg]
  unfold Slice.index_mut_usize
  refine ⟨fun x => alloc.vec.Vec.mk (v.slice.set i x), ?_, fun x => ?_⟩
  · rw [hget]
    exact (congrArg (· >>= _) (Aeneas.Std.bind_ok _ _)).trans (Aeneas.Std.bind_ok _ _)
  · change (v.slice.set i x).val = v.slice.val.set i.val x
    unfold Slice.set Slice.setAtNat
    exact Slice.from_val _ _

theorem nodeMemo_replace_small (nm : node_memo.NodeMemo Bool) (i : Usize)
    (hsmall : NodeMemoSmall nm) (hlt : i < nm.len) (hi : i.val < 4096) :
    ∃ old nm', NodeMemoSmall nm' ∧ nm'.len = nm.len ∧
      node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault nm i true =
      Result.ok (old, nm') := by
  have hdiv : i / node_memo.PAGE = Result.ok 0#usize := by
    unfold node_memo.PAGE
    change UScalar.div i 4096#usize = Result.ok 0#usize
    unfold UScalar.div
    split
    · apply congrArg Result.ok; apply uscalar_eq_of_val
      change (i.bv.udiv (4096#usize).bv).toNat = 0
      have : (i.bv.udiv (4096#usize).bv).toNat = i.bv.toNat / (4096#usize).bv.toNat := BitVec.toNat_udiv
      rw [this]; change i.val / 4096 = 0; omega
    · rename_i hno; exact absurd (by decide) hno
  have hmod : i % node_memo.PAGE = Result.ok i := by
    unfold node_memo.PAGE
    change UScalar.rem i 4096#usize = Result.ok i
    unfold UScalar.rem
    split
    · apply congrArg Result.ok; apply uscalar_eq_of_val
      change (i.bv.umod (4096#usize).bv).toNat = i.val
      have : (i.bv.umod (4096#usize).bv).toNat = i.bv.toNat % (4096#usize).bv.toNat := BitVec.toNat_umod
      rw [this]; change i.val % 4096 = i.val; omega
    · rename_i hno; exact absurd (by decide) hno
  unfold node_memo.NodeMemo.replace
  simp only [massert, hlt, ↓reduceIte, bind_ok]
  rw [hdiv, bind_ok]
  rcases hsmall with h0 | ⟨h1, page, hp0, hplen⟩
  · have hloop : node_memo.NodeMemo.replace_loop nm 0#usize =
        Result.ok { nm with pages := alloc.vec.Vec.from [none] (by simp; scalar_tac) } := by
      rw [node_memo.NodeMemo.replace_loop.eq_1]
      have hlen0 : nm.pages.len = 0#usize := by
        apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, h0, Usize.ofNatCore_val_eq]
      rw [hlen0, ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac))]
      have hpush : nm.pages.push none = Result.ok (alloc.vec.Vec.from [none] (by simp; scalar_tac)) := by
        rw [vec_push_eq (h := by rw [h0]; simp; scalar_tac)]
        have hnil : nm.pages.val = [] := List.eq_nil_of_length_eq_zero h0
        congr 1; simp [hnil]
      rw [hpush, bind_ok, node_memo.NodeMemo.replace_loop.eq_1]
      have hlen1 : (alloc.vec.Vec.from (α := Option (alloc.vec.Vec Bool)) [none] (by simp; scalar_tac)).len = 1#usize := by
        apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
      rw [hlen1, ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac))]
    rw [hloop, bind_ok]
    have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (alloc.vec.Vec Bool)))
        (alloc.vec.Vec.from [none] (by simp; scalar_tac)) 0#usize = Result.ok none := by
      rw [vec_index_ok _ _ (by simp)]; simp
    rw [hidx0, bind_ok]
    simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
    have hdef : Bool.Insts.CoreDefaultDefault.default = Result.ok false := rfl
    change ∃ old nm', NodeMemoSmall nm' ∧ nm'.len = nm.len ∧
      (do let v ← (do let t ← Result.ok false; let v1 ← alloc.vec.from_elem core.marker.CopyBool.cloneInst t node_memo.PAGE; let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option (alloc.vec.Vec Bool))) (alloc.vec.Vec.from [none] (by simp; scalar_tac)) 0#usize; Result.ok (back (some v1))); _) = Result.ok (old, nm')
    simp only [bind_ok]
    have hfe : ∃ page0 : alloc.vec.Vec Bool, page0.val.length = 4096 ∧
        alloc.vec.from_elem core.marker.CopyBool.cloneInst false node_memo.PAGE = Result.ok page0 := by
      unfold alloc.vec.from_elem node_memo.PAGE
      have h4096 : (4096#usize).val = 4096 := rfl
      have hlen4096 : (List.replicate (4096#usize).val false).length ≤ Usize.max := by
        rw [List.length_replicate, h4096]; scalar_tac
      refine ⟨alloc.vec.Vec.from (List.replicate (4096#usize).val false) hlen4096, ?_, ?_⟩
      · rw [vec_from_val, List.length_replicate, h4096]
      · have hsp := List.clone_spec
          (clone := fun b => Result.ok (core.clone.impls.CloneBool.clone b))
          (l := List.replicate (4096#usize).val false)
          (fun _ _ => rfl)
        cases hcl : List.clone (fun b => Result.ok (core.clone.impls.CloneBool.clone b))
            (List.replicate (4096#usize).val false) with
        | ret l' =>
          change _ = Result.ok l' at hcl
          rw [hcl] at hsp
          have hl := (WP.spec_ok l').mp hsp
          rcases l' with ⟨lval, hlprop⟩
          simp only at hl
          have hlval : lval = List.replicate (4096#usize).val false := hl.1
          subst hlval
          exact Aeneas.Std.bind_ok _ _
        | vis e k => rw [hcl] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
        | div => rw [hcl] at hsp; exact False.elim (WP.spec_div.mp hsp)
    rcases hfe with ⟨page0, hp0len, hfe_eq⟩
    rw [hfe_eq, bind_ok]
    rcases vec_index_mut_ok (alloc.vec.Vec.from [none] (by simp; scalar_tac)) 0#usize (by simp) with
      ⟨back0, him0_eq, hback0⟩
    rw [him0_eq]; simp only [bind_ok]
    have hlen_b0 : (0#usize).val < (back0 (some page0)).val.length := by
      rw [hback0]; simp
    rcases vec_index_mut_ok (back0 (some page0)) 0#usize hlen_b0 with ⟨back1, him1_eq, hback1⟩
    have hb0_0 : (back0 (some page0)).val[(0#usize).val] = some page0 := by
      simp [hback0]
    rw [hb0_0] at him1_eq
    have hilt : i.val < page0.val.length := by omega
    rcases vec_index_mut_ok page0 i hilt with ⟨backp, himp_eq, hbackp⟩
    refine ⟨page0.val[i.val], { nm with pages := back1 (some (backp true)) }, ?_, rfl, ?_⟩
    · right
      refine ⟨by rw [hback1, hback0]; simp, backp true, ?_, by rw [hbackp]; simp [hp0len]⟩
      rw [hback1, hback0]; simp
    · refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [him1_eq]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [hmod]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [himp_eq]
      exact Aeneas.Std.bind_ok _ _
  · have hloop : node_memo.NodeMemo.replace_loop nm 0#usize = Result.ok nm := by
      rw [node_memo.NodeMemo.replace_loop.eq_1]
      have hlen1 : nm.pages.len = 1#usize := by
        apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, h1, Usize.ofNatCore_val_eq]
      rw [hlen1, ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac))]
    rw [hloop, bind_ok]
    have hpval : nm.pages.val = [some page] := by
      cases hls : nm.pages.val with
      | nil => simp [hls] at h1
      | cons x xs =>
        simp [hls] at h1 hp0
        subst h1; rw [hp0]
    have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (alloc.vec.Vec Bool)))
        nm.pages 0#usize = Result.ok (some page) := by
      rw [vec_index_ok _ _ (by simp [hpval])]; simp [hpval]
    rw [hidx0, bind_ok]
    simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hlen_p : (0#usize).val < nm.pages.val.length := by simp [hpval]
    rcases vec_index_mut_ok nm.pages 0#usize hlen_p with ⟨back1, him1_eq, hback1⟩
    have hp0_eq : nm.pages.val[(0#usize).val] = some page := by simp [hpval]
    rw [hp0_eq] at him1_eq
    have hilt : i.val < page.val.length := by omega
    rcases vec_index_mut_ok page i hilt with ⟨backp, himp_eq, hbackp⟩
    refine ⟨page.val[i.val], { nm with pages := back1 (some (backp true)) }, ?_, rfl, ?_⟩
    · right
      refine ⟨by rw [hback1, hpval]; simp, backp true, ?_, by rw [hbackp]; simp [hplen]⟩
      rw [hback1, hpval]; simp
    · rw [him1_eq]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [hmod]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [himp_eq]
      exact Aeneas.Std.bind_ok _ _

theorem quietEval_check_dependencies_sort {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (e : U32) (u : U32)
    (hrec : inp.recording_deps = false)
    (htx : inp.transaction = none)
    (hsmall : NodeMemoSmall inp.dependencies)
    (htodo : inp.dep_todo = alloc.vec.Vec.new U32)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (hget : inp.t.scope.packed.tail.val[e.val]? = some (packedSort u))
    (he_lt : e.val < 4096) :
    ∃ nm', NodeMemoSmall nm' ∧
      QuietEval tls (Body.Kernel.parse.Input.check_dependencies inp e)
        (.Ok (), { inp with dependencies := nm', dep_todo := alloc.vec.Vec.new U32 }) := by
  have hlen_lt : e.val < inp.t.scope.packed.tail.val.length := by
    by_contra hge
    have : inp.t.scope.packed.tail.val[e.val]? = none := List.getElem?_eq_none (by omega)
    rw [this] at hget; cases hget
  have hplen : inp.t.scope.node_len = Result.ok (Usize.ofNatCore inp.t.scope.packed.tail.val.length (by scalar_tac)) := by
    unfold scope_backend.Storage.node_len verified_arena.Arena.len storage.Base.impl.len
    rw [hpbase]; unfold emptyBase
    simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
    exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))
  let nlen := Usize.ofNatCore inp.t.scope.packed.tail.val.length (by scalar_tac)
  let nm1 : node_memo.NodeMemo Bool := if inp.dependencies.len < nlen then { inp.dependencies with len := nlen } else inp.dependencies
  have hcover : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault inp.dependencies nlen =
      Result.ok nm1 := by
    unfold node_memo.NodeMemo.cover nm1; split <;> rfl
  have hsmall1 : NodeMemoSmall nm1 := by
    unfold nm1; split <;> exact hsmall
  have he_lt_nm1 : UScalar.cast UScalarTy.Usize e < nm1.len := by
    have hc : (UScalar.cast UScalarTy.Usize e).val = e.val := by
      have h2 : e.val < 2 ^ System.Platform.numBits := by scalar_tac
      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt h2]
    change (UScalar.cast UScalarTy.Usize e).val < nm1.len.val
    rw [hc]; unfold nm1
    split
    · simp [nlen, Usize.ofNatCore_val_eq]; exact hlen_lt
    · rename_i hnotlt
      have hge : nlen.val ≤ inp.dependencies.len.val := Nat.not_lt.mp hnotlt
      simp [nlen, Usize.ofNatCore_val_eq] at hge; omega
  have he_cast_lt : (UScalar.cast UScalarTy.Usize e).val < 4096 := by
    have h2 : e.val < 2 ^ System.Platform.numBits := by scalar_tac
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt h2]; exact he_lt
  rcases nodeMemo_replace_small nm1 (UScalar.cast UScalarTy.Usize e) hsmall1 he_lt_nm1 he_cast_lt with
    ⟨old, nm', hsmall', _, hrep⟩
  refine ⟨nm', hsmall', ?_⟩
  unfold Body.Kernel.parse.Input.check_dependencies
  split
  · rename_i hno; rw [hrec] at hno; exact absurd hno Bool.false_ne_true
  · apply QuietEval.bind (QuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
    apply QuietEval.bind (QuietEval.lift hplen)
    apply QuietEval.bind (QuietEval.lift hcover)
    apply QuietEval.bind (QuietEval.lift (v := (old, { inp with dependencies := nm' })) (by
      unfold parse.Input.mark_dependency
      simp only [lift, bind_ok, hrep]
      cases old
      · simp [htx, core.option.Option.is_some]
      · simp))
    split
    · exact QuietEval.lift (by rw [← htodo])
    · apply QuietEval.bind (QuietEval.lift (v := (inp.dep_todo, alloc.vec.Vec.new U32)) (by
        simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]))
      apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new U32) (by
        simp [alloc.vec.Vec.clear]))
      apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.from [e] (by simp; scalar_tac)) (by
        rw [vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac)]
        congr 1))
      apply QuietEval.bind (a := (.Ok (), { inp with dependencies := nm', dep_todo := alloc.vec.Vec.new U32 }, alloc.vec.Vec.new U32))
      · unfold Body.Kernel.parse.Input.check_dependencies_loop Body.Kernel.parse.Input.check_dependencies_loop_loop
        apply QuietEval.ofMutual
        apply MQuietEval.bind (MQuietEval.lift (v := (some e, alloc.vec.Vec.new U32)) (by
          unfold alloc.vec.Vec.pop; simp))
        dsimp only
        apply MQuietEval.bind (MQuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
        apply MQuietEval.bind (MQuietEval.ofBody (v := scope_backend.NodeView.Sort u) (by
          unfold Body.Kernel.scope_backend.Storage.view_node
          apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
          apply QuietEval.bind (a := packedSort u)
          · unfold Body.Kernel.scope_backend.Storage.packed_uncached
              Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
            apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort u))
            · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
                unfold verified_arena.Arena.base_len storage.Base.impl.len
                rw [hpbase]; simp [emptyBase, alloc.sync.Arc.deref, lift]))
              rw [dite_eq_right (by rw [UScalar.lt_equiv]; change ¬ (_ < 0); omega)]
              apply QuietEval.bind (a := packedSort u)
              · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8
                  Body.Kernel.verified_arena.Arena.get.i2199408247.LeapRefinement.Host.Generated.Bodies.L000_8
                  Body.Kernel.storage.Base.get_with_tail.i3762788263.LeapRefinement.Host.Generated.Bodies.L000_8
                apply QuietEval.bind (QuietEval.lift (v := emptyBase scope_backend.PackedNode) (by rw [hpbase]; simp [alloc.sync.Arc.deref, lift]))
                apply QuietEval.bind (a := some (packedSort u))
                · apply QuietEval.bind (QuietEval.lift (v := none) (by
                    unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
                    simp [alloc.vec.Vec.deref]))
                  apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) (by
                    unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
                  apply QuietEval.bind (QuietEval.lift (v := some (packedSort u)) (by
                    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
                    have hc : (UScalar.cast UScalarTy.Usize e).val = e.val := by
                      have h2 : e.val < 2 ^ System.Platform.numBits := by scalar_tac
                      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt h2]
                    simp [alloc.vec.Vec.deref, hc, hget]))
                  exact QuietEval.lift rfl
                · exact QuietEval.lift (by simp [core.option.Option.expect])
              · exact QuietEval.lift rfl
            · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref])
          · unfold Body.Kernel.scope_backend.Storage.view_packed
              Body.Kernel.scope_backend.PackedNode.decode_view.i2288779563.LeapRefinement.Host.Generated.Bodies.L002_5
            exact QuietEval.lift rfl))
        dsimp only
        apply MQuietEval.bind (MQuietEval.lift rfl)
        apply MQuietEval.bind (MQuietEval.lift rfl)
        dsimp only
        apply MQuietEval.call
        apply QuietEval.ofMutual
        apply MQuietEval.bind (MQuietEval.lift (v := (none, alloc.vec.Vec.new U32)) (by
          unfold alloc.vec.Vec.pop; simp))
        exact MQuietEval.lift rfl
      · exact QuietEval.lift rfl

private theorem quietEval_screen_copy_names_D {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (henv : inp.env = env1)
    (namesVec : alloc.vec.Vec U32)
    (hnames : namesVec = alloc.vec.Vec.from (List.cons 1#u32 List.nil) (by simp only [List.length_cons, List.length_nil]; scalar_tac)) :
    QuietEval tls (Body.Kernel.parse.views.Input.screen_copy_names inp namesVec.deref) (.Ok ()) := by
  subst hnames
  unfold Body.Kernel.parse.views.Input.screen_copy_names Body.Kernel.parse.views.Input.screen_copy_names_loop
  apply QuietEval.ofMutual
  have hlen1 : (alloc.vec.Vec.from (List.cons 1#u32 List.nil) (by simp only [List.length_cons, List.length_nil]; scalar_tac)).deref.len = 1#usize := by
    apply uscalar_eq_of_val; simp [Slice.len, alloc.vec.Vec.deref, Usize.ofNatCore_val_eq]
  split
  · apply MQuietEval.bind (MQuietEval.lift (v := 1#u32) (by
      simp [Slice.index_usize, alloc.vec.Vec.deref]))
    apply MQuietEval.bind (MQuietEval.ofBody (v := .Ok ()) (by
      unfold Body.Kernel.parse.views.Input.screen_copy_name
      apply QuietEval.bind (QuietEval.lift (v := env1.name_keys) (by rw [henv]; simp [env.Environment.impl.name_keys]))
      apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
        simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
      apply QuietEval.bind (a := some nameKeyD)
      · unfold Body.Kernel.verified_arena.Arena.try_get.i1724899455.LeapRefinement.Host.Generated.Bodies.L003_5
          Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Generated.Bodies.L000_3
        apply QuietEval.bind (QuietEval.lift (v := emptyBase env.NameKey) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
        apply QuietEval.bind (QuietEval.lift (v := some nameKeyD) (by
          unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift rfl
      · split
        · rename_i hno; simp [core.option.Option.is_none] at hno
        · rw [henv]
          apply QuietEval.bind quietEval_has_copy_component_D
          split
          · rename_i hno; exact absurd hno Bool.false_ne_true
          · exact QuietEval.lift rfl))
    dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
      simp only [lift]; exact congrArg Result.ok (usize_wrapping_add_eq (by scalar_tac))))
    apply MQuietEval.call
    apply QuietEval.ofMutual
    split
    · rename_i hlt; rw [hlen1] at hlt; exact absurd hlt (by scalar_tac)
    · exact MQuietEval.lift rfl
  · rename_i hno; rw [hlen1] at hno; exact absurd (by scalar_tac) hno

private theorem quietEval_into_decl_def {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (tyId tyU : U32)
    (henv : inp.env = env1)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (hgetTy : inp.t.scope.packed.tail.val[tyId.val]? = some (packedSort tyU)) :
    QuietEval tls
      (Body.Kernel.declaration.Signature.into_decl
        ({ «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := tyId } : declaration.Signature) inp
        (env.Kind.Definition 0#u32 env.Hints.Abbrev) false false)
      (.Ok (envDeclDef tyId)) := by
  unfold Body.Kernel.declaration.Signature.into_decl
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    unfold declaration.Input.valid_name
    rw [henv]
    have hlen : verified_arena.Arena.len env1.names = Result.ok 2#usize := by
      unfold verified_arena.Arena.len storage.Base.impl.len
      simp only [env1, initEnv, emptyBase, alloc.sync.Arc.deref, alloc.vec.Vec.len, lift, bind_ok]
      exact congrArg Result.ok (usize_wrapping_add_eq (by simp only [Usize.ofNatCore_val_eq]; rfl))
    simp only [env.Environment.impl.names, hlen, lift, bind_ok]
    have hc : (UScalar.cast UScalarTy.Usize 1#u32 : Usize) = 1#usize := cast_u32_to_usize_eq rfl
    rw [hc]
    have hnot : ¬ (1#usize ≥ 2#usize) := by decide
    simp only [hnot, ↓reduceIte]))
  · dsimp only
    apply QuietEval.bind (QuietEval.lift (v := { slice := (alloc.vec.Vec.new U32).deref, i := 0 }) (by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter; rfl))
    apply QuietEval.bind (a := Sum.inr (1#u32, tyId, false, false))
    · unfold Body.Kernel.declaration.Signature.into_decl_loop
      apply QuietEval.ofMutual
      apply MQuietEval.bind (MQuietEval.lift (v := (none, { slice := (alloc.vec.Vec.new U32).deref, i := 0 })) (by
        unfold core.slice.iter.IteratorSliceIter.next
        have hlen0 : (alloc.vec.Vec.new U32).deref.len.val = 0 := by
          simp [Slice.len, alloc.vec.Vec.deref, Usize.ofNatCore_val_eq]
        simp only [hlen0, lt_irrefl, ↓reduceDIte]))
      dsimp only
      apply MQuietEval.bind (MQuietEval.lift (v := false) (by
        unfold parse.has_duplicates
        have hlen0 : (alloc.vec.Vec.new U32).deref.len = 0#usize := by
          apply uscalar_eq_of_val; simp [Slice.len, alloc.vec.Vec.deref, Usize.ofNatCore_val_eq]
        rw [hlen0]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac))]))
      split
      · rename_i hno; exact absurd hno Bool.false_ne_true
      · apply MQuietEval.bind (MQuietEval.ofBody (quietEval_valid_expr_sort inp tyId tyU hpbase hgetTy))
        exact MQuietEval.lift rfl
    · exact QuietEval.lift rfl

private theorem quietEval_has_root_D {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.has_root env1 1#u32 (toStr "_nested")) false := by
  unfold Body.Kernel.env.Environment.has_root Body.Kernel.env.Environment.has_root_loop
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (v := nameKeyD) (by
    unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Generated.Bodies.L000_0
      Body.Kernel.verified_arena.Arena.get.i3747521414.LeapRefinement.Host.Generated.Bodies.L000_0
      Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.lift (v := emptyBase env.NameKey) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
    apply QuietEval.bind (a := some nameKeyD)
    · apply QuietEval.bind (QuietEval.lift (v := none) (by
        unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
      apply QuietEval.bind (QuietEval.lift (v := some nameKeyD) (by
        unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])))
  apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr false) (by
    unfold nameKeyD; dsimp only
    change (do let s2 ← lift (alloc.sync.Arc.as_ref strD); let b ← Str.Insts.CoreCmpPartialEqStr.eq s2 (toStr "_nested"); Result.ok (Sum.inr b)) = Result.ok (Sum.inr false)
    simp only [alloc.sync.Arc.as_ref, lift, bind_ok, strD_eq_toStr_false "_nested" (by decide)]))
  exact MQuietEval.lift rfl

private theorem quietEval_recursor_family_D {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.recursor_family env1 1#u32) none := by
  unfold Body.Kernel.env.Environment.recursor_family
  apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply QuietEval.bind (a := nameKeyD)
  · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Generated.Bodies.L000_1
      Body.Kernel.verified_arena.Arena.get.i3747521414.LeapRefinement.Host.Generated.Bodies.L000_1
      Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Generated.Bodies.L000_1
    apply QuietEval.bind (QuietEval.lift (v := emptyBase env.NameKey) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
    apply QuietEval.bind (a := some nameKeyD)
    · apply QuietEval.bind (QuietEval.lift (v := none) (by
        unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
      apply QuietEval.bind (QuietEval.lift (v := some nameKeyD) (by
        unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref]))
      exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])
  · dsimp only [nameKeyD]
    apply QuietEval.bind (QuietEval.lift (v := strD) (by simp [alloc.sync.Arc.deref, lift]))
    apply QuietEval.bind (QuietEval.lift (v := Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)) (by
      unfold strD stringToStr core.str.Str.as_bytes; rfl))
    split
    · exact QuietEval.lift rfl
    · rename_i hno
      have hlt : (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)).len < 3#usize := by
        change (Slice.from (List.cons 68#u8 List.nil) (by simp; scalar_tac)).len.val < (3#usize).val
        simp [Slice.len, Slice.from_val, Usize.ofNatCore_val_eq]
      exact absurd hlt hno

private theorem quietEval_env_insert_arc_D {p : Nat} {tls : ThreadLocal p} (tyId : U32) :
    QuietEval tls (Body.Kernel.env.Environment.insert_arc env1 (envDeclDef tyId)) (.Ok (), env2 tyId) := by
  unfold Body.Kernel.env.Environment.insert_arc
  apply QuietEval.bind (QuietEval.lift (v := envDeclDef tyId) (by simp [alloc.sync.Arc.deref, lift]))
  split
  · rename_i hno; simp [envDeclDef] at hno
  · apply QuietEval.bind (QuietEval.lift (v := false) (by
      unfold env.Environment.decls_held env.MapLedger.held env1 initEnv emptyMapLedger env.MapLedger.entry
      rw [env.MapLedger.entry_loop.eq_1]
      have hlen0 : (alloc.vec.Vec.new (U64 × Usize)).len = 0#usize := by
        apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
      have hlt : ¬ (0#usize < 0#usize) := by scalar_tac
      rw [hlen0, ite_eq_right (fun h => absurd h hlt), bind_ok]
      simp only [core.option.Option.is_some, bind_ok]
      simp))
    apply QuietEval.bind (a := Sum.inr (.Ok (), env2 tyId))
    · split
      · rename_i hno; exact absurd hno Bool.false_ne_true
      · apply QuietEval.bind (a := Sum.inr (.Ok (), env2 tyId))
        · split
          · apply QuietEval.bind (QuietEval.lift (v := envDeclDef tyId) (by simp [alloc.sync.Arc.deref, lift]))
            apply QuietEval.bind (QuietEval.read_exclusive .declMap (emptyMap U32 (alloc.sync.Arc env.Decl)))
            dsimp only
            apply QuietEval.bind (a := (true, singletonMap 1#u32 (envDeclDef tyId)))
            · unfold Body.Kernel.storage.Map.insert_if_absent.i3395234245.LeapRefinement.Host.Generated.Bodies.L001_0
              apply QuietEval.bind (QuietEval.lift (v := Sum.inr (true, singletonMap 1#u32 (envDeclDef tyId))) (by
                unfold emptyMap singletonMap singletonHashMap putHashMap emptyHashMap
                  std.collections.hash.map.HashMap.entry KernelModel.FiniteMap.search
                simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte,
                  KernelModel.FiniteMap.empty, bind_ok]
                have hlen1 : ([] : List (U32 × alloc.sync.Arc env.Decl)).length + 1 ≤ Usize.max := by
                  simp; scalar_tac
                simp only [hlen1, ↓reduceDIte, bind_ok, std.collections.hash.map.VacantEntry.insert]; rfl))
              exact QuietEval.lift rfl
            · split
              · exact QuietEval.lift (by
                  unfold env1 env2
                  rw [fresh_label_eq (a := 2#u64) (b := 3#u64) rfl, bind_ok]
                  rfl)
              · rename_i hno; exact absurd rfl hno
          · rename_i hno; simp [env1, initEnv, core.option.Option.is_none] at hno
        · exact QuietEval.lift rfl
    · exact QuietEval.lift rfl

private theorem quietEval_synthetic_is_spelling_D {p : Nat} {tls : ThreadLocal p} (tyId : U32) :
    QuietEval tls (Body.Kernel.synthetic.is_spelling (env2 tyId) 1#u32) false := by
  unfold Body.Kernel.synthetic.is_spelling
  apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply QuietEval.bind (QuietEval.lift (v := env1.names) (by simp [env2, env.Environment.impl.names]))
  apply QuietEval.bind (QuietEval.lift (v := 2#usize) (by
    unfold verified_arena.Arena.len storage.Base.impl.len
    simp only [env1, initEnv, emptyBase, alloc.sync.Arc.deref, alloc.vec.Vec.len, lift, bind_ok]
    exact congrArg Result.ok (usize_wrapping_add_eq (by simp only [Usize.ofNatCore_val_eq]; rfl))))
  rw [dite_eq_right (show ¬ (1#usize ≥ 2#usize) by decide)]
  apply QuietEval.bind (QuietEval.lift (v := env1.names) (by simp [env2, env.Environment.impl.names]))
  apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed strD)
  · unfold Body.Kernel.storage.producer.Arena.get_uncached.i1531538340.LeapRefinement.Host.Generated.Bodies.L000_9
    apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
      unfold verified_arena.Arena.base_len storage.Base.impl.len
      simp [env1, initEnv, emptyBase, alloc.sync.Arc.deref, lift]))
    rw [dite_eq_right (show ¬ (1#usize < 0#usize) by decide)]
    apply QuietEval.bind (a := strD)
    · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Generated.Bodies.L000_9
        Body.Kernel.verified_arena.Arena.get.i1370184920.LeapRefinement.Host.Generated.Bodies.L000_9
        Body.Kernel.storage.Base.get_with_tail.i2257062408.LeapRefinement.Host.Generated.Bodies.L000_9
      apply QuietEval.bind (QuietEval.lift (v := emptyBase (alloc.sync.Arc Str)) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
      apply QuietEval.bind (a := some strD)
      · apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
        apply QuietEval.bind (QuietEval.lift (v := some strD) (by
          unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [core.option.Option.expect])
    · exact QuietEval.lift rfl
  · exact QuietEval.lift (by
      simp only [storage.producer.EntryRef.as_ref, alloc.sync.Arc.as_ref, lift, bind_ok,
        synthetic_position_strD, core.option.Option.is_some, Option.isSome])

private theorem quietEval_env_taken_D {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.env.Environment.taken env1 1#u32) false := by
  unfold Body.Kernel.env.Environment.taken
  apply QuietEval.bind (QuietEval.lift (v := emptyMap U32 (alloc.sync.Arc env.Decl)) (by
    simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
  apply QuietEval.bind (a := false)
  · unfold Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Generated.Bodies.L000_3
      Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Generated.Bodies.L000_3
    apply QuietEval.bind (a := none)
    · apply QuietEval.bind (QuietEval.lift (v := none) (by
        simp [emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
          KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
      split
      · exact QuietEval.lift rfl
      · rename_i hno; exact absurd rfl hno
    · exact QuietEval.lift (by simp [core.option.Option.is_some])
  · split
    · rename_i hno; exact absurd hno Bool.false_ne_true
    · apply QuietEval.bind (a := none)
      · exact quietEval_recursor_family_D
      · exact QuietEval.lift (by simp [core.option.Option.is_some])

private theorem quietEval_validate_signature_D {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms) (ctx : synthetic.Context) (tyId : U32) :
    QuietEval tls (Body.Kernel.parse.validate_signature t env1 ctx (envDeclDef tyId)) (.Ok (), t) := by
  unfold Body.Kernel.parse.validate_signature
  have hcp : ∃ tc, t.checkpoint = Result.ok tc := by
    unfold term.Terms.checkpoint scope_backend.Storage.checkpoint
      verified_arena.Arena.len storage.Base.impl.len
    simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
    exact ⟨_, rfl⟩
  rcases hcp with ⟨tc, htc⟩
  apply QuietEval.bind (QuietEval.lift htc)
  apply QuietEval.bind (a := (.Ok (), t))
  · unfold Body.Kernel.builtins.validate
    apply QuietEval.bind (QuietEval.lift (v := env1.names) (by simp [env.Environment.impl.names]))
    apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
      simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply QuietEval.bind (a := strD)
    · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Generated.Bodies.L000_5
        Body.Kernel.verified_arena.Arena.get.i1370184920.LeapRefinement.Host.Generated.Bodies.L000_5
        Body.Kernel.storage.Base.get_with_tail.i2257062408.LeapRefinement.Host.Generated.Bodies.L000_5
      apply QuietEval.bind (QuietEval.lift (v := emptyBase (alloc.sync.Arc Str)) (by simp [env1, initEnv, alloc.sync.Arc.deref, lift]))
      apply QuietEval.bind (a := some strD)
      · apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
        apply QuietEval.bind (QuietEval.lift (v := some strD) (by
          unfold env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [core.option.Option.expect])
    · apply QuietEval.bind (QuietEval.lift (v := strD) (by simp [alloc.sync.Arc.as_ref, lift]))
      apply QuietEval.bind (QuietEval.lift builtins_quotient_name_strD)
      apply QuietEval.bind (QuietEval.lift builtins_reserved_shape_strD)
      apply QuietEval.bind (QuietEval.lift (v := Sum.inr (.Ok (), t)) (by
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl))
      exact QuietEval.lift rfl
  · apply QuietEval.bind (QuietEval.lift htc)
    apply QuietEval.bind (QuietEval.lift (termsCheckpoint_ne_self tc))
    split
    · rename_i hno; exact absurd hno Bool.false_ne_true
    · exact QuietEval.lift rfl

private theorem quietEval_check_universe_scope_sort {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (e u : U32) (ps : Slice U32)
    (hpackedIdx9 : QuietEval tls
      (Body.Kernel.scope_backend.Storage.packed_uncached
        inp.t.scope (UScalar.cast UScalarTy.Usize e))
      (packedSort u)) :
    QuietEval tls (Body.Kernel.parse.Input.check_universe_scope inp e ps 1#u32) (.Ok (), inp) := by
  unfold Body.Kernel.parse.Input.check_universe_scope
  apply QuietEval.bind (QuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
  apply QuietEval.bind (a := false)
  · unfold Body.Kernel.scope_backend.Storage.polymorphic_at
    apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
    apply QuietEval.bind hpackedIdx9
    exact QuietEval.lift (by
      unfold packedSort scope_backend.PackedNode.polymorphic scope_backend.FLAG_POLY
      have hfp : (1#u8 <<< 0#i32 : Result U8) = Result.ok 1#u8 := by
        simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
          UScalarTy.numBits]
        exact congrArg Result.ok (by decide)
      have h01 : (0#u8 &&& 1#u8) = 0#u8 := by decide
      simp only [lift, bind_ok, hfp, h01]; rfl)
  · split
    · rename_i hno; exact absurd hno Bool.false_ne_true
    · exact QuietEval.lift rfl

private theorem quietEval_identical_redeclaration_D {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (tyId : U32) (henv : inp.env = env1) :
    QuietEval tls (Body.Kernel.declaration.identical.Input.identical_redeclaration inp (declDef tyId))
      (core.result.Result.Ok false) := by
  unfold Body.Kernel.declaration.identical.Input.identical_redeclaration
  apply QuietEval.ofMutual
  change MQuietEval tls _ (Body.Kernel.declaration.identical.Input.identical_redeclaration.member (inp, declDef tyId)) _
  unfold Body.Kernel.declaration.identical.Input.identical_redeclaration.member declDef
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := emptyMap U32 (alloc.sync.Arc env.Decl)) (by
    rw [henv]; simp [env1, initEnv, env.Environment.impl.decls, alloc.sync.Arc.deref]))
  apply MQuietEval.bind (MQuietEval.ofBody (v := none) (by
    unfold Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Generated.Bodies.L000_7
    apply QuietEval.bind (QuietEval.lift (v := none) (by
      simp [emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
        KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
    split
    · exact QuietEval.lift rfl
    · rename_i hno; exact absurd rfl hno))
  exact MQuietEval.lift rfl

private theorem quietEval_declare_def_outer {p : Nat} {tls : ThreadLocal p}
    (inp inpOut : parse.Input) (tyId : U32)
    (henv : inp.env = env1)
    (hviews : inp.views = emptyModuleViews)
    (hfail : inp.transaction_failed = false)
    (hroot : inp.root = false)
    (hviews_out : inpOut.views = inp.views)
    (hinner : QuietEval tls (Body.Kernel.declaration.Input.declare_inner inp (declDef tyId)) (.Ok (), inpOut)) :
    QuietEval tls (Body.Kernel.declaration.Input.declare inp (declDef tyId)) (.Ok (), inpOut) := by
  let namesVec : alloc.vec.Vec U32 := alloc.vec.Vec.from (List.cons 1#u32 List.nil) (by simp; scalar_tac)
  unfold Body.Kernel.declaration.Input.declare
  apply QuietEval.bind (QuietEval.lift (v := .Ok ()) (by
    unfold parse.transaction.Input.transaction_ready; simp [hfail]))
  dsimp only
  apply QuietEval.bind (QuietEval.lift (v := (namesVec, alloc.vec.Vec.new U32)) (by
    unfold declDef declaration.Declaration.names namesVec
    dsimp only
    rw [vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac), bind_ok]
    congr 2))
  dsimp only
  apply QuietEval.bind (QuietEval.lift (v := { slice := namesVec.deref, i := 0 }) (by
    simp [core.slice.Slice.iter]))
  apply QuietEval.bind (a := (false, { slice := namesVec.deref, i := 1 }))
  · unfold Body.StdModel.any.i703758602.LeapRefinement.Host.Generated.Bodies.L046_0
    apply QuietEval.ofMutual
    have hlen1 : namesVec.deref.len.val = 1 := by
      simp [namesVec, Slice.len, alloc.vec.Vec.deref, Usize.ofNatCore_val_eq]
    apply MQuietEval.bind (MQuietEval.lift (v := (some 1#u32, { slice := namesVec.deref, i := 1 })) (by
      unfold core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
      simp only [hlen1, Nat.zero_lt_one, ↓reduceDIte]
      simp [namesVec, alloc.vec.Vec.deref]))
    dsimp only
    apply MQuietEval.bind (MQuietEval.ofBody (v := (false, inp.env)) (by
      unfold Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
      apply QuietEval.bind (QuietEval.lift (v := emptyMap U32 (alloc.sync.Arc env.Decl)) (by
        rw [henv]; simp [env1, initEnv, env.Environment.impl.decls, alloc.sync.Arc.deref]))
      apply QuietEval.bind (a := false)
      · unfold Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Generated.Bodies.L000_0
          Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Generated.Bodies.L000_0
        apply QuietEval.bind (a := none)
        · apply QuietEval.bind (QuietEval.lift (v := none) (by
            simp [emptyMap, emptyHashMap, std.collections.hash.map.HashMap.get,
              KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
          split
          · exact QuietEval.lift rfl
          · rename_i hno; exact absurd rfl hno
        · exact QuietEval.lift (by simp [core.option.Option.is_some])
      · exact QuietEval.lift rfl))
    split
    · rename_i hno; exact absurd hno Bool.false_ne_true
    · apply MQuietEval.call
      apply QuietEval.ofMutual
      apply MQuietEval.bind (MQuietEval.lift (v := (none, { slice := namesVec.deref, i := 1 })) (by
        unfold core.slice.iter.IteratorSliceIter.next
        simp only [hlen1, lt_irrefl, ↓reduceDIte]))
      exact MQuietEval.lift rfl
  · apply QuietEval.bind (QuietEval.lift (v := false) (by simp [parse.Input.is_root, hroot]))
    apply QuietEval.bind (a := Sum.inl ())
    · split
      · rename_i hno; exact absurd hno Bool.false_ne_true
      · exact QuietEval.lift rfl
    · dsimp only
      apply QuietEval.bind (a := .Ok ())
      · exact quietEval_screen_copy_names_D inp henv namesVec rfl
      · apply QuietEval.bind (a := (.Ok (), (true, namesVec, inpOut, declDef tyId)))
        · unfold Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1
          apply QuietEval.bind (a := (core.result.Result.Ok (), false, inpOut))
          · dsimp only
            apply QuietEval.bind (a := (core.result.Result.Ok (), (true, namesVec, inpOut, declDef tyId)))
            · unfold Body.Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
              split
              · apply QuietEval.bind hinner
                exact QuietEval.lift rfl
              · rename_i hno; exact absurd rfl hno
            · exact QuietEval.lift rfl
          · exact QuietEval.lift rfl
        · apply QuietEval.bind (QuietEval.lift (v := true) (by simp [core.result.Result.is_ok]))
          split
          · split
            · apply QuietEval.bind (QuietEval.lift (v := false) (by
                simp [hviews_out, hviews, emptyModuleViews, parse.views.Input.in_module, core.option.Option.is_some]))
              split
              · rename_i hno; exact absurd hno Bool.false_ne_true
              · exact QuietEval.lift (by
                  unfold parse.transaction.Input.transaction_result; simp [core.result.Result.is_err, bind_ok])
            · rename_i hno; simp at hno
          · rename_i hno; exact absurd rfl hno

private theorem quietEval_packed_idx_sort_L000_8 {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (e u : U32)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (he : inp.t.scope.packed.tail.val[e.val]? = some (packedSort u)) :
    QuietEval tls
      (Body.Kernel.scope_backend.Storage.packed_uncached
        inp.t.scope (UScalar.cast UScalarTy.Usize e))
      (packedSort u) := by
  unfold Body.Kernel.scope_backend.Storage.packed_uncached
    Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
  apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort u))
  · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
      unfold verified_arena.Arena.base_len storage.Base.impl.len
      rw [hpbase]; simp [emptyBase, alloc.sync.Arc.deref, lift]))
    rw [dite_eq_right (by rw [UScalar.lt_equiv]; change ¬ (_ < 0); omega)]
    apply QuietEval.bind (a := packedSort u)
    · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8
        Body.Kernel.verified_arena.Arena.get.i2199408247.LeapRefinement.Host.Generated.Bodies.L000_8
        Body.Kernel.storage.Base.get_with_tail.i3762788263.LeapRefinement.Host.Generated.Bodies.L000_8
      apply QuietEval.bind (QuietEval.lift (v := emptyBase scope_backend.PackedNode) (by rw [hpbase]; simp [alloc.sync.Arc.deref, lift]))
      apply QuietEval.bind (a := some (packedSort u))
      · apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) (by
          unfold emptyBase; simp [lift, usize_wrapping_sub_zero]))
        apply QuietEval.bind (QuietEval.lift (v := some (packedSort u)) (by
          unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          have hc : (UScalar.cast UScalarTy.Usize e).val = e.val := by
            have hlt : e.val < 2 ^ System.Platform.numBits := by scalar_tac
            simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]
          simp [alloc.vec.Vec.deref, hc, he]))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [core.option.Option.expect])
    · exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref])

private theorem quietEval_packed_idx_sort_L000_9 {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (e u : U32)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (he : inp.t.scope.packed.tail.val[e.val]? = some (packedSort u)) :
    QuietEval tls
      (Body.Kernel.scope_backend.Storage.packed_uncached
        inp.t.scope (UScalar.cast UScalarTy.Usize e))
      (packedSort u) :=
  quietEval_packed_idx_sort_L000_8 inp e u hpbase he

private theorem quietEval_check_closed_sort_D {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (e u : U32)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (he : inp.t.scope.packed.tail.val[e.val]? = some (packedSort u)) :
    QuietEval tls (Body.Kernel.parse.Input.check_closed inp 1#u32 e) (.Ok ()) := by
  unfold Body.Kernel.parse.Input.check_closed
  apply QuietEval.bind (QuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
  apply QuietEval.bind (a := false)
  · unfold Body.Kernel.scope_backend.Storage.has_free_at
    apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
    apply QuietEval.bind (quietEval_packed_idx_sort_L000_8 inp e u hpbase he)
    exact QuietEval.lift (by
      unfold packedSort scope_backend.PackedNode.has_free scope_backend.FREE_SHIFT
      have h0 : UScalar.wrapping_shr_UScalar 0#u8 1#u8 = 0#u8 := by decide
      simp only [lift, bind_ok, h0]; rfl)
  · split
    · rename_i hno; exact absurd hno Bool.false_ne_true
    · apply QuietEval.bind (QuietEval.lift (v := inp.t.scope) (by simp [term.Terms.Insts.CoreOpsDerefDerefStorage.deref]))
      apply QuietEval.bind (a := 0#u16)
      · unfold Body.Kernel.scope_backend.Storage.short_bound_at
        apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
        apply QuietEval.bind (quietEval_packed_idx_sort_L000_8 inp e u hpbase he)
        exact QuietEval.lift (by unfold packedSort; rfl)
      · split
        · rename_i hno; exact absurd hno (by decide)
        · exact QuietEval.lift rfl

private theorem quietEval_parse_declaration_D {p : Nat} {tls : ThreadLocal p}
    (hinit : tls.limits = ScopedLimits.initial p)
    (inp inp1 inp2 inpOut : parse.Input) (tyId tyU : U32)
    (henv : inp.env = env1)
    (hviews : inp.views = emptyModuleViews)
    (hctx : inp.context = witnessInp0.context)
    (hcnt : inp.count = 0#usize)
    (hjobs : inp.jobs = alloc.vec.Vec.new parse.Job)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (hget0 : inp.t.scope.packed.tail.val[0]? = some (packedSort 0#u32))
    (hgetTy : inp.t.scope.packed.tail.val[tyId.val]? = some (packedSort tyU))
    (h1_eq : inp1.t = inp.t ∧ inp1.env = inp.env ∧ inp1.context = inp.context ∧
             inp1.count = inp.count ∧ inp1.jobs = inp.jobs)
    (h2_eq : inp2.t = inp.t ∧ inp2.env = inp.env ∧ inp2.context = inp.context ∧
             inp2.count = inp.count ∧ inp2.jobs = inp.jobs)
    (hcd1 : QuietEval tls (Body.Kernel.parse.Input.check_dependencies inp tyId) (.Ok (), inp1))
    (hcd2 : QuietEval tls (Body.Kernel.parse.Input.check_dependencies inp1 0#u32) (.Ok (), inp2))
    (hOut : inpOut = { inp2 with
      env := env2 tyId
      count := 1#usize
      jobs := alloc.vec.Vec.from (List.cons (jobDef tyId witnessLimits) List.nil) (by simp only [List.length_cons, List.length_nil]; scalar_tac) }) :
    QuietEval tls (Body.Kernel.parse.Input.declaration inp (envDeclDef tyId) (some 0#u32) false) (.Ok (), inpOut) := by
  have hpackedIdx9 := fun e u he => quietEval_packed_idx_sort_L000_9 (tls := tls) inp e u hpbase he
  have hcheckClosed := fun e u he => quietEval_check_closed_sort_D (tls := tls) inp e u hpbase he
  rcases h1_eq with ⟨h1t, h1e, h1c, h1cnt, h1j⟩
  rcases h2_eq with ⟨h2t, h2e, h2c, h2cnt, h2j⟩
  unfold Body.Kernel.parse.Input.declaration Body.Kernel.parse.Input.install
  apply QuietEval.bind (a := .Ok ())
  · unfold Body.Kernel.parse.views.Input.reject_copy_name
    split
    · rename_i hno; simp [hviews, emptyModuleViews] at hno
    · exact QuietEval.lift rfl
  · dsimp only
    apply QuietEval.bind (a := false)
    · rw [henv]; exact quietEval_has_root_D
    · rw [dite_eq_right Bool.false_ne_true]
      · apply QuietEval.bind (a := false)
        · rw [henv]; exact quietEval_env_taken_D
        · rw [dite_eq_right Bool.false_ne_true]
          · apply QuietEval.bind (hcheckClosed tyId tyU hgetTy)
            dsimp only
            apply QuietEval.bind (a := Sum.inl (some 0#u32))
            · apply QuietEval.bind (hcheckClosed 0#u32 0#u32 hget0)
              exact QuietEval.lift rfl
            · dsimp only
              apply QuietEval.bind (QuietEval.lift (v := false) rfl)
              apply QuietEval.bind (a := Sum.inl (inp2, env.Kind.Definition 0#u32 env.Hints.Abbrev, some 0#u32))
              · split
                · rename_i hno; exact absurd hno Bool.false_ne_true
                · apply QuietEval.bind hcd1
                  dsimp only
                  apply QuietEval.bind (a := (.Ok (), inp1))
                  · exact quietEval_check_universe_scope_sort inp1 tyId tyU _ (by rw [h1t]; exact hpackedIdx9 tyId tyU hgetTy)
                  · dsimp only
                    apply QuietEval.bind hcd2
                    dsimp only
                    apply QuietEval.bind (QuietEval.lift (v := (env.Kind.Definition 0#u32 env.Hints.Abbrev, true)) rfl)
                    split
                    · apply QuietEval.bind (a := (.Ok (), inp2))
                      · exact quietEval_check_universe_scope_sort inp2 0#u32 0#u32 _ (by rw [h2t]; exact hpackedIdx9 0#u32 0#u32 hget0)
                      · exact QuietEval.lift rfl
                    · rename_i hno; exact absurd rfl hno
              · dsimp only
                apply QuietEval.bind (QuietEval.lift (v := false) rfl)
                apply QuietEval.bind (QuietEval.lift (v := Sum.inl (inp2, (none : Option (alloc.sync.Arc env.Identity)))) rfl)
                dsimp only
                apply QuietEval.bind (QuietEval.lift (v := inp2.context) (by
                  simp [parse.views.Input.context, alloc.sync.Arc.clone]))
                apply QuietEval.bind (QuietEval.lift (v := inp2.context) (by simp [alloc.sync.Arc.deref, lift]))
                apply QuietEval.bind (a := (.Ok (), inp2.t))
                · rw [h2e, henv]; exact quietEval_validate_signature_D inp2.t inp2.context tyId
                · dsimp only
                  split
                  · rename_i hno; exact absurd hno Bool.false_ne_true
                  · apply QuietEval.bind (QuietEval.lift (v := envDeclDef tyId) (by unfold envDeclDef; rfl))
                    apply QuietEval.bind (QuietEval.lift (v := envDeclDef tyId) (by simp [alloc.sync.Arc.clone, lift]))
                    apply QuietEval.bind (a := (.Ok (), { inp2 with env := env2 tyId }))
                    · unfold Body.Kernel.parse.Input.insert_decl_arc
                      apply QuietEval.bind (QuietEval.lift (v := envDeclDef tyId) (by simp [alloc.sync.Arc.deref, lift]))
                      apply QuietEval.bind (a := (.Ok (), env2 tyId))
                      · rw [h2e, henv]; exact quietEval_env_insert_arc_D tyId
                      · dsimp only
                        apply QuietEval.bind (a := false)
                        · exact quietEval_synthetic_is_spelling_D tyId
                        · split
                          · rename_i hno; exact absurd hno Bool.false_ne_true
                          · exact QuietEval.lift rfl
                    · dsimp only
                      apply QuietEval.bind (a := witnessLimits)
                      · apply QuietEval.bind (QuietEval.lift (v := ⟨0⟩) (by unfold limits.DECLARING; rfl))
                        exact QuietEval.localKeyGet_init hinit
                      · exact QuietEval.lift (by
                          have hpush : inp2.jobs.push (jobDef tyId witnessLimits) =
                              Result.ok (alloc.vec.Vec.from (List.cons (jobDef tyId witnessLimits) List.nil) (by simp; scalar_tac)) := by
                            rw [h2j, hjobs, vec_push_eq (h := by rw [vec_new_val]; simp; scalar_tac)]
                            congr 1
                          have hadd : Usize.wrapping_add inp2.count 1#usize = 1#usize := by
                            rw [h2cnt, hcnt]; exact usize_wrapping_add_eq (by scalar_tac)
                          rw [hOut]
                          unfold jobDef at hpush
                          rw [h2c, hctx]
                          rw [hpush, bind_ok, lift, hadd, bind_ok]; rfl)

theorem quietEval_declare_def_on {p : Nat} {tls : ThreadLocal p}
    (hinit : tls.limits = ScopedLimits.initial p)
    (inp : parse.Input) (tyId : U32) (tyU : U32)
    (henv : inp.env = env1)
    (hfail : inp.transaction_failed = false)
    (hroot : inp.root = false)
    (hviews : inp.views = emptyModuleViews)
    (hctx : inp.context = witnessInp0.context)
    (hcnt : inp.count = 0#usize)
    (hjobs : inp.jobs = alloc.vec.Vec.new parse.Job)
    (hrec : inp.recording_deps = false)
    (htx : inp.transaction = none)
    (hsmall : NodeMemoSmall inp.dependencies)
    (htodo : inp.dep_todo = alloc.vec.Vec.new U32)
    (hpbase : inp.t.scope.packed.base = emptyBase scope_backend.PackedNode)
    (hget0 : inp.t.scope.packed.tail.val[0]? = some (packedSort 0#u32))
    (hgetTy : inp.t.scope.packed.tail.val[tyId.val]? = some (packedSort tyU))
    (hty_lt : tyId.val < 4096) :
    ∃ dep, QuietEval tls
      (Body.Kernel.declaration.Input.declare inp (declDef tyId))
      (.Ok (), { inp with
        env := env2 tyId
        count := 1#usize
        jobs := alloc.vec.Vec.from (List.cons (jobDef tyId witnessLimits) List.nil) (by simp; scalar_tac)
        dependencies := dep
        dep_todo := alloc.vec.Vec.new U32 }) := by
  rcases quietEval_check_dependencies_sort (tls := tls) inp tyId tyU hrec htx hsmall htodo hpbase hgetTy hty_lt with
    ⟨dep1, hsmall1, hcd1⟩
  let inp1 : parse.Input := { inp with dependencies := dep1, dep_todo := alloc.vec.Vec.new U32 }
  rcases quietEval_check_dependencies_sort (tls := tls) inp1 0#u32 0#u32 hrec htx hsmall1 rfl hpbase hget0 (by decide) with
    ⟨dep2, hsmall2, hcd2⟩
  let inp2 : parse.Input := { inp1 with dependencies := dep2, dep_todo := alloc.vec.Vec.new U32 }
  refine ⟨dep2, ?_⟩
  let inpOut : parse.Input :=
    { inp with
      env := env2 tyId
      count := 1#usize
      jobs := alloc.vec.Vec.from (List.cons (jobDef tyId witnessLimits) List.nil) (by simp only [List.length_cons, List.length_nil]; scalar_tac)
      dependencies := dep2
      dep_todo := alloc.vec.Vec.new U32 }
  apply quietEval_declare_def_outer inp inpOut tyId henv hviews hfail hroot rfl
  unfold Body.Kernel.declaration.Input.declare_inner
  apply QuietEval.bind (a := core.result.Result.Ok false)
  · exact quietEval_identical_redeclaration_D inp tyId henv
  · dsimp only
    split
    · rename_i hno; exact absurd hno Bool.false_ne_true
    · dsimp only [declDef]
      apply QuietEval.bind (quietEval_valid_expr_sort inp 0#u32 0#u32 hpbase hget0)
      dsimp only
      apply QuietEval.bind (QuietEval.lift (v := false) rfl)
      apply QuietEval.bind (QuietEval.lift (v := false) rfl)
      apply QuietEval.bind (a := .Ok (envDeclDef tyId))
      · exact quietEval_into_decl_def inp tyId tyU henv hpbase hgetTy
      · dsimp only
        exact quietEval_parse_declaration_D hinit inp inp1 inp2 inpOut tyId tyU
          henv hviews hctx hcnt hjobs hpbase hget0 hgetTy
          ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hcd1 hcd2 rfl

theorem quietEval_declare_def_good {p : Nat} {tls : ThreadLocal p}
    (hinit : tls.limits = ScopedLimits.initial p) :
    ∃ dep, QuietEval tls
      (Body.Kernel.declaration.Input.declare witnessInp4_good (declDef 1#u32))
      (.Ok (), { witnessInp5_good with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 }) :=
  quietEval_declare_def_on hinit witnessInp4_good 1#u32 1#u32 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Or.inl (by simp [witnessInp4_good, witnessInp3_good, witnessInp2, witnessInp1, witnessInp0]))
    rfl rfl
    (by simp [witnessInp4_good, scope2])
    (by simp [witnessInp4_good, scope2])
    (by decide)

theorem quietEval_declare_def_bad {p : Nat} {tls : ThreadLocal p}
    (hinit : tls.limits = ScopedLimits.initial p) :
    ∃ dep, QuietEval tls
      (Body.Kernel.declaration.Input.declare witnessInp2_bad (declDef 0#u32))
      (.Ok (), { witnessInp3_bad with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 }) :=
  quietEval_declare_def_on hinit witnessInp2_bad 0#u32 0#u32 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Or.inl (by simp [witnessInp2_bad, witnessInp1, witnessInp0]))
    rfl rfl
    (by simp [witnessInp2_bad, scope1])
    (by simp [witnessInp2_bad, scope1])
    (by decide)


/-! ### Connecting Steps 1–6 to `QuietEntryEval` and declaration delta obligations -/

theorem QuietEval.toEntryEval {p : Nat} {tls : ThreadLocal p}
    {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    (he : QuietEval tls (sessionEntryCode c args).body ((sessionEntryCode c args).pack ⟨ret, out⟩)) :
    QuietEntryEval tls c args ret out := by
  obtain ⟨q, hq, hev⟩ := he []
  rw [List.append_nil] at hev
  exact ⟨q, hev, hq⟩

theorem lookupDeclInMap_empty (k : U32) :
    lookupDeclInMap (emptyMap U32 (alloc.sync.Arc env.Decl)) k = Result.ok none := by
  unfold lookupDeclInMap storage.Map.get emptyMap emptyHashMap
  simp [std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.search,
    KernelModel.FiniteMap.empty, bind_ok]

theorem lookupDeclInMap_singleton (k0 : U32) (d : env.Decl) (k : U32) :
    lookupDeclInMap (singletonMap k0 d) k =
      if k = k0 then Result.ok (some d) else Result.ok none := by
  unfold lookupDeclInMap storage.Map.get singletonMap singletonHashMap putHashMap emptyHashMap
  simp only [std.collections.hash.map.HashMap.get, KernelModel.FiniteMap.put,
    KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase, List.filter_nil,
    KernelModel.FiniteMap.search, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
    core.cmp.EqU32, bind_ok]
  by_cases h : k = k0
  · subst h
    have heq : core.cmp.impls.PartialEqU32.eq k k = true := by
      unfold core.cmp.impls.PartialEqU32.eq; simp
    simp [bind_ok]
  · have hne : core.cmp.impls.PartialEqU32.eq k0 k = false := by
      unfold core.cmp.impls.PartialEqU32.eq
      simp [Ne.symm h]
    simp [h, hne, bind_ok]

theorem mapDeltaMatches_declDef (tyId : U32) :
    MapDeltaMatches (emptyMap U32 (alloc.sync.Arc env.Decl))
      (singletonMap 1#u32 (envDeclDef tyId)) (List.cons (1#u32, envDeclDef tyId) List.nil) List.nil := by
  refine ⟨by simp, by simp, by simp [StrictlySortedU32], ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨?_, ?_⟩
    · rw [lookupDeclInMap_singleton]; simp
    · rw [lookupDeclInMap_empty]; intro heq; cases Result.ok_injective heq
  · intro k hk; cases hk
  · intro k hne
    rw [lookupDeclInMap_singleton, lookupDeclInMap_empty] at hne
    by_cases hk : k = 1#u32
    · subst hk
      left; exact ⟨envDeclDef tyId, by rw [lookupDeclInMap_singleton]; simp, by simp⟩
    · simp [hk] at hne

theorem canonicalDeltaOrder_declDef (preKeys postKeys : Nat → Option env.NameKey) (tyId : U32) :
    CanonicalDeltaOrder preKeys postKeys (declDef tyId) (List.cons (1#u32, envDeclDef tyId) List.nil) := by
  refine ⟨List.cons (1#u32, envDeclDef tyId) List.nil, List.nil, List.nil, List.nil, rfl, ?_, ?_, by simp [StrictlySortedU32]⟩
  · simp [declDef, canonicalPrimaryRoleKeys]; decide
  · exact ⟨rfl, rfl, fun _ h => nomatch h⟩

/-! ### Step 7: Concrete flush worker & 2-lane concurrent replay -/

theorem QuietEval.read_atomicBoolLoad_never {p : Nat} {tls : ThreadLocal p}
    (a : Arg Site.atomicBoolLoad)
    (hnever : Flag.ofCell (p := p) a.1.cell = some .never) :
    QuietEval tls (Body.read (σ := Generated.signature) Site.atomicBoolLoad a) false := by
  intro rest
  refine ⟨[⟨Site.atomicBoolLoad, a, false, 0⟩], ?_, ?_⟩
  · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact ⟨hnever, rfl⟩
  · have := congrFun (Body.read_eval (σ := Generated.signature) Site.atomicBoolLoad a)
      ([⟨Site.atomicBoolLoad, a, false, 0⟩] ++ rest)
    rw [this]; simp [takeReply]

/-- Concrete slot index in a 1024-slot `table.Table` (`shift = 54#u32`). -/
def tableHome1024 (key : U64) : Usize :=
  UScalar.cast .Usize (Std.U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64) 54#u32)

theorem tableHome1024_lt (key : U64) : (tableHome1024 key).val < 1024 := by
  unfold tableHome1024
  have hlt : (Std.U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64) 54#u32).val < 1024 := by
    have hbv : (Std.U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64) 54#u32).bv =
        (core.num.U64.wrapping_mul key 11400714819323198485#u64).bv >>> (54 % 64) := rfl
    change (Std.U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64) 54#u32).bv.toNat < 1024
    rw [hbv, BitVec.toNat_ushiftRight]
    have h64 : (core.num.U64.wrapping_mul key 11400714819323198485#u64).bv.toNat < 2 ^ 64 := BitVec.isLt _
    have h54 : (54 % 64 : Nat) = 54 := rfl
    change (core.num.U64.wrapping_mul key 11400714819323198485#u64).bv.toNat >>> 54 < 1024
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hcast : (UScalar.cast .Usize (Std.U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64) 54#u32)).val =
      (Std.U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64) 54#u32).val := by
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    have hpow : 1024 ≤ 2 ^ System.Platform.numBits := by
      cases System.Platform.numBits_eq <;> simp_all
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hpow)
  rw [hcast]; exact hlt

/-- `table.words key` as a pure value. -/
def tableWordsVal (key : U64) : Array U32 2#usize :=
  Array.make 2#usize (List.cons (UScalar.cast .U32 key)
    (List.cons (UScalar.cast .U32 (Std.UScalar.wrapping_shr_IScalar key 32#i32)) List.nil))

theorem table_words_eq (key : U64) : table.words key = Result.ok (tableWordsVal key) := by
  unfold table.words tableWordsVal; simp [lift, bind_ok]

theorem table_grow_empty_ok {T : Type} (C : core.marker.Copy T) (D : core.default.Default T)
    (t : table.Table T) (hcl : ∀ x : T, C.cloneInst.clone x = Result.ok x)
    (hs0 : t.slots.val = []) :
    ∃ t' : table.Table T,
      table.Table.grow C D t = Result.ok t' ∧
      t'.slots.val = List.replicate 1024 { key := table.EMPTY, value := t.filler } ∧
      t'.len = t.len ∧ t'.limit = 784#usize ∧ t'.shift = 54#u32 ∧ t'.filler = t.filler := by
  unfold table.Table.grow
  have hlen0 : t.slots.len = 0#usize := by
    apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, hs0, Usize.ofNatCore_val_eq]
  have hmin : table.MIN_SLOTS = Result.ok 1024#usize := by
    unfold table.MIN_SLOTS
    have hlt : (10#i32).val < UScalarTy.Usize.numBits := by
      have hnb := System.Platform.numBits_eq
      change (10 : Int) < (System.Platform.numBits : Int)
      rcases hnb with h | h <;> simp [h]
    have hsp := UScalar.ShiftLeft_IScalar_spec 1#usize 10#i32 (UScalar.size .Usize) (by decide) hlt rfl
    cases hs : (1#usize <<< 10#i32 : Result Usize) with
    | ret z =>
      change _ = Result.ok z at hs; rw [hs] at hsp
      have hz := (WP.spec_ok z).mp hsp
      refine congrArg Result.ok (uscalar_eq_of_val ?_)
      rw [hz.1]
      have hnb := System.Platform.numBits_eq
      have h1024 : (1024#usize).val = 1024 := by scalar_tac
      have h1v : (1#usize).val = 1 := by scalar_tac
      have h10v : (10#i32).toNat = 10 := by decide
      rw [h1024, h1v, h10v]
      simp only [UScalar.size, UScalarTy.numBits, Nat.shiftLeft_eq]
      rcases hnb with h | h <;> simp [h]
    | vis e k => rw [hs] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hs] at hsp; exact False.elim (WP.spec_div.mp hsp)
  have hsz : core.cmp.impls.OrdUsize.max (Usize.wrapping_mul 2#usize 0#usize) 1024#usize = 1024#usize := by
    apply uscalar_eq_of_val
    rw [core.cmp.impls.OrdUsize.max_val]
    have hm0 : (Usize.wrapping_mul 2#usize 0#usize).val = 0 := by
      simp [Usize.wrapping_mul, UScalar.val]
    rw [hm0]
    rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  have hfe : ∃ v : alloc.vec.Vec (table.Slot T),
      v.val = List.replicate 1024 { key := table.EMPTY, value := t.filler } ∧
      alloc.vec.from_elem (table.Slot.Insts.CoreCloneClone C.cloneInst)
        { key := table.EMPTY, value := t.filler } 1024#usize = Result.ok v := by
    unfold alloc.vec.from_elem
    have hclSlot : ∀ sl ∈ List.replicate (1024#usize).val ({ key := table.EMPTY, value := t.filler } : table.Slot T),
        (table.Slot.Insts.CoreCloneClone C.cloneInst).clone sl = Result.ok sl := by
      intro sl _; unfold table.Slot.Insts.CoreCloneClone table.Slot.Insts.CoreCloneClone.clone
      simp only [core.array.CloneArray.clone, hcl, bind_ok]
      have har : ∀ (a : Array U32 2#usize),
          Array.clone (fun x => Result.ok (core.clone.impls.CloneU32.clone x)) a = Result.ok a := by
        intro a
        have hsp := Array.clone_spec (clone := fun x => Result.ok (core.clone.impls.CloneU32.clone x)) (s := a)
          (fun _ _ => rfl)
        cases hc : Array.clone (fun x => Result.ok (core.clone.impls.CloneU32.clone x)) a with
        | ret a' =>
          change _ = Result.ok a' at hc; rw [hc] at hsp
          have h1 := (WP.spec_ok a').mp hsp
          exact congrArg Result.ok h1
        | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
        | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
      rw [har]; simp [bind_ok]
    have hsp := List.clone_spec hclSlot
    cases hclL : List.clone (table.Slot.Insts.CoreCloneClone C.cloneInst).clone
        (List.replicate (1024#usize).val ({ key := table.EMPTY, value := t.filler } : table.Slot T)) with
    | ret l' =>
      change _ = Result.ok l' at hclL; rw [hclL] at hsp
      have hl := (WP.spec_ok l').mp hsp
      have hlen_le : l'.val.length ≤ Usize.max := by rw [hl.1, List.length_replicate, h1024]; scalar_tac
      refine ⟨alloc.vec.Vec.from l'.val hlen_le, ?_, ?_⟩
      · rw [vec_from_val, hl.1, h1024]
      · exact (Aeneas.Std.bind_ok _ _).trans (congrArg Result.ok (by
          unfold alloc.vec.Vec.from Slice.from; rfl))
    | vis e k => rw [hclL] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hclL] at hsp; exact False.elim (WP.spec_div.mp hsp)
  rcases hfe with ⟨v, hv_val, hfe_eq⟩
  have htz : core.num.Usize.trailing_zeros 1024#usize = Result.ok 10#u32 := by
    unfold core.num.Usize.trailing_zeros
    dsimp only
    have hnb : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 := System.Platform.numBits_eq
    rcases hnb with h32 | h64
    · simp only [Usize.numBits, UScalarTy.numBits, h32, h1024]
      split
      · rename_i hc
        refine congrArg Result.ok (uscalar_eq_of_val ?_)
        rw [U32.ofNatCore_val_eq]; decide
      · rename_i hc; exfalso; exact hc (by decide)
    · simp only [Usize.numBits, UScalarTy.numBits, h64, h1024]
      split
      · rename_i hc
        refine congrArg Result.ok (uscalar_eq_of_val ?_)
        rw [U32.ofNatCore_val_eq]; decide
      · rename_i hc; exfalso; exact hc (by decide)
  have hdiv : (1024#usize / 64#usize : Result Usize) = Result.ok 16#usize := by
    have hsp := UScalar.div_spec (x := 1024#usize) (y := 64#usize) (by decide)
    rcases hsp with ⟨q, hq, hqv⟩
    have hq16 : q = 16#usize := uscalar_eq_of_val (by rw [hqv]; rfl)
    rw [hq, hq16]
  have h64sub : U32.wrapping_sub 64#u32 10#u32 = 54#u32 := by decide
  have hmul : Usize.wrapping_mul 16#usize 49#usize = 784#usize := by
    apply uscalar_eq_of_val; simp [Usize.wrapping_mul, UScalar.val]
  refine ⟨{ t with slots := v, limit := 784#usize, shift := 54#u32 }, ?_, hv_val, rfl, rfl, rfl, rfl⟩
  rw [hlen0]
  simp only [lift, bind_ok]
  rw [hmin, bind_ok]
  simp only [hsz]
  rw [hfe_eq, bind_ok]
  simp only [core.mem.replace, htz, h64sub, hdiv, hmul, bind_ok, alloc.vec.IntoIteratorVec.into_iter]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  erw [table.Table.grow_loop0.eq_1]
  have hnext : alloc.vec.into_iter.IteratorIntoIter.next t.slots = Result.ok (none, t.slots) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    · rename_i hc; rw [hs0] at hc; cases hc
  rw [hnext]; exact Aeneas.Std.bind_ok _ _

theorem partialEqArray2_u32_eq (a b : Array U32 2#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = Result.ok (decide (a = b)) := by
  have ha : a.val.length = 2 := a.property
  have hb : b.val.length = 2 := b.property
  unfold core.array.equality.PartialEqArray.eq
  simp only [Array.length, ha, hb, ↓reduceIte]
  rcases h1 : a.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [h1] at ha
  rcases h2 : b.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨_, _⟩⟩⟩ <;> simp [h2] at hb
  have hab : a = b ↔ a0 = b0 ∧ a1 = b1 := by
    constructor
    · intro h; subst h; rw [h1] at h2; injection h2 with e0 e1; injection e1 with e1' _; exact ⟨e0, e1'⟩
    · rintro ⟨rfl, rfl⟩; exact Aeneas.Std.Array.ext a b (by rw [h1, h2])
  simp only [List.zip]
  by_cases hc0 : a0 = b0 <;> by_cases hc1 : a1 = b1
  · have hEq : a = b := hab.mpr ⟨hc0, hc1⟩
    simp [hc0, hc1, hEq]; rfl
  · have hNe : a ≠ b := fun h => hc1 (hab.mp h).2
    have hNeV : a1.val ≠ b1.val := fun h => hc1 (uscalar_eq_of_val h)
    simp [hc0, hNe, hNeV]; change (fun _ => false) <$> pure true = _; rw [map_pure]; rfl
  · have hNe : a ≠ b := fun h => hc0 (hab.mp h).1
    have hNeV : a0.val ≠ b0.val := fun h => hc0 (uscalar_eq_of_val h)
    simp [hNe, hNeV]; rfl
  · have hNe : a ≠ b := fun h => hc0 (hab.mp h).1
    have hNeV : a0.val ≠ b0.val := fun h => hc0 (uscalar_eq_of_val h)
    simp [hNe, hNeV]; rfl

theorem table_get_slot_empty {T : Type} (C : core.marker.Copy T) (D : core.default.Default T)
    (t : table.Table T) (key : U64)
    (h1024 : t.slots.val.length = 1024) (hshift : t.shift = 54#u32)
    (hemp : (t.slots.val[(tableHome1024 key).val]'(by rw [h1024]; exact tableHome1024_lt key)).key = table.EMPTY) :
    table.Table.get C D t key = Result.ok none := by
  unfold table.Table.get
  by_cases h0 : t.len = 0#usize
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hhome : table.Table.home C D t key = Result.ok (tableHome1024 key) := by
      unfold table.Table.home tableHome1024; rw [hshift]; simp [lift, bind_ok]
    simp only [lift, bind_ok]
    rw [hhome, bind_ok, table_words_eq, bind_ok, table.Table.get_loop.eq_1]
    have hlt := tableHome1024_lt key
    rw [vec_index_ok t.slots (tableHome1024 key) (by rw [h1024]; exact hlt), bind_ok, hemp]
    have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 table.EMPTY table.EMPTY = Result.ok true := by
      rw [partialEqArray2_u32_eq]; simp
    rw [heq, bind_ok]; simp [bind_ok]

theorem table_get_slot_hit {T : Type} (C : core.marker.Copy T) (D : core.default.Default T)
    (t : table.Table T) (key : U64) (val : T)
    (h1024 : t.slots.val.length = 1024) (hshift : t.shift = 54#u32) (hne0 : t.len ≠ 0#usize)
    (hneEmpty : tableWordsVal key ≠ table.EMPTY)
    (hhit : t.slots.val[(tableHome1024 key).val]'(by rw [h1024]; exact tableHome1024_lt key) =
      { key := tableWordsVal key, value := val }) :
    table.Table.get C D t key = Result.ok (some val) := by
  unfold table.Table.get
  simp only [hne0, ↓reduceIte, lift, bind_ok]
  have hhome : table.Table.home C D t key = Result.ok (tableHome1024 key) := by
    unfold table.Table.home tableHome1024; rw [hshift]; simp [lift, bind_ok]
  rw [hhome, bind_ok, table_words_eq, bind_ok, table.Table.get_loop.eq_1]
  have hlt := tableHome1024_lt key
  rw [vec_index_ok t.slots (tableHome1024 key) (by rw [h1024]; exact hlt), bind_ok, hhit]
  have hne : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 (tableWordsVal key) table.EMPTY = Result.ok false := by
    rw [partialEqArray2_u32_eq]; simp [hneEmpty]
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 (tableWordsVal key) (tableWordsVal key) = Result.ok true := by
    rw [partialEqArray2_u32_eq]; simp
  rw [hne, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [heq, bind_ok]; simp [bind_ok]

theorem table_insert_slot_empty {T : Type} (C : core.marker.Copy T) (D : core.default.Default T)
    (t : table.Table T) (key : U64) (val : T)
    (h1024 : t.slots.val.length = 1024) (hshift : t.shift = 54#u32) (hlim : t.limit = 784#usize)
    (hltLim : t.len.val < 784)
    (hemp : (t.slots.val[(tableHome1024 key).val]'(by rw [h1024]; exact tableHome1024_lt key)).key = table.EMPTY) :
    ∃ t' : table.Table T,
      table.Table.insert C D t key val = Result.ok t' ∧
      t'.slots.val = t.slots.val.set (tableHome1024 key).val { key := tableWordsVal key, value := val } ∧
      t'.slots.val.length = 1024 ∧
      t'.len = Usize.wrapping_add t.len 1#usize ∧
      t'.limit = 784#usize ∧ t'.shift = 54#u32 ∧ t'.filler = t.filler := by
  unfold table.Table.insert
  have hnotge : ¬ (t.len ≥ t.limit) := by
    rw [hlim]; intro h; have : t.len.val ≥ (784#usize).val := h; change t.len.val ≥ 784 at this; omega
  rw [ite_eq_right hnotge, bind_ok]
  simp only [lift, bind_ok]
  have hhome : table.Table.home C D t key = Result.ok (tableHome1024 key) := by
    unfold table.Table.home tableHome1024; rw [hshift]; simp [lift, bind_ok]
  rw [hhome, bind_ok, table_words_eq, bind_ok, table.Table.insert_loop.eq_1]
  have hlt := tableHome1024_lt key
  rw [vec_index_ok t.slots (tableHome1024 key) (by rw [h1024]; exact hlt), bind_ok, hemp]
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 table.EMPTY table.EMPTY = Result.ok true := by
      rw [partialEqArray2_u32_eq]; simp
  rw [heq, bind_ok]; simp only [↓reduceIte]
  unfold table.Table.insert_at
  rw [table_words_eq, bind_ok]
  rcases vec_index_mut_ok t.slots (tableHome1024 key) (by rw [h1024]; exact hlt) with ⟨back, him, hback⟩
  rw [him, bind_ok]
  refine ⟨{ t with slots := back { key := tableWordsVal key, value := val }, len := Usize.wrapping_add t.len 1#usize },
    by simp [lift, bind_ok], hback _, ?_, rfl, hlim, hshift, rfl⟩
  rw [hback, List.length_set, h1024]


theorem table_empty_insert_ok {T : Type} (C : core.marker.Copy T) (D : core.default.Default T)
    (t : table.Table T) (hcl : ∀ x : T, C.cloneInst.clone x = Result.ok x)
    (hs0 : t.slots.val = []) (hlen0 : t.len = 0#usize) (hlim0 : t.limit = 0#usize)
    (key : U64) (val : T) :
    ∃ t' : table.Table T,
      table.Table.insert C D t key val = Result.ok t' ∧
      t'.slots.val = (List.replicate 1024 { key := table.EMPTY, value := t.filler }).set
        (tableHome1024 key).val { key := tableWordsVal key, value := val } ∧
      t'.slots.val.length = 1024 ∧
      t'.len = 1#usize ∧ t'.limit = 784#usize ∧ t'.shift = 54#u32 ∧ t'.filler = t.filler := by
  unfold table.Table.insert
  simp only [hlen0, hlim0, le_refl, ↓reduceIte]
  obtain ⟨tg, hgrow, hgslots, hglen, hglim, hgshift, hgfill⟩ := table_grow_empty_ok C D t hcl hs0
  rw [hgrow, bind_ok]
  simp only [lift, bind_ok]
  have hhome : table.Table.home C D tg key = Result.ok (tableHome1024 key) := by
    unfold table.Table.home tableHome1024; rw [hgshift]; simp [lift, bind_ok]
  rw [hhome, bind_ok, table_words_eq, bind_ok, table.Table.insert_loop.eq_1]
  have hlt := tableHome1024_lt key
  have hg1024 : tg.slots.val.length = 1024 := by rw [hgslots, List.length_replicate]
  have hemp : (tg.slots.val[(tableHome1024 key).val]'(by rw [hg1024]; exact hlt)).key = table.EMPTY := by
    simp only [hgslots, List.getElem_replicate]
  rw [vec_index_ok tg.slots (tableHome1024 key) (by rw [hg1024]; exact hlt), bind_ok, hemp]
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 table.EMPTY table.EMPTY = Result.ok true := by
      rw [partialEqArray2_u32_eq]; simp
  rw [heq, bind_ok]; simp only [↓reduceIte]
  unfold table.Table.insert_at
  rw [table_words_eq, bind_ok]
  rcases vec_index_mut_ok tg.slots (tableHome1024 key) (by rw [hg1024]; exact hlt) with ⟨back, him, hback⟩
  rw [him, bind_ok]
  have h1 : Usize.wrapping_add tg.len 1#usize = 1#usize := by
    rw [hglen, hlen0]; apply uscalar_eq_of_val; simp [Usize.wrapping_add, UScalar.val]
  refine ⟨{ tg with slots := back { key := tableWordsVal key, value := val }, len := Usize.wrapping_add tg.len 1#usize },
    by simp [lift, bind_ok], ?_, ?_, h1, hglim, hgshift, hgfill⟩
  · rw [hback, hgslots]
  · rw [hback, List.length_set, hg1024]

/-- Key structural fields of a fresh `nbe.Store` returned by `Store::default()`. -/
def StoreInitFields (s : nbe.Store) : Prop :=
  s.u = initUniverses ∧
  s.vals.val = List.cons ({ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot) List.nil ∧
  s.envs.val = List.cons (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64) List.nil ∧
  s.sorts.len = 0#usize ∧ s.sorts.slots.val = [] ∧ s.sorts.limit = 0#usize ∧
  s.imported.len = 0#usize ∧ s.imported.slots.val = [] ∧ s.imported.limit = 0#usize ∧
  s.consts.len = 0#usize ∧ s.consts.slots.val = [] ∧ s.consts.limit = 0#usize ∧
  s.level_eqs = emptyHashMap (U32 × U32) Bool ∧
  s.prop_val = nbe.UNUSED ∧
  s.scopes = emptyHashMap (alloc.vec.Vec U32 × Bool × Bool) U32 ∧
  s.last_scope = (alloc.vec.Vec.new U32, false, false, 0#u32) ∧
  (s.generation = none ∨ s.generation = some 1#u64) ∧
  s.verdict_known = nbe.Known.NONE ∧
  s.native = emptyHashMap U32 Bool ∧
  (s.equal.val[0]'(by simp)).len = 0#usize ∧
  (s.unequal.val[0]'(by simp)).len = 0#usize ∧
  (s.unequal.val[0]'(by simp)).slots.val = [] ∧
  (s.unequal.val[0]'(by simp)).limit = 0#usize

private theorem default_table_eq {T : Type} (C : core.marker.Copy T) (D : core.default.Default T)
    {v : T} (hd : D.default = Result.ok v) :
    table.Table.Insts.CoreDefaultDefault.default C D =
      Result.ok { slots := alloc.vec.Vec.new (table.Slot T), len := 0#usize, limit := 0#usize, shift := 64#u32, filler := v } := by
  unfold table.Table.Insts.CoreDefaultDefault.default; rw [hd, bind_ok]

private theorem default_vec_eq (T : Type) :
    alloc.vec.Vec.Insts.CoreDefaultDefault.default T = Result.ok (alloc.vec.Vec.new T) := rfl

private theorem default_idIndex_ok {T : Type} (I : nbe.env_index.NonZeroId T) :
    ∃ x, nbe.env_index.IdIndex.Insts.CoreDefaultDefault.default I = Result.ok x :=
  ⟨_, rfl⟩

private theorem default_prunedCache_ok :
    ∃ x, nbe.PrunedCache.Insts.CoreDefaultDefault.default = Result.ok x :=
  ⟨_, by unfold nbe.PrunedCache.Insts.CoreDefaultDefault.default; exact Aeneas.Std.bind_ok _ _⟩

private theorem default_lossy_ok (n : U32) :
    ∃ x, table.Lossy.Insts.CoreDefaultDefault.default n = Result.ok x :=
  ⟨_, rfl⟩

private def emptyUnitTable : table.Table Unit :=
  { slots := alloc.vec.Vec.new (table.Slot Unit), len := 0#usize, limit := 0#usize, shift := 64#u32, filler := () }

private theorem default_array_unitTable_eq :
    core.default.DefaultArray.default 2#usize
      (table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault) =
      Result.ok (Array.repeat 2#usize emptyUnitTable) := by
  unfold core.default.DefaultArray.default table.Table.Insts.CoreDefaultDefault emptyUnitTable
  change Std.bind (table.Table.Insts.CoreDefaultDefault.default (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault) _ = _
  rw [default_table_eq (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault (v := ()) rfl]
  exact Aeneas.Std.bind_ok _ _

theorem store_default_quiet {p : Nat} {tls : ThreadLocal p} :
    ∃ s : nbe.Store,
      QuietEval tls Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default s ∧
      StoreInitFields s := by
  obtain ⟨ii0, hii0⟩ := default_idIndex_ok nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
  obtain ⟨ii1, hii1⟩ := default_idIndex_ok nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
  obtain ⟨pc0, hpc0⟩ := default_prunedCache_ok
  obtain ⟨lo0, hlo0⟩ := default_lossy_ok 16#u32
  have htU32 := default_table_eq core.marker.CopyU32 core.default.DefaultU32 (v := 0#u32) rfl
  have htV := default_table_eq nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault (v := 0#u32) rfl
  have htEnv := default_table_eq nbe.EnvId.Insts.CoreMarkerCopy nbe.EnvId.Insts.CoreDefaultDefault (v := 0#u32) rfl
  have htUnit := default_table_eq (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault (v := ()) rfl
  have htList := default_table_eq nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault (v := 0#u32) rfl
  have htPair := default_table_eq (BuiltinCopy (nbe.V × U32))
    (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32)
    (v := (0#u32, 0#u32)) (by
      unfold Pair.Insts.CoreDefaultDefault Pair.Insts.CoreDefaultDefault.default
        nbe.V.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault.default
        core.default.DefaultU32 core.default.DefaultU32.default
      exact (Aeneas.Std.bind_ok _ _).trans (Aeneas.Std.bind_ok _ _))
  have htTriple := default_table_eq (BuiltinCopy (nbe.V × nbe.List × U32))
    (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
    (v := (0#u32, 0#u32, 0#u32)) (by
      unfold TupleVUT.Insts.CoreDefaultDefault TupleVUT.Insts.CoreDefaultDefault.default
        nbe.V.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault.default
        nbe.List.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault.default
        core.default.DefaultU32 core.default.DefaultU32.default
      exact (Aeneas.Std.bind_ok _ _).trans ((Aeneas.Std.bind_ok _ _).trans (Aeneas.Std.bind_ok _ _)))
  have hinit : ∀ (base : nbe.Store),
      base.vals = alloc.vec.Vec.new nbe.Slot →
      base.spines = alloc.vec.Vec.new nbe.Spine →
      base.envs = alloc.vec.Vec.new nbe.EnvNode →
      base.lists = alloc.vec.Vec.new (Slice U32) →
      base.list_ids = emptyHashMap (Slice U32) nbe.List →
      ∃ s : nbe.Store, base.init = Result.ok s ∧
        s.u = base.u ∧
        s.vals.val = List.cons ({ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot) List.nil ∧
        s.envs.val = List.cons (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64) List.nil ∧
        s.sorts = base.sorts ∧ s.imported = base.imported ∧ s.consts = base.consts ∧
        s.level_eqs = base.level_eqs ∧ s.prop_val = base.prop_val ∧ s.scopes = base.scopes ∧
        s.last_scope = base.last_scope ∧ s.generation = base.generation ∧
        s.verdict_known = base.verdict_known ∧ s.native = base.native ∧
        s.equal = base.equal ∧ s.unequal = base.unequal := by
    intro base hvals hspines henvs hlists hlistids
    unfold nbe.Store.init nbe.Slot.new
    rw [hvals, hspines, henvs, hlists, hlistids]
    simp only [bind_ok]
    rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
    rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
    rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
    simp only [lift, bind_ok]
    rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
    unfold emptyHashMap std.collections.hash.map.HashMap.insert KernelModel.FiniteMap.search
    simp only [KernelModel.FiniteMap.empty, bind_ok]
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac),
      bind_ok, bind_ok]
    exact ⟨_, rfl, rfl, by simp, by simp,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let base : nbe.Store :=
    { u := initUniverses, level_eqs := emptyHashMap _ _,
      imported := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      vals := alloc.vec.Vec.new _, spines := alloc.vec.Vec.new _, spine_args := alloc.vec.Vec.new _,
      envs := alloc.vec.Vec.new _, frame_values := alloc.vec.Vec.new _, frame_ids := ii0,
      pruned_cache := pc0, exact_vars := emptyHashMap _ _, sparse_envs := emptyHashMap _ _,
      sparse_keys := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      complete_envs := emptyUnitTable,
      sparse_bytes := 0#usize, lists := alloc.vec.Vec.new _, lists_bytes := 0#usize,
      list1 := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      list2 := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      list_ids := emptyHashMap _ _, nats := alloc.vec.Vec.new _, nat_ids := emptyHashMap _ _,
      substs := alloc.vec.Vec.new _, locals := alloc.vec.Vec.new _, neus := ii1,
      heads := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      vars := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      insts := lo0,
      sorts := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      prop_val := nbe.UNUSED, extended := ii0,
      subst_ids := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      local_ids := emptyHashMap _ _, context := 0#u32, literals := emptyHashMap _ _,
      subst_levels := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      subst_lists := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      eval := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      consts := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      const_infer := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := (0#u32, 0#u32, 0#u32) },
      const_lists := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      const_subst_lists := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      const_types := emptyHashMap _ _, unfolded := emptyHashMap _ _, rules := emptyHashMap _ _,
      infer := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := (0#u32, 0#u32) },
      types := emptyHashMap _ _,
      checked := { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := 0#u32 },
      props := emptyHashMap _ _, closed := alloc.vec.Vec.new _,
      equal := Array.repeat 2#usize emptyUnitTable,
      unequal := Array.repeat 2#usize emptyUnitTable,
      incongruent := Array.repeat 2#usize emptyUnitTable,
      scopes := emptyHashMap _ _, last_scope := (alloc.vec.Vec.new U32, false, false, 0#u32),
      native := emptyHashMap _ _, signatures := emptyHashMap _ _, generation := none, verdict_known := nbe.Known.NONE }
  obtain ⟨s, hs_eq, hsu, hsvals, hsenvs, hssorts, hsimp, hsconsts, hsleq, hsprop, hsscopes, hslast, hsgen, hsvk, hsnat, hseq, hsun⟩ :=
    hinit base rfl rfl rfl rfl rfl
  refine ⟨s, ?_, ?_⟩
  · unfold Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default
    apply QuietEval.bind quietEval_initUniverses
    apply QuietEval.lift
    simp only [hashMap_default_ok, default_vec_eq, hii0, hii1, hpc0, hlo0,
      default_array_unitTable_eq,
      htU32, htV, htEnv, htUnit, htList, htPair, htTriple, bind_ok]
    exact hs_eq
  · exact ⟨hsu, hsvals, hsenvs,
      by rw [hssorts], by rw [hssorts]; exact vec_new_val _, by rw [hssorts],
      by rw [hsimp], by rw [hsimp]; exact vec_new_val _, by rw [hsimp],
      by rw [hsconsts], by rw [hsconsts]; exact vec_new_val _, by rw [hsconsts],
      hsleq, hsprop, hsscopes, hslast, Or.inl hsgen, hsvk, hsnat,
      by have h1 : s.equal.val = (Array.repeat 2#usize emptyUnitTable).val := congrArg (fun x => x.val) hseq; simp [h1, Array.repeat, emptyUnitTable],
      by have h1 : s.unequal.val = (Array.repeat 2#usize emptyUnitTable).val := congrArg (fun x => x.val) hsun; simp [h1, Array.repeat, emptyUnitTable],
      by have h1 : s.unequal.val = (Array.repeat 2#usize emptyUnitTable).val := congrArg (fun x => x.val) hsun; simp [h1, Array.repeat, emptyUnitTable],
      by have h1 : s.unequal.val = (Array.repeat 2#usize emptyUnitTable).val := congrArg (fun x => x.val) hsun; simp [h1, Array.repeat, emptyUnitTable]⟩


theorem nbe_store_live_size_ok (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    (s : nbe.Store) :
    ∃ n, nbe.Store.live_size s = Result.ok n := by
  -- Helper: any finite iterator of length k over total `fn` sums cleanly!
  have hsum6 : ∀ (a1 a2 a3 : Array (table.Table Unit) 2#usize),
      ∃ n, StdModel.sumLoop
        (StdModel.mapIterator
          (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
            (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit))
              (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit)))
            (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit)))
          (nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize
            (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault))
        ⟨⟨some ⟨some ⟨a1.to_slice, 0⟩, ⟨a2.to_slice, 0⟩⟩, ⟨a3.to_slice, 0⟩⟩, ()⟩ 0#usize = Result.ok n := by
    intro a1 a2 a3
    obtain ⟨sz, hsz⟩ := hsize (table.Slot Unit)
    have hstep : ∀ (t : table.Table Unit),
        nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize.call_mut
          (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault () t =
          Result.ok (Usize.wrapping_mul t.len sz, ()) := by
      intro t
      unfold nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize.call_mut
        nbe.Store.live_size.table table.Table.live_size
      rw [hsz, bind_ok]; simp [bind_ok]
    -- Unfold 7 steps of sumLoop (6 elements + final none) directly!
    have hlen1 : a1.to_slice.val.length = 2 := by simp [Array.to_slice]
    have hlen2 : a2.to_slice.val.length = 2 := by simp [Array.to_slice]
    have hlen3 : a3.to_slice.val.length = 2 := by simp [Array.to_slice]
    have hnext_lt : ∀ (sl : Slice (table.Table Unit)) (i : Nat) (hi : i < sl.val.length),
        core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = Result.ok (some (sl.val[i]'hi), ⟨sl, i + 1⟩) := by
      intro sl i hi; unfold core.slice.iter.IteratorSliceIter.next; simp [hi]; rfl
    have hnext_end : ∀ (sl : Slice (table.Table Unit)) (i : Nat) (hi : ¬ i < sl.val.length),
        core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = Result.ok (none, ⟨sl, i⟩) := by
      intro sl i hi; unfold core.slice.iter.IteratorSliceIter.next; simp [hi]
    have hstep_sum : ∀ {I : Type} (IT : core.iter.traits.iterator.Iterator I (table.Table Unit))
        (it it' : I) (t : table.Table Unit) (acc : Usize),
        IT.next it = Result.ok (some t, it') →
        StdModel.sumLoop (StdModel.mapIterator IT
          (nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize
            (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault)) ⟨it, ()⟩ acc =
        StdModel.sumLoop (StdModel.mapIterator IT
          (nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize
            (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault)) ⟨it', ()⟩
          (Usize.wrapping_add acc (Usize.wrapping_mul t.len sz)) := by
      intro I IT it it' t acc hn
      have hmn : StdModel.mapNext IT
          (nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize
            (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault) ⟨it, ()⟩ =
          Result.ok (some (Usize.wrapping_mul t.len sz), ⟨it', ()⟩) := by
        unfold StdModel.mapNext
        rw [hn]
        erw [Aeneas.Std.bind_ok]
        simp only [hstep]
        exact Aeneas.Std.bind_ok _ _
      rw [StdModel.sumLoop.eq_def]
      simp only [StdModel.mapIterator, hmn]
      exact Aeneas.Std.bind_ok _ _
    have hdone_sum : ∀ {I : Type} (IT : core.iter.traits.iterator.Iterator I (table.Table Unit))
        (it it' : I) (acc : Usize),
        IT.next it = Result.ok (none, it') →
        StdModel.sumLoop (StdModel.mapIterator IT
          (nbe.Store.live_size.table.Insts.CoreOpsFunctionFnMutTupleShared0TableUsize
            (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault)) ⟨it, ()⟩ acc = Result.ok acc := by
      intro I IT it it' acc hn
      rw [StdModel.sumLoop.eq_def]
      simp only [StdModel.mapIterator, StdModel.mapNext, hn]
      repeat (first | erw [Aeneas.Std.bind_ok] | rfl)
    have hc_next : ∀ (s1 : Option (core.iter.adapters.chain.Chain (core.slice.iter.Iter (table.Table Unit)) (core.slice.iter.Iter (table.Table Unit))))
        (s2 : core.slice.iter.Iter (table.Table Unit)),
        (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
          (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit))
            (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit)))
          (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit))).next ⟨s1, s2⟩ =
        StdModel.chainNext
          (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit))
            (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit)))
          (core.iter.traits.iterator.IteratorSliceIter (table.Table Unit)) ⟨s1, s2⟩ := fun _ _ => rfl
    rw [hstep_sum _ _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.chainIterator,
        core.iter.traits.iterator.IteratorSliceIter, hnext_lt a1.to_slice 0 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))]
    rw [hstep_sum _ _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.chainIterator,
        core.iter.traits.iterator.IteratorSliceIter, hnext_lt a1.to_slice 1 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))]
    rw [hstep_sum _ _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.chainIterator,
        core.iter.traits.iterator.IteratorSliceIter, hnext_end a1.to_slice 2 (by omega),
        hnext_lt a2.to_slice 0 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))]
    rw [hstep_sum _ _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.chainIterator,
        core.iter.traits.iterator.IteratorSliceIter, hnext_lt a2.to_slice 1 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))]
    rw [hstep_sum _ _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, StdModel.chainIterator,
        core.iter.traits.iterator.IteratorSliceIter, hnext_end a2.to_slice 2 (by omega),
        hnext_lt a3.to_slice 0 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))]
    rw [hstep_sum _ _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        hnext_lt a3.to_slice 1 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))]
    exact ⟨_, hdone_sum _ _ _ _ (by
      rw [hc_next]; simp only [StdModel.chainNext,
        hnext_end a3.to_slice 2 (by omega)]; repeat (first | erw [Aeneas.Std.bind_ok] | rfl))⟩
  have h1 : ∃ p, verified_interner.Interner.entry_counts level_ast.Univ.Insts.CoreHashHash
      level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash s.u.map = Result.ok p := by
    unfold verified_interner.Interner.entry_counts storage.Map.impl.len
    simp only [alloc.sync.Arc.deref, lift, bind_ok]
    split <;> (simp only [std.collections.hash.map.HashMap.len, bind_ok]; exact ⟨_, rfl⟩)
  have h2 : ∃ n, verified_arena.Arena.len s.u.levels = Result.ok n := by
    unfold verified_arena.Arena.len storage.Base.impl.len
    simp [alloc.sync.Arc.deref, lift, bind_ok]
  obtain ⟨⟨b0, b1⟩, hb⟩ := h1
  obtain ⟨al, hal⟩ := h2
  obtain ⟨nsum, hnsum⟩ := hsum6 s.equal s.unequal s.incongruent
  have hszEx : ∃ szFn : Type → Usize, ∀ T : Type, _root_.core.mem.size_of T = Result.ok (szFn T) :=
    ⟨fun T => (hsize T).choose, fun T => (hsize T).choose_spec⟩
  obtain ⟨szFn, hsz⟩ := hszEx
  unfold nbe.Store.live_size
  simp only [nbe.Store.live_size.map, nbe.Store.live_size.vec, nbe.Store.live_size.table,
    table.Table.live_size, nbe.env_index.IdIndex.live_size,
    std.collections.hash.map.HashMap.len,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.chain.default,
    core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.chain',
    core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.map,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.sum,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    Usize.Insts.CoreIterTraitsAccumSumUsize.sum,
    hb, hal, hsz, lift, bind_ok]
  erw [hnsum]
  simp only [bind_ok]
  exact ⟨_, rfl⟩

/-! ### Concrete `nbe.Engine` Sort checking -/

theorem tableHome1024_0 : tableHome1024 0#u64 = 0#usize :=
  cast_u64_to_usize_eq (by
    have h1 : ((core.num.U64.wrapping_mul 0#u64 11400714819323198485#u64).wrapping_shr 54#u32).val = 0 := by decide
    have h2 : (0#usize).val = 0 := by scalar_tac
    omega)

theorem tableHome1024_1 : tableHome1024 1#u64 = 632#usize :=
  cast_u64_to_usize_eq (by
    have h1 : ((core.num.U64.wrapping_mul 1#u64 11400714819323198485#u64).wrapping_shr 54#u32).val = 632 := by decide
    have h2 : (632#usize).val = 632 := by scalar_tac
    omega)

theorem tableHome1024_2 : tableHome1024 2#u64 = 241#usize :=
  cast_u64_to_usize_eq (by
    have h1 : ((core.num.U64.wrapping_mul 2#u64 11400714819323198485#u64).wrapping_shr 54#u32).val = 241 := by decide
    have h2 : (241#usize).val = 241 := by scalar_tac
    omega)

theorem tableWordsVal_ne_empty_of_lt {key : U64} (h : key.val < 2 ^ 32) :
    tableWordsVal key ≠ table.EMPTY := by
  intro heq
  have h1 := congrArg (fun a => (a.val[1]'(by simp)).val) heq
  have hhi : (UScalar.cast UScalarTy.U32 (UScalar.wrapping_shr_IScalar key 32#i32)).val = 0 := by
    have hshr : (UScalar.wrapping_shr_IScalar key 32#i32).val = 0 := by
      have : key.bv.ushiftRight 32 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight]
        have hk : key.bv.toNat = key.val := rfl
        omega
      change (key.bv.ushiftRight 32).toNat = 0
      rw [this]; rfl
    have hc : (UScalar.cast UScalarTy.U32 (UScalar.wrapping_shr_IScalar key 32#i32)).val =
        (UScalar.wrapping_shr_IScalar key 32#i32).val % 2 ^ 32 := by
      change (BitVec.setWidth 32 (UScalar.wrapping_shr_IScalar key 32#i32).bv).toNat = _
      rw [BitVec.toNat_setWidth]; rfl
    omega
  have hmax : (table.EMPTY.val[1]'(by simp)).val = 4294967295 := by
    unfold table.EMPTY; decide
  simp only [tableWordsVal, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] at h1
  omega

private theorem nbe_view_val_eq (vw : nbe.View) (v : nbe.V) (slot : nbe.Slot)
    (hlen : v.val < vw.s.vals.val.length)
    (hat : vw.s.vals.val[v.val]'hlen = slot) :
    nbe.View.val vw v = Result.ok slot.val := by
  unfold nbe.View.val
  have hcast : (UScalar.cast UScalarTy.Usize v).val = v.val := by scalar_tac
  simp only [lift, bind_ok]
  rw [vec_index_ok vw.s.vals (UScalar.cast UScalarTy.Usize v) (by rw [hcast]; exact hlen), bind_ok]
  simp only [hcast, hat]

theorem nbe_id_eq (len : Usize) (hlen : len.val < 4294967294) :
    nbe.id len = Result.ok (U32.ofNatCore len.val (by scalar_tac)) := by
  unfold nbe.id nbe.STUCK
  have htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from len =
      Result.ok (core.result.Result.Ok (U32.ofNatCore len.val (by scalar_tac))) := by
    have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec len
    cases hc : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from len with
    | ret r =>
      change _ = Result.ok r at hc; rw [hc] at hsp
      have ⟨h1, _⟩ := (WP.spec_ok r).mp hsp
      obtain ⟨x, rfl, hxv⟩ := h1 (by scalar_tac)
      congr 2; apply uscalar_eq_of_val; simp [U32.ofNatCore_val_eq, hxv]
    | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
  have hstuck : (core.num.U32.MAX - 1#u32 : Result U32) = Result.ok 4294967294#u32 := by
    have hsp := UScalar.sub_spec (x := core.num.U32.MAX) (y := 1#u32) (by decide)
    cases hc : (core.num.U32.MAX - 1#u32 : Result U32) with
    | ret z =>
      change _ = Result.ok z at hc; rw [hc] at hsp
      have hz := (WP.spec_ok z).mp hsp
      congr 1; apply uscalar_eq_of_val
      have hm : core.num.U32.MAX.val = 4294967295 := by decide
      have h1 : (1#u32).val = 1 := by decide
      have h4 : (4294967294#u32).val = 4294967294 := by decide
      omega
    | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
  have hltStuck : U32.ofNatCore len.val (by scalar_tac) < 4294967294#u32 := by
    change (U32.ofNatCore len.val (by scalar_tac)).val < (4294967294#u32).val
    have h4 : (4294967294#u32).val = 4294967294 := by decide
    simp [U32.ofNatCore_val_eq]; omega
  rw [htry, bind_ok]
  dsimp only
  rw [hstuck, bind_ok]
  simp only [massert, hltStuck, ↓reduceIte, bind_ok]

theorem nbe_engine_push_ok (en : nbe.Engine) (val : nbe.Val)
    (hlen : en.s.vals.val.length < 4294967294) :
    ∃ (vals' : alloc.vec.Vec nbe.Slot),
      vals'.val = en.s.vals.val ++ List.cons ({ val := val, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot) List.nil ∧
      nbe.Engine.push en val = Result.ok (U32.ofNatCore en.s.vals.val.length (by scalar_tac),
        { en with s := { en.s with vals := vals' } }) := by
  have hpush : alloc.vec.Vec.push en.s.vals ({ val := val, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot) =
      Result.ok (alloc.vec.Vec.from (en.s.vals.val.concat ({ val := val, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot))
        (by simp; scalar_tac)) :=
    vec_push_eq en.s.vals _ (by scalar_tac)
  refine ⟨alloc.vec.Vec.from (en.s.vals.val.concat ({ val := val, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot)) (by simp; scalar_tac),
    by rw [vec_from_val]; exact List.concat_eq_append, ?_⟩
  unfold nbe.Engine.push nbe.Slot.new
  have hlenEq : (alloc.vec.Vec.len en.s.vals).val = en.s.vals.val.length := by
    simp [alloc.vec.Vec.len]
  have hid := nbe_id_eq (alloc.vec.Vec.len en.s.vals) (by omega)
  have huEq : U32.ofNatCore (alloc.vec.Vec.len en.s.vals).val (by scalar_tac) =
      U32.ofNatCore en.s.vals.val.length (by scalar_tac) := by
    apply uscalar_eq_of_val; simp [U32.ofNatCore_val_eq, hlenEq]
  rw [huEq] at hid
  dsimp only
  rw [hid, bind_ok, bind_ok, hpush, bind_ok]

theorem nbe_engine_sort_hit (en : nbe.Engine) (l : U32) (v : nbe.V)
    (hget : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.sorts (core.convert.num.FromU64U32.from l) = Result.ok (some v)) :
    nbe.Engine.sort en l = Result.ok (v, en) := by
  simp only [nbe.Engine.sort, lift, nbe.region.Engine.lookup_sort, hget, bind_ok]

theorem nbe_engine_sort_miss (en : nbe.Engine) (l : U32) (t' : table.Table nbe.V)
    (hregion : en.region = none)
    (hlen : en.s.vals.val.length < 4294967294)
    (hget : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.sorts (core.convert.num.FromU64U32.from l) = Result.ok none)
    (hins : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.sorts (core.convert.num.FromU64U32.from l) (U32.ofNatCore en.s.vals.val.length (by scalar_tac)) = Result.ok t') :
    ∃ vals' : alloc.vec.Vec nbe.Slot,
      vals'.val = en.s.vals.val ++ List.cons ({ val := nbe.Val.Sort l, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot) List.nil ∧
      nbe.Engine.sort en l = Result.ok (U32.ofNatCore en.s.vals.val.length (by scalar_tac),
        { en with s := { en.s with vals := vals', sorts := t' } }) := by
  obtain ⟨vals', hval, hpush⟩ := nbe_engine_push_ok en (nbe.Val.Sort l) hlen
  refine ⟨vals', hval, ?_⟩
  simp only [nbe.Engine.sort, lift, nbe.region.Engine.lookup_sort, hget, hregion, bind_ok, hpush,
    nbe.region.Engine.insert_sort, core.option.Option.as_mut, uncurry, hins]

theorem quietEval_engine_whnf_sort {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (v : nbe.V) (l : U32)
    (hlen : v.val < en.s.vals.val.length)
    (hat : en.s.vals.val[v.val]'hlen = { val := nbe.Val.Sort l, whnf_or_domain := nbe.NONE, red := nbe.NONE }) :
    QuietEval tls (Body.Kernel.nbe.Engine.whnf en v) (core.result.Result.Ok v, en) := by
  rw [Body.Kernel.nbe.Engine.whnf.eq_body]
  apply QuietEval.ofMutual
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.whnf.member (en, v)) _
  unfold Body.Kernel.nbe.Engine.whnf.member
  let vw : nbe.View := { t := en.t, s := en.s, packed := en.packed, extra := en.extra, decl_meta := en.decl_meta, env := en.env, known := en.known }
  apply MQuietEval.bind (MQuietEval.lift (v := vw) rfl)
  apply MQuietEval.bind (MQuietEval.lift (v := nbe.Val.Sort l) (nbe_view_val_eq vw v _ hlen hat))
  apply MQuietEval.bind (MQuietEval.lift (v := false) rfl)
  exact MQuietEval.lift (by simp)

private theorem scoped_whnf_members_sort_level :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.sort_level.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.sort_level.index x =
      Body.Kernel.nbe.Engine.sort_level.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.sort_level.index

private theorem scoped_whnf_members_conv_types :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.conv_types.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_types.index x =
      Body.Kernel.nbe.Engine.conv_types.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_types.index

private theorem scoped_whnf_members_infer :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.infer.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.infer.index x =
      Body.Kernel.nbe.Engine.infer.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.infer.index

private theorem scoped_whnf_members_conv :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.conv.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv.index x =
      Body.Kernel.nbe.Engine.conv.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv.index

private theorem scoped_whnf_members_conv_inner :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.conv_inner.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_inner.index x =
      Body.Kernel.nbe.Engine.conv_inner.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_inner.index

private theorem scoped_whnf_members_conv_inner_loop0 :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.conv_inner_loop0.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_inner_loop0.index x =
      Body.Kernel.nbe.Engine.conv_inner_loop0.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_inner_loop0.index

private theorem scoped_whnf_members_conv_closure :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index x =
      Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index

private theorem scoped_whnf_members_conv_step :
    ∀ x : Body.Kernel.nbe.reduction.Engine.scoped_whnf.In Body.Kernel.nbe.Engine.conv_step.index,
    Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_step.index x =
      Body.Kernel.nbe.Engine.conv_step.member x := by
  fin_cases_member Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Body.Kernel.nbe.Engine.conv_step.index

theorem quietEval_engine_sort_level_sort {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (v : nbe.V) (l : U32)
    (hlen : v.val < en.s.vals.val.length)
    (hat : en.s.vals.val[v.val]'hlen = { val := nbe.Val.Sort l, whnf_or_domain := nbe.NONE, red := nbe.NONE }) :
    QuietEval tls (Body.Kernel.nbe.Engine.sort_level en v) (core.result.Result.Ok l, en) := by
  rw [Body.Kernel.nbe.Engine.sort_level.eq_body]
  apply QuietEval.ofMutual_eq (scoped_whnf_members_sort_level _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.sort_level.member (en, v)) _
  unfold Body.Kernel.nbe.Engine.sort_level.member
  apply MQuietEval.bind (MQuietEval.call (quietEval_engine_whnf_sort en v l hlen hat))
  exact MQuietEval.lift (by
    change (do
      let v1 ← nbe.Engine.view en
      let v2 ← nbe.View.val v1 v
      match v2 with
      | nbe.Val.Sort l => Result.ok (core.result.Result.Ok l, en)
      | _ => _) = Result.ok (core.result.Result.Ok l, en)
    unfold nbe.Engine.view
    simp only [bind_ok]
    rw [nbe_view_val_eq _ v _ hlen hat, bind_ok])

theorem quietEval_engine_subst_level_root {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (l : U32)
    (henv : en.s.envs.val[0]? = some (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64)) :
    QuietEval tls (Body.Kernel.nbe.Engine.subst_level en nbe.ROOT l) (l, en) := by
  rw [Body.Kernel.nbe.Engine.subst_level.eq_body]
  have hlt : 0 < en.s.envs.val.length := by
    cases h0 : en.s.envs.val with
    | nil => simp [h0] at henv
    | cons _ _ => simp
  have hat : en.s.envs.val[0]'hlt = nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64 := by
    rw [List.getElem?_eq_getElem hlt] at henv; exact Option.some.inj henv
  have hcast : UScalar.cast UScalarTy.Usize nbe.ROOT = 0#usize := by
    unfold nbe.ROOT; exact cast_u32_to_usize_eq (by scalar_tac)
  apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by simp only [lift, hcast]))
  apply QuietEval.bind (QuietEval.lift (v := nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64) (by
    rw [vec_index_ok en.s.envs 0#usize hlt]
    have h0 : (0#usize).val = 0 := by scalar_tac
    simp only [h0, hat]))
  exact QuietEval.of_eq (dite_eq_left rfl) (QuietEval.lift rfl)

theorem quietEval_engine_conv_types_eq {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (x : nbe.V) :
    QuietEval tls (Body.Kernel.nbe.Engine.conv_types en x x) (core.result.Result.Ok true, en) := by
  rw [Body.Kernel.nbe.Engine.conv_types.eq_body]
  apply QuietEval.ofMutual_eq (scoped_whnf_members_conv_types _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.conv_types.member (en, x, x)) _
  unfold Body.Kernel.nbe.Engine.conv_types.member
  apply MQuietEval.bind (MQuietEval.lift (v := true) (by
    unfold nbe.V.Insts.CoreCmpPartialEqV.eq; simp))
  exact MQuietEval.lift rfl

theorem quietEval_view_packed_hit {p : Nat} {tls : ThreadLocal p}
    (v : nbe.View) (e : U32) (pn : scope_backend.PackedNode)
    (hlen : e.val < v.packed.val.length)
    (hat : v.packed.val[e.val]'hlen = pn) :
    QuietEval tls (Body.Kernel.nbe.View.impl.packed v e) pn := by
  rw [Body.Kernel.nbe.View.impl.packed.eq_body]
  have hcast : (UScalar.cast UScalarTy.Usize e).val = e.val := by scalar_tac
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      v.packed (UScalar.cast UScalarTy.Usize e) = Result.ok (some pn) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    dsimp only
    unfold core.slice.index.Usize.get
    have hlt : (UScalar.cast UScalarTy.Usize e).val < v.packed.val.length := by rw [hcast]; exact hlen
    have hget? : v.packed[(UScalar.cast UScalarTy.Usize e)]? = some pn := by
      change v.packed.val[(UScalar.cast UScalarTy.Usize e).val]? = some pn
      rw [List.getElem?_eq_getElem hlt]; simp only [hcast, hat]
    rw [hget?]
  apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize e) rfl)
  apply QuietEval.bind (QuietEval.lift (v := some pn) hget)
  exact QuietEval.lift rfl

theorem quietEval_engine_new {cfg : limits.Config} {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms) (frozen : term.Frozen) (env1 : env.Environment)
    (s : nbe.Store) (hs : StoreInitFields s)
    (packedSlice : Slice scope_backend.PackedNode)
    (extraSlice : Slice (Array U32 2#usize))
    (hpack : storage.Base.contiguous (alloc.sync.Arc.deref frozen.packed) = Result.ok packedSlice)
    (hextra : storage.Base.contiguous (alloc.sync.Arc.deref frozen.extra) = Result.ok extraSlice)
    (hcc : ∃ dm, env.Environment.impl.checking_cache env1 = Result.ok dm) :
    ∃ en : nbe.Engine,
      QuietEval tls
        (Body.Kernel.nbe.Engine.new cfg t (some frozen) env1 initContext s (alloc.vec.Vec.new U32) false false)
        en ∧
      en.t = t ∧ en.env = env1 ∧ en.context = initContext ∧
      en.packed = packedSlice ∧ en.extra = extraSlice ∧
      en.params = alloc.vec.Vec.new U32 ∧ en.unsafe_ = false ∧
      en.d = 0#u32 ∧ en.depth = 0#u32 ∧ en.depth_limit = nbe.DEPTH_LIMIT ∧
      en.region = none ∧ en.eager = false ∧ en.wanted = none ∧ en.probe = none ∧ en.aborted = false ∧
      en.failure = none ∧ en.s.u = initUniverses ∧
      en.s.vals = s.vals ∧ en.s.envs = s.envs ∧
      en.s.sorts = s.sorts ∧ en.s.imported = s.imported ∧ en.s.consts = s.consts ∧
      en.s.level_eqs = s.level_eqs ∧ en.s.prop_val = nbe.UNUSED ∧
      en.s.equal = s.equal ∧ en.s.unequal = s.unequal := by
  rcases hs with ⟨hsu, hsvals, hsenvs, hsorts, hss, hsl, himp, hims, himl, hcon, hcs, hcl,
    hle, hprop, hscopes, hlast, hgen, hvk, hnat, heq0, hun0, huns0, hunl0⟩
  obtain ⟨dm, hdm⟩ := hcc
  have hlen0 : std.collections.hash.map.HashMap.len s.scopes = Result.ok 0#usize := by
    rw [hscopes]; rfl
  have hid0 : nbe.id 0#usize = Result.ok 0#u32 := by
    have h := nbe_id_eq 0#usize (by scalar_tac)
    have h0 : U32.ofNatCore (0#usize).val (by scalar_tac) = 0#u32 := by
      apply uscalar_eq_of_val; scalar_tac
    rw [h0] at h; exact h
  have hclv : alloc.vec.CloneVec.clone core.clone.CloneU32 (alloc.vec.Vec.new U32) =
      Result.ok (alloc.vec.Vec.new U32) := by
    unfold alloc.vec.CloneVec.clone
    have hsp := Slice.clone_spec (clone := core.clone.CloneU32.clone)
      (s := (alloc.vec.Vec.new U32).slice) (fun _ _ => rfl)
    cases hc : Slice.clone core.clone.CloneU32.clone (alloc.vec.Vec.new U32).slice with
    | ret s' =>
      change _ = Result.ok s' at hc; rw [hc] at hsp
      have hs' := (WP.spec_ok s').mp hsp; subst hs'
      simp
    | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
  have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU32
      (alloc.vec.Vec.new U32) (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)) =
      Result.ok (alloc.vec.Vec.new U32) := by
    unfold alloc.vec.Vec.extend_from_slice
    have hle : (alloc.vec.Vec.new U32).length + (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)).length ≤ Usize.max := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.length, Slice.length]
    rw [dite_eq_left hle]
    have hsp := List.clone_spec (clone := core.clone.CloneU32.clone)
      (l := (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)).val) (fun _ _ => rfl)
    cases hc : List.clone core.clone.CloneU32.clone (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)).val with
    | ret s' =>
      change _ = Result.ok s' at hc; rw [hc] at hsp
      have hs' := (WP.spec_ok s').mp hsp
      change (pure s' >>= _) = _; rw [pure_bind]; congr 1; apply alloc.vec.Vec.ext; simp [hs'.1, alloc.vec.Vec.deref]
    | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
  have h1 : U32.wrapping_add 0#u32 1#u32 = 1#u32 := by decide
  have hclr : alloc.vec.Vec.clear alloc.alloc.Global (alloc.vec.Vec.new U32) =
      Result.ok (alloc.vec.Vec.new U32) := rfl
  obtain ⟨hm, hhm⟩ : ∃ hm,
      (do
        let (e, entry_back) ←
          std.collections.hash.map.HashMap.entry (TupleVUT.Insts.CoreCmpEq
            (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU32)
            Bool.Insts.CoreCmpEq Bool.Insts.CoreCmpEq)
            (TupleTBC.Insts.CoreHashHash (alloc.vec.Vec.Insts.CoreHashHash
            alloc.alloc.Global U32.Insts.CoreHashHash) Bool.Insts.CoreHashHash
            Bool.Insts.CoreHashHash)
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            s.scopes (alloc.vec.Vec.new U32, false, false)
        let (scope2, or_insert_back) ← std.collections.hash.map.Entry.or_insert e 1#u32
        let v2 ← alloc.vec.Vec.clear alloc.alloc.Global (alloc.vec.Vec.new U32)
        let s3 := alloc.vec.Vec.deref (alloc.vec.Vec.new U32)
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s3
        let e1 := or_insert_back scope2
        let hm := entry_back e1
        Result.ok (some frozen, env1, initContext,
          { s with scopes := hm, last_scope := (v3, false, false, scope2) }, scope2)) =
      Result.ok (some frozen, env1, initContext,
        { s with scopes := hm, last_scope := (alloc.vec.Vec.new U32, false, false, 1#u32) }, 1#u32) := by
    rw [hscopes]
    unfold std.collections.hash.map.HashMap.entry KernelModel.FiniteMap.search
    have hle1 : ([] : List ((alloc.vec.Vec U32 × Bool × Bool) × U32)).length + 1 ≤ Usize.max := by
      simp; scalar_tac
    simp only [emptyHashMap, KernelModel.FiniteMap.empty, hle1, ↓reduceDIte, bind_ok,
      std.collections.hash.map.Entry.or_insert, hclr, hext]
    exact ⟨_, Aeneas.Std.bind_ok _ _⟩
  let s2 : nbe.Store := { s with scopes := hm, last_scope := (alloc.vec.Vec.new U32, false, false, 1#u32) }
  have hkeep : nbe.Store.keep_verdicts_for s2 initContext.known = Result.ok s2 := by
    unfold nbe.Store.keep_verdicts_for
    have hneq : core.cmp.PartialEq.ne.trait_default nbe.Known.Insts.CoreCmpPartialEqKnown
        s2.verdict_known initContext.known = Result.ok false := by
      have hvk2 : s2.verdict_known = nbe.Known.NONE := hvk
      have hk : initContext.known = nbe.Known.NONE := rfl
      rw [hvk2, hk]
      have heq : nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE nbe.Known.NONE = Result.ok true := by
        unfold nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok, ↓reduceIte]
      have hsp := core.cmp.PartialEq.ne.trait_default.spec
        (PartialEqInst := nbe.Known.Insts.CoreCmpPartialEqKnown)
        nbe.Known.NONE nbe.Known.NONE (by have h0 : Result.ok true ⦃ b => b = true ↔ nbe.Known.NONE = nbe.Known.NONE ⦄ := (WP.spec_ok true).mpr (by simp); rw [← heq] at h0; exact h0)
      cases hc : core.cmp.PartialEq.ne.trait_default nbe.Known.Insts.CoreCmpPartialEqKnown
          nbe.Known.NONE nbe.Known.NONE with
      | ret b =>
        change _ = Result.ok b at hc; rw [hc] at hsp
        have hb := (WP.spec_ok b).mp hsp
        cases b with
        | false => rfl
        | true => exact absurd rfl (hb.mp rfl)
      | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
      | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
    rw [hneq, bind_ok]; exact ite_eq_right (by decide)
  obtain ⟨s9, hs9⟩ : ∃ s9 : Slice env.DeclMeta,
      (do
        let o ← env.Environment.impl.checking_cache env1
        let o1 ←
          core.option.Option.and_then
            nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta
            o ()
        let s8 ← lift (Array.to_slice (Std.Array.empty env.DeclMeta))
        lift (core.option.Option.unwrap_or o1 s8)) = Result.ok s9 := by
    rw [hdm, bind_ok]
    cases dm with
    | none => exact ⟨(Array.to_slice (Std.Array.empty env.DeclMeta)), by simp [core.option.Option.and_then, core.option.Option.unwrap_or, lift, bind_ok]⟩
    | some cc =>
      unfold core.option.Option.and_then
        nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta
        nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta.call_once
      simp only [lift, bind_ok]
      cases hcc2 : cc.decl_meta with
      | none => exact ⟨(Array.to_slice (Std.Array.empty env.DeclMeta)), by simp [core.option.Option.as_deref, core.option.Option.unwrap_or, bind_ok]⟩
      | some v => exact ⟨v.deref, by simp [core.option.Option.as_deref, core.option.Option.unwrap_or, bind_ok]⟩
  let t0 : table.Table nbe.V :=
    { slots := alloc.vec.Vec.new (table.Slot nbe.V), len := 0#usize, limit := 0#usize,
      shift := 64#u32, filler := 0#u32 }
  have htV : table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy
      nbe.V.Insts.CoreDefaultDefault = Result.ok t0 :=
    default_table_eq _ _ (v := 0#u32) rfl
  let a : nbe.reduction.Admission :=
    { head := none, observe_at := core.num.Usize.saturating_add (alloc.vec.Vec.len s2.vals)
        (Usize.wrapping_mul 128#usize 1024#usize) }
  let b_unlim : limits.Budget := { left := core.num.U64.MAX, cancel := { flag := { cell := 1, init := false } }, reached := none }
  let en : nbe.Engine :=
    { t := t, packed := packedSlice, extra := extraSlice, decl_meta := s9,
      env := env1, context := initContext, s := s2,
      params := alloc.vec.Vec.new U32,
      locals := alloc.vec.Vec.new (U32 × Option U32),
      local_binders := alloc.vec.Vec.new (U32 × U32),
      local_infer := t0, local_eval := t0,
      local_values := alloc.vec.Vec.new (Option nbe.V),
      scope := 1#u32, unsafe_ := false, known := initContext.known, config := cfg,
      string_expansion_supported := none,
      eager := false, native := nbe.Native.Recorded, wanted := none,
      d := 0#u32, depth := 0#u32, depth_limit := nbe.DEPTH_LIMIT,
      budget := b_unlim,
      admission := a, in_whnf := false, first_trial_env := nbe.NONE,
      trial_evals := alloc.vec.Vec.new nbe.reduction.Evaluation,
      region_at := core.num.Usize.MAX, region := none,
      dropped_whnf_fps := emptyHashMap U64 Unit, region_subst_keys := emptyHashMap U32 U64,
      closures := emptyHashMap (Bool × U32 × nbe.EnvId × U32) nbe.V,
      probe := none, aborted := false, failure := none }
  have hok_inj : ∀ {α : Type} {x y : α}, Result.ok x = Result.ok y → x = y := fun {α} {x} {y} h => by
    have h1 : Result.ok x ⦃ z => z = x ⦄ := (WP.spec_ok x).mpr rfl
    rw [h] at h1; exact ((WP.spec_ok y).mp h1).symm
  have hnever : limits.NEVER = Result.ok { cell := 1, init := false } := rfl
  have hadm : nbe.reduction.Admission.new (alloc.vec.Vec.len s2.vals) = Result.ok a := by
    unfold nbe.reduction.Admission.new; simp [lift, bind_ok, a]
  have hunlim : limits.Budget.unlimited = Result.ok b_unlim := by
    unfold limits.Budget.unlimited limits.CancelToken.never
    rw [hnever, bind_ok, bind_ok]
  refine ⟨en, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, hsu, rfl, rfl, rfl, rfl, rfl, rfl, hprop, rfl, rfl⟩
  rw [Body.Kernel.nbe.Engine.new.eq_body]
  apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) (by
    rw [hlast]; exact ite_eq_right (by decide)))
  apply QuietEval.bind (QuietEval.lift (v := (some frozen, env1, initContext, s2, 1#u32)) (by
    rw [hlast]; dsimp only
    rw [hlen0, bind_ok, hid0, bind_ok]
    simp only [lift, h1, bind_ok]
    rw [hclv, bind_ok]
    exact hhm))
  apply QuietEval.bind (a := initContext.known)
  · rw [Body.Kernel.nbe.Known.new.eq_body, Body.Kernel.synthetic.known.eq_body]
    dsimp only [initContext]; exact QuietEval.of_eq (dite_eq_right (show ¬ (false = true) by decide)) (QuietEval.lift rfl)
  · exact QuietEval.lift (by
      dsimp only
      rw [hkeep, bind_ok]
      have hmo1 : core.option.Option.map_or
          nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode
          (some frozen) (Array.to_slice (Std.Array.empty scope_backend.PackedNode)) () =
          Result.ok packedSlice := by
        unfold core.option.Option.map_or
          nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode
          nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode.call_once
          term.Frozen.impl.packed
        simp only [bind_ok]; exact hpack
      have hmo2 : core.option.Option.map_or
          nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322
          (some frozen) (Array.to_slice (Std.Array.empty (Array U32 2#usize))) () =
          Result.ok extraSlice := by
        unfold core.option.Option.map_or
          nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322
          nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322.call_once
          term.Frozen.impl.extra
        simp only [bind_ok]; exact hextra
      simp only [lift, bind_ok]
      rw [hmo1, bind_ok, hmo2, bind_ok]
      rw [hdm, bind_ok] at hs9 ⊢
      cases dm with
      | none =>
        simp only [core.option.Option.and_then, lift, bind_ok, core.option.Option.unwrap_or] at hs9 ⊢
        have hs9' := hok_inj hs9; rw [hs9']
        rw [hadm, bind_ok, htV, bind_ok, bind_ok, hunlim, bind_ok, hashMap_default_ok, bind_ok, hashMap_default_ok, bind_ok, hashMap_default_ok, bind_ok]
      | some cc =>
        simp only [core.option.Option.and_then,
          nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta.call_once,
          lift, bind_ok] at hs9 ⊢
        cases hcc2 : cc.decl_meta with
        | none =>
          simp only [hcc2, core.option.Option.as_deref, bind_ok, core.option.Option.unwrap_or] at hs9 ⊢
          have hs9' := hok_inj hs9; rw [hs9']
          rw [hadm, bind_ok, htV, bind_ok, bind_ok, hunlim, bind_ok, hashMap_default_ok, bind_ok, hashMap_default_ok, bind_ok, hashMap_default_ok, bind_ok]
        | some v =>
          simp only [hcc2, core.option.Option.as_deref, bind_ok, core.option.Option.unwrap_or] at hs9 ⊢
          have hs9' := hok_inj hs9; rw [hs9']
          rw [hadm, bind_ok, htV, bind_ok, bind_ok, hunlim, bind_ok, hashMap_default_ok, bind_ok, hashMap_default_ok, bind_ok, hashMap_default_ok, bind_ok])

/-! ### Concrete `Universes` and good-path `check_declaration` -/

def univArena3 : verified_arena.Arena level_ast.Univ :=
  { base := emptyBase level_ast.Univ,
    tail := alloc.vec.Vec.from
      (List.cons .Zero (List.cons (.Succ 0#u32) (List.cons (.Succ 1#u32) List.nil)))
      (by simp; scalar_tac),
    «private» := false, leases := 0#usize }

def tripleHashMap {K V : Type} (k1 : K) (v1 : V) (k2 : K) (v2 : V) (k3 : K) (v3 : V) :
    std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global :=
  putHashMap (pairHashMap k1 v1 k2 v2) k3 v3 (by
    have h1 : ((pairHashMap k1 v1 k2 v2).contents.erase k3).entries.length ≤
        (pairHashMap k1 v1 k2 v2).contents.entries.length := by
      simp only [KernelModel.FiniteMap.erase]; exact List.length_filter_le _ _
    have h2 : (pairHashMap k1 v1 k2 v2).contents.entries.length ≤ 2 := by
      simp only [pairHashMap, putHashMap, KernelModel.FiniteMap.put, List.length_cons]
      have h3 : ((singletonHashMap k1 v1).contents.erase k2).entries.length ≤
          (singletonHashMap k1 v1).contents.entries.length := by
        simp only [KernelModel.FiniteMap.erase]; exact List.length_filter_le _ _
      have h4 : (singletonHashMap k1 v1).contents.entries.length = 1 := by
        simp [singletonHashMap, putHashMap, emptyHashMap, KernelModel.FiniteMap.put,
          KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase]
      omega
    simp only [KernelModel.FiniteMap.put, List.length_cons]
    have : 3 ≤ Usize.max := by scalar_tac
    omega)

def tripleMap {K V : Type} (k1 : K) (v1 : V) (k2 : K) (v2 : V) (k3 : K) (v3 : V) : storage.Map K V :=
  { flat := none, «local» := tripleHashMap k1 v1 k2 v2 k3 v3, removed := emptyHashSet K, len := 0#usize, undo := none }

def univInterner3 : verified_interner.Interner level_ast.Univ U32 :=
  { base := tripleMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32 (.Succ 1#u32) 2#u32,
    tail := emptyHashMap level_ast.Univ U32, «private» := false, leases := 0#usize }

def universes3 : term.Universes :=
  { levels := univArena3, map := univInterner3 }

private theorem quietEval_arena_try_get_emptyBase_tail_L000_12 {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena level_ast.Univ) (i : Usize) (u : level_ast.Univ)
    (hbase : ar.base = emptyBase level_ast.Univ)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.tail) i = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0 ar i)
      (some u) := by
  unfold Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
    Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := emptyBase level_ast.Univ) (by rw [hbase]; rfl))
  apply QuietEval.bind (QuietEval.lift (v := none) (by
    unfold emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref]))
  apply QuietEval.bind (QuietEval.lift (v := i) (by
    unfold emptyBase core.num.Usize.wrapping_sub
    exact congrArg Result.ok (by simp [UScalar.wrapping_sub])))
  apply QuietEval.bind (QuietEval.lift (v := some u) hget)
  exact QuietEval.lift rfl

theorem quietEval_universes_level_hit_0 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Universes.level initUniverses .Zero) (0#u32, initUniverses) := by
  unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (some 0#u32, initUnivArena, initUnivInterner))
  · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
      unfold initUniverses initUnivArena verified_arena.Arena.len storage.Base.impl.len emptyBase
      simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
      exact congrArg Result.ok (usize_wrapping_add_eq (by
        simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp))))
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      unfold verified_level_store.fits; simp))
    rw [dite_eq_left rfl]
    apply QuietEval.bind (a := some 0#u32)
    · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        simp [initUniverses, initUnivInterner, emptyHashMap, std.collections.hash.map.HashMap.get,
          KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
      apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) rfl)
      unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := some 0#u32) (by
        unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
          KernelModel.FiniteMap.search
        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
          List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
        have heq : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero level_ast.Univ.Zero = Result.ok true := by
          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
        simp only [heq, bind_ok, ↓reduceIte]; rfl))
      exact QuietEval.lift rfl
    · apply QuietEval.bind (a := Sum.inr (some 0#u32, initUnivArena, initUnivInterner))
      · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
          simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
        apply QuietEval.bind (quietEval_arena_try_get_emptyBase_tail_L000_12 initUnivArena 0#usize .Zero rfl (by
          unfold initUnivArena core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift (by unfold verified_level_store.same; simp [initUniverses, bind_ok])
      · exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect, initUniverses])

theorem quietEval_universes_level_0_to_1 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Universes.level initUniverses (.Succ 0#u32)) (1#u32, universes2) := by
  unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (some 1#u32, univArena2, univInterner2))
  · apply QuietEval.bind (a := 1#usize)
    · exact QuietEval.lift (by
        unfold initUniverses initUnivArena verified_arena.Arena.len storage.Base.impl.len emptyBase
        simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
        exact congrArg Result.ok (usize_wrapping_add_eq (by
          simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp)))
    · apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_level_store.fits
        simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
        have hlt : 0#usize < 1#usize := by scalar_tac
        rw [decide_eq_true hlt]))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := none)
      · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          simp [initUniverses, initUnivInterner, emptyHashMap, std.collections.hash.map.HashMap.get,
            KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
        apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) rfl)
        unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
            KernelModel.FiniteMap.search
          simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
            List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
          have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by
            unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
          simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte, KernelModel.FiniteMap.search]; rfl))
        dsimp only
        rw [dite_eq_left_of_eq_true (by simp [singletonMap, core.option.Option.is_none])]
        exact QuietEval.lift rfl
      · dsimp only
        apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
        dsimp only
        have hne : ¬ (1#usize = core.num.Usize.MAX) := by
          intro heq; simp only [core.num.Usize.MAX] at heq; scalar_tac
        have hgt : ¬ (1#usize > UScalar.cast UScalarTy.Usize core.num.U32.MAX) := by
          simp only [GT.gt, not_lt]
          have hc : UScalar.cast UScalarTy.Usize core.num.U32.MAX = Usize.ofNatCore U32.max (by scalar_tac) :=
            cast_u32_to_usize_eq (by simp [core.num.U32.MAX, Usize.ofNatCore_val_eq, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits])
          rw [hc]; scalar_tac
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize core.num.U32.MAX) rfl)
        rw [dite_eq_right_of_eq_false (eq_false hgt)]
        apply QuietEval.bind (QuietEval.lift (v := 1#u32) (by
          simp only [lift]; exact congrArg Result.ok (cast_usize_to_u32_eq rfl)))
        apply QuietEval.bind (QuietEval.lift (v := univArena2) (by
          unfold verified_arena.Arena.push initUniverses initUnivArena univArena2
          rw [vec_push_eq (h := by rw [vec_from_val]; simp; scalar_tac), bind_ok]
          simp))
        apply QuietEval.bind
        · unfold Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Generated.Bodies.L000_10
          split
          · rename_i hp; simp [initUniverses, initUnivInterner] at hp
          · apply QuietEval.bind (QuietEval.lift (v := true) (by
              simp [initUniverses, initUnivInterner, emptyHashMap,
                std.collections.hash.map.HashMap.is_empty, KernelModel.FiniteMap.empty]))
            split
            · split
              · rename_i hl; simp [initUniverses, initUnivInterner, GT.gt] at hl
              · exact by
                  apply QuietEval.bind (by
                    unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Generated.Bodies.L000_10
                    exact QuietEval.arcExclusiveMut .levelInterner (singletonMap level_ast.Univ.Zero 0#u32) _)
                  apply QuietEval.bind
                  · unfold Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Generated.Bodies.L000_10
                    apply QuietEval.bind (QuietEval.lift (v := Sum.inr (pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32)) (by
                      unfold singletonMap pairMap pairHashMap putHashMap std.collections.hash.map.HashMap.insert
                      simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
                      have hsearch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
                          level_ast.Univ.Insts.CoreCmpEq (.Succ 0#u32)
                          (singletonHashMap level_ast.Univ.Zero 0#u32).contents.entries = Result.ok none := by
                        unfold singletonHashMap putHashMap emptyHashMap KernelModel.FiniteMap.search
                        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                          List.filter_nil, bind_ok]
                        have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by
                          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
                        simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
                      rw [hsearch, bind_ok]
                      rw [withContents_eq _ _ _, bind_ok, bind_ok]; rfl))
                    exact QuietEval.lift rfl
                  · exact QuietEval.lift (v := univInterner2) rfl
            · rename_i hno; exact absurd rfl hno
        · exact QuietEval.lift (v := (some 1#u32, univArena2, univInterner2)) rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect, universes2])

theorem quietEval_universes_level_hit_1_in_u2 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Universes.level universes2 (.Succ 0#u32)) (1#u32, universes2) := by
  unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (some 1#u32, univArena2, univInterner2))
  · apply QuietEval.bind (QuietEval.lift (v := 2#usize) (by
      unfold universes2 univArena2 verified_arena.Arena.len storage.Base.impl.len emptyBase
      simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
      exact congrArg Result.ok (usize_wrapping_add_eq (by
        simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp))))
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      unfold verified_level_store.fits
      simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
      have hlt : 0#usize < 2#usize := by scalar_tac
      rw [decide_eq_true hlt]))
    rw [dite_eq_left rfl]
    apply QuietEval.bind (a := some 1#u32)
    · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        simp [universes2, univInterner2, emptyHashMap, std.collections.hash.map.HashMap.get,
          KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
      apply QuietEval.bind (QuietEval.lift (v := pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32) rfl)
      unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := some 1#u32) (by
        unfold pairMap pairHashMap singletonHashMap putHashMap emptyHashMap
          std.collections.hash.map.HashMap.get KernelModel.FiniteMap.search
        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
          List.filter_nil, List.filter_cons, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
        have heq11 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq (.Succ 0#u32) (.Succ 0#u32) = Result.ok true := by
          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift]
        simp only [heq11, bind_ok, ↓reduceIte]; rfl))
      exact QuietEval.lift rfl
    · apply QuietEval.bind (a := Sum.inr (some 1#u32, univArena2, univInterner2))
      · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
          simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
        apply QuietEval.bind (quietEval_arena_try_get_emptyBase_tail_L000_12 univArena2 1#usize (.Succ 0#u32) rfl (by
          unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift (by unfold verified_level_store.same; simp [universes2, core.cmp.impls.PartialEqU32.eq, lift, bind_ok])
      · exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect, universes2])

theorem quietEval_universes_level_1_to_2 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Universes.level universes2 (.Succ 1#u32)) (2#u32, universes3) := by
  unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (some 2#u32, univArena3, univInterner3))
  · apply QuietEval.bind (a := 2#usize)
    · exact QuietEval.lift (by
        unfold universes2 univArena2 verified_arena.Arena.len storage.Base.impl.len emptyBase
        simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
        exact congrArg Result.ok (usize_wrapping_add_eq (by
          simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp)))
    · apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_level_store.fits
        simp only [lift, cast_u32_to_usize_eq (a := 1#u32) (b := 1#usize) rfl, bind_ok]
        have hlt : 1#usize < 2#usize := by scalar_tac
        rw [decide_eq_true hlt]))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := none)
      · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          simp [universes2, univInterner2, emptyHashMap, std.collections.hash.map.HashMap.get,
            KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
        apply QuietEval.bind (QuietEval.lift (v := pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32) rfl)
        unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold pairMap pairHashMap singletonHashMap putHashMap emptyHashMap
            std.collections.hash.map.HashMap.get KernelModel.FiniteMap.search
          simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
            List.filter_nil, List.filter_cons, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
          have hne01 : ¬ (level_ast.Univ.Zero = level_ast.Univ.Succ 0#u32) := by intro hc; cases hc
          have hne1 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq (.Succ 0#u32) (.Succ 1#u32) = Result.ok false := by
            unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift]
          have hne0 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 1#u32) = Result.ok false := by
            unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
          simp only [ne_eq, hne01, not_false_eq_true, decide_true, ↓reduceIte,
            KernelModel.FiniteMap.search, core.borrow.Borrow.Blanket.borrow', hne1, hne0, bind_ok, Bool.false_eq_true]; rfl))
        dsimp only
        rw [dite_eq_left_of_eq_true (by simp [pairMap, core.option.Option.is_none])]
        exact QuietEval.lift rfl
      · dsimp only
        apply QuietEval.bind (QuietEval.lift (v := Sum.inl ()) rfl)
        dsimp only
        have hne : ¬ (2#usize = core.num.Usize.MAX) := by
          intro heq; simp only [core.num.Usize.MAX] at heq; scalar_tac
        have hgt : ¬ (2#usize > UScalar.cast UScalarTy.Usize core.num.U32.MAX) := by
          simp only [GT.gt, not_lt]
          have hc : UScalar.cast UScalarTy.Usize core.num.U32.MAX = Usize.ofNatCore U32.max (by scalar_tac) :=
            cast_u32_to_usize_eq (by simp [core.num.U32.MAX, Usize.ofNatCore_val_eq, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits])
          rw [hc]; scalar_tac
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize core.num.U32.MAX) rfl)
        rw [dite_eq_right_of_eq_false (eq_false hgt)]
        apply QuietEval.bind (QuietEval.lift (v := 2#u32) (by
          simp only [lift]; exact congrArg Result.ok (cast_usize_to_u32_eq rfl)))
        apply QuietEval.bind (QuietEval.lift (v := univArena3) (by
          unfold verified_arena.Arena.push universes2 univArena2 univArena3
          rw [vec_push_eq (h := by rw [vec_from_val]; simp; scalar_tac), bind_ok]
          simp))
        apply QuietEval.bind
        · unfold Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Generated.Bodies.L000_10
          split
          · rename_i hp; simp [universes2, univInterner2] at hp
          · apply QuietEval.bind (QuietEval.lift (v := true) (by
              simp [universes2, univInterner2, emptyHashMap,
                std.collections.hash.map.HashMap.is_empty, KernelModel.FiniteMap.empty]))
            split
            · split
              · rename_i hl; simp [universes2, univInterner2, GT.gt] at hl
              · exact by
                  apply QuietEval.bind (by
                    unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Generated.Bodies.L000_10
                    exact QuietEval.arcExclusiveMut .levelInterner (pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32) _)
                  apply QuietEval.bind
                  · unfold Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Generated.Bodies.L000_10
                    apply QuietEval.bind (QuietEval.lift (v := Sum.inr (tripleMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32 (.Succ 1#u32) 2#u32)) (by
                      unfold pairMap tripleMap tripleHashMap putHashMap std.collections.hash.map.HashMap.insert
                      simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
                      have hsearch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
                          level_ast.Univ.Insts.CoreCmpEq (.Succ 1#u32)
                          (pairHashMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32).contents.entries = Result.ok none := by
                        unfold pairHashMap singletonHashMap putHashMap emptyHashMap KernelModel.FiniteMap.search
                        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                          List.filter_nil, List.filter_cons, bind_ok]
                        have hne01 : ¬ (level_ast.Univ.Zero = level_ast.Univ.Succ 0#u32) := by intro hc; cases hc
                        have hne1 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq (.Succ 0#u32) (.Succ 1#u32) = Result.ok false := by
                          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift]
                        have hne0 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 1#u32) = Result.ok false := by
                          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
                        simp only [ne_eq, hne01, not_false_eq_true, decide_true, ↓reduceIte,
                          KernelModel.FiniteMap.search, hne1, hne0, bind_ok, Bool.false_eq_true]
                      rw [hsearch, bind_ok]
                      rw [withContents_eq _ _ _, bind_ok, bind_ok]; rfl))
                    exact QuietEval.lift rfl
                  · exact QuietEval.lift (v := univInterner3) rfl
            · rename_i hno; exact absurd rfl hno
        · exact QuietEval.lift (v := (some 2#u32, univArena3, univInterner3)) rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect, universes3])

theorem quietEval_universes_level_hit_1_in_u3 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Universes.level universes3 (.Succ 0#u32)) (1#u32, universes3) := by
  unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (some 1#u32, univArena3, univInterner3))
  · apply QuietEval.bind (QuietEval.lift (v := 3#usize) (by
      unfold universes3 univArena3 verified_arena.Arena.len storage.Base.impl.len emptyBase
      simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
      exact congrArg Result.ok (usize_wrapping_add_eq (by
        simp only [Usize.ofNatCore_val_eq, vec_from_val]; simp))))
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      unfold verified_level_store.fits
      simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
      have hlt : 0#usize < 3#usize := by scalar_tac
      rw [decide_eq_true hlt]))
    rw [dite_eq_left rfl]
    apply QuietEval.bind (a := some 1#u32)
    · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        simp [universes3, univInterner3, emptyHashMap, std.collections.hash.map.HashMap.get,
          KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
      apply QuietEval.bind (QuietEval.lift (v := tripleMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32 (.Succ 1#u32) 2#u32) rfl)
      unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := some 1#u32) (by
        unfold tripleMap tripleHashMap pairHashMap singletonHashMap putHashMap emptyHashMap
          std.collections.hash.map.HashMap.get KernelModel.FiniteMap.search
        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
          List.filter_nil, List.filter_cons, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
        have hne01 : ¬ (level_ast.Univ.Zero = level_ast.Univ.Succ 0#u32) := by intro hc; cases hc
        have hne12 : ¬ (level_ast.Univ.Succ 0#u32 = level_ast.Univ.Succ 1#u32) := by intro hc; cases hc
        have hne21 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq (.Succ 1#u32) (.Succ 0#u32) = Result.ok false := by
          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift]
        have heq11 : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq (.Succ 0#u32) (.Succ 0#u32) = Result.ok true := by
          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift]
        simp only [ne_eq, hne01, hne12, not_false_eq_true, decide_true, ↓reduceIte,
          KernelModel.FiniteMap.search, core.borrow.Borrow.Blanket.borrow', hne21, heq11, bind_ok, Bool.false_eq_true]; rfl))
      exact QuietEval.lift rfl
    · apply QuietEval.bind (a := Sum.inr (some 1#u32, univArena3, univInterner3))
      · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
          simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
        apply QuietEval.bind (quietEval_arena_try_get_emptyBase_tail_L000_12 univArena3 1#usize (.Succ 0#u32) rfl (by
          unfold univArena3 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift (by unfold verified_level_store.same; simp [universes3, core.cmp.impls.PartialEqU32.eq, lift, bind_ok])
      · exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect, universes3])

private theorem quietEval_arena_index_univ_base_L000_4 {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena level_ast.Univ) (i : Usize) (u : level_ast.Univ)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.base.values) i = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 ar i)
      u := by
  unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5
    Body.Kernel.verified_arena.Arena.get.i821694334.LeapRefinement.Host.Generated.Bodies.L000_5
    Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_5
  apply QuietEval.bind (QuietEval.lift (v := ar.base) rfl)
  apply QuietEval.bind (a := some u)
  · apply QuietEval.bind (QuietEval.lift (v := some u) hget)
    exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_verified_level_scope_allowed_zero {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena level_ast.Univ) (params : Slice U32)
    (hbase : ar.base = emptyBase level_ast.Univ)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.tail) 0#usize = Result.ok (some .Zero)) :
    QuietEval tls (Body.Kernel.verified_level_scope.allowed ar 0#u32 params) true := by
  rw [Body.Kernel.verified_level_scope.allowed.eq_body]
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_try_get_emptyBase_tail_L000_12 ar 0#usize .Zero hbase hget))
  apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr true) rfl)
  exact MQuietEval.lift rfl

theorem quietEval_verified_level_scope_allowed_one {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena level_ast.Univ) (params : Slice U32)
    (hbase : ar.base = emptyBase level_ast.Univ)
    (hget0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.tail) 0#usize = Result.ok (some .Zero))
    (hget1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.tail) 1#usize = Result.ok (some (.Succ 0#u32))) :
    QuietEval tls (Body.Kernel.verified_level_scope.allowed ar 1#u32 params) true := by
  rw [Body.Kernel.verified_level_scope.allowed.eq_body]
  apply QuietEval.ofMutual
  apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_try_get_emptyBase_tail_L000_12 ar 1#usize (.Succ 0#u32) hbase hget1))
  apply MQuietEval.bind (a := Sum.inr true)
  · dsimp only
    rw [dite_eq_left (show 0#u32 < 1#u32 by scalar_tac)]
    apply MQuietEval.bind (a := true)
    · apply MQuietEval.call
      rw [← Body.Kernel.verified_level_scope.allowed.eq_body]
      exact quietEval_verified_level_scope_allowed_zero ar params hbase hget0
    · exact MQuietEval.lift rfl
  · exact MQuietEval.lift rfl

theorem quietEval_engine_import_level_hit {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (l r : U32)
    (hget : table.Table.get core.marker.CopyU32 core.default.DefaultU32
      en.s.imported (core.convert.num.FromU64U32.from l) = Result.ok (some r)) :
    QuietEval tls (Body.Kernel.nbe.Engine.import_level en l) (r, en) := by
  rw [Body.Kernel.nbe.Engine.import_level.eq_body]
  apply QuietEval.ofMutual
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := core.convert.num.FromU64U32.from l) rfl)
  apply MQuietEval.bind (MQuietEval.lift (v := some r) hget)
  exact MQuietEval.lift rfl

private theorem fromU64U32_eq (a : U32) (b : U64) (h : a.val = b.val) :
    core.convert.num.FromU64U32.from a = b := by
  unfold core.convert.num.FromU64U32.from
  apply uscalar_eq_of_val
  simp only [UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
  have hlt : a.bv.toNat < 2 ^ 64 := by
    have : a.val < 2 ^ 64 := by scalar_tac
    exact this
  rw [Nat.mod_eq_of_lt hlt]; exact h

private theorem list_getElem_set_replicate {α : Type} (n : Nat) (x y : α) (k : Nat) (hk : k < n) :
    ((List.replicate n x).set k y)[k]'(by simp [hk]) = y := by
  rw [List.getElem_set_self]

private theorem list_getElem_set_replicate_ne {α : Type} (n : Nat) (x y : α) (k j : Nat)
    (hj : j < n) (hne : k ≠ j) :
    ((List.replicate n x).set k y)[j]'(by simp [hj]) = x := by
  rw [List.getElem_set_ne hne, List.getElem_replicate]

private theorem usize_wrapping_add_1_1_ne_0 : Usize.wrapping_add 1#usize 1#usize ≠ 0#usize := by
  have hv : (Usize.wrapping_add 1#usize 1#usize).val = 2 := by
    have h := usize_wrapping_add_eq (a := 1#usize) (b := 1#usize) (c := 2#usize) (by scalar_tac)
    rw [h]; scalar_tac
  intro heq; rw [heq] at hv; scalar_tac

theorem quietEval_engine_import_level_0_miss {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine)
    (hu : en.s.u = initUniverses)
    (himp_s0 : en.s.imported.slots.val = [])
    (himp_len0 : en.s.imported.len = 0#usize)
    (himp_lim0 : en.s.imported.limit = 0#usize)
    (ht0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en.t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hbl : 0#usize < en.t.u.levels.base.len) :
    ∃ imp1 : table.Table U32,
      imp1.slots.val = (List.replicate 1024 { key := table.EMPTY, value := en.s.imported.filler }).set
        (tableHome1024 0#u64).val { key := tableWordsVal 0#u64, value := 0#u32 } ∧
      imp1.slots.val.length = 1024 ∧
      imp1.len = 1#usize ∧ imp1.limit = 784#usize ∧ imp1.shift = 54#u32 ∧
      table.Table.get core.marker.CopyU32 core.default.DefaultU32 imp1 0#u64 = Result.ok (some 0#u32) ∧
      QuietEval tls (Body.Kernel.nbe.Engine.import_level en 0#u32)
        (0#u32, { en with s := { en.s with u := initUniverses, imported := imp1 } }) := by
  have hget0 : table.Table.get core.marker.CopyU32 core.default.DefaultU32 en.s.imported 0#u64 = Result.ok none := by
    unfold table.Table.get; simp [himp_len0]
  obtain ⟨imp1, hins, hslots1, hlen1, h1, hlim1, hshift1, -⟩ :=
    table_empty_insert_ok core.marker.CopyU32 core.default.DefaultU32 en.s.imported
      (fun _ => rfl) himp_s0 himp_len0 himp_lim0 0#u64 0#u32
  have hget1 : table.Table.get core.marker.CopyU32 core.default.DefaultU32 imp1 0#u64 = Result.ok (some 0#u32) :=
    table_get_slot_hit core.marker.CopyU32 core.default.DefaultU32 imp1 0#u64 0#u32
      hlen1 hshift1 (by rw [h1]; decide) (tableWordsVal_ne_empty_of_lt (by scalar_tac))
      (by simp only [hslots1]; exact list_getElem_set_replicate 1024 _ _ _ (tableHome1024_lt 0#u64))
  refine ⟨imp1, hslots1, hlen1, h1, hlim1, hshift1, hget1, ?_⟩
  rw [Body.Kernel.nbe.Engine.import_level.eq_body]
  apply QuietEval.ofMutual
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := core.convert.num.FromU64U32.from 0#u32) rfl)
  apply MQuietEval.bind (MQuietEval.lift (v := none) (by rw [fromU64U32_eq 0#u32 0#u64 rfl]; exact hget0))
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_index_univ_base_L000_4 en.t.u.levels 0#usize .Zero ht0))
  apply MQuietEval.bind (MQuietEval.lift (v := (en, level_ast.Univ.Zero)) rfl)
  apply MQuietEval.bind (MQuietEval.ofBody (by rw [hu]; exact quietEval_universes_level_hit_0))
  exact MQuietEval.lift (by
    change (do
      let i1 ← lift (UScalar.cast UScalarTy.Usize 0#u32)
      let i2 ← en.t.u.levels.base_len
      if i1 < i2 then do
        let t ← table.Table.insert core.marker.CopyU32 core.default.DefaultU32 en.s.imported
          (core.convert.num.FromU64U32.from 0#u32) 0#u32
        Result.ok (0#u32, { en with s := { en.s with u := initUniverses, imported := t } })
      else Result.ok (0#u32, { en with s := { en.s with u := initUniverses } })) = _
    rw [show lift (UScalar.cast UScalarTy.Usize 0#u32) = Result.ok 0#usize from
      congrArg Result.ok (cast_u32_to_usize_eq rfl)]
    simp only [Bind.bind, bind_ok]
    rw [show verified_arena.Arena.base_len en.t.u.levels = Result.ok en.t.u.levels.base.len from by
      unfold verified_arena.Arena.base_len storage.Base.impl.len; simp [alloc.sync.Arc.deref, lift, bind_ok], bind_ok]
    rw [ite_eq_left hbl, fromU64U32_eq 0#u32 0#u64 rfl, hins, bind_ok])

theorem quietEval_engine_import_level_1_miss {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine)
    (hu : en.s.u = initUniverses)
    (himp_s0 : en.s.imported.slots.val = [])
    (himp_len0 : en.s.imported.len = 0#usize)
    (himp_lim0 : en.s.imported.limit = 0#usize)
    (ht0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en.t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (ht1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en.t.u.levels.base.values) 1#usize = Result.ok (some (.Succ 0#u32)))
    (hbl : 1#usize < en.t.u.levels.base.len) :
    ∃ imp2 : table.Table U32,
      table.Table.get core.marker.CopyU32 core.default.DefaultU32 imp2 0#u64 = Result.ok (some 0#u32) ∧
      table.Table.get core.marker.CopyU32 core.default.DefaultU32 imp2 1#u64 = Result.ok (some 1#u32) ∧
      QuietEval tls (Body.Kernel.nbe.Engine.import_level en 1#u32)
        (1#u32, { en with s := { en.s with u := universes2, imported := imp2 } }) := by
  have hbl0 : 0#usize < en.t.u.levels.base.len := by scalar_tac
  obtain ⟨imp1, hslots1, hlen1, h1, hlim1, hshift1, -, hrec0⟩ :=
    quietEval_engine_import_level_0_miss en hu himp_s0 himp_len0 himp_lim0 ht0 hbl0
  have hh01 : (tableHome1024 0#u64).val ≠ (tableHome1024 1#u64).val := by
    rw [tableHome1024_0, tableHome1024_1]; decide
  have hemp1 : (imp1.slots.val[(tableHome1024 1#u64).val]'(by rw [hlen1]; exact tableHome1024_lt 1#u64)).key = table.EMPTY := by
    have h := list_getElem_set_replicate_ne 1024
      ({ key := table.EMPTY, value := en.s.imported.filler } : table.Slot U32)
      ({ key := tableWordsVal 0#u64, value := 0#u32 } : table.Slot U32)
      (tableHome1024 0#u64).val (tableHome1024 1#u64).val (tableHome1024_lt 1#u64) hh01
    simp only [hslots1]; rw [h]
  obtain ⟨imp2, hins2, hslots2, hlen2, h2, -, hshift2, -⟩ :=
    table_insert_slot_empty core.marker.CopyU32 core.default.DefaultU32 imp1 1#u64 1#u32
      hlen1 hshift1 hlim1 (by rw [h1]; scalar_tac) hemp1
  have h2ne0 : imp2.len ≠ 0#usize := by rw [h2, h1]; exact usize_wrapping_add_1_1_ne_0
  have hget20 : table.Table.get core.marker.CopyU32 core.default.DefaultU32 imp2 0#u64 = Result.ok (some 0#u32) :=
    table_get_slot_hit core.marker.CopyU32 core.default.DefaultU32 imp2 0#u64 0#u32
      hlen2 hshift2 h2ne0 (tableWordsVal_ne_empty_of_lt (by scalar_tac))
      (by
        simp only [hslots2]
        rw [List.getElem_set_ne (Ne.symm hh01)]
        simp only [hslots1]
        exact list_getElem_set_replicate 1024 _ _ _ (tableHome1024_lt 0#u64))
  have hget21 : table.Table.get core.marker.CopyU32 core.default.DefaultU32 imp2 1#u64 = Result.ok (some 1#u32) :=
    table_get_slot_hit core.marker.CopyU32 core.default.DefaultU32 imp2 1#u64 1#u32
      hlen2 hshift2 h2ne0 (tableWordsVal_ne_empty_of_lt (by scalar_tac))
      (by simp only [hslots2]; rw [List.getElem_set_self])
  have hget0 : table.Table.get core.marker.CopyU32 core.default.DefaultU32 en.s.imported 1#u64 = Result.ok none := by
    unfold table.Table.get; simp [himp_len0]
  refine ⟨imp2, hget20, hget21, ?_⟩
  rw [Body.Kernel.nbe.Engine.import_level.eq_body]
  apply QuietEval.ofMutual
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := core.convert.num.FromU64U32.from 1#u32) rfl)
  apply MQuietEval.bind (MQuietEval.lift (v := none) (by rw [fromU64U32_eq 1#u32 1#u64 rfl]; exact hget0))
  apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_index_univ_base_L000_4 en.t.u.levels 1#usize (.Succ 0#u32) ht1))
  apply MQuietEval.bind (a := ({ en with s := { en.s with u := initUniverses, imported := imp1 } }, level_ast.Univ.Succ 0#u32))
  · apply MQuietEval.bind (a := (0#u32, { en with s := { en.s with u := initUniverses, imported := imp1 } }))
    · apply MQuietEval.call
      rw [← Body.Kernel.nbe.Engine.import_level.eq_body]
      exact hrec0
    · exact MQuietEval.lift rfl
  · apply MQuietEval.bind (MQuietEval.ofBody quietEval_universes_level_0_to_1)
    exact MQuietEval.lift (by
      change (do
        let i1 ← lift (UScalar.cast UScalarTy.Usize 1#u32)
        let i2 ← en.t.u.levels.base_len
        if i1 < i2 then do
          let t ← table.Table.insert core.marker.CopyU32 core.default.DefaultU32 imp1
            (core.convert.num.FromU64U32.from 1#u32) 1#u32
          Result.ok (1#u32, { en with s := { en.s with u := universes2, imported := t } })
        else Result.ok (1#u32, { en with s := { en.s with u := universes2, imported := imp1 } })) = _
      rw [show lift (UScalar.cast UScalarTy.Usize 1#u32) = Result.ok 1#usize from
        congrArg Result.ok (cast_u32_to_usize_eq rfl)]
      simp only [Bind.bind, bind_ok]
      rw [show verified_arena.Arena.base_len en.t.u.levels = Result.ok en.t.u.levels.base.len from by
        unfold verified_arena.Arena.base_len storage.Base.impl.len; simp [alloc.sync.Arc.deref, lift, bind_ok], bind_ok]
      rw [ite_eq_left hbl, fromU64U32_eq 1#u32 1#u64 rfl, hins2, bind_ok])

private theorem packedKind_ne_ok (a b : scope_backend.PackedKind) (hne : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind a b =
      Result.ok true := by
  have heq : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq a b = Result.ok false := by
    unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq
    cases a <;> cases b <;> first | exact absurd rfl hne | simp [scope_backend.PackedKind.read_discriminant]
  have hspec := core.cmp.PartialEq.ne.trait_default.spec scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind a b
  have h0 : Result.ok false ⦃ fun b' => b' = true ↔ a = b ⦄ := (WP.spec_ok false).mpr (by simp [hne])
  rw [← heq] at h0
  have h1 := hspec h0
  cases hc : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind a b with
  | ret r =>
    change _ = Result.ok r at hc; rw [hc] at h1
    have hr := (WP.spec_ok r).mp h1
    have hrt : r = true := by simpa [hne] using hr
    subst hrt; rfl
  | vis e k => rw [hc] at h1; exact False.elim ((WP.spec_vis e k).mp h1)
  | div => rw [hc] at h1; exact False.elim (WP.spec_div.mp h1)

private def engineView (en : nbe.Engine) : nbe.View :=
  { packed := en.packed, extra := en.extra, decl_meta := en.decl_meta,
    t := en.t, env := en.env, s := en.s, known := en.known }

private theorem engine_view_eq (en : nbe.Engine) : nbe.Engine.view en = Result.ok (engineView en) := by
  unfold nbe.Engine.view engineView; rfl

theorem quietEval_engine_infer_sort {p : Nat} {tls : ThreadLocal p}
    (en en1 en3 : nbe.Engine) (e l l1 l3 : U32) (u2 : term.Universes) (v1 : nbe.V)
    (pn : scope_backend.PackedNode)
    (hlen : e.val < en.packed.val.length)
    (hat : en.packed.val[e.val]'hlen = pn)
    (hkind : scope_backend.PackedNode.impl.kind pn = Result.ok .Sort)
    (hunary : scope_backend.PackedNode.unary pn = Result.ok l)
    (himp : QuietEval tls (Body.Kernel.nbe.Engine.import_level en l) (l1, en1))
    (henvs : en1.s.envs.val[0]? = some (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64))
    (hallowed : QuietEval tls (Body.Kernel.verified_level_scope.allowed en1.s.u.levels l1 (alloc.vec.Vec.deref en1.params)) true)
    (hsucc : QuietEval tls (Body.Kernel.term.Universes.level en1.s.u (.Succ l1)) (l3, u2))
    (hsort : nbe.Engine.sort { en1 with s := { en1.s with u := u2 } } l3 = Result.ok (v1, en3)) :
    QuietEval tls (Body.Kernel.nbe.Engine.infer en true nbe.ROOT e) (.Ok v1, en3) := by
  rw [Body.Kernel.nbe.Engine.infer.eq_body]
  apply QuietEval.ofMutual_eq (scoped_whnf_members_infer _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.infer.member (en, true, nbe.ROOT, e)) _
  unfold Body.Kernel.nbe.Engine.infer.member
  apply MQuietEval.bind (MQuietEval.lift (v := engineView en) (engine_view_eq en))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_view_packed_hit (engineView en) e pn hlen hat))
  apply MQuietEval.bind (MQuietEval.lift (v := scope_backend.PackedKind.Sort) hkind)
  apply MQuietEval.bind (MQuietEval.lift (v := l) hunary)
  apply MQuietEval.bind (MQuietEval.ofBody himp)
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_engine_subst_level_root en1 l1 henvs))
  rw [dite_eq_left rfl]
  apply MQuietEval.bind (MQuietEval.ofBody (by
    unfold Body.Kernel.term.Universes.level_allowed; exact hallowed))
  rw [dite_eq_left rfl]
  apply MQuietEval.bind (MQuietEval.ofBody (by
    unfold Body.Kernel.term.Universes.succ; exact hsucc))
  exact MQuietEval.lift (by
    change (do let p ← nbe.Engine.sort { en1 with s := { en1.s with u := u2 } } l3
               Result.ok (core.result.Result.Ok p.1, p.2)) = _
    rw [hsort]; simp only [Bind.bind, bind_ok])

theorem quietEval_engine_check_telescope_sort {p : Nat} {tls : ThreadLocal p}
    (en en1 : nbe.Engine) (ty l : U32) (v1 : nbe.V)
    (pn : scope_backend.PackedNode)
    (hlen : ty.val < en.packed.val.length)
    (hat : en.packed.val[ty.val]'hlen = pn)
    (hkind : scope_backend.PackedNode.impl.kind pn = Result.ok .Sort)
    (hinfer : QuietEval tls (Body.Kernel.nbe.Engine.infer en true nbe.ROOT ty) (.Ok v1, en1))
    (hvlen : v1.val < en1.s.vals.val.length)
    (hv1 : en1.s.vals.val[v1.val]'hvlen = { val := nbe.Val.Sort l, whnf_or_domain := nbe.NONE, red := nbe.NONE }) :
    QuietEval tls (Body.Kernel.nbe.Engine.check_telescope en ty) (.Ok l, en1) := by
  unfold Body.Kernel.nbe.Engine.check_telescope
  apply QuietEval.bind (QuietEval.lift (v := engineView en) (engine_view_eq en))
  apply QuietEval.bind (quietEval_view_packed_hit (engineView en) ty pn hlen hat)
  apply QuietEval.bind (QuietEval.lift (v := scope_backend.PackedKind.Sort) hkind)
  apply QuietEval.bind (QuietEval.lift (v := { u := pn.u, flags := pn.flags, rng := pn.rng }) (by unfold scope_backend.PackedNode.meta; rfl))
  apply QuietEval.bind (QuietEval.lift (v := true) (packedKind_ne_ok .Sort .Pi (by intro hc; cases hc)))
  apply QuietEval.bind (a := Sum.inl ())
  · rw [dite_eq_left rfl]; exact QuietEval.lift rfl
  · apply QuietEval.bind hinfer
    exact quietEval_engine_sort_level_sort en1 v1 l hvlen hv1

private def tablePackVal (a b : U32) : U64 :=
  UScalar.wrapping_shl_IScalar (core.convert.num.FromU64U32.from a) 32#i32 ||| core.convert.num.FromU64U32.from b

private theorem table_pack_eq (a b : U32) :
    table.pack a b = Result.ok (tablePackVal a b) := by
  unfold table.pack tablePackVal; simp [lift, bind_ok]

theorem quietEval_engine_eval_sort1_hit {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (e : U32) (v1 : nbe.V)
    (pn : scope_backend.PackedNode)
    (hlen : e.val < en.packed.val.length)
    (hat : en.packed.val[e.val]'hlen = pn)
    (hkind : scope_backend.PackedNode.impl.kind pn = Result.ok .Sort)
    (hunary : scope_backend.PackedNode.unary pn = Result.ok 1#u32)
    (henvs : en.s.envs.val[0]? = some (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64))
    (hconsts_s0 : en.s.consts.slots.val = [])
    (hconsts_len0 : en.s.consts.len = 0#usize)
    (hconsts_lim0 : en.s.consts.limit = 0#usize)
    (himp : QuietEval tls (Body.Kernel.nbe.Engine.import_level en 1#u32) (1#u32, en))
    (hsort : nbe.Engine.sort en 1#u32 = Result.ok (v1, en))
    (hregion : en.region = none)
    (hbl : UScalar.cast .Usize e < en.t.scope.packed.base.len) :
    ∃ consts1 : table.Table nbe.V,
      consts1.slots.val.length = 1024 ∧ consts1.len = 1#usize ∧
      QuietEval tls (Body.Kernel.nbe.Engine.eval en nbe.ROOT e)
        (.Ok v1, { en with s := { en.s with consts := consts1 } }) := by
  let key : U64 := tablePackVal nbe.NONE e
  have hget0 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault en.s.consts key = Result.ok none := by
    unfold table.Table.get; simp [hconsts_len0]
  obtain ⟨consts1, hins, -, hclen, hc1, -, -, -⟩ :=
    table_empty_insert_ok nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault en.s.consts
      (fun _ => rfl) hconsts_s0 hconsts_len0 hconsts_lim0 key v1
  have henv_lt : 0 < en.s.envs.val.length := by
    cases h0 : en.s.envs.val with
    | nil => simp [h0] at henvs
    | cons _ _ => simp
  have henv_at : en.s.envs.val[0]'henv_lt = nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64 := by
    rw [List.getElem?_eq_getElem henv_lt] at henvs; exact Option.some.inj henvs
  have hcast0 : UScalar.cast UScalarTy.Usize nbe.ROOT = 0#usize := by
    unfold nbe.ROOT; exact cast_u32_to_usize_eq (by scalar_tac)
  refine ⟨consts1, hclen, hc1, ?_⟩
  rw [Body.Kernel.nbe.Engine.eval.eq_body]
  apply QuietEval.ofMutual
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.eval.member (en, nbe.ROOT, e)) _
  unfold Body.Kernel.nbe.Engine.eval.member
  apply MQuietEval.bind (MQuietEval.lift (v := engineView en) (engine_view_eq en))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_view_packed_hit (engineView en) e pn hlen hat))
  apply MQuietEval.bind (MQuietEval.lift (v := scope_backend.PackedKind.Sort) hkind)
  apply MQuietEval.call
  apply QuietEval.ofMutual
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.eval_leaf.member (en, nbe.ROOT, e, pn)) _
  unfold Body.Kernel.nbe.Engine.eval_leaf.member
  apply MQuietEval.bind (MQuietEval.lift (v := scope_backend.PackedKind.Sort) hkind)
  apply MQuietEval.bind (MQuietEval.lift (v := 1#u32) hunary)
  rw [dite_eq_right (show ¬ (1#u32 = 0#u32) by decide)]
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by simp only [lift, hcast0]))
  apply MQuietEval.bind (MQuietEval.lift (v := nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64) (by
    rw [vec_index_ok en.s.envs 0#usize henv_lt]; exact congrArg Result.ok henv_at))
  apply MQuietEval.bind (MQuietEval.lift (v := key) (table_pack_eq nbe.NONE e))
  apply MQuietEval.bind (MQuietEval.lift (v := none) hget0)
  apply MQuietEval.bind (MQuietEval.ofBody himp)
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_engine_subst_level_root en 1#u32 henvs))
  exact MQuietEval.lift (by
    change (do
      let (v, self3) ← en.sort 1#u32
      let i1 ← lift (UScalar.cast UScalarTy.Usize e)
      let s ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref self3.t
      let i2 ← s.base_node_len
      if i1 < i2 then do
        let b ← nbe.region.Engine.in_region self3
        if b then Result.ok (core.result.Result.Ok v, self3)
        else do
          let t ← table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self3.s.consts key v
          Result.ok (core.result.Result.Ok v, { self3 with s := { self3.s with consts := t } })
      else Result.ok (core.result.Result.Ok v, self3)) = _
    rw [hsort]; simp only [Bind.bind, lift, bind_ok]
    rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref en.t = Result.ok en.t.scope from rfl, bind_ok]
    rw [show scope_backend.Storage.base_node_len en.t.scope = Result.ok en.t.scope.packed.base.len from by
      unfold scope_backend.Storage.base_node_len verified_arena.Arena.base_len storage.Base.impl.len
      simp [alloc.sync.Arc.deref, lift, bind_ok], bind_ok]
    simp [hbl, nbe.region.Engine.in_region, hregion, core.option.Option.is_some, hins, bind_ok])

private theorem clone_witness_params (ty : U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 (envDeclDef ty).params = Result.ok (alloc.vec.Vec.new U32) := by
  unfold envDeclDef alloc.vec.CloneVec.clone
  have hsp := Slice.clone_spec (clone := core.clone.CloneU32.clone)
    (s := (alloc.vec.Vec.new U32).slice) (fun _ _ => rfl)
  cases hc : Slice.clone core.clone.CloneU32.clone (alloc.vec.Vec.new U32).slice with
  | ret s' =>
    change _ = Result.ok s' at hc; rw [hc] at hsp
    have hs' := (WP.spec_ok s').mp hsp; subst hs'
    simp
  | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
  | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)

theorem quietEval_check_declaration_good {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms) (env1 : env.Environment) (s : nbe.Store)
    (hs : StoreInitFields s)
    (packedSlice : Slice scope_backend.PackedNode)
    (extraSlice : Slice (Array U32 2#usize))
    (hp_priv : t.scope.packed.«private» = true)
    (he_priv : t.scope.extra.«private» = true)
    (hpack : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.packed.base) = Result.ok packedSlice)
    (hextra : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.extra.base) = Result.ok extraSlice)
    (hcc : ∃ dm, env.Environment.impl.checking_cache env1 = Result.ok dm)
    (hp_len : 2 ≤ packedSlice.val.length)
    (hp0 : packedSlice.val[0]'(by omega) = packedSort 0#u32)
    (hp1 : packedSlice.val[1]'(by omega) = packedSort 1#u32)
    (hpacked_bl : 1#usize < t.scope.packed.base.len)
    (hu0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hu1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 1#usize = Result.ok (some (.Succ 0#u32)))
    (hu_bl : 1#usize < t.u.levels.base.len) :
    ∃ s' : nbe.Store,
      QuietEval tls
        (Body.Kernel.check.check_declaration t env1 initContext s
          (envDeclDef 1#u32) (some 0#u32) false witnessLimits)
        (t, s', .Ok ()) := by
  have hfr : term.Terms.frozen t = Result.ok { packed := t.scope.packed.base, extra := t.scope.extra.base } := by
    unfold term.Terms.frozen scope_backend.Storage.frozen_bases verified_arena.Arena.shared_base
    simp [hp_priv, he_priv, massert, alloc.sync.Arc.clone, bind_ok]
  have hcl_params := clone_witness_params 1#u32
  obtain ⟨en0, hen0_eval, ht0, henv0, hctx0, hpk0, hex0, hpar0, huns0, hd0, hdep0, hlim0, hregion, heag0,
    hwant0, hpr0, hab0, hfail0, hu0_en, hvals0, henvs0, hsorts0, himp0, hconsts0, hleq0, hprop0,
    heq0, hun0⟩ :=
    quietEval_engine_new (cfg := witnessLimits.config) t { packed := t.scope.packed.base, extra := t.scope.extra.base }
      env1 s hs packedSlice extraSlice hpack hextra hcc
  let b0 : limits.Budget := { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none }
  let en_start : nbe.Engine := { en0 with native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT, budget := b0, region_at := core.num.Usize.saturating_add (alloc.vec.Vec.len en0.s.vals) nbe.region.REGION_TRIGGER }
  have hk0 : scope_backend.PackedNode.impl.kind (packedSort 0#u32) = Result.ok .Sort := by
    unfold packedSort scope_backend.PackedNode.impl.kind; simp
  have hun_0 : scope_backend.PackedNode.unary (packedSort 0#u32) = Result.ok 0#u32 := by
    unfold packedSort scope_backend.PackedNode.unary; simp
  have hk1 : scope_backend.PackedNode.impl.kind (packedSort 1#u32) = Result.ok .Sort := by
    unfold packedSort scope_backend.PackedNode.impl.kind; simp
  have hun_1 : scope_backend.PackedNode.unary (packedSort 1#u32) = Result.ok 1#u32 := by
    unfold packedSort scope_backend.PackedNode.unary; simp
  rcases hs with ⟨_, hsvals, hsenvs, hsorts_len0, hsorts_s0, hsorts_lim0,
    himp_len0, himp_s0, himp_lim0, hcon_len0, hcon_s0, hcon_lim0, _, _, _, _, _, _, _, _, _, _, _⟩
  have henvs_at0 : en_start.s.envs.val[0]? = some (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64) := by
    simp only [en_start, henvs0, hsenvs]; rfl
  obtain ⟨imp2, himp2_0, himp2_1, himp_eval1⟩ :=
    quietEval_engine_import_level_1_miss en_start (by simp [en_start, hu0_en])
      (by simp [en_start, himp0, himp_s0]) (by simp [en_start, himp0, himp_len0])
      (by simp [en_start, himp0, himp_lim0])
      (by simp [en_start, ht0]; exact hu0) (by simp [en_start, ht0]; exact hu1)
      (by simp [en_start, ht0]; exact hu_bl)
  let en1 : nbe.Engine := { en_start with s := { en_start.s with u := universes2, imported := imp2 } }
  have hsorts_get2 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en1.s.sorts (core.convert.num.FromU64U32.from 2#u32) = Result.ok none := by
    unfold table.Table.get; simp [en1, en_start, hsorts0, hsorts_len0]
  have hvals0_len : en1.s.vals.val.length = 1 := by simp [en1, en_start, hvals0, hsvals]
  let v0 : nbe.V := U32.ofNatCore en1.s.vals.val.length (by rw [hvals0_len]; scalar_tac)
  have hv0_val : v0.val = 1 := by simp only [v0, U32.ofNatCore_val_eq, hvals0_len]
  obtain ⟨sorts1, hsorts_ins1, hsorts1_slots, hsorts1_len, hsorts1_1, hsorts1_lim, hsorts1_shift, -⟩ :=
    table_empty_insert_ok nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault en1.s.sorts
      (fun _ => rfl) (by simp [en1, en_start, hsorts0, hsorts_s0])
      (by simp [en1, en_start, hsorts0, hsorts_len0])
      (by simp [en1, en_start, hsorts0, hsorts_lim0])
      (core.convert.num.FromU64U32.from 2#u32) v0
  obtain ⟨vals1, hvals1_eq, hsort1_ok⟩ :=
    nbe_engine_sort_miss { en1 with s := { en1.s with u := universes3 } } 2#u32 sorts1 hregion
      (by simp [hvals0_len]) hsorts_get2 hsorts_ins1
  let en2 : nbe.Engine := { en1 with s := { en1.s with u := universes3, vals := vals1, sorts := sorts1 } }
  have hvals1_len : vals1.val.length = 2 := by simp [hvals1_eq, en1, en_start, hvals0, hsvals]
  have hvals1_at1 : vals1.val[v0.val]'(by omega) = { val := nbe.Val.Sort 2#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE } := by
    simp [hv0_val, hvals1_eq, en1, en_start, hvals0, hsvals]
  have hinfer1 : QuietEval tls (Body.Kernel.nbe.Engine.infer en_start true nbe.ROOT 1#u32) (.Ok v0, en2) :=
    quietEval_engine_infer_sort en_start en1 en2 1#u32 1#u32 1#u32 2#u32 universes3 v0 (packedSort 1#u32)
      (by simp [en_start, hpk0]; omega) (by simp [en_start, hpk0, hp1]) hk1 hun_1
      himp_eval1 (by simp [en1, henvs_at0])
      (quietEval_verified_level_scope_allowed_one univArena2 _ rfl
        (by unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get; simp [alloc.vec.Vec.deref])
        (by unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get; simp [alloc.vec.Vec.deref]))
      quietEval_universes_level_1_to_2 hsort1_ok
  have htel : QuietEval tls (Body.Kernel.nbe.Engine.check_telescope en_start 1#u32) (.Ok 2#u32, en2) :=
    quietEval_engine_check_telescope_sort en_start en2 1#u32 2#u32 v0 (packedSort 1#u32)
      (by simp [en_start, hpk0]; omega) (by simp [en_start, hpk0, hp1]) hk1 hinfer1
      (by simp [en2, hvals1_len, hv0_val]) hvals1_at1
  have himp_hit0 : QuietEval tls (Body.Kernel.nbe.Engine.import_level en2 0#u32) (0#u32, en2) :=
    quietEval_engine_import_level_hit en2 0#u32 0#u32 (by
      rw [fromU64U32_eq 0#u32 0#u64 rfl]; exact himp2_0)
  have hh21 : (tableHome1024 2#u64).val ≠ (tableHome1024 1#u64).val := by
    rw [tableHome1024_2, tableHome1024_1]; decide
  have hsorts1_emp1 : (sorts1.slots.val[(tableHome1024 1#u64).val]'(by rw [hsorts1_len]; exact tableHome1024_lt 1#u64)).key = table.EMPTY := by
    have hf2 : core.convert.num.FromU64U32.from 2#u32 = 2#u64 := fromU64U32_eq 2#u32 2#u64 rfl
    rw [hf2] at hsorts1_slots
    have h := list_getElem_set_replicate_ne 1024
      ({ key := table.EMPTY, value := en1.s.sorts.filler } : table.Slot nbe.V)
      ({ key := tableWordsVal 2#u64, value := v0 } : table.Slot nbe.V)
      (tableHome1024 2#u64).val (tableHome1024 1#u64).val (tableHome1024_lt 1#u64) hh21
    simp only [hsorts1_slots]; rw [h]
  have hsorts1_get1 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en2.s.sorts (core.convert.num.FromU64U32.from 1#u32) = Result.ok none := by
    rw [fromU64U32_eq 1#u32 1#u64 rfl]
    exact table_get_slot_empty nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts1 1#u64
      hsorts1_len hsorts1_shift hsorts1_emp1
  let v1 : nbe.V := U32.ofNatCore en2.s.vals.val.length (by simp [en2, hvals1_len])
  obtain ⟨sorts2, hsorts_ins2, hsorts2_slots, hsorts2_len, hsorts2_2, -, hsorts2_shift, -⟩ :=
    table_insert_slot_empty nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts1 1#u64 v1
      hsorts1_len hsorts1_shift hsorts1_lim (by rw [hsorts1_1]; scalar_tac) hsorts1_emp1
  obtain ⟨vals2, hvals2_eq, hsort2_ok⟩ :=
    nbe_engine_sort_miss en2 1#u32 sorts2 hregion (by simp [en2, hvals1_len]) hsorts1_get1
      (by rw [fromU64U32_eq 1#u32 1#u64 rfl]; exact hsorts_ins2)
  let en3 : nbe.Engine := { en2 with s := { en2.s with vals := vals2, sorts := sorts2 } }
  have hinfer0 : QuietEval tls (Body.Kernel.nbe.Engine.infer en2 true nbe.ROOT 0#u32) (.Ok v1, en3) :=
    quietEval_engine_infer_sort en2 en2 en3 0#u32 0#u32 0#u32 1#u32 universes3 v1 (packedSort 0#u32)
      (by simp [en2, en1, en_start, hpk0]; omega) (by simp [en2, en1, en_start, hpk0, hp0]) hk0 hun_0
      himp_hit0 (by simp [en2, en1, henvs_at0])
      (quietEval_verified_level_scope_allowed_zero univArena3 _ rfl
        (by unfold univArena3 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get; simp [alloc.vec.Vec.deref]))
      quietEval_universes_level_hit_1_in_u3 hsort2_ok
  have himp_hit1 : QuietEval tls (Body.Kernel.nbe.Engine.import_level en3 1#u32) (1#u32, en3) :=
    quietEval_engine_import_level_hit en3 1#u32 1#u32 (by
      rw [fromU64U32_eq 1#u32 1#u64 rfl]; exact himp2_1)
  have hsorts2_ne0 : sorts2.len ≠ 0#usize := by rw [hsorts2_2, hsorts1_1]; exact usize_wrapping_add_1_1_ne_0
  have hsorts2_get1 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en3.s.sorts (core.convert.num.FromU64U32.from 1#u32) = Result.ok (some v1) := by
    rw [fromU64U32_eq 1#u32 1#u64 rfl]
    exact table_get_slot_hit nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts2 1#u64 v1
      hsorts2_len hsorts2_shift hsorts2_ne0 (tableWordsVal_ne_empty_of_lt (by scalar_tac))
      (by simp only [hsorts2_slots]; rw [List.getElem_set_self])
  obtain ⟨consts1, -, -, heval1⟩ :=
    quietEval_engine_eval_sort1_hit en3 1#u32 v1 (packedSort 1#u32)
      (by simp [en3, en2, en1, en_start, hpk0]; omega)
      (by simp [en3, en2, en1, en_start, hpk0, hp1]) hk1 hun_1
      (by simp [en3, en2, en1, henvs_at0])
      (by simp [en3, en2, en1, en_start, hconsts0, hcon_s0])
      (by simp [en3, en2, en1, en_start, hconsts0, hcon_len0])
      (by simp [en3, en2, en1, en_start, hconsts0, hcon_lim0])
      himp_hit1 (nbe_engine_sort_hit en3 1#u32 v1 hsorts2_get1) hregion
      (by
        have hc : UScalar.cast .Usize 1#u32 = 1#usize := cast_u32_to_usize_eq rfl
        rw [hc]; simp [en3, en2, en1, en_start, ht0]; exact hpacked_bl)
  let en4 : nbe.Engine := { en3 with s := { en3.s with consts := consts1 } }
  have hchk_val : QuietEval tls (Body.Kernel.nbe.Engine.check_value en2 0#u32 1#u32) (.Ok true, en4) := by
    unfold Body.Kernel.nbe.Engine.check_value
    apply QuietEval.bind (QuietEval.lift (v := engineView en2) (engine_view_eq en2))
    apply QuietEval.bind (quietEval_view_packed_hit (engineView en2) 0#u32 (packedSort 0#u32)
      (by simp [engineView, en2, en1, en_start, hpk0]; omega) (by simp [engineView, en2, en1, en_start, hpk0, hp0]))
    apply QuietEval.bind (QuietEval.lift (v := scope_backend.PackedKind.Sort) hk0)
    apply QuietEval.bind (QuietEval.lift (v := true) (packedKind_ne_ok .Sort .Lam (by intro hc; cases hc)))
    apply QuietEval.bind (a := Sum.inl ())
    · rw [dite_eq_left rfl]; exact QuietEval.lift rfl
    · apply QuietEval.bind hinfer0
      apply QuietEval.bind heval1
      exact quietEval_engine_conv_types_eq en4 v1
  have hchk_typed : QuietEval tls (Body.Kernel.check.check_typed en_start (envDeclDef 1#u32) (some 0#u32) false) (.Ok (), en4) := by
    unfold Body.Kernel.check.check_typed Body.Kernel.nbe.Engine.check_decl_type
      Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Generated.Bodies.L022_0
    apply QuietEval.bind (a := (.Ok 2#u32, en2))
    · apply QuietEval.bind htel
      exact QuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift (v := core.result.Result.Ok 2#u32) (by
        unfold core.result.Result.map_err; rfl))
      dsimp only
      apply QuietEval.bind (a := Sum.inl en2)
      · rw [dite_eq_right (by decide)]; exact QuietEval.lift rfl
      · apply QuietEval.bind (a := (.Ok true, en4))
        · unfold Body.Kernel.nbe.Engine.check_decl_value
            Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Generated.Bodies.L022_0
          apply QuietEval.bind hchk_val
          exact QuietEval.lift rfl
        · apply QuietEval.bind (QuietEval.lift (v := Sum.inr (.Ok (), en4)) (by simp))
          exact QuietEval.lift rfl
  refine ⟨en4.s, ?_⟩
  unfold Body.Kernel.check.check_declaration
  apply QuietEval.bind (QuietEval.lift (v := false) (by unfold initContext synthetic.Context.impl.live; rfl))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (t, en4.s, .Ok ()))
  · rw [Body.Kernel.check.check_declaration_loop.eq_body]
    apply QuietEval.ofMutual
    dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := { packed := t.scope.packed.base, extra := t.scope.extra.base }) hfr)
    apply MQuietEval.bind (MQuietEval.lift (v := alloc.vec.Vec.new U32) hcl_params)
    apply MQuietEval.bind (MQuietEval.ofBody hen0_eval)
    apply MQuietEval.bind (MQuietEval.lift (v := { en0 with native := nbe.Native.OnDemand }) (by
      unfold nbe.Engine.native_on_demand; rfl))
    apply MQuietEval.bind (MQuietEval.lift (v := 0#u32) (by
      unfold witnessLimits limits.Limits.impl.max_rec_depth; rfl))
    apply MQuietEval.bind (MQuietEval.lift (v := { en0 with native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT }) (by
      unfold nbe.Engine.limit_recursion limits.recursion_limit; simp [bind_ok]))
    apply MQuietEval.bind (MQuietEval.lift (v := b0) (by unfold limits.Budget.from; rfl))
    apply MQuietEval.bind (MQuietEval.lift (v := { en0 with
      native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT, budget := { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none },
      region_at := core.num.Usize.saturating_add (alloc.vec.Vec.len en0.s.vals) nbe.region.REGION_TRIGGER }) (by
        unfold nbe.Engine.start_attempt limits.Budget.is_limited
        simp only [b0, witnessLimits, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]))
    apply MQuietEval.bind (MQuietEval.ofBody hchk_typed)
    apply MQuietEval.bind (MQuietEval.lift (v := core.result.Result.Ok ()) (by
      unfold limits.Budget.finish; simp [en4, en3, en2, en1, en_start, b0]))
    apply MQuietEval.bind (MQuietEval.lift (v := none) (by
      unfold nbe.Engine.impl.wanted; simp [en4, en3, en2, en1, en_start, hwant0]))
    apply MQuietEval.bind (MQuietEval.lift (v := (t, en4.s)) (by
      unfold nbe.Engine.into_parts; simp [en4, en3, en2, en1, en_start, ht0]))
    exact MQuietEval.lift rfl
  · apply QuietEval.bind (QuietEval.lift (v := core.result.Result.Ok ()) rfl)
    exact QuietEval.lift rfl

/-! ### Bad-path `check_declaration` (`def D : Prop := Prop`) -/

private def polyConst (k : U32) : alloc.vec.Vec (Option U32 × U32) :=
  alloc.slice.Slice.into_vec (Array.make 1#usize (List.cons (none, k) List.nil) (by simp)).to_slice

private theorem polyConst_val (k : U32) : (polyConst k).val = List.cons (none, k) List.nil := by
  unfold polyConst alloc.slice.Slice.into_vec Std.Array.to_slice Array.make; rfl

theorem quietEval_verified_universe_normalize_0 {p : Nat} {tls : ThreadLocal p}
    (choices : Slice (U32 × Bool)) :
    QuietEval tls (Body.Kernel.verified_universe.normalize univArena2 0#u32 choices)
      (some (.Ok (polyConst 0#u32))) := by
  rw [Body.Kernel.verified_universe.normalize.eq_body]
  apply QuietEval.ofMutual
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_try_get_emptyBase_tail_L000_12 univArena2 0#usize .Zero rfl (by
    unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref])))
  exact MQuietEval.lift (by
    simp only [lift, bind_ok]
    exact congrArg Result.ok (congrArg some (congrArg core.result.Result.Ok
      (alloc.vec.Vec.ext _ _ (by rw [polyConst_val]; rfl)))))

theorem quietEval_verified_universe_normalize_1 {p : Nat} {tls : ThreadLocal p}
    (choices : Slice (U32 × Bool)) :
    QuietEval tls (Body.Kernel.verified_universe.normalize univArena2 1#u32 choices)
      (some (.Ok (polyConst 1#u32))) := by
  rw [Body.Kernel.verified_universe.normalize.eq_body]
  apply QuietEval.ofMutual
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_try_get_emptyBase_tail_L000_12 univArena2 1#usize (.Succ 0#u32) rfl (by
    unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref])))
  dsimp only
  rw [dite_eq_right (show ¬ (0#u32 >= 1#u32) by scalar_tac)]
  apply MQuietEval.bind (a := some (.Ok (polyConst 0#u32)))
  · apply MQuietEval.call
    rw [← Body.Kernel.verified_universe.normalize.eq_body]
    exact quietEval_verified_universe_normalize_0 choices
  · exact MQuietEval.lift (by
      change (do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut (polyConst 0#u32))
        let (o2, s1) ← verified_universe.increment s
        match o2 with
        | some _ => Result.ok (some (core.result.Result.Ok (deref_mut_back s1)))
        | none => Result.ok none) = _
      simp only [lift, Bind.bind, bind_ok]
      have hinc : verified_universe.increment (alloc.vec.Vec.deref_mut (polyConst 0#u32)).1 =
          Result.ok (some (), (polyConst 1#u32).slice) := by
        unfold verified_universe.increment
        rw [verified_universe.increment_loop.eq_1]
        have hsl : ∀ k : U32, ((polyConst k).slice).val = List.cons (none, k) List.nil := fun k => by
          unfold alloc.vec.Vec.slice; exact polyConst_val k
        have hlen : Slice.len (alloc.vec.Vec.deref_mut (polyConst 0#u32)).1 = 1#usize := by
          apply uscalar_eq_of_val; simp [Slice.len, alloc.vec.Vec.deref_mut, hsl]
        rw [hlen, ite_eq_left (show 0#usize < 1#usize by scalar_tac)]
        have hidx : Slice.index_usize (alloc.vec.Vec.deref_mut (polyConst 0#u32)).1 0#usize = Result.ok (none, 0#u32) := by
          unfold Slice.index_usize alloc.vec.Vec.deref_mut; simp [hsl]
        rw [hidx, bind_ok]
        have hadd : U32.checked_add 0#u32 1#u32 = some 1#u32 := by
          have hsp := U32.checked_add_bv_spec 0#u32 1#u32
          cases hc : U32.checked_add 0#u32 1#u32 with
          | none => rw [hc] at hsp; scalar_tac
          | some v => rw [hc] at hsp; exact congrArg some (uscalar_eq_of_val (by scalar_tac))
        have hupd : Slice.update (alloc.vec.Vec.deref_mut (polyConst 0#u32)).1 0#usize (none, 1#u32) =
            Result.ok (polyConst 1#u32).slice := by
          unfold Slice.update alloc.vec.Vec.deref_mut
          have hget : ((polyConst 0#u32).slice).val[(0#usize).val]? = some (none, 0#u32) := by
            rw [hsl]; rfl
          change (match ((polyConst 0#u32).slice).val[(0#usize).val]? with
            | none => Result.fail Error.arrayOutOfBounds
            | some _ => Result.ok (Slice.from (((polyConst 0#u32).slice).val.set (0#usize).val (none, 1#u32)) _)) = _
          rw [hget]
          apply congrArg Result.ok
          apply Slice.ext
          change ((polyConst 0#u32).slice).val.set 0 (none, 1#u32) = ((polyConst 1#u32).slice).val
          rw [hsl, hsl]; rfl
        have hinc1 : Usize.wrapping_add 0#usize 1#usize = 1#usize := usize_wrapping_add_eq (by scalar_tac)
        have hlen2 : Slice.len (polyConst 1#u32).slice = 1#usize := by
          apply uscalar_eq_of_val; unfold Slice.len; rw [Usize.ofNatCore_val_eq, hsl]; rfl
        have htail : (do
            let o ← lift (U32.checked_add 0#u32 1#u32)
            match o with
            | some val => do
              let s ← Slice.update (alloc.vec.Vec.deref_mut (polyConst 0#u32)).1 0#usize (none, val)
              let index1 ← lift (Usize.wrapping_add 0#usize 1#usize)
              verified_universe.increment_loop s index1
            | none => Result.ok (none, (alloc.vec.Vec.deref_mut (polyConst 0#u32)).1)) =
            Result.ok (some (), (polyConst 1#u32).slice) := by
          rw [hadd, lift, bind_ok]; dsimp only
          rw [hupd, bind_ok, hinc1, lift, bind_ok]
          rw [verified_universe.increment_loop.eq_1, hlen2, ite_eq_right (show ¬ (1#usize < 1#usize) by scalar_tac)]
        exact (bind_ok (none, 0#u32) _).trans htail
      rw [hinc, bind_ok]
      exact congrArg Result.ok (congrArg some (congrArg core.result.Result.Ok
        (alloc.vec.Vec.ext _ _ rfl))))

theorem quietEval_verified_universe_equivalent_1_0 {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.verified_universe.equivalent univArena2 1#u32 0#u32) false := by
  unfold Body.Kernel.verified_universe.equivalent Body.Kernel.verified_universe.less_or_equal
  apply QuietEval.bind (a := false)
  · rw [Body.Kernel.verified_universe.compare.eq_body]
    apply QuietEval.ofMutual
    dsimp only
    rw [dite_eq_right (show ¬ (1#u32 = 0#u32) by decide)]
    apply MQuietEval.bind (MQuietEval.ofBody (quietEval_verified_universe_normalize_1 _))
    apply MQuietEval.bind (MQuietEval.ofBody (quietEval_verified_universe_normalize_0 _))
    apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr false) (by
      have hple : verified_level.polynomial_le (polyConst 1#u32) (polyConst 0#u32) 0#usize = Result.ok false := by
        rw [verified_level.polynomial_le.eq_1]
        have hlen1 : alloc.vec.Vec.len (polyConst 1#u32) = 1#usize := by
          apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, polyConst_val]
        rw [hlen1, ite_eq_right (show ¬ (0#usize = 1#usize) by decide)]
        rw [vec_index_ok (polyConst 1#u32) 0#usize (by simp [polyConst_val]), bind_ok]
        have hat1 : (polyConst 1#u32).val[(0#usize).val]'(by simp [polyConst_val]) = (none, 1#u32) := by
          simp [polyConst_val]
        rw [hat1]
        have hdom : verified_level.has_dominator none 1#u32 (polyConst 0#u32) 0#usize = Result.ok false := by
          rw [verified_level.has_dominator.eq_1]
          have hlen0 : alloc.vec.Vec.len (polyConst 0#u32) = 1#usize := by
            apply uscalar_eq_of_val; simp [alloc.vec.Vec.len, polyConst_val]
          rw [hlen0, ite_eq_right (show ¬ (0#usize = 1#usize) by decide)]
          rw [vec_index_ok (polyConst 0#u32) 0#usize (by simp [polyConst_val]), bind_ok]
          have hat0 : (polyConst 0#u32).val[(0#usize).val]'(by simp [polyConst_val]) = (none, 0#u32) := by
            simp [polyConst_val]
          rw [hat0]
          change (do
            let b ← verified_level.monomial_le none 1#u32 none 0#u32
            if b = true then Result.ok true
            else do
              let i1 ← lift (Usize.wrapping_add 0#usize 1#usize)
              verified_level.has_dominator none 1#u32 (polyConst 0#u32) i1) = _
          have hmono : verified_level.monomial_le none 1#u32 none 0#u32 = Result.ok false := by
            unfold verified_level.monomial_le; rw [ite_eq_right (show ¬ (1#u32 <= 0#u32) by scalar_tac)]
          rw [hmono]; simp only [Bind.bind, bind_ok, Bool.false_eq_true, ↓reduceIte]
          have hinc1 : Usize.wrapping_add 0#usize 1#usize = 1#usize := usize_wrapping_add_eq (by scalar_tac)
          rw [hinc1]; simp only [lift, bind_ok]
          rw [verified_level.has_dominator.eq_1, hlen0, ite_eq_left rfl]
        change (do
          let head ← verified_level.has_dominator none 1#u32 (polyConst 0#u32) 0#usize
          if head = true then do
            let i1 ← lift (Usize.wrapping_add 0#usize 1#usize)
            verified_level.polynomial_le (polyConst 1#u32) (polyConst 0#u32) i1
          else Result.ok false) = _
        rw [hdom]; simp only [Bind.bind, bind_ok, Bool.false_eq_true, ↓reduceIte]
      dsimp only; rw [hple]; simp only [bind_ok]))
    exact MQuietEval.lift rfl
  · rw [dite_eq_right (by decide)]; exact QuietEval.lift rfl

theorem quietEval_engine_level_eq_1_0 {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine)
    (hu : en.s.u = universes2)
    (hleq : en.s.level_eqs = emptyHashMap (U32 × U32) Bool) :
    ∃ hm : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      QuietEval tls (Body.Kernel.nbe.Engine.level_eq en 1#u32 0#u32)
        (false, { en with s := { en.s with level_eqs := hm } }) := by
  have hmin : core.cmp.impls.OrdU32.min 1#u32 0#u32 = 0#u32 := by
    unfold core.cmp.impls.OrdU32.min; exact uscalar_eq_of_val (by simp)
  have hmax : core.cmp.impls.OrdU32.max 1#u32 0#u32 = 1#u32 := by
    unfold core.cmp.impls.OrdU32.max; rw [ite_eq_left (by scalar_tac)]
  have hget : std.collections.hash.map.HashMap.get
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      en.s.level_eqs (0#u32, 1#u32) = Result.ok none := by
    rw [hleq]; simp [emptyHashMap, std.collections.hash.map.HashMap.get,
      KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
  let hm := singletonHashMap (0#u32, 1#u32) false
  have hins : std.collections.hash.map.HashMap.insert
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      en.s.level_eqs (0#u32, 1#u32) false = Result.ok (none, hm) := by
    rw [hleq]
    unfold std.collections.hash.map.HashMap.insert hm singletonHashMap putHashMap emptyHashMap
    simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.put,
      KernelModel.FiniteMap.erase, List.filter_nil, bind_ok]
    rw [withContents_eq _ _ _, bind_ok]; rfl
  refine ⟨hm, ?_⟩
  unfold Body.Kernel.nbe.Engine.level_eq
  rw [dite_eq_right (show ¬ (1#u32 = 0#u32) by decide)]
  apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by simp only [lift, hmin]))
  apply QuietEval.bind (QuietEval.lift (v := 1#u32) (by simp only [lift, hmax]))
  apply QuietEval.bind (QuietEval.lift (v := none) hget)
  apply QuietEval.bind (a := false)
  · unfold Body.Kernel.term.Universes.level_eq
    rw [hu]; exact quietEval_verified_universe_equivalent_1_0
  · exact QuietEval.lift (by
      change (do
        let (_, hm') ← std.collections.hash.map.HashMap.insert _ _ _ en.s.level_eqs (0#u32, 1#u32) false
        Result.ok (false, { en with s := { en.s with level_eqs := hm' } })) = _
      rw [hins]; simp only [Bind.bind, bind_ok])

theorem quietEval_engine_charge_probe_ok {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine)
    (hleft : en.budget.left = core.num.U64.MAX)
    (hnever : Flag.ofCell (p := p) en.budget.cancel.flag.cell = some .never)
    (hprobe : en.probe = none) :
    QuietEval tls (Body.Kernel.nbe.Engine.charge_probe en) (.Ok (), en) := by
  unfold Body.Kernel.nbe.Engine.charge_probe Body.Kernel.nbe.Engine.heartbeat Body.Kernel.limits.Budget.beat
  apply QuietEval.bind (a := (.Ok (), en))
  · apply QuietEval.bind (a := (.Ok (), en.budget))
    · apply QuietEval.bind (a := (false, en.budget.cancel))
      · apply QuietEval.bind (QuietEval.read_atomicBoolLoad_never _ hnever)
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by
          have hmax : en.budget.left = 18446744073709551615#u64 := by
            rw [hleft]; unfold core.num.U64.MAX; decide
          cases hb : en.budget with
          | mk left cancel reached =>
            simp only [hb] at hmax; subst hmax; rfl)
    · exact QuietEval.lift rfl
  · exact QuietEval.lift (by
      change (match en.probe with | none => Result.ok (core.result.Result.Ok (), en) | some _ => _) = _
      rw [hprobe])

theorem quietEval_engine_eval_sort0_bad {p : Nat} {tls : ThreadLocal p}
    (en en1 : nbe.Engine) (e : U32) (v0 : nbe.V)
    (pn : scope_backend.PackedNode)
    (hlen : e.val < en.packed.val.length)
    (hat : en.packed.val[e.val]'hlen = pn)
    (hkind : scope_backend.PackedNode.impl.kind pn = Result.ok .Sort)
    (hunary : scope_backend.PackedNode.unary pn = Result.ok 0#u32)
    (hprop : en.s.prop_val = nbe.UNUSED)
    (hregion : en1.region = none)
    (hsort : nbe.Engine.sort en 0#u32 = Result.ok (v0, en1)) :
    QuietEval tls (Body.Kernel.nbe.Engine.eval en nbe.ROOT e)
      (.Ok v0, { en1 with s := { en1.s with prop_val := v0 } }) := by
  have hne_prop : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV en.s.prop_val nbe.UNUSED = Result.ok false := by
    rw [hprop]
    have heq : nbe.V.Insts.CoreCmpPartialEqV.eq nbe.UNUSED nbe.UNUSED = Result.ok true := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq; simp
    have hspec := core.cmp.PartialEq.ne.trait_default.spec nbe.V.Insts.CoreCmpPartialEqV nbe.UNUSED nbe.UNUSED
    have h0 : Result.ok true ⦃ fun b' => b' = true ↔ nbe.UNUSED = nbe.UNUSED ⦄ := (WP.spec_ok true).mpr (by simp)
    rw [← heq] at h0
    have h1 := hspec h0
    cases hc : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV nbe.UNUSED nbe.UNUSED with
    | ret r =>
      change _ = Result.ok r at hc; rw [hc] at h1
      have hr := (WP.spec_ok r).mp h1
      have hrf : r = false := by simpa using hr
      subst hrf; rfl
    | vis e k => rw [hc] at h1; exact False.elim ((WP.spec_vis e k).mp h1)
    | div => rw [hc] at h1; exact False.elim (WP.spec_div.mp h1)
  rw [Body.Kernel.nbe.Engine.eval.eq_body]
  apply QuietEval.ofMutual
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.eval.member (en, nbe.ROOT, e)) _
  unfold Body.Kernel.nbe.Engine.eval.member
  apply MQuietEval.bind (MQuietEval.lift (v := engineView en) (engine_view_eq en))
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_view_packed_hit (engineView en) e pn hlen hat))
  apply MQuietEval.bind (MQuietEval.lift (v := scope_backend.PackedKind.Sort) hkind)
  apply MQuietEval.call
  apply QuietEval.ofMutual
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.eval_leaf.member (en, nbe.ROOT, e, pn)) _
  unfold Body.Kernel.nbe.Engine.eval_leaf.member
  apply MQuietEval.bind (MQuietEval.lift (v := scope_backend.PackedKind.Sort) hkind)
  apply MQuietEval.bind (MQuietEval.lift (v := 0#u32) hunary)
  rw [dite_eq_left rfl]
  exact MQuietEval.lift (by
    change (do
      let b ← core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV en.s.prop_val nbe.UNUSED
      if b = true then Result.ok (core.result.Result.Ok en.s.prop_val, en)
      else do
        let (v, self1) ← en.sort 0#u32
        let b1 ← nbe.region.Engine.in_region self1
        if b1 then Result.ok (core.result.Result.Ok v, self1)
        else
          Result.ok (core.result.Result.Ok v, { self1 with s := { self1.s with prop_val := v } })) = _
    rw [hne_prop]; simp only [Bind.bind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [hsort]; simp [bind_ok, nbe.region.Engine.in_region, hregion, core.option.Option.is_some])

theorem quietEval_engine_same_closure_sorts {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (x y : nbe.V) (lx ly : U32)
    (hxlen : x.val < en.s.vals.val.length)
    (hylen : y.val < en.s.vals.val.length)
    (hx : en.s.vals.val[x.val]'hxlen = { val := nbe.Val.Sort lx, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hy : en.s.vals.val[y.val]'hylen = { val := nbe.Val.Sort ly, whnf_or_domain := nbe.NONE, red := nbe.NONE }) :
    QuietEval tls (Body.Kernel.nbe.Engine.same_closure en x y) (.Ok false, en) := by
  unfold Body.Kernel.nbe.Engine.same_closure
  apply QuietEval.bind (QuietEval.lift (v := engineView en) (engine_view_eq en))
  apply QuietEval.bind (QuietEval.lift (v := nbe.Val.Sort lx) (nbe_view_val_eq (engineView en) x _ hxlen hx))
  apply QuietEval.bind (QuietEval.lift (v := engineView en) (engine_view_eq en))
  apply QuietEval.bind (QuietEval.lift (v := nbe.Val.Sort ly) (nbe_view_val_eq (engineView en) y _ hylen hy))
  apply QuietEval.bind (QuietEval.lift (v := Sum.inr (core.result.Result.Ok false, en)) rfl)
  exact QuietEval.lift rfl

private theorem conv_loop_single_unequal
    (en : nbe.Engine) (hm : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hregion : en.region = none)
    (key : U64) (t1 : table.Table Unit)
    (hun_idx : Array.index_usize en.s.unequal 0#usize = Result.ok (en.s.unequal.val[0]'(by simp)))
    (hins_unq : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault
        (en.s.unequal.val[0]'(by simp)) key () = Result.ok t1) :
    (do
      let iter ← smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
        (ArrayT4.Insts.SmallvecArray U64) (smallvec.SmallVec.mk (alloc.vec.Vec.from (List.cons key List.nil) (by simp; scalar_tac)))
      let e1 ← nbe.Engine.conv_loop iter { en with s := { en.s with level_eqs := hm } } 0#usize false
      Result.ok ((core.result.Result.Ok false : core.result.Result Bool nbe.Fail), e1)) =
    Result.ok ((core.result.Result.Ok false : core.result.Result Bool nbe.Fail),
      { en with s := { en.s with level_eqs := hm, unequal := en.s.unequal.set 0#usize t1 } }) := by
  have hinto : smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
      (ArrayT4.Insts.SmallvecArray U64) (smallvec.SmallVec.mk (alloc.vec.Vec.from (List.cons key List.nil) (by simp; scalar_tac))) =
      Result.ok ⟨List.cons key List.nil⟩ := rfl
  rw [hinto]; simp only [bind_ok]
  have hloop : nbe.Engine.conv_loop ⟨List.cons key List.nil⟩
      { en with s := { en.s with level_eqs := hm } } 0#usize false =
      Result.ok { en with s := { en.s with level_eqs := hm, unequal := en.s.unequal.set 0#usize t1 } } := by
    rw [nbe.Engine.conv_loop.eq_1]
    have hnext1 : smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        (ArrayT4.Insts.SmallvecArray U64) ⟨List.cons key List.nil⟩ = Result.ok (some key, ⟨List.nil⟩) := rfl
    rw [hnext1, bind_ok]
    dsimp only
    simp only [uncurry, nbe.region.Engine.insert_conv_verdict, hregion, Bool.false_eq_true, ↓reduceIte]
    have him : Array.index_mut_usize en.s.unequal 0#usize =
        Result.ok (en.s.unequal.val[0]'(by simp), en.s.unequal.set 0#usize) := by
      unfold Array.index_mut_usize; rw [hun_idx]; simp only [Bind.bind, bind_ok]
    rw [him]; simp only [uncurry, bind_ok]
    rw [hins_unq]; simp only [bind_ok]
    rw [nbe.Engine.conv_loop.eq_1]
    have hnext2 : smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        (ArrayT4.Insts.SmallvecArray U64) ⟨List.nil⟩ = Result.ok (none, ⟨List.nil⟩) := rfl
    rw [hnext2]; simp only [bind_ok]; rfl
  rw [hloop, bind_ok]

private theorem mquietEval_conv_step_sort1_sort0 {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (x y : nbe.V)
    (hm : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hxlen : x.val < en.s.vals.val.length)
    (hylen : y.val < en.s.vals.val.length)
    (hx : en.s.vals.val[x.val]'hxlen = { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hy : en.s.vals.val[y.val]'hylen = { val := nbe.Val.Sort 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hleq_eval : QuietEval tls (Body.Kernel.nbe.Engine.level_eq { en with depth := 1#u32 } 1#u32 0#u32)
      (false, { en with depth := 1#u32, s := { en.s with level_eqs := hm } })) :
    MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
      (MBody.call Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index
        ((x, y, false), { en with depth := 1#u32 }))
      (.Ok (nbe.Step.Done false), { en with depth := 1#u32, s := { en.s with level_eqs := hm } }) := by
  apply MQuietEval.call
  apply QuietEval.ofMutual_eq (scoped_whnf_members_conv_closure _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member
      ((x, y, false), { en with depth := 1#u32 })) _
  unfold Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member
  apply MQuietEval.call
  apply QuietEval.ofMutual_eq (scoped_whnf_members_conv_step _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.conv_step.member ({ en with depth := 1#u32 }, x, y, false)) _
  unfold Body.Kernel.nbe.Engine.conv_step.member
  apply MQuietEval.bind (MQuietEval.lift (v := engineView { en with depth := 1#u32 }) (engine_view_eq _))
  apply MQuietEval.bind (MQuietEval.lift (v := nbe.Val.Sort 1#u32) (nbe_view_val_eq (engineView { en with depth := 1#u32 }) x _ hxlen hx))
  apply MQuietEval.bind (MQuietEval.lift (v := engineView { en with depth := 1#u32 }) (engine_view_eq _))
  apply MQuietEval.bind (MQuietEval.lift (v := nbe.Val.Sort 0#u32) (nbe_view_val_eq (engineView { en with depth := 1#u32 }) y _ hylen hy))
  apply MQuietEval.bind (a := Sum.inr (.Ok (nbe.Step.Done false), { en with depth := 1#u32, s := { en.s with level_eqs := hm } }))
  · apply MQuietEval.bind (MQuietEval.ofBody hleq_eval)
    exact MQuietEval.lift rfl
  · exact MQuietEval.lift rfl

private theorem mquietEval_conv_inner_loop0_sort1_sort0 {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (x y : nbe.V)
    (hregion : en.region = none)
    (hm : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (sv0 sv1 : smallvec.SmallVec (Array U64 4#usize) U64) (key : U64)
    (hxlen : x.val < en.s.vals.val.length)
    (hylen : y.val < en.s.vals.val.length)
    (hx : en.s.vals.val[x.val]'hxlen = { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hy : en.s.vals.val[y.val]'hylen = { val := nbe.Val.Sort 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hdepth : en.depth = 0#u32)
    (hdlim : en.depth_limit = nbe.DEPTH_LIMIT)
    (hleft : en.budget.left = core.num.U64.MAX)
    (hnever : Flag.ofCell (p := p) en.budget.cancel.flag.cell = some .never)
    (hprobe : en.probe = none)
    (hbeq : nbe.V.Insts.CoreCmpPartialEqV.eq x y = Result.ok false)
    (hlt_ok : core.cmp.PartialOrd.lt.trait_default nbe.V.Insts.CoreCmpPartialOrdV x y = Result.ok true)
    (hkey : key = tablePackVal x y)
    (heq_idx : Array.index_usize en.s.equal 0#usize = Result.ok (en.s.equal.val[0]'(by simp)))
    (heq_get : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault (en.s.equal.val[0]'(by simp)) key = Result.ok none)
    (hun_idx : Array.index_usize en.s.unequal 0#usize = Result.ok (en.s.unequal.val[0]'(by simp)))
    (hun_get : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault (en.s.unequal.val[0]'(by simp)) key = Result.ok none)
    (hsv_len : smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U64) sv0 = Result.ok 0#usize)
    (hsv_push : smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray U64) sv0 key = Result.ok sv1)
    (hleq_eval : QuietEval tls (Body.Kernel.nbe.Engine.level_eq { en with depth := 1#u32 } 1#u32 0#u32)
      (false, { en with depth := 1#u32, s := { en.s with level_eqs := hm } })) :
    MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
      (MBody.call Body.Kernel.nbe.Engine.conv_inner_loop0.index (en, x, y, 0#usize, false, sv0, alloc.vec.Vec.len en.s.vals, false, en.env, en.context))
      (.Ok false, { en with s := { en.s with level_eqs := hm } }, false, sv1) := by
  subst hkey
  apply MQuietEval.call
  apply QuietEval.ofMutual_eq (scoped_whnf_members_conv_inner_loop0 _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.conv_inner_loop0.member (en, x, y, 0#usize, false, sv0, alloc.vec.Vec.len en.s.vals, false, en.env, en.context)) _
  unfold Body.Kernel.nbe.Engine.conv_inner_loop0.member
  apply MQuietEval.bind (MQuietEval.lift (v := false) hbeq)
  rw [dite_eq_right (show ¬ (false = true) by decide)]
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_engine_same_closure_sorts en x y 1#u32 0#u32 hxlen hylen hx hy))
  dsimp only
  rw [dite_eq_right (show ¬ (false = true) by decide)]
  apply MQuietEval.bind (MQuietEval.ofBody (quietEval_engine_charge_probe_ok en hleft hnever hprobe))
  dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := (en, x, y, sv0)) rfl)
  apply MQuietEval.bind (MQuietEval.lift (v := true) hlt_ok)
  apply MQuietEval.bind (MQuietEval.lift (v := tablePackVal x y) (by simp only [↓reduceIte]; exact table_pack_eq x y))
  apply MQuietEval.bind (MQuietEval.lift (v := false) (by
    simp [nbe.region.Engine.is_equal, hregion, heq_idx, bind_ok, heq_get, core.option.Option.is_some]))
  rw [dite_eq_right (show ¬ (false = true) by decide)]
  apply MQuietEval.bind (MQuietEval.lift (v := false) (by
    simp [nbe.region.Engine.is_unequal, hregion, hun_idx, bind_ok, hun_get, core.option.Option.is_some]))
  rw [dite_eq_right (show ¬ (false = true) by decide)]
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) hsv_len)
  apply MQuietEval.bind (MQuietEval.lift (v := sv1) (by
    simp only [show 0#usize < nbe.CONV_VISITED_LIMIT by unfold nbe.CONV_VISITED_LIMIT; scalar_tac, ↓reduceIte]
    exact hsv_push))
  apply MQuietEval.bind (a := (.Ok (nbe.Step.Done false), { en with s := { en.s with level_eqs := hm } }))
  · apply MQuietEval.bind (MQuietEval.lift (v := 1#u32) (by
      simp only [lift, hdepth]
      exact congrArg Result.ok (by unfold U32.wrapping_add UScalar.wrapping_add; decide)))
    split
    · rename_i hc; rw [hdlim] at hc; unfold nbe.DEPTH_LIMIT at hc; scalar_tac
    apply MQuietEval.bind (a := (.Ok (nbe.Step.Done false), { en with depth := 1#u32, s := { en.s with level_eqs := hm } }))
    · exact mquietEval_conv_step_sort1_sort0 en x y hm hxlen hylen hx hy hleq_eval
    · exact MQuietEval.lift (by
        change (do
          let i1 ← lift (U32.wrapping_sub 1#u32 1#u32)
          Result.ok (core.result.Result.Ok (nbe.Step.Done false),
            { en with depth := i1, s := { en.s with level_eqs := hm } })) = _
        have hsub : U32.wrapping_sub 1#u32 1#u32 = en.depth := by
          rw [hdepth]; unfold U32.wrapping_sub UScalar.wrapping_sub; decide
        simp only [lift, hsub, Bind.bind, bind_ok])
  · dsimp only
    exact MQuietEval.bind (MQuietEval.lift rfl) (MQuietEval.lift rfl)


theorem quietEval_engine_conv_types_sort1_sort0 {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (x y : nbe.V)
    (hregion : en.region = none)
    (hlt : x < y)
    (hxlen : x.val < en.s.vals.val.length)
    (hylen : y.val < en.s.vals.val.length)
    (hx : en.s.vals.val[x.val]'hxlen = { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hy : en.s.vals.val[y.val]'hylen = { val := nbe.Val.Sort 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hu : en.s.u = universes2)
    (hleq : en.s.level_eqs = emptyHashMap (U32 × U32) Bool)
    (heager : en.eager = false)
    (hdepth : en.depth = 0#u32)
    (hdlim : en.depth_limit = nbe.DEPTH_LIMIT)
    (hleft : en.budget.left = core.num.U64.MAX)
    (hnever : Flag.ofCell (p := p) en.budget.cancel.flag.cell = some .never)
    (hprobe : en.probe = none)
    (heq0 : (en.s.equal.val[0]'(by simp)).len = 0#usize)
    (hun0 : (en.s.unequal.val[0]'(by simp)).len = 0#usize)
    (huns0 : (en.s.unequal.val[0]'(by simp)).slots.val = [])
    (hunl0 : (en.s.unequal.val[0]'(by simp)).limit = 0#usize) :
    ∃ hm unq,
      QuietEval tls (Body.Kernel.nbe.Engine.conv_types en x y)
        (.Ok false, { en with s := { en.s with level_eqs := hm, unequal := unq } }) := by
  have hne_xy : x ≠ y := by intro heq; subst heq; exact absurd hlt (by scalar_tac)
  have hbeq : nbe.V.Insts.CoreCmpPartialEqV.eq x y = Result.ok false := by
    unfold nbe.V.Insts.CoreCmpPartialEqV.eq; simp [hne_xy]
  have hlt_ok : core.cmp.PartialOrd.lt.trait_default nbe.V.Insts.CoreCmpPartialOrdV x y = Result.ok true := by
    have hcmp : nbe.V.Insts.CoreCmpOrd.cmp x y = Result.ok Ordering.lt := by
      unfold nbe.V.Insts.CoreCmpOrd.cmp core.cmp.impls.OrdU32.cmp
      simp [compare, compareOfLessAndEq, show x.val < y.val by scalar_tac]
    unfold core.cmp.PartialOrd.lt.trait_default core.cmp.PartialOrd.lt.default core.cmp.PartialOrd.lt_body
      nbe.V.Insts.CoreCmpPartialOrdV nbe.V.Insts.CoreCmpPartialOrdV.partial_cmp
    simp only [hcmp, Bind.bind, bind_ok]; rfl
  let key : U64 := tablePackVal x y
  let sv0 : smallvec.SmallVec (Array U64 4#usize) U64 := smallvec.SmallVec.mk (alloc.vec.Vec.new U64)
  have hsv_new : smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U64) = Result.ok sv0 := rfl
  let sv1 : smallvec.SmallVec (Array U64 4#usize) U64 :=
    smallvec.SmallVec.mk (alloc.vec.Vec.from (List.cons key List.nil) (by simp; scalar_tac))
  have hsv_len : smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U64) sv0 = Result.ok 0#usize := rfl
  have hsv_push : smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray U64) sv0 key = Result.ok sv1 := by
    unfold smallvec.SmallVec.push sv0 sv1
    rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
    exact congrArg Result.ok (congrArg smallvec.SmallVec.mk (alloc.vec.Vec.ext _ _ rfl))
  have heq_idx : Array.index_usize en.s.equal 0#usize = Result.ok (en.s.equal.val[0]'(by simp)) := by
    unfold Array.index_usize; simp
  have hun_idx : Array.index_usize en.s.unequal 0#usize = Result.ok (en.s.unequal.val[0]'(by simp)) := by
    unfold Array.index_usize; simp
  have heq_get : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault
      (en.s.equal.val[0]'(by simp)) key = Result.ok none := by
    unfold table.Table.get; simp [heq0]
  have hun_get : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault
      (en.s.unequal.val[0]'(by simp)) key = Result.ok none := by
    unfold table.Table.get; simp [hun0]
  obtain ⟨hm, hleq_eval⟩ := quietEval_engine_level_eq_1_0 { en with depth := 1#u32 } hu hleq
  obtain ⟨t1, hins_unq, -, -, -, -, -, -⟩ :=
    table_empty_insert_ok (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault
      (en.s.unequal.val[0]'(by simp)) (fun _ => rfl) huns0 hun0 hunl0 key ()
  let unq : Array (table.Table Unit) 2#usize := en.s.unequal.set 0#usize t1
  refine ⟨hm, unq, ?_⟩
  rw [Body.Kernel.nbe.Engine.conv_types.eq_body]
  apply QuietEval.ofMutual_eq (scoped_whnf_members_conv_types _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.conv_types.member (en, x, y)) _
  unfold Body.Kernel.nbe.Engine.conv_types.member
  apply MQuietEval.bind (MQuietEval.lift (v := false) hbeq)
  split
  · rename_i hc; cases hc
  apply MQuietEval.call
  apply QuietEval.ofMutual_eq (scoped_whnf_members_conv _)
  change MQuietEval tls Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    (Body.Kernel.nbe.Engine.conv.member (en, x, y)) _
  unfold Body.Kernel.nbe.Engine.conv.member
  apply MQuietEval.bind (MQuietEval.lift (v := sv0) hsv_new)
  apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
    simp only [lift, heager, core.convert.num.FromUsizeBool.from]; rfl))
  apply MQuietEval.bind (a := (.Ok false, { en with s := { en.s with level_eqs := hm } }, false, sv1))
  · apply MQuietEval.call
    apply QuietEval.ofMutual_eq (scoped_whnf_members_conv_inner _)
    exact mquietEval_conv_inner_loop0_sort1_sort0 en x y hregion hm sv0 sv1 key hxlen hylen hx hy
      hdepth hdlim hleft hnever hprobe hbeq hlt_ok rfl heq_idx heq_get hun_idx hun_get hsv_len hsv_push hleq_eval
  · exact MQuietEval.lift (conv_loop_single_unequal en hm hregion key t1 hun_idx hins_unq)


/-! ### `export_level`, `quote`, `infer_term`, `read_back`, `attach`, and `check_declaration_bad` -/

theorem quietEval_arena_try_get_base_univ {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena level_ast.Univ) (i : Usize) (u : level_ast.Univ)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref a.base.values) i = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0 a i)
      (some u) := by
  unfold Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  unfold Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := some u) hget)
  exact QuietEval.lift rfl

theorem quietEval_arena_try_get_tail_univ {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena level_ast.Univ) (i off : Usize) (u : level_ast.Univ)
    (hnone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref a.base.values) i = Result.ok none)
    (hsub : core.num.Usize.wrapping_sub i a.base.len = off)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref a.tail) off = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0 a i)
      (some u) := by
  unfold Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  unfold Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (v := none) hnone)
  apply QuietEval.bind (QuietEval.lift (v := off) (by simp only [lift, hsub]))
  apply QuietEval.bind (QuietEval.lift (v := some u) hget)
  exact QuietEval.lift (by simp)

theorem quietEval_arena_index_univ_tail_L000_4 {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena level_ast.Univ) (i off : Usize) (u : level_ast.Univ)
    (hnone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref a.base.values) i = Result.ok none)
    (hsub : core.num.Usize.wrapping_sub i a.base.len = off)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref a.tail) off = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 a i)
      u := by
  unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5
    Body.Kernel.verified_arena.Arena.get.i821694334.LeapRefinement.Host.Generated.Bodies.L000_5
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (a := some u)
  · unfold Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_5
    apply QuietEval.bind (QuietEval.lift (v := none) hnone)
    apply QuietEval.bind (QuietEval.lift (v := off) (by simp only [lift, hsub]))
    apply QuietEval.bind (QuietEval.lift (v := some u) hget)
    exact QuietEval.lift (by simp)
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_terms_level_hit_base0 {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms)
    (hm_tail : t.u.map.tail = emptyHashMap level_ast.Univ U32)
    (hm_base : t.u.map.base = singletonMap level_ast.Univ.Zero 0#u32)
    (hl_bl : t.u.levels.base.len = 1#usize)
    (hl_tail : t.u.levels.tail = alloc.vec.Vec.new level_ast.Univ)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 0#usize = Result.ok (some .Zero)) :
    QuietEval tls (Body.Kernel.term.Terms.level t .Zero) (0#u32, t) := by
  unfold Body.Kernel.term.Terms.level
  apply QuietEval.bind (a := (0#u32, t.u))
  · unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
    dsimp only
    apply QuietEval.bind (a := (some 0#u32, t.u.levels, t.u.map))
    · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
        unfold verified_arena.Arena.len storage.Base.impl.len
        rw [hl_tail]; simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok, hl_bl]
        exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))))
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_level_store.fits; simp))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := some 0#u32)
      · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          rw [hm_tail]; simp [emptyHashMap, std.collections.hash.map.HashMap.get,
            KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
        apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) (by
          rw [hm_base]; rfl))
        unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := some 0#u32) (by
          unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
            KernelModel.FiniteMap.search
          simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
            List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
          have heq : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero level_ast.Univ.Zero = Result.ok true := by
            unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
          simp only [heq, bind_ok, ↓reduceIte]; rfl))
        exact QuietEval.lift rfl
      · apply QuietEval.bind (a := Sum.inr (some 0#u32, t.u.levels, t.u.map))
        · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
            simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
          apply QuietEval.bind (quietEval_arena_try_get_base_univ t.u.levels 0#usize .Zero hl_get0)
          exact QuietEval.lift (by unfold verified_level_store.same; simp [bind_ok])
        · exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])
  · exact QuietEval.lift rfl

theorem quietEval_terms_level_miss_priv1 {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms)
    (hm_priv : t.u.map.«private» = true)
    (hm_tail : t.u.map.tail = emptyHashMap level_ast.Univ U32)
    (hm_base : t.u.map.base = singletonMap level_ast.Univ.Zero 0#u32)
    (hl_bl : t.u.levels.base.len = 1#usize)
    (hl_tail : t.u.levels.tail = alloc.vec.Vec.new level_ast.Univ) :
    ∃ m' : std.collections.hash.map.HashMap level_ast.Univ U32 rustc_hash.FxBuildHasher alloc.alloc.Global,
      QuietEval tls (Body.Kernel.term.Terms.level t (.Succ 0#u32))
        (1#u32, { t with
          u := {
            levels := { t.u.levels with
              tail := alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac) }
            map := { t.u.map with tail := m' } } }) := by
  let m' := singletonHashMap (level_ast.Univ.Succ 0#u32) 1#u32
  have hm' : std.collections.hash.map.HashMap.insert level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (emptyHashMap level_ast.Univ U32) (.Succ 0#u32) 1#u32 = Result.ok (none, m') := by
    unfold m' singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
    simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac), bind_ok]; rfl
  let levels1 : verified_arena.Arena level_ast.Univ :=
    { t.u.levels with tail := alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac) }
  let map1 : verified_interner.Interner level_ast.Univ U32 := { t.u.map with tail := m' }
  refine ⟨m', ?_⟩
  unfold Body.Kernel.term.Terms.level
  apply QuietEval.bind (a := (1#u32, { levels := levels1, map := map1 }))
  · unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
    dsimp only
    apply QuietEval.bind (a := (some 1#u32, levels1, map1))
    · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
        unfold verified_arena.Arena.len storage.Base.impl.len
        rw [hl_tail]; simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok, hl_bl]
        exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))))
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_level_store.fits
        simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
        have hlt : 0#usize < 1#usize := by scalar_tac
        rw [decide_eq_true hlt]))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := none)
      · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          rw [hm_tail]; simp [emptyHashMap, std.collections.hash.map.HashMap.get,
            KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]))
        apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) (by
          rw [hm_base]; rfl))
        unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
            KernelModel.FiniteMap.search
          simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
            List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
          have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by
            unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
          simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte, KernelModel.FiniteMap.search]; rfl))
        split
        · exact QuietEval.lift rfl
        · rename_i hno; exact absurd rfl hno
      · apply QuietEval.bind (a := Sum.inl ())
        · exact QuietEval.lift rfl
        · dsimp only
          have hne_umax : ¬ (1#usize = core.num.Usize.MAX) := by
            intro heq; have := congrArg UScalar.val heq
            have hle := UScalar.cMax_le_rMax UScalarTy.Usize
            simp [core.num.Usize.MAX] at this; scalar_tac
          rw [dite_eq_right_of_eq_false (eq_false hne_umax)]
          apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize core.num.U32.MAX) rfl)
          have hgt : ¬ (1#usize > UScalar.cast UScalarTy.Usize core.num.U32.MAX) := by
            have hc : UScalar.cast UScalarTy.Usize core.num.U32.MAX = Usize.ofNatCore (2 ^ 32 - 1) (by scalar_tac) :=
              cast_u32_to_usize_eq (by simp [core.num.U32.MAX, Usize.ofNatCore_val_eq, U32.rMax])
            rw [hc]; scalar_tac
          rw [dite_eq_right_of_eq_false (eq_false hgt)]
          apply QuietEval.bind (QuietEval.lift (v := 1#u32) (by
            simp only [lift]; exact congrArg Result.ok (cast_usize_to_u32_eq rfl)))
          apply QuietEval.bind (QuietEval.lift (v := levels1) (by
            unfold verified_arena.Arena.push levels1
            rw [hl_tail, vec_push_eq (h := by simp; scalar_tac), bind_ok]
            exact congrArg Result.ok (by congr 1)))
          apply QuietEval.bind (a := map1)
          · unfold Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Generated.Bodies.L000_10
            rw [hm_priv, dite_eq_left rfl]
            exact QuietEval.lift (by rw [hm_tail, hm']; simp only [bind_ok]; exact congrArg Result.ok (by unfold map1; cases hmap : t.u.map; simp_all))
          · exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])
  · exact QuietEval.lift rfl

theorem quietEval_engine_export_level_1 {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine)
    (hu : en.s.u = universes2)
    (hm_priv : en.t.u.map.«private» = true)
    (hm_tail : en.t.u.map.tail = emptyHashMap level_ast.Univ U32)
    (hm_base : en.t.u.map.base = singletonMap level_ast.Univ.Zero 0#u32)
    (hl_bl : en.t.u.levels.base.len = 1#usize)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en.t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hl_tail : en.t.u.levels.tail = alloc.vec.Vec.new level_ast.Univ) :
    ∃ m' : std.collections.hash.map.HashMap level_ast.Univ U32 rustc_hash.FxBuildHasher alloc.alloc.Global,
      QuietEval tls (Body.Kernel.nbe.Engine.export_level en 1#u32)
        (1#u32, { en with
          t := { en.t with
            u := {
              levels := { en.t.u.levels with
                tail := alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac) }
              map := { en.t.u.map with tail := m' } } } }) := by
  obtain ⟨m', hm'⟩ := quietEval_terms_level_miss_priv1 en.t hm_priv hm_tail hm_base hl_bl hl_tail
  refine ⟨m', ?_⟩
  rw [Body.Kernel.nbe.Engine.export_level.eq_body]
  apply QuietEval.ofMutual; dsimp only
  apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
    simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
  apply MQuietEval.bind (MQuietEval.ofBody (by
    rw [hu]
    exact quietEval_arena_index_univ_tail_L000_4 univArena2 1#usize 1#usize (.Succ 0#u32)
      (by unfold univArena2 emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])
      (by unfold univArena2 emptyBase; exact usize_wrapping_sub_zero 1#usize)
      (by unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])))
  apply MQuietEval.bind (a := (0#u32, en))
  · apply MQuietEval.call
    rw [← Body.Kernel.nbe.Engine.export_level.eq_body, Body.Kernel.nbe.Engine.export_level.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
      simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply MQuietEval.bind (MQuietEval.ofBody (by
      rw [hu]
      exact quietEval_arena_index_univ_tail_L000_4 univArena2 0#usize 0#usize .Zero
        (by unfold univArena2 emptyBase core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
            simp [alloc.vec.Vec.deref])
        (by unfold univArena2 emptyBase; exact usize_wrapping_sub_zero 0#usize)
        (by unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
            simp [alloc.vec.Vec.deref])))
    apply MQuietEval.bind (MQuietEval.ofBody (quietEval_terms_level_hit_base0 en.t hm_tail hm_base hl_bl hl_tail hl_get0))
    exact MQuietEval.lift rfl
  · apply MQuietEval.bind (MQuietEval.ofBody hm')
    exact MQuietEval.lift rfl

theorem quietEval_terms_node_sort1_priv {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms)
    (hl_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 1#usize = Result.ok none)
    (hl_bl : t.u.levels.base.len = 1#usize)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hl_tail : t.u.levels.tail = alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac))
    (hp_bl : t.scope.packed.base.len = 1#usize)
    (hp_tail : t.scope.packed.tail = alloc.vec.Vec.new scope_backend.PackedNode)
    (hs_bl : t.scope.base_len = 1#usize)
    (hh_packed : t.scope.hints.packed = none)
    (hh_min : t.scope.hints.min_id = 0#u32)
    (hh_priv : t.scope.hints.heads.«private» = true)
    (hh_tail : t.scope.hints.heads.tail = emptyHashMap U32 U32)
    (hh_base : t.scope.hints.heads.base = singletonMap tagSort0 0#u32) :
    ∃ s' : scope_backend.Storage,
      QuietEval tls (Body.Kernel.term.Terms.node t (.Sort 1#u32)) (1#u32, { t with scope := s' }) ∧
      s'.packed = { t.scope.packed with
        tail := alloc.vec.Vec.from (List.cons (packedSort 1#u32) List.nil) (by simp; scalar_tac) } := by
  have hulen : verified_arena.Arena.len t.u.levels = Result.ok 2#usize := by
    unfold verified_arena.Arena.len storage.Base.impl.len
    rw [hl_tail]; simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok, hl_bl]
    exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))
  have hplen : verified_arena.Arena.len t.scope.packed = Result.ok 1#usize := by
    unfold verified_arena.Arena.len storage.Base.impl.len
    rw [hp_tail]; simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok, hp_bl]
    exact congrArg Result.ok (usize_wrapping_add_eq (by simp [Usize.ofNatCore_val_eq]))
  have hallow : QuietEval tls
      (Body.Kernel.verified_level_scope.allowed t.u.levels 1#u32 (Std.Array.empty U32).to_slice)
      true := by
    rw [Body.Kernel.verified_level_scope.allowed.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by
      simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_try_get_tail_univ t.u.levels 1#usize 0#usize (.Succ 0#u32)
      hl_none1
      (by rw [hl_bl]; apply uscalar_eq_of_val; change (1#usize.bv - 1#usize.bv).toNat = 0; rw [BitVec.sub_self]; rfl)
      (by rw [hl_tail]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])))
    dsimp only
    apply MQuietEval.bind (a := Sum.inr true)
    · split
      · apply MQuietEval.bind (MQuietEval.call (v := true) (by
          rw [← Body.Kernel.verified_level_scope.allowed.eq_body, Body.Kernel.verified_level_scope.allowed.eq_body]
          apply QuietEval.ofMutual; dsimp only
          apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by
            simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
          apply MQuietEval.bind (MQuietEval.ofBody (quietEval_arena_try_get_base_univ t.u.levels 0#usize .Zero hl_get0))
          apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr true) rfl)
          exact MQuietEval.lift rfl))
        exact MQuietEval.lift rfl
      · rename_i hno; exact absurd (by scalar_tac) hno
    · exact MQuietEval.lift rfl
  have hne_tag : core.cmp.impls.PartialEqU32.eq tagSort0 tagSort1 = false := by
    unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
  have hhead_empty : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (emptyHashMap U32 U32) tagSort1 = Result.ok none := by
    simp [emptyHashMap, std.collections.hash.map.HashMap.get,
      KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
  have hhead_base : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (singletonHashMap tagSort0 0#u32) tagSort1 = Result.ok none := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get KernelModel.FiniteMap.search
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
      List.filter_nil, core.borrow.Borrow.Blanket.borrow', bind_ok,
      hne_tag, Bool.false_eq_true, ↓reduceIte, KernelModel.FiniteMap.search]
    rfl
  let m' := singletonHashMap tagSort1 1#u32
  have hm' : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (emptyHashMap U32 U32) tagSort1 1#u32 = Result.ok (none, m') := by
    unfold m' singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
    simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac), bind_ok]; rfl
  let packed1 : verified_arena.Arena scope_backend.PackedNode :=
    { t.scope.packed with tail := alloc.vec.Vec.from (List.cons (packedSort 1#u32) List.nil) (by simp; scalar_tac) }
  let s_pushed : scope_backend.Storage := { t.scope with packed := packed1 }
  let hints1 : scope_backend.TermHints :=
    { t.scope.hints with heads := { t.scope.hints.heads with tail := m' }, min_id := 0#u32 }
  let s1 : scope_backend.Storage := { s_pushed with hints := hints1 }
  refine ⟨s1, ?_, rfl⟩
  unfold Body.Kernel.term.Terms.node
  apply QuietEval.bind (a := (some 1#u32, s1))
  · unfold Body.Kernel.scope_backend.Storage.construct
    apply QuietEval.bind (QuietEval.lift (v := 2#usize) hulen)
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      unfold verified_leaf_scope.levels_before
      simp only [lift, cast_u32_to_usize_eq (a := 1#u32) (b := 1#usize) rfl, bind_ok]
      have hlt : 1#usize < 2#usize := by scalar_tac
      rw [decide_eq_true hlt]))
    split
    · apply QuietEval.bind (a := false)
      · unfold Body.Kernel.verified_leaf_scope.parameters
        apply QuietEval.bind (QuietEval.lift (v := (Std.Array.empty U32).to_slice) rfl)
        apply QuietEval.bind hallow
        exact QuietEval.lift rfl
      · unfold Body.Kernel.scope_backend.Storage.node
        dsimp only
        apply QuietEval.bind (QuietEval.lift (v := 1#usize) hplen)
        apply QuietEval.bind (QuietEval.lift (v := true) (by
          unfold verified_node_eq.children_before; simp [bind_ok]))
        split
        · apply QuietEval.bind (QuietEval.lift (v := hashSort1) fingerprint_sort1)
          apply QuietEval.bind (a := Sum.inl ())
          · split
            · rename_i h0; rw [hs_bl] at h0; exact absurd h0 (by decide)
            · apply QuietEval.bind (QuietEval.lift (v := true) (by
                unfold verified_node_eq.children_before; simp [bind_ok]))
              apply QuietEval.bind (a := none)
              · unfold Body.Kernel.scope_backend.Storage.find_hinted
                apply QuietEval.bind (QuietEval.lift (v := tagSort1) rfl)
                apply QuietEval.bind (a := none)
                · split
                  · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
                    apply QuietEval.bind (QuietEval.lift (v := none) (by rw [hh_tail]; exact hhead_empty))
                    apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) (by rw [hh_base]; rfl))
                    unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
                    apply QuietEval.bind (QuietEval.lift (v := none) (by unfold singletonMap; exact hhead_base))
                    split
                    · exact QuietEval.lift rfl
                    · rename_i hno; exact absurd rfl hno
                  · rename_i hno; exact absurd rfl hno
                · exact quietEval_find_hinted_none t.scope hashSort1 (.Sort 1#u32) false hh_packed
              · exact QuietEval.lift rfl
          · dsimp only
            apply QuietEval.bind (a := (some (some 1#u32), s_pushed))
            · unfold Body.Kernel.scope_backend.Storage.try_push_inline
              dsimp only
              apply QuietEval.bind (QuietEval.lift (v := Sum.inl (packedSort 1#u32)) (by
                simp [packedSort, core.convert.num.FromU8Bool.from, lift, bind_ok]))
              exact QuietEval.lift (by
                dsimp only; rw [hplen, bind_ok, next_index_1, bind_ok]
                have hpush : t.scope.packed.push (packedSort 1#u32) = Result.ok s_pushed.packed := by
                  unfold verified_arena.Arena.push s_pushed packed1
                  rw [hp_tail, vec_push_eq (h := by simp; scalar_tac), bind_ok]
                  congr 2
                rw [hpush]; exact bind_ok _ _)
            · dsimp only
              apply QuietEval.bind (QuietEval.lift (v := Sum.inl (s_pushed, 1#u32)) rfl)
              dsimp only
              apply QuietEval.bind (QuietEval.lift (v := tagSort1) rfl)
              apply QuietEval.bind (a := hints1)
              · unfold Body.Kernel.scope_backend.TermHints.insert
                apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by
                  have hnotlt : ¬ (1#u32 < 0#u32) := by scalar_tac
                  change (if 1#u32 < t.scope.hints.min_id then Result.ok 1#u32 else Result.ok t.scope.hints.min_id) = Result.ok 0#u32
                  rw [hh_min, ite_eq_right hnotlt]))
                apply QuietEval.bind (a := none)
                · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.lift (v := none) (by rw [hh_tail]; exact hhead_empty))
                  apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) (by rw [hh_base]; rfl))
                  unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.lift (v := none) (by unfold singletonMap; exact hhead_base))
                  split
                  · exact QuietEval.lift rfl
                  · rename_i hno; exact absurd rfl hno
                · dsimp only
                  apply QuietEval.bind (a := hints1.heads)
                  · unfold Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Generated.Bodies.L000_9
                    split
                    · exact QuietEval.lift (by
                        change (do let (_, hm) ← std.collections.hash.map.HashMap.insert _ _ _ t.scope.hints.heads.tail tagSort1 1#u32
                                   Result.ok { t.scope.hints.heads with tail := hm }) = _
                        rw [hh_tail, hm']; simp only [Bind.bind, bind_ok]; rfl)
                    · rename_i hno; exact absurd hh_priv hno
                  · exact QuietEval.lift rfl
              · exact QuietEval.lift rfl
        · rename_i hno; exact absurd rfl hno
    · rename_i hno; exact absurd rfl hno
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_engine_quote_sort1 {p : Nat} {tls : ThreadLocal p}
    (en : nbe.Engine) (v : nbe.V)
    (hvlen : v.val < en.s.vals.val.length)
    (hv : en.s.vals.val[v.val]'hvlen = { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE })
    (hdepth : en.depth = 0#u32)
    (hdlim : en.depth_limit = nbe.DEPTH_LIMIT)
    (hu : en.s.u = universes2)
    (hm_priv : en.t.u.map.«private» = true)
    (hm_tail : en.t.u.map.tail = emptyHashMap level_ast.Univ U32)
    (hm_base : en.t.u.map.base = singletonMap level_ast.Univ.Zero 0#u32)
    (hl_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en.t.u.levels.base.values) 1#usize = Result.ok none)
    (hl_bl : en.t.u.levels.base.len = 1#usize)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en.t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hl_tail : en.t.u.levels.tail = alloc.vec.Vec.new level_ast.Univ)
    (hp_bl : en.t.scope.packed.base.len = 1#usize)
    (hp_tail : en.t.scope.packed.tail = alloc.vec.Vec.new scope_backend.PackedNode)
    (hs_bl : en.t.scope.base_len = 1#usize)
    (hh_packed : en.t.scope.hints.packed = none)
    (hh_min : en.t.scope.hints.min_id = 0#u32)
    (hh_priv : en.t.scope.hints.heads.«private» = true)
    (hh_tail : en.t.scope.hints.heads.tail = emptyHashMap U32 U32)
    (hh_base : en.t.scope.hints.heads.base = singletonMap tagSort0 0#u32) :
    ∃ t' : term.Terms,
      QuietEval tls (Body.Kernel.nbe.Engine.quote en v) (.Ok 1#u32, { en with t := t' }) ∧
      t'.u.levels = { en.t.u.levels with
        tail := alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac) } ∧
      t'.scope.packed = { en.t.scope.packed with
        tail := alloc.vec.Vec.from (List.cons (packedSort 1#u32) List.nil) (by simp; scalar_tac) } := by
  let en1 : nbe.Engine := { en with depth := 1#u32 }
  obtain ⟨m', hexp⟩ := quietEval_engine_export_level_1 en1 hu hm_priv hm_tail hm_base hl_bl hl_get0 hl_tail
  let t1 : term.Terms := { en.t with
    u := {
      levels := { en.t.u.levels with
        tail := alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac) }
      map := { en.t.u.map with tail := m' } } }
  obtain ⟨s', hnode, hs'_pk⟩ := quietEval_terms_node_sort1_priv t1 hl_none1 hl_bl hl_get0 rfl hp_bl hp_tail hs_bl hh_packed hh_min hh_priv hh_tail hh_base
  let t2 : term.Terms := { t1 with scope := s' }
  refine ⟨t2, ?_, rfl, hs'_pk⟩
  rw [Body.Kernel.nbe.Engine.quote.eq_body]
  apply QuietEval.ofMutual
  change MQuietEval tls Body.Kernel.nbe.Engine.quote.members
    (Body.Kernel.nbe.Engine.quote.member (en, v)) _
  unfold Body.Kernel.nbe.Engine.quote.member
  apply MQuietEval.bind (MQuietEval.lift (v := 1#u32) (by
    rw [hdepth]; simp only [lift]; exact congrArg Result.ok (by unfold U32.wrapping_add UScalar.wrapping_add; decide)))
  rw [dite_eq_right (show ¬ (1#u32 > en.depth_limit) by rw [hdlim]; unfold nbe.DEPTH_LIMIT; scalar_tac)]
  apply MQuietEval.bind (a := (.Ok 1#u32, { en1 with t := t2 }))
  · apply MQuietEval.call
    apply QuietEval.ofMutual
    apply MQuietEval.bind (MQuietEval.lift (v := engineView en1) (engine_view_eq en1))
    apply MQuietEval.bind (MQuietEval.lift (v := nbe.Val.Sort 1#u32) (nbe_view_val_eq (engineView en1) v _ hvlen hv))
    change MQuietEval tls Body.Kernel.nbe.Engine.quote.members
      ((MBody.ofBody (Body.Kernel.nbe.Engine.export_level en1 1#u32)).bind _) _
    apply MQuietEval.bind (MQuietEval.ofBody hexp)
    apply MQuietEval.bind (MQuietEval.ofBody hnode)
    exact MQuietEval.lift rfl
  · exact MQuietEval.lift (by
      change (do
        let i1 ← lift (U32.wrapping_sub 1#u32 1#u32)
        Result.ok (core.result.Result.Ok 1#u32, { en1 with t := t2, depth := i1 })) = _
      have hsub : U32.wrapping_sub 1#u32 1#u32 = en.depth := by
        rw [hdepth]; unfold U32.wrapping_sub UScalar.wrapping_sub; decide
      rw [hsub]; simp only [lift, Bind.bind, bind_ok, en1])


theorem quietEval_engine_infer_term_ok {p : Nat} {tls : ThreadLocal p}
    (en en' : nbe.Engine) (check1 : Bool) (e : U32) (v : nbe.V)
    (hinf : QuietEval tls (Body.Kernel.nbe.Engine.infer en check1 nbe.ROOT e) (.Ok v, en')) :
    QuietEval tls (Body.Kernel.nbe.Engine.infer_term en check1 e) (.Ok v, en') := by
  unfold Body.Kernel.nbe.Engine.infer_term
  apply QuietEval.bind hinf
  unfold Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Generated.Bodies.L022_0
  exact QuietEval.lift rfl

theorem quietEval_engine_read_back_ok {p : Nat} {tls : ThreadLocal p}
    (en en' : nbe.Engine) (v : nbe.V) (e : U32)
    (hq : QuietEval tls (Body.Kernel.nbe.Engine.quote en v) (.Ok e, en')) :
    QuietEval tls (Body.Kernel.nbe.Engine.read_back en v) (.Ok e, en') := by
  unfold Body.Kernel.nbe.Engine.read_back
  apply QuietEval.bind hq
  unfold Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Generated.Bodies.L022_1
  exact QuietEval.lift rfl

theorem quietEval_storage_unpack_packed_sort {p : Nat} {tls : ThreadLocal p}
    (st : scope_backend.Storage) (u : U32) :
    QuietEval tls (Body.Kernel.scope_backend.Storage.unpack_packed st (packedSort u)) (.Sort u) := by
  unfold Body.Kernel.scope_backend.Storage.unpack_packed
  apply QuietEval.bind (a := scope_backend.NodeView.Sort u)
  · unfold Body.Kernel.scope_backend.PackedNode.decode_view.i3403169984.LeapRefinement.Host.Generated.Bodies.L004_7
    exact QuietEval.lift (by unfold packedSort; rfl)
  · exact QuietEval.lift rfl

theorem quietEval_storage_unpack_sort_of_index {p : Nat} {tls : ThreadLocal p}
    (st : scope_backend.Storage) (e u : U32) (ei : Usize)
    (hcast : UScalar.cast UScalarTy.Usize e = ei)
    (hidx : QuietEval tls
      (Body.Kernel.scope_backend.Storage.packed_uncached st ei)
      (packedSort u)) :
    QuietEval tls (Body.Kernel.scope_backend.Storage.unpack st e) (.Sort u) := by
  unfold Body.Kernel.scope_backend.Storage.unpack
  apply QuietEval.bind (QuietEval.lift (v := ei) (by simp only [lift, hcast]))
  apply QuietEval.bind hidx
  exact quietEval_storage_unpack_packed_sort st u

theorem quietEval_arena_index_univ_base_L000_5 {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena level_ast.Univ) (i : Usize) (u : level_ast.Univ)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.base.values) i = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 ar i)
      u := by
  unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5
    Body.Kernel.verified_arena.Arena.get.i821694334.LeapRefinement.Host.Generated.Bodies.L000_5
    Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_5
  apply QuietEval.bind (QuietEval.lift (v := ar.base) rfl)
  apply QuietEval.bind (a := some u)
  · apply QuietEval.bind (QuietEval.lift (v := some u) hget)
    exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_arena_index_univ_tail_L000_5 {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena level_ast.Univ) (i off : Usize) (u : level_ast.Univ)
    (hnone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.base.values) i = Result.ok none)
    (hsub : core.num.Usize.wrapping_sub i ar.base.len = off)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref ar.tail) off = Result.ok (some u)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 ar i)
      u := by
  unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5
    Body.Kernel.verified_arena.Arena.get.i821694334.LeapRefinement.Host.Generated.Bodies.L000_5
  apply QuietEval.bind (QuietEval.lift (v := ar.base) rfl)
  apply QuietEval.bind (a := some u)
  · unfold Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_5
    apply QuietEval.bind (QuietEval.lift (v := none) hnone)
    apply QuietEval.bind (QuietEval.lift (v := off) (by simp only [lift, hsub]))
    apply QuietEval.bind (QuietEval.lift (v := some u) hget)
    exact QuietEval.lift (by simp)
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem vec_pop_singleton {T : Type} (x : T) (h : (List.cons x List.nil).length ≤ Usize.max) :
    alloc.vec.Vec.pop alloc.alloc.Global (alloc.vec.Vec.from (List.cons x List.nil) h) =
      Result.ok (some x, alloc.vec.Vec.new T) := by
  unfold alloc.vec.Vec.pop
  simp only [vec_from_val]
  exact congrArg Result.ok (Prod.ext rfl (alloc.vec.Vec.ext _ _ (by simp)))

theorem vec_pop_pair {T : Type} (x y : T)
    (h1 : (List.cons x List.nil).length ≤ Usize.max)
    (h2 : (List.cons x (List.cons y List.nil)).length ≤ Usize.max) :
    alloc.vec.Vec.pop alloc.alloc.Global (alloc.vec.Vec.from (List.cons x (List.cons y List.nil)) h2) =
      Result.ok (some y, alloc.vec.Vec.from (List.cons x List.nil) h1) := by
  unfold alloc.vec.Vec.pop
  simp only [vec_from_val]
  exact congrArg Result.ok (Prod.ext rfl (alloc.vec.Vec.ext _ _ (by simp)))

theorem vec_pop_empty {T : Type} :
    alloc.vec.Vec.pop alloc.alloc.Global (alloc.vec.Vec.new T) =
      Result.ok (none, alloc.vec.Vec.new T) := by
  unfold alloc.vec.Vec.pop; simp

theorem vec_into_singleton_eq {T : Type} (x : T) (h : (List.cons x List.nil).length ≤ Usize.max) :
    alloc.slice.Slice.into_vec (Array.make 1#usize (List.cons x List.nil) (by simp)).to_slice =
      alloc.vec.Vec.from (List.cons x List.nil) h := by
  apply alloc.vec.Vec.ext; rfl

theorem quietEval_importer_level_0 {p : Nat} {tls : ThreadLocal p}
    (imp : error.Importer) (u' : term.Universes)
    (hl_empty : imp.levels = emptyHashMap U32 U32)
    (hsrc0 : QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 imp.source.u.levels 0#usize)
      .Zero)
    (htgt0 : QuietEval tls (Body.Kernel.term.Universes.level imp.target.u .Zero) (0#u32, u')) :
    QuietEval tls (Body.Kernel.error.Importer.level imp 0#u32)
      (0#u32, { imp with target := { imp.target with u := u' }, levels := singletonHashMap 0#u32 0#u32 }) := by
  let imp' : error.Importer :=
    { imp with target := { imp.target with u := u' }, levels := singletonHashMap 0#u32 0#u32 }
  have hck0 : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (emptyHashMap U32 U32) 0#u32 = Result.ok false := by
    simp [emptyHashMap, std.collections.hash.map.HashMap.contains_key,
      KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
  have hins0 : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (emptyHashMap U32 U32) 0#u32 0#u32 = Result.ok (none, singletonHashMap 0#u32 0#u32) := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
    simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac), bind_ok]; rfl
  have hidx0 : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (singletonHashMap 0#u32 0#u32) 0#u32 = Result.ok 0#u32 := by
    unfold singletonHashMap putHashMap emptyHashMap
      std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      std.collections.hash.map.HashMap.get
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, core.cmp.impls.PartialEqU32.eq, bind_ok]
  let ret0 : alloc.vec.Vec (U32 × Bool) :=
    alloc.vec.Vec.from (List.cons (0#u32, false) List.nil) (by simp; scalar_tac)
  let retT : alloc.vec.Vec (U32 × Bool) :=
    alloc.vec.Vec.from (List.cons (0#u32, true) List.nil) (by simp; scalar_tac)
  have hpushT : alloc.vec.Vec.push (alloc.vec.Vec.new (U32 × Bool)) (0#u32, true) = Result.ok retT := by
    unfold retT; rw [vec_push_eq (h := by simp; scalar_tac)]; exact congrArg Result.ok (alloc.vec.Vec.ext _ _ rfl)
  unfold Body.Kernel.error.Importer.level
  apply QuietEval.bind (QuietEval.lift (v := (Array.make 1#usize (List.cons (0#u32, false) List.nil) (by simp)).to_slice) rfl)
  apply QuietEval.bind (a := imp')
  · rw [vec_into_singleton_eq (0#u32, false) (by simp; scalar_tac)]
    rw [Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (0#u32, false), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [hl_empty]; exact hck0))
    rw [dite_eq_right (by decide)]
    apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply MQuietEval.bind (MQuietEval.ofBody hsrc0)
    rw [dite_eq_right (by decide)]
    apply MQuietEval.bind (MQuietEval.lift (v := retT) hpushT)
    apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr retT) rfl)
    apply MQuietEval.bind (MQuietEval.lift (v := retT) rfl)
    apply MQuietEval.call
    rw [← Body.Kernel.error.Importer.level_loop.eq_body, Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (0#u32, true), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [hl_empty]; exact hck0))
    rw [dite_eq_right (by decide)]
    apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply MQuietEval.bind (MQuietEval.ofBody hsrc0)
    rw [dite_eq_left rfl]
    apply MQuietEval.bind (MQuietEval.lift (v := level_ast.Univ.Zero) rfl)
    apply MQuietEval.bind (MQuietEval.ofBody htgt0)
    apply MQuietEval.bind (MQuietEval.lift (v := (none, singletonHashMap 0#u32 0#u32)) (by rw [hl_empty]; exact hins0))
    apply MQuietEval.call
    rw [← Body.Kernel.error.Importer.level_loop.eq_body, Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (none, alloc.vec.Vec.new (U32 × Bool))) vec_pop_empty)
    exact MQuietEval.lift rfl
  · exact QuietEval.lift (by
      change (do
        let i1 ← std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index _ _ _ _ _ _
          imp'.levels 0#u32
        Result.ok (i1, imp')) = _
      dsimp only [imp']; rw [hidx0]; simp only [Bind.bind, bind_ok])

theorem quietEval_importer_level_1 {p : Nat} {tls : ThreadLocal p}
    (imp : error.Importer) (u' : term.Universes)
    (hl_one : imp.levels = singletonHashMap 0#u32 0#u32)
    (hsrc1 : QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 imp.source.u.levels 1#usize)
      (.Succ 0#u32))
    (htgt1 : QuietEval tls (Body.Kernel.term.Universes.level imp.target.u (.Succ 0#u32)) (1#u32, u')) :
    QuietEval tls (Body.Kernel.error.Importer.level imp 1#u32)
      (1#u32, { imp with target := { imp.target with u := u' }, levels := pairHashMap 0#u32 0#u32 1#u32 1#u32 }) := by
  let imp' : error.Importer :=
    { imp with target := { imp.target with u := u' }, levels := pairHashMap 0#u32 0#u32 1#u32 1#u32 }
  have hne01 : core.cmp.impls.PartialEqU32.eq 0#u32 1#u32 = false := by decide
  have heq00 : core.cmp.impls.PartialEqU32.eq 0#u32 0#u32 = true := by decide
  have heq11 : core.cmp.impls.PartialEqU32.eq 1#u32 1#u32 = true := by decide
  have hck1_false : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (singletonHashMap 0#u32 0#u32) 1#u32 = Result.ok false := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.contains_key
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  have hck0_true : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (singletonHashMap 0#u32 0#u32) 0#u32 = Result.ok true := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.contains_key
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  have hidx0 : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (singletonHashMap 0#u32 0#u32) 0#u32 = Result.ok 0#u32 := by
    unfold singletonHashMap putHashMap emptyHashMap
      std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      std.collections.hash.map.HashMap.get
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  have hins1 : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (singletonHashMap 0#u32 0#u32) 1#u32 1#u32 = Result.ok (none, pairHashMap 0#u32 0#u32 1#u32 1#u32) := by
    unfold pairHashMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
    have hsearch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
        core.cmp.EqU32 1#u32 ((KernelModel.FiniteMap.empty (K := U32) (V := U32)).put 0#u32 0#u32).entries =
        Result.ok none := by
      simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
        KernelModel.FiniteMap.search, core.cmp.EqU32, bind_ok]
    rw [hsearch, bind_ok]; dsimp only
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase]; scalar_tac), bind_ok]; rfl
  have hidx1 : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (pairHashMap 0#u32 0#u32 1#u32 1#u32) 1#u32 = Result.ok 1#u32 := by
    unfold pairHashMap putHashMap
      std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      std.collections.hash.map.HashMap.get
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  let retT : alloc.vec.Vec (U32 × Bool) :=
    alloc.vec.Vec.from (List.cons (1#u32, true) List.nil) (by simp; scalar_tac)
  let retT0 : alloc.vec.Vec (U32 × Bool) :=
    alloc.vec.Vec.from (List.cons (1#u32, true) (List.cons (0#u32, false) List.nil)) (by simp; scalar_tac)
  have hpushT : alloc.vec.Vec.push (alloc.vec.Vec.new (U32 × Bool)) (1#u32, true) = Result.ok retT := by
    unfold retT; rw [vec_push_eq (h := by simp; scalar_tac)]; exact congrArg Result.ok (alloc.vec.Vec.ext _ _ rfl)
  have hpushT0 : alloc.vec.Vec.push retT (0#u32, false) = Result.ok retT0 := by
    unfold retT retT0; rw [vec_push_eq (h := by simp; scalar_tac)]; exact congrArg Result.ok (alloc.vec.Vec.ext _ _ rfl)
  unfold Body.Kernel.error.Importer.level
  apply QuietEval.bind (QuietEval.lift (v := (Array.make 1#usize (List.cons (1#u32, false) List.nil) (by simp)).to_slice) rfl)
  apply QuietEval.bind (a := imp')
  · rw [vec_into_singleton_eq (1#u32, false) (by simp; scalar_tac)]
    rw [Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (1#u32, false), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [hl_one]; exact hck1_false))
    rw [dite_eq_right (by decide)]
    apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply MQuietEval.bind (MQuietEval.ofBody hsrc1)
    rw [dite_eq_right (by decide)]
    apply MQuietEval.bind (MQuietEval.lift (v := retT) hpushT)
    apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr retT0) (by
      change (do let ret3 ← alloc.vec.Vec.push retT (0#u32, false); Result.ok (Sum.inr ret3)) = _
      rw [hpushT0]; simp only [Bind.bind, bind_ok]))
    apply MQuietEval.bind (MQuietEval.lift (v := retT0) rfl)
    apply MQuietEval.call
    rw [← Body.Kernel.error.Importer.level_loop.eq_body, Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (0#u32, false), retT)) (vec_pop_pair _ _ _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := true) (by rw [hl_one]; exact hck0_true))
    rw [dite_eq_left rfl]
    apply MQuietEval.call
    rw [← Body.Kernel.error.Importer.level_loop.eq_body, Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (1#u32, true), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [hl_one]; exact hck1_false))
    rw [dite_eq_right (by decide)]
    apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply MQuietEval.bind (MQuietEval.ofBody hsrc1)
    rw [dite_eq_left rfl]
    apply MQuietEval.bind (MQuietEval.lift (v := level_ast.Univ.Succ 0#u32) (by
      change (do let i2 ← std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index _ _ _ _ _ _ imp.levels 0#u32
                 Result.ok (level_ast.Univ.Succ i2)) = _
      rw [hl_one, hidx0]; simp only [Bind.bind, bind_ok]))
    apply MQuietEval.bind (MQuietEval.ofBody htgt1)
    apply MQuietEval.bind (MQuietEval.lift (v := (none, pairHashMap 0#u32 0#u32 1#u32 1#u32)) (by rw [hl_one]; exact hins1))
    apply MQuietEval.call
    rw [← Body.Kernel.error.Importer.level_loop.eq_body, Body.Kernel.error.Importer.level_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (none, alloc.vec.Vec.new (U32 × Bool))) vec_pop_empty)
    exact MQuietEval.lift rfl
  · exact QuietEval.lift (by
      change (do
        let i1 ← std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index _ _ _ _ _ _
          imp'.levels 1#u32
        Result.ok (i1, imp')) = _
      dsimp only [imp']; rw [hidx1]; simp only [Bind.bind, bind_ok])


theorem quietEval_arena_index_packed_base_L000_9 {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena scope_backend.PackedNode) (i : Usize) (pn : scope_backend.PackedNode)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref ar.base.values) i = Result.ok (some pn)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8 ar i)
      pn := by
  unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8
    Body.Kernel.verified_arena.Arena.get.i2199408247.LeapRefinement.Host.Generated.Bodies.L000_8
    Body.Kernel.storage.Base.get_with_tail.i3762788263.LeapRefinement.Host.Generated.Bodies.L000_8
  apply QuietEval.bind (QuietEval.lift (v := ar.base) rfl)
  apply QuietEval.bind (a := some pn)
  · apply QuietEval.bind (QuietEval.lift (v := some pn) hget)
    exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_arena_index_packed_tail_L000_9 {p : Nat} {tls : ThreadLocal p}
    (ar : verified_arena.Arena scope_backend.PackedNode) (i off : Usize) (pn : scope_backend.PackedNode)
    (hnone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref ar.base.values) i = Result.ok none)
    (hsub : core.num.Usize.wrapping_sub i ar.base.len = off)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref ar.tail) off = Result.ok (some pn)) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8 ar i)
      pn := by
  unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Generated.Bodies.L000_8
    Body.Kernel.verified_arena.Arena.get.i2199408247.LeapRefinement.Host.Generated.Bodies.L000_8
  apply QuietEval.bind (QuietEval.lift (v := ar.base) rfl)
  apply QuietEval.bind (a := some pn)
  · unfold Body.Kernel.storage.Base.get_with_tail.i3762788263.LeapRefinement.Host.Generated.Bodies.L000_8
    apply QuietEval.bind (QuietEval.lift (v := none) hnone)
    apply QuietEval.bind (QuietEval.lift (v := off) (by simp only [lift, hsub]))
    apply QuietEval.bind (QuietEval.lift (v := some pn) hget)
    exact QuietEval.lift (by simp)
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_importer_expr_0 {p : Nat} {tls : ThreadLocal p}
    (imp impL : error.Importer) (t' : term.Terms)
    (he_empty : imp.exprs = emptyHashMap U32 U32)
    (hunpack0 : QuietEval tls (Body.Kernel.scope_backend.Storage.unpack imp.source.scope 0#u32) (.Sort 0#u32))
    (hlev0 : QuietEval tls (Body.Kernel.error.Importer.level imp 0#u32) (0#u32, impL))
    (hnode0 : QuietEval tls (Body.Kernel.term.Terms.node impL.target (.Sort 0#u32)) (0#u32, t'))
    (hL_exprs : impL.exprs = emptyHashMap U32 U32) :
    QuietEval tls (Body.Kernel.error.Importer.expr imp 0#u32)
      (0#u32, { impL with target := t', exprs := singletonHashMap 0#u32 0#u32 }) := by
  let imp' : error.Importer := { impL with target := t', exprs := singletonHashMap 0#u32 0#u32 }
  have hck0 : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (emptyHashMap U32 U32) 0#u32 = Result.ok false := by
    simp [emptyHashMap, std.collections.hash.map.HashMap.contains_key,
      KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
  have hins0 : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (emptyHashMap U32 U32) 0#u32 0#u32 = Result.ok (none, singletonHashMap 0#u32 0#u32) := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
    simp only [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty, bind_ok]
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase]; scalar_tac), bind_ok]; rfl
  have hidx0 : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (singletonHashMap 0#u32 0#u32) 0#u32 = Result.ok 0#u32 := by
    unfold singletonHashMap putHashMap emptyHashMap
      std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      std.collections.hash.map.HashMap.get
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, core.cmp.impls.PartialEqU32.eq, bind_ok]
  let retT : alloc.vec.Vec (U32 × Bool) :=
    alloc.vec.Vec.from (List.cons (0#u32, true) List.nil) (by simp; scalar_tac)
  have hpushT : alloc.vec.Vec.push (alloc.vec.Vec.new (U32 × Bool)) (0#u32, true) = Result.ok retT := by
    unfold retT; rw [vec_push_eq (h := by simp; scalar_tac)]; exact congrArg Result.ok (alloc.vec.Vec.ext _ _ rfl)
  unfold Body.Kernel.error.Importer.expr
  apply QuietEval.bind (QuietEval.lift (v := (Array.make 1#usize (List.cons (0#u32, false) List.nil) (by simp)).to_slice) rfl)
  apply QuietEval.bind (a := imp')
  · rw [vec_into_singleton_eq (0#u32, false) (by simp; scalar_tac)]
    rw [Body.Kernel.error.Importer.expr_loop0.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (0#u32, false), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [he_empty]; exact hck0))
    apply MQuietEval.bind (a := Sum.inl (imp, retT))
    · rw [dite_eq_right (by decide)]
      apply MQuietEval.bind (MQuietEval.lift (v := imp.source.scope) rfl)
      apply MQuietEval.bind (MQuietEval.ofBody hunpack0)
      apply MQuietEval.bind (a := Sum.inl (imp, retT))
      · rw [dite_eq_right (by decide)]
        exact MQuietEval.lift (by rw [hpushT]; simp only [bind_ok])
      · exact MQuietEval.lift rfl
    · apply MQuietEval.call
      rw [← Body.Kernel.error.Importer.expr_loop0.eq_body, Body.Kernel.error.Importer.expr_loop0.eq_body]
      apply QuietEval.ofMutual; dsimp only
      apply MQuietEval.bind (MQuietEval.lift (v := (some (0#u32, true), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
      apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [he_empty]; exact hck0))
      apply MQuietEval.bind (a := Sum.inr (imp', 0#u32, alloc.vec.Vec.new (U32 × Bool), imp.source))
      · rw [dite_eq_right (by decide)]
        apply MQuietEval.bind (MQuietEval.lift (v := imp.source.scope) rfl)
        apply MQuietEval.bind (MQuietEval.ofBody hunpack0)
        apply MQuietEval.bind (a := Sum.inr (imp', 0#u32, alloc.vec.Vec.new (U32 × Bool), imp.source))
        · rw [dite_eq_left rfl]
          apply MQuietEval.bind (a := Sum.inl (impL, alloc.vec.Vec.new (U32 × Bool), expr_ast.Node.Sort 0#u32))
          · apply MQuietEval.bind (MQuietEval.ofBody hlev0)
            exact MQuietEval.lift rfl
          · apply MQuietEval.bind (MQuietEval.ofBody hnode0)
            exact MQuietEval.lift (by
              change (do let (_, hm) ← std.collections.hash.map.HashMap.insert _ _ _ impL.exprs 0#u32 0#u32
                         Result.ok (Sum.inr ({ impL with target := t', exprs := hm }, 0#u32, alloc.vec.Vec.new (U32 × Bool), imp.source))) = _
              rw [hL_exprs, hins0]; simp only [Bind.bind, bind_ok]; rfl)
        · exact MQuietEval.lift rfl
      · apply MQuietEval.call
        rw [← Body.Kernel.error.Importer.expr_loop0.eq_body, Body.Kernel.error.Importer.expr_loop0.eq_body]
        apply QuietEval.ofMutual; dsimp only
        apply MQuietEval.bind (MQuietEval.lift (v := (none, alloc.vec.Vec.new (U32 × Bool))) vec_pop_empty)
        exact MQuietEval.lift rfl
  · exact QuietEval.lift (by
      change (do
        let i1 ← std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index _ _ _ _ _ _
          imp'.exprs 0#u32
        Result.ok (i1, imp')) = _
      dsimp only [imp']; rw [hidx0]; simp only [Bind.bind, bind_ok])

theorem quietEval_importer_expr_0_hit {p : Nat} {tls : ThreadLocal p}
    (imp : error.Importer)
    (he_one : imp.exprs = singletonHashMap 0#u32 0#u32) :
    QuietEval tls (Body.Kernel.error.Importer.expr imp 0#u32) (0#u32, imp) := by
  have heq00 : core.cmp.impls.PartialEqU32.eq 0#u32 0#u32 = true := by decide
  have hck0_true : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (singletonHashMap 0#u32 0#u32) 0#u32 = Result.ok true := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.contains_key
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  have hidx0 : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (singletonHashMap 0#u32 0#u32) 0#u32 = Result.ok 0#u32 := by
    unfold singletonHashMap putHashMap emptyHashMap
      std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      std.collections.hash.map.HashMap.get
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  unfold Body.Kernel.error.Importer.expr
  apply QuietEval.bind (QuietEval.lift (v := (Array.make 1#usize (List.cons (0#u32, false) List.nil) (by simp)).to_slice) rfl)
  apply QuietEval.bind (a := imp)
  · rw [vec_into_singleton_eq (0#u32, false) (by simp; scalar_tac)]
    rw [Body.Kernel.error.Importer.expr_loop0.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (0#u32, false), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := true) (by rw [he_one]; exact hck0_true))
    apply MQuietEval.bind (a := Sum.inl (imp, alloc.vec.Vec.new (U32 × Bool)))
    · rw [dite_eq_left rfl]; exact MQuietEval.lift rfl
    · apply MQuietEval.call
      rw [← Body.Kernel.error.Importer.expr_loop0.eq_body, Body.Kernel.error.Importer.expr_loop0.eq_body]
      apply QuietEval.ofMutual; dsimp only
      apply MQuietEval.bind (MQuietEval.lift (v := (none, alloc.vec.Vec.new (U32 × Bool))) vec_pop_empty)
      exact MQuietEval.lift rfl
  · exact QuietEval.lift (by
      change (do
        let i1 ← std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index _ _ _ _ _ _
          imp.exprs 0#u32
        Result.ok (i1, imp)) = _
      rw [he_one, hidx0]; simp only [Bind.bind, bind_ok])

theorem quietEval_importer_expr_1 {p : Nat} {tls : ThreadLocal p}
    (imp impL : error.Importer) (t' : term.Terms)
    (he_one : imp.exprs = singletonHashMap 0#u32 0#u32)
    (hunpack1 : QuietEval tls (Body.Kernel.scope_backend.Storage.unpack imp.source.scope 1#u32) (.Sort 1#u32))
    (hlev1 : QuietEval tls (Body.Kernel.error.Importer.level imp 1#u32) (1#u32, impL))
    (hnode1 : QuietEval tls (Body.Kernel.term.Terms.node impL.target (.Sort 1#u32)) (1#u32, t'))
    (hL_exprs : impL.exprs = singletonHashMap 0#u32 0#u32) :
    QuietEval tls (Body.Kernel.error.Importer.expr imp 1#u32)
      (1#u32, { impL with target := t', exprs := pairHashMap 0#u32 0#u32 1#u32 1#u32 }) := by
  let imp' : error.Importer := { impL with target := t', exprs := pairHashMap 0#u32 0#u32 1#u32 1#u32 }
  have hne01 : core.cmp.impls.PartialEqU32.eq 0#u32 1#u32 = false := by decide
  have heq11 : core.cmp.impls.PartialEqU32.eq 1#u32 1#u32 = true := by decide
  have hck1_false : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      (singletonHashMap 0#u32 0#u32) 1#u32 = Result.ok false := by
    unfold singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.contains_key
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  have hins1 : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (singletonHashMap 0#u32 0#u32) 1#u32 1#u32 = Result.ok (none, pairHashMap 0#u32 0#u32 1#u32 1#u32) := by
    unfold pairHashMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
    have hsearch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k }
        core.cmp.EqU32 1#u32 ((KernelModel.FiniteMap.empty (K := U32) (V := U32)).put 0#u32 0#u32).entries =
        Result.ok none := by
      simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
        KernelModel.FiniteMap.search, core.cmp.EqU32, bind_ok]
    rw [hsearch, bind_ok]; dsimp only
    rw [withContents_eq _ _ (by simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase]; scalar_tac), bind_ok]; rfl
  have hidx1 : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (pairHashMap 0#u32 0#u32 1#u32 1#u32) 1#u32 = Result.ok 1#u32 := by
    unfold pairHashMap putHashMap
      std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      std.collections.hash.map.HashMap.get
    simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put,
      KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, bind_ok]
  let retT : alloc.vec.Vec (U32 × Bool) :=
    alloc.vec.Vec.from (List.cons (1#u32, true) List.nil) (by simp; scalar_tac)
  have hpushT : alloc.vec.Vec.push (alloc.vec.Vec.new (U32 × Bool)) (1#u32, true) = Result.ok retT := by
    unfold retT; rw [vec_push_eq (h := by simp; scalar_tac)]; exact congrArg Result.ok (alloc.vec.Vec.ext _ _ rfl)
  unfold Body.Kernel.error.Importer.expr
  apply QuietEval.bind (QuietEval.lift (v := (Array.make 1#usize (List.cons (1#u32, false) List.nil) (by simp)).to_slice) rfl)
  apply QuietEval.bind (a := imp')
  · rw [vec_into_singleton_eq (1#u32, false) (by simp; scalar_tac)]
    rw [Body.Kernel.error.Importer.expr_loop0.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := (some (1#u32, false), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
    apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [he_one]; exact hck1_false))
    apply MQuietEval.bind (a := Sum.inl (imp, retT))
    · rw [dite_eq_right (by decide)]
      apply MQuietEval.bind (MQuietEval.lift (v := imp.source.scope) rfl)
      apply MQuietEval.bind (MQuietEval.ofBody hunpack1)
      apply MQuietEval.bind (a := Sum.inl (imp, retT))
      · rw [dite_eq_right (by decide)]
        exact MQuietEval.lift (by rw [hpushT]; simp only [bind_ok])
      · exact MQuietEval.lift rfl
    · apply MQuietEval.call
      rw [← Body.Kernel.error.Importer.expr_loop0.eq_body, Body.Kernel.error.Importer.expr_loop0.eq_body]
      apply QuietEval.ofMutual; dsimp only
      apply MQuietEval.bind (MQuietEval.lift (v := (some (1#u32, true), alloc.vec.Vec.new (U32 × Bool))) (vec_pop_singleton _ _))
      apply MQuietEval.bind (MQuietEval.lift (v := false) (by rw [he_one]; exact hck1_false))
      apply MQuietEval.bind (a := Sum.inr (imp', 1#u32, alloc.vec.Vec.new (U32 × Bool), imp.source))
      · rw [dite_eq_right (by decide)]
        apply MQuietEval.bind (MQuietEval.lift (v := imp.source.scope) rfl)
        apply MQuietEval.bind (MQuietEval.ofBody hunpack1)
        apply MQuietEval.bind (a := Sum.inr (imp', 1#u32, alloc.vec.Vec.new (U32 × Bool), imp.source))
        · rw [dite_eq_left rfl]
          apply MQuietEval.bind (a := Sum.inl (impL, alloc.vec.Vec.new (U32 × Bool), expr_ast.Node.Sort 1#u32))
          · apply MQuietEval.bind (MQuietEval.ofBody hlev1)
            exact MQuietEval.lift rfl
          · apply MQuietEval.bind (MQuietEval.ofBody hnode1)
            exact MQuietEval.lift (by
              change (do let (_, hm) ← std.collections.hash.map.HashMap.insert _ _ _ impL.exprs 1#u32 1#u32
                         Result.ok (Sum.inr ({ impL with target := t', exprs := hm }, 1#u32, alloc.vec.Vec.new (U32 × Bool), imp.source))) = _
              rw [hL_exprs, hins1]; simp only [Bind.bind, bind_ok]; rfl)
        · exact MQuietEval.lift rfl
      · apply MQuietEval.call
        rw [← Body.Kernel.error.Importer.expr_loop0.eq_body, Body.Kernel.error.Importer.expr_loop0.eq_body]
        apply QuietEval.ofMutual; dsimp only
        apply MQuietEval.bind (MQuietEval.lift (v := (none, alloc.vec.Vec.new (U32 × Bool))) vec_pop_empty)
        exact MQuietEval.lift rfl
  · exact QuietEval.lift (by
      change (do
        let i1 ← std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index _ _ _ _ _ _
          imp'.exprs 1#u32
        Result.ok (i1, imp')) = _
      dsimp only [imp']; rw [hidx1]; simp only [Bind.bind, bind_ok])

theorem iteratorRange_next_usize_lt {a b a' : Usize} (hlt : a.val < b.val) (hinc : a'.val = a.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (some a, { start := a', «end» := b }) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) { start := a, «end» := b }
  cases hc : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } with
  | ret res =>
    change _ = Result.ok res at hc; rw [hc] at hsp
    have hok := (WP.spec_ok res).mp hsp
    rcases res with ⟨o, it'⟩
    rcases hok with ⟨hcond, hend⟩
    rw [ite_eq_left hlt] at hcond
    rcases hcond with ⟨ho, hst⟩
    subst ho
    have hst_eq : it'.start = a' := uscalar_eq_of_val (by rw [hst, hinc])
    cases it'; simp only at hst_eq hend; subst hst_eq hend; rfl
  | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
  | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)

theorem iteratorRange_next_usize_ge {a b : Usize} (hge : b.val ≤ a.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (none, { start := a, «end» := b }) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) { start := a, «end» := b }
  cases hc : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } with
  | ret res =>
    change _ = Result.ok res at hc; rw [hc] at hsp
    have hok := (WP.spec_ok res).mp hsp
    rcases res with ⟨o, it'⟩
    rcases hok with ⟨hcond, hend⟩
    rw [ite_eq_right (show ¬ (a.val < b.val) by scalar_tac)] at hcond
    rcases hcond with ⟨ho, hst⟩
    subst ho
    cases it'; simp only at hst hend; subst hst hend; rfl
  | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
  | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)

theorem quietEval_error_attach_bad {p : Nat} {tls : ThreadLocal p}
    (t2 : term.Terms) (env1 : env.Environment) (msg : String)
    (hl0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t2.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hl_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t2.u.levels.base.values) 1#usize = Result.ok none)
    (hl_bl : t2.u.levels.base.len = 1#usize)
    (hl_tail : t2.u.levels.tail = alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac))
    (hp0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref t2.scope.packed.base.values) 0#usize = Result.ok (some (packedSort 0#u32)))
    (hp_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref t2.scope.packed.base.values) 1#usize = Result.ok none)
    (hp_bl : t2.scope.packed.base.len = 1#usize)
    (hp_tail : t2.scope.packed.tail = alloc.vec.Vec.from (List.cons (packedSort 1#u32) List.nil) (by simp; scalar_tac))
    (_hn_bl : env1.names.base.len = 2#usize)
    (_hn_tail : env1.names.tail = alloc.vec.Vec.new (alloc.sync.Arc Str))
    (_hn0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
      (alloc.vec.Vec.deref env1.names.base.values) 0#usize = Result.ok (some emptyStr))
    (_hn1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
      (alloc.vec.Vec.deref env1.names.base.values) 1#usize = Result.ok (some strD)) :
    let exc := error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32
    let diag0 : error.Diagnostic := {
      exception := exc, presentation := .Text msg,
      contexts := alloc.vec.Vec.new String, storage := none,
      provisional_constants := alloc.vec.Vec.new declaration.Signature }
    let diag1 : error.Diagnostic := {
      diag0 with storage := some {
        terms := { terms2 with scope := scope2 },
        names := emptyHashMap U32 (alloc.sync.Arc Str),
        exception := exc,
        legacy_nodes := emptyHashMap U32 expr_ast.Node,
        provisional_constants := alloc.vec.Vec.new declaration.Signature } }
    QuietEval tls
      (Body.Kernel.error.ErrorDiagnostic.attach (error_ast.Error.Invalid diag0) t2 env1)
      (error_ast.Error.Invalid diag1) := by
  intro exc diag0 diag1
  let imp0 : error.Importer := {
    source := t2, target := initTerms,
    exprs := emptyHashMap U32 U32, levels := emptyHashMap U32 U32 }
  let imp0L : error.Importer := { imp0 with levels := singletonHashMap 0#u32 0#u32 }
  let imp1 : error.Importer := {
    imp0L with target := { initTerms with scope := scope1 }, exprs := singletonHashMap 0#u32 0#u32 }
  let imp1L : error.Importer := {
    imp1 with target := { terms2 with scope := scope1 }, levels := pairHashMap 0#u32 0#u32 1#u32 1#u32 }
  let imp2 : error.Importer := {
    imp1L with target := { terms2 with scope := scope2 }, exprs := pairHashMap 0#u32 0#u32 1#u32 1#u32 }
  have hunpack0 : QuietEval tls (Body.Kernel.scope_backend.Storage.unpack t2.scope 0#u32) (.Sort 0#u32) :=
    quietEval_storage_unpack_sort_of_index t2.scope 0#u32 0#u32 0#usize (cast_u32_to_usize_eq rfl) (by
      unfold Body.Kernel.scope_backend.Storage.packed_uncached
        Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
      apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort 0#u32))
      · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
          unfold verified_arena.Arena.base_len storage.Base.impl.len
          simp [alloc.sync.Arc.deref, lift, hp_bl]))
        rw [dite_eq_left (show 0#usize < 1#usize by decide)]
        apply QuietEval.bind (QuietEval.lift (v := t2.scope.packed.base) (by
          unfold verified_arena.Arena.impl.base; simp [alloc.sync.Arc.deref]))
        unfold Body.Kernel.storage.producer.Base.get_uncached.i3510394583.LeapRefinement.Host.Generated.Bodies.L000_8
        apply QuietEval.bind (QuietEval.lift hp0)
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref]))
  have hunpack1 : QuietEval tls (Body.Kernel.scope_backend.Storage.unpack t2.scope 1#u32) (.Sort 1#u32) :=
    quietEval_storage_unpack_sort_of_index t2.scope 1#u32 1#u32 1#usize (cast_u32_to_usize_eq rfl) (by
      unfold Body.Kernel.scope_backend.Storage.packed_uncached
        Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
      apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort 1#u32))
      · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
          unfold verified_arena.Arena.base_len storage.Base.impl.len
          simp [alloc.sync.Arc.deref, lift, hp_bl]))
        rw [dite_eq_right (show ¬ (1#usize < 1#usize) by decide)]
        apply QuietEval.bind (quietEval_arena_index_packed_tail_L000_9 t2.scope.packed 1#usize 0#usize (packedSort 1#u32) hp_none1
          (by rw [hp_bl]; apply uscalar_eq_of_val; change (1#usize.bv - 1#usize.bv).toNat = 0; rw [BitVec.sub_self]; rfl)
          (by rw [hp_tail]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref]))
  have hlev0 : QuietEval tls (Body.Kernel.error.Importer.level imp0 0#u32) (0#u32, imp0L) :=
    quietEval_importer_level_0 imp0 initUniverses rfl
      (quietEval_arena_index_univ_base_L000_5 t2.u.levels 0#usize .Zero hl0)
      quietEval_universes_level_hit_0
  have hlev1 : QuietEval tls (Body.Kernel.error.Importer.level imp1 1#u32) (1#u32, imp1L) :=
    quietEval_importer_level_1 imp1 universes2 rfl
      (quietEval_arena_index_univ_tail_L000_5 t2.u.levels 1#usize 0#usize (.Succ 0#u32) hl_none1
        (by rw [hl_bl]; apply uscalar_eq_of_val; change (1#usize.bv - 1#usize.bv).toNat = 0; rw [BitVec.sub_self]; rfl)
        (by rw [hl_tail]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
            simp [alloc.vec.Vec.deref]))
      quietEval_universes_level_0_to_1
  have hexpr0 : QuietEval tls (Body.Kernel.error.Importer.expr imp0 0#u32) (0#u32, imp1) :=
    quietEval_importer_expr_0 imp0 imp0L { initTerms with scope := scope1 } rfl hunpack0 hlev0
      (by unfold Body.Kernel.term.Terms.node
          apply QuietEval.bind (quietEval_storage_construct_prop initUnivArena.tail
            (by unfold initUnivArena; simp) (by unfold initUnivArena; rfl))
          exact QuietEval.lift (by simp [core.option.Option.expect, imp0L, imp0, initTerms])) rfl
  have hexpr0_hit : QuietEval tls (Body.Kernel.error.Importer.expr imp1 0#u32) (0#u32, imp1) :=
    quietEval_importer_expr_0_hit imp1 rfl
  have hexpr1 : QuietEval tls (Body.Kernel.error.Importer.expr imp1 1#u32) (1#u32, imp2) :=
    quietEval_importer_expr_1 imp1 imp1L { terms2 with scope := scope2 } rfl hunpack1 hlev1
      (by unfold Body.Kernel.term.Terms.node
          apply QuietEval.bind quietEval_storage_construct_type
          exact QuietEval.lift (by simp [core.option.Option.expect, imp1L, initTerms, terms2])) rfl
  have hcl_exc : error.KernelException.Insts.CoreCloneClone.clone exc = Result.ok exc := by
    have hcl_u32 : alloc.vec.CloneVec.clone core.clone.CloneU32 (alloc.vec.Vec.new U32) =
        Result.ok (alloc.vec.Vec.new U32) := by
      unfold alloc.vec.CloneVec.clone
      have hsp := Slice.clone_spec (clone := core.clone.CloneU32.clone)
        (s := (alloc.vec.Vec.new U32).slice) (fun _ _ => rfl)
      cases hc : Slice.clone core.clone.CloneU32.clone (alloc.vec.Vec.new U32).slice with
      | ret s' =>
        change _ = Result.ok s' at hc; rw [hc] at hsp
        have hs' := (WP.spec_ok s').mp hsp; subst hs'; simp
      | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
      | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
    unfold exc declDef error.KernelException.Insts.CoreCloneClone.clone
      declaration.Declaration.Insts.CoreCloneClone.clone
      declaration.Signature.Insts.CoreCloneClone.clone
      env.Hints.Insts.CoreCloneClone.clone
      declaration.Safety.Insts.CoreCloneClone.clone
    simp [hcl_u32, core.clone.CloneU32, lift, bind_ok]
  have hcl_prov : alloc.vec.CloneVec.clone declaration.Signature.Insts.CoreCloneClone
      (alloc.vec.Vec.new declaration.Signature) = Result.ok (alloc.vec.Vec.new declaration.Signature) := by
    unfold alloc.vec.CloneVec.clone
    have hsp := Slice.clone_spec (clone := declaration.Signature.Insts.CoreCloneClone.clone)
      (s := (alloc.vec.Vec.new declaration.Signature).slice) (fun _ hmem => by
        unfold alloc.vec.Vec.slice alloc.vec.Vec.new alloc.vec.Vec.from at hmem; simp at hmem)
    cases hc : Slice.clone declaration.Signature.Insts.CoreCloneClone.clone (alloc.vec.Vec.new declaration.Signature).slice with
    | ret s' =>
      change _ = Result.ok s' at hc; rw [hc] at hsp
      have hs' := (WP.spec_ok s').mp hsp; subst hs'; simp
    | vis e k => rw [hc] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hc] at hsp; exact False.elim (WP.spec_div.mp hsp)
  unfold Body.Kernel.error.ErrorDiagnostic.attach
  apply QuietEval.bind (QuietEval.lift (v := (diag0, error_ast.Error.Invalid)) rfl)
  apply QuietEval.bind (a := diag1)
  · unfold Body.Kernel.error.Diagnostic.attach
    rw [dite_eq_right (show ¬ core.option.Option.is_some diag0.storage = true by simp [diag0, core.option.Option.is_some])]
    apply QuietEval.bind quietEval_terms_new
    apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 U32) (hashMap_default_ok U32 U32))
    apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 U32) (hashMap_default_ok U32 U32))
    apply QuietEval.bind (QuietEval.lift (v := exc) hcl_exc)
    apply QuietEval.bind (a := (exc, imp2))
    · unfold Body.Kernel.error.KernelException.import_exprs
      apply QuietEval.bind hexpr0
      apply QuietEval.bind hexpr0_hit
      apply QuietEval.bind hexpr1
      exact QuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new declaration.Signature) hcl_prov)
      apply QuietEval.bind (a := (imp2, alloc.vec.Vec.new declaration.Signature, 0#usize))
      · rw [Body.Kernel.error.Diagnostic.attach_loop0.eq_body]
        apply QuietEval.ofMutual; dsimp only
        rw [dite_eq_right (by simp [alloc.vec.Vec.len])]
        exact MQuietEval.lift rfl
      · apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 expr_ast.Node) (hashMap_default_ok U32 expr_ast.Node))
        apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 (alloc.sync.Arc Str)) (hashMap_default_ok U32 (alloc.sync.Arc Str)))
        apply QuietEval.bind (QuietEval.lift (v := (diag0.presentation, emptyHashMap U32 expr_ast.Node, emptyHashMap U32 (alloc.sync.Arc Str))) rfl)
        exact QuietEval.lift rfl
  · exact QuietEval.lift rfl


private theorem stringOfStr_toStr (s : String) (hle : s.toByteArray.size ≤ U32.max) :
    StdModel.stringOfStr (toStr s) = Result.ok s := by
  rw [toStr_eq s hle]
  unfold StdModel.stringOfStr toStrOfLe
  have hround : String.fromUTF8? s.toByteArray = some s := by
    simp [String.fromUTF8?, s.isValidUTF8]
  have hba : ByteArray.mk ((((Slice.from (s.toByteArray.toList.map
      (fun x : UInt8 => (⟨x.toNat, by cases x; simp only [UInt8.toNat_ofBitVec, UScalarTy.U8_numBits_eq, Nat.reducePow]; omega⟩ : U8)))
      (by simp only [List.length_map, ByteArray.length_toList]; exact hle.trans (by scalar_tac))).val).map
      (fun b => UInt8.ofNat b.val)).toArray) = s.toByteArray := by
    apply ByteArray.ext
    apply Array.ext'
    simp only [Slice.from_val, List.map_map]
    have hlist : s.toByteArray.toList = s.toByteArray.data.toList := by
      exact Leap.Refinement.Terms.byteArray_toList_eq_data_toList s.toByteArray
    rw [hlist]
    conv_rhs => rw [← List.map_id s.toByteArray.data.toList]
    apply List.map_congr_left
    intro b _
    change UInt8.ofNat b.toNat = b
    exact UInt8.ofNat_toNat
  rw [hba, hround]

private theorem errorDiagnostic_structured_bad
    (exc : error.KernelException) :
    error.ErrorDiagnostic.structured
      (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
      exc (toStr "value does not have the declared type") =
    Result.ok (error_ast.Error.Invalid {
      exception := exc,
      presentation := .Text "value does not have the declared type",
      contexts := alloc.vec.Vec.new String, storage := none,
      provisional_constants := alloc.vec.Vec.new declaration.Signature }) := by
  have hfrom_msg : StdModel.stringOfStr (toStr "value does not have the declared type") =
      Result.ok "value does not have the declared type" :=
    stringOfStr_toStr "value does not have the declared type" (by
      have : "value does not have the declared type".toByteArray.size = 37 := by decide
      scalar_tac)
  unfold error.ErrorDiagnostic.structured error.ErrorDiagnostic.with_presentation
    error.Diagnostic.new
    core.convert.IntoFrom core.convert.IntoFrom.into
    alloc.string.String.Insts.CoreConvertFromShared0Str
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
  have h := hfrom_msg
  dsimp only
  rw [h]; simp only [bind_ok]

private theorem quietEval_check_decl_bad_wrap {p : Nat} {tls : ThreadLocal p}
    (t t2 : term.Terms) (fb : term.Frozen) (env1 : env.Environment) (s : nbe.Store)
    (en0 en_start en2 en4 : nbe.Engine) (b0 : limits.Budget) (v1 : nbe.V)
    (diag0 diag : error.Diagnostic)
    (hfr : term.Terms.frozen t = Result.ok fb)
    (hcl_params : alloc.vec.CloneVec.clone core.clone.CloneU32 (envDeclDef 0#u32).params = Result.ok (alloc.vec.Vec.new U32))
    (hen0_eval : QuietEval tls
      (Body.Kernel.nbe.Engine.new witnessLimits.config t (some fb) env1 initContext s (alloc.vec.Vec.new U32) false false) en0)
    (hen_start : en_start = { en0 with native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT, budget := b0, region_at := core.num.Usize.saturating_add (alloc.vec.Vec.len en0.s.vals) nbe.region.REGION_TRIGGER })
    (hb0 : b0 = { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none })
    (htel : QuietEval tls (Body.Kernel.nbe.Engine.check_telescope en_start 0#u32) (.Ok 1#u32, en2))
    (hchk_val : QuietEval tls (Body.Kernel.nbe.Engine.check_value en2 0#u32 0#u32) (.Ok false, en4))
    (hinfer_term : QuietEval tls (Body.Kernel.nbe.Engine.infer_term en4 true 0#u32) (.Ok v1, en4))
    (hread_back : QuietEval tls (Body.Kernel.nbe.Engine.read_back en4 v1) (.Ok 1#u32, { en4 with t := t2 }))
    (hstruct : error.ErrorDiagnostic.structured
      (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
      (error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32)
      (toStr "value does not have the declared type") = Result.ok (error_ast.Error.Invalid diag0))
    (hreached : en4.budget.reached = none)
    (hwant : en4.wanted = none)
    (hdiag0_exc : diag0.exception = error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32)
    (hattach : QuietEval tls (Body.Kernel.error.ErrorDiagnostic.attach (error_ast.Error.Invalid diag0) t2 env1)
      (error_ast.Error.Invalid diag)) :
    QuietEval tls
      (Body.Kernel.check.check_declaration t env1 initContext s
        (envDeclDef 0#u32) (some 0#u32) false witnessLimits)
      (t2, en4.s, .Err (error_ast.Error.Invalid diag)) := by
  subst hen_start hb0
  let bS : limits.Budget := { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none }
  let enS : nbe.Engine := { en0 with native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT, budget := bS, region_at := core.num.Usize.saturating_add (alloc.vec.Vec.len en0.s.vals) nbe.region.REGION_TRIGGER }
  have hchk_typed : QuietEval tls
      (Body.Kernel.check.check_typed enS (envDeclDef 0#u32) (some 0#u32) false)
      (.Err (error_ast.Error.Invalid diag0), { en4 with t := t2 }) := by
    unfold Body.Kernel.check.check_typed Body.Kernel.nbe.Engine.check_decl_type
      Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Generated.Bodies.L022_0
    apply QuietEval.bind (a := (.Ok 1#u32, en2))
    · apply QuietEval.bind htel; exact QuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift (v := core.result.Result.Ok 1#u32) (by unfold core.result.Result.map_err; rfl))
      dsimp only
      apply QuietEval.bind (a := Sum.inl en2)
      · rw [dite_eq_right (by decide)]; exact QuietEval.lift rfl
      · apply QuietEval.bind (a := (.Ok false, en4))
        · unfold Body.Kernel.nbe.Engine.check_decl_value
            Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Generated.Bodies.L022_0
          apply QuietEval.bind hchk_val; exact QuietEval.lift rfl
        · apply QuietEval.bind (QuietEval.lift (v := Sum.inl en4) (by simp))
          apply QuietEval.bind hinfer_term
          apply QuietEval.bind hread_back
          exact QuietEval.lift (by
            have hcl_new : alloc.vec.CloneVec.clone core.clone.CloneU32 (alloc.vec.Vec.new U32) =
                Result.ok (alloc.vec.Vec.new U32) := hcl_params
            simp only [envDeclDef, bind_ok, Bool.false_eq_true, ↓reduceIte]
            change (do
              let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 (alloc.vec.Vec.new U32)
              let (en7, declaration1) ←
                Result.ok ({ en4 with t := t2 }, declaration.Declaration.Definition
                  { «name» := 1#u32, params := v, ty := 0#u32 } 0#u32 env.Hints.Abbrev declaration.Safety.Safe)
              let e ← error.ErrorDiagnostic.structured (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
                (error.KernelException.DeclTypeMismatch declaration1 1#u32) (toStr "value does not have the declared type")
              Result.ok (core.result.Result.Err e, en7)) = _
            rw [hcl_new]; simp only [Bind.bind, bind_ok]
            change (do
              let e ← error.ErrorDiagnostic.structured (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
                (error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32) (toStr "value does not have the declared type")
              Result.ok (core.result.Result.Err e, { en4 with t := t2 })) = _
            rw [hstruct]; simp only [Bind.bind, bind_ok])
  unfold Body.Kernel.check.check_declaration
  apply QuietEval.bind (QuietEval.lift (v := false) (by unfold initContext synthetic.Context.impl.live; rfl))
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := (t2, en4.s, .Err (error_ast.Error.Invalid diag0)))
  · rw [Body.Kernel.check.check_declaration_loop.eq_body]
    apply QuietEval.ofMutual; dsimp only
    apply MQuietEval.bind (MQuietEval.lift (v := fb) hfr)
    apply MQuietEval.bind (MQuietEval.lift (v := alloc.vec.Vec.new U32) hcl_params)
    apply MQuietEval.bind (MQuietEval.ofBody hen0_eval)
    apply MQuietEval.bind (MQuietEval.lift (v := { en0 with native := nbe.Native.OnDemand }) (by unfold nbe.Engine.native_on_demand; rfl))
    apply MQuietEval.bind (MQuietEval.lift (v := 0#u32) (by unfold witnessLimits limits.Limits.impl.max_rec_depth; rfl))
    apply MQuietEval.bind (MQuietEval.lift (v := { en0 with native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT }) (by
      unfold nbe.Engine.limit_recursion limits.recursion_limit; simp [bind_ok]))
    apply MQuietEval.bind (MQuietEval.lift (v := { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none }) (by unfold limits.Budget.from; rfl))
    apply MQuietEval.bind (MQuietEval.lift (v := { en0 with
      native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT, budget := { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none },
      region_at := core.num.Usize.saturating_add (alloc.vec.Vec.len en0.s.vals) nbe.region.REGION_TRIGGER }) (by
        unfold nbe.Engine.start_attempt limits.Budget.is_limited
        simp only [witnessLimits, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]))
    apply MQuietEval.bind (MQuietEval.ofBody hchk_typed)
    apply MQuietEval.bind (MQuietEval.lift (v := core.result.Result.Err (error_ast.Error.Invalid diag0)) (by
      unfold limits.Budget.finish; simp [hreached]))
    apply MQuietEval.bind (MQuietEval.lift (v := none) (by
      unfold nbe.Engine.impl.wanted; simp [hwant]))
    apply MQuietEval.bind (MQuietEval.lift (v := (t2, en4.s)) (by unfold nbe.Engine.into_parts; rfl))
    exact MQuietEval.lift rfl
  · apply QuietEval.bind (a := core.result.Result.Err (error_ast.Error.Invalid diag))
    · apply QuietEval.bind (a := error_ast.Error.Invalid diag0)
      · unfold Body.Kernel.check.declaration_error
        apply QuietEval.bind (QuietEval.lift (v := false) (by
          unfold error.ErrorDiagnostic.is_unknown_local error.ErrorDiagnostic.exception
            error.ErrorDiagnostic.diagnostic
          simp only [hdiag0_exc, bind_ok]))
        rw [dite_eq_right (by decide)]; exact QuietEval.lift rfl
      · apply QuietEval.bind hattach
        exact QuietEval.lift rfl
    · exact QuietEval.lift rfl

private theorem quietEval_check_decl_bad_step1 {p : Nat} {tls : ThreadLocal p}
    (en_start : nbe.Engine) (packedSlice : Slice scope_backend.PackedNode)
    (hregion : en_start.region = none)
    (hpk0 : en_start.packed = packedSlice)
    (hp_len : 1 ≤ packedSlice.val.length)
    (hp0 : packedSlice.val[0]'(by omega) = packedSort 0#u32)
    (hl_bl : en_start.t.u.levels.base.len = 1#usize)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref en_start.t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hu0_en : en_start.s.u = initUniverses)
    (hvals_len0 : en_start.s.vals.val.length = 1)
    (henvs_at0 : en_start.s.envs.val[0]? = some (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64))
    (hsorts_slots0 : en_start.s.sorts.slots.val = [])
    (hsorts_len0 : en_start.s.sorts.len = 0#usize)
    (hsorts_lim0 : en_start.s.sorts.limit = 0#usize)
    (himp_slots0 : en_start.s.imported.slots.val = [])
    (himp_len0 : en_start.s.imported.len = 0#usize)
    (himp_lim0 : en_start.s.imported.limit = 0#usize) :
    ∃ (imp1 : table.Table U32) (sorts1 : table.Table nbe.V) (vals1 : alloc.vec.Vec nbe.Slot) (v1 : nbe.V),
      let en2 : nbe.Engine := { en_start with s := { en_start.s with u := universes2, imported := imp1, vals := vals1, sorts := sorts1 } }
      imp1.slots.val = (List.replicate 1024 { key := table.EMPTY, value := en_start.s.imported.filler }).set (tableHome1024 0#u64).val { key := tableWordsVal 0#u64, value := 0#u32 } ∧
      imp1.slots.val.length = 1024 ∧
      imp1.len = 1#usize ∧
      imp1.shift = 54#u32 ∧
      sorts1.slots.val = (List.replicate 1024 { key := table.EMPTY, value := en_start.s.sorts.filler }).set (tableHome1024 1#u64).val { key := tableWordsVal 1#u64, value := v1 } ∧
      sorts1.slots.val.length = 1024 ∧
      sorts1.len = 1#usize ∧
      sorts1.limit = 784#usize ∧
      sorts1.shift = 54#u32 ∧
      v1 = 1#u32 ∧
      vals1.val.length = 2 ∧
      (∀ (h : v1.val < vals1.val.length), vals1.val[v1.val]'h = { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE }) ∧
      QuietEval tls (Body.Kernel.nbe.Engine.check_telescope en_start 0#u32) (.Ok 1#u32, en2) := by
  have hk0 : scope_backend.PackedNode.impl.kind (packedSort 0#u32) = Result.ok .Sort := by
    unfold packedSort scope_backend.PackedNode.impl.kind; simp
  have hun_0 : scope_backend.PackedNode.unary (packedSort 0#u32) = Result.ok 0#u32 := by
    unfold packedSort scope_backend.PackedNode.unary; simp
  obtain ⟨imp1, himp1_slots, himp1_len, himp1_1, _, himp1_shift, _, himp1_eval⟩ :=
    quietEval_engine_import_level_0_miss en_start hu0_en himp_slots0 himp_len0 himp_lim0 hl_get0 (by rw [hl_bl]; decide)
  let en1 : nbe.Engine := { en_start with s := { en_start.s with u := initUniverses, imported := imp1 } }
  let v1 : nbe.V := U32.ofNatCore en1.s.vals.val.length (by simp [en1, hvals_len0])
  have hv1_eq : v1 = 1#u32 := uscalar_eq_of_val (by simp [v1, en1, hvals_len0, U32.ofNatCore_val_eq])
  obtain ⟨sorts1, hsorts_ins1, hsorts1_slots, hsorts1_len, hsorts1_1, hsorts1_lim, hsorts1_shift, _⟩ :=
    table_empty_insert_ok nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en1.s.sorts (fun _ => rfl) hsorts_slots0 hsorts_len0 hsorts_lim0 1#u64 v1
  have hsorts0_get1 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en1.s.sorts (core.convert.num.FromU64U32.from 1#u32) = Result.ok none :=
    by unfold table.Table.get; simp [en1, hsorts_len0]
  obtain ⟨vals1, hvals1_eq, hsort1_ok⟩ :=
    nbe_engine_sort_miss { en1 with s := { en1.s with u := universes2 } } 1#u32 sorts1 hregion
      (by simp [en1, hvals_len0]) hsorts0_get1
      (by rw [fromU64U32_eq 1#u32 1#u64 rfl]; exact hsorts_ins1)
  have hvals1_len : vals1.val.length = 2 := by rw [hvals1_eq]; simp [en1, hvals_len0]
  have hv1_val : v1.val = 1 := by simp [hv1_eq]
  have hvals1_at1 : vals1.val[v1.val]'(by rw [hv1_val, hvals1_len]; decide) =
      { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE } := by
    simp [hv1_val, hvals1_eq, en1, hvals_len0]
  let en2 : nbe.Engine := { en1 with s := { en1.s with u := universes2, vals := vals1, sorts := sorts1 } }
  have hinfer0_first : QuietEval tls (Body.Kernel.nbe.Engine.infer en_start true nbe.ROOT 0#u32) (.Ok v1, en2) :=
    quietEval_engine_infer_sort en_start en1 en2 0#u32 0#u32 0#u32 1#u32 universes2 v1 (packedSort 0#u32)
      (by simp [hpk0]; omega) (by simp [hpk0, hp0]) hk0 hun_0
      himp1_eval (by simp [en1, henvs_at0])
      (quietEval_verified_level_scope_allowed_zero initUnivArena _ rfl
        (by unfold initUnivArena core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get; simp [alloc.vec.Vec.deref]))
      quietEval_universes_level_0_to_1 hsort1_ok
  have htel : QuietEval tls (Body.Kernel.nbe.Engine.check_telescope en_start 0#u32) (.Ok 1#u32, en2) :=
    quietEval_engine_check_telescope_sort en_start en2 0#u32 1#u32 v1 (packedSort 0#u32)
      (by simp [hpk0]; omega) (by simp [hpk0, hp0]) hk0
      hinfer0_first (by rw [hv1_eq, hvals1_len]; decide) hvals1_at1
  exact ⟨imp1, sorts1, vals1, v1, himp1_slots, himp1_len, himp1_1, himp1_shift,
    hsorts1_slots, hsorts1_len, hsorts1_1, hsorts1_lim, hsorts1_shift, hv1_eq, hvals1_len,
    fun _ => hvals1_at1, htel⟩

theorem quietEval_check_declaration_bad {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms) (env1 : env.Environment) (s : nbe.Store)
    (hs : StoreInitFields s)
    (packedSlice : Slice scope_backend.PackedNode)
    (extraSlice : Slice (Array U32 2#usize))
    (hp_priv : t.scope.packed.«private» = true)
    (he_priv : t.scope.extra.«private» = true)
    (hpack : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.packed.base) = Result.ok packedSlice)
    (hextra : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.extra.base) = Result.ok extraSlice)
    (hcc : ∃ dm, env.Environment.impl.checking_cache env1 = Result.ok dm)
    (hp_len : 1 ≤ packedSlice.val.length)
    (hp0 : packedSlice.val[0]'(by omega) = packedSort 0#u32)
    (hpacked_bl : t.scope.packed.base.len = 1#usize)
    (hp_base0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref t.scope.packed.base.values) 0#usize = Result.ok (some (packedSort 0#u32)))
    (hp_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref t.scope.packed.base.values) 1#usize = Result.ok none)
    (hp_tail : t.scope.packed.tail = alloc.vec.Vec.new scope_backend.PackedNode)
    (hs_bl : t.scope.base_len = 1#usize)
    (hh_packed : t.scope.hints.packed = none)
    (hh_min : t.scope.hints.min_id = 0#u32)
    (hh_priv : t.scope.hints.heads.«private» = true)
    (hh_tail : t.scope.hints.heads.tail = emptyHashMap U32 U32)
    (hh_base : t.scope.hints.heads.base = singletonMap tagSort0 0#u32)
    (hm_priv : t.u.map.«private» = true)
    (hm_tail : t.u.map.tail = emptyHashMap level_ast.Univ U32)
    (hm_base : t.u.map.base = singletonMap level_ast.Univ.Zero 0#u32)
    (hl_bl : t.u.levels.base.len = 1#usize)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hl_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 1#usize = Result.ok none)
    (hl_tail : t.u.levels.tail = alloc.vec.Vec.new level_ast.Univ)
    (hn_bl : env1.names.base.len = 2#usize)
    (hn_tail : env1.names.tail = alloc.vec.Vec.new (alloc.sync.Arc Str))
    (hn0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
      (alloc.vec.Vec.deref env1.names.base.values) 0#usize = Result.ok (some emptyStr))
    (hn1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
      (alloc.vec.Vec.deref env1.names.base.values) 1#usize = Result.ok (some strD)) :
    let exc := error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32
    let diag : error.Diagnostic := {
      exception := exc,
      presentation := .Text "value does not have the declared type",
      contexts := alloc.vec.Vec.new String,
      storage := some {
        terms := { terms2 with scope := scope2 },
        names := emptyHashMap U32 (alloc.sync.Arc Str),
        exception := exc,
        legacy_nodes := emptyHashMap U32 expr_ast.Node,
        provisional_constants := alloc.vec.Vec.new declaration.Signature },
      provisional_constants := alloc.vec.Vec.new declaration.Signature }
    ∃ (t' : term.Terms) (s' : nbe.Store),
      QuietEval tls
        (Body.Kernel.check.check_declaration t env1 initContext s
          (envDeclDef 0#u32) (some 0#u32) false witnessLimits)
        (t', s', .Err (error_ast.Error.Invalid diag)) := by
  intro exc diag
  have hfr : term.Terms.frozen t = Result.ok { packed := t.scope.packed.base, extra := t.scope.extra.base } := by
    unfold term.Terms.frozen scope_backend.Storage.frozen_bases verified_arena.Arena.shared_base
    simp [hp_priv, he_priv, massert, alloc.sync.Arc.clone, bind_ok]
  have hcl_params := clone_witness_params 0#u32
  obtain ⟨en0, hen0_eval, ht0, henv0, hctx0, hpk0, hex0, hpar0, huns0, hd0, hdep0, hlim0, hregion, heag0,
    hwant0, hpr0, hab0, hfail0, hu0_en, hvals0, henvs0, hsorts0, himp0, hconsts0, hleq0, hprop0,
    heq0, hun0⟩ :=
    quietEval_engine_new (cfg := witnessLimits.config) t { packed := t.scope.packed.base, extra := t.scope.extra.base }
      env1 s hs packedSlice extraSlice hpack hextra hcc
  let b0 : limits.Budget := { left := witnessLimits.heartbeats, cancel := witnessLimits.cancel, reached := none }
  let en_start : nbe.Engine := { en0 with native := nbe.Native.OnDemand, depth_limit := nbe.DEPTH_LIMIT, budget := b0, region_at := core.num.Usize.saturating_add (alloc.vec.Vec.len en0.s.vals) nbe.region.REGION_TRIGGER }
  have hk0 : scope_backend.PackedNode.impl.kind (packedSort 0#u32) = Result.ok .Sort := by
    unfold packedSort scope_backend.PackedNode.impl.kind; simp
  have hun_0 : scope_backend.PackedNode.unary (packedSort 0#u32) = Result.ok 0#u32 := by
    unfold packedSort scope_backend.PackedNode.unary; simp
  rcases hs with ⟨_, hsvals, hsenvs, hsorts_len0, hsorts_slots0, hsorts_lim0,
    himp_len0, himp_slots0, himp_lim0, hcon_len0, hcon_s0, hcon_lim0, hsleq, _, _, _, _, _, _,
    hseq0, hun0_len, hun0_slots, hun0_lim⟩
  have hvals_len0 : en_start.s.vals.val.length = 1 := by
    simp [en_start, hvals0, hsvals]
  have henvs_at0 : en_start.s.envs.val[0]? = some (nbe.EnvNode.mk nbe.ROOT 0#u32 0#u32 nbe.NONE nbe.ROOT nbe.ROOT 0#u64) := by
    simp only [en_start, henvs0, hsenvs]; rfl
  have hpacked : 0 < en_start.packed.val.length := by change 1 ≤ en0.packed.val.length; rw [hpk0]; exact hp_len
  have hat : en_start.packed.val[0]'hpacked = packedSort 0#u32 := by
    change en0.packed.val[0]'hpacked = _
    simp only [hpk0, hp0]
  -- 1. check_decl_type on Sort 0: imports 0 -> 0, creates universes2, pushes v1 = Sort 1 at index 1
  obtain ⟨imp1, sorts1, vals1, v1, himp1_slots, himp1_len, himp1_1, himp1_shift,
    hsorts1_slots, hsorts1_len, hsorts1_1, hsorts1_lim, hsorts1_shift, hv1_eq, hvals1_len,
    hvals1_at1_fn, htel⟩ :=
    quietEval_check_decl_bad_step1 en_start packedSlice hregion hpk0 hp_len hp0
      (by simp [en_start, ht0, hl_bl]) (by simp [en_start, ht0]; exact hl_get0)
      hu0_en hvals_len0 henvs_at0
      (by simp [en_start, hsorts0, hsorts_slots0]) (by simp [en_start, hsorts0, hsorts_len0]) (by simp [en_start, hsorts0, hsorts_lim0])
      (by simp [en_start, himp0, himp_slots0]) (by simp [en_start, himp0, himp_len0]) (by simp [en_start, himp0, himp_lim0])
  have hvals1_at1 : vals1.val[v1.val]'(by rw [hv1_eq, hvals1_len]; decide) =
      { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE } := hvals1_at1_fn _
  let en2 : nbe.Engine := { en_start with s := { en_start.s with u := universes2, imported := imp1, vals := vals1, sorts := sorts1 } }
  -- 2. check_decl_value on (0, 0): infer 0 hits Sort 1 (v1), eval 0 pushes Sort 0 (v2), conv_types v1 v2 = false
  have himp_hit0 : QuietEval tls (Body.Kernel.nbe.Engine.import_level en2 0#u32) (0#u32, en2) :=
    quietEval_engine_import_level_hit en2 0#u32 0#u32 (by
      rw [fromU64U32_eq 0#u32 0#u64 rfl]
      exact table_get_slot_hit core.marker.CopyU32 core.default.DefaultU32 imp1 0#u64 0#u32
        himp1_len himp1_shift (by rw [himp1_1]; decide) (tableWordsVal_ne_empty_of_lt (by scalar_tac))
        (by simp only [himp1_slots]; rw [List.getElem_set_self]))
  have hsorts1_get1 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en2.s.sorts (core.convert.num.FromU64U32.from 1#u32) = Result.ok (some v1) := by
    rw [fromU64U32_eq 1#u32 1#u64 rfl]
    exact table_get_slot_hit nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts1 1#u64 v1
      hsorts1_len hsorts1_shift (by rw [hsorts1_1]; decide) (tableWordsVal_ne_empty_of_lt (by scalar_tac))
      (by simp only [hsorts1_slots]; rw [List.getElem_set_self])
  have hinfer0_hit : QuietEval tls (Body.Kernel.nbe.Engine.infer en2 true nbe.ROOT 0#u32) (.Ok v1, en2) :=
    quietEval_engine_infer_sort en2 en2 en2 0#u32 0#u32 0#u32 1#u32 universes2 v1 (packedSort 0#u32)
      hpacked hat hk0 hun_0
      himp_hit0 henvs_at0
      (quietEval_verified_level_scope_allowed_zero univArena2 _ rfl
        (by unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get; simp [alloc.vec.Vec.deref]))
      quietEval_universes_level_hit_1_in_u2 (nbe_engine_sort_hit en2 1#u32 v1 hsorts1_get1)
  have hsorts1_emp0 : (sorts1.slots.val[(tableHome1024 0#u64).val]'(by rw [hsorts1_len]; exact tableHome1024_lt _)).key = table.EMPTY := by
    simp only [hsorts1_slots]
    have hne : (tableHome1024 1#u64).val ≠ (tableHome1024 0#u64).val := by rw [tableHome1024_0, tableHome1024_1]; decide
    rw [list_getElem_set_replicate_ne _ _ _ _ _ (tableHome1024_lt _) hne]
  have hsorts1_get0 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en2.s.sorts (core.convert.num.FromU64U32.from 0#u32) = Result.ok none := by
    rw [fromU64U32_eq 0#u32 0#u64 rfl]
    exact table_get_slot_empty nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts1 0#u64
      hsorts1_len hsorts1_shift hsorts1_emp0
  let v2 : nbe.V := U32.ofNatCore en2.s.vals.val.length (by simp [en2, hvals1_len])
  have hv2_eq : v2 = 2#u32 := uscalar_eq_of_val (by simp [v2, en2, hvals1_len, U32.ofNatCore_val_eq])
  obtain ⟨sorts2, hsorts_ins2, hsorts2_slots, hsorts2_len, hsorts2_2, -, hsorts2_shift, -⟩ :=
    table_insert_slot_empty nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts1 0#u64 v2
      hsorts1_len hsorts1_shift hsorts1_lim (by rw [hsorts1_1]; scalar_tac) hsorts1_emp0
  obtain ⟨vals2, hvals2_eq, hsort2_ok⟩ :=
    nbe_engine_sort_miss en2 0#u32 sorts2 hregion (by simp [en2, hvals1_len]) hsorts1_get0
      (by rw [fromU64U32_eq 0#u32 0#u64 rfl]; exact hsorts_ins2)
  have hvals2_len : vals2.val.length = 3 := by rw [hvals2_eq]; simp [en2, hvals1_len]
  have hvals2_at1 : vals2.val[v1.val]'(by rw [hv1_eq, hvals2_len]; decide) =
      { val := nbe.Val.Sort 1#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE } := by
    have h1lt : v1.val < vals1.val.length := by rw [hv1_eq, hvals1_len]; decide
    simp only [hvals2_eq, en2]
    rw [List.getElem_append_left h1lt]; exact hvals1_at1
  have hv2_val : v2.val = 2 := by simp [hv2_eq]
  have hvals2_at2 : vals2.val[v2.val]'(by rw [hv2_val, hvals2_len]; decide) =
      { val := nbe.Val.Sort 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE } := by
    simp [hv2_val, hvals2_eq, en2, hvals1_len]
  let en3 : nbe.Engine := { en2 with s := { en2.s with vals := vals2, sorts := sorts2, prop_val := v2 } }
  have heval0 : QuietEval tls (Body.Kernel.nbe.Engine.eval en2 nbe.ROOT 0#u32) (.Ok v2, en3) :=
    quietEval_engine_eval_sort0_bad en2 { en2 with s := { en2.s with vals := vals2, sorts := sorts2 } } 0#u32 v2
      (packedSort 0#u32) hpacked hat
      hk0 hun_0 hprop0 hregion hsort2_ok
  obtain ⟨hm_leq, unq1, hconv⟩ :=
    quietEval_engine_conv_types_sort1_sort0 en3 v1 v2 hregion
      (by rw [hv1_eq, hv2_eq]; scalar_tac)
      (by rw [hv1_eq]; simp [en3, hvals2_len]) (by rw [hv2_eq]; simp [en3, hvals2_len])
      hvals2_at1 hvals2_at2 rfl (by simp [en3, en2, en_start, hleq0, hsleq])
      heag0 hdep0
      rfl rfl (by simp [en3, en2, en_start, b0, witnessLimits, Flag.ofCell])
      hpr0
      (by simp [en3, en2, en_start, heq0, hseq0])
      (by simp [en3, en2, en_start, hun0, hun0_len])
      (by simp [en3, en2, en_start, hun0, hun0_slots])
      (by simp [en3, en2, en_start, hun0, hun0_lim])
  let en4 : nbe.Engine := { en3 with s := { en3.s with level_eqs := hm_leq, unequal := unq1 } }
  have hchk_val : QuietEval tls (Body.Kernel.nbe.Engine.check_value en2 0#u32 0#u32) (.Ok false, en4) := by
    unfold Body.Kernel.nbe.Engine.check_value
    apply QuietEval.bind (QuietEval.lift (v := engineView en2) (engine_view_eq en2))
    apply QuietEval.bind (quietEval_view_packed_hit (engineView en2) 0#u32 (packedSort 0#u32)
      hpacked hat)
    apply QuietEval.bind (QuietEval.lift (v := scope_backend.PackedKind.Sort) hk0)
    apply QuietEval.bind (QuietEval.lift (v := true) (packedKind_ne_ok .Sort .Lam (by intro hc; cases hc)))
    apply QuietEval.bind (a := Sum.inl ())
    · rw [dite_eq_left rfl]; exact QuietEval.lift rfl
    · apply QuietEval.bind hinfer0_hit
      apply QuietEval.bind heval0
      exact hconv
  -- 3. infer_term en4 true 0 = (.Ok v1, en4)
  have himp_hit0_4 : QuietEval tls (Body.Kernel.nbe.Engine.import_level en4 0#u32) (0#u32, en4) :=
    quietEval_engine_import_level_hit en4 0#u32 0#u32 (by
      rw [fromU64U32_eq 0#u32 0#u64 rfl]
      exact table_get_slot_hit core.marker.CopyU32 core.default.DefaultU32 imp1 0#u64 0#u32
        himp1_len himp1_shift (by rw [himp1_1]; decide) (tableWordsVal_ne_empty_of_lt (by scalar_tac))
        (by simp only [himp1_slots]; rw [List.getElem_set_self]))
  have hsorts2_ne0 : sorts2.len ≠ 0#usize := by rw [hsorts2_2, hsorts1_1]; exact usize_wrapping_add_1_1_ne_0
  have hsorts2_get1 : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en4.s.sorts (core.convert.num.FromU64U32.from 1#u32) = Result.ok (some v1) := by
    rw [fromU64U32_eq 1#u32 1#u64 rfl]
    exact table_get_slot_hit nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault sorts2 1#u64 v1
      hsorts2_len hsorts2_shift hsorts2_ne0 (tableWordsVal_ne_empty_of_lt (by scalar_tac))
      (by simp only [hsorts2_slots]
          have hne : (tableHome1024 1#u64).val ≠ (tableHome1024 0#u64).val := by rw [tableHome1024_0, tableHome1024_1]; decide
          rw [List.getElem_set_ne (by omega)]
          simp only [hsorts1_slots]; rw [List.getElem_set_self])
  have hinfer_term : QuietEval tls (Body.Kernel.nbe.Engine.infer_term en4 true 0#u32) (.Ok v1, en4) :=
    quietEval_engine_infer_term_ok en4 en4 true 0#u32 v1
      (quietEval_engine_infer_sort en4 en4 en4 0#u32 0#u32 0#u32 1#u32 universes2 v1 (packedSort 0#u32)
        hpacked hat hk0 hun_0
        himp_hit0_4 henvs_at0
        (quietEval_verified_level_scope_allowed_zero univArena2 _ rfl
          (by unfold univArena2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get; simp [alloc.vec.Vec.deref]))
        quietEval_universes_level_hit_1_in_u2 (nbe_engine_sort_hit en4 1#u32 v1 hsorts2_get1))
  have ht4 : en4.t = t := ht0
  -- 4. read_back en4 v1 = (.Ok 1#u32, { en4 with t := t2 })
  obtain ⟨t2, hquote, ht2_u, ht2_pk⟩ :=
    quietEval_engine_quote_sort1 en4 v1
      (by rw [hv1_eq]; simp [en4, en3, hvals2_len]) hvals2_at1
      hdep0 rfl rfl
      (by rw [ht4]; exact hm_priv)
      (by rw [ht4]; exact hm_tail)
      (by rw [ht4]; exact hm_base)
      (by rw [ht4]; exact hl_none1)
      (by rw [ht4]; exact hl_bl)
      (by rw [ht4]; exact hl_get0)
      (by rw [ht4]; exact hl_tail)
      (by rw [ht4]; exact hpacked_bl)
      (by rw [ht4]; exact hp_tail)
      (by rw [ht4]; exact hs_bl)
      (by rw [ht4]; exact hh_packed)
      (by rw [ht4]; exact hh_min)
      (by rw [ht4]; exact hh_priv)
      (by rw [ht4]; exact hh_tail)
      (by rw [ht4]; exact hh_base)
  have hread_back : QuietEval tls (Body.Kernel.nbe.Engine.read_back en4 v1) (.Ok 1#u32, { en4 with t := t2 }) :=
    quietEval_engine_read_back_ok en4 { en4 with t := t2 } v1 1#u32 hquote
  let diag0 : error.Diagnostic := {
    exception := exc,
    presentation := .Text "value does not have the declared type",
    contexts := alloc.vec.Vec.new String, storage := none,
    provisional_constants := alloc.vec.Vec.new declaration.Signature }
  have hstruct : error.ErrorDiagnostic.structured
      (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
      exc (toStr "value does not have the declared type") = Result.ok (error_ast.Error.Invalid diag0) :=
    errorDiagnostic_structured_bad exc
  have hattach : QuietEval tls (Body.Kernel.error.ErrorDiagnostic.attach (error_ast.Error.Invalid diag0) t2 env1)
      (error_ast.Error.Invalid diag) :=
    quietEval_error_attach_bad t2 env1 "value does not have the declared type"
      (by rw [ht2_u]; simp only [ht4, hl_get0])
      (by rw [ht2_u]; simp only [ht4, hl_none1])
      (by rw [ht2_u]; simp only [ht4, hl_bl])
      (by simp only [ht2_u])
      (by rw [ht2_pk]; simp only [ht4, hp_base0])
      (by rw [ht2_pk]; simp only [ht4, hp_none1])
      (by rw [ht2_pk]; simp only [ht4, hpacked_bl])
      (by simp only [ht2_pk])
      hn_bl hn_tail hn0 hn1
  exact ⟨t2, en4.s, quietEval_check_decl_bad_wrap t t2 { packed := t.scope.packed.base, extra := t.scope.extra.base } env1 s en0 en_start en2 en4 b0 v1 diag0 diag
    hfr hcl_params hen0_eval rfl rfl htel hchk_val hinfer_term hread_back hstruct rfl hwant0 rfl hattach⟩


/-! ### Worker `catchWorkerCursor` evaluation for the good and bad witnesses -/

private theorem QuietEval.read {p : Nat} {tls : ThreadLocal p}
    (k : Generated.Site) (a : Generated.Arg k) (v : Generated.Reply k)
    (hok : QuietCursorOK tls (List.cons ⟨k, a, v, 0⟩ List.nil)) :
    QuietEval tls (Body.read (σ := Generated.signature) k a) v := by
  intro rest
  refine ⟨List.cons ⟨k, a, v, 0⟩ List.nil, hok, ?_⟩
  have := congrFun (Body.read_eval (σ := Generated.signature) k a)
    ((List.cons ⟨k, a, v, 0⟩ List.nil) ++ rest)
  rw [this]; simp [takeReply]

private theorem stringOfStr_strD : StdModel.stringOfStr strD = Result.ok "D" := by
  unfold StdModel.stringOfStr
  have hround : String.fromUTF8? "D".toUTF8 = some "D" := by
    simp [String.fromUTF8?, String.toUTF8, String.isValidUTF8]
  have hba : ByteArray.mk ((strD.val.map (fun b => UInt8.ofNat b.val)).toArray) = "D".toUTF8 := by
    unfold strD stringToStr
    apply ByteArray.ext
    apply Array.ext'
    simp only [Slice.from_val, List.map_map]
    conv_rhs => rw [← List.map_id "D".toUTF8.data.toList]
    apply List.map_congr_left
    intro b _
    change UInt8.ofNat (UScalar.ofNatCore b.toNat _).val = b
    simp [UInt8.ofNat_toNat]
  rw [hba, hround]

private theorem storeInitFields_set_gen1 {s : nbe.Store} (hs : StoreInitFields s) :
    StoreInitFields { s with generation := some 1#u64 } := by
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _, h18, h19, h20, h21, h22, h23⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, Or.inr rfl, h18, h19, h20, h21, h22, h23⟩

private theorem known_eq_none_none :
    nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE nbe.Known.NONE = Result.ok true := by
  have hopt : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 none none =
      Result.ok true := by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq; rfl
  unfold nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE
  dsimp only
  simp only [hopt, bind_ok, ↓reduceIte]

theorem quietEval_store_for_context_init {p : Nat} {tls : ThreadLocal p}
    (s : nbe.Store) (hs : StoreInitFields s) :
    QuietEval tls (Body.Kernel.nbe.Store.for_context s initContext)
      { s with generation := some 1#u64 } := by
  have hgen := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvk := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Body.Kernel.nbe.Store.for_context
  have his : core.option.Option.is_some_and
      nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
      s.generation initContext = Result.ok false := by
    rcases hgen with hnone | hsome
    · rw [hnone]; unfold core.option.Option.is_some_and; rfl
    · rw [hsome]; unfold core.option.Option.is_some_and
        nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
        nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
        initContext
      simp
  apply QuietEval.bind (QuietEval.lift his)
  rw [dite_eq_right (by decide)]
  apply QuietEval.lift
  have hne : core.cmp.PartialEq.ne.default nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE nbe.Known.NONE =
      Result.ok false := by
    have hsp := core.cmp.PartialEq.ne.default.spec
      nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE nbe.Known.NONE
      (by rw [known_eq_none_none]; simp [WP.spec_ok])
    cases hr : core.cmp.PartialEq.ne.default nbe.Known.Insts.CoreCmpPartialEqKnown.eq nbe.Known.NONE nbe.Known.NONE with
    | ret b =>
      change _ = Result.ok b at hr; rw [hr] at hsp
      have hiff := (WP.spec_ok b).mp hsp
      cases b
      · rfl
      · simp at hiff
    | vis e k => rw [hr] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
    | div => rw [hr] at hsp; exact False.elim (WP.spec_div.mp hsp)
  unfold synthetic.Context.impl.known nbe.Store.keep_verdicts_for
    core.cmp.PartialEq.ne.trait_default nbe.Known.Insts.CoreCmpPartialEqKnown
  simp [initContext, hvk, hne, massert, bind_ok]

theorem quietEval_store_release_values {p : Nat} {tls : ThreadLocal p}
    (s : nbe.Store) :
    ∃ s' : nbe.Store, QuietEval tls (Body.Kernel.nbe.Store.release_values s) s' := by
  obtain ⟨s0, hs0, _⟩ := store_default_quiet (tls := tls)
  let s' : nbe.Store := { s0 with native := s.native, signatures := s.signatures, generation := s.generation, verdict_known := s.verdict_known }
  refine ⟨s', ?_⟩
  unfold Body.Kernel.nbe.Store.release_values
  apply QuietEval.bind (QuietEval.lift (v := (s.native, emptyHashMap U32 Bool)) (by
    unfold core.mem.take; simp [hashMap_default_ok, bind_ok]))
  apply QuietEval.bind (QuietEval.lift (v := (s.signatures, emptyHashMap U32 nbe.Signature)) (by
    unfold core.mem.take; simp [hashMap_default_ok, bind_ok]))
  apply QuietEval.bind hs0
  exact QuietEval.lift rfl

private theorem quietEval_cache_release_empty {p : Nat} {tls : ThreadLocal p}
    (c : verified_cache.Cache) (hc : c.data = emptyHashMap U128 U32) :
    QuietEval tls (Body.Kernel.verified_cache.Cache.release c) c := by
  unfold Body.Kernel.verified_cache.Cache.release
  apply QuietEval.bind (QuietEval.read .cacheCapacity c.data 0#usize
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
        simp [hc, emptyHashMap, KernelModel.FiniteMap.empty]))
  apply QuietEval.lift
  have hle : (0#usize ≤ 16384#usize) := by scalar_tac
  have hcl : std.collections.hash.map.HashMap.clear c.data = Result.ok c.data := by
    rw [hc]; unfold std.collections.hash.map.HashMap.clear emptyHashMap; rfl
  simp only [hle, ↓reduceIte, hcl, bind_ok]

private theorem quietEval_interner_clear_local_empty {p : Nat} {tls : ThreadLocal p}
    (self : verified_interner.Interner U32 U32) (ht : self.tail = emptyHashMap U32 U32) :
    QuietEval tls
      (Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Generated.Bodies.L004_7 self)
      self := by
  unfold Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.read .hintTailCapacity self.tail 0#usize
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
        simp [ht, emptyHashMap, KernelModel.FiniteMap.empty]))
  apply QuietEval.lift
  have hle : (0#usize ≤ 16384#usize) := by scalar_tac
  have hcl : std.collections.hash.map.HashMap.clear self.tail = Result.ok self.tail := by
    rw [ht]; unfold std.collections.hash.map.HashMap.clear emptyHashMap; rfl
  simp only [hle, ↓reduceIte, hcl, bind_ok]

private theorem arena_can_truncate_eq {T : Type} (a : verified_arena.Arena T) (n : Usize)
    (hbl : a.base.len = n) (ht : a.tail.val = []) :
    verified_arena.Arena.can_truncate a n = Result.ok true := by
  unfold verified_arena.Arena.can_truncate verified_arena.Arena.len storage.Base.impl.len
    alloc.sync.Arc.deref
  have hlen : alloc.vec.Vec.len a.tail = 0#usize := uscalar_eq_of_val (by simp [alloc.vec.Vec.len, ht])
  have hadd : Usize.wrapping_add n 0#usize = n := uscalar_eq_of_val (by
    have h := usize_wrapping_add_eq (a := n) (b := 0#usize) (c := n) (by scalar_tac)
    rw [h])
  simp only [lift, bind_ok, hbl, ge_iff_le, le_refl, ↓reduceIte, hlen, hadd, decide_true]

private theorem vec_truncate_empty {T : Type} (v : alloc.vec.Vec T) (hv : v.val = []) :
    alloc.vec.Vec.truncate alloc.alloc.Global v 0#usize = Result.ok v := by
  unfold alloc.vec.Vec.truncate
  congr 1
  apply alloc.vec.Vec.ext _ _
  simp [hv]

private theorem arena_len_empty_tail {T : Type} (a : verified_arena.Arena T) (ht : a.tail.val = []) :
    verified_arena.Arena.len a = Result.ok a.base.len := by
  unfold verified_arena.Arena.len storage.Base.impl.len alloc.sync.Arc.deref
  have hlen : alloc.vec.Vec.len a.tail = 0#usize := uscalar_eq_of_val (by simp [alloc.vec.Vec.len, ht])
  have hadd : Usize.wrapping_add a.base.len 0#usize = a.base.len := uscalar_eq_of_val (by
    have h := usize_wrapping_add_eq (a := a.base.len) (b := 0#usize) (c := a.base.len) (by scalar_tac)
    rw [h])
  simp only [lift, bind_ok, hlen, hadd]

private theorem usize_wrapping_sub_self (n : Usize) : Usize.wrapping_sub n n = 0#usize := by
  apply uscalar_eq_of_val
  change (n.bv - n.bv).toNat = 0
  rw [BitVec.sub_self]; rfl

private theorem quietEval_arena_truncate_packed_noop {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena scope_backend.PackedNode) (ht : a.tail.val = []) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Generated.Bodies.L004_7 a a.base.len)
      (true, a) := by
  unfold Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (QuietEval.lift (v := a.base.len) (by unfold storage.Base.impl.len; rfl))
  rw [dite_eq_left (le_refl _)]
  apply QuietEval.lift
  simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
    usize_wrapping_sub_self, vec_truncate_empty a.tail ht]

private theorem quietEval_arena_truncate_arr2_noop {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena (Array U32 2#usize)) (ht : a.tail.val = []) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Generated.Bodies.L004_7 a a.base.len)
      (true, a) := by
  unfold Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (QuietEval.lift (v := a.base.len) (by unfold storage.Base.impl.len; rfl))
  rw [dite_eq_left (le_refl _)]
  apply QuietEval.lift
  simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
    usize_wrapping_sub_self, vec_truncate_empty a.tail ht]

private theorem quietEval_arena_truncate_u32_noop {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena U32) (ht : a.tail.val = []) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Generated.Bodies.L004_7 a a.base.len)
      (true, a) := by
  unfold Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (QuietEval.lift (v := a.base.len) (by unfold storage.Base.impl.len; rfl))
  rw [dite_eq_left (le_refl _)]
  apply QuietEval.lift
  simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
    usize_wrapping_sub_self, vec_truncate_empty a.tail ht]

private theorem quietEval_arena_truncate_u64_noop {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena U64) (ht : a.tail.val = []) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Generated.Bodies.L004_7 a a.base.len)
      (true, a) := by
  unfold Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (QuietEval.lift (v := a.base.len) (by unfold storage.Base.impl.len; rfl))
  rw [dite_eq_left (le_refl _)]
  apply QuietEval.lift
  simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
    usize_wrapping_sub_self, vec_truncate_empty a.tail ht]

private theorem quietEval_arena_truncate_biguint_noop {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)) (ht : a.tail.val = []) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Generated.Bodies.L004_7 a a.base.len)
      (true, a) := by
  unfold Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (QuietEval.lift (v := a.base.len) (by unfold storage.Base.impl.len; rfl))
  rw [dite_eq_left (le_refl _)]
  apply QuietEval.lift
  simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
    usize_wrapping_sub_self, vec_truncate_empty a.tail ht]

private theorem quietEval_arena_truncate_string_noop {p : Nat} {tls : ThreadLocal p}
    (a : verified_arena.Arena (alloc.sync.Arc String)) (ht : a.tail.val = []) :
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Generated.Bodies.L004_7 a a.base.len)
      (true, a) := by
  unfold Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Generated.Bodies.L004_7
  apply QuietEval.bind (QuietEval.lift (v := a.base) rfl)
  apply QuietEval.bind (QuietEval.lift (v := a.base.len) (by unfold storage.Base.impl.len; rfl))
  rw [dite_eq_left (le_refl _)]
  apply QuietEval.lift
  simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
    usize_wrapping_sub_self, vec_truncate_empty a.tail ht]

private theorem cache_retain_below_empty (c : verified_cache.Cache) (hc : c.data = emptyHashMap U128 U32)
    (limit : Usize) :
    verified_cache.Cache.retain_below c limit = Result.ok c := by
  unfold verified_cache.Cache.retain_below
  rw [hashMap_default_ok]
  have hlen : std.collections.hash.map.HashMap.len c.data = Result.ok 0#usize := by
    rw [hc]; unfold std.collections.hash.map.HashMap.len emptyHashMap; rfl
  have hloop : ∀ it, verified_cache.Cache.retain_below_loop c limit (emptyHashMap U128 U32) 0#usize it =
      Result.ok (emptyHashMap U128 U32) := by
    intro it; rw [verified_cache.Cache.retain_below_loop.eq_def]
    simp [bind_ok]
  simp only [bind_ok, hlen]
  change (do let entries ← std.collections.hash.map.HashMap.iter c.data
             let r ← verified_cache.Cache.retain_below_loop c limit (emptyHashMap U128 U32) 0#usize entries
             Result.ok ({ data := r } : verified_cache.Cache)) = Result.ok c
  unfold std.collections.hash.map.HashMap.iter
  simp only [bind_ok, hloop]
  cases c; cases hc; rfl

theorem quietEval_terms_rewind_noop {p : Nat} {tls : ThreadLocal p}
    (t : term.Terms) (cp : term.TermsCheckpoint)
    (hbl_pos : t.scope.base_len > 0#usize)
    (hpk_bl : t.scope.packed.base.len = t.scope.base_len)
    (hcp_pk : cp.storage.packed = t.scope.packed.base.len)
    (hcp_ex : cp.storage.extra = t.scope.extra.base.len)
    (hcp_la : cp.storage.level_args = t.scope.level_args.base.len)
    (hcp_wm : cp.storage.wide_masks = t.scope.wide_masks.base.len)
    (hcp_na : cp.storage.nats = t.scope.nats.base.len)
    (hcp_st : cp.storage.strs = t.scope.strs.base.len)
    (hcp_lv : cp.levels = t.u.levels.base.len)
    (hpk_t : t.scope.packed.tail.val = [])
    (hex_t : t.scope.extra.tail.val = [])
    (hla_t : t.scope.level_args.tail.val = [])
    (hwm_t : t.scope.wide_masks.tail.val = [])
    (hna_t : t.scope.nats.tail.val = [])
    (hst_t : t.scope.strs.tail.val = [])
    (hfb_bl : t.scope.free_bounds.base.len = 0#usize)
    (hfb_t : t.scope.free_bounds.tail.val = [])
    (hsub : t.scope.subst_cache.data = emptyHashMap U128 U32)
    (habs : t.scope.abstract_cache.data = emptyHashMap U128 U32)
    (hblk : t.scope.block_cache.data = emptyHashMap U128 U32)
    (hfn : t.scope.free_names.data = emptyHashMap U128 U32)
    (hhh : t.scope.hints.heads.tail = emptyHashMap U32 U32)
    (hhp : t.scope.hints.previous.tail = emptyHashMap U32 U32)
    (hul_t : t.u.levels.tail.val = []) :
    ∃ t' : term.Terms, QuietEval tls (Body.Kernel.term.Terms.rewind t cp) t' := by
  let s' : scope_backend.Storage := { t.scope with free_tail := alloc.vec.Vec.new _, free_tail_base := core.num.Usize.MAX, values := alloc.vec.Vec.new _ }
  have hscope : QuietEval tls (Body.Kernel.scope_backend.Storage.rewind t.scope cp.storage) (true, s') := by
    unfold Body.Kernel.scope_backend.Storage.rewind
    apply QuietEval.bind (quietEval_cache_release_empty t.scope.subst_cache hsub)
    apply QuietEval.bind (quietEval_cache_release_empty t.scope.abstract_cache habs)
    apply QuietEval.bind (quietEval_cache_release_empty t.scope.block_cache hblk)
    apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new _) rfl)
    apply QuietEval.bind (a := 0#usize)
    · unfold Body.Kernel.scope_backend.Storage.free_bounds_prefix_below
      apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by rw [arena_len_empty_tail _ hfb_t, hfb_bl]))
      unfold Body.Kernel.scope_backend.Storage.free_bounds_prefix_below_loop
      apply QuietEval.ofMutual; dsimp only
      rw [dite_eq_right (by scalar_tac)]
      exact MQuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hcp_pk.symm hpk_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hcp_ex.symm hex_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hcp_la.symm hla_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hcp_wm.symm hwm_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hcp_na.symm hna_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hcp_st.symm hst_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (arena_can_truncate_eq _ _ hfb_bl hfb_t))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := Sum.inr (true, s'))
      · rw [dite_eq_left hbl_pos]
        apply QuietEval.bind (a := Sum.inr (true, s'))
        · rw [dite_eq_left (hcp_pk.trans hpk_bl)]
          apply QuietEval.bind (QuietEval.lift (v := t.scope.base_len) (by
            unfold verified_arena.Arena.base_len storage.Base.impl.len alloc.sync.Arc.deref
            simp [lift, bind_ok, hpk_bl]))
          rw [dite_eq_left rfl]
          apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new _) rfl)
          rw [hcp_pk, hcp_ex, hcp_la, hcp_wm, hcp_na, hcp_st]
          apply QuietEval.bind (quietEval_arena_truncate_packed_noop t.scope.packed hpk_t)
          apply QuietEval.bind (a := (t.scope.extra, t.scope.level_args, t.scope.wide_masks,
              t.scope.nats, t.scope.strs, t.scope.free_bounds, true))
          · rw [dite_eq_left rfl]
            apply QuietEval.bind (quietEval_arena_truncate_arr2_noop t.scope.extra hex_t)
            rw [dite_eq_left rfl]
            apply QuietEval.bind (quietEval_arena_truncate_u32_noop t.scope.level_args hla_t)
            rw [dite_eq_left rfl]
            apply QuietEval.bind (quietEval_arena_truncate_u64_noop t.scope.wide_masks hwm_t)
            rw [dite_eq_left rfl]
            apply QuietEval.bind (quietEval_arena_truncate_biguint_noop t.scope.nats hna_t)
            rw [dite_eq_left rfl]
            apply QuietEval.bind (quietEval_arena_truncate_string_noop t.scope.strs hst_t)
            rw [dite_eq_left rfl]
            rw [← hfb_bl]
            apply QuietEval.bind (quietEval_arena_truncate_arr2_noop t.scope.free_bounds hfb_t)
            exact QuietEval.lift rfl
          · apply QuietEval.bind (quietEval_interner_clear_local_empty t.scope.hints.heads hhh)
            apply QuietEval.bind (quietEval_interner_clear_local_empty t.scope.hints.previous hhp)
            apply QuietEval.lift
            rw [cache_retain_below_empty t.scope.free_names hfn _]; simp [bind_ok, s']
        · exact QuietEval.lift rfl
      · exact QuietEval.lift rfl
  have hu : QuietEval tls (Body.Kernel.term.Universes.rewind t.u cp.levels) t.u := by
    unfold Body.Kernel.term.Universes.rewind
    apply QuietEval.bind (a := (true, t.u.levels, t.u.map))
    · unfold Body.Kernel.verified_level_store.rewind
      apply QuietEval.bind (a := (some (alloc.vec.Vec.new level_ast.Univ), t.u.levels))
      · unfold Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Generated.Bodies.L001_8
        apply QuietEval.bind (QuietEval.lift (v := t.u.levels.base) rfl)
        apply QuietEval.bind (QuietEval.lift (v := t.u.levels.base.len) (by unfold storage.Base.impl.len; rfl))
        rw [hcp_lv, dite_eq_left (le_refl _)]
        apply QuietEval.lift
        have hsp : alloc.vec.Vec.split_off core.clone.CloneGlobal t.u.levels.tail 0#usize =
            Result.ok (alloc.vec.Vec.new level_ast.Univ, t.u.levels.tail) := by
          unfold alloc.vec.Vec.split_off
          have hlen : 0#usize.val ≤ t.u.levels.tail.val.length := Nat.zero_le _
          simp only [hlen, ↓reduceIte]
          congr 1; apply Prod.ext
          · apply alloc.vec.Vec.ext _ _; simp [hul_t]
          · apply alloc.vec.Vec.ext _ _; simp [hul_t]
        simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok,
          usize_wrapping_sub_self, hsp]
        rfl
      · apply QuietEval.bind (a := t.u.map)
        · unfold Body.Kernel.verified_level_store.rewind_loop
          apply QuietEval.ofMutual; dsimp only
          apply MQuietEval.bind (MQuietEval.lift (v := true) (by
            unfold alloc.vec.Vec.is_empty; simp))
          rw [dite_eq_left rfl]
          exact MQuietEval.lift rfl
        · exact QuietEval.lift rfl
    · apply QuietEval.lift
      simp [massert, bind_ok]
  let t1 : term.Terms := { t with scope := s', instantiated := emptyHashMap _ _, instance_params := alloc.vec.Vec.new _, instance_levels := alloc.vec.Vec.new _ }
  refine ⟨t1, ?_⟩
  unfold Body.Kernel.term.Terms.rewind Body.Kernel.term.Terms.rewind_nodes
  apply QuietEval.bind (a := t1)
  · apply QuietEval.bind (QuietEval.lift (v := emptyHashMap _ _) rfl)
    apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new _) rfl)
    apply QuietEval.bind (QuietEval.lift (v := alloc.vec.Vec.new _) rfl)
    apply QuietEval.bind hscope
    exact QuietEval.lift (by simp [massert, bind_ok, t1])
  · apply QuietEval.bind hu
    exact QuietEval.lift rfl

private theorem wp_spec_ok {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ x => P x ⦄) : ∃ x, r = Result.ok x ∧ P x := by
  cases hr : r with
  | ret x =>
    change _ = Result.ok x at hr; rw [hr] at h
    exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => rw [hr] at h; exact False.elim ((WP.spec_vis e k).mp h)
  | div => rw [hr] at h; exact False.elim (WP.spec_div.mp h)

private theorem checkingBudget_decide_release
    (budget : parse.CheckingBudget) (live_before live_size : Usize)
    (hmax : budget.max.val ≤ 226492416) (hbytes : budget.bytes.val ≤ 226492416)
    (hbase : budget.base.val ≤ 226492416) :
    ∃ budget' : parse.CheckingBudget,
      parse.CheckingBudget.decide budget live_before live_size 1000000000#usize =
        Result.ok (parse.StoreAction.Release, budget') := by
  have hsat_mul : ∀ (a b : Usize), ∃ c : Usize,
      core.num.Usize.saturating_mul a b = Result.ok c ∧ c.val = min (a.val * b.val) Usize.max := by
    intro a b
    unfold core.num.Usize.saturating_mul
    exact ⟨_, rfl, by simp [Usize.ofNatCore_val_eq]⟩
  have hdiv2 : ∀ (a : Usize), ∃ q : Usize, a / 2#usize = Result.ok q ∧ q.val = a.val / 2 := by
    intro a
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := a) (y := 2#usize) (by decide)
    exact ⟨q, hq, by simpa using hqv⟩
  unfold parse.CheckingBudget.decide
  set delta := core.num.Usize.saturating_sub live_size live_before
  obtain ⟨doubled, hdoub, _⟩ := hsat_mul delta 2#usize
  have hstep1 : ∃ (i : Usize) (i1 : U32), i.val ≤ 226492416 ∧
      (if doubled > budget.bytes then do
        let i2 ← lift (core.cmp.impls.OrdUsize.min doubled budget.max)
        Result.ok (i2, 0#u32)
      else do
        let i2 ← budget.base / 2#usize
        if delta > i2 then Result.ok (budget.bytes, 0#u32)
        else
          let i3 ← lift (core.num.U32.saturating_add budget.small_streak 1#u32)
          if budget.bytes > budget.base then
            if i3 ≥ parse.DECAY_STREAK then
              let i4 ← budget.bytes / 2#usize
              let i5 ← lift (core.cmp.impls.OrdUsize.max i4 budget.base)
              Result.ok (i5, 0#u32)
            else Result.ok (budget.bytes, i3)
          else Result.ok (budget.bytes, i3)) = Result.ok (i, i1) := by
    by_cases h1 : doubled > budget.bytes
    · simp only [h1, ↓reduceIte, lift, bind_ok]
      refine ⟨core.cmp.impls.OrdUsize.min doubled budget.max, 0#u32, ?_, rfl⟩
      unfold core.cmp.impls.OrdUsize.min; split_ifs <;> scalar_tac
    · simp only [h1, ↓reduceIte]
      obtain ⟨i2, hi2, _⟩ := hdiv2 budget.base
      simp only [hi2, bind_ok]
      by_cases h2 : delta > i2
      · simp only [h2, ↓reduceIte]; exact ⟨budget.bytes, 0#u32, hbytes, rfl⟩
      · simp only [h2, ↓reduceIte, lift, bind_ok]
        by_cases h3 : budget.bytes > budget.base
        · simp only [h3, ↓reduceIte]
          by_cases h4 : core.num.U32.saturating_add budget.small_streak 1#u32 ≥ parse.DECAY_STREAK
          · simp only [h4, ↓reduceIte]
            obtain ⟨i4, hi4, hi4v⟩ := hdiv2 budget.bytes
            simp only [hi4, bind_ok]
            refine ⟨core.cmp.impls.OrdUsize.max i4 budget.base, 0#u32, ?_, rfl⟩
            unfold core.cmp.impls.OrdUsize.max; split_ifs <;> omega
          · simp only [h4, ↓reduceIte]
            exact ⟨budget.bytes, core.num.U32.saturating_add budget.small_streak 1#u32, hbytes, rfl⟩
        · simp only [h3, ↓reduceIte]
          exact ⟨budget.bytes, core.num.U32.saturating_add budget.small_streak 1#u32, hbytes, rfl⟩
  obtain ⟨i, i1, hi_le, hstep1_eq⟩ := hstep1
  obtain ⟨i2, hi2_eq, hi2_v⟩ := hsat_mul i 3#usize
  have hgt : 1000000000#usize > i2 := by
    have hmul : i.val * 3 ≤ 679477248 := by omega
    have hmin : min (i.val * 3) Usize.max ≤ 679477248 := (Nat.min_le_left _ _).trans hmul
    have hle : i2.val ≤ 679477248 := by rw [hi2_v]; exact hmin
    have : (1000000000#usize).val = 1000000000 := by scalar_tac
    scalar_tac
  refine ⟨{ budget with bytes := i, small_streak := i1, large_release := true }, ?_⟩
  have hres : (do
      let delta' ← lift (core.num.Usize.saturating_sub live_size live_before)
      let doubled' ← core.num.Usize.saturating_mul delta' 2#usize
      let p ← if doubled' > budget.bytes then do
          let i2 ← lift (core.cmp.impls.OrdUsize.min doubled' budget.max)
          Result.ok (i2, 0#u32)
        else do
          let i2 ← budget.base / 2#usize
          if delta' > i2 then Result.ok (budget.bytes, 0#u32)
          else
            let i3 ← lift (core.num.U32.saturating_add budget.small_streak 1#u32)
            if budget.bytes > budget.base then
              if i3 ≥ parse.DECAY_STREAK then
                let i4 ← budget.bytes / 2#usize
                let i5 ← lift (core.cmp.impls.OrdUsize.max i4 budget.base)
                Result.ok (i5, 0#u32)
              else Result.ok (budget.bytes, i3)
            else Result.ok (budget.bytes, i3)
      let i2' ← core.num.Usize.saturating_mul p.1 3#usize
      if 1000000000#usize > i2' then
        Result.ok (parse.StoreAction.Release, { budget with bytes := p.1, small_streak := p.2, large_release := budget.large_release || decide (1000000000#usize > i2') })
      else
        if live_size > p.1 then
          Result.ok (parse.StoreAction.Clear, { budget with bytes := p.1, small_streak := p.2, large_release := budget.large_release || decide (1000000000#usize > i2') })
        else
          Result.ok (parse.StoreAction.Keep, { budget with bytes := p.1, small_streak := p.2, large_release := budget.large_release || decide (1000000000#usize > i2') })) =
      Result.ok (parse.StoreAction.Release, { budget with bytes := i, small_streak := i1, large_release := true }) := by
    rw [show lift (core.num.Usize.saturating_sub live_size live_before) = Result.ok delta from rfl, bind_ok]
    rw [hdoub, bind_ok, hstep1_eq, bind_ok, hi2_eq, bind_ok]
    simp [hgt]
  exact hres

theorem quietEval_check_one_good {p : Nat} {tls : ThreadLocal p}
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    (t : term.Terms) (env1 : env.Environment) (s : nbe.Store)
    (job : parse.Job) (cp : term.TermsCheckpoint) (budget : parse.CheckingBudget)
    (hs : StoreInitFields s)
    (hctx : job.context = initContext)
    (hdecl : job.decl = envDeclDef 1#u32)
    (hval : job.value = some 0#u32)
    (hthm : job.theorem = false)
    (hlim : job.limits = witnessLimits)
    (hmax : budget.max.val ≤ 226492416) (hbytes : budget.bytes.val ≤ 226492416)
    (hbase : budget.base.val ≤ 226492416)
    (packedSlice : Slice scope_backend.PackedNode)
    (extraSlice : Slice (Array U32 2#usize))
    (hp_priv : t.scope.packed.«private» = true)
    (he_priv : t.scope.extra.«private» = true)
    (hpack : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.packed.base) = Result.ok packedSlice)
    (hextra : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.extra.base) = Result.ok extraSlice)
    (hcc : ∃ dm, env.Environment.impl.checking_cache env1 = Result.ok dm)
    (hp_len : 2 ≤ packedSlice.val.length)
    (hp0 : packedSlice.val[0]'(by omega) = packedSort 0#u32)
    (hp1 : packedSlice.val[1]'(by omega) = packedSort 1#u32)
    (hpacked_bl : 1#usize < t.scope.packed.base.len)
    (hu0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hu1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 1#usize = Result.ok (some (.Succ 0#u32)))
    (hu_bl : 1#usize < t.u.levels.base.len)
    (hbl_pos : t.scope.base_len > 0#usize)
    (hpk_bl : t.scope.packed.base.len = t.scope.base_len)
    (hcp_pk : cp.storage.packed = t.scope.packed.base.len)
    (hcp_ex : cp.storage.extra = t.scope.extra.base.len)
    (hcp_la : cp.storage.level_args = t.scope.level_args.base.len)
    (hcp_wm : cp.storage.wide_masks = t.scope.wide_masks.base.len)
    (hcp_na : cp.storage.nats = t.scope.nats.base.len)
    (hcp_st : cp.storage.strs = t.scope.strs.base.len)
    (hcp_lv : cp.levels = t.u.levels.base.len)
    (hpk_t : t.scope.packed.tail.val = [])
    (hex_t : t.scope.extra.tail.val = [])
    (hla_t : t.scope.level_args.tail.val = [])
    (hwm_t : t.scope.wide_masks.tail.val = [])
    (hna_t : t.scope.nats.tail.val = [])
    (hst_t : t.scope.strs.tail.val = [])
    (hfb_bl : t.scope.free_bounds.base.len = 0#usize)
    (hfb_t : t.scope.free_bounds.tail.val = [])
    (hsub : t.scope.subst_cache.data = emptyHashMap U128 U32)
    (habs : t.scope.abstract_cache.data = emptyHashMap U128 U32)
    (hblk : t.scope.block_cache.data = emptyHashMap U128 U32)
    (hfn : t.scope.free_names.data = emptyHashMap U128 U32)
    (hhh : t.scope.hints.heads.tail = emptyHashMap U32 U32)
    (hhp : t.scope.hints.previous.tail = emptyHashMap U32 U32)
    (hul_t : t.u.levels.tail.val = []) :
    ∃ t' s' budget',
      QuietEval tls (Body.Kernel.parse.check_one t env1 s job cp budget)
        ((t', s', .Ok ()), budget') := by
  obtain ⟨lb, hlb⟩ := nbe_store_live_size_ok hsize s
  have hfc := quietEval_store_for_context_init (tls := tls) s hs
  obtain ⟨s1, hdecl_ok⟩ := quietEval_check_declaration_good (tls := tls)
    t env1 { s with generation := some 1#u64 } (storeInitFields_set_gen1 hs)
    packedSlice extraSlice hp_priv he_priv hpack hextra hcc hp_len hp0 hp1 hpacked_bl hu0 hu1 hu_bl
  obtain ⟨ls, hls⟩ := nbe_store_live_size_ok hsize s1
  obtain ⟨budget1, hdec⟩ := checkingBudget_decide_release budget lb ls hmax hbytes hbase
  obtain ⟨s2, hs2⟩ := quietEval_store_release_values (tls := tls) s1
  obtain ⟨t2, ht2⟩ := quietEval_terms_rewind_noop (tls := tls) t cp
    hbl_pos hpk_bl hcp_pk hcp_ex hcp_la hcp_wm hcp_na hcp_st hcp_lv
    hpk_t hex_t hla_t hwm_t hna_t hst_t hfb_bl hfb_t hsub habs hblk hfn hhh hhp hul_t
  refine ⟨t2, s2, budget1, ?_⟩
  unfold Body.Kernel.parse.check_one
  apply QuietEval.bind (QuietEval.lift hlb)
  apply QuietEval.bind (a := (t, s1, .Ok ()))
  · unfold Body.Kernel.parse.check_job
    apply QuietEval.bind (QuietEval.lift (v := initContext) (by simp [lift, alloc.sync.Arc.deref, hctx]))
    apply QuietEval.bind hfc
    apply QuietEval.bind (QuietEval.lift (v := initContext) (by simp [lift, alloc.sync.Arc.deref, hctx]))
    apply QuietEval.bind (QuietEval.lift (v := envDeclDef 1#u32) (by simp [lift, alloc.sync.Arc.deref, hdecl]))
    rw [hval, hthm, hlim]
    exact hdecl_ok
  · apply QuietEval.bind (QuietEval.read .storeSize s1 1000000000#usize (by simp [QuietCursorOK]))
    apply QuietEval.bind (QuietEval.lift hls)
    apply QuietEval.bind (QuietEval.lift hdec)
    apply QuietEval.bind hs2
    apply QuietEval.bind ht2
    exact QuietEval.lift rfl

theorem quietEval_check_one_bad {p : Nat} {tls : ThreadLocal p}
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    (t : term.Terms) (env1 : env.Environment) (s : nbe.Store)
    (job : parse.Job) (cp : term.TermsCheckpoint) (budget : parse.CheckingBudget)
    (hs : StoreInitFields s)
    (hctx : job.context = initContext)
    (hdecl : job.decl = envDeclDef 0#u32)
    (hval : job.value = some 0#u32)
    (hthm : job.theorem = false)
    (hlim : job.limits = witnessLimits)
    (hmax : budget.max.val ≤ 226492416) (hbytes : budget.bytes.val ≤ 226492416)
    (hbase : budget.base.val ≤ 226492416)
    (packedSlice : Slice scope_backend.PackedNode)
    (extraSlice : Slice (Array U32 2#usize))
    (hp_priv : t.scope.packed.«private» = true)
    (he_priv : t.scope.extra.«private» = true)
    (hpack : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.packed.base) = Result.ok packedSlice)
    (hextra : storage.Base.contiguous (alloc.sync.Arc.deref t.scope.extra.base) = Result.ok extraSlice)
    (hcc : ∃ dm, env.Environment.impl.checking_cache env1 = Result.ok dm)
    (hp_len : 1 ≤ packedSlice.val.length)
    (hp0 : packedSlice.val[0]'(by omega) = packedSort 0#u32)
    (hpacked_bl : t.scope.packed.base.len = 1#usize)
    (hp_base0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref t.scope.packed.base.values) 0#usize = Result.ok (some (packedSort 0#u32)))
    (hp_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
      (alloc.vec.Vec.deref t.scope.packed.base.values) 1#usize = Result.ok none)
    (hp_tail : t.scope.packed.tail = alloc.vec.Vec.new scope_backend.PackedNode)
    (hs_bl : t.scope.base_len = 1#usize)
    (hh_packed : t.scope.hints.packed = none)
    (hh_min : t.scope.hints.min_id = 0#u32)
    (hh_priv : t.scope.hints.heads.«private» = true)
    (hh_tail : t.scope.hints.heads.tail = emptyHashMap U32 U32)
    (hh_base : t.scope.hints.heads.base = singletonMap tagSort0 0#u32)
    (hm_priv : t.u.map.«private» = true)
    (hm_tail : t.u.map.tail = emptyHashMap level_ast.Univ U32)
    (hm_base : t.u.map.base = singletonMap level_ast.Univ.Zero 0#u32)
    (hl_bl : t.u.levels.base.len = 1#usize)
    (hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 0#usize = Result.ok (some .Zero))
    (hl_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
      (alloc.vec.Vec.deref t.u.levels.base.values) 1#usize = Result.ok none)
    (hl_tail : t.u.levels.tail = alloc.vec.Vec.new level_ast.Univ)
    (hn_bl : env1.names.base.len = 2#usize)
    (hn_tail : env1.names.tail = alloc.vec.Vec.new (alloc.sync.Arc Str))
    (hn0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
      (alloc.vec.Vec.deref env1.names.base.values) 0#usize = Result.ok (some emptyStr))
    (hn1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
      (alloc.vec.Vec.deref env1.names.base.values) 1#usize = Result.ok (some strD)) :
    let exc := error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32
    let diag : error.Diagnostic := {
      exception := exc,
      presentation := .Text "value does not have the declared type",
      contexts := alloc.vec.Vec.from ["D"] (by scalar_tac),
      storage := some {
        terms := { terms2 with scope := scope2 },
        names := emptyHashMap U32 (alloc.sync.Arc Str),
        exception := exc,
        legacy_nodes := emptyHashMap U32 expr_ast.Node,
        provisional_constants := alloc.vec.Vec.new declaration.Signature },
      provisional_constants := alloc.vec.Vec.new declaration.Signature }
    ∃ t' s' budget',
      QuietEval tls (Body.Kernel.parse.check_one t env1 s job cp budget)
        ((t', s', .Err (error_ast.Error.Invalid diag)), budget') := by
  intro exc diag
  obtain ⟨lb, hlb⟩ := nbe_store_live_size_ok hsize s
  have hfc := quietEval_store_for_context_init (tls := tls) s hs
  obtain ⟨t1, s1, hdecl_bad⟩ := quietEval_check_declaration_bad (tls := tls)
    t env1 { s with generation := some 1#u64 } (storeInitFields_set_gen1 hs)
    packedSlice extraSlice hp_priv he_priv hpack hextra hcc hp_len hp0
    hpacked_bl hp_base0 hp_none1 hp_tail hs_bl hh_packed hh_min hh_priv hh_tail hh_base
    hm_priv hm_tail hm_base hl_bl hl_get0 hl_none1 hl_tail hn_bl hn_tail hn0 hn1
  obtain ⟨ls, hls⟩ := nbe_store_live_size_ok hsize s1
  obtain ⟨budget1, hdec⟩ := checkingBudget_decide_release budget lb ls hmax hbytes hbase
  obtain ⟨s2, hs2, _⟩ := store_default_quiet (tls := tls)
  refine ⟨t1, s2, budget1, ?_⟩
  unfold Body.Kernel.parse.check_one
  apply QuietEval.bind (QuietEval.lift hlb)
  apply QuietEval.bind (a := (t1, s1, .Err _))
  · unfold Body.Kernel.parse.check_job
    apply QuietEval.bind (QuietEval.lift (v := initContext) (by simp [lift, alloc.sync.Arc.deref, hctx]))
    apply QuietEval.bind hfc
    apply QuietEval.bind (QuietEval.lift (v := initContext) (by simp [lift, alloc.sync.Arc.deref, hctx]))
    apply QuietEval.bind (QuietEval.lift (v := envDeclDef 0#u32) (by simp [lift, alloc.sync.Arc.deref, hdecl]))
    rw [hval, hthm, hlim]
    exact hdecl_bad
  · apply QuietEval.bind (QuietEval.read .storeSize s1 1000000000#usize (by simp [QuietCursorOK]))
    apply QuietEval.bind (QuietEval.lift hls)
    apply QuietEval.bind (QuietEval.lift hdec)
    apply QuietEval.bind hs2
    apply QuietEval.bind (QuietEval.lift (v := env1.names) (by unfold env.Environment.impl.names; rfl))
    apply QuietEval.bind (QuietEval.lift (v := envDeclDef 0#u32) (by simp [lift, alloc.sync.Arc.deref, hdecl]))
    apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
      simp only [envDeclDef, lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
    apply QuietEval.bind (a := (strD : alloc.sync.Arc Str))
    · unfold Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Generated.Bodies.L000_5
        Body.Kernel.verified_arena.Arena.get.i1370184920.LeapRefinement.Host.Generated.Bodies.L000_5
        Body.Kernel.storage.Base.get_with_tail.i2257062408.LeapRefinement.Host.Generated.Bodies.L000_5
      apply QuietEval.bind (QuietEval.lift (v := env1.names.base) rfl)
      apply QuietEval.bind (a := some (strD : alloc.sync.Arc Str))
      · apply QuietEval.bind (QuietEval.lift hn1)
        exact QuietEval.lift rfl
      · exact QuietEval.lift rfl
    · apply QuietEval.lift
      have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new String) "D" =
          Result.ok (alloc.vec.Vec.from ["D"] (by scalar_tac)) := by
        unfold alloc.vec.Vec.push
        have hc : (decide ((alloc.vec.Vec.new String).val.length + 1 ≤ U32.max) ||
            decide ((alloc.vec.Vec.new String).val.length + 1 ≤ Usize.max)) = true := by
          simp; scalar_tac
        rw [dite_eq_left_of_eq_true (eq_true hc)]; rfl
      have hctx_res : error.ErrorDiagnostic.context (error_ast.Error.Invalid
          { exception := exc, presentation := .Text "value does not have the declared type",
            contexts := alloc.vec.Vec.new String, storage := diag.storage,
            provisional_constants := alloc.vec.Vec.new declaration.Signature }) strD =
          Result.ok (error_ast.Error.Invalid diag) := by
        unfold error.ErrorDiagnostic.context error.ErrorDiagnostic.diagnostic_mut
          Str.Insts.AllocBorrowToOwnedString.to_owned
        rw [bind_ok]
        change (do
          let s ← StdModel.stringOfStr strD
          let v ← alloc.vec.Vec.push (alloc.vec.Vec.new String) s
          Result.ok (error_ast.Error.Invalid { diag with contexts := v })) = _
        rw [stringOfStr_strD]
        simp only [Bind.bind, bind_ok]
        rw [hpush]
        simp only [bind_ok]; rfl
      simp only [lift, alloc.sync.Arc.deref, bind_ok]
      rw [hctx_res, bind_ok]

private theorem parse_cursor_next_range_0_1 :
    parse.Cursor.Insts.Leap_kernelParseRanges.next_range { next := 0#usize, «end» := 1#usize } =
      Result.ok (some (0#usize, 1#usize), { next := 1#usize, «end» := 1#usize }) := by
  unfold parse.Cursor.Insts.Leap_kernelParseRanges.next_range
  have hne : (0#usize ≠ 1#usize) := by scalar_tac
  have hsub : Usize.wrapping_sub 1#usize 0#usize = 1#usize := by
    apply uscalar_eq_of_val; change (1#usize.bv - 0#usize.bv).toNat = 1; simp
  have hmin : core.cmp.impls.OrdUsize.min 1#usize parse.LOCAL_CHUNK = 1#usize := by
    unfold core.cmp.impls.OrdUsize.min parse.LOCAL_CHUNK
    have hlt : 1#usize ≤ 64#usize := by scalar_tac
    simp
  have hadd : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
  simp only [hne, ↓reduceIte, lift, bind_ok, hsub, hmin, hadd]

private theorem parse_cover_empty_gen (v : alloc.vec.Vec (Usize × Usize)) (hv : v.val = []) :
    parse.cover v 0#usize = v.push (0#usize, 1#usize) := by
  have hadd : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
  have hlm : core.slice.Slice.last_mut v.slice = Result.ok (none, fun _ => v.slice) := by
    unfold core.slice.Slice.last_mut
    split
    · rfl
    · rename_i hrev
      have hnil : (↑v.slice : List (Usize × Usize)).reverse = [] := by
        change v.val.reverse = []; rw [hv]; rfl
      rw [hnil] at hrev; cases hrev
  unfold parse.cover
  have hdm : lift (alloc.vec.Vec.deref_mut v) = Result.ok (v.slice, fun s => { slice := s }) := rfl
  rw [hdm, bind_ok]
  change Std.bind (core.slice.Slice.last_mut v.slice) _ = _
  rw [hlm, bind_ok]
  change Std.bind (lift (Usize.wrapping_add 0#usize 1#usize)) (fun i => v.push (0#usize, i)) = _
  rw [show lift (Usize.wrapping_add 0#usize 1#usize) = Result.ok 1#usize from congrArg Result.ok hadd, bind_ok]

private theorem parse_cover_empty_0 :
    parse.cover (alloc.vec.Vec.new (Usize × Usize)) 0#usize =
      Result.ok (alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)) := by
  rw [parse_cover_empty_gen _ (vec_new_val _)]
  unfold alloc.vec.Vec.push
  have hc : (decide ((alloc.vec.Vec.new (Usize × Usize)).val.length + 1 ≤ U32.max) ||
      decide ((alloc.vec.Vec.new (Usize × Usize)).val.length + 1 ≤ Usize.max)) = true := by
    simp; scalar_tac
  rw [dite_eq_left_of_eq_true (eq_true hc)]; rfl

theorem quietEval_catchWorkerCursor_good {p : Nat} {tls : ThreadLocal p}
    (ws : parse.WorkerState parse.Cursor) (prog : parse.Progress) (job : parse.Job)
    (hjobs : ws.jobs.val = [job])
    (hord : ws.order.val = [0#usize])
    (hrng : ws.ranges = { next := 0#usize, «end» := 1#usize })
    {t' : term.Terms} {s' : nbe.Store} {budget' : parse.CheckingBudget}
    (hone : QuietEval tls (Body.Kernel.parse.check_one ws.terms ws.env ws.store job ws.base prog.budget)
      ((t', s', .Ok ()), budget')) :
    QuietEval tls (Body.SiteSource.catchWorkerCursor ws prog ())
      ((.Ok (), s', alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)),
        { «at» := 0#usize, budget := budget' }) := by
  unfold Body.SiteSource.catchWorkerCursor
    Body.Kernel.parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once.i3982780903.LeapRefinement.Host.Generated.Bodies.Sites
    Body.Kernel.parse.worker_run.i463125415.LeapRefinement.Host.Generated.Bodies.Sites
    Body.Kernel.parse.worker_loop.i2696441044.LeapRefinement.Host.Generated.Bodies.Sites
  have hord0 : Slice.index_usize ws.order 0#usize = Result.ok 0#usize := by
    unfold Slice.index_usize; simp [hord]
  have hjob0 : Slice.index_usize ws.jobs 0#usize = Result.ok job := by
    unfold Slice.index_usize; simp [hjobs]
  have hadd01 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
  apply QuietEval.bind (a := ((t', s', .Ok ()), { next := 1#usize, «end» := 1#usize },
      { «at» := 0#usize, budget := budget' }, alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)))
  · apply QuietEval.bind (a := (t', s', .Ok (), { next := 1#usize, «end» := 1#usize },
        { «at» := 0#usize, budget := budget' }, alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)))
    · unfold Body.Kernel.parse.worker_loop_loop.i4026835481.LeapRefinement.Host.Generated.Bodies.Sites
      apply QuietEval.ofMutual; dsimp only
      apply MQuietEval.bind (MQuietEval.lift (by rw [hrng]; exact parse_cursor_next_range_0_1))
      apply MQuietEval.bind (MQuietEval.lift hord0)
      apply MQuietEval.bind (a := ((t', s', .Ok ()), alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac), budget'))
      · apply MQuietEval.ofBody
        unfold Body.Kernel.parse.check_positions
        apply QuietEval.bind (a := (t', s', .Ok (), alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac), budget'))
        · unfold Body.Kernel.parse.check_positions_loop
          apply QuietEval.ofMutual; dsimp only
          rw [dite_eq_left (by scalar_tac)]
          apply MQuietEval.bind (MQuietEval.lift hord0)
          apply MQuietEval.bind (MQuietEval.lift hjob0)
          apply MQuietEval.bind (MQuietEval.ofBody hone)
          apply MQuietEval.bind (MQuietEval.lift parse_cover_empty_0)
          apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by simp [lift, hadd01]))
          apply MQuietEval.call; apply QuietEval.ofMutual; dsimp only
          rw [dite_eq_right (by scalar_tac)]
          exact MQuietEval.lift rfl
        · exact QuietEval.lift rfl
      · apply MQuietEval.bind (MQuietEval.lift (v := false) (by unfold core.result.Result.is_err; rfl))
        rw [dite_eq_right (by decide)]
        apply MQuietEval.call; apply QuietEval.ofMutual; dsimp only
        apply MQuietEval.bind (MQuietEval.lift (v := (none, { next := 1#usize, «end» := 1#usize })) (by
          unfold parse.Cursor.Insts.Leap_kernelParseRanges.next_range; simp))
        exact MQuietEval.lift rfl
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl

theorem quietEval_catchWorkerCursor_bad {p : Nat} {tls : ThreadLocal p}
    (ws : parse.WorkerState parse.Cursor) (prog : parse.Progress) (job : parse.Job)
    (hjobs : ws.jobs.val = [job])
    (hord : ws.order.val = [0#usize])
    (hrng : ws.ranges = { next := 0#usize, «end» := 1#usize })
    {t' : term.Terms} {s' : nbe.Store} {e : error_ast.Error error.Diagnostic} {budget' : parse.CheckingBudget}
    (hone : QuietEval tls (Body.Kernel.parse.check_one ws.terms ws.env ws.store job ws.base prog.budget)
      ((t', s', .Err e), budget')) :
    QuietEval tls (Body.SiteSource.catchWorkerCursor ws prog ())
      ((.Err (0#usize, e), s', alloc.vec.Vec.new (Usize × Usize)),
        { «at» := 0#usize, budget := budget' }) := by
  unfold Body.SiteSource.catchWorkerCursor
    Body.Kernel.parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once.i3982780903.LeapRefinement.Host.Generated.Bodies.Sites
    Body.Kernel.parse.worker_run.i463125415.LeapRefinement.Host.Generated.Bodies.Sites
    Body.Kernel.parse.worker_loop.i2696441044.LeapRefinement.Host.Generated.Bodies.Sites
  have hord0 : Slice.index_usize ws.order 0#usize = Result.ok 0#usize := by
    unfold Slice.index_usize; simp [hord]
  have hjob0 : Slice.index_usize ws.jobs 0#usize = Result.ok job := by
    unfold Slice.index_usize; simp [hjobs]
  apply QuietEval.bind (a := ((t', s', .Err (0#usize, e)), { next := 1#usize, «end» := 1#usize },
      { «at» := 0#usize, budget := budget' }, alloc.vec.Vec.new (Usize × Usize)))
  · apply QuietEval.bind (a := (t', s', .Err (0#usize, e), { next := 1#usize, «end» := 1#usize },
        { «at» := 0#usize, budget := budget' }, alloc.vec.Vec.new (Usize × Usize)))
    · unfold Body.Kernel.parse.worker_loop_loop.i4026835481.LeapRefinement.Host.Generated.Bodies.Sites
      apply QuietEval.ofMutual; dsimp only
      apply MQuietEval.bind (MQuietEval.lift (by rw [hrng]; exact parse_cursor_next_range_0_1))
      apply MQuietEval.bind (MQuietEval.lift hord0)
      apply MQuietEval.bind (a := ((t', s', .Err (0#usize, e)), alloc.vec.Vec.new (Usize × Usize), budget'))
      · apply MQuietEval.ofBody
        unfold Body.Kernel.parse.check_positions
        apply QuietEval.bind (a := (t', s', .Err (0#usize, e), alloc.vec.Vec.new (Usize × Usize), budget'))
        · unfold Body.Kernel.parse.check_positions_loop
          apply QuietEval.ofMutual; dsimp only
          rw [dite_eq_left (by scalar_tac)]
          apply MQuietEval.bind (MQuietEval.lift hord0)
          apply MQuietEval.bind (MQuietEval.lift hjob0)
          apply MQuietEval.bind (MQuietEval.ofBody hone)
          exact MQuietEval.lift rfl
        · exact QuietEval.lift rfl
      · apply MQuietEval.bind (MQuietEval.lift (v := true) (by unfold core.result.Result.is_err; rfl))
        rw [dite_eq_left rfl]
        exact MQuietEval.lift rfl
    · exact QuietEval.lift rfl
  · exact QuietEval.lift rfl


/-! ### Caller `flush` freeze, snapshot, fork, settle, and diagnostic-import helpers -/

private theorem vec_is_empty_of_nil {T : Type} (v : alloc.vec.Vec T) (h : v.val = []) :
    alloc.vec.Vec.is_empty alloc.alloc.Global v = Result.ok true := by
  unfold alloc.vec.Vec.is_empty; simp [h]

private theorem vec_is_empty_of_cons {T : Type} (v : alloc.vec.Vec T) {x : T} {xs : List T}
    (h : v.val = x :: xs) :
    alloc.vec.Vec.is_empty alloc.alloc.Global v = Result.ok false := by
  unfold alloc.vec.Vec.is_empty; simp [h]

private theorem vec_len_eq {T : Type} (v : alloc.vec.Vec T) (n : Usize) (h : v.val.length = n.val) :
    alloc.vec.Vec.len v = n :=
  uscalar_eq_of_val (by simp [alloc.vec.Vec.len, h])

private theorem quietEval_arena_freeze_packed {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec scope_backend.PackedNode) {x : scope_backend.PackedNode} {xs : List scope_backend.PackedNode}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val) :
    let a : verified_arena.Arena scope_backend.PackedNode :=
      { base := emptyBase scope_backend.PackedNode, tail := tail, «private» := false, leases := 0#usize }
    let a' : verified_arena.Arena scope_backend.PackedNode :=
      { base := { values := tail, len := n, flat := none },
        tail := alloc.vec.Vec.new scope_backend.PackedNode, «private» := false, leases := 0#usize }
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.freeze.i3142323339.LeapRefinement.Host.Generated.Bodies.L003_6 a)
      (true, a') := by
  intro a a'
  have hadd : Usize.wrapping_add 0#usize (alloc.vec.Vec.len tail) = n := by
    rw [vec_len_eq tail n hlen]
    exact usize_wrapping_add_eq (a := 0#usize) (b := n) (c := n) (by scalar_tac)
  unfold Body.Kernel.verified_arena.Arena.freeze.i3142323339.LeapRefinement.Host.Generated.Bodies.L003_6
  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_cons tail hne))
  dsimp only [a]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by scalar_tac)]
  apply QuietEval.bind (a := (emptyBase scope_backend.PackedNode, fun b => b))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i428635493.LeapRefinement.Host.Generated.Bodies.L003_6
    apply QuietEval.bind (QuietEval.read_exclusive .packedBase (emptyBase scope_backend.PackedNode))
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (a := ({ values := tail, len := n, flat := none }, alloc.vec.Vec.new scope_backend.PackedNode))
    · unfold Body.Kernel.storage.Base.append.i2092928578.LeapRefinement.Host.Generated.Bodies.L003_6
      apply QuietEval.bind (QuietEval.lift (v := n) (by simp [emptyBase, lift, hadd]))
      apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new scope_backend.PackedNode, fun v => (v, none))) (by
        unfold emptyBase; rfl))
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil _ (vec_new_val _)))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.read (.vecCapacity .packed) tail n
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_of_eq hlen))
      apply QuietEval.bind (QuietEval.read (.vecCapacity .packed) (alloc.vec.Vec.new scope_backend.PackedNode) 0#usize
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp))
      apply QuietEval.lift
      have hge : n ≥ 0#usize := by scalar_tac
      simp [hge, core.mem.swap]
    · exact QuietEval.lift rfl

private theorem quietEval_arena_freeze_level {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec level_ast.Univ) {x : level_ast.Univ} {xs : List level_ast.Univ}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val) :
    let a : verified_arena.Arena level_ast.Univ :=
      { base := emptyBase level_ast.Univ, tail := tail, «private» := false, leases := 0#usize }
    let a' : verified_arena.Arena level_ast.Univ :=
      { base := { values := tail, len := n, flat := none },
        tail := alloc.vec.Vec.new level_ast.Univ, «private» := false, leases := 0#usize }
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Generated.Bodies.L000_10 a)
      (true, a') := by
  intro a a'
  have hadd : Usize.wrapping_add 0#usize (alloc.vec.Vec.len tail) = n := by
    rw [vec_len_eq tail n hlen]
    exact usize_wrapping_add_eq (a := 0#usize) (b := n) (c := n) (by scalar_tac)
  unfold Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Generated.Bodies.L000_10
  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_cons tail hne))
  dsimp only [a]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by scalar_tac)]
  apply QuietEval.bind (a := (emptyBase level_ast.Univ, fun b => b))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i2157371920.LeapRefinement.Host.Generated.Bodies.L000_10
    apply QuietEval.bind (QuietEval.read_exclusive .levelBase (emptyBase level_ast.Univ))
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (a := ({ values := tail, len := n, flat := none }, alloc.vec.Vec.new level_ast.Univ))
    · unfold Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := n) (by simp [emptyBase, lift, hadd]))
      apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new level_ast.Univ, fun v => (v, none))) (by
        unfold emptyBase; rfl))
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil _ (vec_new_val _)))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.read (.vecCapacity .level) tail n
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_of_eq hlen))
      apply QuietEval.bind (QuietEval.read (.vecCapacity .level) (alloc.vec.Vec.new level_ast.Univ) 0#usize
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp))
      apply QuietEval.lift
      have hge : n ≥ 0#usize := by scalar_tac
      simp [hge, core.mem.swap]
    · exact QuietEval.lift rfl

private theorem quietEval_arena_freeze_name {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec (alloc.sync.Arc Str)) {x : alloc.sync.Arc Str} {xs : List (alloc.sync.Arc Str)}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val) :
    let a : verified_arena.Arena (alloc.sync.Arc Str) :=
      { base := emptyBase (alloc.sync.Arc Str), tail := tail, «private» := false, leases := 0#usize }
    let a' : verified_arena.Arena (alloc.sync.Arc Str) :=
      { base := { values := tail, len := n, flat := none },
        tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := false, leases := 0#usize }
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Generated.Bodies.L000_0 a)
      (true, a') := by
  intro a a'
  have hadd : Usize.wrapping_add 0#usize (alloc.vec.Vec.len tail) = n := by
    rw [vec_len_eq tail n hlen]
    exact usize_wrapping_add_eq (a := 0#usize) (b := n) (c := n) (by scalar_tac)
  unfold Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_cons tail hne))
  dsimp only [a]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by scalar_tac)]
  apply QuietEval.bind (a := (emptyBase (alloc.sync.Arc Str), fun b => b))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i2684689018.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .nameBase (emptyBase (alloc.sync.Arc Str)))
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (a := ({ values := tail, len := n, flat := none }, alloc.vec.Vec.new (alloc.sync.Arc Str)))
    · unfold Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Generated.Bodies.L000_0
      apply QuietEval.bind (QuietEval.lift (v := n) (by simp [emptyBase, lift, hadd]))
      apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new (alloc.sync.Arc Str), fun v => (v, none))) (by
        unfold emptyBase; rfl))
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil _ (vec_new_val _)))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.read (.vecCapacity .name) tail n
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_of_eq hlen))
      apply QuietEval.bind (QuietEval.read (.vecCapacity .name) (alloc.vec.Vec.new (alloc.sync.Arc Str)) 0#usize
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp))
      apply QuietEval.lift
      have hge : n ≥ 0#usize := by scalar_tac
      simp [hge, core.mem.swap]
    · exact QuietEval.lift rfl

private theorem quietEval_arena_freeze_nameKey {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec env.NameKey) {x : env.NameKey} {xs : List env.NameKey}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val) :
    let a : verified_arena.Arena env.NameKey :=
      { base := emptyBase env.NameKey, tail := tail, «private» := false, leases := 0#usize }
    let a' : verified_arena.Arena env.NameKey :=
      { base := { values := tail, len := n, flat := none },
        tail := alloc.vec.Vec.new env.NameKey, «private» := false, leases := 0#usize }
    QuietEval tls
      (Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Generated.Bodies.L000_0 a)
      (true, a') := by
  intro a a'
  have hadd : Usize.wrapping_add 0#usize (alloc.vec.Vec.len tail) = n := by
    rw [vec_len_eq tail n hlen]
    exact usize_wrapping_add_eq (a := 0#usize) (b := n) (c := n) (by scalar_tac)
  unfold Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Generated.Bodies.L000_0
  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_cons tail hne))
  dsimp only [a]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by scalar_tac)]
  apply QuietEval.bind (a := (emptyBase env.NameKey, fun b => b))
  · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i1753519259.LeapRefinement.Host.Generated.Bodies.L000_0
    apply QuietEval.bind (QuietEval.read_exclusive .nameKeyBase (emptyBase env.NameKey))
    exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
  · apply QuietEval.bind (a := ({ values := tail, len := n, flat := none }, alloc.vec.Vec.new env.NameKey))
    · unfold Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Generated.Bodies.L000_0
      apply QuietEval.bind (QuietEval.lift (v := n) (by simp [emptyBase, lift, hadd]))
      apply QuietEval.bind (QuietEval.lift (v := (alloc.vec.Vec.new env.NameKey, fun v => (v, none))) (by
        unfold emptyBase; rfl))
      apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil _ (vec_new_val _)))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.read (.vecCapacity .nameKey) tail n
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_of_eq hlen))
      apply QuietEval.bind (QuietEval.read (.vecCapacity .nameKey) (alloc.vec.Vec.new env.NameKey) 0#usize
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp))
      apply QuietEval.lift
      have hge : n ≥ 0#usize := by scalar_tac
      simp [hge, core.mem.swap]
    · exact QuietEval.lift rfl

def scopeFrozen (tail : alloc.vec.Vec scope_backend.PackedNode) (n : Usize)
    (headsBase : storage.Map U32 U32) : scope_backend.Storage :=
  { emptyStorage with
    packed := { base := { values := tail, len := n, flat := none },
                tail := alloc.vec.Vec.new scope_backend.PackedNode, «private» := false, leases := 0#usize }
    hints := { emptyStorage.hints with
      heads := { emptyStorage.hints.heads with base := headsBase }
      min_id := 0#u32 } }

def termsFrozen_good : term.Terms :=
  { initTerms with
    scope := scopeFrozen
      (alloc.vec.Vec.from (List.cons (packedSort 0#u32) (List.cons (packedSort 1#u32) List.nil)) (by simp; scalar_tac))
      2#usize (pairMap tagSort0 0#u32 tagSort1 1#u32)
    u := {
      levels := {
        base := { values := alloc.vec.Vec.from (List.cons .Zero (List.cons (.Succ 0#u32) List.nil)) (by simp; scalar_tac),
                  len := 2#usize, flat := none },
        tail := alloc.vec.Vec.new level_ast.Univ, «private» := false, leases := 0#usize },
      map := univInterner2 } }

def termsFrozen_bad : term.Terms :=
  { initTerms with
    scope := scopeFrozen
      (alloc.vec.Vec.from (List.cons (packedSort 0#u32) List.nil) (by simp; scalar_tac))
      1#usize (singletonMap tagSort0 0#u32)
    u := {
      levels := {
        base := { values := alloc.vec.Vec.from (List.cons .Zero List.nil) (by simp only [List.length_singleton]; scalar_tac),
                  len := 1#usize, flat := none },
        tail := alloc.vec.Vec.new level_ast.Univ, «private» := false, leases := 0#usize },
      map := initUnivInterner } }

private theorem quietEval_storage_freeze_gen {p : Nat} {tls : ThreadLocal p}
    (tail : alloc.vec.Vec scope_backend.PackedNode) {x : scope_backend.PackedNode} {xs : List scope_backend.PackedNode}
    (hne : tail.val = x :: xs) (n : Usize) (hlen : tail.val.length = n.val)
    (headsBase : storage.Map U32 U32) :
    let sc : scope_backend.Storage :=
      { emptyStorage with
        packed := { emptyStorage.packed with tail := tail }
        hints := { emptyStorage.hints with
          heads := { emptyStorage.hints.heads with base := headsBase }
          min_id := 0#u32 } }
    QuietEval tls (Body.Kernel.scope_backend.Storage.freeze sc) (true, scopeFrozen tail n headsBase) := by
  intro sc
  unfold Body.Kernel.scope_backend.Storage.freeze
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold sc scope_backend.Storage.leased verified_arena.Arena.leased emptyStorage emptyArena
    simp [bind_ok]))
  rw [dite_eq_right (by decide)]
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold sc verified_interner.Interner.leased emptyStorage emptyTermHints emptyInterner; rfl))
  rw [dite_eq_right (by decide)]
  apply QuietEval.bind (QuietEval.lift (v := false) (by
    unfold sc verified_interner.Interner.leased emptyStorage emptyTermHints emptyInterner; rfl))
  rw [dite_eq_right (by decide)]
  apply QuietEval.bind (a := sc)
  · unfold Body.Kernel.scope_backend.Storage.flush_free_tail
    apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.free_tail (vec_new_val _)))
    rw [dite_eq_left rfl]; exact QuietEval.lift rfl
  · apply QuietEval.bind (quietEval_arena_freeze_packed tail hne n hlen)
    apply QuietEval.bind (a := (sc.extra, sc.level_args, sc.wide_masks, sc.nats, sc.strs, sc.free_bounds, sc.hints, true))
    · rw [dite_eq_left rfl]
      apply QuietEval.bind (a := (true, sc.extra))
      · unfold Body.Kernel.verified_arena.Arena.freeze.i1212831201.LeapRefinement.Host.Generated.Bodies.L000_8
        apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.extra.tail (vec_new_val _)))
        rw [dite_eq_left rfl]; exact QuietEval.lift rfl
      · rw [dite_eq_left rfl]
        apply QuietEval.bind (a := (true, sc.level_args))
        · unfold Body.Kernel.verified_arena.Arena.freeze.i82244405.LeapRefinement.Host.Generated.Bodies.L003_5
          apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.level_args.tail (vec_new_val _)))
          rw [dite_eq_left rfl]; exact QuietEval.lift rfl
        · rw [dite_eq_left rfl]
          apply QuietEval.bind (a := (true, sc.wide_masks))
          · unfold Body.Kernel.verified_arena.Arena.freeze.i3878722405.LeapRefinement.Host.Generated.Bodies.L003_5
            apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.wide_masks.tail (vec_new_val _)))
            rw [dite_eq_left rfl]; exact QuietEval.lift rfl
          · rw [dite_eq_left rfl]
            apply QuietEval.bind (a := (true, sc.nats))
            · unfold Body.Kernel.verified_arena.Arena.freeze.i3901739823.LeapRefinement.Host.Generated.Bodies.L003_5
              apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.nats.tail (vec_new_val _)))
              rw [dite_eq_left rfl]; exact QuietEval.lift rfl
            · rw [dite_eq_left rfl]
              apply QuietEval.bind (a := (true, sc.strs))
              · unfold Body.Kernel.verified_arena.Arena.freeze.i303975177.LeapRefinement.Host.Generated.Bodies.L003_5
                apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.strs.tail (vec_new_val _)))
                rw [dite_eq_left rfl]; exact QuietEval.lift rfl
              · rw [dite_eq_left rfl]
                apply QuietEval.bind (a := (true, sc.free_bounds))
                · unfold Body.Kernel.verified_arena.Arena.freeze.i1212831201.LeapRefinement.Host.Generated.Bodies.L000_8
                  apply QuietEval.bind (QuietEval.lift (vec_is_empty_of_nil sc.free_bounds.tail (vec_new_val _)))
                  rw [dite_eq_left rfl]; exact QuietEval.lift rfl
                · rw [dite_eq_left rfl]
                  apply QuietEval.bind (a := (true, sc.hints.heads))
                  · unfold Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Generated.Bodies.L003_5
                    apply QuietEval.bind (QuietEval.lift (v := true) (by
                      unfold sc emptyStorage emptyTermHints emptyInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
                      rfl))
                    rw [dite_eq_left rfl]; exact QuietEval.lift rfl
                  · rw [dite_eq_left rfl]
                    apply QuietEval.bind (a := (true, sc.hints.previous))
                    · unfold Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Generated.Bodies.L003_5
                      apply QuietEval.bind (QuietEval.lift (v := true) (by
                        unfold sc emptyStorage emptyTermHints emptyInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
                        rfl))
                      rw [dite_eq_left rfl]; exact QuietEval.lift rfl
                    · exact QuietEval.lift rfl
    · exact QuietEval.lift rfl

theorem quietEval_terms_freeze_good {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Terms.freeze witnessInp5_good.t) termsFrozen_good := by
  unfold Body.Kernel.term.Terms.freeze
  have hsc : QuietEval tls (Body.Kernel.scope_backend.Storage.freeze witnessInp5_good.t.scope)
      (true, termsFrozen_good.scope) :=
    quietEval_storage_freeze_gen _ (x := packedSort 0#u32) (xs := [packedSort 1#u32]) rfl 2#usize (by decide) _
  apply QuietEval.bind hsc
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := termsFrozen_good.u)
  · unfold Body.Kernel.term.Universes.freeze
    apply QuietEval.bind (quietEval_arena_freeze_level _ (x := .Zero) (xs := [.Succ 0#u32]) rfl 2#usize (by decide))
    apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
    apply QuietEval.bind (a := (true, univInterner2))
    · unfold Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold witnessInp5_good witnessInp4_good witnessInp3_good witnessInp2 terms2 universes2 univInterner2
          emptyHashMap std.collections.hash.map.HashMap.is_empty
        rfl))
      rw [dite_eq_left rfl]; exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [massert, bind_ok]; rfl)
  · exact QuietEval.lift rfl

theorem quietEval_terms_freeze_bad {p : Nat} {tls : ThreadLocal p} :
    QuietEval tls (Body.Kernel.term.Terms.freeze witnessInp3_bad.t) termsFrozen_bad := by
  unfold Body.Kernel.term.Terms.freeze
  have hsc : QuietEval tls (Body.Kernel.scope_backend.Storage.freeze witnessInp3_bad.t.scope)
      (true, termsFrozen_bad.scope) :=
    quietEval_storage_freeze_gen _ (x := packedSort 0#u32) (xs := []) rfl 1#usize (by decide) _
  apply QuietEval.bind hsc
  apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
  apply QuietEval.bind (a := termsFrozen_bad.u)
  · unfold Body.Kernel.term.Universes.freeze
    apply QuietEval.bind (quietEval_arena_freeze_level _ (x := .Zero) (xs := []) rfl 1#usize (by decide))
    apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
    apply QuietEval.bind (a := (true, initUnivInterner))
    · unfold Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold witnessInp3_bad witnessInp2_bad witnessInp1 witnessInp0 initTerms initUniverses initUnivInterner
          emptyHashMap std.collections.hash.map.HashMap.is_empty
        rfl))
      rw [dite_eq_left rfl]; exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [massert, bind_ok]; rfl)
  · exact QuietEval.lift rfl

private theorem arena_fork_leased_ok {T : Type} (a : verified_arena.Arena T)
    (ht : a.tail.val = []) (hpriv : a.«private» = false) (hl : a.leases = 0#usize) :
    verified_arena.Arena.fork_leased a =
      Result.ok (({ base := a.base, tail := alloc.vec.Vec.new T, «private» := true, leases := 0#usize },
        { held := () }), { a with leases := 1#usize }) := by
  unfold verified_arena.Arena.fork_leased
  have hlt : 0#usize < core.num.Usize.MAX := by scalar_tac
  have hadd : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
  simp only [vec_is_empty_of_nil a.tail ht, hpriv, hl, hlt, massert,
    Bool.not_false, ↓reduceIte,
    alloc.sync.Arc.clone, lift, hadd, bind_ok]

private theorem arena_retire_ok {T : Type} (a : verified_arena.Arena T) (hl : a.leases = 1#usize)
    (lease : verified_arena.ArenaLease) :
    verified_arena.Arena.retire a lease = Result.ok { a with leases := 0#usize } := by
  unfold verified_arena.Arena.retire
  have hpos : 1#usize > 0#usize := by scalar_tac
  have hsub : Usize.wrapping_sub 1#usize 1#usize = 0#usize := usize_wrapping_sub_self 1#usize
  simp only [hl, hpos, massert, ↓reduceIte, lift, hsub, bind_ok]

private theorem interner_fork_leased_ok {K V : Type}
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)
    (self : verified_interner.Interner K V)
    (ht : self.tail = emptyHashMap K V) (hpriv : self.«private» = false) (hl : self.leases = 0#usize) :
    verified_interner.Interner.fork_leased H E SH C self =
      Result.ok (({ base := self.base, tail := emptyHashMap K V, «private» := true, leases := 0#usize },
        { held := () }), { self with leases := 1#usize }) := by
  unfold verified_interner.Interner.fork_leased
  have hemp : std.collections.hash.map.HashMap.is_empty self.tail = Result.ok true := by
    rw [ht]; unfold std.collections.hash.map.HashMap.is_empty emptyHashMap; rfl
  have hlt : 0#usize < core.num.Usize.MAX := by scalar_tac
  have hadd : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
  simp only [hemp, hpriv, hl, hlt, massert, Bool.not_false,
    ↓reduceIte, alloc.sync.Arc.clone, lift, hadd, hashMap_default_ok, bind_ok]

private theorem interner_retire_ok {K V : Type}
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (SH : storage.StableHash K) (C : core.clone.Clone K)
    (self : verified_interner.Interner K V) (hl : self.leases = 1#usize)
    (lease : verified_interner.InternerLease) :
    verified_interner.Interner.retire H E SH C self lease = Result.ok { self with leases := 0#usize } := by
  unfold verified_interner.Interner.retire
  have hpos : 1#usize > 0#usize := by scalar_tac
  have hsub : Usize.wrapping_sub 1#usize 1#usize = 0#usize := usize_wrapping_sub_self 1#usize
  simp only [hl, hpos, massert, ↓reduceIte, lift, hsub, bind_ok]

private theorem hashMap_clone_empty {K V : Type}
    (cK : core.clone.Clone K) (cV : core.clone.Clone V) :
    std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone cK cV
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal
      (emptyHashMap K V) = Result.ok (emptyHashMap K V) := by
  unfold std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone emptyHashMap
    KernelModel.cloneEntries KernelModel.FiniteMap.empty KernelModel.clonedContents
  simp [bind_ok]

private theorem terms_fork_and_retire_gen (t : term.Terms)
    (hpk_t : t.scope.packed.tail.val = []) (hpk_p : t.scope.packed.«private» = false) (hpk_l : t.scope.packed.leases = 0#usize)
    (hex_t : t.scope.extra.tail.val = []) (hex_p : t.scope.extra.«private» = false) (hex_l : t.scope.extra.leases = 0#usize)
    (hla_t : t.scope.level_args.tail.val = []) (hla_p : t.scope.level_args.«private» = false) (hla_l : t.scope.level_args.leases = 0#usize)
    (hwm_t : t.scope.wide_masks.tail.val = []) (hwm_p : t.scope.wide_masks.«private» = false) (hwm_l : t.scope.wide_masks.leases = 0#usize)
    (hna_t : t.scope.nats.tail.val = []) (hna_p : t.scope.nats.«private» = false) (hna_l : t.scope.nats.leases = 0#usize)
    (hst_t : t.scope.strs.tail.val = []) (hst_p : t.scope.strs.«private» = false) (hst_l : t.scope.strs.leases = 0#usize)
    (hfb_t : t.scope.free_bounds.tail.val = []) (hfb_p : t.scope.free_bounds.«private» = false) (hfb_l : t.scope.free_bounds.leases = 0#usize)
    (hhh_t : t.scope.hints.heads.tail = emptyHashMap U32 U32) (hhh_p : t.scope.hints.heads.«private» = false) (hhh_l : t.scope.hints.heads.leases = 0#usize)
    (hhp_t : t.scope.hints.previous.tail = emptyHashMap U32 U32) (hhp_p : t.scope.hints.previous.«private» = false) (hhp_l : t.scope.hints.previous.leases = 0#usize)
    (hfn : t.scope.free_names.data = emptyHashMap U128 U32)
    (hul_t : t.u.levels.tail.val = []) (hul_p : t.u.levels.«private» = false) (hul_l : t.u.levels.leases = 0#usize)
    (hum_t : t.u.map.tail = emptyHashMap level_ast.Univ U32) (hum_p : t.u.map.«private» = false) (hum_l : t.u.map.leases = 0#usize)
    (hpk_none : t.scope.hints.packed = none) :
    let tw : term.Terms := {
      scope := {
        packed := { base := t.scope.packed.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        extra := { base := t.scope.extra.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        level_args := { base := t.scope.level_args.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        wide_masks := { base := t.scope.wide_masks.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        nats := { base := t.scope.nats.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        strs := { base := t.scope.strs.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        free_bounds := { base := t.scope.free_bounds.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        free_tail := alloc.vec.Vec.new U32,
        free_tail_base := core.num.Usize.MAX,
        hints := {
          packed := t.scope.hints.packed,
          heads := { base := t.scope.hints.heads.base, tail := emptyHashMap U32 U32, «private» := true, leases := 0#usize },
          previous := { base := t.scope.hints.previous.base, tail := emptyHashMap U32 U32, «private» := true, leases := 0#usize },
          min_id := t.scope.hints.min_id, «private» := true },
        free_names := { data := emptyHashMap U128 U32 },
        subst_cache := emptyCache, abstract_cache := emptyCache, block_cache := emptyCache,
        values := alloc.vec.Vec.new U32, base_len := t.scope.packed.base.len },
      u := {
        levels := { base := t.u.levels.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
        map := { base := t.u.map.base, tail := emptyHashMap level_ast.Univ U32, «private» := true, leases := 0#usize } },
      instantiated := emptyHashMap U32 U32,
      instance_params := alloc.vec.Vec.new U32, instance_levels := alloc.vec.Vec.new U32 }
    ∃ lease tL,
      term.Terms.fork_leased t = Result.ok ((tw, lease), tL) ∧
      term.Terms.retire tL lease = Result.ok t := by
  intro tw
  have hfn_cl : verified_cache.Cache.fork t.scope.free_names = Result.ok { data := emptyHashMap U128 U32 } := by
    unfold verified_cache.Cache.fork
    rw [hfn, hashMap_clone_empty, bind_ok]
  have hcd : verified_cache.Cache.Insts.CoreDefaultDefault.default = Result.ok emptyCache := by
    unfold verified_cache.Cache.Insts.CoreDefaultDefault.default emptyCache
    rw [hashMap_default_ok]; simp [bind_ok]
  have hpk_len : verified_arena.Arena.len { t.scope.packed with leases := 1#usize } = Result.ok t.scope.packed.base.len :=
    arena_len_empty_tail _ hpk_t
  let al : verified_arena.ArenaLease := { held := () }
  let il : verified_interner.InternerLease := { held := () }
  let lease : term.TermsLease := {
    scope := { packed := al, extra := al, level_args := al, wide_masks := al,
               nats := al, strs := al, free_bounds := al,
               hints := { heads := il, previous := il } },
    levels := al, map := il }
  let tL : term.Terms := { t with
    scope := { t.scope with
      packed := { t.scope.packed with leases := 1#usize },
      extra := { t.scope.extra with leases := 1#usize },
      level_args := { t.scope.level_args with leases := 1#usize },
      wide_masks := { t.scope.wide_masks with leases := 1#usize },
      nats := { t.scope.nats with leases := 1#usize },
      strs := { t.scope.strs with leases := 1#usize },
      free_bounds := { t.scope.free_bounds with leases := 1#usize },
      hints := { t.scope.hints with
        heads := { t.scope.hints.heads with leases := 1#usize },
        previous := { t.scope.hints.previous with leases := 1#usize } } },
    u := {
      levels := { t.u.levels with leases := 1#usize },
      map := { t.u.map with leases := 1#usize } } }
  refine ⟨lease, tL, ?_, ?_⟩
  · unfold term.Terms.fork_leased scope_backend.Storage.fork_leased scope_backend.TermHints.fork_leased
      term.Universes.fork_leased
    have hcl_pk : core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArc hint_index.HintIndex)
        t.scope.hints.packed = Result.ok t.scope.hints.packed := by rw [hpk_none]; rfl
    simp only [arena_fork_leased_ok t.scope.packed hpk_t hpk_p hpk_l,
      arena_fork_leased_ok t.scope.extra hex_t hex_p hex_l,
      arena_fork_leased_ok t.scope.level_args hla_t hla_p hla_l,
      arena_fork_leased_ok t.scope.wide_masks hwm_t hwm_p hwm_l,
      arena_fork_leased_ok t.scope.nats hna_t hna_p hna_l,
      arena_fork_leased_ok t.scope.strs hst_t hst_p hst_l,
      arena_fork_leased_ok t.scope.free_bounds hfb_t hfb_p hfb_l,
      interner_fork_leased_ok _ _ _ _ t.scope.hints.heads hhh_t hhh_p hhh_l,
      interner_fork_leased_ok _ _ _ _ t.scope.hints.previous hhp_t hhp_p hhp_l,
      arena_fork_leased_ok t.u.levels hul_t hul_p hul_l,
      interner_fork_leased_ok _ _ _ _ t.u.map hum_t hum_p hum_l,
      hcl_pk, hfn_cl, hcd, hashMap_default_ok, bind_ok]
    dsimp only [uncurry, tw, lease, tL, al, il]
    simp only [bind_ok, hpk_len, uncurry]
  · unfold term.Terms.retire scope_backend.Storage.retire scope_backend.TermHints.retire
      term.Universes.retire
    dsimp only [tL, lease, al, il]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [interner_retire_ok _ _ _ _ _ rfl, bind_ok]
    rw [interner_retire_ok _ _ _ _ _ rfl, bind_ok]
    simp only [bind_ok]
    rw [arena_retire_ok _ rfl, bind_ok]
    rw [interner_retire_ok _ _ _ _ _ rfl, bind_ok]
    simp only [bind_ok]
    congr 1; cases t with
    | mk sc u inst ip il =>
      cases sc with
      | mk pk ex la wm na st fb ft ftb hi fn su ab bl va bsl =>
        cases pk; cases ex; cases la; cases wm; cases na; cases st; cases fb
        cases hi with | mk hpk hhd hpr hmi hpv =>
        cases hhd; cases hpr
        cases u with | mk ul um =>
        cases ul; cases um
        simp only at hpk_l hex_l hla_l hwm_l hna_l hst_l hfb_l hhh_l hhp_l hul_l hum_l
        subst hpk_l hex_l hla_l hwm_l hna_l hst_l hfb_l hhh_l hhp_l hul_l hum_l
        rfl

private theorem mapLedger_hold_empty_ok (lbl : U64) :
    env.MapLedger.hold { label := lbl, holders := alloc.vec.Vec.new (U64 × Usize) } =
    Result.ok (lbl, { label := lbl, holders := alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac) }) := by
  unfold env.MapLedger.hold env.MapLedger.entry
  rw [env.MapLedger.entry_loop.eq_def]
  have hlt0 : ¬ (0#usize < (alloc.vec.Vec.new (U64 × Usize)).len) := by
    simp [alloc.vec.Vec.len]
  rw [ite_eq_right hlt0, bind_ok]
  have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new (U64 × Usize)) (lbl, 1#usize) =
      Result.ok (alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac)) := by
    obtain ⟨v', hv', hval⟩ := wp_spec_ok (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (U64 × Usize)) (lbl, 1#usize)
      (by simp; scalar_tac))
    rw [hv']; congr 1; apply alloc.vec.Vec.ext; simp [hval]
  rw [hpush, bind_ok]

private theorem mapLedger_release_single_ok (lbl : U64) :
    env.MapLedger.release { label := lbl, holders := alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac) } lbl =
    Result.ok { label := lbl, holders := alloc.vec.Vec.new (U64 × Usize) } := by
  unfold env.MapLedger.release env.MapLedger.entry
  rw [env.MapLedger.entry_loop.eq_def]
  have hlt : 0#usize < (alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac)).len := by
    simp [alloc.vec.Vec.len]
  have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U64 × Usize))
      (alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac)) 0#usize = Result.ok (lbl, 1#usize) := by
    unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
    obtain ⟨x, hx, hxeq⟩ := wp_spec_ok (Slice.index_usize_spec
      (alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac)).slice 0#usize (by change 0 < 1; omega))
    dsimp only; rw [hx, hxeq]; rfl
  have hmut0 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (U64 × Usize))
      (alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac)) 0#usize =
      Result.ok ((lbl, 1#usize), fun p => alloc.vec.Vec.from [p] (by scalar_tac)) := by
    unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
    obtain ⟨⟨x, f⟩, hf, hxeq, hfeq⟩ := wp_spec_ok (Slice.index_mut_usize_spec
      (alloc.vec.Vec.from [(lbl, 1#usize)] (by scalar_tac)).slice 0#usize (by change 0 < 1; omega))
    simp only [hf, Bind.bind, bind_ok]
    congr 1; apply Prod.ext
    · exact hxeq
    · funext p; apply alloc.vec.Vec.ext; rw [hfeq]; rfl
  have hsub1 : Usize.wrapping_sub 1#usize 1#usize = 0#usize := usize_wrapping_sub_self 1#usize
  have hidx0' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U64 × Usize))
      (alloc.vec.Vec.from [(lbl, 0#usize)] (by scalar_tac)) 0#usize = Result.ok (lbl, 0#usize) := by
    unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
    obtain ⟨x, hx, hxeq⟩ := wp_spec_ok (Slice.index_usize_spec
      (alloc.vec.Vec.from [(lbl, 0#usize)] (by scalar_tac)).slice 0#usize (by change 0 < 1; omega))
    dsimp only; rw [hx, hxeq]; rfl
  have hswap : alloc.vec.Vec.swap_remove alloc.alloc.Global
      (alloc.vec.Vec.from [(lbl, 0#usize)] (by scalar_tac)) 0#usize =
      Result.ok ((lbl, 0#usize), alloc.vec.Vec.new (U64 × Usize)) := by
    unfold alloc.vec.Vec.swap_remove
    rw [dite_eq_left (by simp)]; rfl
  simp only [hlt, ↓reduceIte, hidx0, core.option.Option.expect, Result.ofOption, hmut0, lift,
    hsub1, hidx0', hswap, uncurry, bind_ok]

private theorem env_snapshot_and_retire {p : Nat} {tls : ThreadLocal p} (tyId : U32) :
    ∃ (envW : alloc.sync.Arc env.Environment) (lease : env.SnapshotLease) (envL : env.Environment)
      (cc : alloc.sync.Arc env.CheckingCache),
      QuietEval tls (Body.Kernel.env.Environment.snapshot_for_checking (env2 tyId))
        ((envW, lease), envL) ∧
      env.Environment.retire_snapshot envL lease = Result.ok { env2 tyId with
        names := { base := { values := env1.names.tail, len := 2#usize, flat := none },
                   tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := false, leases := 0#usize },
        name_keys := { base := { values := env1.name_keys.tail, len := 2#usize, flat := none },
                       tail := alloc.vec.Vec.new env.NameKey, «private» := false, leases := 0#usize } } ∧
      envW.checking_cache = some cc ∧
      envW.names.base.len = 2#usize ∧
      envW.names.tail = alloc.vec.Vec.new (alloc.sync.Arc Str) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
        (alloc.vec.Vec.deref envW.names.base.values) 0#usize = Result.ok (some emptyStr) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
        (alloc.vec.Vec.deref envW.names.base.values) 1#usize = Result.ok (some strD) := by
  let namesF : verified_arena.Arena (alloc.sync.Arc Str) :=
    { base := { values := env1.names.tail, len := 2#usize, flat := none },
      tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := false, leases := 0#usize }
  let nkeysF : verified_arena.Arena env.NameKey :=
    { base := { values := env1.name_keys.tail, len := 2#usize, flat := none },
      tail := alloc.vec.Vec.new env.NameKey, «private» := false, leases := 0#usize }
  let envF : env.Environment := { env2 tyId with names := namesF, name_keys := nkeysF }
  have hct : ∃ cc : alloc.sync.Arc env.CheckingCache, env.Environment.checking_tables envF = Result.ok cc := by
    unfold env.Environment.checking_tables
    have hloc : storage.Map.is_local_only U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash envF.decls = Result.ok true := by
      unfold envF env2 singletonMap storage.Map.is_local_only; rfl
    have hnlen : verified_arena.Arena.len envF.names = Result.ok 2#usize :=
      arena_len_empty_tail namesF (vec_new_val _)
    let dm0 : env.DeclMeta := { «class» := 0#u8, flags := 0#u8, height := 0#u32 }
    have hdm : env.DeclMeta.Insts.CoreDefaultDefault.default = Result.ok dm0 := by
      unfold env.DeclMeta.Insts.CoreDefaultDefault.default dm0
      simp only [core.default.DefaultU8.default, core.default.DefaultU32.default]
      rfl
    have hcl_opt : (core.option.Option.Insts.CoreCloneClone (core.clone.CloneArc env.Decl)).clone none = Result.ok none := rfl
    have hcl_dm : env.DeclMeta.Insts.CoreCloneClone.clone dm0 = Result.ok dm0 := by
      unfold env.DeclMeta.Insts.CoreCloneClone.clone dm0
      simp
    obtain ⟨dense0, hdense0, hdense0_eq⟩ :=
      wp_spec_ok (alloc.vec.from_elem_spec (core.option.Option.Insts.CoreCloneClone (core.clone.CloneArc env.Decl))
        (none : Option (alloc.sync.Arc env.Decl)) 2#usize hcl_opt)
    obtain ⟨meta0, hmeta0, hmeta0_eq⟩ :=
      wp_spec_ok (alloc.vec.from_elem_spec env.DeclMeta.Insts.CoreCloneClone dm0 2#usize hcl_dm)
    have hdense0_len : dense0.val.length = 2 := by rw [hdense0_eq.1]; simp
    have hmeta0_len : meta0.val.length = 2 := by rw [hmeta0_eq.1]; simp
    have hrows : storage.Map.local_entries U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash envF.decls =
        Result.ok { remaining := [(1#u32, envDeclDef tyId)] } := by
      have hper := (KernelModel.mapOrderVal envF.decls.local).property
      unfold envF env2 singletonMap singletonHashMap putHashMap emptyHashMap at hper
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
        KernelModel.FiniteMap.erase, List.filter_nil] at hper
      have hmo : KernelModel.mapOrder envF.decls.local = [(1#u32, envDeclDef tyId)] :=
        List.perm_singleton.mp hper
      unfold storage.Map.local_entries std.collections.hash.map.HashMap.iter
      simp only [envF, env2, singletonMap, core.option.Option.is_none, Option.isNone, massert,
        ↓reduceIte, bind_ok]
      exact congrArg (fun l => Result.ok ({ remaining := l } : std.collections.hash.map.Iter U32 (alloc.sync.Arc env.Decl))) hmo
    have hloop : ∃ d1 m1, env.Environment.checking_tables_loop
        { remaining := [(1#u32, envDeclDef tyId)] } envF 2#usize dense0 meta0 envF.decls =
        Result.ok (d1, m1) := by
      have hnext0 : std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          { remaining := [(1#u32, envDeclDef tyId)] } =
          Result.ok (some (1#u32, envDeclDef tyId), { remaining := [] }) := rfl
      have hcast1 : UScalar.cast .Usize 1#u32 = 1#usize := cast_u32_to_usize_eq rfl
      have hlt12 : 1#usize < 2#usize := by scalar_tac
      have hcls : env.classify_decl_meta (envDeclDef tyId).kind =
          Result.ok (1#u8, 1#u8 ||| (UScalar.wrapping_shl_IScalar 2#u8 2#i32), 0#u32) := by
        unfold envDeclDef env.classify_decl_meta; simp [lift, bind_ok]
      have hd_mut : ∃ f, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option (alloc.sync.Arc env.Decl))) dense0 1#usize =
          Result.ok (dense0.val[1]'(by omega), f) := by
        unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
        have hlt : 1#usize.val < dense0.val.length := by scalar_tac
        obtain ⟨⟨x, f⟩, hf, hxeq, _⟩ := wp_spec_ok (Slice.index_mut_usize_spec dense0.slice 1#usize hlt)
        refine ⟨fun o' => { slice := f o' }, ?_⟩
        simp only [hf, Bind.bind, bind_ok]; congr 2
      obtain ⟨fd, hfd⟩ := hd_mut
      have hm_mut : ∃ f, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice env.DeclMeta) meta0 1#usize =
          Result.ok (meta0.val[1]'(by omega), f) := by
        unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
        have hlt : 1#usize.val < meta0.val.length := by scalar_tac
        obtain ⟨⟨x, f⟩, hf, hxeq, _⟩ := wp_spec_ok (Slice.index_mut_usize_spec meta0.slice 1#usize hlt)
        refine ⟨fun o' => { slice := f o' }, ?_⟩
        simp only [hf, Bind.bind, bind_ok]; congr 2
      obtain ⟨fm, hfm⟩ := hm_mut
      have hnext1 : std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ remaining := [] } : std.collections.hash.map.Iter U32 (alloc.sync.Arc env.Decl)) =
          Result.ok (none, { remaining := [] }) := rfl
      refine ⟨fd (some (envDeclDef tyId)), fm { «class» := 1#u8, flags := 1#u8 ||| (UScalar.wrapping_shl_IScalar 2#u8 2#i32), height := 0#u32 }, ?_⟩
      rw [env.Environment.checking_tables_loop.eq_def, hnext0, bind_ok]
      simp only [uncurry, lift, hcast1, hlt12, ↓reduceIte, alloc.sync.Arc.deref, hcls, hfm, hfd,
        alloc.sync.Arc.clone, bind_ok]
      rw [env.Environment.checking_tables_loop.eq_def, hnext1, bind_ok]; rfl
    obtain ⟨d1, m1, hloop_eq⟩ := hloop
    refine ⟨alloc.sync.Arc.new { dense_decls := some d1, decl_meta := some m1 }, ?_⟩
    simp only [alloc.sync.Arc.deref, lift, hloc, hnlen, hdm, hdense0, hmeta0, ↓reduceIte,
      hrows, hloop_eq, uncurry, bind_ok]
  obtain ⟨cc, hcc⟩ := hct
  have hhold_d : (env2 tyId).decls_ledger.hold =
      Result.ok (3#u64, { label := 3#u64, holders := alloc.vec.Vec.from [(3#u64, 1#usize)] (by scalar_tac) }) :=
    mapLedger_hold_empty_ok 3#u64
  have hhold_n : (env2 tyId).names_ledger.hold =
      Result.ok (2#u64, { label := 2#u64, holders := alloc.vec.Vec.from [(2#u64, 1#usize)] (by scalar_tac) }) :=
    mapLedger_hold_empty_ok 2#u64
  have hrel := mapLedger_release_single_ok
  have hmap_def : storage.Map.Insts.CoreDefaultDefault.default env.NameKey U32 =
      Result.ok ({ flat := none, «local» := emptyHashMap env.NameKey U32,
                   removed := emptyHashSet env.NameKey, len := 0#usize, undo := none } : storage.Map env.NameKey U32) := by
    unfold storage.Map.Insts.CoreDefaultDefault.default
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default emptyHashSet
    simp only [hashMap_default_ok, bind_ok]
  let envW : alloc.sync.Arc env.Environment := {
    decls := (env2 tyId).decls,
    names := { base := namesF.base, tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := true, leases := 0#usize },
    name_map := (env2 tyId).name_map,
    name_keys := { base := nkeysF.base, tail := alloc.vec.Vec.new env.NameKey, «private» := true, leases := 0#usize },
    name_intern := { flat := none, «local» := emptyHashMap env.NameKey U32,
                     removed := emptyHashSet env.NameKey, len := 0#usize, undo := none },
    compact_name_intern := none,
    checking_cache := some cc,
    decls_ledger := { (env2 tyId).decls_ledger with holders := alloc.vec.Vec.new (U64 × Usize) },
    names_ledger := { (env2 tyId).names_ledger with holders := alloc.vec.Vec.new (U64 × Usize) },
    last_label := (env2 tyId).last_label,
    saved_decls_undo := 0#usize,
    written := none }
  let lease : env.SnapshotLease := { names := { held := () }, name_keys := { held := () }, decls := 3#u64, name_map := 2#u64 }
  let envL : env.Environment := { env2 tyId with
    names := { namesF with leases := 1#usize },
    name_keys := { nkeysF with leases := 1#usize },
    decls_ledger := { label := 3#u64, holders := alloc.vec.Vec.from [(3#u64, 1#usize)] (by scalar_tac) },
    names_ledger := { label := 2#u64, holders := alloc.vec.Vec.from [(2#u64, 1#usize)] (by scalar_tac) } }
  refine ⟨envW, lease, envL, cc, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · unfold Body.Kernel.env.Environment.snapshot_for_checking
    apply QuietEval.bind (quietEval_arena_freeze_name env1.names.tail (x := emptyStr) (xs := [strD]) rfl 2#usize (by rfl))
    apply QuietEval.bind (QuietEval.lift (v := ()) (by simp [massert]))
    apply QuietEval.bind (quietEval_arena_freeze_nameKey env1.name_keys.tail
      (x := env.NameKey.Root) (xs := [env.NameKey.Str 0#u32 strD]) rfl 2#usize (by rfl))
    apply QuietEval.lift
    dsimp only [uncurry, massert]; rw [ite_eq_left rfl, bind_ok, hcc, bind_ok]
    simp only [lift, alloc.sync.Arc.clone, bind_ok]
    have hfk_n := arena_fork_leased_ok namesF (vec_new_val _) rfl rfl
    have hfk_k := arena_fork_leased_ok nkeysF (vec_new_val _) rfl rfl
    dsimp only [namesF] at hfk_n
    dsimp only [nkeysF] at hfk_k
    simp only [hfk_n, hfk_k, hmap_def, hhold_d, hhold_n, uncurry, bind_ok]
    rfl
  · unfold env.Environment.retire_snapshot
    rw [arena_retire_ok _ rfl _, bind_ok, arena_retire_ok _ rfl _, bind_ok,
      hrel 3#u64, bind_ok, hrel 2#u64, bind_ok]
    rfl
  · unfold envW namesF env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref]
  · unfold envW namesF env1 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp [alloc.vec.Vec.deref]

theorem quietEval_pooled_store_empty {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (hstores : inp.stores = alloc.vec.Vec.new nbe.Store)
    (hbv : inp.base_verdicts = (nbe.Known.NONE, emptyHashMap U32 Bool)) :
    ∃ s0 : nbe.Store,
      QuietEval tls (Body.Kernel.parse.Input.pooled_store inp) (s0, inp) ∧
      StoreInitFields s0 := by
  obtain ⟨s0, hs0, hs0_init⟩ := store_default_quiet (tls := tls)
  have hnat : s0.native = emptyHashMap U32 Bool := hs0_init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvk : s0.verdict_known = nbe.Known.NONE := hs0_init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨s0, ?_, hs0_init⟩
  unfold Body.Kernel.parse.Input.pooled_store
  apply QuietEval.bind (QuietEval.lift (v := (none, alloc.vec.Vec.new nbe.Store)) (by
    rw [hstores]; exact vec_pop_empty))
  apply QuietEval.bind (QuietEval.lift (v := emptyHashMap U32 Bool) (by
    rw [hbv]; exact hashMap_clone_empty core.clone.CloneU32 core.clone.CloneBool))
  apply QuietEval.bind (a := s0)
  · unfold Body.Kernel.nbe.Store.with_verdicts
    apply QuietEval.bind hs0
    apply QuietEval.lift
    rw [hbv]; dsimp only
    congr 1; cases s0; simp only at hnat hvk; subst hnat; subst hvk; rfl
  · apply QuietEval.lift
    congr 1; cases inp; simp only at hstores; subst hstores; rfl

theorem covered_indices_one :
    parse.covered_indices
      (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref
      (alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)).deref
      (alloc.vec.Vec.from [false] (by scalar_tac)).slice =
    Result.ok (some 1#usize, (alloc.vec.Vec.from [true] (by scalar_tac)).slice) := by
  unfold parse.covered_indices SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  rw [parse.covered_indices_loop0.eq_def]
  have hn0 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)).deref, 0⟩ =
      Result.ok (some (0#usize, 1#usize), ⟨(alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)).deref, 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref, Slice.getElem_Nat_eq]
  have h0le1 : ¬ (0#usize > 1#usize) := by scalar_tac
  have hlen1 : Slice.len (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref = 1#usize :=
    uscalar_eq_of_val (by simp [Slice.len, alloc.vec.Vec.deref])
  have h1le1 : ¬ (1#usize > 1#usize) := by scalar_tac
  have hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Usize)
      (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref { start := 0#usize, «end» := 1#usize } =
      Result.ok (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index
    have hle : 0#usize.val ≤ 1#usize.val ∧ 1#usize.val ≤ (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref.val.length := by
      simp [alloc.vec.Vec.deref]
    simp [alloc.vec.Vec.deref]
  have hinner : parse.covered_indices_loop0_loop0
      ⟨(alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref, 0⟩
      (alloc.vec.Vec.from [false] (by scalar_tac)).slice 0#usize 0#usize 1#usize
      ⟨(alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)).deref, 1⟩ 0#usize 1#usize
      (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref =
      Result.ok (Sum.inl ((alloc.vec.Vec.from [true] (by scalar_tac)).slice, 1#usize)) := by
    rw [parse.covered_indices_loop0_loop0.eq_def]
    have hi0 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref, 0⟩ =
        Result.ok (some 0#usize, ⟨(alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref, 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref, Slice.getElem_Nat_eq]
    have hgm : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        (alloc.vec.Vec.from [false] (by scalar_tac)).slice 0#usize =
        Result.ok (some false, fun o => match o with
          | none => (alloc.vec.Vec.from [false] (by scalar_tac)).slice
          | some b => (alloc.vec.Vec.from [b] (by scalar_tac)).slice) := by
      unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get_mut
      dsimp only; congr 1; apply Prod.ext
      · rfl
      · funext o; cases o <;> (apply Slice.ext; rw [Slice.set_opt_val_eq]; change List.set_opt [false] 0 _ = _; rw [List.set_opt_zero_cons]; rfl)
    have hadd01 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
      usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
    have hi1 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref, 1⟩ =
        Result.ok (none, ⟨(alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref, 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref]
    rw [hi0, bind_ok]; dsimp only [uncurry]
    rw [hgm, bind_ok]
    simp only [uncurry, core.mem.replace, Bool.false_eq_true, ↓reduceIte, lift, hadd01, bind_ok]
    rw [parse.covered_indices_loop0_loop0.eq_def, hi1, bind_ok]; rfl
  have hn1 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)).deref, 1⟩ =
      Result.ok (none, ⟨(alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac)).deref, 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref]
  rw [hn0, bind_ok]; dsimp only [uncurry]
  rw [ite_eq_right h0le1, hlen1, ite_eq_right h1le1, hsub, bind_ok]
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  rw [bind_ok, hinner, bind_ok]; dsimp only [uncurry]
  rw [parse.covered_indices_loop0.eq_def, hn1, bind_ok]; rfl

theorem covered_indices_empty :
    parse.covered_indices
      (alloc.vec.Vec.from [0#usize] (by scalar_tac)).deref
      (alloc.vec.Vec.new (Usize × Usize)).deref
      (alloc.vec.Vec.from [false] (by scalar_tac)).slice =
    Result.ok (some 0#usize, (alloc.vec.Vec.from [false] (by scalar_tac)).slice) := by
  unfold parse.covered_indices SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  rw [parse.covered_indices_loop0.eq_def]
  have hn0 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.new (Usize × Usize)).deref, 0⟩ =
      Result.ok (none, ⟨(alloc.vec.Vec.new (Usize × Usize)).deref, 0⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref]
  rw [hn0, bind_ok]; rfl

private def termsFrozen_bad_u1 : term.Universes := {
  levels := { termsFrozen_bad.u.levels with
    tail := alloc.vec.Vec.from (List.cons (.Succ 0#u32) List.nil) (by simp; scalar_tac) },
  map := { termsFrozen_bad.u.map with
    base := pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32 } }

private theorem quietEval_termsFrozen_bad_level1 {p : Nat} {tls : ThreadLocal p} : QuietEval tls (Body.Kernel.term.Universes.level termsFrozen_bad.u (.Succ 0#u32)) (1#u32, termsFrozen_bad_u1) := by
  unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
  dsimp only
  apply QuietEval.bind (a := (some 1#u32, termsFrozen_bad_u1.levels, termsFrozen_bad_u1.map))
  · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (arena_len_empty_tail _ (vec_new_val _)))
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      unfold verified_level_store.fits
      simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
      have hlt : 0#usize < 1#usize := by scalar_tac
      rw [decide_eq_true hlt]))
    rw [dite_eq_left rfl]
    apply QuietEval.bind (a := none)
    · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        unfold termsFrozen_bad initUnivInterner emptyHashMap std.collections.hash.map.HashMap.get
        simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty]))
      apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) rfl)
      unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
      apply QuietEval.bind (QuietEval.lift (v := none) (by
        unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
          KernelModel.FiniteMap.search
        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
          List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
        have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by
          unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
        simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte, KernelModel.FiniteMap.search]; rfl))
      split
      · exact QuietEval.lift rfl
      · rename_i hno; exact absurd rfl hno
    · apply QuietEval.bind (a := Sum.inl ())
      · exact QuietEval.lift rfl
      · dsimp only
        have hne_umax : ¬ (1#usize = core.num.Usize.MAX) := by
          intro heq; have := congrArg UScalar.val heq
          have hle := UScalar.cMax_le_rMax UScalarTy.Usize
          simp [core.num.Usize.MAX] at this; scalar_tac
        rw [dite_eq_right_of_eq_false (eq_false hne_umax)]
        apply QuietEval.bind (QuietEval.lift (v := UScalar.cast UScalarTy.Usize core.num.U32.MAX) rfl)
        have hgt : ¬ (1#usize > UScalar.cast UScalarTy.Usize core.num.U32.MAX) := by
          have hc : UScalar.cast UScalarTy.Usize core.num.U32.MAX = Usize.ofNatCore (2 ^ 32 - 1) (by scalar_tac) :=
            cast_u32_to_usize_eq (by simp [core.num.U32.MAX, Usize.ofNatCore_val_eq, U32.rMax])
          rw [hc]; scalar_tac
        rw [dite_eq_right_of_eq_false (eq_false hgt)]
        apply QuietEval.bind (QuietEval.lift (v := 1#u32) (by
          simp only [lift]; exact congrArg Result.ok (cast_usize_to_u32_eq rfl)))
        apply QuietEval.bind (QuietEval.lift (v := termsFrozen_bad_u1.levels) (by
          unfold verified_arena.Arena.push termsFrozen_bad termsFrozen_bad_u1
          rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
          exact congrArg Result.ok (by congr 1)))
        apply QuietEval.bind (a := termsFrozen_bad_u1.map)
        · unfold Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Generated.Bodies.L000_10
          rw [dite_eq_right (by decide)]
          apply QuietEval.bind (QuietEval.lift (v := true) (by
            unfold termsFrozen_bad initUnivInterner emptyHashMap std.collections.hash.map.HashMap.is_empty
            simp [KernelModel.FiniteMap.empty]))
          rw [dite_eq_left rfl, dite_eq_right (by change ¬ (0#usize > 0#usize); scalar_tac)]
          apply QuietEval.bind (a := (termsFrozen_bad.u.map.base, fun b => b))
          · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i780701875.LeapRefinement.Host.Generated.Bodies.L000_10
            apply QuietEval.bind (QuietEval.read_exclusive .levelInterner termsFrozen_bad.u.map.base)
            exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
          · apply QuietEval.bind (a := pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32)
            · unfold Body.Kernel.storage.Map.insert.i3060476890.LeapRefinement.Host.Generated.Bodies.L000_10
              apply QuietEval.bind (QuietEval.lift (v := Sum.inr (pairMap level_ast.Univ.Zero 0#u32 (.Succ 0#u32) 1#u32)) (by
                unfold termsFrozen_bad initUnivInterner singletonMap pairMap
                  singletonHashMap pairHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
                  core.option.Option.is_none
                simp only [Option.isNone, ↓reduceIte, KernelModel.FiniteMap.search, KernelModel.FiniteMap.put,
                  KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase, List.filter_nil, bind_ok]
                have hne : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero (.Succ 0#u32) = Result.ok false := by
                  unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
                simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte]
                rw [withContents_eq _ _ (by simp; scalar_tac)]
                simp only [bind_ok]; rfl))
              exact QuietEval.lift rfl
            · exact QuietEval.lift rfl
        · exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect])

private def termsFrozen_bad_t1 : term.Terms := { termsFrozen_bad with u := termsFrozen_bad_u1 }
private def termsFrozen_bad_sc2 : scope_backend.Storage := {
  termsFrozen_bad.scope with
  packed := { termsFrozen_bad.scope.packed with
    tail := alloc.vec.Vec.from (List.cons (packedSort 1#u32) List.nil) (by simp; scalar_tac) },
  hints := { termsFrozen_bad.scope.hints with
    heads := { termsFrozen_bad.scope.hints.heads with base := pairMap tagSort0 0#u32 tagSort1 1#u32 } } }

private theorem quietEval_termsFrozen_bad_node1 {p : Nat} {tls : ThreadLocal p} : QuietEval tls (Body.Kernel.term.Terms.node termsFrozen_bad_t1 (.Sort 1#u32)) (1#u32, { termsFrozen_bad_t1 with scope := termsFrozen_bad_sc2 }) := by
  have hulen : verified_arena.Arena.len termsFrozen_bad_t1.u.levels = Result.ok 2#usize := by
    unfold termsFrozen_bad_t1 termsFrozen_bad_u1 termsFrozen_bad verified_arena.Arena.len storage.Base.impl.len
    simp only [alloc.sync.Arc.deref, lift, alloc.vec.Vec.len, bind_ok]
    exact congrArg Result.ok (usize_wrapping_add_eq (a := 1#usize) (b := 1#usize) (c := 2#usize) (by simp))
  have hplen : verified_arena.Arena.len termsFrozen_bad_t1.scope.packed = Result.ok 1#usize :=
    arena_len_empty_tail _ (vec_new_val _)
  unfold Body.Kernel.term.Terms.node Body.Kernel.scope_backend.Storage.construct
  apply QuietEval.bind (a := (some 1#u32, termsFrozen_bad_sc2))
  · apply QuietEval.bind (QuietEval.lift hulen)
    apply QuietEval.bind (QuietEval.lift (v := true) (by
      unfold verified_leaf_scope.levels_before
      simp only [lift, cast_u32_to_usize_eq (a := 1#u32) (b := 1#usize) rfl, bind_ok]
      have hlt : 1#usize < 2#usize := by scalar_tac
      rw [decide_eq_true hlt]))
    rw [dite_eq_left rfl]
    apply QuietEval.bind (a := false)
    · unfold Body.Kernel.verified_leaf_scope.parameters
      apply QuietEval.bind (QuietEval.lift (v := (Aeneas.Std.Array.empty U32).to_slice) rfl)
      apply QuietEval.bind (a := true)
      · unfold Body.Kernel.verified_level_scope.allowed
        apply QuietEval.ofMutual; dsimp only
        apply MQuietEval.bind (MQuietEval.lift (v := 1#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
        apply MQuietEval.bind (a := some (.Succ 0#u32))
        · apply MQuietEval.ofBody
          exact quietEval_arena_try_get_tail_univ termsFrozen_bad_t1.u.levels 1#usize 0#usize (.Succ 0#u32)
            (by unfold termsFrozen_bad_t1 termsFrozen_bad_u1 termsFrozen_bad core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
                simp [alloc.vec.Vec.deref])
            (by unfold termsFrozen_bad_t1 termsFrozen_bad_u1 termsFrozen_bad; exact usize_wrapping_sub_self 1#usize)
            (by unfold termsFrozen_bad_t1 termsFrozen_bad_u1 termsFrozen_bad core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
                simp [alloc.vec.Vec.deref])
        · dsimp only
          apply MQuietEval.bind (a := Sum.inr true)
          · rw [dite_eq_left (by scalar_tac)]
            apply MQuietEval.bind (a := true)
            · apply MQuietEval.call; apply QuietEval.ofMutual; dsimp only
              apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
              apply MQuietEval.bind (a := some .Zero)
              · apply MQuietEval.ofBody
                exact quietEval_arena_try_get_base_univ termsFrozen_bad_t1.u.levels 0#usize .Zero
                  (by unfold termsFrozen_bad_t1 termsFrozen_bad_u1 termsFrozen_bad core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
                      simp [alloc.vec.Vec.deref])
              · apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr true) rfl)
                exact MQuietEval.lift rfl
            · exact MQuietEval.lift rfl
          · exact MQuietEval.lift rfl
      · exact QuietEval.lift rfl
    · unfold Body.Kernel.scope_backend.Storage.node
      apply QuietEval.bind (QuietEval.lift hplen)
      apply QuietEval.bind (QuietEval.lift (v := true) (by unfold verified_node_eq.children_before; simp [bind_ok]))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (QuietEval.lift (v := hashSort1) fingerprint_sort1)
      apply QuietEval.bind (a := Sum.inl ())
      · rw [dite_eq_left rfl]
        apply QuietEval.bind (QuietEval.lift (v := true) (by
          unfold termsFrozen_bad_t1 termsFrozen_bad scopeFrozen emptyStorage; simp))
        apply QuietEval.bind (a := none)
        · unfold Body.Kernel.scope_backend.Storage.find_hinted
          apply QuietEval.bind (QuietEval.lift (v := tagSort1) rfl)
          apply QuietEval.bind (a := none)
          · rw [dite_eq_left rfl]
            unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
            apply QuietEval.bind (QuietEval.lift (v := none) (by
              unfold termsFrozen_bad_t1 termsFrozen_bad scopeFrozen emptyStorage emptyTermHints emptyInterner emptyHashMap
                std.collections.hash.map.HashMap.get
              simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty]))
            apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) rfl)
            unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
            apply QuietEval.bind (QuietEval.lift (v := none) (by
              have hne_tag : tagSort0 ≠ tagSort1 := by
                unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
              unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
              simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
                KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
                hne_tag, bind_ok]))
            split
            · exact QuietEval.lift rfl
            · rename_i hno; exact absurd rfl hno
          · exact quietEval_find_hinted_none termsFrozen_bad_t1.scope hashSort1 (.Sort 1#u32) false rfl
        · exact QuietEval.lift rfl
      · dsimp only
        let s_pushed : scope_backend.Storage := { termsFrozen_bad_t1.scope with packed := termsFrozen_bad_sc2.packed }
        apply QuietEval.bind (a := (some (some 1#u32), s_pushed))
        · unfold Body.Kernel.scope_backend.Storage.try_push_inline
          dsimp only
          apply QuietEval.bind (QuietEval.lift (v := Sum.inl (packedSort 1#u32)) (by
            simp [packedSort, core.convert.num.FromU8Bool.from, lift, bind_ok]))
          exact QuietEval.lift (by
            dsimp only; rw [hplen, bind_ok, next_index_1, bind_ok]
            have hpush : termsFrozen_bad_t1.scope.packed.push (packedSort 1#u32) = Result.ok s_pushed.packed := by
              unfold verified_arena.Arena.push s_pushed termsFrozen_bad_sc2 termsFrozen_bad_t1 termsFrozen_bad scopeFrozen
              rw [vec_push_eq (h := by simp; scalar_tac), bind_ok]
              congr 2
            rw [hpush]; exact bind_ok _ _)
        · dsimp only
          apply QuietEval.bind (QuietEval.lift (v := Sum.inl (s_pushed, 1#u32)) rfl)
          dsimp only
          apply QuietEval.bind (QuietEval.lift (v := tagSort1) rfl)
          apply QuietEval.bind (a := termsFrozen_bad_sc2.hints)
          · unfold Body.Kernel.scope_backend.TermHints.insert
            apply QuietEval.bind (QuietEval.lift (v := 0#u32) (by
              have hnotlt : ¬ (1#u32 < 0#u32) := by scalar_tac
              change (if 1#u32 < s_pushed.hints.min_id then Result.ok 1#u32 else Result.ok s_pushed.hints.min_id) = Result.ok 0#u32
              rw [show s_pushed.hints.min_id = 0#u32 from rfl, ite_eq_right hnotlt]))
            apply QuietEval.bind (a := none)
            · unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
              apply QuietEval.bind (QuietEval.lift (v := none) (by
                unfold s_pushed termsFrozen_bad_t1 termsFrozen_bad scopeFrozen emptyStorage emptyTermHints emptyInterner emptyHashMap
                  std.collections.hash.map.HashMap.get
                simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty]))
              apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) rfl)
              unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
              apply QuietEval.bind (QuietEval.lift (v := none) (by
                have hne_tag : tagSort0 ≠ tagSort1 := by
                  unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
                unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
                simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty,
                  KernelModel.FiniteMap.erase, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
                  hne_tag, bind_ok]))
              split
              · exact QuietEval.lift rfl
              · rename_i hno; exact absurd rfl hno
            · dsimp only
              apply QuietEval.bind (a := termsFrozen_bad_sc2.hints.heads)
              · unfold Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Generated.Bodies.L000_9
                rw [dite_eq_right (by decide)]
                apply QuietEval.bind (QuietEval.lift (v := true) (by
                  unfold s_pushed termsFrozen_bad_t1 termsFrozen_bad scopeFrozen emptyStorage emptyTermHints emptyInterner emptyHashMap
                    std.collections.hash.map.HashMap.is_empty
                  simp [KernelModel.FiniteMap.empty]))
                rw [dite_eq_left rfl, dite_eq_right (by change ¬ (0#usize > 0#usize); scalar_tac)]
                apply QuietEval.bind (a := (s_pushed.hints.heads.base, fun b => b))
                · unfold Body.Kernel.verified_exclusive.arc_exclusive_mut.i1054060982.LeapRefinement.Host.Generated.Bodies.L000_9
                  apply QuietEval.bind (QuietEval.read_exclusive .hintMap s_pushed.hints.heads.base)
                  exact QuietEval.lift (by unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0; simp [bind_ok])
                · apply QuietEval.bind (a := pairMap tagSort0 0#u32 tagSort1 1#u32)
                  · unfold Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Generated.Bodies.L000_9
                    apply QuietEval.bind (QuietEval.lift (v := Sum.inr (pairMap tagSort0 0#u32 tagSort1 1#u32)) (by
                      have hne_tag : tagSort0 ≠ tagSort1 := by
                        unfold tagSort0 tagSort1 hashSort0 hashSort1; decide
                      unfold s_pushed termsFrozen_bad_t1 termsFrozen_bad scopeFrozen singletonMap pairMap
                        singletonHashMap pairHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.insert
                        core.option.Option.is_none
                      simp only [Option.isNone, ↓reduceIte, KernelModel.FiniteMap.search, KernelModel.FiniteMap.put,
                        KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase, List.filter_nil,
                        core.cmp.EqU32, core.cmp.impls.PartialEqU32.eq, hne_tag, decide_false,
                        Bool.false_eq_true, bind_ok]
                      rw [withContents_eq _ _ (by
                        simp only [List.length_cons]
                        have hle := List.length_filter_le (fun p : U32 × U32 => decide (p.1 ≠ tagSort1))
                          (List.cons (tagSort0, 0#u32) List.nil)
                        simp only [List.length_singleton] at hle; scalar_tac)]
                      simp only [bind_ok]; rfl))
                    exact QuietEval.lift rfl
                  · exact QuietEval.lift rfl
              · exact QuietEval.lift rfl
          · exact QuietEval.lift rfl
  · exact QuietEval.lift (by simp [core.option.Option.expect])

theorem quietEval_error_import_bad {p : Nat} {tls : ThreadLocal p} :
    let exc := error.KernelException.DeclTypeMismatch (declDef 0#u32) 1#u32
    let diag : error.Diagnostic := {
      exception := exc,
      presentation := .Text "value does not have the declared type",
      contexts := alloc.vec.Vec.from ["D"] (by scalar_tac),
      storage := some {
        terms := { terms2 with scope := scope2 },
        names := emptyHashMap U32 (alloc.sync.Arc Str),
        exception := exc,
        legacy_nodes := emptyHashMap U32 expr_ast.Node,
        provisional_constants := alloc.vec.Vec.new declaration.Signature },
      provisional_constants := alloc.vec.Vec.new declaration.Signature }
    ∃ (diag' : error.Diagnostic) (t' : term.Terms),
      QuietEval tls (Body.Kernel.error.ErrorDiagnostic.import (error_ast.Error.Invalid diag) termsFrozen_bad)
        (error_ast.Error.Invalid diag', t') := by
  intro exc diag
  have hcl_exc : error.KernelException.Insts.CoreCloneClone.clone exc = Result.ok exc := by
    have hcl_u32 : alloc.vec.CloneVec.clone core.clone.CloneU32 (alloc.vec.Vec.new U32) =
        Result.ok (alloc.vec.Vec.new U32) := by
      unfold alloc.vec.CloneVec.clone
      obtain ⟨s', hs', heq⟩ := wp_spec_ok (Slice.clone_spec (clone := core.clone.CloneU32.clone)
        (s := (alloc.vec.Vec.new U32).slice) (fun _ _ => rfl))
      subst heq; simp only [hs', Bind.bind, bind_ok]
    unfold exc declDef error.KernelException.Insts.CoreCloneClone.clone
      declaration.Declaration.Insts.CoreCloneClone.clone
      declaration.Signature.Insts.CoreCloneClone.clone
      env.Hints.Insts.CoreCloneClone.clone
      declaration.Safety.Insts.CoreCloneClone.clone
    simp [hcl_u32, core.clone.CloneU32, lift, bind_ok]
  have hcl_prov : alloc.vec.CloneVec.clone declaration.Signature.Insts.CoreCloneClone
      (alloc.vec.Vec.new declaration.Signature) = Result.ok (alloc.vec.Vec.new declaration.Signature) := by
    unfold alloc.vec.CloneVec.clone
    obtain ⟨s', hs', heq⟩ := wp_spec_ok (Slice.clone_spec (clone := declaration.Signature.Insts.CoreCloneClone.clone)
      (s := (alloc.vec.Vec.new declaration.Signature).slice)
      (fun _ hx => by have h0 : (alloc.vec.Vec.new declaration.Signature).slice.val = [] := vec_new_val _; rw [h0] at hx; cases hx))
    subst heq; simp only [hs', Bind.bind, bind_ok]
  let srcT : term.Terms := { terms2 with scope := scope2 }
  let imp0 : error.Importer := { source := srcT, target := termsFrozen_bad, exprs := emptyHashMap U32 U32, levels := emptyHashMap U32 U32 }
  have hunpack0 : QuietEval tls (Body.Kernel.scope_backend.Storage.unpack srcT.scope 0#u32) (.Sort 0#u32) :=
    quietEval_storage_unpack_sort_of_index srcT.scope 0#u32 0#u32 0#usize (cast_u32_to_usize_eq rfl) (by
      unfold Body.Kernel.scope_backend.Storage.packed_uncached
        Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
      apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort 0#u32))
      · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
          unfold srcT scope2 scope1 emptyStorage emptyArena emptyBase verified_arena.Arena.base_len storage.Base.impl.len
          simp [alloc.sync.Arc.deref, lift]))
        rw [dite_eq_right (show ¬ (0#usize < 0#usize) by decide)]
        apply QuietEval.bind (quietEval_arena_index_packed_tail_L000_9 srcT.scope.packed 0#usize 0#usize (packedSort 0#u32)
          (by unfold srcT scope2 scope1 emptyStorage emptyArena emptyBase core.slice.Slice.get
                core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp [alloc.vec.Vec.deref])
          (by unfold srcT scope2 scope1 emptyStorage emptyArena emptyBase; exact usize_wrapping_sub_self 0#usize)
          (by unfold srcT scope2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref]))
  have hunpack1 : QuietEval tls (Body.Kernel.scope_backend.Storage.unpack srcT.scope 1#u32) (.Sort 1#u32) :=
    quietEval_storage_unpack_sort_of_index srcT.scope 1#u32 1#u32 1#usize (cast_u32_to_usize_eq rfl) (by
      unfold Body.Kernel.scope_backend.Storage.packed_uncached
        Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
      apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort 1#u32))
      · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by
          unfold srcT scope2 scope1 emptyStorage emptyArena emptyBase verified_arena.Arena.base_len storage.Base.impl.len
          simp [alloc.sync.Arc.deref, lift]))
        rw [dite_eq_right (show ¬ (1#usize < 0#usize) by decide)]
        apply QuietEval.bind (quietEval_arena_index_packed_tail_L000_9 srcT.scope.packed 1#usize 1#usize (packedSort 1#u32)
          (by unfold srcT scope2 scope1 emptyStorage emptyArena emptyBase core.slice.Slice.get
                core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp [alloc.vec.Vec.deref])
          (by unfold srcT scope2 scope1 emptyStorage emptyArena emptyBase
              apply uscalar_eq_of_val; change (1#usize.bv - 0#usize.bv).toNat = 1; simp)
          (by unfold srcT scope2 core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp [alloc.vec.Vec.deref]))
        exact QuietEval.lift rfl
      · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref]))
  have hsrcL0 : QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 srcT.u.levels 0#usize)
      .Zero :=
    quietEval_arena_index_univ_tail_L000_5 srcT.u.levels 0#usize 0#usize .Zero
      (by unfold srcT terms2 universes2 univArena2 emptyBase core.slice.Slice.get
            core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])
      (by unfold srcT terms2 universes2 univArena2 emptyBase; exact usize_wrapping_sub_self 0#usize)
      (by unfold srcT terms2 universes2 univArena2 core.slice.Slice.get
            core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])
  have hsrcL1 : QuietEval tls
      (Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Generated.Bodies.L000_5 srcT.u.levels 1#usize)
      (.Succ 0#u32) :=
    quietEval_arena_index_univ_tail_L000_5 srcT.u.levels 1#usize 1#usize (.Succ 0#u32)
      (by unfold srcT terms2 universes2 univArena2 emptyBase core.slice.Slice.get
            core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])
      (by unfold srcT terms2 universes2 univArena2 emptyBase
          apply uscalar_eq_of_val; change (1#usize.bv - 0#usize.bv).toNat = 1; simp)
      (by unfold srcT terms2 universes2 univArena2 core.slice.Slice.get
            core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [alloc.vec.Vec.deref])
  have htgtL0 : QuietEval tls (Body.Kernel.term.Universes.level termsFrozen_bad.u .Zero) (0#u32, termsFrozen_bad.u) := by
    unfold Body.Kernel.term.Universes.level Body.Kernel.verified_level_store.intern
    dsimp only
    apply QuietEval.bind (a := (some 0#u32, termsFrozen_bad.u.levels, termsFrozen_bad.u.map))
    · apply QuietEval.bind (QuietEval.lift (v := 1#usize) (arena_len_empty_tail _ (vec_new_val _)))
      apply QuietEval.bind (QuietEval.lift (v := true) (by unfold verified_level_store.fits; simp [bind_ok]))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := some 0#u32)
      · unfold Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := none) (by
          unfold termsFrozen_bad initUnivInterner emptyHashMap std.collections.hash.map.HashMap.get
          simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty]))
        apply QuietEval.bind (QuietEval.lift (v := singletonMap level_ast.Univ.Zero 0#u32) rfl)
        unfold Body.Kernel.storage.Map.get.i3831598900.LeapRefinement.Host.Generated.Bodies.L000_10
        apply QuietEval.bind (QuietEval.lift (v := some 0#u32) (by
          unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
            KernelModel.FiniteMap.search
          simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
            List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
          have heq : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero .Zero = Result.ok true := by
            unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
          simp only [level_ast.Univ.Insts.CoreCmpEq, heq, bind_ok, ↓reduceIte]; rfl))
        split
        · exact QuietEval.lift rfl
        · rename_i hno; exact absurd rfl hno
      · apply QuietEval.bind (a := Sum.inr (some 0#u32, termsFrozen_bad.u.levels, termsFrozen_bad.u.map))
        · apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
          apply QuietEval.bind (a := some level_ast.Univ.Zero)
          · unfold Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Generated.Bodies.L000_10
            apply QuietEval.bind (QuietEval.lift rfl)
            unfold Body.Kernel.storage.Base.get_with_tail.i1676629678.LeapRefinement.Host.Generated.Bodies.L000_10
            apply QuietEval.bind (QuietEval.lift (v := some level_ast.Univ.Zero) (by
              unfold termsFrozen_bad core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp [alloc.sync.Arc.deref, alloc.vec.Vec.deref]))
            exact QuietEval.lift rfl
          · exact QuietEval.lift (by
              have heq : level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq level_ast.Univ.Zero .Zero = Result.ok true := by
                unfold level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq; simp [level_ast.Univ.read_discriminant]
              simp [verified_level_store.same, bind_ok])
        · exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])
  have htgtN0 : QuietEval tls (Body.Kernel.term.Terms.node termsFrozen_bad (.Sort 0#u32)) (0#u32, termsFrozen_bad) := by
    have hulen : verified_arena.Arena.len termsFrozen_bad.u.levels = Result.ok 1#usize :=
      arena_len_empty_tail _ (vec_new_val _)
    have hplen : verified_arena.Arena.len termsFrozen_bad.scope.packed = Result.ok 1#usize :=
      arena_len_empty_tail _ (vec_new_val _)
    unfold Body.Kernel.term.Terms.node Body.Kernel.scope_backend.Storage.construct
    apply QuietEval.bind (a := (some 0#u32, termsFrozen_bad.scope))
    · apply QuietEval.bind (QuietEval.lift hulen)
      apply QuietEval.bind (QuietEval.lift (v := true) (by
        unfold verified_leaf_scope.levels_before
        simp only [lift, cast_u32_to_usize_eq (a := 0#u32) (b := 0#usize) rfl, bind_ok]
        have hlt : 0#usize < 1#usize := by scalar_tac
        rw [decide_eq_true hlt]))
      rw [dite_eq_left rfl]
      apply QuietEval.bind (a := false)
      · unfold Body.Kernel.verified_leaf_scope.parameters
        apply QuietEval.bind (QuietEval.lift (v := (Aeneas.Std.Array.empty U32).to_slice) rfl)
        apply QuietEval.bind (a := true)
        · unfold Body.Kernel.verified_level_scope.allowed
          apply QuietEval.ofMutual; dsimp only
          apply MQuietEval.bind (MQuietEval.lift (v := 0#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
          apply MQuietEval.bind (a := some .Zero)
          · apply MQuietEval.ofBody
            exact quietEval_arena_try_get_base_univ termsFrozen_bad.u.levels 0#usize .Zero
              (by unfold termsFrozen_bad core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
                  simp [alloc.vec.Vec.deref])
          · apply MQuietEval.bind (MQuietEval.lift (v := Sum.inr true) rfl)
            exact MQuietEval.lift rfl
        exact QuietEval.lift rfl
      · unfold Body.Kernel.scope_backend.Storage.node
        apply QuietEval.bind (QuietEval.lift hplen)
        apply QuietEval.bind (QuietEval.lift (v := true) (by unfold verified_node_eq.children_before; simp [bind_ok]))
        rw [dite_eq_left rfl]
        apply QuietEval.bind (QuietEval.lift (v := hashSort0) fingerprint_sort0)
        apply QuietEval.bind (a := Sum.inr (some 0#u32, termsFrozen_bad.scope))
        · rw [dite_eq_left rfl]
          apply QuietEval.bind (QuietEval.lift (v := true) (by
            unfold termsFrozen_bad scopeFrozen emptyStorage; simp))
          apply QuietEval.bind (a := some 0#u32)
          · unfold Body.Kernel.scope_backend.Storage.find_hinted
            apply QuietEval.bind (QuietEval.lift (v := tagSort0) rfl)
            apply QuietEval.bind (a := some 0#u32)
            · rw [dite_eq_left rfl]
              unfold Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Generated.Bodies.L000_9
              apply QuietEval.bind (QuietEval.lift (v := none) (by
                unfold termsFrozen_bad scopeFrozen emptyStorage emptyTermHints emptyInterner emptyHashMap
                  std.collections.hash.map.HashMap.get
                simp [KernelModel.FiniteMap.search, KernelModel.FiniteMap.empty]))
              apply QuietEval.bind (QuietEval.lift (v := singletonMap tagSort0 0#u32) rfl)
              unfold Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Generated.Bodies.L000_9
              apply QuietEval.bind (QuietEval.lift (v := some 0#u32) (by
                unfold singletonMap singletonHashMap putHashMap emptyHashMap std.collections.hash.map.HashMap.get
                  KernelModel.FiniteMap.search
                simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.erase,
                  List.filter_nil, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow', bind_ok]
                have heq : core.cmp.impls.PartialEqU32.eq tagSort0 tagSort0 = true := by decide
                simp))
              split
              · exact QuietEval.lift rfl
              · rename_i hno; exact absurd rfl hno
            · unfold Body.Kernel.scope_backend.Storage.find_hinted_loop0
              apply QuietEval.ofMutual; dsimp only
              apply MQuietEval.bind (a := true)
              · apply MQuietEval.ofBody
                unfold Body.Kernel.scope_backend.Storage.matches_hint
                apply QuietEval.bind (QuietEval.lift (v := 0#usize) (by simp only [lift]; exact congrArg Result.ok (cast_u32_to_usize_eq rfl)))
                apply QuietEval.bind (a := some (packedSort 0#u32))
                · unfold Body.Kernel.scope_backend.Storage.try_packed_uncached
                  apply QuietEval.bind (QuietEval.lift hplen)
                  rw [dite_eq_right (show ¬ (0#usize ≥ 1#usize) by decide)]
                  apply QuietEval.bind (a := storage.producer.EntryRef.Borrowed (packedSort 0#u32))
                  · unfold Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Generated.Bodies.L000_8
                    apply QuietEval.bind (QuietEval.lift (v := 1#usize) (by
                      unfold termsFrozen_bad scopeFrozen verified_arena.Arena.base_len storage.Base.impl.len
                      simp [alloc.sync.Arc.deref, lift]))
                    rw [dite_eq_left (show 0#usize < 1#usize by decide)]
                    apply QuietEval.bind (QuietEval.lift (v := termsFrozen_bad.scope.packed.base) (by
                      unfold verified_arena.Arena.impl.base; simp [alloc.sync.Arc.deref]))
                    unfold Body.Kernel.storage.producer.Base.get_uncached.i3510394583.LeapRefinement.Host.Generated.Bodies.L000_8
                    apply QuietEval.bind (QuietEval.lift (v := some (packedSort 0#u32)) (by
                      simp [termsFrozen_bad, scopeFrozen, alloc.vec.Vec.deref,
                        core.slice.Slice.get, core.slice.index.Usize.get]))
                    exact QuietEval.lift rfl
                  · exact QuietEval.lift (by simp [storage.producer.EntryRef.as_ref])
                · apply QuietEval.bind (a := true)
                  · unfold Body.Kernel.scope_backend.Storage.same_packed
                    apply QuietEval.bind (QuietEval.lift (v := Sum.inr true) rfl)
                    exact QuietEval.lift rfl
                  · exact QuietEval.lift rfl
              · rw [dite_eq_left rfl]; exact MQuietEval.lift rfl
          · exact QuietEval.lift rfl
        · exact QuietEval.lift rfl
    · exact QuietEval.lift (by simp [core.option.Option.expect])
  let imp1 : error.Importer := {
    source := srcT, target := termsFrozen_bad,
    exprs := singletonHashMap 0#u32 0#u32, levels := singletonHashMap 0#u32 0#u32 }
  have himp_e0 : QuietEval tls (Body.Kernel.error.Importer.expr imp0 0#u32) (0#u32, imp1) :=
    quietEval_importer_expr_0 imp0 { imp0 with levels := singletonHashMap 0#u32 0#u32 } termsFrozen_bad
      rfl hunpack0 (quietEval_importer_level_0 imp0 termsFrozen_bad.u rfl hsrcL0 htgtL0) htgtN0 rfl
  have himp_e0_hit : QuietEval tls (Body.Kernel.error.Importer.expr imp1 0#u32) (0#u32, imp1) :=
    quietEval_importer_expr_0_hit imp1 rfl
  let u1 := termsFrozen_bad_u1
  have htgtL1 : QuietEval tls (Body.Kernel.term.Universes.level termsFrozen_bad.u (.Succ 0#u32)) (1#u32, u1) :=
    quietEval_termsFrozen_bad_level1
  let t1 := termsFrozen_bad_t1
  let sc2 := termsFrozen_bad_sc2
  have htgtN1 : QuietEval tls (Body.Kernel.term.Terms.node t1 (.Sort 1#u32)) (1#u32, { t1 with scope := sc2 }) :=
    quietEval_termsFrozen_bad_node1
  let imp2 : error.Importer := { imp1 with target := { t1 with scope := sc2 }, levels := pairHashMap 0#u32 0#u32 1#u32 1#u32, exprs := pairHashMap 0#u32 0#u32 1#u32 1#u32 }
  have himp_e1 : QuietEval tls (Body.Kernel.error.Importer.expr imp1 1#u32) (1#u32, imp2) :=
    quietEval_importer_expr_1 imp1 { imp1 with target := t1, levels := pairHashMap 0#u32 0#u32 1#u32 1#u32 }
      { t1 with scope := sc2 } rfl hunpack1
      (quietEval_importer_level_1 imp1 u1 rfl hsrcL1 htgtL1) htgtN1 rfl
  refine ⟨diag, { t1 with scope := sc2 }, ?_⟩
  unfold Body.Kernel.error.ErrorDiagnostic.import
  apply QuietEval.bind (QuietEval.lift (v := (diag, error_ast.Error.Invalid)) (by
    unfold error.ErrorDiagnostic.diagnostic_mut; rfl))
  apply QuietEval.bind (a := (termsFrozen_bad, initTerms))
  · apply QuietEval.bind (by have htn := quietEval_terms_new (tls := tls); unfold Body.Kernel.term.Terms.new at htn; exact htn)
    exact QuietEval.lift rfl
  · apply QuietEval.bind (QuietEval.lift (hashMap_default_ok U32 U32))
    apply QuietEval.bind (QuietEval.lift (hashMap_default_ok U32 U32))
    apply QuietEval.bind (QuietEval.lift hcl_exc)
    apply QuietEval.bind (QuietEval.lift hcl_exc)
    apply QuietEval.bind (a := (exc, imp2))
    · unfold Body.Kernel.error.KernelException.import_exprs exc declDef
      apply QuietEval.bind himp_e0
      apply QuietEval.bind himp_e0_hit
      apply QuietEval.bind himp_e1
      exact QuietEval.lift rfl
    · apply QuietEval.bind (QuietEval.lift hcl_prov)
      apply QuietEval.bind (a := (alloc.vec.Vec.new declaration.Signature, imp2))
      · unfold Body.Kernel.error.ErrorDiagnostic.import_loop
        apply QuietEval.ofMutual; dsimp only
        rw [dite_eq_right (by simp [alloc.vec.Vec.len])]
        exact MQuietEval.lift rfl
      · exact QuietEval.lift rfl

/-! ### `CursorEval` combinators, worker `serve_loop`, and caller `flush` cursor evaluation -/

private theorem quietCursorOK_append {p : Nat} {tls : ThreadLocal p}
    {q₁ q₂ : Cursor Generated.signature}
    (h₁ : QuietCursorOK tls q₁) (h₂ : QuietCursorOK tls q₂) :
    QuietCursorOK tls (q₁ ++ q₂) := by
  intro r hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact h₁ r h1
  · exact h₂ r h2

/-- Explicit-cursor evaluation: `b` consumes exactly `q` from any `q ++ rest` and returns `a`. -/
def CursorEval {α : Type} (b : Body Generated.signature α) (q : Cursor Generated.signature) (a : α) : Prop :=
  ∀ rest, b.eval b.entry (q ++ rest) = Result.ok (a, rest)

private theorem CursorEval.lift {α : Type} {r : Result α} {v : α} (h : r = Result.ok v) :
    CursorEval (Body.lift r) List.nil v := by
  intro rest
  rw [List.nil_append, Body.lift_eval]
  simp [liftCore, h, bind_ok]

private theorem CursorEval.read {k : Generated.Site} (arg : Generated.Arg k) (v : Generated.Reply k) :
    CursorEval (Body.read (σ := Generated.signature) k arg) (List.cons ⟨k, arg, v, 0⟩ List.nil) v := by
  intro rest
  have := congrFun (Body.read_eval (σ := Generated.signature) k arg)
    (List.cons ⟨k, arg, v, 0⟩ List.nil ++ rest)
  rw [this]; simp [takeReply]

private theorem CursorEval.bind {α β : Type} {b₁ : Body Generated.signature α}
    {b₂ : α → Body Generated.signature β} {q₁ q₂ : Cursor Generated.signature} {a : α} {c : β}
    (h₁ : CursorEval b₁ q₁ a) (h₂ : CursorEval (b₂ a) q₂ c) :
    CursorEval (b₁.bind b₂) (q₁ ++ q₂) c := by
  intro rest
  rw [List.append_assoc, Body.bind_eval_ok_iff, bindCore, h₁ (q₂ ++ rest), bind_ok]
  exact h₂ rest

private theorem CursorEval.bind_lift {α β : Type} {r : Result α}
    {b₂ : α → Body Generated.signature β} {q : Cursor Generated.signature} {v : α} {c : β}
    (h₁ : r = Result.ok v) (h₂ : CursorEval (b₂ v) q c) :
    CursorEval ((Body.lift r).bind b₂) q c := by
  simpa only [List.nil_append] using CursorEval.bind (CursorEval.lift h₁) h₂

private theorem CursorEval.bind_read {k : Generated.Site} {β : Type}
    (arg : Generated.Arg k) (v : Generated.Reply k)
    {b₂ : Generated.Reply k → Body Generated.signature β} {q : Cursor Generated.signature} {c : β}
    (h₂ : CursorEval (b₂ v) q c) :
    CursorEval ((Body.read (σ := Generated.signature) k arg).bind b₂) (⟨k, arg, v, 0⟩ :: q) c := by
  simpa only [List.cons_append, List.nil_append] using CursorEval.bind (CursorEval.read (k := k) arg v) h₂

private theorem CursorEval.of_eval_nil {α : Type} {b : Body Generated.signature α}
    {q : Cursor Generated.signature} {a : α} (h : b.eval b.entry q = Result.ok (a, List.nil)) :
    CursorEval b q a := by
  intro rest
  have hfin := Body.finished_of_eval h
  have hfe := Body.finished_eval hfin rest
  rwa [Leap.EndStatement.cursorEvents_replies] at hfe

private theorem QuietEval.toCursorEval {p : Nat} {tls : ThreadLocal p}
    {α : Type} {b : Body Generated.signature α} {a : α} (hq : QuietEval tls b a) :
    ∃ q, QuietCursorOK tls q ∧ CursorEval b q a := by
  obtain ⟨q, hok, hev⟩ := hq List.nil
  rw [List.append_nil] at hev
  exact ⟨q, hok, CursorEval.of_eval_nil hev⟩

/-- Explicit-cursor evaluation for `MBody` inside `Body.mutual`. -/
def MCursorEval {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i))
    {α : Type} (m : MBody Generated.signature I In Out α) (q : Cursor Generated.signature) (a : α) : Prop :=
  ∀ rest,
    m.evalWith (fun j x => (Body.mutual bodies j x).eval (Body.mutual bodies j x).entry) m.entry (q ++ rest) =
      Result.ok (a, rest)

private theorem CursorEval.ofMutual {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)} {i₀ : I} {x₀ : In i₀}
    {q : Cursor Generated.signature} {a : Out i₀}
    (hm : MCursorEval bodies (bodies i₀ x₀) q a) :
    CursorEval (Body.mutual bodies i₀ x₀) q a := by
  intro rest
  exact evalWith_to_mutual bodies (hm rest)

private theorem MCursorEval.ofBody {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α : Type} {b : Body Generated.signature α} {q : Cursor Generated.signature} {a : α}
    (hb : CursorEval b q a) :
    MCursorEval bodies (MBody.ofBody b) q a := by
  intro rest
  exact (congrFun (mbody_evalWith_ofBody _ b) (q ++ rest)).trans (hb rest)

private theorem MCursorEval.lift {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α : Type} {r : Result α} {v : α} (h : r = Result.ok v) :
    MCursorEval bodies (MBody.lift r) List.nil v :=
  MCursorEval.ofBody (CursorEval.lift h)

private theorem MCursorEval.call {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {j : I} {x : In j} {q : Cursor Generated.signature} {a : Out j}
    (hc : CursorEval (Body.mutual bodies j x) q a) :
    MCursorEval bodies (MBody.call j x) q a := by
  intro rest
  have he := hc rest
  have h1 : (MBody.call j x).stepWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry) none (q ++ rest) =
      Result.ok (.inr (some a), rest) := by
    unfold MBody.stepWith MBody.call
    simp only [bindCore, he, bind_ok, pureCore]; rfl
  have h2 : (MBody.call j x).stepWith (fun j a => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry) (some a) rest =
      Result.ok (.inl a, rest) := by
    unfold MBody.stepWith MBody.call; rfl
  exact (repeatCore_more h1).trans (repeatCore_done h2)

private theorem MCursorEval.bind {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α β : Type} {b : MBody Generated.signature I In Out α} {g : α → MBody Generated.signature I In Out β}
    {q₁ q₂ : Cursor Generated.signature} {a : α} {v : β}
    (hb : MCursorEval bodies b q₁ a) (hg : MCursorEval bodies (g a) q₂ v) :
    MCursorEval bodies (b.bind g) (q₁ ++ q₂) v := by
  intro rest
  rw [List.append_assoc]
  exact mbody_bind_evalWith_ok _ b g (hb (q₂ ++ rest)) (hg rest)

private theorem MCursorEval.bind_lift {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α β : Type} {r : Result α} {g : α → MBody Generated.signature I In Out β}
    {q : Cursor Generated.signature} {v : α} {c : β}
    (h₁ : r = Result.ok v) (h₂ : MCursorEval bodies (g v) q c) :
    MCursorEval bodies ((MBody.lift r).bind g) q c := by
  simpa only [List.nil_append] using MCursorEval.bind (MCursorEval.lift h₁) h₂

private theorem MCursorEval.bind_read {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {k : Generated.Site} {β : Type} (arg : Generated.Arg k) (v : Generated.Reply k)
    {g : Generated.Reply k → MBody Generated.signature I In Out β}
    {q : Cursor Generated.signature} {c : β}
    (h₂ : MCursorEval bodies (g v) q c) :
    MCursorEval bodies ((MBody.ofBody (Body.read (σ := Generated.signature) k arg)).bind g) (⟨k, arg, v, 0⟩ :: q) c := by
  simpa only [List.cons_append, List.nil_append] using
    MCursorEval.bind (MCursorEval.ofBody (CursorEval.read (k := k) arg v)) h₂

/-! #### Small pure helpers for `flush` and `serve_loop` -/

private theorem CursorEval.bind_nil {α β : Type} {b : Body Generated.signature α}
    {k : α → Body Generated.signature β} {q : Cursor Generated.signature} {a : α} {v : β}
    (hb : CursorEval b q a) (hk : CursorEval (k a) List.nil v) :
    CursorEval (b.bind k) q v := by
  simpa only [List.append_nil] using CursorEval.bind hb hk

private theorem MCursorEval.bind_nil {I : Type} {In Out : I → Type}
    {bodies : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {α β : Type} {b : MBody Generated.signature I In Out α}
    {k : α → MBody Generated.signature I In Out β}
    {q : Cursor Generated.signature} {a : α} {v : β}
    (hb : MCursorEval bodies b q a) (hk : MCursorEval bodies (k a) List.nil v) :
    MCursorEval bodies (b.bind k) q v := by
  simpa only [List.append_nil] using MCursorEval.bind hb hk

private theorem usize_shl_i32_eq (x r : Usize) (s : I32) (hs0 : 0 ≤ s.val)
    (hs32 : IScalar.toNat s < 32) (hr : x.val * 2 ^ IScalar.toNat s = r.val) (hr32 : r.val < 2 ^ 32) :
    (x <<< s) = Result.ok r := by
  change UScalar.shiftLeft_IScalar x s = Result.ok r
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  have hnb : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  rw [ite_eq_left hs0, ite_eq_left (by omega)]
  congr 1; apply UScalar.eq_of_val_eq
  change (x.bv <<< IScalar.toNat s).toNat = r.val
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.val * 2 ^ IScalar.toNat s) % 2 ^ UScalarTy.Usize.numBits = r.val
  rw [hr]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) hnb
  exact Nat.mod_eq_of_lt (by omega)

private theorem parse_store_base_bytes_ok : parse.STORE_BASE_BYTES = Result.ok 4194304#usize := by
  unfold parse.STORE_BASE_BYTES
  exact usize_shl_i32_eq 4#usize 4194304#usize 20#i32 (by scalar_tac) (by simp) (by simp) (by simp)

private theorem parse_store_bytes_ok : parse.STORE_BYTES = Result.ok 226492416#usize := by
  unfold parse.STORE_BYTES
  exact usize_shl_i32_eq 216#usize 226492416#usize 20#i32 (by scalar_tac) (by simp) (by simp) (by simp)

private theorem parse_stack_bytes_ok : parse.STACK_BYTES = Result.ok 1073741824#usize := by
  unfold parse.STACK_BYTES
  exact usize_shl_i32_eq 1#usize 1073741824#usize 30#i32 (by scalar_tac) (by simp) (by simp) (by simp)

private theorem range_next_0_1 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := 0#usize, «end» := 1#usize } =
    Result.ok (some 0#usize, { start := 1#usize, «end» := 1#usize }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdUsize core.clone.CloneUsize
    liftFun2 core.cmp.impls.PartialOrdUsize.lt
  have hlt : 0#usize < 1#usize := by scalar_tac
  have hle : (0#usize).val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
    rw [UScalar.max_USize_eq]; scalar_tac
  simp only [dite_eq_left hle, bind_ok]
  congr 3

private theorem range_next_1_1 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := 1#usize, «end» := 1#usize } =
    Result.ok (none, { start := 1#usize, «end» := 1#usize }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize liftFun2 core.cmp.impls.PartialOrdUsize.lt
  have hlt : ¬ (1#usize).val < (1#usize).val := by omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem iterToList_unfold {T IntoIter : Type} (inst : core.iter.traits.iterator.Iterator IntoIter T)
    (it : IntoIter) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList inst it acc =
    (do let (opt, it') ← inst.next it
        match opt with
        | none => Result.ok acc.reverse
        | some item => alloc.vec.FromIteratorVec.iterToList inst it' (item :: acc)) := by
  conv_lhs => rw [alloc.vec.FromIteratorVec.iterToList]
  rfl

private theorem range_collect_0_1 :
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.iter.traits.collect.FromIteratorVec Usize)
      { start := 0#usize, «end» := 1#usize } =
    Result.ok (alloc.vec.Vec.from [0#usize] (by scalar_tac)) := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter core.iter.traits.collect.IntoIterator.Blanket
    core.iter.traits.collect.IntoIterator.Blanket.into_iter
  simp only [bind_ok]
  rw [iterToList_unfold]
  simp only [core.iter.traits.iterator.IteratorRange, range_next_0_1, uncurry, bind_ok]
  rw [iterToList_unfold]
  simp only [range_next_1_1, uncurry, bind_ok,
    List.reverse_cons, List.reverse_nil, List.nil_append]
  rw [dite_eq_left (by simp; scalar_tac)]

private theorem slice_all_true_1 :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
      parse.Input.settle_batch.closure.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool
      ⟨(alloc.vec.Vec.from [true] (by scalar_tac)).deref, 0⟩ () =
    Result.ok (true, ⟨(alloc.vec.Vec.from [true] (by scalar_tac)).deref, 1⟩) := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  rw [StdModel.all.eq_def]
  have hn0 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.from [true] (by scalar_tac)).deref, 0⟩ =
      Result.ok (some true, ⟨(alloc.vec.Vec.from [true] (by scalar_tac)).deref, 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref, Slice.getElem_Nat_eq]
  have hn1 : core.slice.iter.IteratorSliceIter.next ⟨(alloc.vec.Vec.from [true] (by scalar_tac)).deref, 1⟩ =
      Result.ok (none, ⟨(alloc.vec.Vec.from [true] (by scalar_tac)).deref, 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next; simp [alloc.vec.Vec.deref]
  simp only [core.iter.traits.iterator.IteratorSliceIter, hn0, uncurry, bind_ok]
  unfold parse.Input.settle_batch.closure.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool
    parse.Input.settle_batch.closure.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool.call_mut
  simp only [↓reduceIte, uncurry, bind_ok]
  rw [StdModel.all.eq_def]
  simp only [hn1, uncurry, bind_ok]

private theorem vec_from_elem_false_1 :
    alloc.vec.from_elem core.clone.CloneBool false 1#usize =
    Result.ok (alloc.vec.Vec.from [false] (by scalar_tac)) := by
  obtain ⟨v, hv, hval, _⟩ := wp_spec_ok (alloc.vec.from_elem_spec core.clone.CloneBool false 1#usize rfl)
  rw [hv]; congr 1; apply alloc.vec.Vec.ext; simpa using hval

private def witnessBudget : parse.CheckingBudget :=
  { base := 4194304#usize, max := 226492416#usize, bytes := 4194304#usize, small_streak := 0#u32, large_release := false }

private theorem checkingBudget_new_ok :
    parse.CheckingBudget.new 4194304#usize 226492416#usize = Result.ok witnessBudget := by
  unfold parse.CheckingBudget.new witnessBudget
  simp [core.cmp.impls.OrdUsize.max, lift, bind_ok]

private def witnessBuilder : std.thread.builder.Builder :=
  { threadName := some "check", stackSize := some 1073741824#usize }

private theorem terms_checkpoint_ok (t : term.Terms)
    (hpk : t.scope.packed.tail.val = []) (hex : t.scope.extra.tail.val = [])
    (hla : t.scope.level_args.tail.val = []) (hwm : t.scope.wide_masks.tail.val = [])
    (hna : t.scope.nats.tail.val = []) (hst : t.scope.strs.tail.val = [])
    (hul : t.u.levels.tail.val = []) :
    term.Terms.checkpoint t = Result.ok {
      storage := {
        packed := t.scope.packed.base.len,
        extra := t.scope.extra.base.len,
        level_args := t.scope.level_args.base.len,
        wide_masks := t.scope.wide_masks.base.len,
        nats := t.scope.nats.base.len,
        strs := t.scope.strs.base.len },
      levels := t.u.levels.base.len } := by
  unfold term.Terms.checkpoint scope_backend.Storage.checkpoint
  rw [arena_len_empty_tail _ hpk, bind_ok, arena_len_empty_tail _ hex, bind_ok,
    arena_len_empty_tail _ hla, bind_ok, arena_len_empty_tail _ hwm, bind_ok,
    arena_len_empty_tail _ hna, bind_ok, arena_len_empty_tail _ hst, bind_ok,
    bind_ok, arena_len_empty_tail _ hul, bind_ok]

/-! #### Worker `serve_loop` 1-iteration cursor evaluation (followed by channel disconnect exit) -/

private theorem serve_loop_cursorEval_one_task
    (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (taskTx taskTxClone : std.sync.mpsc.Sender parse.checkers.Task)
    (resTx : std.sync.mpsc.Sender
      (core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)))
    (work : parse.Work)
    (hshare : work.share = .Whole)
    (hbudget : work.budget = (4194304#usize, 226492416#usize))
    (hordLen : (alloc.sync.Arc.deref work.order).len = 1#usize)
    (cp : term.TermsCheckpoint)
    (hcp : term.Terms.checkpoint work.terms = Result.ok cp)
    (r1 : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic))
    (store1 : nbe.Store)
    (covered1 : alloc.vec.Vec (Usize × Usize))
    (prog1 : parse.Progress) :
    let ws : parse.WorkerState parse.Cursor := {
      terms := work.terms, store := work.store, ranges := { next := 0#usize, «end» := 1#usize },
      env := alloc.sync.Arc.deref work.env, jobs := (alloc.sync.Arc.deref work.jobs).deref,
      order := (alloc.sync.Arc.deref work.order).deref, base := cp }
    let prog0 : parse.Progress := { «at» := 0#usize, budget := witnessBudget }
    let workerRes := (r1, store1, prog1.budget.large_release, false, covered1)
    let idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread) :=
      ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩
    let idlePushed : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread) :=
      ⟨0, alloc.vec.Vec.from [taskTxClone] (by scalar_tac)⟩
    let q7 : Cursor Generated.signature :=
      [⟨.recv .task, taskRx, .Ok (parse.checkers.Task.Check work resTx), 0⟩,
        ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩,
        ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
        ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
        ⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
        ⟨.mutexUnlock .idle, idlePushed, (), 0⟩,
        ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ ]
    CursorEval (threadEntryCode (A := sessionABI) ((taskRx, taskTx), parse.checkers.Checkers.Process)).body
      (q7 ++ List.cons ⟨.recv .task, taskRx, .Err (), 0⟩ List.nil) () := by
  intro ws prog0 workerRes idleEmpty idlePushed q7
  unfold threadEntryCode
  dsimp only
  unfold Body.Kernel.parse.checkers.Checkers.start.closure.Insts.CoreOpsFunctionFnOnceTupleCheckersTuple.call_once
    Body.Kernel.parse.checkers.serve Body.Kernel.parse.checkers.serve_loop
  apply CursorEval.ofMutual; dsimp only
  have hpush_idle : alloc.vec.Vec.push (alloc.vec.Vec.new parse.checkers.Thread) taskTxClone =
      Result.ok (alloc.vec.Vec.from [taskTxClone] (by scalar_tac)) := by
    obtain ⟨v', hv', hval⟩ := wp_spec_ok (alloc.vec.Vec.push_spec (alloc.vec.Vec.new parse.checkers.Thread) taskTxClone
      (by simp; scalar_tac))
    rw [hv']; congr 1; apply alloc.vec.Vec.ext; simp [hval]
  let qDel : Cursor Generated.signature :=
    [⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩,
      ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
      ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
      ⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
      ⟨.mutexUnlock .idle, idlePushed, (), 0⟩,
      ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ ]
  have hq_split : q7 ++ List.cons ⟨.recv .task, taskRx, .Err (), 0⟩ List.nil =
      ⟨.recv .task, taskRx, .Ok (parse.checkers.Task.Check work resTx), 0⟩ ::
        (qDel ++ List.cons ⟨.recv .task, taskRx, .Err (), 0⟩ List.nil) := rfl
  rw [hq_split]
  apply MCursorEval.bind_read (k := .recv .task) taskRx (.Ok (parse.checkers.Task.Check work resTx))
  dsimp only
  apply MCursorEval.bind (a := Sum.inr (taskRx, parse.checkers.Checkers.Process, taskTx))
  · have hdel : CursorEval (Body.Kernel.parse.checkers.deliver (parse.checkers.Task.Check work resTx)
        parse.checkers.Checkers.Process taskTx) qDel true := by
      unfold Body.Kernel.parse.checkers.deliver
      have hqDel : qDel =
          (List.cons ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩ List.nil) ++
          ((List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩ List.nil) ++
           [⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
             ⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
             ⟨.mutexUnlock .idle, idlePushed, (), 0⟩,
             ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ ]) := rfl
      rw [hqDel]
      apply CursorEval.bind (a := (workerRes, true))
      · unfold Body.Kernel.parse.Work.run
        rw [hshare]; dsimp only
        apply CursorEval.bind_lift rfl
        apply CursorEval.bind_lift rfl
        apply CursorEval.bind_lift rfl
        apply CursorEval.bind_lift rfl
        unfold Body.Kernel.parse.worker_entry.i463611463.LeapRefinement.Host.Generated.Bodies.L038_0
        rw [hordLen, hbudget]
        apply CursorEval.bind_lift hcp
        apply CursorEval.bind_lift checkingBudget_new_ok
        apply CursorEval.bind_read (k := .catchWorker_parse_worker_entry_0) (ws, prog0, ()) (.Ok (r1, store1, covered1), prog1)
        exact CursorEval.lift rfl
      · apply CursorEval.bind (a := { idle := idleEmpty, «name» := none })
        · unfold Body.Kernel.parse.checkers.Checkers.pool Body.Kernel.parse.checkers.CHECKERS
            Body.Kernel.parse.checkers.Pool.new
          apply CursorEval.bind_read (k := .mutexNew .idle) (alloc.vec.Vec.new parse.checkers.Thread) idleEmpty
          exact CursorEval.lift rfl
        · unfold Body.Kernel.parse.checkers.send.i462282238.LeapRefinement.Host.Generated.Bodies.L039_0
          rw [dite_eq_left rfl]
          have h4 : ([⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
                       ⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
                       ⟨.mutexUnlock .idle, idlePushed, (), 0⟩,
                       ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ ] : Cursor Generated.signature) =
              [⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
                ⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
                ⟨.mutexUnlock .idle, idlePushed, (), 0⟩ ] ++
              (List.cons ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ List.nil) := rfl
          rw [h4]
          apply CursorEval.bind (a := ())
          · unfold Body.Kernel.parse.checkers.Pool.impl.idle
            apply CursorEval.bind_read (k := .mutexLock .idle) idleEmpty (.Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩)
            apply CursorEval.bind_lift (v := ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩) (by
              unfold core.result.Result.unwrap_or_else; rfl)
            apply CursorEval.bind_lift (v := (alloc.vec.Vec.new parse.checkers.Thread, fun v => ({ cell := 0, val := v } : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread)))) (by unfold std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut; rfl)
            have h2 : ([⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
                         ⟨.mutexUnlock .idle, idlePushed, (), 0⟩ ] : Cursor Generated.signature) =
                (List.cons ⟨.senderClone .task, taskTx, taskTxClone, 0⟩ List.nil) ++
                (List.cons ⟨.mutexUnlock .idle, idlePushed, (), 0⟩ List.nil) := rfl
            rw [h2]
            apply CursorEval.bind (a := taskTxClone)
            · unfold Body.Kernel.parse.checkers.Thread.Insts.CoreCloneClone.clone
              apply CursorEval.bind_read (k := .senderClone .task) taskTx taskTxClone
              exact CursorEval.lift rfl
            · apply CursorEval.bind_lift hpush_idle
              exact CursorEval.read (k := .mutexUnlock .idle) idlePushed ()
          · apply CursorEval.bind_read (k := .send .result) (resTx, workerRes) (.Ok ())
            exact CursorEval.lift rfl
    apply MCursorEval.bind_nil (MCursorEval.ofBody hdel)
    exact MCursorEval.lift (v := Sum.inr (taskRx, parse.checkers.Checkers.Process, taskTx)) rfl
  · dsimp only
    apply MCursorEval.call
    apply CursorEval.ofMutual; dsimp only
    apply MCursorEval.bind_read (k := .recv .task) taskRx (.Err ())
    apply MCursorEval.bind_lift (v := Sum.inl ()) rfl
    exact MCursorEval.lift rfl

/-! #### Parametric caller `flush` cursor evaluation (shared between good and bad runs) -/

private def flushDispCursor
    (resTx : std.sync.mpsc.Sender WorkerValue)
    (resRx : std.sync.mpsc.Receiver WorkerValue)
    (taskTx : std.sync.mpsc.Sender parse.checkers.Task)
    (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (handleM : parse.checkers.Handle WorkerValue)
    (taskVal : parse.checkers.Task) (start : ThreadStart) (workerLaneId : Nat) :
    Cursor Generated.signature :=
  List.cons ⟨.channelNew .result, (), (resTx, resRx), 0⟩
  (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩
  (List.cons ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩
  (List.cons ⟨.mutexUnlock .idle, ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, (), 0⟩
  (List.cons ⟨.channelNew .task, (), (taskTx, taskRx), 0⟩
  (List.cons ⟨.send .task, (taskTx, taskVal), .Ok (), 0⟩
  (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩
  (List.cons ⟨.spawn, (witnessBuilder, start), .Ok ⟨workerLaneId⟩, 0⟩
  (List.cons ⟨.mutexNew .handle, resRx, handleM, 0⟩ List.nil))))))))

private theorem cursorEval_checkers_run_one
    (resTx : std.sync.mpsc.Sender WorkerValue)
    (resRx : std.sync.mpsc.Receiver WorkerValue)
    (taskTx : std.sync.mpsc.Sender parse.checkers.Task)
    (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (handleM : std.sync.poison.mutex.Mutex (std.sync.mpsc.Receiver WorkerValue))
    (work : parse.Work) (workerLaneId : Nat) :
    let qDisp : Cursor Generated.signature :=
      flushDispCursor resTx resRx taskTx taskRx idleEmpty handleM
        (parse.checkers.Task.Check work resTx) ((taskRx, taskTx), parse.checkers.Checkers.Process) workerLaneId
    CursorEval (Body.Kernel.parse.checkers.Checkers.run parse.checkers.Checkers.Process work)
      qDisp (.Ok handleM) := by
  intro qDisp
  have hpush_none : alloc.vec.Vec.pop alloc.alloc.Global (alloc.vec.Vec.new parse.checkers.Thread) =
      Result.ok (none, alloc.vec.Vec.new parse.checkers.Thread) := vec_pop_empty
  have hspawn_str : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str (toStr "check") =
      Result.ok "check" := by
    unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
      alloc.string.String.Insts.CoreConvertFromShared0Str.from
    exact stringOfStr_toStr "check" (by
      have hsz : "check".toByteArray.size = 5 := by decide
      scalar_tac)
  unfold Body.Kernel.parse.checkers.Checkers.run
  let qStart : Cursor Generated.signature :=
    [⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
      ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
      ⟨.mutexUnlock .idle, ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, (), 0⟩,
      ⟨.channelNew .task, (), (taskTx, taskRx), 0⟩,
      ⟨.send .task, (taskTx, parse.checkers.Task.Check work resTx), .Ok (), 0⟩,
      ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
      ⟨.spawn, (witnessBuilder, (taskRx, taskTx), parse.checkers.Checkers.Process), .Ok ⟨workerLaneId⟩, 0⟩ ]
  have hqD : qDisp =
      ⟨.channelNew .result, (), (resTx, resRx), 0⟩ ::
        (qStart ++ (List.cons ⟨.mutexNew .handle, resRx, handleM, 0⟩ List.nil)) := rfl
  rw [hqD]
  apply CursorEval.bind_read (k := .channelNew .result) () (resTx, resRx)
  apply CursorEval.bind (a := .Ok ())
  · unfold Body.Kernel.parse.checkers.Checkers.start
    have hqS : qStart =
        [⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
          ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
          ⟨.mutexUnlock .idle, ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, (), 0⟩ ] ++
        [⟨.channelNew .task, (), (taskTx, taskRx), 0⟩,
          ⟨.send .task, (taskTx, parse.checkers.Task.Check work resTx), .Ok (), 0⟩,
          ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
          ⟨.spawn, (witnessBuilder, (taskRx, taskTx), parse.checkers.Checkers.Process), .Ok ⟨workerLaneId⟩, 0⟩ ] := rfl
    rw [hqS]
    apply CursorEval.bind (a := Sum.inl (parse.checkers.Task.Check work resTx))
    · unfold Body.Kernel.parse.checkers.Checkers.start_loop
      apply CursorEval.ofMutual; dsimp only
      have h3 : ([⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
                   ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
                   ⟨.mutexUnlock .idle, ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, (), 0⟩ ] : Cursor Generated.signature) =
          (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩ List.nil) ++
          [⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
            ⟨.mutexUnlock .idle, ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, (), 0⟩ ] := rfl
      rw [h3]
      apply MCursorEval.bind (a := { idle := idleEmpty, «name» := none })
      · apply MCursorEval.ofBody
        unfold Body.Kernel.parse.checkers.Checkers.pool Body.Kernel.parse.checkers.CHECKERS
          Body.Kernel.parse.checkers.Pool.new
        apply CursorEval.bind_read (k := .mutexNew .idle) (alloc.vec.Vec.new parse.checkers.Thread) idleEmpty
        exact CursorEval.lift rfl
      · apply MCursorEval.bind_read (k := .mutexLock .idle) idleEmpty (.Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩)
        apply MCursorEval.bind_lift (v := ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩) (by
          unfold core.result.Result.unwrap_or_else; rfl)
        apply MCursorEval.bind_lift (v := (alloc.vec.Vec.new parse.checkers.Thread, fun v => ({ cell := 0, val := v } : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread)))) (by unfold std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut; rfl)
        apply MCursorEval.bind_lift hpush_none
        apply MCursorEval.bind_read (k := .mutexUnlock .idle) ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩ ()
        exact MCursorEval.lift rfl
    · dsimp only
      apply CursorEval.bind_read (k := .channelNew .task) () (taskTx, taskRx)
      apply CursorEval.bind_read (k := .send .task) (taskTx, parse.checkers.Task.Check work resTx) (.Ok ())
      apply CursorEval.bind_lift (v := parse.checkers.Checkers.Process) (by
        unfold parse.checkers.Checkers.Insts.CoreCloneClone.clone; rfl)
      unfold Body.Kernel.parse.checkers.spawn.i1102482382.LeapRefinement.Host.Generated.Bodies.L043_0
      have h2s : ([⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
                    ⟨.spawn, (witnessBuilder, (taskRx, taskTx), parse.checkers.Checkers.Process), .Ok ⟨workerLaneId⟩, 0⟩ ] : Cursor Generated.signature) =
          (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩ List.nil) ++
          (List.cons ⟨.spawn, (witnessBuilder, (taskRx, taskTx), parse.checkers.Checkers.Process), .Ok ⟨workerLaneId⟩, 0⟩ List.nil) := rfl
      rw [h2s]
      apply CursorEval.bind (a := { idle := idleEmpty, «name» := none })
      · unfold Body.Kernel.parse.checkers.Checkers.pool Body.Kernel.parse.checkers.CHECKERS
          Body.Kernel.parse.checkers.Pool.new
        apply CursorEval.bind_read (k := .mutexNew .idle) (alloc.vec.Vec.new parse.checkers.Thread) idleEmpty
        exact CursorEval.lift rfl
      · apply CursorEval.bind_lift (v := (none : Option String)) rfl
        apply CursorEval.bind_lift (v := "check") (by unfold core.option.Option.unwrap_or_else; exact hspawn_str)
        apply CursorEval.bind_lift (v := ({ threadName := none, stackSize := none } : std.thread.builder.Builder))
          (by unfold std.thread.builder.Builder.new; rfl)
        apply CursorEval.bind_lift (v := ({ threadName := some "check", stackSize := none } : std.thread.builder.Builder))
          (by unfold std.thread.builder.Builder.name; rfl)
        apply CursorEval.bind_lift parse_stack_bytes_ok
        apply CursorEval.bind_lift (v := witnessBuilder)
          (by unfold std.thread.builder.Builder.stack_size witnessBuilder; rfl)
        apply CursorEval.bind_read (k := .spawn) (witnessBuilder, (taskRx, taskTx), parse.checkers.Checkers.Process) (.Ok ⟨workerLaneId⟩)
        exact CursorEval.lift (by
          unfold core.result.Result.map core.mem.drop.Insts.CoreOpsFunctionFnOnceTupleTTuple
            core.mem.drop.Insts.CoreOpsFunctionFnOnceTupleTTuple.call_once
          simp [bind_ok])
  · apply CursorEval.bind_read (k := .mutexNew .handle) resRx handleM
    exact CursorEval.lift rfl

private theorem cursorEval_settle_batch_one
    (inp inpMid : parse.Input) (job : parse.Job) (tL tFrozen tFinal : term.Terms)
    (envL envRet : env.Environment) (batch : parse.Batch) (tLease : term.TermsLease)
    (resRx : std.sync.mpsc.Receiver WorkerValue) (handleM : parse.checkers.Handle WorkerValue)
    (r1 : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic))
    (store1 : nbe.Store) (largeRel : Bool) (covered1 : alloc.vec.Vec (Usize × Usize))
    (qPost qWait : Cursor Generated.signature)
    (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (hstores : inp.stores = alloc.vec.Vec.new nbe.Store)
    (hmid_t : inpMid.t = tL) (hmid_env : inpMid.env = envL)
    (hmid_stores : inpMid.stores = inp.stores)
    (hbatch_jobs : batch.jobs = alloc.sync.Arc.new (alloc.vec.Vec.from [job] (by scalar_tac)))
    (hbatch_order : batch.order = alloc.sync.Arc.new (alloc.vec.Vec.from [0#usize] (by scalar_tac)))
    (hbatch_reord : batch.reordered = false)
    (hretireT : term.Terms.retire tL tLease = Result.ok tFrozen)
    (hretireSnap : env.Environment.retire_snapshot envL batch.snapshot = Result.ok envRet)
    (hcase : (r1 = .Ok () ∧ covered1 = alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac) ∧
                qPost = [] ∧ retFinal = .Ok () ∧ tFinal = tFrozen) ∨
             (∃ e : error_ast.Error error.Diagnostic,
                r1 = .Err (0#usize, e) ∧ covered1 = alloc.vec.Vec.new (Usize × Usize) ∧
                ∃ e', CursorEval (Body.Kernel.error.ErrorDiagnostic.import e tFrozen) qPost (e', tFinal) ∧
                  retFinal = .Err e')) :
    let workerRes : WorkerValue := (r1, store1, largeRel, false, covered1)
    let dispElem : parse.Dispatched := { handle := handleM, lease := tLease }
    let dispVec : alloc.vec.Vec parse.Dispatched := alloc.vec.Vec.from [dispElem] (by scalar_tac)
    let inpSettled : parse.Input := { inpMid with
      t := tFrozen, large_checking_release := inpMid.large_checking_release || largeRel,
      stores := alloc.vec.Vec.from [store1] (by scalar_tac) }
    (qWait = List.cons ⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩
      (List.cons ⟨.recv .result, resRx, .Ok workerRes, 0⟩ List.nil)) →
    CursorEval (Body.Kernel.parse.Input.settle_batch inpMid dispVec batch) (qWait ++ qPost)
      (retFinal, { inpSettled with env := envRet, t := tFinal }) := by
  intro workerRes dispElem dispVec inpSettled hqWait
  subst hqWait
  have hstores_push : alloc.vec.Vec.push (alloc.vec.Vec.new nbe.Store) store1 =
      Result.ok (alloc.vec.Vec.from [store1] (by scalar_tac)) := by
    obtain ⟨v', hv', hval⟩ := wp_spec_ok (alloc.vec.Vec.push_spec (alloc.vec.Vec.new nbe.Store) store1
      (by simp; scalar_tac))
    rw [hv']; congr 1; apply alloc.vec.Vec.ext; simp [hval]
  have hwait_body : CursorEval
      (Body.Kernel.parse.checkers.Handle.wait.i2103823104.LeapRefinement.Host.Generated.Bodies.L000_5 handleM)
      (List.cons ⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩ (List.cons ⟨.recv .result, resRx, .Ok workerRes, 0⟩ List.nil)) (.Ok workerRes) := by
    unfold Body.Kernel.parse.checkers.Handle.wait.i2103823104.LeapRefinement.Host.Generated.Bodies.L000_5
    apply CursorEval.bind_read (k := .mutexIntoInner) handleM (.Ok resRx)
    apply CursorEval.bind_lift (v := resRx) (by unfold core.result.Result.unwrap_or_else; rfl)
    exact CursorEval.read (k := .recv .result) resRx (.Ok workerRes)
  have hdisp_iter0 : alloc.vec.into_iter.IteratorIntoIter.next (dispVec : alloc.vec.into_iter.IntoIter parse.Dispatched) =
      Result.ok (some dispElem, alloc.vec.Vec.new parse.Dispatched) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next; rfl
  have hdisp_iter1 : alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new parse.Dispatched : alloc.vec.into_iter.IntoIter parse.Dispatched) =
      Result.ok (none, alloc.vec.Vec.new parse.Dispatched) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next; rfl
  have hadd01 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 1#usize) (c := 1#usize) (by scalar_tac)
  have hadd00 : Usize.wrapping_add 0#usize 0#usize = 0#usize :=
    usize_wrapping_add_eq (a := 0#usize) (b := 0#usize) (c := 0#usize) (by scalar_tac)
  have hrel_batch : inpSettled.release_batch batch = Result.ok { inpSettled with env := envRet } := by
    unfold parse.Input.release_batch core.mem.drop
    simp only [inpSettled, hmid_env, hretireSnap, bind_ok]
  unfold Body.Kernel.parse.Input.settle_batch
  have hlen1 : (alloc.vec.Vec.from [job] (by scalar_tac)).len = 1#usize :=
    uscalar_eq_of_val (by simp [alloc.vec.Vec.len])
  apply CursorEval.bind_lift (v := alloc.vec.Vec.from [job] (by scalar_tac)) (by rw [hbatch_jobs]; rfl)
  apply CursorEval.bind_lift (by rw [hlen1]; exact vec_from_elem_false_1)
  apply CursorEval.bind_lift (v := dispVec) (by unfold alloc.vec.IntoIteratorVec.into_iter; rfl)
  rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨e, rfl, rfl, e', himport, rfl⟩
  · have hsloop : CursorEval
        (Body.Kernel.parse.Input.settle_batch_loop dispVec inpMid batch
          (alloc.vec.Vec.from [false] (by scalar_tac)) 0#usize true none none)
        (List.cons ⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩ (List.cons ⟨.recv .result, resRx, .Ok workerRes, 0⟩ List.nil))
        (inpSettled, alloc.vec.Vec.from [true] (by scalar_tac), 1#usize, true, none, none) := by
      unfold Body.Kernel.parse.Input.settle_batch_loop
      apply CursorEval.ofMutual; dsimp only
      apply MCursorEval.bind_lift hdisp_iter0
      apply MCursorEval.bind_nil (MCursorEval.ofBody hwait_body)
      apply MCursorEval.bind_lift (v := some workerRes) (by unfold core.result.Result.ok; rfl)
      apply MCursorEval.bind_lift (by rw [hmid_t]; exact hretireT)
      apply MCursorEval.bind_lift (v := (none, some store1, largeRel, false, alloc.vec.Vec.from [(0#usize, 1#usize)] (by scalar_tac))) (by
        unfold workerRes parse.settle_worker_outcome core.result.Result.err; simp [bind_ok])
      apply MCursorEval.bind_lift (by rw [hmid_stores, hstores]; exact hstores_push)
      apply MCursorEval.bind_lift (v := (none, none)) rfl
      apply MCursorEval.bind_lift rfl
      apply MCursorEval.bind_lift rfl
      apply MCursorEval.bind_lift (by rw [hbatch_order]; exact covered_indices_one)
      apply MCursorEval.bind_lift (v := 1#usize) (by rw [hadd01]; rfl)
      apply MCursorEval.call
      apply CursorEval.ofMutual; dsimp only
      apply MCursorEval.bind_lift hdisp_iter1
      exact MCursorEval.lift rfl
    apply CursorEval.bind hsloop
    dsimp only
    rw [dite_eq_left rfl, hlen1, dite_eq_left rfl]
    apply CursorEval.bind_lift (v := ({ slice := (alloc.vec.Vec.from [true] (by scalar_tac)).deref, i := 0 } : core.slice.iter.Iter Bool)) rfl
    apply CursorEval.bind_lift slice_all_true_1
    rw [dite_eq_left rfl]
    apply CursorEval.bind_lift hrel_batch
    apply CursorEval.bind_nil (a := (core.result.Result.Ok (), tFinal))
    · unfold Body.Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1.i355998548.LeapRefinement.Host.Generated.Bodies.L040_0
      apply CursorEval.bind_lift rfl
      exact CursorEval.lift rfl
    · exact CursorEval.lift rfl
  · have hsloop : CursorEval
        (Body.Kernel.parse.Input.settle_batch_loop dispVec inpMid batch
          (alloc.vec.Vec.from [false] (by scalar_tac)) 0#usize true none none)
        (List.cons ⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩ (List.cons ⟨.recv .result, resRx, .Ok workerRes, 0⟩ List.nil))
        (inpSettled, alloc.vec.Vec.from [false] (by scalar_tac), 0#usize, true, some (0#usize, e), none) := by
      unfold Body.Kernel.parse.Input.settle_batch_loop
      apply CursorEval.ofMutual; dsimp only
      apply MCursorEval.bind_lift hdisp_iter0
      apply MCursorEval.bind_nil (MCursorEval.ofBody hwait_body)
      apply MCursorEval.bind_lift (v := some workerRes) (by unfold core.result.Result.ok; rfl)
      apply MCursorEval.bind_lift (by rw [hmid_t]; exact hretireT)
      apply MCursorEval.bind_lift (v := (some (0#usize, e), some store1, largeRel, false, alloc.vec.Vec.new (Usize × Usize))) (by
        unfold workerRes parse.settle_worker_outcome core.result.Result.err; simp [bind_ok])
      apply MCursorEval.bind_lift (by rw [hmid_stores, hstores]; exact hstores_push)
      apply MCursorEval.bind_lift (v := (some (0#usize, e), none)) (by
        unfold parse.keep_earliest core.option.Option.as_ref core.option.Option.is_none_or; simp [bind_ok])
      apply MCursorEval.bind_lift rfl
      apply MCursorEval.bind_lift rfl
      apply MCursorEval.bind_lift (by rw [hbatch_order]; exact covered_indices_empty)
      apply MCursorEval.bind_lift (v := 0#usize) (by rw [hadd00]; rfl)
      apply MCursorEval.call
      apply CursorEval.ofMutual; dsimp only
      apply MCursorEval.bind_lift hdisp_iter1
      exact MCursorEval.lift rfl
    apply CursorEval.bind hsloop
    dsimp only
    rw [hbatch_reord, dite_eq_right (by decide)]
    apply CursorEval.bind_lift hrel_batch
    have hme : CursorEval
        (Body.Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1.i355998548.LeapRefinement.Host.Generated.Bodies.L040_0
          (.Err e) tFrozen) qPost (.Err e', tFinal) := by
      unfold Body.Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1.i355998548.LeapRefinement.Host.Generated.Bodies.L040_0
      have hc1 : CursorEval
          (Body.Kernel.parse.Input.settle_batch.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once tFrozen e)
          qPost (e', tFinal) := by
        unfold Body.Kernel.parse.Input.settle_batch.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
        apply CursorEval.bind_nil himport
        exact CursorEval.lift rfl
      apply CursorEval.bind_nil (a := (core.result.Result.Err e', false, tFinal))
      · apply CursorEval.bind_nil hc1
        exact CursorEval.lift rfl
      · exact CursorEval.lift rfl
    apply CursorEval.bind_nil hme
    exact CursorEval.lift rfl

private theorem cursorEval_dispatch_batch_one
    (inp inpMid : parse.Input) (job : parse.Job) (tyId : U32)
    (tFrozen tw tL : term.Terms) (envW : alloc.sync.Arc env.Environment) (envL : env.Environment)
    (snapLease : env.SnapshotLease) (tLease : term.TermsLease) (s0 : nbe.Store)
    (resTx : std.sync.mpsc.Sender WorkerValue) (resRx : std.sync.mpsc.Receiver WorkerValue)
    (taskTx : std.sync.mpsc.Sender parse.checkers.Task) (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (handleM : parse.checkers.Handle WorkerValue) (workerLaneId : Nat)
    (qFreeze qSnap qPool qDisp : Cursor Generated.signature)
    (hjobs : inp.jobs = alloc.vec.Vec.from [job] (by scalar_tac))
    (henv : inp.env = env2 tyId)
    (hthreads : inp.threads = oneThread)
    (hcheckers : inp.checkers = parse.checkers.Checkers.Process)
    (hcFreeze : CursorEval (Body.Kernel.term.Terms.freeze inp.t) qFreeze tFrozen)
    (hcSnap : CursorEval (Body.Kernel.env.Environment.snapshot_for_checking (env2 tyId)) qSnap ((envW, snapLease), envL))
    (hforkT : term.Terms.fork_leased tFrozen = Result.ok ((tw, tLease), tL))
    (hcPool : CursorEval (Body.Kernel.parse.Input.pooled_store inpMid) qPool (s0, inpMid))
    (hmid : inpMid = { inp with
      t := tL, env := envL, jobs := alloc.vec.Vec.new parse.Job,
      stream_memo := { param_ok := alloc.vec.Vec.new U16, deps_ok := alloc.vec.Vec.new U64 },
      transaction_failed := true })
    (hqDisp : qDisp =
      flushDispCursor resTx resRx taskTx taskRx idleEmpty handleM
        (parse.checkers.Task.Check {
          terms := tw, env := envW, store := s0,
          jobs := alloc.sync.Arc.new (alloc.vec.Vec.from [job] (by scalar_tac)),
          order := alloc.sync.Arc.new (alloc.vec.Vec.from [0#usize] (by scalar_tac)),
          share := .Whole, budget := (4194304#usize, 226492416#usize) } resTx)
        ((taskRx, taskTx), parse.checkers.Checkers.Process) workerLaneId) :
    let jobsArc := alloc.sync.Arc.new (alloc.vec.Vec.from [job] (by scalar_tac))
    let orderArc := alloc.sync.Arc.new (alloc.vec.Vec.from [0#usize] (by scalar_tac))
    let batch : parse.Batch := {
      snapshot := snapLease, jobs := jobsArc, env := envW, order := orderArc,
      reordered := false, store_base := 4194304#usize, store_max := 226492416#usize }
    let dispVec : alloc.vec.Vec parse.Dispatched := alloc.vec.Vec.from [{ handle := handleM, lease := tLease }] (by scalar_tac)
    CursorEval
      (Body.Kernel.parse.Input.dispatch_batch { inp with transaction_failed := true } (4194304#usize, 226492416#usize) false)
      ((qFreeze ++ qSnap ++ qPool) ++ qDisp)
      (.Ok (dispVec, batch), inpMid) := by
  intro jobsArc orderArc batch dispVec
  subst hmid
  let streamDef : parse.StreamMemo := { param_ok := alloc.vec.Vec.new U16, deps_ok := alloc.vec.Vec.new U64 }
  let dispElem : parse.Dispatched := { handle := handleM, lease := tLease }
  let work : parse.Work := {
    terms := tw, env := envW, store := s0, jobs := jobsArc, order := orderArc,
    share := .Whole, budget := (4194304#usize, 226492416#usize) }
  unfold Body.Kernel.parse.Input.dispatch_batch
  have htake : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault parse.Job) inp.jobs =
      Result.ok (alloc.vec.Vec.from [job] (by scalar_tac), alloc.vec.Vec.new parse.Job) := by
    rw [hjobs]; unfold core.mem.take alloc.vec.Vec.Insts.CoreDefaultDefault
      alloc.vec.Vec.Insts.CoreDefaultDefault.default; simp [bind_ok]
  have hsm : parse.StreamMemo.Insts.CoreDefaultDefault.default = Result.ok streamDef := by
    unfold parse.StreamMemo.Insts.CoreDefaultDefault.default streamDef
      alloc.vec.Vec.Insts.CoreDefaultDefault.default; simp [bind_ok]
  have hlen1 : (alloc.vec.Vec.from [job] (by scalar_tac)).len = 1#usize :=
    uscalar_eq_of_val (by simp [alloc.vec.Vec.len])
  have hlt256 : ¬ (1#usize ≥ parse.REORDER_MIN_JOBS) := by
    unfold parse.REORDER_MIN_JOBS; scalar_tac
  have hnz : core.num.nonzero.NonZero.get Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner oneThread =
      Result.ok 1#usize := rfl
  have hwrk : verified_driver.workers 1#usize 1#usize = Result.ok 1#usize := by
    unfold verified_driver.workers; rw [ite_eq_right (by scalar_tac)]
  have hpush_disp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity parse.Dispatched 1#usize) dispElem =
      Result.ok dispVec := by
    obtain ⟨v', hv', hval⟩ := wp_spec_ok (alloc.vec.Vec.push_spec (alloc.vec.Vec.new parse.Dispatched) dispElem
      (by simp; scalar_tac))
    unfold alloc.vec.Vec.with_capacity
    rw [hv']; congr 1; apply alloc.vec.Vec.ext; simp [dispVec, dispElem, hval]
  have hrun : CursorEval (Body.Kernel.parse.checkers.Checkers.run parse.checkers.Checkers.Process work) qDisp (.Ok handleM) := by
    rw [hqDisp]; exact cursorEval_checkers_run_one resTx resRx taskTx taskRx idleEmpty handleM work workerLaneId
  have hdloop : CursorEval
      (Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Generated.Bodies.L045_0
        { inp with t := tFrozen, env := envL, jobs := alloc.vec.Vec.new parse.Job, stream_memo := streamDef, transaction_failed := true }
        1#usize (envW, jobsArc, orderArc, 4194304#usize, 226492416#usize))
      (qPool ++ qDisp) (.Ok dispVec, { inp with t := tL, env := envL, jobs := alloc.vec.Vec.new parse.Job, stream_memo := streamDef, transaction_failed := true }) := by
    unfold Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Generated.Bodies.L045_0
      Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Generated.Bodies.L045_0
    apply CursorEval.ofMutual; dsimp only
    apply MCursorEval.bind_lift range_next_0_1
    apply MCursorEval.bind_lift hforkT
    apply MCursorEval.bind (MCursorEval.ofBody hcPool)
    apply MCursorEval.bind_lift (v := (work, (envW, jobsArc, orderArc, 4194304#usize, 226492416#usize))) (by
      unfold parse.Input.dispatch_batch.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoreWork.call_mut
      simp only [work, alloc.sync.Arc.clone, lift, bind_ok]; rfl)
    have hrun' : CursorEval (Body.Kernel.parse.checkers.Checkers.run inp.checkers work) qDisp (.Ok handleM) := by
      rw [hcheckers]; exact hrun
    apply MCursorEval.bind_nil (MCursorEval.ofBody hrun')
    apply MCursorEval.bind_lift hpush_disp
    apply MCursorEval.call
    apply CursorEval.ofMutual; dsimp only
    apply MCursorEval.bind_lift range_next_1_1
    exact MCursorEval.lift rfl
  rw [List.append_assoc, List.append_assoc]
  apply CursorEval.bind hcFreeze
  apply CursorEval.bind_lift htake
  apply CursorEval.bind_lift (v := jobsArc) rfl
  apply CursorEval.bind_lift hsm
  apply CursorEval.bind_lift (v := alloc.vec.Vec.from [job] (by scalar_tac)) rfl
  rw [hlen1, dite_eq_right hlt256]
  apply CursorEval.bind_lift (v := (alloc.vec.Vec.new parse.Job, alloc.vec.Vec.from [0#usize] (by scalar_tac))) (by
    dsimp only [jobsArc, alloc.sync.Arc.deref, alloc.sync.Arc.new, lift]
    rw [bind_ok, hlen1, range_collect_0_1, bind_ok])
  apply CursorEval.bind_lift (v := orderArc) rfl
  apply CursorEval.bind (by rw [henv]; exact hcSnap)
  apply CursorEval.bind_lift (v := jobsArc) rfl
  apply CursorEval.bind_lift (v := orderArc) rfl
  apply CursorEval.bind_lift (by rw [hthreads]; exact hnz)
  apply CursorEval.bind_lift (v := alloc.vec.Vec.from [job] (by scalar_tac)) rfl
  apply CursorEval.bind_lift (by rw [hlen1]; exact hwrk)
  apply CursorEval.bind_lift (v := alloc.vec.Vec.from [0#usize] (by scalar_tac)) rfl
  rw [dite_eq_left rfl]
  apply CursorEval.bind_nil (a := ({ inp with t := tL, env := envL, jobs := alloc.vec.Vec.new parse.Job, stream_memo := streamDef, transaction_failed := true }, core.result.Result.Ok dispVec))
  · apply CursorEval.bind_nil hdloop
    exact CursorEval.lift rfl
  · exact CursorEval.lift (by
      have hdec : decide (1#usize ≥ parse.REORDER_MIN_JOBS) = false := decide_eq_false hlt256
      dsimp only [batch, uncurry]; rw [hdec])

private theorem cursorEval_flush_wrap_one
    (inp inpMid inpSettled : parse.Input) (job : parse.Job)
    (tFinal : term.Terms) (envRet : env.Environment)
    (dispVec : alloc.vec.Vec parse.Dispatched) (batch : parse.Batch)
    (qPre qDisp qWait qPost : Cursor Generated.signature)
    (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (hjobs : inp.jobs = alloc.vec.Vec.from [job] (by scalar_tac))
    (htf : inp.transaction_failed = false)
    (hclique : inpSettled.clique = none)
    (hdisp : CursorEval
      (Body.Kernel.parse.Input.dispatch_batch { inp with transaction_failed := true } (4194304#usize, 226492416#usize) false)
      (qPre ++ qDisp) (.Ok (dispVec, batch), inpMid))
    (hsettle : CursorEval (Body.Kernel.parse.Input.settle_batch inpMid dispVec batch) (qWait ++ qPost)
      (retFinal, { inpSettled with env := envRet, t := tFinal })) :
    let inpAfterGuarded : parse.Input := { inpSettled with env := envRet, t := tFinal, transaction_failed := false }
    let inpFinal : parse.Input := match retFinal with
      | .Ok () => inpAfterGuarded
      | .Err _ => { inpAfterGuarded with transaction_failed := true }
    CursorEval (Body.Kernel.parse.Input.flush inp) (qPre ++ qDisp ++ qWait ++ qPost) (retFinal, inpFinal) := by
  intro inpAfterGuarded inpFinal
  unfold Body.Kernel.parse.Input.flush Body.Kernel.parse.Input.flush_with_order
  have htr : parse.transaction.Input.transaction_ready inp = Result.ok (.Ok ()) := by
    unfold parse.transaction.Input.transaction_ready; rw [htf]; simp
  have hne_jobs : alloc.vec.Vec.is_empty alloc.alloc.Global inp.jobs = Result.ok false := by
    rw [hjobs]; exact vec_is_empty_of_cons _ rfl
  have hres_eq : parse.transaction.Input.transaction_result inpAfterGuarded retFinal = Result.ok (retFinal, inpFinal) := by
    unfold parse.transaction.Input.transaction_result core.result.Result.is_err
    cases retFinal <;> simp [inpFinal]
  have hq_reassoc : qPre ++ qDisp ++ qWait ++ qPost =
      ((qPre ++ qDisp) ++ (qWait ++ qPost)) ++ List.nil := by
    simp [List.append_assoc]
  rw [hq_reassoc]
  apply CursorEval.bind_lift htr
  apply CursorEval.bind_lift parse_store_base_bytes_ok
  apply CursorEval.bind_lift parse_store_bytes_ok
  apply CursorEval.bind (a := (retFinal, inpAfterGuarded))
  · unfold Body.Kernel.parse.Input.check_queued_with_order
    apply CursorEval.bind_lift hne_jobs
    rw [dite_eq_right (by decide)]
    unfold Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Generated.Bodies.L047_0
      Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once
    have hrep : core.mem.replace inp.transaction_failed true = (false, true) := by rw [htf]; rfl
    rw [hrep]; dsimp only
    have hds : CursorEval
        ((Body.Kernel.parse.Input.dispatch_batch { inp with transaction_failed := true } (4194304#usize, 226492416#usize) false).bind
          fun a => core.result.Result.casesOn a.1
            (fun a_1 => Body.Kernel.parse.Input.settle_batch a.2 a_1.1 a_1.2)
            (fun a_1 => Body.lift (Result.ok (.Err a_1, a.2))))
        ((qPre ++ qDisp) ++ (qWait ++ qPost))
        (retFinal, { inpSettled with env := envRet, t := tFinal }) :=
      CursorEval.bind hdisp hsettle
    apply CursorEval.bind_nil hds
    exact CursorEval.lift rfl
  · have hand : CursorEval
        (Body.Kernel.core.result.Result.and_then.i3263203804.LeapRefinement.Host.Generated.Bodies.L048_0
          retFinal inpAfterGuarded) List.nil retFinal := by
      unfold Body.Kernel.core.result.Result.and_then.i3263203804.LeapRefinement.Host.Generated.Bodies.L048_0
      cases retFinal with
      | Ok u =>
        cases u
        have hcc_body : CursorEval
            (Body.Kernel.parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
              inpAfterGuarded ()) List.nil (.Ok ()) := by
          unfold Body.Kernel.parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
            Body.Kernel.parse.Input.clique_complete
          dsimp only [inpAfterGuarded]
          rw [hclique]
          exact CursorEval.lift rfl
        apply CursorEval.bind_nil (a := (core.result.Result.Ok (), false))
        · apply CursorEval.bind_nil hcc_body
          exact CursorEval.lift rfl
        · exact CursorEval.lift rfl
      | Err e =>
        apply CursorEval.bind_lift rfl
        exact CursorEval.lift rfl
    apply CursorEval.bind_nil hand
    exact CursorEval.lift hres_eq

private theorem singleton_len_le_usize {α : Type} (x : α) : [x].length ≤ Usize.max := by
  simp; scalar_tac

/-- Evaluates `Body.Kernel.parse.Input.flush` on a 1-job, 1-thread input whose terms and env freeze
cleanly, for any concrete channel/mutex/spawn replies and worker outcome `workerRes`. -/
private theorem flush_cursorEval_gen {p : Nat} {tls : ThreadLocal p}
    (inp : parse.Input) (tyId : U32) (tFrozen : term.Terms)
    (ht_freeze : QuietEval tls (Body.Kernel.term.Terms.freeze inp.t) tFrozen)
    (hpk_t : tFrozen.scope.packed.tail.val = []) (hpk_p : tFrozen.scope.packed.«private» = false) (hpk_l : tFrozen.scope.packed.leases = 0#usize)
    (hex_t : tFrozen.scope.extra.tail.val = []) (hex_p : tFrozen.scope.extra.«private» = false) (hex_l : tFrozen.scope.extra.leases = 0#usize)
    (hla_t : tFrozen.scope.level_args.tail.val = []) (hla_p : tFrozen.scope.level_args.«private» = false) (hla_l : tFrozen.scope.level_args.leases = 0#usize)
    (hwm_t : tFrozen.scope.wide_masks.tail.val = []) (hwm_p : tFrozen.scope.wide_masks.«private» = false) (hwm_l : tFrozen.scope.wide_masks.leases = 0#usize)
    (hna_t : tFrozen.scope.nats.tail.val = []) (hna_p : tFrozen.scope.nats.«private» = false) (hna_l : tFrozen.scope.nats.leases = 0#usize)
    (hst_t : tFrozen.scope.strs.tail.val = []) (hst_p : tFrozen.scope.strs.«private» = false) (hst_l : tFrozen.scope.strs.leases = 0#usize)
    (hfb_t : tFrozen.scope.free_bounds.tail.val = []) (hfb_p : tFrozen.scope.free_bounds.«private» = false) (hfb_l : tFrozen.scope.free_bounds.leases = 0#usize)
    (hhh_t : tFrozen.scope.hints.heads.tail = emptyHashMap U32 U32) (hhh_p : tFrozen.scope.hints.heads.«private» = false) (hhh_l : tFrozen.scope.hints.heads.leases = 0#usize)
    (hhp_t : tFrozen.scope.hints.previous.tail = emptyHashMap U32 U32) (hhp_p : tFrozen.scope.hints.previous.«private» = false) (hhp_l : tFrozen.scope.hints.previous.leases = 0#usize)
    (hfn : tFrozen.scope.free_names.data = emptyHashMap U128 U32)
    (hul_t : tFrozen.u.levels.tail.val = []) (hul_p : tFrozen.u.levels.«private» = false) (hul_l : tFrozen.u.levels.leases = 0#usize)
    (hum_t : tFrozen.u.map.tail = emptyHashMap level_ast.Univ U32) (hum_p : tFrozen.u.map.«private» = false) (hum_l : tFrozen.u.map.leases = 0#usize)
    (hpk_none : tFrozen.scope.hints.packed = none)
    (job : parse.Job)
    (hjobs : inp.jobs = alloc.vec.Vec.from [job] (singleton_len_le_usize job))
    (henv : inp.env = env2 tyId)
    (hthreads : inp.threads = oneThread)
    (hcheckers : inp.checkers = parse.checkers.Checkers.Process)
    (hstores : inp.stores = alloc.vec.Vec.new nbe.Store)
    (hbv : inp.base_verdicts = (nbe.Known.NONE, emptyHashMap U32 Bool))
    (htf : inp.transaction_failed = false)
    (hclique : inp.clique = none)
    (resTx : std.sync.mpsc.Sender
      (core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)))
    (resRx : std.sync.mpsc.Receiver
      (core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)))
    (taskTx : std.sync.mpsc.Sender parse.checkers.Task)
    (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (workerLaneId : Nat) (handleCellId : Nat) :
    ∃ (qPre : Cursor Generated.signature) (work : parse.Work) (cc : alloc.sync.Arc env.CheckingCache),
      QuietCursorOK tls qPre ∧
      work.share = .Whole ∧
      work.budget = (4194304#usize, 226492416#usize) ∧
      work.jobs = alloc.sync.Arc.new (alloc.vec.Vec.from [job] (singleton_len_le_usize job)) ∧
      work.order = alloc.sync.Arc.new (alloc.vec.Vec.from [0#usize] (singleton_len_le_usize 0#usize)) ∧
      work.terms.scope.packed.base = tFrozen.scope.packed.base ∧
      work.terms.scope.packed.tail = alloc.vec.Vec.new scope_backend.PackedNode ∧
      work.terms.scope.packed.«private» = true ∧
      work.terms.scope.extra.base = tFrozen.scope.extra.base ∧
      work.terms.scope.extra.tail = alloc.vec.Vec.new (Std.Array U32 2#usize) ∧
      work.terms.scope.extra.«private» = true ∧
      work.terms.scope.level_args.tail = alloc.vec.Vec.new U32 ∧
      work.terms.scope.wide_masks.tail = alloc.vec.Vec.new U64 ∧
      work.terms.scope.nats.tail = alloc.vec.Vec.new (alloc.sync.Arc num_bigint.biguint.BigUint) ∧
      work.terms.scope.strs.tail = alloc.vec.Vec.new (alloc.sync.Arc String) ∧
      work.terms.scope.free_bounds.base = tFrozen.scope.free_bounds.base ∧
      work.terms.scope.free_bounds.tail = alloc.vec.Vec.new (Std.Array U32 2#usize) ∧
      work.terms.scope.base_len = tFrozen.scope.packed.base.len ∧
      work.terms.scope.subst_cache = emptyCache ∧
      work.terms.scope.abstract_cache = emptyCache ∧
      work.terms.scope.block_cache = emptyCache ∧
      work.terms.scope.free_names.data = emptyHashMap U128 U32 ∧
      work.terms.scope.hints.previous.tail = emptyHashMap U32 U32 ∧
      work.terms.scope.hints.heads.base = tFrozen.scope.hints.heads.base ∧
      work.terms.scope.hints.heads.tail = emptyHashMap U32 U32 ∧
      work.terms.scope.hints.heads.«private» = true ∧
      work.terms.scope.hints.min_id = tFrozen.scope.hints.min_id ∧
      work.terms.scope.hints.packed = none ∧
      work.terms.u.levels.base = tFrozen.u.levels.base ∧
      work.terms.u.levels.tail = alloc.vec.Vec.new level_ast.Univ ∧
      work.terms.u.map.base = tFrozen.u.map.base ∧
      work.terms.u.map.tail = emptyHashMap level_ast.Univ U32 ∧
      work.terms.u.map.«private» = true ∧
      work.env.checking_cache = some cc ∧
      work.env.names.base.len = 2#usize ∧
      work.env.names.tail = alloc.vec.Vec.new (alloc.sync.Arc Str) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
        (alloc.vec.Vec.deref work.env.names.base.values) 0#usize = Result.ok (some emptyStr) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
        (alloc.vec.Vec.deref work.env.names.base.values) 1#usize = Result.ok (some strD) ∧
      StoreInitFields work.store ∧
      (∀ (r1 : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic))
         (store1 : nbe.Store) (largeRel : Bool) (covered1 : alloc.vec.Vec (Usize × Usize))
         (qPost : Cursor Generated.signature)
         (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic))
         (tFinal : term.Terms),
        let workerRes := (r1, store1, largeRel, false, covered1)
        let idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread) :=
          ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩
        let handleM : parse.checkers.Handle _ := ⟨handleCellId, resRx⟩
        let qDisp : Cursor Generated.signature :=
          flushDispCursor resTx resRx taskTx taskRx idleEmpty handleM
            (parse.checkers.Task.Check work resTx) ((taskRx, taskTx), parse.checkers.Checkers.Process) workerLaneId
        let qWait : Cursor Generated.signature :=
          [⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩,
            ⟨.recv .result, resRx, .Ok workerRes, 0⟩ ]
        ((r1 = .Ok () ∧ covered1 = alloc.vec.Vec.from [(0#usize, 1#usize)] (singleton_len_le_usize (0#usize, 1#usize)) ∧
            qPost = [] ∧ retFinal = .Ok () ∧ tFinal = tFrozen) ∨
         (∃ e : error_ast.Error error.Diagnostic,
            r1 = .Err (0#usize, e) ∧ covered1 = alloc.vec.Vec.new (Usize × Usize) ∧
            ∃ e', CursorEval (Body.Kernel.error.ErrorDiagnostic.import e tFrozen) qPost (e', tFinal) ∧
              retFinal = .Err e')) →
        ∃ inp' : parse.Input,
          CursorEval (Body.Kernel.parse.Input.flush inp) (qPre ++ qDisp ++ qWait ++ qPost) (retFinal, inp')) := by
  obtain ⟨qFreeze, hqFreeze, hcFreeze⟩ := ht_freeze.toCursorEval
  obtain ⟨envW, snapLease, envL, cc, hsnap, hretireSnap, hcc, hnbLen, hntail, hget0, hget1⟩ :=
    env_snapshot_and_retire (tls := tls) tyId
  obtain ⟨qSnap, hqSnap, hcSnap⟩ := hsnap.toCursorEval
  obtain ⟨tLease, tL, hforkT, hretireT⟩ :=
    terms_fork_and_retire_gen tFrozen hpk_t hpk_p hpk_l hex_t hex_p hex_l hla_t hla_p hla_l
      hwm_t hwm_p hwm_l hna_t hna_p hna_l hst_t hst_p hst_l hfb_t hfb_p hfb_l
      hhh_t hhh_p hhh_l hhp_t hhp_p hhp_l hfn hul_t hul_p hul_l hum_t hum_p hum_l hpk_none
  let tw : term.Terms := {
    scope := {
      packed := { base := tFrozen.scope.packed.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      extra := { base := tFrozen.scope.extra.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      level_args := { base := tFrozen.scope.level_args.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      wide_masks := { base := tFrozen.scope.wide_masks.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      nats := { base := tFrozen.scope.nats.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      strs := { base := tFrozen.scope.strs.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      free_bounds := { base := tFrozen.scope.free_bounds.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      free_tail := alloc.vec.Vec.new U32,
      free_tail_base := core.num.Usize.MAX,
      hints := {
        packed := tFrozen.scope.hints.packed,
        heads := { base := tFrozen.scope.hints.heads.base, tail := emptyHashMap U32 U32, «private» := true, leases := 0#usize },
        previous := { base := tFrozen.scope.hints.previous.base, tail := emptyHashMap U32 U32, «private» := true, leases := 0#usize },
        min_id := tFrozen.scope.hints.min_id, «private» := true },
      free_names := { data := emptyHashMap U128 U32 },
      subst_cache := emptyCache, abstract_cache := emptyCache, block_cache := emptyCache,
      values := alloc.vec.Vec.new U32, base_len := tFrozen.scope.packed.base.len },
    u := {
      levels := { base := tFrozen.u.levels.base, tail := alloc.vec.Vec.new _, «private» := true, leases := 0#usize },
      map := { base := tFrozen.u.map.base, tail := emptyHashMap level_ast.Univ U32, «private» := true, leases := 0#usize } },
    instantiated := emptyHashMap U32 U32,
    instance_params := alloc.vec.Vec.new U32, instance_levels := alloc.vec.Vec.new U32 }
  let streamDef : parse.StreamMemo := { param_ok := alloc.vec.Vec.new U16, deps_ok := alloc.vec.Vec.new U64 }
  let inpMid : parse.Input := { inp with
    t := tL, env := envL, jobs := alloc.vec.Vec.new parse.Job, stream_memo := streamDef, transaction_failed := true }
  obtain ⟨s0, hs0_q, hs0_init⟩ := quietEval_pooled_store_empty (tls := tls) inpMid hstores hbv
  obtain ⟨qPool, hqPool, hcPool⟩ := hs0_q.toCursorEval
  let jobsArc := alloc.sync.Arc.new (alloc.vec.Vec.from [job] (singleton_len_le_usize job))
  let orderArc := alloc.sync.Arc.new (alloc.vec.Vec.from [0#usize] (singleton_len_le_usize 0#usize))
  let work : parse.Work := {
    terms := tw, env := envW, store := s0, jobs := jobsArc, order := orderArc,
    share := .Whole, budget := (4194304#usize, 226492416#usize) }
  let envRet : env.Environment := { env2 tyId with
    names := { base := { values := env1.names.tail, len := 2#usize, flat := none },
               tail := alloc.vec.Vec.new (alloc.sync.Arc Str), «private» := false, leases := 0#usize },
    name_keys := { base := { values := env1.name_keys.tail, len := 2#usize, flat := none },
                   tail := alloc.vec.Vec.new env.NameKey, «private» := false, leases := 0#usize } }
  refine ⟨qFreeze ++ qSnap ++ qPool, work, cc, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpk_none, rfl, rfl, rfl, rfl, rfl,
    hcc, hnbLen, hntail, hget0, hget1, hs0_init, ?_⟩
  · exact quietCursorOK_append (quietCursorOK_append hqFreeze hqSnap) hqPool
  · intro r1 store1 largeRel covered1 qPost retFinal tFinal workerRes idleEmpty handleM qDisp qWait hcase
    let batch : parse.Batch := {
      snapshot := snapLease, jobs := jobsArc, env := envW, order := orderArc,
      reordered := false, store_base := 4194304#usize, store_max := 226492416#usize }
    let dispElem : parse.Dispatched := { handle := handleM, lease := tLease }
    let dispVec : alloc.vec.Vec parse.Dispatched := alloc.vec.Vec.from [dispElem] (singleton_len_le_usize dispElem)
    -- Step 1: dispatch_batch cursor eval
    have hdisp : CursorEval
        (Body.Kernel.parse.Input.dispatch_batch { inp with transaction_failed := true } (4194304#usize, 226492416#usize) false)
        ((qFreeze ++ qSnap ++ qPool) ++ qDisp)
        (.Ok (dispVec, batch), inpMid) :=
      cursorEval_dispatch_batch_one inp inpMid job tyId tFrozen tw tL envW envL snapLease tLease s0
        resTx resRx taskTx taskRx idleEmpty handleM workerLaneId qFreeze qSnap qPool qDisp
        hjobs henv hthreads hcheckers hcFreeze hcSnap hforkT hcPool rfl rfl
    -- Step 2: settle_batch cursor eval
    let inpSettled : parse.Input := { inpMid with
      t := tFrozen, large_checking_release := inpMid.large_checking_release || largeRel,
      stores := alloc.vec.Vec.from [store1] (singleton_len_le_usize store1) }
    have hsettle : CursorEval (Body.Kernel.parse.Input.settle_batch inpMid dispVec batch) (qWait ++ qPost)
        (retFinal, { inpSettled with env := envRet, t := tFinal }) :=
      cursorEval_settle_batch_one inp inpMid job tL tFrozen tFinal envL envRet batch tLease resRx handleM
        r1 store1 largeRel covered1 qPost qWait retFinal hstores rfl rfl rfl rfl rfl rfl hretireT hretireSnap hcase rfl
    -- Step 3: assemble flush_with_order -> check_queued_with_order -> guarded -> and_then -> transaction_result
    exact ⟨_, cursorEval_flush_wrap_one inp inpMid inpSettled job tFinal envRet dispVec batch
      (qFreeze ++ qSnap ++ qPool) qDisp qWait qPost retFinal hjobs htf hclique hdisp hsettle⟩

/-! ### Two-lane concurrent replay infrastructure for `flush` -/

/-- Extend an `AtomicExecution` at positions `≥ n0` with a concrete list of events. -/
private def extendAtom {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    (events : List (AtomicEvent p)) : AtomicExecution p where
  event pos :=
    if pos < n0 then atom.event pos
    else if h : pos - n0 < events.length then some (events[pos - n0]'h)
    else none
  initial := atom.initial
  source := atom.source
  modificationBefore := atom.modificationBefore

/-- The `2 * q.length` atomic events emitted by `quiet_pairs_replay` on `lane`. -/
private def quietEvents {p : Nat} (lane : ResourceId p .lane) (q : Cursor Generated.signature) :
    List (AtomicEvent p) :=
  q.flatMap fun r => [⟨lane, [], .other⟩, ⟨lane, [], siteAction r⟩]

private theorem quietEvents_length {p : Nat} (lane : ResourceId p .lane) (q : Cursor Generated.signature) :
    (quietEvents lane q).length = 2 * q.length := by
  induction q with
  | nil => rfl
  | cons r rs ih => simp only [quietEvents, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

private theorem extendAtom_old {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    (events : List (AtomicEvent p)) {pos : Nat} (h : pos < n0) :
    (extendAtom atom n0 events).event pos = atom.event pos := by
  simp [extendAtom, h]

private theorem extendAtom_event_at {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    (pre : List (AtomicEvent p)) (ev : AtomicEvent p) (post : List (AtomicEvent p)) :
    (extendAtom atom n0 (pre ++ ev :: post)).event (n0 + pre.length) = some ev := by
  dsimp only [extendAtom]
  have h1 : ¬ (n0 + pre.length < n0) := by omega
  have h2 : n0 + pre.length - n0 < (pre ++ ev :: post).length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [ite_eq_right h1, dite_eq_left h2]
  have hsub : n0 + pre.length - n0 = pre.length := by omega
  simp [hsub]

private theorem quietEvents_getElem {p : Nat} (lane : ResourceId p .lane) (q : Cursor Generated.signature)
    (i : Nat) (hi : i < q.length) :
    (quietEvents lane q)[2 * i]'(by rw [quietEvents_length]; omega) = ⟨lane, [], .other⟩ ∧
    (quietEvents lane q)[2 * i + 1]'(by rw [quietEvents_length]; omega) = ⟨lane, [], siteAction (q[i]'hi)⟩ := by
  induction q generalizing i with
  | nil => cases hi
  | cons r rs ih =>
    cases i with
    | zero => simp [quietEvents]
    | succ k =>
      have hk : k < rs.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih k hk
      have hq : quietEvents lane (r :: rs) =
          ⟨lane, [], .other⟩ :: ⟨lane, [], siteAction r⟩ :: quietEvents lane rs := rfl
      simp only [hq]
      exact ⟨by simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hsub.1,
             by simpa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] using hsub.2⟩

private theorem extendAtom_quietEvents {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    (pre post : List (AtomicEvent p)) (lane : ResourceId p .lane) (q : Cursor Generated.signature) :
    ∀ i (hi : i < q.length),
      (extendAtom atom n0 (pre ++ quietEvents lane q ++ post)).event (n0 + pre.length + 2 * i) = some ⟨lane, [], .other⟩ ∧
      (extendAtom atom n0 (pre ++ quietEvents lane q ++ post)).event (n0 + pre.length + 2 * i + 1) = some ⟨lane, [], siteAction (q[i]'hi)⟩ := by
  intro i hi
  have hql := quietEvents_length lane q
  have hqget := quietEvents_getElem lane q i hi
  constructor
  · dsimp only [extendAtom]
    have h1 : ¬ (n0 + pre.length + 2 * i < n0) := by omega
    have h2 : n0 + pre.length + 2 * i - n0 < (pre ++ quietEvents lane q ++ post).length := by simp [hql]; omega
    rw [ite_eq_right h1, dite_eq_left h2]
    have hidx : n0 + pre.length + 2 * i - n0 = pre.length + 2 * i := by omega
    simp only [List.append_assoc, hidx, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left (by omega : 2 * i < (quietEvents lane q).length), hqget.1]
  · dsimp only [extendAtom]
    have h1 : ¬ (n0 + pre.length + 2 * i + 1 < n0) := by omega
    have h2 : n0 + pre.length + 2 * i + 1 - n0 < (pre ++ quietEvents lane q ++ post).length := by simp [hql]; omega
    rw [ite_eq_right h1, dite_eq_left h2]
    have hidx : n0 + pre.length + 2 * i + 1 - n0 = pre.length + (2 * i + 1) := by omega
    simp only [List.append_assoc, hidx, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left (by omega : 2 * i + 1 < (quietEvents lane q).length), hqget.2]

private theorem BodyPrefix.trans {α : Type} {b : Body Generated.signature α}
    {s1 s2 s3 : CursorState b.Frame} {xs ys : List BindEvent}
    (h1 : BodyPrefix b s1 xs s2) (h2 : BodyPrefix b s2 ys s3) :
    BodyPrefix b s1 (xs ++ ys) s3 := by
  induction h1 with
  | stop => simpa using h2
  | reduce atBind _ ih => exact .reduce atBind (ih h2)
  | enter atBind _ ih => exact .enter atBind (ih h2)
  | leave atBind _ ih => exact .leave atBind (ih h2)

private theorem BodyPrefix.split_append {α : Type} {b : Body Generated.signature α}
    {s s_end : CursorState b.Frame} {e1 e2 : List BindEvent}
    (h : BodyPrefix b s (e1 ++ e2) s_end) :
    ∃ sm, BodyPrefix b s e1 sm ∧ BodyPrefix b sm e2 s_end := by
  generalize hevs : e1 ++ e2 = evs at h
  induction h generalizing e1 e2 with
  | stop f =>
    cases e1 with
    | nil => cases e2 with
      | nil => exact ⟨f, .stop f, .stop f⟩
      | cons _ _ => cases hevs
    | cons _ _ => cases hevs
  | reduce atBind _ ih =>
    obtain ⟨sm, h1, h2⟩ := ih hevs
    exact ⟨sm, .reduce atBind h1, h2⟩
  | enter atBind tail ih =>
    cases e1 with
    | nil => cases hevs; exact ⟨_, .stop _, .enter atBind tail⟩
    | cons x xs =>
      cases hevs
      obtain ⟨sm, h1, h2⟩ := ih rfl
      exact ⟨sm, .enter atBind h1, h2⟩
  | leave atBind tail ih =>
    cases e1 with
    | nil => cases hevs; exact ⟨_, .stop _, .leave atBind tail⟩
    | cons x xs =>
      cases hevs
      obtain ⟨sm, h1, h2⟩ := ih rfl
      exact ⟨sm, .leave atBind h1, h2⟩

private theorem reticket_eq_shift (f : Nat → Nat) (i base : Nat) (q : Cursor Generated.signature)
    (h : ∀ k < q.length, f (i + k) = base + k) :
    reticket f i q = reticket id base q := by
  induction q generalizing i base with
  | nil => rfl
  | cons r rs ih =>
    simp only [reticket, id_eq, List.cons.injEq]
    refine ⟨by have := h 0 (Nat.zero_lt_succ _); simpa using this, ?_⟩
    exact ih (i + 1) (base + 1) (fun k hk => by
      have := h (k + 1) (Nat.succ_lt_succ hk)
      rwa [show i + (k + 1) = (i + 1) + k by omega, show base + (k + 1) = (base + 1) + k by omega] at this)

/-- Replay one primitive site (`bodySite k = false`, `drawEvent = none`, `siteAction = .other`)
as its `beginSite`/`returnSite` pair on `owner`, updating `cells` and `pdrops` and advancing `nextTicket` by 1. -/
private theorem prim_pair_replay {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {owner : Activation p} {tls : ThreadLocal p}
    {e : Entry sessionABI} (hleaf : e.resourceLeaf = false)
    (hsite : ∀ k a, code (.site k a) = siteEntryCode k a)
    {pub : HostState} {cells cells' : CellState p}
    {st : ResourceId p .lane → List (Saved code p)}
    {parent : Option (Activation p)} {restStack : List (Saved code p)}
    {pdrops pdrops' : List DropItem}
    {j : Nat} {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k}
    {s s_end : CursorState (code e).body.Frame} {rest : List BindEvent}
    {hist : List (Label sessionABI p)} {preds : List Nat}
    (hpref : BodyPrefix (code e).body s (.enter j k a :: .leave ⟨k, a, v, j⟩ :: rest) s_end)
    (hreg : cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    (hdraws : cells'.draws = cells.draws)
    (hbodySite : bodySite k = false)
    (hnotInit : isOnceLockGetOrInit k = false)
    (hnotCatch : isCatchErr ⟨k, a, v, j⟩ = false)
    (hact : siteAction (p := p) ⟨k, a, v, j⟩ = .other)
    (hdraw : (⟨owner, .returnSite ⟨k, a, v, j⟩⟩ : Label sessionABI p).drawEvent = none)
    (hsiteEff : SiteEffect owner tls (hist.length + 1) cells ⟨k, a, v, j⟩ cells' preds)
    (hdrops : UpdateDrops pdrops ⟨k, a, v, j⟩ pdrops')
    (hat1 : atom.event hist.length = some ⟨owner.lane, [], .other⟩)
    (hat2 : atom.event (hist.length + 1) = some ⟨owner.lane, preds, .other⟩) :
    ∃ (labs : List (Label sessionABI p)) (s' : CursorState (code e).body.Frame),
      labs.length = 2 ∧
      (∀ l ∈ labs, l.activation = owner ∧ l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code e).body s' rest s_end ∧
      BoundaryReplay (sessionPublicOps p) atom hist
        ⟨pub, cells, Function.update st owner.lane (⟨owner, parent, e, s, false, pdrops⟩ :: restStack), j⟩
        labs
        ⟨pub, cells', Function.update st owner.lane (⟨owner, parent, e, s', false, pdrops'⟩ :: restStack), j + 1⟩ := by
  obtain ⟨g, hEnter, hAfterEnter⟩ := BodyPrefix.split_enter hpref
  obtain ⟨s', hLeave, hTail⟩ := BodyPrefix.split_leave hAfterEnter
  let l₁ : Label sessionABI p := ⟨owner, .beginSite ⟨j⟩ k a⟩
  let l₂ : Label sessionABI p := ⟨owner, .returnSite ⟨k, a, v, j⟩⟩
  let R₀ : Resources code p :=
    ⟨pub, cells, Function.update st owner.lane (⟨owner, parent, e, s, false, pdrops⟩ :: restStack), j⟩
  let R₁ : Resources code p :=
    ⟨pub, cells, Function.update st owner.lane
      (Saved.start code ⟨owner.lane, ⟨j⟩⟩ (some owner) (.site k a) ::
        ⟨owner, parent, e, .waiting g j, false, pdrops⟩ :: restStack), j + 1⟩
  let R₂ : Resources code p :=
    ⟨pub, cells', Function.update st owner.lane (⟨owner, parent, e, s', false, pdrops'⟩ :: restStack), j + 1⟩
  have hstep1 : BoundaryStep (sessionPublicOps p) atom hist R₀ l₁ R₁ := by
    refine ⟨rfl, ?_, ?_⟩
    · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simpa [l₁, Label.action] using hat1
    · refine ⟨?_, ?_⟩
      · change BracketStep code owner j (R₀.stack owner.lane) (some (.beginSite ⟨j⟩ k a)) (j + 1) (R₁.stack owner.lane)
        simp only [R₀, R₁, Function.update_self]
        exact .beginSite hleaf rfl hEnter
      · intro l hl
        change Function.update st owner.lane _ l = Function.update st owner.lane _ l
        rw [Function.update_of_ne hl, Function.update_of_ne hl]
  have hstep2 : BoundaryStep (sessionPublicOps p) atom (hist ++ [l₁]) R₁ l₂ R₂ := by
    refine ⟨rfl, ?_, ?_⟩
    · refine ⟨?_, ⟨preds, ⟨tls, hreg, ?_⟩, ?_⟩, ?_⟩
      · change DrawAt cells.draws l₂ cells'.draws
        unfold DrawAt
        rw [show l₂.drawEvent = none from hdraw]
        exact hdraws
      · simpa only [List.length_append, List.length_singleton] using hsiteEff
      · rw [List.length_append, List.length_singleton]
        change atom.event (hist.length + 1) = some ⟨owner.lane, preds, siteAction ⟨k, a, v, j⟩⟩
        rw [hact]; exact hat2
      · intro _ _ _ h
        dsimp only [l₂] at h; cases h
    · refine ⟨?_, ?_⟩
      · change BracketStep code owner (j + 1) (R₁.stack owner.lane) (some (.returnSite ⟨k, a, v, j⟩))
          (j + 1) (R₂.stack owner.lane)
        simp only [R₁, R₂, Function.update_self]
        have hfin : FinishedFrom (code (.site k a)).body (.running (code (.site k a)).body.entry)
            (returnInputs ⟨k, a, v, j⟩) ((code (.site k a)).pack v) :=
          finishedFrom_entry_congr (hsite k a) (siteEntryCode_finished k a v j hbodySite)
        exact .returnSite hnotInit hnotCatch hfin hLeave hdrops
      · intro l hl
        change Function.update st owner.lane _ l = Function.update st owner.lane _ l
        rw [Function.update_of_ne hl, Function.update_of_ne hl]
  refine ⟨List.cons l₁ (List.cons l₂ List.nil), s', rfl, ?_, hTail, .cons hstep1 (.cons hstep2 (.nil _ _))⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨rfl, rfl, fun _ h => by cases h⟩
  · simp only [List.mem_singleton] at hl; subst hl
    exact ⟨rfl, rfl, fun _ h => by cases h⟩

/-- Replay `.catchWorker_parse_worker_entry_0` by pushing the child frame, replaying its quiet cursor
via `quiet_pairs_replay`, and returning `.Ok resVal` cleanly. -/
private theorem catchWorker_pair_replay {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {owner : Activation p} {tls : ThreadLocal p}
    {e : Entry sessionABI} (hleaf : e.resourceLeaf = false)
    (hsite : ∀ k a, code (.site k a) = siteEntryCode k a)
    {pub : HostState} {cells : CellState p}
    {st : ResourceId p .lane → List (Saved code p)}
    {parent : Option (Activation p)} {restStack : List (Saved code p)}
    {j : Nat}
    {ws : parse.WorkerState parse.Cursor} {prog0 prog1 : parse.Progress}
    {resVal : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) × nbe.Store × alloc.vec.Vec (Usize × Usize)}
    {qW : Cursor Generated.signature}
    {s s_end : CursorState (code e).body.Frame} {rest : List BindEvent}
    {hist : List (Label sessionABI p)}
    (hreg : cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    (hcur : QuietCursorOK tls qW)
    (heval : CursorEval (Body.SiteSource.catchWorkerCursor ws prog0 ()) qW (resVal, prog1))
    (hatBeg : atom.event hist.length = some ⟨owner.lane, [], .other⟩)
    (hatQuiet : ∀ i (hi : i < qW.length),
      atom.event (hist.length + 1 + 2 * i) = some ⟨owner.lane, [], .other⟩ ∧
      atom.event (hist.length + 1 + 2 * i + 1) = some ⟨owner.lane, [], siteAction (qW[i]'hi)⟩)
    (hatRet : atom.event (hist.length + 1 + 2 * qW.length) = some ⟨owner.lane, [], .other⟩)
    (hpref : BodyPrefix (code e).body s
      (.enter j .catchWorker_parse_worker_entry_0 (ws, prog0, ()) ::
       .leave ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok resVal, prog1), j⟩ :: rest) s_end) :
    ∃ (mid : List (Label sessionABI p)) (s' : CursorState (code e).body.Frame),
      mid.length = 2 * qW.length + 2 ∧
      (∀ l ∈ mid, (l.activation = owner ∨ l.activation = ⟨owner.lane, ⟨j⟩⟩) ∧
        l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code e).body s' rest s_end ∧
      BoundaryReplay (sessionPublicOps p) atom hist
        ⟨pub, cells, Function.update st owner.lane (⟨owner, parent, e, s, false, []⟩ :: restStack), j⟩
        mid
        ⟨pub, cells, Function.update st owner.lane (⟨owner, parent, e, s', false, []⟩ :: restStack), j + 1 + qW.length⟩ := by
  obtain ⟨g, hEnter, hAfterEnter⟩ := BodyPrefix.split_enter hpref
  obtain ⟨s', hLeave, hTail⟩ := BodyPrefix.split_leave hAfterEnter
  let k : Generated.Site := .catchWorker_parse_worker_entry_0
  let a : Generated.Arg k := (ws, prog0, ())
  let v : Generated.Reply k := (.Ok resVal, prog1)
  let childAct : Activation p := ⟨owner.lane, ⟨j⟩⟩
  let l₁ : Label sessionABI p := ⟨owner, .beginSite ⟨j⟩ k a⟩
  let l₂ : Label sessionABI p := ⟨owner, .returnSite ⟨k, a, v, j⟩⟩
  let R₀ : Resources code p :=
    ⟨pub, cells, Function.update st owner.lane (⟨owner, parent, e, s, false, []⟩ :: restStack), j⟩
  let parentWait : Saved code p := ⟨owner, parent, e, .waiting g j, false, []⟩
  let R₁ : Resources code p :=
    ⟨pub, cells, Function.update st owner.lane
      (Saved.start code childAct (some owner) (.site k a) :: parentWait :: restStack), j + 1⟩
  -- 1. beginSite
  have hstep1 : BoundaryStep (sessionPublicOps p) atom hist R₀ l₁ R₁ := by
    refine ⟨rfl, ?_, ?_⟩
    · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simpa [l₁, Label.action] using hatBeg
    · refine ⟨?_, ?_⟩
      · change BracketStep code owner j (R₀.stack owner.lane) (some (.beginSite ⟨j⟩ k a)) (j + 1) (R₁.stack owner.lane)
        simp only [R₀, R₁, Function.update_self]
        exact .beginSite hleaf rfl hEnter
      · intro l hl
        change Function.update st owner.lane _ l = Function.update st owner.lane _ l
        rw [Function.update_of_ne hl, Function.update_of_ne hl]
  -- 2. Build BodyPrefix for child body `code (.site k a)`
  have hChildEval0 : CursorEval (siteEntryCode (A := sessionABI) k a).body qW ((siteEntryCode (A := sessionABI) k a).pack v) := by
    change CursorEval (Body.bind (Body.SiteSource.catchWorkerCursor ws prog0 ()) (fun r => Body.lift (Result.ok (core.result.Result.Ok r.1, r.2))))
      qW (core.result.Result.Ok resVal, prog1)
    apply CursorEval.bind_nil heval
    exact CursorEval.lift rfl
  have hChildEval : (code (.site k a)).body.eval (code (.site k a)).body.entry qW =
      .ok ((code (.site k a)).pack v, List.nil) :=
    entryEval_congr (hsite k a) (by simpa only [List.append_nil] using hChildEval0 List.nil)
  obtain ⟨lastC, hprefC0, hdoneC⟩ := Body.finished_of_eval hChildEval
  have hprefC : BodyPrefix (code (.site k a)).body (.running (code (.site k a)).body.entry)
      (cursorEvents (reticket id (j + 1) qW)) (.running lastC) := by
    have hrt := BodyPrefix.retick hprefC0 id (j + 1)
    rw [retickEvents_cursorEvents] at hrt
    simpa [retickState] using hrt
  have hatQ' : ∀ i (hi : i < qW.length),
      atom.event ((hist ++ [l₁]).length + 2 * i) = some ⟨owner.lane, [], .other⟩ ∧
      atom.event ((hist ++ [l₁]).length + 2 * i + 1) = some ⟨owner.lane, [], siteAction (qW[i]'hi)⟩ := by
    intro i hi; simpa only [List.length_append, List.length_singleton] using hatQuiet i hi
  let Rbase : Resources code p := ⟨pub, cells, st, j + 1⟩
  obtain ⟨qLabels, sC, hqLen, hqProp, hprefEndC, hrepQ⟩ :=
    quiet_pairs_replay (atom := atom) (lane := owner.lane) (tls := tls) (owner := childAct) rfl
      (e := .site k a) rfl hsite (R := Rbase) hreg
      (parent := some owner) (restStack := parentWait :: restStack)
      (q := qW) (j := j + 1) (hist := hist ++ [l₁]) hatQ' hcur hprefC
  -- 3. returnSite
  let R₂ : Resources code p :=
    ⟨pub, cells, Function.update st owner.lane
      (⟨childAct, some owner, .site k a, sC, false, []⟩ :: parentWait :: restStack), j + 1 + qW.length⟩
  let R₃ : Resources code p :=
    ⟨pub, cells, Function.update st owner.lane (⟨owner, parent, e, s', false, []⟩ :: restStack), j + 1 + qW.length⟩
  have hstep2 : BoundaryStep (sessionPublicOps p) atom ((hist ++ [l₁]) ++ qLabels) R₂ l₂ R₃ := by
    refine ⟨rfl, ?_, ?_⟩
    · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by
        dsimp only [l₂] at h; cases h⟩
      have hlen : ((hist ++ [l₁]) ++ qLabels).length = hist.length + 1 + 2 * qW.length := by
        simp [hqLen]; omega
      rw [hlen]; exact hatRet
    · refine ⟨?_, ?_⟩
      · change BracketStep code owner (j + 1 + qW.length) (R₂.stack owner.lane)
          (some (.returnSite ⟨k, a, v, j⟩)) (j + 1 + qW.length) (R₃.stack owner.lane)
        simp only [R₂, R₃, Function.update_self]
        exact .returnSite rfl rfl ⟨lastC, hprefEndC, hdoneC⟩ hLeave rfl
      · intro l hl
        change Function.update st owner.lane _ l = Function.update st owner.lane _ l
        exact (Function.update_of_ne hl _ _).trans (Function.update_of_ne hl _ _).symm
  refine ⟨l₁ :: (qLabels ++ [l₂]), s', by simp [hqLen], ?_, hTail, .cons hstep1 (hrepQ.append (.cons hstep2 (.nil _ _)))⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hrest
  · exact ⟨.inl rfl, rfl, fun _ h => by cases h⟩
  · rcases List.mem_append.mp hrest with hq | hlast
    · obtain ⟨hact, hnabi, hndrop⟩ := hqProp l hq
      exact ⟨.inr hact, hnabi, hndrop⟩
    · simp only [List.mem_singleton] at hlast; subst hlast
      exact ⟨.inl rfl, rfl, fun _ h => by cases h⟩

/-! #### Concrete Heap / Channel / Lane lemmas for 1-worker flush replay -/

private theorem heap_createChannel_spec {p : Nat} (h : WorkerHeap p) (hfr : h.Fresh) (mk : MessageKind) :
    let res := h.createChannel mk
    let ch := res.1; let tx := res.2.1; let rx := res.2.2.1; let h' := res.2.2.2
    h'.Fresh ∧
    ch.serial = h.next .channel ∧
    tx.serial = h.next .endpoint ∧
    rx.serial = h.next .endpoint + 1 ∧
    h'.next .channel = h.next .channel + 1 ∧
    h'.next .endpoint = h.next .endpoint + 2 ∧
    h'.next .lane = h.next .lane ∧
    h'.read (WorkerHeap.endpoint mk .sender tx) = some ch ∧
    h'.read (WorkerHeap.endpoint mk .receiver rx) = some ch ∧
    h'.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], []⟩ ∧
    (∀ key : CellKey p (workerCells p),
      (key.kind ≠ .channel ∨ key.id.serial < h.next .channel) →
      (key.kind ≠ .endpoint ∨ key.id.serial < h.next .endpoint) →
      h'.read key = h.read key) := by
  dsimp only [WorkerHeap.createChannel]
  set ch := (h.allocate .channel (.fifo mk) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).1
  set h1 := (h.allocate .channel (.fifo mk) ⟨some ⟨h.next .endpoint + 1⟩, [⟨h.next .endpoint⟩], []⟩).2
  set tx := (h1.allocate .endpoint (.endpoint mk .sender) ch).1
  set h2 := (h1.allocate .endpoint (.endpoint mk .sender) ch).2
  set rx := (h2.allocate .endpoint (.endpoint mk .receiver) ch).1
  set h3 := (h2.allocate .endpoint (.endpoint mk .receiver) ch).2
  have hfr1 : h1.Fresh := Heap.allocate_fresh hfr _ _ _
  have hfr2 : h2.Fresh := Heap.allocate_fresh hfr1 _ _ _
  have hfr3 : h3.Fresh := Heap.allocate_fresh hfr2 _ _ _
  have hch_s : ch.serial = h.next .channel := rfl
  have h1_ch : h1.next .channel = h.next .channel + 1 := by simp [h1, Heap.allocate]
  have h1_ep : h1.next .endpoint = h.next .endpoint := by simp [h1, Heap.allocate]
  have h1_ln : h1.next .lane = h.next .lane := by simp [h1, Heap.allocate]
  have htx_s : tx.serial = h.next .endpoint := by simp [tx, Heap.allocate, h1_ep]
  have h2_ch : h2.next .channel = h.next .channel + 1 := by simp [h2, Heap.allocate, h1_ch]
  have h2_ep : h2.next .endpoint = h.next .endpoint + 1 := by simp [h2, Heap.allocate, h1_ep]
  have h2_ln : h2.next .lane = h.next .lane := by simp [h2, Heap.allocate, h1_ln]
  have hrx_s : rx.serial = h.next .endpoint + 1 := by simp [rx, Heap.allocate, h2_ep]
  have h3_ch : h3.next .channel = h.next .channel + 1 := by simp [h3, Heap.allocate, h2_ch]
  have h3_ep : h3.next .endpoint = h.next .endpoint + 2 := by simp [h3, Heap.allocate, h2_ep]
  have h3_ln : h3.next .lane = h.next .lane := by simp [h3, Heap.allocate, h2_ln]
  refine ⟨hfr3, hch_s, htx_s, hrx_s, h3_ch, h3_ep, h3_ln, ?_, ?_, ?_, ?_⟩
  · exact (Leap.EndStatement.Heap.read_allocate_away (.inr (by simp only [WorkerHeap.endpoint, h2_ep, htx_s]; omega))).trans
      (Heap.read_allocated h1 .endpoint (.endpoint mk .sender) ch)
  · exact Heap.read_allocated h2 .endpoint (.endpoint mk .receiver) ch
  · refine (Leap.EndStatement.Heap.read_allocate_away (.inl (fun heq => by cases heq))).trans
      ((Leap.EndStatement.Heap.read_allocate_away (.inl (fun heq => by cases heq))).trans ?_)
    have htx_eq : tx = ⟨h.next .endpoint⟩ := congrArg ResourceId.mk htx_s
    have hrx_eq : rx = ⟨h.next .endpoint + 1⟩ := congrArg ResourceId.mk hrx_s
    rw [htx_eq, hrx_eq]
    exact Heap.read_allocated h .channel (.fifo mk) _
  · intro key hkc hke
    refine (Leap.EndStatement.Heap.read_allocate_away (hke.imp Ne.symm (fun h => by rw [h2_ep]; omega))).trans ?_
    refine (Leap.EndStatement.Heap.read_allocate_away (hke.imp Ne.symm (fun h => by rw [h1_ep]; omega))).trans ?_
    exact Leap.EndStatement.Heap.read_allocate_away (hkc.imp Ne.symm (fun h => by omega))

private theorem heap_send_one {p : Nat} {h : WorkerHeap p} (hfr : h.Fresh)
    {mk : MessageKind} {ch : ResourceId p .channel} {tx rx : ResourceId p .endpoint}
    (htx : h.read (WorkerHeap.endpoint mk .sender tx) = some ch)
    (hfifo : h.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], []⟩)
    (pos : Nat) (v : mk.Msg) :
    ∃ h' : WorkerHeap p,
      h.send mk tx pos v = some (.ok (), h') ∧
      h'.Fresh ∧
      h'.next = h.next ∧
      h'.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], [⟨pos, v⟩]⟩ ∧
      (∀ key : CellKey p (workerCells p), (key.kind ≠ .channel ∨ key.id.serial ≠ ch.serial) → h'.read key = h.read key) := by
  have hrep : h.replace (WorkerHeap.fifo mk ch) ⟨some rx, [tx], [⟨pos, v⟩]⟩ =
      some (h.setEntry .channel ch (some ⟨.fifo mk, ⟨some rx, [tx], [⟨pos, v⟩]⟩⟩)) := by
    unfold Heap.replace; simp only [hfifo, Bind.bind, Option.bind, Pure.pure]; rfl
  refine ⟨_, ?_, Heap.replace_fresh hfr hrep, rfl, Heap.read_after_replace hrep, ?_⟩
  · unfold WorkerHeap.send Channel.send
    simp only [Bind.bind, Option.bind, htx, hfifo, guard, List.mem_singleton,
      ↓reduceIte, Option.isSome_some, List.nil_append, Pure.pure, hrep]
  · intro key haway
    classical
    unfold Heap.read
    simp [Heap.setEntry_away _ _ _ _ _ _ (haway.imp Ne.symm Ne.symm)]

private theorem heap_receive_one {p : Nat} {h : WorkerHeap p} (hfr : h.Fresh)
    {mk : MessageKind} {ch : ResourceId p .channel} {tx rx : ResourceId p .endpoint}
    {pos : Nat} {v : mk.Msg}
    (hrx : h.read (WorkerHeap.endpoint mk .receiver rx) = some ch)
    (hfifo : h.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], [⟨pos, v⟩]⟩) :
    ∃ h' : WorkerHeap p,
      h.receive mk rx = some (some ⟨pos, v⟩, h') ∧
      h'.Fresh ∧
      h'.next = h.next ∧
      h'.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], []⟩ ∧
      (∀ key : CellKey p (workerCells p), (key.kind ≠ .channel ∨ key.id.serial ≠ ch.serial) → h'.read key = h.read key) := by
  have hrep : h.replace (WorkerHeap.fifo mk ch) ⟨some rx, [tx], []⟩ =
      some (h.setEntry .channel ch (some ⟨.fifo mk, ⟨some rx, [tx], []⟩⟩)) := by
    unfold Heap.replace; simp only [hfifo, Bind.bind, Option.bind, Pure.pure]; rfl
  refine ⟨_, ?_, Heap.replace_fresh hfr hrep, rfl, Heap.read_after_replace hrep, ?_⟩
  · unfold WorkerHeap.receive Channel.receive
    simp only [Bind.bind, Option.bind, hrx, hfifo, ↓reduceIte, Pure.pure, hrep]
  · intro key haway
    classical
    unfold Heap.read
    simp [Heap.setEntry_away _ _ _ _ _ _ (haway.imp Ne.symm Ne.symm)]

private theorem heap_cloneSender_one {p : Nat} {h : WorkerHeap p} (hfr : h.Fresh)
    {mk : MessageKind} {ch : ResourceId p .channel} {tx rx : ResourceId p .endpoint}
    (htx : h.read (WorkerHeap.endpoint mk .sender tx) = some ch)
    (hfifo : h.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], []⟩)
    (htx_lt : tx.serial < h.next .endpoint) (hrx_lt : rx.serial < h.next .endpoint) :
    ∃ (fresh : ResourceId p .endpoint) (h' : WorkerHeap p),
      h.cloneSender mk tx = some (fresh, h') ∧
      h'.Fresh ∧
      (∀ key : CellKey p (workerCells p),
        (key.kind ≠ .endpoint ∨ key.id.serial < h.next .endpoint) →
        (key.kind ≠ .channel ∨ key.id.serial ≠ ch.serial) →
        h'.read key = h.read key) := by
  set fresh := (h.allocate .endpoint (.endpoint mk .sender) ch).1
  set h1 := (h.allocate .endpoint (.endpoint mk .sender) ch).2
  have hfresh_s : fresh.serial = h.next .endpoint := rfl
  have hfr1 : h1.Fresh := Heap.allocate_fresh hfr _ _ _
  have hne_tx : fresh ≠ tx := fun heq => by have := congrArg ResourceId.serial heq; omega
  have hne_rx : some rx ≠ some fresh := fun heq => by
    have := congrArg ResourceId.serial (Option.some.inj heq); omega
  have hc' : Channel.cloneSender ({ receiver := some rx, senders := [tx], queue := [] } : Channel p mk.Msg) tx fresh =
      some ⟨some rx, [fresh, tx], []⟩ := by
    unfold Channel.cloneSender; simp [hne_tx, hne_rx, guard]
  have hfifo1 : h1.read (WorkerHeap.fifo mk ch) = some ⟨some rx, [tx], []⟩ :=
    (Leap.EndStatement.Heap.read_allocate_away (.inl (fun heq => by cases heq))).trans hfifo
  have hrep : h1.replace (WorkerHeap.fifo mk ch) ⟨some rx, [fresh, tx], []⟩ =
      some (h1.setEntry .channel ch (some ⟨.fifo mk, ⟨some rx, [fresh, tx], []⟩⟩)) := by
    unfold Heap.replace; simp only [hfifo1, Bind.bind, Option.bind, Pure.pure]; rfl
  refine ⟨fresh, _, ?_, Heap.replace_fresh hfr1 hrep, ?_⟩
  · unfold WorkerHeap.cloneSender
    simp only [Bind.bind, Option.bind, htx, hfifo, Pure.pure]
    change (Channel.cloneSender ({ receiver := some rx, senders := [tx], queue := [] } : Channel p mk.Msg) tx fresh).bind
      (fun c' => (h1.replace (WorkerHeap.fifo mk ch) c').bind (fun updated => some (fresh, updated))) = _
    rw [hc']; simp only [Option.bind_some, hrep]
  · intro key hke hkc
    classical
    have hstep2 : (h1.setEntry .channel ch (some ⟨.fifo mk, ⟨some rx, [fresh, tx], []⟩⟩)).read key = h1.read key := by
      unfold Heap.read
      simp [Heap.setEntry_away _ _ _ _ _ _ (hkc.imp Ne.symm Ne.symm)]
    rw [hstep2]
    exact Leap.EndStatement.Heap.read_allocate_away (hke.imp Ne.symm (by omega))

private theorem heap_createLane_spec {p : Nat} {h : WorkerHeap p} (hfr : h.Fresh)
    {lane₀ : ResourceId p .lane} {tls₀ : ThreadLocal p}
    (hreg0 : h.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀) :
    let res := h.createLane
    let wLane := res.1; let h' := res.2
    wLane ≠ lane₀ ∧
    h'.Fresh ∧
    h'.next .channel = h.next .channel ∧
    h'.next .endpoint = h.next .endpoint ∧
    h'.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p) ∧
    h'.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ ∧
    (∀ key : CellKey p (workerCells p), key.kind ≠ .lane → h'.read key = h.read key) := by
  have hpres : h.entry .lane lane₀ ≠ none := by
    classical
    intro hnone
    unfold Heap.read at hreg0
    simp [hnone] at hreg0
  have hne : h.createLane.1 ≠ lane₀ := by
    intro heq
    apply hpres
    apply hfr
    rw [← heq]; exact Nat.le_refl _
  refine ⟨hne, Heap.allocate_fresh hfr _ _ _, by simp [WorkerHeap.createLane, Heap.allocate],
    by simp [WorkerHeap.createLane, Heap.allocate],
    Heap.read_allocated h .lane .threadLocal (ThreadLocal.initial p), ?_, ?_⟩
  · exact (Leap.EndStatement.Heap.read_allocate_away (.inr (fun heq => hne (by cases lane₀; simp [WorkerHeap.createLane, Heap.allocate] at heq ⊢; exact heq)))).trans hreg0
  · intro key hk
    exact Leap.EndStatement.Heap.read_allocate_away (.inl (Ne.symm hk))

private theorem stdMutex_entries_set_eq {p : Nat} (s : StdMutexState p)
    (m : Generated.MutexKind) (id : Nat) (v : Option (Mutex p m.Value)) :
    (s.set m id v).entries m id = v := by
  classical
  simp [StdMutexState.set]

private theorem stdMutex_entries_set_ne {p : Nat} (s : StdMutexState p)
    (m m' : Generated.MutexKind) (id id' : Nat) (v : Option (Mutex p m.Value))
    (hne : m' ≠ m ∨ id' ≠ id) :
    (s.set m id v).entries m' id' = s.entries m' id' := by
  classical
  unfold StdMutexState.set
  rcases hne with hm | hid
  · simp [hm]
  · by_cases hm : m' = m <;> simp [hm, hid]

private theorem extendAtom_of_split {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    {events pre post : List (AtomicEvent p)} {ev : AtomicEvent p} {pos : Nat}
    (heq : events = pre ++ ev :: post) (hpos : pos = n0 + pre.length) :
    (extendAtom atom n0 events).event pos = some ev := by
  subst heq hpos; exact extendAtom_event_at atom n0 pre ev post

private theorem extendAtom_quiet_of_split {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    {events pre post : List (AtomicEvent p)} {lane : ResourceId p .lane} {q : Cursor Generated.signature}
    {hlen : Nat} (heq : events = pre ++ (quietEvents lane q ++ post)) (hpos : hlen = n0 + pre.length) :
    ∀ i (hi : i < q.length),
      (extendAtom atom n0 events).event (hlen + 2 * i) = some ⟨lane, [], .other⟩ ∧
      (extendAtom atom n0 events).event (hlen + 2 * i + 1) = some ⟨lane, [], siteAction (q[i]'hi)⟩ := by
  subst heq hpos; rw [← List.append_assoc]; exact extendAtom_quietEvents atom n0 pre post lane q

private theorem extendAtom_of_mid_getElem {p : Nat} (atom : AtomicExecution p) (n0 : Nat)
    {events pre mid post : List (AtomicEvent p)} {k pos : Nat}
    (heq : events = pre ++ (mid ++ post)) (hk : k < mid.length) (hpos : pos = n0 + pre.length + k) :
    (extendAtom atom n0 events).event pos = some (mid[k]'hk) := by
  have hmid : mid = mid.take k ++ (mid[k]'hk) :: mid.drop (k + 1) := by
    have := List.take_append_drop k mid
    rw [List.drop_eq_getElem_cons hk] at this
    exact this.symm
  have hlen : (pre ++ mid.take k).length = pre.length + k := by
    rw [List.length_append, List.length_take]; omega
  have hev : events = (pre ++ mid.take k) ++ (mid[k]'hk) :: (mid.drop (k + 1) ++ post) := by
    rw [heq]
    calc pre ++ (mid ++ post)
      _ = pre ++ ((mid.take k ++ (mid[k]'hk) :: mid.drop (k + 1)) ++ post) := by rw [← hmid]
      _ = (pre ++ mid.take k) ++ ((mid[k]'hk) :: mid.drop (k + 1) ++ post) := by simp only [List.append_assoc]
      _ = (pre ++ mid.take k) ++ (mid[k]'hk) :: (mid.drop (k + 1) ++ post) := rfl
  exact extendAtom_of_split atom n0 hev (by rw [hlen]; omega)

private theorem flush_oneWorker_phase1_disp {p : Nat} {code : CodeTable sessionABI}
    (atom' : AtomicExecution p) (pub : HostState)
    (lane₀ wLane : ResourceId p .lane) (tls₀ : ThreadLocal p) (owner₀ : Activation p)
    (howner : owner₀.lane = lane₀)
    (siteCode : ∀ (k : Generated.Site) (a : Generated.Arg k), code (.site k a) = siteEntryCode k a)
    (inp : parse.Input) (st0 : ResourceId p .lane → List (Saved code p))
    (sC_pre' sC_disp : CursorState (code (.abi (.flush 0) inp)).body.Frame)
    (j2 : Nat) (hist1 : List (Label sessionABI p)) (base pos_unlock1 pos_send_task : Nat)
    (resTxId resRxId taskTxId taskRxId : ResourceId p .endpoint)
    (resTx : std.sync.mpsc.Sender WorkerValue) (resRx : std.sync.mpsc.Receiver WorkerValue)
    (taskTx : std.sync.mpsc.Sender parse.checkers.Task) (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (handleM : parse.checkers.Handle WorkerValue) (taskVal : parse.checkers.Task) (start : ThreadStart)
    (h0 h1 h2 h3 h4 : WorkerHeap p)
    (m0 m1 m2 m3 m4 : StdMutexState p)
    (cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 : CellState p)
    (hcs1 : cs1 = { cs0 with heap := h1 }) (hcs2 : cs2 = { cs1 with stdMutexes := m1 })
    (hcs3 : cs3 = { cs1 with stdMutexes := m2 }) (hcs4 : cs4 = { cs1 with stdMutexes := m3 })
    (hcs5 : cs5 = { cs4 with heap := h2 }) (hcs6 : cs6 = { cs4 with heap := h3 })
    (hcs7 : cs7 = { cs6 with heap := h4, threads := cs6.threads.set wLane.serial (some start) })
    (hcs8 : cs8 = { cs7 with stdMutexes := m4 })
    (hcs0_h : cs0.heap = h0) (hcs0_m : cs0.stdMutexes = m0)
    (hm0 : m0 = StdMutexState.empty)
    (hm1 : m1 = m0.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, none⟩))
    (hm2 : m2 = m1.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((lane₀, owner₀.ticket), false), false, none⟩))
    (hm3 : m3 = m2.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩))
    (hm4 : m4 = m3.alloc .handle resRx)
    (hm1_e : m1.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, none⟩)
    (hm2_e : m2.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((lane₀, owner₀.ticket), false), false, none⟩)
    (hm3_e : m3.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩)
    (hresTx : resTx = ⟨resTxId.serial⟩) (hresRx : resRx = ⟨resRxId.serial⟩)
    (htaskTx : taskTx = ⟨taskTxId.serial⟩) (htaskRx : taskRx = ⟨taskRxId.serial⟩)
    (hres : h0.createChannel .result = ((h0.createChannel .result).1, resTxId, resRxId, h1))
    (htask : h1.createChannel .task = ((h1.createChannel .task).1, taskTxId, taskRxId, h2))
    (hhandle : handleM = ⟨m3.nextId, resRx⟩)
    (hidle : idleEmpty = ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩)
    (hreg0 : h0.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hreg1 : h1.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hreg2 : h2.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hreg3 : h3.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hreg4 : h4.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hh3_send : h2.send .task taskTxId pos_send_task taskVal = some (.ok (), h3))
    (hwLane_c : h3.createLane = (wLane, h4))
    (hwLane_s : wLane.serial = h2.next .lane)
    (hhist1_len : hist1.length = base)
    (hposU : pos_unlock1 = base + 7)
    (hposS : pos_send_task = base + 11)
    (hatDisp : ∀ k, k < 18 → atom'.event (base + k) = some ⟨lane₀, [], .other⟩)
    (qDisp : Cursor Generated.signature)
    (hqDisp : qDisp =
      flushDispCursor resTx resRx taskTx taskRx idleEmpty handleM taskVal start (h2.next .lane))
    (hprefC_disp0 : BodyPrefix (code (.abi (.flush 0) inp)).body sC_pre'
      (cursorEvents (reticket id j2 qDisp)) sC_disp) :
    ∃ (labsDisp : List (Label sessionABI p)) (sD9 : CursorState (code (.abi (.flush 0) inp)).body.Frame),
      labsDisp.length = 18 ∧
      (∀ l ∈ labsDisp, l.activation = owner₀ ∧ l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code (.abi (.flush 0) inp)).body sD9 List.nil sC_disp ∧
      BoundaryReplay (sessionPublicOps p) atom' hist1
        ⟨pub, cs0, Function.update st0 lane₀ (List.cons ⟨owner₀, none, .abi (.flush 0) inp, sC_pre', false, []⟩ List.nil), j2⟩
        labsDisp
        ⟨pub, cs8, Function.update st0 lane₀ (List.cons ⟨owner₀, none, .abi (.flush 0) inp, sD9, false, []⟩ List.nil), j2 + 9⟩ := by
  cases owner₀ with | mk ol ot =>
  dsimp only at howner; subst howner
  dsimp only at hm2 hm2_e
  subst hqDisp hidle hresTx hresRx htaskTx htaskRx hcs1 hcs2 hcs3 hcs4 hcs5 hcs6 hcs7 hcs8
  dsimp only [flushDispCursor, reticket, id_eq, cursorEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hprefC_disp0
  obtain ⟨lD0, sD1, hlenD0, hpropD0, hprefD1, hrepD0⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := cs0) (cells' := { cs0 with heap := h1 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1) (preds := []) hprefC_disp0
    (by rw [hcs0_h]; exact hreg0) rfl rfl rfl rfl rfl rfl
    ⟨by rw [hcs0_h, hres], by rw [hcs0_h, hres], rfl⟩
    rfl
    (by rw [show hist1.length = base + 0 by omega]; exact hatDisp 0 (by omega))
    (by rw [show hist1.length + 1 = base + 1 by omega]; exact hatDisp 1 (by omega))
  obtain ⟨lD1, sD2, hlenD1, hpropD1, hprefD2, hrepD1⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs0 with heap := h1 }) (cells' := { cs0 with heap := h1, stdMutexes := m1 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1 ++ lD0) (preds := []) hprefD1
    hreg1 rfl rfl rfl rfl rfl rfl
    ⟨Or.inl ⟨rfl, by simp [hcs0_m, hm0, hm1, StdMutexState.empty]⟩, rfl⟩ rfl
    (by rw [show (hist1 ++ lD0).length = base + 2 by simp [hhist1_len, hlenD0]]; exact hatDisp 2 (by omega))
    (by rw [show (hist1 ++ lD0).length + 1 = base + 3 by simp [hhist1_len, hlenD0]]; exact hatDisp 3 (by omega))
  obtain ⟨lD2, sD3, hlenD2, hpropD2, hprefD3, hrepD2⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs0 with heap := h1, stdMutexes := m1 }) (cells' := { cs0 with heap := h1, stdMutexes := m2 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [.guard .idle 0])
    (hist := hist1 ++ lD0 ++ lD1) (preds := []) hprefD2
    hreg1 rfl rfl rfl rfl rfl rfl
    ⟨_, false, alloc.vec.Vec.new parse.checkers.Thread, _, hm1_e, rfl, rfl,
      by simp [hm2], rfl⟩ rfl
    (by rw [show (hist1 ++ lD0 ++ lD1).length = base + 4 by simp [hhist1_len, hlenD0, hlenD1]]; exact hatDisp 4 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1).length + 1 = base + 5 by simp [hhist1_len, hlenD0, hlenD1]]; exact hatDisp 5 (by omega))
  obtain ⟨lD3, sD4, hlenD3, hpropD3, hprefD4, hrepD3⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs0 with heap := h1, stdMutexes := m2 }) (cells' := { cs0 with heap := h1, stdMutexes := m3 })
    (st := st0) (parent := none) (restStack := []) (pdrops := [.guard .idle 0]) (pdrops' := [])
    (hist := hist1 ++ lD0 ++ lD1 ++ lD2) (preds := []) hprefD3
    hreg1 rfl rfl rfl rfl rfl rfl
    ⟨_, _, hm2_e, by
      have hpu : (hist1 ++ lD0 ++ lD1 ++ lD2).length + 1 = pos_unlock1 := by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hposU]
      rw [hpu]; simp [Mutex.release, guard, Option.bind_some]; rfl,
      by simp [hm3], rfl⟩
    ⟨⟨[], [], rfl, rfl⟩, fun h => by cases h⟩
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2).length = base + 6 by simp [hhist1_len, hlenD0, hlenD1, hlenD2]]; exact hatDisp 6 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2).length + 1 = base + 7 by simp [hhist1_len, hlenD0, hlenD1, hlenD2]]; exact hatDisp 7 (by omega))
  obtain ⟨lD4, sD5, hlenD4, hpropD4, hprefD5, hrepD4⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs0 with heap := h1, stdMutexes := m3 }) (cells' := { cs0 with stdMutexes := m3, heap := h2 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3) (preds := []) hprefD4
    hreg1 rfl rfl rfl rfl rfl rfl
    ⟨by rw [htask], by rw [htask], rfl⟩
    rfl
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3).length = base + 8 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3]]; exact hatDisp 8 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3).length + 1 = base + 9 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3]]; exact hatDisp 9 (by omega))
  obtain ⟨lD5, sD6, hlenD5, hpropD5, hprefD6, hrepD5⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs0 with stdMutexes := m3, heap := h2 }) (cells' := { cs0 with stdMutexes := m3, heap := h3 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4) (preds := []) hprefD5
    hreg2 rfl rfl rfl rfl rfl rfl
    ⟨.ok (), h3, by
      have hps : (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4).length + 1 = pos_send_task := by
        simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hposS]
      rw [hps]; exact hh3_send, trivial, rfl, rfl⟩ rfl
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4).length = base + 10 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4]]; exact hatDisp 10 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4).length + 1 = base + 11 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4]]; exact hatDisp 11 (by omega))
  obtain ⟨lD6, sD7, hlenD6, hpropD6, hprefD7, hrepD6⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs0 with stdMutexes := m3, heap := h3 }) (cells' := { cs0 with stdMutexes := m3, heap := h3 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5) (preds := []) hprefD6
    hreg3 rfl rfl rfl rfl rfl rfl
    ⟨Or.inl ⟨rfl, by simp [hm3_e]⟩, rfl⟩ rfl
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5).length = base + 12 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5]]; exact hatDisp 12 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5).length + 1 = base + 13 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5]]; exact hatDisp 13 (by omega))
  obtain ⟨lD7, sD8, hlenD7, hpropD7, hprefD8, hrepD7⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub)
    (cells := { cs0 with stdMutexes := m3, heap := h3 })
    (cells' := { cs0 with stdMutexes := m3, heap := h4, threads := cs0.threads.set wLane.serial (some start) })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6) (preds := []) hprefD7
    hreg3 rfl rfl rfl rfl rfl rfl
    (by refine ⟨?_, ?_, rfl⟩
        · dsimp only
          rw [hwLane_c, hwLane_s]
        · change { cs0 with stdMutexes := m3, heap := h4, threads := cs0.threads.set wLane.serial (some start) } =
            { cs0 with stdMutexes := m3, heap := (h3.createLane).2, threads := cs0.threads.set (h3.createLane).1.serial (some start) }
          rw [hwLane_c])
    rfl
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6).length = base + 14 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5, hlenD6]]; exact hatDisp 14 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6).length + 1 = base + 15 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5, hlenD6]]; exact hatDisp 15 (by omega))
  obtain ⟨lD8, sD9, hlenD8, hpropD8, hprefD9, hrepD8⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub)
    (cells := { cs0 with stdMutexes := m3, heap := h4, threads := cs0.threads.set wLane.serial (some start) })
    (cells' := { cs0 with heap := h4, threads := cs0.threads.set wLane.serial (some start), stdMutexes := m4 })
    (st := st0) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6 ++ lD7) (preds := []) hprefD8
    hreg4 rfl rfl rfl rfl rfl rfl
    ⟨by rw [hhandle], by simp [hm4], rfl⟩ rfl
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6 ++ lD7).length = base + 16 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5, hlenD6, hlenD7]]; exact hatDisp 16 (by omega))
    (by rw [show (hist1 ++ lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6 ++ lD7).length + 1 = base + 17 by simp [hhist1_len, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5, hlenD6, hlenD7]]; exact hatDisp 17 (by omega))
  let labsDisp := lD0 ++ lD1 ++ lD2 ++ lD3 ++ lD4 ++ lD5 ++ lD6 ++ lD7 ++ lD8
  refine ⟨labsDisp, sD9, by simp [labsDisp, hlenD0, hlenD1, hlenD2, hlenD3, hlenD4, hlenD5, hlenD6, hlenD7, hlenD8], ?_, hprefD9, ?_⟩
  · intro l hl
    simp only [labsDisp, List.mem_append] at hl
    rcases hl with (((((((hl | hl) | hl) | hl) | hl) | hl) | hl) | hl) | hl
    · exact hpropD0 l hl
    · exact hpropD1 l hl
    · exact hpropD2 l hl
    · exact hpropD3 l hl
    · exact hpropD4 l hl
    · exact hpropD5 l hl
    · exact hpropD6 l hl
    · exact hpropD7 l hl
    · exact hpropD8 l hl
  · have h := hrepD0.append (hrepD1.append (hrepD2.append (hrepD3.append (hrepD4.append (hrepD5.append (hrepD6.append (hrepD7.append hrepD8)))))))
    simpa only [labsDisp, Nat.add_assoc, List.append_assoc] using h
private theorem flush_oneWorker_phase2_wpost {p : Nat} {code : CodeTable sessionABI}
    (atom' : AtomicExecution p) (pub : HostState)
    (wLane : ResourceId p .lane) (ownerW : Activation p) (hownerW : ownerW.lane = wLane)
    (siteCode : ∀ (k : Generated.Site) (a : Generated.Arg k), code (.site k a) = siteEntryCode k a)
    (start : ThreadStart) (st1 : ResourceId p .lane → List (Saved code p))
    (sW2 sW_end : CursorState (code (.thread start)).body.Frame)
    (jWpost : Nat) (histW2 : List (Label sessionABI p)) (wbase pos_unlock1 pos_send_res : Nat)
    (taskTxId taskTxCloneId resTxId : ResourceId p .endpoint)
    (taskTx taskTxClone : std.sync.mpsc.Sender parse.checkers.Task)
    (resTx : std.sync.mpsc.Sender WorkerValue) (workerRes : WorkerValue)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (idlePushed : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread))
    (h5 h6 h7 : WorkerHeap p) (m4 m5 m6 : StdMutexState p)
    (cs10 cs11 cs12 cs13 cs14 : CellState p)
    (hcs10_h : cs10.heap = h5) (hcs10_m : cs10.stdMutexes = m4)
    (hcs11 : cs11 = { cs10 with stdMutexes := m5 })
    (hcs12 : cs12 = { cs11 with heap := h6 })
    (hcs13 : cs13 = { cs12 with stdMutexes := m6 })
    (hcs14 : cs14 = { cs13 with heap := h7 })
    (hm4_eIdle : m4.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩)
    (hm5 : m5 = m4.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((wLane, ownerW.ticket), false), false, some pos_unlock1⟩))
    (hm5_eIdle : m5.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((wLane, ownerW.ticket), false), false, some pos_unlock1⟩)
    (hm6 : m6 = m5.set .idle 0 (some ⟨idlePushed.val, none, false, some (wbase + 7)⟩))
    (htaskTx : taskTx = ⟨taskTxId.serial⟩) (htaskTxClone : taskTxClone = ⟨taskTxCloneId.serial⟩)
    (hresTx : resTx = ⟨resTxId.serial⟩)
    (hidle : idleEmpty = ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩)
    (hidleP : idlePushed = ⟨0, alloc.vec.Vec.from [taskTxClone] (singleton_len_le_usize taskTxClone)⟩)
    (hh5_regW : h5.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p))
    (hh6_regW : h6.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p))
    (hh6_clone : h5.cloneSender .task taskTxId = some (taskTxCloneId, h6))
    (hh7_send : h6.send .result resTxId pos_send_res workerRes = some (.ok (), h7))
    (hlenW2 : histW2.length = wbase) (hposR : pos_send_res = wbase + 9)
    (hatWPost : ∀ k (hk : k < 10), atom'.event (wbase + k) = some
      (([⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [pos_unlock1], .other⟩,
         ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩,
         ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩] : List (AtomicEvent p))[k]'hk))
    (qWPost : Cursor Generated.signature)
    (hqWPost : qWPost =
      List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, jWpost⟩
      (List.cons ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, jWpost + 1⟩
      (List.cons ⟨.senderClone .task, taskTx, taskTxClone, jWpost + 2⟩
      (List.cons ⟨.mutexUnlock .idle, idlePushed, (), jWpost + 3⟩
      (List.cons ⟨.send .result, (resTx, workerRes), .Ok (), jWpost + 4⟩ List.nil)))))
    (hprefW2 : BodyPrefix (code (.thread start)).body sW2 (cursorEvents qWPost) sW_end) :
    ∃ (labsWPost : List (Label sessionABI p)) (sW7 : CursorState (code (.thread start)).body.Frame),
      labsWPost.length = 10 ∧
      (∀ l ∈ labsWPost, l.activation = ownerW ∧ l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      BoundaryReplay (sessionPublicOps p) atom' histW2
        ⟨pub, cs10, Function.update st1 wLane (List.cons ⟨ownerW, none, .thread start, sW2, false, []⟩ List.nil), jWpost⟩
        labsWPost
        ⟨pub, cs14, Function.update st1 wLane (List.cons ⟨ownerW, none, .thread start, sW7, false, []⟩ List.nil), jWpost + 5⟩ := by
  cases ownerW with | mk ol ot =>
  dsimp only at hownerW; subst hownerW
  subst hqWPost hidle hidleP htaskTx htaskTxClone hresTx hcs11 hcs12 hcs13 hcs14
  dsimp only at hm5_eIdle hm6
  dsimp only [cursorEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hprefW2
  obtain ⟨lW2, sW3, hlenW2', hpropW2, hprefW3, hrepW2⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := ThreadLocal.initial p)
    (e := .thread start) rfl siteCode (pub := pub) (cells := cs10) (cells' := cs10)
    (st := st1) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := histW2) (preds := []) hprefW2
    (by rw [hcs10_h]; exact hh5_regW) rfl rfl rfl rfl rfl rfl
    ⟨Or.inl ⟨rfl, by cases cs10; dsimp only at hcs10_m; subst hcs10_m; simp [hm4_eIdle]⟩, rfl⟩ rfl
    (by rw [show histW2.length = wbase + 0 by omega]; exact hatWPost 0 (by omega))
    (by rw [show histW2.length + 1 = wbase + 1 by omega]; exact hatWPost 1 (by omega))
  obtain ⟨lW3, sW4, hlenW3, hpropW3, hprefW4, hrepW3⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := ThreadLocal.initial p)
    (e := .thread start) rfl siteCode (pub := pub) (cells := cs10) (cells' := { cs10 with stdMutexes := m5 })
    (st := st1) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [.guard .idle 0])
    (hist := histW2 ++ lW2) (preds := [pos_unlock1]) hprefW3
    (by rw [hcs10_h]; exact hh5_regW) rfl rfl rfl rfl rfl rfl
    ⟨_, false, alloc.vec.Vec.new parse.checkers.Thread, _, by rw [hcs10_m]; exact hm4_eIdle, rfl, rfl,
      by simp [hcs10_m, hm5], rfl⟩ rfl
    (by rw [show (histW2 ++ lW2).length = wbase + 2 by simp [hlenW2, hlenW2']]; exact hatWPost 2 (by omega))
    (by rw [show (histW2 ++ lW2).length + 1 = wbase + 3 by simp [hlenW2, hlenW2']]; exact hatWPost 3 (by omega))
  obtain ⟨lW4, sW5, hlenW4, hpropW4, hprefW5, hrepW4⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := ThreadLocal.initial p)
    (e := .thread start) rfl siteCode (pub := pub) (cells := { cs10 with stdMutexes := m5 }) (cells' := { cs10 with stdMutexes := m5, heap := h6 })
    (st := st1) (parent := none) (restStack := []) (pdrops := [.guard .idle 0]) (pdrops' := [.guard .idle 0])
    (hist := histW2 ++ lW2 ++ lW3) (preds := []) hprefW4
    (by rw [hcs10_h]; exact hh5_regW) rfl rfl rfl rfl rfl rfl
    ⟨taskTxCloneId, h6, by rw [hcs10_h]; exact hh6_clone, rfl, rfl, rfl⟩ rfl
    (by rw [show (histW2 ++ lW2 ++ lW3).length = wbase + 4 by simp [hlenW2, hlenW2', hlenW3]]; exact hatWPost 4 (by omega))
    (by rw [show (histW2 ++ lW2 ++ lW3).length + 1 = wbase + 5 by simp [hlenW2, hlenW2', hlenW3]]; exact hatWPost 5 (by omega))
  obtain ⟨lW5, sW6, hlenW5, hpropW5, hprefW6, hrepW5⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := ThreadLocal.initial p)
    (e := .thread start) rfl siteCode (pub := pub) (cells := { cs10 with stdMutexes := m5, heap := h6 }) (cells' := { cs10 with heap := h6, stdMutexes := m6 })
    (st := st1) (parent := none) (restStack := []) (pdrops := [.guard .idle 0]) (pdrops' := [])
    (hist := histW2 ++ lW2 ++ lW3 ++ lW4) (preds := []) hprefW5
    hh6_regW rfl rfl rfl rfl rfl rfl
    ⟨_, _, hm5_eIdle, by
      have hposU2 : (histW2 ++ lW2 ++ lW3 ++ lW4).length + 1 = wbase + 7 := by simp [hlenW2, hlenW2', hlenW3, hlenW4]
      rw [hposU2]; simp [Mutex.release, guard, Option.bind_some]; rfl,
      by simp [hm6], rfl⟩
    ⟨⟨[], [], rfl, rfl⟩, fun h => by cases h⟩
    (by rw [show (histW2 ++ lW2 ++ lW3 ++ lW4).length = wbase + 6 by simp [hlenW2, hlenW2', hlenW3, hlenW4]]; exact hatWPost 6 (by omega))
    (by rw [show (histW2 ++ lW2 ++ lW3 ++ lW4).length + 1 = wbase + 7 by simp [hlenW2, hlenW2', hlenW3, hlenW4]]; exact hatWPost 7 (by omega))
  obtain ⟨lW6, sW7, hlenW6, hpropW6, _, hrepW6⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := ThreadLocal.initial p)
    (e := .thread start) rfl siteCode (pub := pub) (cells := { cs10 with heap := h6, stdMutexes := m6 }) (cells' := { cs10 with stdMutexes := m6, heap := h7 })
    (st := st1) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := histW2 ++ lW2 ++ lW3 ++ lW4 ++ lW5) (preds := []) hprefW6
    hh6_regW rfl rfl rfl rfl rfl rfl
    ⟨.ok (), h7, by
      have hpr : (histW2 ++ lW2 ++ lW3 ++ lW4 ++ lW5).length + 1 = pos_send_res := by
        simp [hlenW2, hlenW2', hlenW3, hlenW4, hlenW5, hposR]
      rw [hpr]; exact hh7_send, trivial, rfl, rfl⟩ rfl
    (by rw [show (histW2 ++ lW2 ++ lW3 ++ lW4 ++ lW5).length = wbase + 8 by simp [hlenW2, hlenW2', hlenW3, hlenW4, hlenW5]]; exact hatWPost 8 (by omega))
    (by rw [show (histW2 ++ lW2 ++ lW3 ++ lW4 ++ lW5).length + 1 = wbase + 9 by simp [hlenW2, hlenW2', hlenW3, hlenW4, hlenW5]]; exact hatWPost 9 (by omega))
  let labsWPost := lW2 ++ lW3 ++ lW4 ++ lW5 ++ lW6
  refine ⟨labsWPost, sW7, by simp [labsWPost, hlenW2', hlenW3, hlenW4, hlenW5, hlenW6], ?_, ?_⟩
  · intro l hl
    simp only [labsWPost, List.mem_append] at hl
    rcases hl with (((hl | hl) | hl) | hl) | hl
    · exact hpropW2 l hl
    · exact hpropW3 l hl
    · exact hpropW4 l hl
    · exact hpropW5 l hl
    · exact hpropW6 l hl
  · have h := hrepW2.append (hrepW3.append (hrepW4.append (hrepW5.append hrepW6)))
    simpa only [labsWPost, Nat.add_assoc, List.append_assoc] using h

private theorem flush_oneWorker_phase3_end {p : Nat} {code : CodeTable sessionABI}
    (atom' : AtomicExecution p) (pub post : HostState)
    (lane₀ : ResourceId p .lane) (tls₀ : ThreadLocal p) (owner₀ : Activation p) (howner : owner₀.lane = lane₀)
    (siteCode : ∀ (k : Generated.Site) (a : Generated.Arg k), code (.site k a) = siteEntryCode k a)
    (inp inpFinal : parse.Input) (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (st2 : ResourceId p .lane → List (Saved code p))
    (sD9 sC_wait sC_post : CursorState (code (.abi (.flush 0) inp)).body.Frame)
    (lastC : (code (.abi (.flush 0) inp)).body.Frame)
    (j3 j4 : Nat) (histWEnd : List (Label sessionABI p)) (wbase pos_send_res : Nat)
    (resRxId : ResourceId p .endpoint) (resRx : std.sync.mpsc.Receiver WorkerValue)
    (handleM : parse.checkers.Handle WorkerValue) (workerRes : WorkerValue)
    (h7 h8 : WorkerHeap p) (m6 m7 : StdMutexState p) (cs14 cs15 cs16 : CellState p)
    (qWait qPost : Cursor Generated.signature)
    (hcs14_h : cs14.heap = h7) (hcs14_m : cs14.stdMutexes = m6)
    (hcs15 : cs15 = { cs14 with stdMutexes := m7 })
    (hcs16 : cs16 = { cs15 with heap := h8 })
    (hm6_eH : m6.entries .handle 0 = some ⟨resRx, none, false, none⟩)
    (hm7 : m7 = m6.set .handle 0 none)
    (hresRx : resRx = ⟨resRxId.serial⟩) (hhandle : handleM = ⟨0, resRx⟩)
    (hreg7 : h7.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hreg8 : h8.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hh8_recv : h7.receive .result resRxId = some (some ⟨pos_send_res, workerRes⟩, h8))
    (hj4 : j4 = j3 + 2)
    (hlenWEnd : histWEnd.length = wbase + 10)
    (hleave : sessionLeaveState pub (.flush 0) inp retFinal inpFinal = some post)
    (hqPost : QuietCursorOK tls₀ qPost)
    (hst2_eq : Function.update st2 lane₀ (List.cons ⟨owner₀, none, .abi (.flush 0) inp, sD9, false, []⟩ List.nil) = st2)
    (hqWait : qWait = List.cons ⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩
      (List.cons ⟨.recv .result, resRx, .Ok workerRes, 0⟩ List.nil))
    (hprefC_wait0 : BodyPrefix (code (.abi (.flush 0) inp)).body sD9 (cursorEvents (reticket id j3 qWait)) sC_wait)
    (hprefC_post : BodyPrefix (code (.abi (.flush 0) inp)).body sC_wait (cursorEvents (reticket id j4 qPost)) sC_post)
    (hdoneC : sC_post = .running lastC ∧ (code (.abi (.flush 0) inp)).body.next lastC = .done ((code (.abi (.flush 0) inp)).pack ⟨retFinal, inpFinal⟩))
    (hatWait : ∀ k (hk : k < 4), atom'.event (wbase + 10 + k) = some
      (([⟨lane₀, [], .other⟩, ⟨lane₀, [], .other⟩, ⟨lane₀, [], .other⟩, ⟨lane₀, [pos_send_res], .other⟩] : List (AtomicEvent p))[k]'hk))
    (hatPost : ∀ i (hi : i < qPost.length),
      atom'.event (wbase + 14 + 2 * i) = some ⟨lane₀, [], .other⟩ ∧
      atom'.event (wbase + 14 + 2 * i + 1) = some ⟨lane₀, [], siteAction (qPost[i]'hi)⟩)
    (hatLeave : atom'.event (wbase + 14 + 2 * qPost.length) = some ⟨lane₀, [], .other⟩) :
    let l_leave : Label sessionABI p := ⟨owner₀, .leaveABI (.flush 0) inp retFinal inpFinal⟩
    let R_final : Resources code p := ⟨post, cs16, Function.update st2 lane₀ List.nil, j4 + qPost.length⟩
    ∃ labsEnd : List (Label sessionABI p),
      (∀ l ∈ labsEnd, l.activation = owner₀ ∧ l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      BoundaryReplay (sessionPublicOps p) atom' histWEnd ⟨pub, cs14, st2, j3⟩ (labsEnd ++ [l_leave]) R_final := by
  cases owner₀ with | mk ol ot =>
  dsimp only at howner; subst howner
  subst hqWait hresRx hhandle hj4 hcs15 hcs16
  rcases hdoneC with ⟨hsC_post_eq, hdoneC⟩
  subst hsC_post_eq
  dsimp only [reticket, id_eq, cursorEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hprefC_wait0
  obtain ⟨lC0, sC1, hlenC0, hpropC0, hprefC1, hrepC0⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := cs14) (cells' := { cs14 with stdMutexes := m7 })
    (st := st2) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := histWEnd) (preds := []) hprefC_wait0
    (by rw [hcs14_h]; exact hreg7) rfl rfl rfl rfl rfl rfl
    ⟨_, by rw [hcs14_m]; exact hm6_eH, rfl, rfl, by simp [hcs14_m, hm7], rfl⟩ rfl
    (by rw [show histWEnd.length = wbase + 10 + 0 by omega]; exact hatWait 0 (by omega))
    (by rw [show histWEnd.length + 1 = wbase + 10 + 1 by omega]; exact hatWait 1 (by omega))
  obtain ⟨lC1, sC2, hlenC1, hpropC1, hprefC2, hrepC1⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ot⟩) (tls := tls₀)
    (e := .abi (.flush 0) inp) rfl siteCode (pub := pub) (cells := { cs14 with stdMutexes := m7 }) (cells' := { cs14 with stdMutexes := m7, heap := h8 })
    (st := st2) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := histWEnd ++ lC0) (preds := [pos_send_res]) hprefC1
    (by rw [hcs14_h]; exact hreg7) rfl rfl rfl rfl rfl rfl
    ⟨some ⟨pos_send_res, workerRes⟩, h8, by rw [hcs14_h]; exact hh8_recv, ⟨rfl, rfl⟩, rfl⟩ rfl
    (by rw [show (histWEnd ++ lC0).length = wbase + 10 + 2 by simp [hlenWEnd, hlenC0]]; exact hatWait 2 (by omega))
    (by rw [show (histWEnd ++ lC0).length + 1 = wbase + 10 + 3 by simp [hlenWEnd, hlenC0]]; exact hatWait 3 (by omega))
  have hprefC_post0 : BodyPrefix (code (.abi (.flush 0) inp)).body sC2
      (cursorEvents (reticket id (j3 + 2) qPost)) (.running lastC) := by
    have h := BodyPrefix.trans hprefC2 hprefC_post
    simpa only [List.append_eq, List.map_nil, List.flatten_nil, List.nil_append] using h
  let R_postBase : Resources code p := ⟨pub, { cs14 with stdMutexes := m7, heap := h8 }, st2, j3 + 2⟩
  have hlenC01 : (histWEnd ++ lC0 ++ lC1).length = wbase + 14 := by simp [hlenWEnd, hlenC0, hlenC1]
  obtain ⟨labsPost, sC_final, hlenPost, hpropPost, hprefPostEnd, hrepPost⟩ :=
    quiet_pairs_replay (atom := atom') (lane := ol) (tls := tls₀) (owner := ⟨ol, ot⟩) rfl
      (e := .abi (.flush 0) inp) rfl siteCode (R := R_postBase) hreg8
      (parent := none) (restStack := [])
      (q := qPost) (j := j3 + 2) (hist := histWEnd ++ lC0 ++ lC1)
      (by intro i hi; rw [hlenC01]; exact hatPost i hi) hqPost hprefC_post0
  let l_leave : Label sessionABI p := ⟨⟨ol, ot⟩, .leaveABI (.flush 0) inp retFinal inpFinal⟩
  let R_beforeLeave : Resources code p :=
    ⟨pub, { cs14 with stdMutexes := m7, heap := h8 }, Function.update st2 ol (List.cons ⟨⟨ol, ot⟩, none, .abi (.flush 0) inp, sC_final, false, []⟩ List.nil), j3 + 2 + qPost.length⟩
  let R_final : Resources code p := ⟨post, { cs14 with stdMutexes := m7, heap := h8 }, Function.update st2 ol List.nil, j3 + 2 + qPost.length⟩
  have hstepLeave : BoundaryStep (sessionPublicOps p) atom' ((histWEnd ++ lC0 ++ lC1) ++ labsPost) R_beforeLeave l_leave R_final := by
    refine ⟨hleave, ?_, ?_⟩
    · refine ⟨rfl, ⟨[], ⟨tls₀, hreg8, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simpa only [l_leave, Label.action] using (by rw [show ((histWEnd ++ lC0 ++ lC1) ++ labsPost).length = wbase + 14 + 2 * qPost.length by rw [List.length_append, hlenC01, hlenPost]]; exact hatLeave)
    · refine ⟨?_, fun l hl => by
        change Function.update st2 ol _ l = Function.update st2 ol _ l
        exact (Function.update_of_ne hl _ _).trans (Function.update_of_ne hl _ _).symm⟩
      change BracketStep code ⟨ol, ot⟩ (j3 + 2 + qPost.length) (Function.update st2 ol _ ol)
        (some (.leave (.flush 0) inp retFinal inpFinal)) (j3 + 2 + qPost.length) (Function.update st2 ol _ ol)
      rw [Function.update_self, Function.update_self]
      exact .leave ⟨lastC, hprefPostEnd, hdoneC⟩
  refine ⟨lC0 ++ lC1 ++ labsPost, ?_, ?_⟩
  · intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hpropC0 l hl
    · exact hpropC1 l hl
    · exact hpropPost l hl
  · have hC01 := hrepC0.append hrepC1
    have hC012 := hC01.append (by simpa only [List.append_assoc] using hrepPost)
    have hC0123 := hC012.append (.cons (by simpa only [List.append_assoc] using hstepLeave) (.nil _ _))
    rw [hst2_eq] at hC0123
    simpa only [List.append_assoc] using hC0123

private theorem flush_oneWorker_phase2_w01 {p : Nat} {code : CodeTable sessionABI}
    (atom' : AtomicExecution p) (pub : HostState)
    (wLane : ResourceId p .lane) (ownerW : Activation p) (hownerW : ownerW.lane = wLane)
    (siteCode : ∀ (k : Generated.Site) (a : Generated.Arg k), code (.site k a) = siteEntryCode k a)
    (start : ThreadStart) (st1 : ResourceId p .lane → List (Saved code p))
    (hst1_w : st1 wLane = [])
    (sW_end : CursorState (code (.thread start)).body.Frame)
    (jW : Nat) (histAfterDisp : List (Label sessionABI p)) (base pos_unlock1 pos_send_task wbase pos_send_res : Nat)
    (taskRxId taskTxId taskTxCloneId resTxId : ResourceId p .endpoint)
    (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (taskTx taskTxClone : std.sync.mpsc.Sender parse.checkers.Task)
    (resTx : std.sync.mpsc.Sender WorkerValue) (taskVal : parse.checkers.Task) (workerRes : WorkerValue)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (idlePushed : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread))
    (ws : parse.WorkerState parse.Cursor) (prog0 : parse.Progress)
    (r1 : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic))
    (store1 : nbe.Store) (covered1 : alloc.vec.Vec (Usize × Usize)) (prog1 : parse.Progress)
    (h4 h5 h6 h7 : WorkerHeap p) (m4 m5 m6 : StdMutexState p)
    (cs8 cs9 cs10 cs11 cs12 cs13 cs14 : CellState p)
    (hcs8_h : cs8.heap = h4) (hcs8_t : cs8.threads.pending wLane.serial = some start) (hcs8_m : cs8.stdMutexes = m4)
    (hcs9 : cs9 = { cs8 with threads := cs8.threads.set wLane.serial none })
    (hcs10 : cs10 = { cs9 with heap := h5 })
    (hcs11 : cs11 = { cs10 with stdMutexes := m5 })
    (hcs12 : cs12 = { cs11 with heap := h6 })
    (hcs13 : cs13 = { cs12 with stdMutexes := m6 })
    (hcs14 : cs14 = { cs13 with heap := h7 })
    (hm4_eIdle : m4.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩)
    (hm5 : m5 = m4.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((wLane, ownerW.ticket), false), false, some pos_unlock1⟩))
    (hm5_eIdle : m5.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((wLane, ownerW.ticket), false), false, some pos_unlock1⟩)
    (hm6 : m6 = m5.set .idle 0 (some ⟨idlePushed.val, none, false, some (wbase + 7)⟩))
    (hidle : idleEmpty = ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩)
    (hidleP : idlePushed = ⟨0, alloc.vec.Vec.from [taskTxClone] (singleton_len_le_usize taskTxClone)⟩)
    (htaskRx : taskRx = ⟨taskRxId.serial⟩) (htaskTx : taskTx = ⟨taskTxId.serial⟩)
    (htaskTxClone : taskTxClone = ⟨taskTxCloneId.serial⟩) (hresTx : resTx = ⟨resTxId.serial⟩)
    (howner_tk : ownerW.ticket = ⟨jW⟩)
    (hh4_regW : h4.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p))
    (hh5_recv : h4.receive .task taskRxId = some (some ⟨pos_send_task, taskVal⟩, h5))
    (hh5_regW : h5.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p))
    (hh6_clone : h5.cloneSender .task taskTxId = some (taskTxCloneId, h6))
    (hh6_regW : h6.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p))
    (hh7_send : h6.send .result resTxId pos_send_res workerRes = some (.ok (), h7))
    (qW : Cursor Generated.signature)
    (hlenAfterDisp : histAfterDisp.length = base + 18)
    (hwbase : wbase = base + 23 + 2 * qW.length)
    (hposR : pos_send_res = wbase + 9)
    (hqW : QuietCursorOK (ThreadLocal.initial p) qW)
    (hevalW : CursorEval (Body.SiteSource.catchWorkerCursor ws prog0 ()) qW ((r1, store1, covered1), prog1))
    (q7 : Cursor Generated.signature)
    (hq7 : q7 =
      List.cons ⟨.recv .task, taskRx, .Ok taskVal, 0⟩
      (List.cons ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩
      (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩
      (List.cons ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩
      (List.cons ⟨.senderClone .task, taskTx, taskTxClone, 0⟩
      (List.cons ⟨.mutexUnlock .idle, idlePushed, (), 0⟩
      (List.cons ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ List.nil)))))))
    (hprefW_q7 : BodyPrefix (code (.thread start)).body (.running (code (.thread start)).body.entry)
      (cursorEvents (reticket (fun i => if i < 2 then jW + 1 + i else jW + 1 + i + qW.length) 0 q7)) sW_end)
    (hatEnterW : atom'.event (base + 18) = some ⟨wLane, [], .other⟩)
    (hatW0a : atom'.event (base + 19) = some ⟨wLane, [], .other⟩)
    (hatW0b : atom'.event (base + 20) = some ⟨wLane, [pos_send_task], .other⟩)
    (hatCW0 : atom'.event (base + 21) = some ⟨wLane, [], .other⟩)
    (hatCWq : ∀ i (hi : i < qW.length),
      atom'.event (base + 22 + 2 * i) = some ⟨wLane, [], .other⟩ ∧
      atom'.event (base + 22 + 2 * i + 1) = some ⟨wLane, [], siteAction (qW[i]'hi)⟩)
    (hatCW1 : atom'.event (base + 22 + 2 * qW.length) = some ⟨wLane, [], .other⟩)
    (hatWPost : ∀ k (hk : k < 10), atom'.event (wbase + k) = some
      (([⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [pos_unlock1], .other⟩,
         ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩,
         ⟨wLane, [], .other⟩, ⟨wLane, [], .other⟩] : List (AtomicEvent p))[k]'hk)) :
    ∃ (labsWorker : List (Label sessionABI p)) (sW7 : CursorState (code (.thread start)).body.Frame),
      labsWorker.length = 15 + 2 * qW.length ∧
      (∀ l ∈ labsWorker, (l.activation = ownerW ∨ l.activation = ⟨wLane, ⟨jW + 2⟩⟩) ∧
        l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) ∧
      BoundaryReplay (sessionPublicOps p) atom' histAfterDisp
        ⟨pub, cs8, st1, jW⟩ labsWorker
        ⟨pub, cs14, Function.update st1 wLane (List.cons ⟨ownerW, none, .thread start, sW7, false, []⟩ List.nil), jW + 8 + qW.length⟩ := by
  cases ownerW with | mk ol ot =>
  dsimp only at hownerW howner_tk; subst hownerW howner_tk
  subst hq7 htaskRx hcs9 hcs10
  let l_enterW : Label sessionABI p := ⟨⟨ol, ⟨jW⟩⟩, .enterThread start⟩
  have hstepEnterW : BoundaryStep (sessionPublicOps p) atom' histAfterDisp
      ⟨pub, cs8, st1, jW⟩ l_enterW
      ⟨pub, { cs8 with threads := cs8.threads.set ol.serial none },
        Function.update st1 ol (List.cons (Saved.start code ⟨ol, ⟨jW⟩⟩ none (.thread start)) List.nil), jW + 1⟩ := by
    refine ⟨rfl, ?_, ?_⟩
    · refine ⟨rfl, ⟨[], ⟨ThreadLocal.initial p, by rw [hcs8_h]; exact hh4_regW, hcs8_t, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simpa only [l_enterW, Label.action, hlenAfterDisp] using hatEnterW
    · refine ⟨?_, fun l hl => Function.update_of_ne hl _ _⟩
      change BracketStep code ⟨ol, ⟨jW⟩⟩ jW (st1 ol) (some (.enterThread start)) (jW + 1) (Function.update st1 ol _ ol)
      rw [hst1_w, Function.update_self]; exact .enterThread rfl
  let jWpost := jW + 3 + qW.length
  have hrtW : reticket (fun i => if i < 2 then jW + 1 + i else jW + 1 + i + qW.length) 0
      ((List.cons ⟨.recv .task, ⟨taskRxId.serial⟩, .Ok taskVal, 0⟩
      (List.cons ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩
      (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩
      (List.cons ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩
      (List.cons ⟨.senderClone .task, taskTx, taskTxClone, 0⟩
      (List.cons ⟨.mutexUnlock .idle, idlePushed, (), 0⟩
      (List.cons ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ List.nil))))))) : Cursor Generated.signature) =
      [⟨.recv .task, ⟨taskRxId.serial⟩, .Ok taskVal, jW + 1⟩,
        ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), jW + 2⟩,
        ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, jWpost⟩,
        ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, jWpost + 1⟩,
        ⟨.senderClone .task, taskTx, taskTxClone, jWpost + 2⟩,
        ⟨.mutexUnlock .idle, idlePushed, (), jWpost + 3⟩,
        ⟨.send .result, (resTx, workerRes), .Ok (), jWpost + 4⟩] := by
    dsimp only [reticket, jWpost]
    simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
      show ¬ ((2 : Nat) < 2) by omega, show ¬ ((3 : Nat) < 2) by omega,
      show ¬ ((4 : Nat) < 2) by omega, show ¬ ((5 : Nat) < 2) by omega,
      show ¬ ((6 : Nat) < 2) by omega, ↓reduceIte]
    simp only [show jW + 1 + 0 = jW + 1 by omega, show jW + 1 + 1 = jW + 2 by omega,
      show jW + 1 + 2 + qW.length = jW + 3 + qW.length by omega,
      show jW + 1 + 3 + qW.length = jW + 3 + qW.length + 1 by omega,
      show jW + 1 + 4 + qW.length = jW + 3 + qW.length + 2 by omega,
      show jW + 1 + 5 + qW.length = jW + 3 + qW.length + 3 by omega,
      show jW + 1 + 6 + qW.length = jW + 3 + qW.length + 4 by omega]
  rw [hrtW] at hprefW_q7
  dsimp only [cursorEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hprefW_q7
  obtain ⟨lW0, sW1, hlenW0, hpropW0, hprefW1, hrepW0⟩ := prim_pair_replay (atom := atom') (owner := ⟨ol, ⟨jW⟩⟩) (tls := ThreadLocal.initial p)
    (e := .thread start) rfl siteCode (pub := pub)
    (cells := { cs8 with threads := cs8.threads.set ol.serial none })
    (cells' := { cs8 with threads := cs8.threads.set ol.serial none, heap := h5 })
    (st := st1) (parent := none) (restStack := []) (pdrops := []) (pdrops' := [])
    (hist := histAfterDisp ++ [l_enterW]) (preds := [pos_send_task]) hprefW_q7
    (by rw [hcs8_h]; exact hh4_regW) rfl rfl rfl rfl rfl rfl
    ⟨some ⟨pos_send_task, taskVal⟩, h5, by rw [hcs8_h]; exact hh5_recv, ⟨rfl, rfl⟩, rfl⟩ rfl
    (by rw [show (histAfterDisp ++ [l_enterW]).length = base + 19 by simp [hlenAfterDisp]]; exact hatW0a)
    (by rw [show (histAfterDisp ++ [l_enterW]).length + 1 = base + 20 by simp [hlenAfterDisp]]; exact hatW0b)
  obtain ⟨labsCW, sW2, hlenCW, hpropCW, hprefW2, hrepW1⟩ :=
    catchWorker_pair_replay (atom := atom') (owner := ⟨ol, ⟨jW⟩⟩) (tls := ThreadLocal.initial p)
      (e := .thread start) rfl siteCode (pub := pub)
      (cells := { cs8 with threads := cs8.threads.set ol.serial none, heap := h5 })
      (st := st1) (parent := none) (restStack := [])
      (j := jW + 2) (hist := histAfterDisp ++ [l_enterW] ++ lW0)
      hh5_regW hqW hevalW
      (by rw [show (histAfterDisp ++ [l_enterW] ++ lW0).length = base + 21 by simp [hlenAfterDisp, hlenW0]]; exact hatCW0)
      (by intro i hi; rw [show (histAfterDisp ++ [l_enterW] ++ lW0).length + 1 + 2 * i = base + 22 + 2 * i by simp [hlenAfterDisp, hlenW0]]; exact hatCWq i hi)
      (by rw [show (histAfterDisp ++ [l_enterW] ++ lW0).length + 1 + 2 * qW.length = base + 22 + 2 * qW.length by simp [hlenAfterDisp, hlenW0]]; exact hatCW1)
      hprefW1
  let histW2 := histAfterDisp ++ [l_enterW] ++ lW0 ++ labsCW
  have hlenW2 : histW2.length = wbase := by simp [histW2, hlenAfterDisp, hlenW0, hlenCW, hwbase]; omega
  obtain ⟨labsWPost, sW7, hlenWPost, hpropWPost, hrepWPost⟩ :=
    flush_oneWorker_phase2_wpost atom' pub ol ⟨ol, ⟨jW⟩⟩ rfl siteCode
      start st1 sW2 sW_end jWpost histW2 wbase pos_unlock1 pos_send_res
      taskTxId taskTxCloneId resTxId taskTx taskTxClone resTx workerRes idleEmpty idlePushed
      h5 h6 h7 m4 m5 m6 { cs8 with threads := cs8.threads.set ol.serial none, heap := h5 } cs11 cs12 cs13 cs14
      rfl hcs8_m hcs11 hcs12 hcs13 hcs14
      hm4_eIdle hm5 hm5_eIdle hm6 htaskTx htaskTxClone hresTx hidle hidleP
      hh5_regW hh6_regW hh6_clone hh7_send hlenW2 hposR hatWPost
      (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, jWpost⟩
      (List.cons ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, jWpost + 1⟩
      (List.cons ⟨.senderClone .task, taskTx, taskTxClone, jWpost + 2⟩
      (List.cons ⟨.mutexUnlock .idle, idlePushed, (), jWpost + 3⟩
      (List.cons ⟨.send .result, (resTx, workerRes), .Ok (), jWpost + 4⟩ List.nil))))) rfl hprefW2
  let labsWorker := l_enterW :: (lW0 ++ labsCW ++ labsWPost)
  refine ⟨labsWorker, sW7, by simp [labsWorker, hlenW0, hlenCW, hlenWPost]; omega, ?_, ?_⟩
  · intro l hl
    simp only [labsWorker, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | ((hl | hl) | hl)
    · exact ⟨.inl rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨.inl (hpropW0 l hl).1, (hpropW0 l hl).2.1, (hpropW0 l hl).2.2⟩
    · exact hpropCW l hl
    · exact ⟨.inl (hpropWPost l hl).1, (hpropWPost l hl).2.1, (hpropWPost l hl).2.2⟩
  · refine .cons hstepEnterW ?_
    have hchain := hrepW0.append (hrepW1.append hrepWPost)
    have hjEq : jWpost + 5 = jW + 8 + qW.length := by dsimp only [jWpost]; omega
    rw [hjEq] at hchain
    simpa only [labsWorker, Saved.start, List.append_assoc] using hchain

private theorem flush_oneWorker_atom_events {p : Nat}
    (atom : AtomicExecution p) (n0 : Nat)
    (lane₀ wLane : ResourceId p .lane)
    (qPre qW qPost : Cursor Generated.signature) :
    let base := n0 + 1 + 2 * qPre.length
    let pos_unlock1 := base + 7
    let pos_send_task := base + 11
    let wbase := base + 23 + 2 * qW.length
    let pos_send_res := wbase + 9
    let oC : AtomicEvent p := ⟨lane₀, [], .other⟩
    let oW : AtomicEvent p := ⟨wLane, [], .other⟩
    let evWorkerPost : List (AtomicEvent p) :=
      [oW, oW, oW, ⟨wLane, [pos_unlock1], .other⟩, oW, oW, oW, oW, oW, oW]
    let evWait : List (AtomicEvent p) :=
      [oC, oC, oC, ⟨lane₀, [pos_send_res], .other⟩]
    ∃ atom' : AtomicExecution p,
      (∀ pos < n0, atom'.event pos = atom.event pos) ∧
      atom'.source = atom.source ∧
      atom'.event n0 = some oC ∧
      (∀ i (hi : i < qPre.length),
        atom'.event (n0 + 1 + 2 * i) = some oC ∧
        atom'.event (n0 + 1 + 2 * i + 1) = some ⟨lane₀, [], siteAction (qPre[i]'hi)⟩) ∧
      (∀ k, k < 18 → atom'.event (base + k) = some oC) ∧
      atom'.event (base + 18) = some oW ∧
      atom'.event (base + 19) = some oW ∧
      atom'.event (base + 20) = some ⟨wLane, [pos_send_task], .other⟩ ∧
      atom'.event (base + 21) = some oW ∧
      (∀ i (hi : i < qW.length),
        atom'.event (base + 22 + 2 * i) = some oW ∧
        atom'.event (base + 22 + 2 * i + 1) = some ⟨wLane, [], siteAction (qW[i]'hi)⟩) ∧
      atom'.event (base + 22 + 2 * qW.length) = some oW ∧
      (∀ k (hk : k < 10), atom'.event (wbase + k) = some (evWorkerPost[k]'hk)) ∧
      (∀ k (hk : k < 4), atom'.event (wbase + 10 + k) = some (evWait[k]'hk)) ∧
      (∀ i (hi : i < qPost.length),
        atom'.event (wbase + 14 + 2 * i) = some oC ∧
        atom'.event (wbase + 14 + 2 * i + 1) = some ⟨lane₀, [], siteAction (qPost[i]'hi)⟩) ∧
      atom'.event (wbase + 14 + 2 * qPost.length) = some oC := by
  intro base pos_unlock1 pos_send_task wbase pos_send_res oC oW evWorkerPost evWait
  let evDisp : List (AtomicEvent p) := List.replicate 18 oC
  let allEvents : List (AtomicEvent p) :=
    [oC] ++ quietEvents lane₀ qPre ++ evDisp ++
    [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW ++ [oW] ++
    evWorkerPost ++ evWait ++ quietEvents lane₀ qPost ++ [oC]
  refine ⟨extendAtom atom n0 allEvents, fun pos hpos => extendAtom_old atom n0 allEvents hpos, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extendAtom_of_split atom n0 (events := allEvents) (pre := []) (ev := oC)
      (by simp [allEvents, List.append_assoc]; rfl) (by simp)
  · exact extendAtom_quiet_of_split atom n0 (events := allEvents) (pre := [oC]) (lane := lane₀) (q := qPre)
      (hlen := n0 + 1) (by simp [allEvents, List.append_assoc]; rfl) (by simp)
  · intro k hk
    have h := extendAtom_of_mid_getElem atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre) (mid := evDisp)
      (post := [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW ++ [oW] ++
        evWorkerPost ++ evWait ++ quietEvents lane₀ qPost ++ [oC])
      (k := k) (pos := base + k)
      (by simp [allEvents, List.append_assoc]) (by simp [evDisp]; exact hk) (by simp [base, quietEvents_length]; omega)
    have hget : evDisp[k]'(by simp [evDisp]; exact hk) = oC := by
      dsimp only [evDisp]; exact List.getElem_replicate _
    rw [hget] at h; exact h
  · exact extendAtom_of_split atom n0 (events := allEvents) (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp)
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [base, evDisp, quietEvents_length]; omega)
  · exact extendAtom_of_split atom n0 (events := allEvents) (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW])
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [base, evDisp, quietEvents_length]; omega)
  · exact extendAtom_of_split atom n0 (events := allEvents) (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW])
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [base, evDisp, quietEvents_length]; omega)
  · exact extendAtom_of_split atom n0 (events := allEvents) (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩])
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [base, evDisp, quietEvents_length]; omega)
  · exact extendAtom_quiet_of_split atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW])
      (lane := wLane) (q := qW) (hlen := base + 22)
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [base, evDisp, quietEvents_length]; omega)
  · exact extendAtom_of_split atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW)
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [base, evDisp, quietEvents_length]; omega)
  · intro k hk
    exact extendAtom_of_mid_getElem atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW ++ [oW])
      (mid := evWorkerPost) (post := evWait ++ quietEvents lane₀ qPost ++ [oC])
      (k := k) (pos := wbase + k)
      (by simp [allEvents, List.append_assoc]) hk (by simp [wbase, base, evDisp, quietEvents_length]; omega)
  · intro k hk
    exact extendAtom_of_mid_getElem atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW ++ [oW] ++ evWorkerPost)
      (mid := evWait) (post := quietEvents lane₀ qPost ++ [oC])
      (k := k) (pos := wbase + 10 + k)
      (by simp [allEvents, List.append_assoc]) hk (by simp [wbase, base, evDisp, evWorkerPost, quietEvents_length]; omega)
  · exact extendAtom_quiet_of_split atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW ++ [oW] ++ evWorkerPost ++ evWait)
      (lane := lane₀) (q := qPost) (hlen := wbase + 14)
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [wbase, base, evDisp, evWorkerPost, evWait, quietEvents_length]; omega)
  · exact extendAtom_of_split atom n0 (events := allEvents)
      (pre := [oC] ++ quietEvents lane₀ qPre ++ evDisp ++ [oW, oW, ⟨wLane, [pos_send_task], .other⟩, oW] ++ quietEvents wLane qW ++ [oW] ++ evWorkerPost ++ evWait ++ quietEvents lane₀ qPost)
      (by simp [allEvents, List.append_assoc]; rfl) (by simp [wbase, base, evDisp, evWorkerPost, evWait, quietEvents_length]; omega)

private theorem flush_oneWorker_replay {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) (inp inpFinal : parse.Input)
    (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (hinp0 : (endState pref).inputs 0 = some inp)
    (P : core.result.Result Unit (error_ast.Error error.Diagnostic) → Prop)
    (hP_ret : P retFinal)
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 : WorkerHeap σ.p)
    (hh0 : h0 = σ.now.cells.heap)
    (hm0_eq : σ.now.cells.stdMutexes = StdMutexState.empty)
    (wLane : ResourceId σ.p .lane)
    (resTxId resRxId taskTxId taskRxId taskTxCloneId : ResourceId σ.p .endpoint)
    (resTx : std.sync.mpsc.Sender WorkerValue) (resRx : std.sync.mpsc.Receiver WorkerValue)
    (taskTx taskTxClone : std.sync.mpsc.Sender parse.checkers.Task) (taskRx : std.sync.mpsc.Receiver parse.checkers.Task)
    (idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread))
    (handleM : parse.checkers.Handle WorkerValue)
    (idlePushed : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread))
    (taskVal : parse.checkers.Task) (start : ThreadStart)
    (ws : parse.WorkerState parse.Cursor) (prog0 : parse.Progress)
    (r1 : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic))
    (store1 : nbe.Store) (covered1 : alloc.vec.Vec (Usize × Usize)) (prog1 : parse.Progress)
    (workerRes : WorkerValue)
    (qPre qDisp qWait qPost qW q7 : Cursor Generated.signature)
    (sC_pre sC_disp sC_wait : CursorState (σ.code (.abi (.flush 0) inp)).body.Frame)
    (lastC : (σ.code (.abi (.flush 0) inp)).body.Frame)
    (sW_end : CursorState (σ.code (.thread start)).body.Frame)
    (hresTx : resTx = ⟨resTxId.serial⟩) (hresRx : resRx = ⟨resRxId.serial⟩)
    (htaskTx : taskTx = ⟨taskTxId.serial⟩) (htaskRx : taskRx = ⟨taskRxId.serial⟩)
    (htaskTxClone : taskTxClone = ⟨taskTxCloneId.serial⟩)
    (hidle : idleEmpty = ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩)
    (hhandle : handleM = ⟨0, resRx⟩)
    (hidleP : idlePushed = ⟨0, alloc.vec.Vec.from [taskTxClone] (singleton_len_le_usize taskTxClone)⟩)
    (hres : h0.createChannel .result = ((h0.createChannel .result).1, resTxId, resRxId, h1))
    (htask : h1.createChannel .task = ((h1.createChannel .task).1, taskTxId, taskRxId, h2))
    (hwLane_c : h3.createLane = (wLane, h4))
    (hreg0 : h0.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hreg1 : h1.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hreg2 : h2.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hreg3 : h3.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hreg4 : h4.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hreg7 : h7.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hreg8 : h8.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀)
    (hwLane_ne : wLane ≠ hs.lane₀)
    (hwLane_s : wLane.serial = h2.next .lane)
    (hh3_send : h2.send .task taskTxId (σ.log.length + 1 + 2 * qPre.length + 11) taskVal = some (.ok (), h3))
    (hh4_regW : h4.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial σ.p))
    (hh5_recv : h4.receive .task taskRxId = some (some ⟨σ.log.length + 1 + 2 * qPre.length + 11, taskVal⟩, h5))
    (hh5_regW : h5.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial σ.p))
    (hh6_clone : h5.cloneSender .task taskTxId = some (taskTxCloneId, h6))
    (hh6_regW : h6.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial σ.p))
    (hh7_send : h6.send .result resTxId (σ.log.length + 1 + 2 * qPre.length + 23 + 2 * qW.length + 9) workerRes = some (.ok (), h7))
    (hh8_recv : h7.receive .result resRxId = some (some ⟨σ.log.length + 1 + 2 * qPre.length + 23 + 2 * qW.length + 9, workerRes⟩, h8))
    (hqPre : QuietCursorOK hs.tls₀ qPre)
    (hqW : QuietCursorOK (ThreadLocal.initial σ.p) qW)
    (hqPost : QuietCursorOK hs.tls₀ qPost)
    (hevalW : CursorEval (Body.SiteSource.catchWorkerCursor ws prog0 ()) qW ((r1, store1, covered1), prog1))
    (hqDisp : qDisp =
      flushDispCursor resTx resRx taskTx taskRx idleEmpty handleM taskVal start (h2.next .lane))
    (hqWait : qWait =
      List.cons ⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩
      (List.cons ⟨.recv .result, resRx, .Ok workerRes, 0⟩ List.nil))
    (hq7 : q7 =
      List.cons ⟨.recv .task, taskRx, .Ok taskVal, 0⟩
      (List.cons ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩
      (List.cons ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩
      (List.cons ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩
      (List.cons ⟨.senderClone .task, taskTx, taskTxClone, 0⟩
      (List.cons ⟨.mutexUnlock .idle, idlePushed, (), 0⟩
      (List.cons ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ List.nil)))))))
    (hprefC_pre : BodyPrefix (σ.code (.abi (.flush 0) inp)).body (.running (σ.code (.abi (.flush 0) inp)).body.entry)
      (cursorEvents (reticket id (σ.now.nextTicket + 1) qPre)) sC_pre)
    (hprefC_disp : BodyPrefix (σ.code (.abi (.flush 0) inp)).body sC_pre
      (cursorEvents (reticket id (σ.now.nextTicket + 1 + qPre.length) qDisp)) sC_disp)
    (hprefC_wait : BodyPrefix (σ.code (.abi (.flush 0) inp)).body sC_disp
      (cursorEvents (reticket id (σ.now.nextTicket + 1 + qPre.length + 9 + 8 + qW.length) qWait)) sC_wait)
    (hprefC_post : BodyPrefix (σ.code (.abi (.flush 0) inp)).body sC_wait
      (cursorEvents (reticket id (σ.now.nextTicket + 1 + qPre.length + 9 + 8 + qW.length + 2) qPost)) (.running lastC))
    (hdoneC : (σ.code (.abi (.flush 0) inp)).body.next lastC = .done ((σ.code (.abi (.flush 0) inp)).pack ⟨retFinal, inpFinal⟩))
    (hprefW_q7 : BodyPrefix (σ.code (.thread start)).body (.running (σ.code (.thread start)).body.entry)
      (cursorEvents (reticket (fun i => if i < 2 then (σ.now.nextTicket + 1 + qPre.length + 9) + 1 + i
        else (σ.now.nextTicket + 1 + qPre.length + 9) + 1 + i + qW.length) 0 q7)) sW_end) :
    ∃ (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic)) (inpFinal : parse.Input) (post : HostState),
      P retFinal ∧
      sessionLeaveState (endState pref) (.flush 0) inp retFinal inpFinal = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) retFinal post List.nil]) := by
  let n0 := σ.log.length
  let j0 := σ.now.nextTicket
  let j1 := j0 + 1
  let j2 := j1 + qPre.length
  let jW := j2 + 9
  let j3 := jW + 8 + qW.length
  let j4 := j3 + 2
  let base := n0 + 1 + 2 * qPre.length
  let pos_unlock1 := base + 7
  let pos_send_task := base + 11
  let wbase := base + 23 + 2 * qW.length
  let pos_send_res := wbase + 9
  obtain ⟨atom', hatOld, hatSrc, hatEnter, hatPre, hatDisp, hatEnterW, hatW0a, hatW0b,
          hatCW0, hatCWq, hatCW1, hatWPost, hatWait, hatPost, hatLeave⟩ :=
    flush_oneWorker_atom_events σ.atom n0 hs.lane₀ wLane qPre qW qPost
  let owner₀ : Activation σ.p := ⟨hs.lane₀, ⟨j0⟩⟩
  let ownerW : Activation σ.p := ⟨wLane, ⟨jW⟩⟩
  let m0 : StdMutexState σ.p := StdMutexState.empty
  let m1 : StdMutexState σ.p := m0.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, none⟩)
  let m2 : StdMutexState σ.p := m1.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((hs.lane₀, ⟨j0⟩), false), false, none⟩)
  let m3 : StdMutexState σ.p := m2.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩)
  let m4 : StdMutexState σ.p := m3.alloc .handle resRx
  let m5 : StdMutexState σ.p := m4.set .idle 0 (some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((wLane, ⟨jW⟩), false), false, some pos_unlock1⟩)
  let m6 : StdMutexState σ.p := m5.set .idle 0 (some ⟨idlePushed.val, none, false, some (wbase + 7)⟩)
  let m7 : StdMutexState σ.p := m6.set .handle 0 none
  have hm1_e : m1.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, none⟩ :=
    stdMutex_entries_set_eq m0 .idle 0 _
  have hm2_e : m2.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((hs.lane₀, ⟨j0⟩), false), false, none⟩ :=
    stdMutex_entries_set_eq m1 .idle 0 _
  have hm3_e : m3.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩ :=
    stdMutex_entries_set_eq m2 .idle 0 _
  have hm4_eIdle : m4.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, some pos_unlock1⟩ := by
    change (m3.set .handle 0 _).entries .idle 0 = _
    rw [stdMutex_entries_set_ne m3 .handle .idle 0 0 _ (.inl (fun h => by cases h))]; exact hm3_e
  have hm4_eH : m4.entries .handle 0 = some ⟨resRx, none, false, none⟩ :=
    stdMutex_entries_set_eq m3 .handle 0 _
  have hm5_eIdle : m5.entries .idle 0 = some ⟨alloc.vec.Vec.new parse.checkers.Thread, some ((wLane, ⟨jW⟩), false), false, some pos_unlock1⟩ :=
    stdMutex_entries_set_eq m4 .idle 0 _
  have hm5_eH : m5.entries .handle 0 = some ⟨resRx, none, false, none⟩ := by
    rw [stdMutex_entries_set_ne m4 .idle .handle 0 0 _ (.inl (fun h => by cases h))]; exact hm4_eH
  have hm6_eH : m6.entries .handle 0 = some ⟨resRx, none, false, none⟩ := by
    rw [stdMutex_entries_set_ne m5 .idle .handle 0 0 _ (.inl (fun h => by cases h))]; exact hm5_eH
  let l_enter : Label sessionABI σ.p := ⟨owner₀, .enterABI (.flush 0) inp⟩
  let st0 := σ.now.stack
  let R_afterEnter : Resources σ.code σ.p :=
    { σ.now with stack := Function.update st0 hs.lane₀ (List.cons (Saved.start σ.code owner₀ none (.abi (.flush 0) inp)) List.nil), nextTicket := j1 }
  have hargs : sessionArgsAt (endState pref) (.flush 0) = some inp := hinp0
  have hstepEnter : BoundaryStep (sessionPublicOps σ.p) atom' σ.log σ.now l_enter R_afterEnter := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hs.tls₀.limits, by simp [WorkerHeap.declaring, l_enter, owner₀, hs.lane₀Reg], ?_⟩
      dsimp only [sessionPublicOps, R_afterEnter]; rw [hs.pubEq, hargs]; split <;> [rfl; contradiction]
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      simpa only [l_enter, Label.action] using hatEnter
    · refine ⟨?_, fun l hl => Function.update_of_ne hl _ _⟩
      change BracketStep σ.code owner₀ j0 (σ.now.stack hs.lane₀) (some (.enter (.flush 0) inp)) j1 (Function.update st0 hs.lane₀ _ hs.lane₀)
      rw [hs.allIdle hs.lane₀, Function.update_self]; exact .enter rfl
  obtain ⟨labsPre, sC_pre', hlenPre, hpropPre, hprefPreEnd, hrepPre⟩ :=
    quiet_pairs_replay (atom := atom') (lane := hs.lane₀) (tls := hs.tls₀) (owner := owner₀) rfl
      (e := .abi (.flush 0) inp) rfl hs.siteCode (R := σ.now) hs.lane₀Reg (parent := none) (restStack := [])
      (q := qPre) (j := j1) (hist := σ.log ++ [l_enter])
      (by intro i hi; simpa only [List.length_append, List.length_singleton] using hatPre i hi) hqPre hprefC_pre
  have hprefC_disp0 : BodyPrefix (σ.code (.abi (.flush 0) inp)).body sC_pre'
      (cursorEvents (reticket id j2 qDisp)) sC_disp := by
    have h := BodyPrefix.trans hprefPreEnd hprefC_disp
    simpa only [List.nil_append] using h
  let hist1 := (σ.log ++ [l_enter]) ++ labsPre
  have hbaseLen : hist1.length = base := by simp [hist1, base, n0, hlenPre]; omega
  let cs0 : CellState σ.p := { σ.now.cells with heap := h0, stdMutexes := m0 }
  have hcs0_eq : σ.now.cells = cs0 := by
    dsimp only [cs0, m0]
    rw [hh0, ← hm0_eq]
  let cs1 : CellState σ.p := { cs0 with heap := h1 }
  let cs2 : CellState σ.p := { cs1 with stdMutexes := m1 }
  let cs3 : CellState σ.p := { cs1 with stdMutexes := m2 }
  let cs4 : CellState σ.p := { cs1 with stdMutexes := m3 }
  let cs5 : CellState σ.p := { cs4 with heap := h2 }
  let cs6 : CellState σ.p := { cs4 with heap := h3 }
  let cs7 : CellState σ.p := { cs6 with heap := h4, threads := cs6.threads.set wLane.serial (some start) }
  let cs8 : CellState σ.p := { cs7 with stdMutexes := m4 }
  let cs9 : CellState σ.p := { cs8 with threads := cs8.threads.set wLane.serial none }
  let cs10 : CellState σ.p := { cs9 with heap := h5 }
  let cs11 : CellState σ.p := { cs10 with stdMutexes := m5 }
  let cs12 : CellState σ.p := { cs11 with heap := h6 }
  let cs13 : CellState σ.p := { cs12 with stdMutexes := m6 }
  let cs14 : CellState σ.p := { cs13 with heap := h7 }
  let cs15 : CellState σ.p := { cs14 with stdMutexes := m7 }
  let cs16 : CellState σ.p := { cs15 with heap := h8 }
  obtain ⟨labsDisp, sD9, hlenDisp, hpropDisp, hprefD9, hrepDisp⟩ :=
    flush_oneWorker_phase1_disp atom' σ.now.public hs.lane₀ wLane hs.tls₀ owner₀ rfl hs.siteCode
      inp st0 sC_pre' sC_disp j2 hist1 base pos_unlock1 pos_send_task
      resTxId resRxId taskTxId taskRxId resTx resRx taskTx taskRx idleEmpty handleM taskVal start
      h0 h1 h2 h3 h4 m0 m1 m2 m3 m4 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hm1_e hm2_e hm3_e hresTx hresRx htaskTx htaskRx hres htask hhandle hidle
      hreg0 hreg1 hreg2 hreg3 hreg4 hh3_send hwLane_c hwLane_s hbaseLen rfl rfl hatDisp qDisp hqDisp hprefC_disp0
  let st1 := Function.update st0 hs.lane₀ (List.cons ⟨owner₀, none, .abi (.flush 0) inp, sD9, false, []⟩ List.nil)
  let histAfterDisp := hist1 ++ labsDisp
  have hlenAfterDisp : histAfterDisp.length = base + 18 := by
    simp [histAfterDisp, hlenDisp, hbaseLen]
  have hst1_w : st1 wLane = [] := by
    dsimp only [st1]; rw [Function.update_of_ne hwLane_ne]; exact hs.allIdle wLane
  obtain ⟨labsWorker, sW7, hlenWorker, hpropWorker, hrepPhase2⟩ :=
    flush_oneWorker_phase2_w01 atom' σ.now.public wLane ownerW rfl hs.siteCode
      start st1 hst1_w sW_end jW histAfterDisp base pos_unlock1 pos_send_task wbase pos_send_res
      taskRxId taskTxId taskTxCloneId resTxId taskRx taskTx taskTxClone resTx taskVal workerRes
      idleEmpty idlePushed ws prog0 r1 store1 covered1 prog1
      h4 h5 h6 h7 m4 m5 m6 cs8 cs9 cs10 cs11 cs12 cs13 cs14
      rfl (by simp [cs8, cs7, ThreadStarts.set]) rfl rfl rfl rfl rfl rfl rfl
      hm4_eIdle rfl hm5_eIdle rfl hidle hidleP htaskRx htaskTx htaskTxClone hresTx rfl
      hh4_regW hh5_recv hh5_regW hh6_clone hh6_regW hh7_send qW hlenAfterDisp rfl rfl hqW hevalW q7 hq7 hprefW_q7
      hatEnterW hatW0a hatW0b hatCW0 hatCWq hatCW1 hatWPost
  let st2 := Function.update st1 wLane (List.cons ⟨ownerW, none, .thread start, sW7, false, []⟩ List.nil)
  have hst2_eq : Function.update st2 hs.lane₀ (List.cons ⟨owner₀, none, .abi (.flush 0) inp, sD9, false, []⟩ List.nil) = st2 := by
    funext l
    by_cases hl : l = hs.lane₀
    · subst hl; simp only [st2, st1, Function.update_self, Function.update_of_ne hwLane_ne.symm]
    · simp only [Function.update_of_ne hl]
  have hprefC_wait0 : BodyPrefix (σ.code (.abi (.flush 0) inp)).body sD9
      (cursorEvents (reticket id j3 qWait)) sC_wait := by
    have h := BodyPrefix.trans hprefD9 hprefC_wait
    simpa only [List.nil_append] using h
  let histWEnd := histAfterDisp ++ labsWorker
  have hlenWEnd : histWEnd.length = wbase + 10 := by
    simp [histWEnd, hlenAfterDisp, hlenWorker, wbase]; omega
  let post : HostState := { endState pref with inputs := setKey (endState pref).inputs 0 (some inpFinal) }
  have hleave : sessionLeaveState (endState pref) (.flush 0) inp retFinal inpFinal = some post := rfl
  let l_leave : Label sessionABI σ.p := ⟨owner₀, .leaveABI (.flush 0) inp retFinal inpFinal⟩
  let R_final : Resources σ.code σ.p :=
    ⟨post, cs16, Function.update st2 hs.lane₀ List.nil, j4 + qPost.length⟩
  obtain ⟨labsEnd, hpropEnd, hrepPhase3⟩ :=
    flush_oneWorker_phase3_end atom' σ.now.public post hs.lane₀ hs.tls₀ owner₀ rfl hs.siteCode
      inp inpFinal retFinal st2 sD9 sC_wait (.running lastC) lastC j3 j4 histWEnd wbase pos_send_res
      resRxId resRx handleM workerRes h7 h8 m6 m7 cs14 cs15 cs16 qWait qPost
      rfl rfl rfl rfl hm6_eH rfl hresRx hhandle hreg7 hreg8 hh8_recv rfl hlenWEnd
      (by rw [hs.pubEq]; exact hleave) hqPost hst2_eq hqWait hprefC_wait0 hprefC_post ⟨rfl, hdoneC⟩
      hatWait hatPost hatLeave
  let midAll := labsPre ++ labsDisp ++ labsWorker ++ labsEnd
  have hrepFromEnter : BoundaryReplay (sessionPublicOps σ.p) atom' (σ.log ++ [l_enter]) R_afterEnter
      (midAll ++ [l_leave]) R_final := by
    have h1 := hrepPre.append (by simpa only [hist1, hcs0_eq, j2, j1] using hrepDisp)
    have h2 := h1.append (by simpa only [histAfterDisp, hist1, st1, jW, j2, j1, List.append_assoc] using hrepPhase2)
    have h3 := h2.append (by simpa only [histWEnd, histAfterDisp, hist1, st2, j3, List.append_assoc] using hrepPhase3)
    simpa only [midAll, R_afterEnter, Saved.start, st0, List.append_assoc] using h3
  refine ⟨retFinal, inpFinal, post, hP_ret, hleave, ?_⟩
  have hmidNoAbi : ∀ l ∈ midAll, l.isABI = false := by
    intro l hl
    simp only [midAll, List.mem_append] at hl
    rcases hl with ((hl | hl) | hl) | hl
    · exact (hpropPre l hl).2.1
    · exact (hpropDisp l hl).2.1
    · exact (hpropWorker l hl).2.1
    · exact (hpropEnd l hl).2.1
  have hmidNoDrop : ∀ l ∈ midAll, ∀ d, l.observation ≠ .dropPublic d := by
    intro l hl d
    simp only [midAll, List.mem_append] at hl
    rcases hl with ((hl | hl) | hl) | hl
    · exact (hpropPre l hl).2.2 d
    · exact (hpropDisp l hl).2.2 d
    · exact (hpropWorker l hl).2.2 d
    · exact (hpropEnd l hl).2.2 d
  have hmidTk : ∀ l ∈ midAll, l.activation.ticket = ⟨σ.now.nextTicket⟩ →
      l.activation = ⟨hs.lane₀, ⟨σ.now.nextTicket⟩⟩ := by
    intro l hl htk
    simp only [midAll, List.mem_append] at hl
    rcases hl with ((hl | hl) | hl) | hl
    · rw [(hpropPre l hl).1]
    · rw [(hpropDisp l hl).1]
    · rcases (hpropWorker l hl).1 with heq | heq <;>
        (rw [heq] at htk; have := congrArg ResourceId.serial htk; dsimp [ownerW, jW, j2, j1, j0] at this; omega)
    · rw [(hpropEnd l hl).1]
  obtain ⟨_, _, hExecConc, _⟩ :=
    extendRuntime_of_suffix hs (c := .flush 0) (args := inp) (ret := retFinal) (out := inpFinal)
      (post := post) (delta := []) ⟨hinp0, frameUpdateInput_setKey _ 0 inpFinal⟩ hargs
      hatOld hatSrc
      hmidNoAbi hmidNoDrop hmidTk (.cons hstepEnter hrepFromEnter)
  exact ⟨_, hExecConc⟩
private theorem flush_oneWorker_heap_tail {p : Nat}
    (h2 : WorkerHeap p) (hfr2 : h2.Fresh)
    (lane₀ : ResourceId p .lane) (tls₀ : ThreadLocal p)
    (chRes chTask : ResourceId p .channel)
    (resTxId resRxId taskTxId taskRxId : ResourceId p .endpoint)
    (hch_ne : chRes.serial ≠ chTask.serial)
    (hresTx_lt : resTxId.serial < h2.next .endpoint)
    (hresRx_lt : resRxId.serial < h2.next .endpoint)
    (htaskTx_lt : taskTxId.serial < h2.next .endpoint)
    (htaskRx_lt : taskRxId.serial < h2.next .endpoint)
    (hreg2 : h2.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀)
    (hh2_taskTx : h2.read (WorkerHeap.endpoint .task .sender taskTxId) = some chTask)
    (hh2_taskRx : h2.read (WorkerHeap.endpoint .task .receiver taskRxId) = some chTask)
    (hh2_taskFifo : h2.read (WorkerHeap.fifo .task chTask) = some ⟨some taskRxId, [taskTxId], []⟩)
    (hh2_resTx : h2.read (WorkerHeap.endpoint .result .sender resTxId) = some chRes)
    (hh2_resRx : h2.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes)
    (hh2_resFifo : h2.read (WorkerHeap.fifo .result chRes) = some ⟨some resRxId, [resTxId], []⟩)
    (pos_send_task pos_send_res : Nat)
    (taskVal : parse.checkers.Task) (workerRes : WorkerValue) :
    ∃ (h3 h4 h5 h6 h7 h8 : WorkerHeap p) (wLane : ResourceId p .lane) (taskTxCloneId : ResourceId p .endpoint),
      h3.createLane = (wLane, h4) ∧
      wLane ≠ lane₀ ∧
      wLane.serial = h2.next .lane ∧
      h2.send .task taskTxId pos_send_task taskVal = some (.ok (), h3) ∧
      h3.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ ∧
      h4.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ ∧
      h4.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p) ∧
      h4.receive .task taskRxId = some (some ⟨pos_send_task, taskVal⟩, h5) ∧
      h5.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p) ∧
      h5.cloneSender .task taskTxId = some (taskTxCloneId, h6) ∧
      h6.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p) ∧
      h6.send .result resTxId pos_send_res workerRes = some (.ok (), h7) ∧
      h7.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ ∧
      h7.receive .result resRxId = some (some ⟨pos_send_res, workerRes⟩, h8) ∧
      h8.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ := by
  obtain ⟨h3, hh3_send, hfr3, hh3_next, hh3_taskFifo, hh3_pres⟩ :=
    heap_send_one hfr2 hh2_taskTx hh2_taskFifo pos_send_task taskVal
  have hreg3 : h3.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ :=
    (hh3_pres _ (.inl (fun h => by cases h))).trans hreg2
  have hh3_taskTx : h3.read (WorkerHeap.endpoint .task .sender taskTxId) = some chTask :=
    (hh3_pres _ (.inl (fun h => by cases h))).trans hh2_taskTx
  have hh3_taskRx : h3.read (WorkerHeap.endpoint .task .receiver taskRxId) = some chTask :=
    (hh3_pres _ (.inl (fun h => by cases h))).trans hh2_taskRx
  have hh3_resTx : h3.read (WorkerHeap.endpoint .result .sender resTxId) = some chRes :=
    (hh3_pres _ (.inl (fun h => by cases h))).trans hh2_resTx
  have hh3_resRx : h3.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes :=
    (hh3_pres _ (.inl (fun h => by cases h))).trans hh2_resRx
  have hh3_resFifo : h3.read (WorkerHeap.fifo .result chRes) = some ⟨some resRxId, [resTxId], []⟩ :=
    (hh3_pres _ (.inr hch_ne)).trans hh2_resFifo
  obtain ⟨hwLane_ne, hfr4, hh4_ch, hh4_ep, hh4_regW, hreg4, hh4_pres⟩ := heap_createLane_spec hfr3 hreg3
  set wLane := h3.createLane.1
  set h4 := h3.createLane.2
  have hwLane_s : wLane.serial = h2.next .lane := by change h3.next .lane = h2.next .lane; rw [hh3_next]
  have hh4_taskTx : h4.read (WorkerHeap.endpoint .task .sender taskTxId) = some chTask :=
    (hh4_pres _ (fun h => by cases h)).trans hh3_taskTx
  have hh4_taskRx : h4.read (WorkerHeap.endpoint .task .receiver taskRxId) = some chTask :=
    (hh4_pres _ (fun h => by cases h)).trans hh3_taskRx
  have hh4_taskFifo : h4.read (WorkerHeap.fifo .task chTask) = some ⟨some taskRxId, [taskTxId], [⟨pos_send_task, taskVal⟩]⟩ :=
    (hh4_pres _ (fun h => by cases h)).trans hh3_taskFifo
  have hh4_resTx : h4.read (WorkerHeap.endpoint .result .sender resTxId) = some chRes :=
    (hh4_pres _ (fun h => by cases h)).trans hh3_resTx
  have hh4_resRx : h4.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes :=
    (hh4_pres _ (fun h => by cases h)).trans hh3_resRx
  have hh4_resFifo : h4.read (WorkerHeap.fifo .result chRes) = some ⟨some resRxId, [resTxId], []⟩ :=
    (hh4_pres _ (fun h => by cases h)).trans hh3_resFifo
  obtain ⟨h5, hh5_recv, hfr5, hh5_next, hh5_taskFifo, hh5_pres⟩ :=
    heap_receive_one hfr4 hh4_taskRx hh4_taskFifo
  have hh5_regW : h5.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p) :=
    (hh5_pres _ (.inl (fun h => by cases h))).trans hh4_regW
  have hreg5 : h5.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ :=
    (hh5_pres _ (.inl (fun h => by cases h))).trans hreg4
  have hh5_taskTx : h5.read (WorkerHeap.endpoint .task .sender taskTxId) = some chTask :=
    (hh5_pres _ (.inl (fun h => by cases h))).trans hh4_taskTx
  have hh5_resTx : h5.read (WorkerHeap.endpoint .result .sender resTxId) = some chRes :=
    (hh5_pres _ (.inl (fun h => by cases h))).trans hh4_resTx
  have hh5_resRx : h5.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes :=
    (hh5_pres _ (.inl (fun h => by cases h))).trans hh4_resRx
  have hh5_resFifo : h5.read (WorkerHeap.fifo .result chRes) = some ⟨some resRxId, [resTxId], []⟩ :=
    (hh5_pres _ (.inr hch_ne)).trans hh4_resFifo
  have hh5_ep : h5.next .endpoint = h2.next .endpoint := by rw [hh5_next, hh4_ep, hh3_next]
  obtain ⟨taskTxCloneId, h6, hh6_clone, hfr6, hh6_pres⟩ :=
    heap_cloneSender_one hfr5 hh5_taskTx hh5_taskFifo (by rw [hh5_ep]; omega) (by rw [hh5_ep]; omega)
  have hh6_regW : h6.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial p) :=
    (hh6_pres _ (.inl (fun h => by cases h)) (.inl (fun h => by cases h))).trans hh5_regW
  have hreg6 : h6.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ :=
    (hh6_pres _ (.inl (fun h => by cases h)) (.inl (fun h => by cases h))).trans hreg5
  have hh6_resTx : h6.read (WorkerHeap.endpoint .result .sender resTxId) = some chRes :=
    (hh6_pres _ (.inr (by dsimp [WorkerHeap.endpoint, WorkerHeap.fifo]; rw [hh5_ep]; omega)) (.inl (fun h => by cases h))).trans hh5_resTx
  have hh6_resRx : h6.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes :=
    (hh6_pres _ (.inr (by dsimp [WorkerHeap.endpoint, WorkerHeap.fifo]; rw [hh5_ep]; omega)) (.inl (fun h => by cases h))).trans hh5_resRx
  have hh6_resFifo : h6.read (WorkerHeap.fifo .result chRes) = some ⟨some resRxId, [resTxId], []⟩ :=
    (hh6_pres _ (.inl (fun h => by cases h)) (.inr hch_ne)).trans hh5_resFifo
  obtain ⟨h7, hh7_send, hfr7, _, hh7_resFifo, hh7_pres⟩ :=
    heap_send_one hfr6 hh6_resTx hh6_resFifo pos_send_res workerRes
  have hreg7 : h7.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ :=
    (hh7_pres _ (.inl (fun h => by cases h))).trans hreg6
  have hh7_resRx : h7.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes :=
    (hh7_pres _ (.inl (fun h => by cases h))).trans hh6_resRx
  obtain ⟨h8, hh8_recv, _, _, _, hh8_pres⟩ :=
    heap_receive_one hfr7 hh7_resRx hh7_resFifo
  have hreg8 : h8.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀ :=
    (hh8_pres _ (.inl (fun h => by cases h))).trans hreg7
  exact ⟨h3, h4, h5, h6, h7, h8, wLane, taskTxCloneId, rfl, hwLane_ne, hwLane_s,
    hh3_send, hreg3, hreg4, hh4_regW, hh5_recv, hh5_regW, hh6_clone, hh6_regW, hh7_send, hreg7, hh8_recv, hreg8⟩

private theorem reticket_flush_caller_split (j0 : Nat)
    (qPre qDisp qWait qPost qW : Cursor Generated.signature)
    (hd : qDisp.length = 9) (hw : qWait.length = 2) :
    let j1 := j0 + 1
    let j2 := j1 + qPre.length
    let jW := j2 + 9
    let j3 := jW + 8 + qW.length
    let j4 := j3 + 2
    let fCaller : Nat → Nat := fun i => if i < qPre.length + 9 then j1 + i else j1 + i + (8 + qW.length)
    reticket fCaller 0 (qPre ++ qDisp ++ qWait ++ qPost) =
      reticket id j1 qPre ++ (reticket id j2 qDisp ++ (reticket id j3 qWait ++ reticket id j4 qPost)) := by
  intro j1 j2 jW j3 j4 fCaller
  rw [reticket_append, reticket_append, reticket_append]
  simp only [Nat.zero_add, List.length_append, List.append_assoc]
  have h1 : reticket fCaller 0 qPre = reticket id j1 qPre :=
    reticket_eq_shift fCaller 0 j1 qPre (fun k hk => by simp [fCaller, j1]; omega)
  have h2 : reticket fCaller qPre.length qDisp = reticket id j2 qDisp :=
    reticket_eq_shift fCaller qPre.length j2 qDisp (fun k hk => by
      simp [fCaller, j2, j1, show qPre.length + k < qPre.length + 9 by omega]; omega)
  have h3 : reticket fCaller (qPre.length + qDisp.length) qWait = reticket id j3 qWait :=
    reticket_eq_shift fCaller (qPre.length + qDisp.length) j3 qWait (fun k hk => by
      have hnot : ¬ (qPre.length + qDisp.length + k < qPre.length + 9) := by omega
      simp [fCaller, hnot, j3, jW, j2, j1]; omega)
  have h4 : reticket fCaller (qPre.length + (qDisp.length + qWait.length)) qPost = reticket id j4 qPost :=
    reticket_eq_shift fCaller (qPre.length + (qDisp.length + qWait.length)) j4 qPost (fun k hk => by
      have hnot : ¬ (qPre.length + (qDisp.length + qWait.length) + k < qPre.length + 9) := by omega
      simp [fCaller, hnot, j4, j3, jW, j2, j1]; omega)
  rw [h1, h2, h3, h4]

/-- Master 2-lane concurrent replay for a 1-job, 1-thread `flush` on `input 0`.
Replays caller `enterABI` → `qPre` → 9 dispatch/spawn sites (`lane₀`), pauses the caller,
replays worker `enterThread` → `recv .task` → `catchWorkerCursor` (`qW`) → idle-pool push → `send .result`
(`wLane ≠ lane₀`), pauses the worker in its `serve_loop`, and finishes caller `mutexIntoInner` → `recv .result`
→ `qPost` → `leaveABI` (`lane₀`). -/
private theorem execPinnedConcurrent_snoc_flush_oneWorker {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ)
    (inp : parse.Input) (hinp0 : (endState pref).inputs 0 = some inp)
    (tyId : U32) (tFrozen : term.Terms)
    (ht_freeze : QuietEval hs.tls₀ (Body.Kernel.term.Terms.freeze inp.t) tFrozen)
    (hpk_t : tFrozen.scope.packed.tail.val = []) (hpk_p : tFrozen.scope.packed.«private» = false) (hpk_l : tFrozen.scope.packed.leases = 0#usize)
    (hex_t : tFrozen.scope.extra.tail.val = []) (hex_p : tFrozen.scope.extra.«private» = false) (hex_l : tFrozen.scope.extra.leases = 0#usize)
    (hla_t : tFrozen.scope.level_args.tail.val = []) (hla_p : tFrozen.scope.level_args.«private» = false) (hla_l : tFrozen.scope.level_args.leases = 0#usize)
    (hwm_t : tFrozen.scope.wide_masks.tail.val = []) (hwm_p : tFrozen.scope.wide_masks.«private» = false) (hwm_l : tFrozen.scope.wide_masks.leases = 0#usize)
    (hna_t : tFrozen.scope.nats.tail.val = []) (hna_p : tFrozen.scope.nats.«private» = false) (hna_l : tFrozen.scope.nats.leases = 0#usize)
    (hst_t : tFrozen.scope.strs.tail.val = []) (hst_p : tFrozen.scope.strs.«private» = false) (hst_l : tFrozen.scope.strs.leases = 0#usize)
    (hfb_t : tFrozen.scope.free_bounds.tail.val = []) (hfb_p : tFrozen.scope.free_bounds.«private» = false) (hfb_l : tFrozen.scope.free_bounds.leases = 0#usize)
    (hhh_t : tFrozen.scope.hints.heads.tail = emptyHashMap U32 U32) (hhh_p : tFrozen.scope.hints.heads.«private» = false) (hhh_l : tFrozen.scope.hints.heads.leases = 0#usize)
    (hhp_t : tFrozen.scope.hints.previous.tail = emptyHashMap U32 U32) (hhp_p : tFrozen.scope.hints.previous.«private» = false) (hhp_l : tFrozen.scope.hints.previous.leases = 0#usize)
    (hfn : tFrozen.scope.free_names.data = emptyHashMap U128 U32)
    (hul_t : tFrozen.u.levels.tail.val = []) (hul_p : tFrozen.u.levels.«private» = false) (hul_l : tFrozen.u.levels.leases = 0#usize)
    (hum_t : tFrozen.u.map.tail = emptyHashMap level_ast.Univ U32) (hum_p : tFrozen.u.map.«private» = false) (hum_l : tFrozen.u.map.leases = 0#usize)
    (hpk_none : tFrozen.scope.hints.packed = none)
    (job : parse.Job)
    (hjobs : inp.jobs = alloc.vec.Vec.from [job] (singleton_len_le_usize job))
    (henv : inp.env = env2 tyId)
    (hthreads : inp.threads = oneThread)
    (hcheckers : inp.checkers = parse.checkers.Checkers.Process)
    (hstores : inp.stores = alloc.vec.Vec.new nbe.Store)
    (hbv : inp.base_verdicts = (nbe.Known.NONE, emptyHashMap U32 Bool))
    (htf : inp.transaction_failed = false)
    (hclique : inp.clique = none)
    (P : core.result.Result Unit (error_ast.Error error.Diagnostic) → Prop)
    (hworker : ∀ (work : parse.Work) (cc : alloc.sync.Arc env.CheckingCache),
      work.share = .Whole →
      work.budget = (4194304#usize, 226492416#usize) →
      work.jobs = alloc.sync.Arc.new (alloc.vec.Vec.from [job] (singleton_len_le_usize job)) →
      work.order = alloc.sync.Arc.new (alloc.vec.Vec.from [0#usize] (singleton_len_le_usize 0#usize)) →
      work.terms.scope.packed.base = tFrozen.scope.packed.base →
      work.terms.scope.packed.tail = alloc.vec.Vec.new scope_backend.PackedNode →
      work.terms.scope.packed.«private» = true →
      work.terms.scope.extra.base = tFrozen.scope.extra.base →
      work.terms.scope.extra.tail = alloc.vec.Vec.new (Std.Array U32 2#usize) →
      work.terms.scope.extra.«private» = true →
      work.terms.scope.level_args.tail = alloc.vec.Vec.new U32 →
      work.terms.scope.wide_masks.tail = alloc.vec.Vec.new U64 →
      work.terms.scope.nats.tail = alloc.vec.Vec.new (alloc.sync.Arc num_bigint.biguint.BigUint) →
      work.terms.scope.strs.tail = alloc.vec.Vec.new (alloc.sync.Arc String) →
      work.terms.scope.free_bounds.base = tFrozen.scope.free_bounds.base →
      work.terms.scope.free_bounds.tail = alloc.vec.Vec.new (Std.Array U32 2#usize) →
      work.terms.scope.base_len = tFrozen.scope.packed.base.len →
      work.terms.scope.subst_cache = emptyCache →
      work.terms.scope.abstract_cache = emptyCache →
      work.terms.scope.block_cache = emptyCache →
      work.terms.scope.free_names.data = emptyHashMap U128 U32 →
      work.terms.scope.hints.previous.tail = emptyHashMap U32 U32 →
      work.terms.scope.hints.heads.base = tFrozen.scope.hints.heads.base →
      work.terms.scope.hints.heads.tail = emptyHashMap U32 U32 →
      work.terms.scope.hints.heads.«private» = true →
      work.terms.scope.hints.min_id = tFrozen.scope.hints.min_id →
      work.terms.scope.hints.packed = none →
      work.terms.u.levels.base = tFrozen.u.levels.base →
      work.terms.u.levels.tail = alloc.vec.Vec.new level_ast.Univ →
      work.terms.u.map.base = tFrozen.u.map.base →
      work.terms.u.map.tail = emptyHashMap level_ast.Univ U32 →
      work.terms.u.map.«private» = true →
      work.env.checking_cache = some cc →
      work.env.names.base.len = 2#usize →
      work.env.names.tail = alloc.vec.Vec.new (alloc.sync.Arc Str) →
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
        (alloc.vec.Vec.deref work.env.names.base.values) 0#usize = Result.ok (some emptyStr) →
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc Str))
        (alloc.vec.Vec.deref work.env.names.base.values) 1#usize = Result.ok (some strD) →
      StoreInitFields work.store →
      let cp : term.TermsCheckpoint := {
        storage := {
          packed := work.terms.scope.packed.base.len, extra := work.terms.scope.extra.base.len,
          level_args := work.terms.scope.level_args.base.len, wide_masks := work.terms.scope.wide_masks.base.len,
          nats := work.terms.scope.nats.base.len, strs := work.terms.scope.strs.base.len },
        levels := work.terms.u.levels.base.len }
      let ws : parse.WorkerState parse.Cursor := {
        terms := work.terms, store := work.store, ranges := { next := 0#usize, «end» := 1#usize },
        env := alloc.sync.Arc.deref work.env, jobs := (alloc.sync.Arc.deref work.jobs).deref,
        order := (alloc.sync.Arc.deref work.order).deref, base := cp }
      let prog0 : parse.Progress := { «at» := 0#usize, budget := witnessBudget }
      ∃ (r1 : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic))
        (store1 : nbe.Store) (covered1 : alloc.vec.Vec (Usize × Usize)) (prog1 : parse.Progress)
        (qW : Cursor Generated.signature),
        QuietCursorOK (ThreadLocal.initial σ.p) qW ∧
        CursorEval (Body.SiteSource.catchWorkerCursor ws prog0 ()) qW ((r1, store1, covered1), prog1) ∧
          ∃ (qPost : Cursor Generated.signature)
            (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic)) (tFinal : term.Terms),
            P retFinal ∧
            QuietCursorOK hs.tls₀ qPost ∧
            ((r1 = .Ok () ∧ covered1 = alloc.vec.Vec.from [(0#usize, 1#usize)] (singleton_len_le_usize (0#usize, 1#usize)) ∧
                qPost = [] ∧ retFinal = .Ok () ∧ tFinal = tFrozen) ∨
             (∃ e : error_ast.Error error.Diagnostic,
                r1 = .Err (0#usize, e) ∧ covered1 = alloc.vec.Vec.new (Usize × Usize) ∧
                ∃ e', CursorEval (Body.Kernel.error.ErrorDiagnostic.import e tFrozen) qPost (e', tFinal) ∧
                  retFinal = .Err e'))) :
    ∃ (retFinal : core.result.Result Unit (error_ast.Error error.Diagnostic)) (inpFinal : parse.Input) (post : HostState),
      P retFinal ∧
      sessionLeaveState (endState pref) (.flush 0) inp retFinal inpFinal = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) retFinal post List.nil]) := by
  -- 1. Concrete starting cells and result/task channel allocations
  let c0 := σ.now.cells
  let h0 := c0.heap
  have hfr0 : h0.Fresh := by change σ.now.cells.heap.Fresh; rw [hs.cellsEq]; exact σ.start.heap.2.2
  have hm0_eq : c0.stdMutexes = StdMutexState.empty := by change σ.now.cells.stdMutexes = _; rw [hs.cellsEq]; exact σ.start.stdMutexes
  have hreg0 : h0.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀ := hs.lane₀Reg
  obtain ⟨hfr1, hchRes_s, hresTx_s, hresRx_s, hh1_ch, hh1_ep, hh1_ln,
          hh1_resTx, hh1_resRx, hh1_resFifo, hh1_pres⟩ := heap_createChannel_spec h0 hfr0 .result
  set chRes := (h0.createChannel .result).1
  set resTxId := (h0.createChannel .result).2.1
  set resRxId := (h0.createChannel .result).2.2.1
  set h1 := (h0.createChannel .result).2.2.2
  have hreg1 : h1.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀ :=
    (hh1_pres _ (.inl (fun h => by cases h)) (.inl (fun h => by cases h))).trans hreg0
  obtain ⟨hfr2, hchTask_s, htaskTx_s, htaskRx_s, hh2_ch, hh2_ep, hh2_ln,
          hh2_taskTx, hh2_taskRx, hh2_taskFifo, hh2_pres⟩ := heap_createChannel_spec h1 hfr1 .task
  set chTask := (h1.createChannel .task).1
  set taskTxId := (h1.createChannel .task).2.1
  set taskRxId := (h1.createChannel .task).2.2.1
  set h2 := (h1.createChannel .task).2.2.2
  have hreg2 : h2.read ⟨.lane, hs.lane₀, .threadLocal⟩ = some hs.tls₀ :=
    (hh2_pres _ (.inl (fun h => by cases h)) (.inl (fun h => by cases h))).trans hreg1
  have hh2_resTx : h2.read (WorkerHeap.endpoint .result .sender resTxId) = some chRes :=
    (hh2_pres _ (.inl (fun h => by cases h)) (.inr (by dsimp [WorkerHeap.endpoint, WorkerHeap.fifo]; omega))).trans hh1_resTx
  have hh2_resRx : h2.read (WorkerHeap.endpoint .result .receiver resRxId) = some chRes :=
    (hh2_pres _ (.inl (fun h => by cases h)) (.inr (by dsimp [WorkerHeap.endpoint, WorkerHeap.fifo]; omega))).trans hh1_resRx
  have hh2_resFifo : h2.read (WorkerHeap.fifo .result chRes) = some ⟨some resRxId, [resTxId], []⟩ :=
    (hh2_pres _ (.inr (by dsimp [WorkerHeap.endpoint, WorkerHeap.fifo]; omega)) (.inl (fun h => by cases h))).trans hh1_resFifo
  have hch_ne : chRes.serial ≠ chTask.serial := by omega
  let resTx : std.sync.mpsc.Sender WorkerValue := ⟨resTxId.serial⟩
  let resRx : std.sync.mpsc.Receiver WorkerValue := ⟨resRxId.serial⟩
  let taskTx : std.sync.mpsc.Sender parse.checkers.Task := ⟨taskTxId.serial⟩
  let taskRx : std.sync.mpsc.Receiver parse.checkers.Task := ⟨taskRxId.serial⟩
  -- 2. Instantiate flush_cursorEval_gen and hworker
  obtain ⟨qPre, work, cc, hqPre, hshare, hbudget, hwjobs, hworder,
          hwpk_b, hwpk_t, hwpk_p, hwex_b, hwex_t, hwex_p, hwla_t, hwwm_t, hwna_t, hwst_t,
          hwfb_b, hwfb_t, hwbl, hwsub, hwabs, hwblk, hwfn, hwhp, hwhh_b, hwhh_t, hwhh_p,
          hwhm, hwhpk, hwul_b, hwul_t, hwum_b, hwum_t, hwum_p,
          hwcc, hwnbl, hwnt, hwn0, hwn1, hwstore, hflushAll⟩ :=
    flush_cursorEval_gen inp tyId tFrozen ht_freeze
      hpk_t hpk_p hpk_l hex_t hex_p hex_l hla_t hla_p hla_l hwm_t hwm_p hwm_l
      hna_t hna_p hna_l hst_t hst_p hst_l hfb_t hfb_p hfb_l hhh_t hhh_p hhh_l
      hhp_t hhp_p hhp_l hfn hul_t hul_p hul_l hum_t hum_p hum_l hpk_none
      job hjobs henv hthreads hcheckers hstores hbv htf hclique
      resTx resRx taskTx taskRx (h2.next .lane) 0
  let cp : term.TermsCheckpoint := {
    storage := {
      packed := work.terms.scope.packed.base.len, extra := work.terms.scope.extra.base.len,
      level_args := work.terms.scope.level_args.base.len, wide_masks := work.terms.scope.wide_masks.base.len,
      nats := work.terms.scope.nats.base.len, strs := work.terms.scope.strs.base.len },
    levels := work.terms.u.levels.base.len }
  let ws : parse.WorkerState parse.Cursor := {
    terms := work.terms, store := work.store, ranges := { next := 0#usize, «end» := 1#usize },
    env := alloc.sync.Arc.deref work.env, jobs := (alloc.sync.Arc.deref work.jobs).deref,
    order := (alloc.sync.Arc.deref work.order).deref, base := cp }
  let prog0 : parse.Progress := { «at» := 0#usize, budget := witnessBudget }
  obtain ⟨r1, store1, covered1, prog1, qW, hqW, hevalW, hpostCont⟩ :=
    hworker work cc hshare hbudget hwjobs hworder
      hwpk_b hwpk_t hwpk_p hwex_b hwex_t hwex_p hwla_t hwwm_t hwna_t hwst_t
      hwfb_b hwfb_t hwbl hwsub hwabs hwblk hwfn hwhp hwhh_b hwhh_t hwhh_p
      hwhm hwhpk hwul_b hwul_t hwum_b hwum_t hwum_p
      hwcc hwnbl hwnt hwn0 hwn1 hwstore
  let taskVal : parse.checkers.Task := parse.checkers.Task.Check work resTx
  let workerRes : WorkerValue := (r1, store1, prog1.budget.large_release, false, covered1)
  obtain ⟨h3, h4, h5, h6, h7, h8, wLane, taskTxCloneId, hwLane_c, hwLane_ne, hwLane_s,
          hh3_send, hreg3, hreg4, hh4_regW, hh5_recv, hh5_regW, hh6_clone, hh6_regW,
          hh7_send, hreg7, hh8_recv, hreg8⟩ :=
    flush_oneWorker_heap_tail h2 hfr2 hs.lane₀ hs.tls₀ chRes chTask resTxId resRxId taskTxId taskRxId
      hch_ne (by omega) (by omega) (by omega) (by omega)
      hreg2 hh2_taskTx hh2_taskRx hh2_taskFifo hh2_resTx hh2_resRx hh2_resFifo
      (σ.log.length + 1 + 2 * qPre.length + 11) (σ.log.length + 1 + 2 * qPre.length + 23 + 2 * qW.length + 9)
      taskVal workerRes
  obtain ⟨qPost, retFinal, tFinal, hP_ret, hqPost, hcase⟩ := hpostCont
  -- 3. Instantiate caller flush cursor eval & worker serve_loop cursor eval
  let idleEmpty : std.sync.poison.mutex.Mutex (alloc.vec.Vec parse.checkers.Thread) :=
    ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩
  let handleM : parse.checkers.Handle WorkerValue := ⟨0, resRx⟩
  let taskTxClone : std.sync.mpsc.Sender parse.checkers.Task := ⟨taskTxCloneId.serial⟩
  let idlePushed : std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread) :=
    ⟨0, alloc.vec.Vec.from [taskTxClone] (singleton_len_le_usize taskTxClone)⟩
  let start : ThreadStart := ((taskRx, taskTx), parse.checkers.Checkers.Process)
  let qDisp : Cursor Generated.signature :=
    flushDispCursor resTx resRx taskTx taskRx idleEmpty handleM taskVal start (h2.next .lane)
  let qWait : Cursor Generated.signature :=
    [⟨.mutexIntoInner, handleM, .Ok resRx, 0⟩,
      ⟨.recv .result, resRx, .Ok workerRes, 0⟩ ]
  let q7 : Cursor Generated.signature :=
    [⟨.recv .task, taskRx, .Ok taskVal, 0⟩,
      ⟨.catchWorker_parse_worker_entry_0, (ws, prog0, ()), (.Ok (r1, store1, covered1), prog1), 0⟩,
      ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, idleEmpty, 0⟩,
      ⟨.mutexLock .idle, idleEmpty, .Ok ⟨0, alloc.vec.Vec.new parse.checkers.Thread⟩, 0⟩,
      ⟨.senderClone .task, taskTx, taskTxClone, 0⟩,
      ⟨.mutexUnlock .idle, idlePushed, (), 0⟩,
      ⟨.send .result, (resTx, workerRes), .Ok (), 0⟩ ]
  obtain ⟨inpFinal, hFlushEval0⟩ := hflushAll r1 store1 prog1.budget.large_release covered1 qPost retFinal tFinal hcase
  have hcp_ok : term.Terms.checkpoint work.terms = Result.ok cp :=
    terms_checkpoint_ok work.terms (by rw [hwpk_t]; simp) (by rw [hwex_t]; simp)
      (by rw [hwla_t]; simp) (by rw [hwwm_t]; simp)
      (by rw [hwna_t]; simp) (by rw [hwst_t]; simp)
      (by rw [hwul_t]; simp)
  have hordLen : (alloc.sync.Arc.deref work.order).len = 1#usize := by
    rw [hworder]; exact uscalar_eq_of_val (by simp [alloc.sync.Arc.deref, alloc.sync.Arc.new, alloc.vec.Vec.len])
  have hWorkerEval0 := serve_loop_cursorEval_one_task taskRx taskTx taskTxClone resTx work
    hshare hbudget hordLen cp hcp_ok r1 store1 covered1 prog1
  -- 4. Build reticketed BodyPrefixes for caller (fCaller) and worker (fWorker)
  let j0 := σ.now.nextTicket
  let j1 := j0 + 1
  let j2 := j1 + qPre.length
  let jW := j2 + 9
  let j3 := jW + 8 + qW.length
  let j4 := j3 + 2
  let fCaller : Nat → Nat := fun i => if i < qPre.length + 9 then j1 + i else j1 + i + (8 + qW.length)
  let fWorker : Nat → Nat := fun i => if i < 2 then jW + 1 + i else jW + 1 + i + qW.length
  have hFlushEvalCode : (σ.code (.abi (.flush 0) inp)).body.eval (σ.code (.abi (.flush 0) inp)).body.entry
      (qPre ++ qDisp ++ qWait ++ qPost) =
      .ok ((σ.code (.abi (.flush 0) inp)).pack ⟨retFinal, inpFinal⟩, List.nil) := by
    have hF := hFlushEval0 List.nil
    rw [List.append_nil] at hF
    exact entryEval_congr (σ.pinned.abi (.flush 0) inp) hF
  obtain ⟨lastC, hprefC0, hdoneC⟩ := Body.finished_of_eval hFlushEvalCode
  have hprefC_all : BodyPrefix (σ.code (.abi (.flush 0) inp)).body (.running (σ.code (.abi (.flush 0) inp)).body.entry)
      (cursorEvents (reticket fCaller 0 (qPre ++ qDisp ++ qWait ++ qPost))) (.running lastC) := by
    have hrt := BodyPrefix.retick hprefC0 fCaller 0
    rw [retickEvents_cursorEvents] at hrt
    simpa [retickState] using hrt
  have hrtC_split := reticket_flush_caller_split j0 qPre qDisp qWait qPost qW rfl rfl
  have hce_app : ∀ xs ys : Cursor Generated.signature, cursorEvents (xs ++ ys) = cursorEvents xs ++ cursorEvents ys :=
    fun xs ys => List.flatMap_append
  rw [hrtC_split, hce_app, hce_app, hce_app] at hprefC_all
  obtain ⟨sC_pre, hprefC_pre, hprefC_r1⟩ := BodyPrefix.split_append hprefC_all
  obtain ⟨sC_disp, hprefC_disp, hprefC_r2⟩ := BodyPrefix.split_append hprefC_r1
  obtain ⟨sC_wait, hprefC_wait, hprefC_post⟩ := BodyPrefix.split_append hprefC_r2
  have hWorkerEvalCode : (σ.code (.thread start)).body.eval (σ.code (.thread start)).body.entry
      (q7 ++ List.cons ⟨.recv .task, taskRx, .Err (), 0⟩ List.nil) =
      .ok ((σ.code (.thread start)).pack (), List.nil) := by
    have hW := hWorkerEval0 List.nil
    rw [List.append_nil] at hW
    exact entryEval_congr (σ.pinned.thread start) hW
  obtain ⟨lastW, hprefW0, _⟩ := Body.finished_of_eval hWorkerEvalCode
  have hprefW_all : BodyPrefix (σ.code (.thread start)).body (.running (σ.code (.thread start)).body.entry)
      (cursorEvents (reticket fWorker 0 (q7 ++ List.cons ⟨.recv .task, taskRx, .Err (), 0⟩ List.nil))) (.running lastW) := by
    have hrt := BodyPrefix.retick hprefW0 fWorker 0
    rw [retickEvents_cursorEvents] at hrt
    simpa [retickState] using hrt
  rw [reticket_append, hce_app] at hprefW_all
  obtain ⟨sW_end, hprefW_q7, _⟩ := BodyPrefix.split_append hprefW_all
  exact flush_oneWorker_replay hs inp inpFinal retFinal hinp0 P hP_ret
    h0 h1 h2 h3 h4 h5 h6 h7 h8 rfl hm0_eq
    wLane resTxId resRxId taskTxId taskRxId taskTxCloneId
    resTx resRx taskTx taskTxClone taskRx idleEmpty handleM idlePushed
    taskVal start ws prog0 r1 store1 covered1 prog1 workerRes
    qPre qDisp qWait qPost qW q7 sC_pre sC_disp sC_wait lastC sW_end
    rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl hwLane_c
    hreg0 hreg1 hreg2 hreg3 hreg4 hreg7 hreg8
    hwLane_ne hwLane_s hh3_send hh4_regW hh5_recv hh5_regW hh6_clone hh6_regW hh7_send hh8_recv
    hqPre hqW hqPost hevalW rfl rfl rfl
    hprefC_pre hprefC_disp hprefC_wait hprefC_post hdoneC hprefW_q7

/-- Step 7a (`flush` on `def D : Type := Prop`): from the good run's reached concrete state, the flush
returns `.Ok ()` and extends the caller serial runtime by its flush event via a 2-lane concurrent replay
of caller (`lane₀`) and checking worker (`wLane`). -/
theorem step_flush_good {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    {dep : node_memo.NodeMemo Bool}
    (h0 : (endState pref).inputs 0 = some { witnessInp5_good with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 }) :
    ∃ (inp₆ : parse.Input) (post : HostState),
      sessionLeaveState (endState pref) (.flush 0)
        { witnessInp5_good with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 } (.Ok ()) inp₆ = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) (.Ok ()) post List.nil]) := by
  let inp := { witnessInp5_good with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 }
  obtain ⟨retFinal, inpFinal, post, hretOk, hleave, hexec⟩ :=
    execPinnedConcurrent_snoc_flush_oneWorker hs inp h0 1#u32 termsFrozen_good
      quietEval_terms_freeze_good
      (by simp [termsFrozen_good, scopeFrozen]) rfl rfl
      (by simp [termsFrozen_good, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_good, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_good, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_good, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_good, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_good, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by simp [termsFrozen_good]) rfl rfl
      rfl rfl rfl rfl
      (jobDef 1#u32 witnessLimits) rfl rfl rfl rfl rfl rfl rfl rfl
      (· = .Ok ())
      (by
        intro work cc hshare hbudget hwjobs hworder
          hwpk_b hwpk_t hwpk_p hwex_b hwex_t hwex_p hwla_t hwwm_t hwna_t hwst_t
          hwfb_b hwfb_t hwbl hwsub hwabs hwblk hwfn hwhp hwhh_b hwhh_t hwhh_p
          hwhm hwhpk hwul_b hwul_t hwum_b hwum_t hwum_p
          hwcc hwnbl hwnt hwn0 hwn1 hwstore cp ws prog0
        have hcc_ok : ∃ dm, env.Environment.impl.checking_cache (alloc.sync.Arc.deref work.env) = Result.ok dm :=
          ⟨some cc, by
            unfold env.Environment.impl.checking_cache core.option.Option.as_deref core.ops.deref.DerefArc
            rw [show (alloc.sync.Arc.deref work.env).checking_cache = some cc from hwcc]
            simp [alloc.sync.Arc.deref, bind_ok]⟩
        have hp_len : 2 ≤ (alloc.vec.Vec.deref work.terms.scope.packed.base.values).val.length := by
          rw [hwpk_b]; simp [termsFrozen_good, scopeFrozen, alloc.vec.Vec.deref]
        have hp0 : (alloc.vec.Vec.deref work.terms.scope.packed.base.values).val[0]'(by omega) = packedSort 0#u32 := by
          simp [hwpk_b, termsFrozen_good, scopeFrozen, alloc.vec.Vec.deref]
        have hp1 : (alloc.vec.Vec.deref work.terms.scope.packed.base.values).val[1]'(by omega) = packedSort 1#u32 := by
          simp [hwpk_b, termsFrozen_good, scopeFrozen, alloc.vec.Vec.deref]
        have hu0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
            (alloc.vec.Vec.deref work.terms.u.levels.base.values) 0#usize = Result.ok (some .Zero) := by
          rw [hwul_b]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [termsFrozen_good, alloc.vec.Vec.deref]
        have hu1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
            (alloc.vec.Vec.deref work.terms.u.levels.base.values) 1#usize = Result.ok (some (.Succ 0#u32)) := by
          rw [hwul_b]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [termsFrozen_good, alloc.vec.Vec.deref]
        obtain ⟨t', s', budget', hone⟩ := quietEval_check_one_good (tls := ThreadLocal.initial σ.p)
          hsize work.terms (alloc.sync.Arc.deref work.env) work.store (jobDef 1#u32 witnessLimits) cp witnessBudget
          hwstore rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
          (alloc.vec.Vec.deref work.terms.scope.packed.base.values)
          (alloc.vec.Vec.deref work.terms.scope.extra.base.values)
          hwpk_p hwex_p rfl rfl hcc_ok hp_len hp0 hp1
          (by rw [hwpk_b]; simp [termsFrozen_good, scopeFrozen])
          hu0 hu1 (by rw [hwul_b]; simp [termsFrozen_good])
          (by rw [hwbl]; simp [termsFrozen_good, scopeFrozen])
          (by rw [hwbl, hwpk_b]) rfl rfl rfl rfl rfl rfl rfl
          (by rw [hwpk_t]; simp) (by rw [hwex_t]; simp)
          (by rw [hwla_t]; simp) (by rw [hwwm_t]; simp)
          (by rw [hwna_t]; simp) (by rw [hwst_t]; simp)
          (by rw [hwfb_b]; rfl) (by rw [hwfb_t]; simp)
          (by rw [hwsub]; rfl) (by rw [hwabs]; rfl) (by rw [hwblk]; rfl)
          hwfn hwhh_t hwhp (by rw [hwul_t]; simp)
        have hcw := quietEval_catchWorkerCursor_good ws prog0 (jobDef 1#u32 witnessLimits)
          (by dsimp [ws]; rw [hwjobs]; rfl) (by dsimp [ws]; rw [hworder]; rfl) rfl hone
        obtain ⟨qW, hqW, hevalW⟩ := hcw.toCursorEval
        refine ⟨.Ok (), s', alloc.vec.Vec.from [(0#usize, 1#usize)] (singleton_len_le_usize (0#usize, 1#usize)), { «at» := 0#usize, budget := budget' },
          qW, hqW, hevalW, ?_⟩
        exact ⟨[], .Ok (), termsFrozen_good, rfl, (fun _ h => nomatch h), .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  subst hretOk
  exact ⟨inpFinal, post, hleave, hexec⟩

/-- Step 7b (`flush` on `def D : Prop := Prop`): from the bad run's reached concrete state, the flush
returns `.Err err` (its checking worker rejecting `Prop : Prop` with a type mismatch) and extends
the caller serial runtime by its flush event via a 2-lane concurrent replay of caller and worker. -/
theorem step_flush_bad {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ)
    (hsize : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n)
    {dep : node_memo.NodeMemo Bool}
    (h0 : (endState pref).inputs 0 = some { witnessInp3_bad with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 }) :
    ∃ (err : KernelError) (inp₄ : parse.Input) (post : HostState),
      sessionLeaveState (endState pref) (.flush 0)
        { witnessInp3_bad with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 } (.Err err) inp₄ = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) (.Err err) post List.nil]) := by
  let inp := { witnessInp3_bad with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 }
  obtain ⟨retFinal, inpFinal, post, ⟨err, hretErr⟩, hleave, hexec⟩ :=
    execPinnedConcurrent_snoc_flush_oneWorker hs inp h0 0#u32 termsFrozen_bad
      quietEval_terms_freeze_bad
      (by simp [termsFrozen_bad, scopeFrozen]) rfl rfl
      (by simp [termsFrozen_bad, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_bad, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_bad, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_bad, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_bad, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      (by simp [termsFrozen_bad, scopeFrozen, emptyStorage, emptyArena]) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by simp [termsFrozen_bad]) rfl rfl
      rfl rfl rfl rfl
      (jobDef 0#u32 witnessLimits) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun r => ∃ err, r = .Err err)
      (by
        intro work cc hshare hbudget hwjobs hworder
          hwpk_b hwpk_t hwpk_p hwex_b hwex_t hwex_p hwla_t hwwm_t hwna_t hwst_t
          hwfb_b hwfb_t hwbl hwsub hwabs hwblk hwfn hwhp hwhh_b hwhh_t hwhh_p
          hwhm hwhpk hwul_b hwul_t hwum_b hwum_t hwum_p
          hwcc hwnbl hwnt hwn0 hwn1 hwstore cp ws prog0
        have hcc_ok : ∃ dm, env.Environment.impl.checking_cache (alloc.sync.Arc.deref work.env) = Result.ok dm :=
          ⟨some cc, by
            unfold env.Environment.impl.checking_cache core.option.Option.as_deref core.ops.deref.DerefArc
            rw [show (alloc.sync.Arc.deref work.env).checking_cache = some cc from hwcc]
            simp [alloc.sync.Arc.deref, bind_ok]⟩
        have hp_len : 1 ≤ (alloc.vec.Vec.deref work.terms.scope.packed.base.values).val.length := by
          rw [hwpk_b]; simp [termsFrozen_bad, scopeFrozen, alloc.vec.Vec.deref]
        have hp0 : (alloc.vec.Vec.deref work.terms.scope.packed.base.values).val[0]'(by omega) = packedSort 0#u32 := by
          simp [hwpk_b, termsFrozen_bad, scopeFrozen, alloc.vec.Vec.deref]
        have hp_base0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
            (alloc.vec.Vec.deref work.terms.scope.packed.base.values) 0#usize = Result.ok (some (packedSort 0#u32)) := by
          rw [hwpk_b]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [termsFrozen_bad, scopeFrozen, alloc.vec.Vec.deref]
        have hp_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
            (alloc.vec.Vec.deref work.terms.scope.packed.base.values) 1#usize = Result.ok none := by
          rw [hwpk_b]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [termsFrozen_bad, scopeFrozen, alloc.vec.Vec.deref]
        have hl_get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
            (alloc.vec.Vec.deref work.terms.u.levels.base.values) 0#usize = Result.ok (some .Zero) := by
          rw [hwul_b]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [termsFrozen_bad, alloc.vec.Vec.deref]
        have hl_none1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice level_ast.Univ)
            (alloc.vec.Vec.deref work.terms.u.levels.base.values) 1#usize = Result.ok none := by
          rw [hwul_b]; unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
          simp [termsFrozen_bad, alloc.vec.Vec.deref]
        obtain ⟨t', s', budget', hone⟩ := quietEval_check_one_bad (tls := ThreadLocal.initial σ.p)
          hsize work.terms (alloc.sync.Arc.deref work.env) work.store (jobDef 0#u32 witnessLimits) cp witnessBudget
          hwstore rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
          (alloc.vec.Vec.deref work.terms.scope.packed.base.values)
          (alloc.vec.Vec.deref work.terms.scope.extra.base.values)
          hwpk_p hwex_p rfl rfl hcc_ok hp_len hp0
          (by rw [hwpk_b]; rfl) hp_base0 hp_none1 hwpk_t (by rw [hwbl]; rfl)
          hwhpk hwhm hwhh_p hwhh_t hwhh_b hwum_p hwum_t hwum_b
          (by rw [hwul_b]; rfl) hl_get0 hl_none1 hwul_t hwnbl hwnt hwn0 hwn1
        have hcw := quietEval_catchWorkerCursor_bad ws prog0 (jobDef 0#u32 witnessLimits)
          (by dsimp [ws]; rw [hwjobs]; rfl) (by dsimp [ws]; rw [hworder]; rfl) rfl hone
        obtain ⟨qW, hqW, hevalW⟩ := hcw.toCursorEval
        refine ⟨_, s', alloc.vec.Vec.new (Usize × Usize), { «at» := 0#usize, budget := budget' },
          qW, hqW, hevalW, ?_⟩
        obtain ⟨diag', tFinal, himp⟩ := quietEval_error_import_bad (tls := hs.tls₀)
        obtain ⟨qPost, hqPost, hevalPost⟩ := himp.toCursorEval
        exact ⟨qPost, .Err (error_ast.Error.Invalid diag'), tFinal, ⟨_, rfl⟩, hqPost,
          .inr ⟨_, rfl, rfl, error_ast.Error.Invalid diag', hevalPost, rfl⟩⟩)
  subst hretErr
  exact ⟨err, inpFinal, post, hleave, hexec⟩

/-! ### Assembling `NonVacuous (Runs b)` -/

end -- noncomputable section
end Leap.Statement

@[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.Host.Transfer (ArcReplyOK)
open Leap.Refinement.Fixpoint (bind_eq_ok)

/-- Left conjunct of `NonVacuous (Runs b)` (7-call accepting run `D : Type := Prop`), assembled via
`callerSerial_nil`, six concrete `callerSerial_snoc_entry` steps, and `step_flush_good`. -/
theorem non_vacuous_good {b : BuildIdentity} (host : StdLibAndImagePremises b) :
    ∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
      let sig : Kernel.declaration.Signature :=
        ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
      let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
      Runs b ([
        ⟨.newInput threads, iid⟩,
        ⟨.mkStrName iid 0#u32 "D", nD⟩,
        ⟨.level iid (.Succ 0#u32), l1⟩,
        ⟨.node iid (.«Sort» 0#u32), eProp⟩,
        ⟨.node iid (.«Sort» l1), eType⟩,
        ⟨.declare iid d, .Ok ()⟩,
        ⟨.flush iid, .Ok ()⟩
      ]) := by
  obtain ⟨σ₀, ⟨hs₀⟩⟩ := callerSerial_nil host.kernelImage
  have hdecl_eq : (declaration.Declaration.Definition
      ⟨1#u32, alloc.vec.Vec.from List.nil (by simp [Usize.max]), 1#u32⟩ 0#u32 .Abbrev .Safe) = declDef 1#u32 := by
    unfold declDef; congr 2
  obtain ⟨σ₁, ⟨hs₁⟩⟩ := callerSerial_snoc_entry hs₀ (c := .newInput oneThread) (args := ()) (ret := 0)
    (out := witnessInp0) (delta := []) rfl rfl
    ⟨rfl, fun j => if hj : j = 0 then by simp [endState, HostState.empty, setKey, sessionArmWitness, hj]; rfl else by simp [endState, HostState.empty, setKey, hj], rfl, rfl, rfl, rfl, rfl, rfl⟩
    (quietEval_newInput.toEntryEval)
  obtain ⟨σ₂, ⟨hs₂⟩⟩ := callerSerial_snoc_entry hs₁ (c := .mkStrName 0 0#u32 "D") (args := ⟨witnessInp0, strD_fits⟩)
    (ret := 1#u32) (out := witnessInp1) (delta := []) (sessionArgsAt_strName rfl strD_fits) rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 witnessInp1⟩
    (quietEval_strName_D.toEntryEval)
  obtain ⟨σ₃, ⟨hs₃⟩⟩ := callerSerial_snoc_entry hs₂ (c := .level 0 (.Succ 0#u32)) (args := witnessInp1)
    (ret := 1#u32) (out := witnessInp2) (delta := []) rfl rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 witnessInp2⟩
    (quietEval_level_one.toEntryEval)
  obtain ⟨σ₄, ⟨hs₄⟩⟩ := callerSerial_snoc_entry hs₃ (c := .node 0 (.«Sort» 0#u32)) (args := witnessInp2)
    (ret := 0#u32) (out := witnessInp3_good) (delta := []) rfl rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 witnessInp3_good⟩
    (quietEval_node_prop_good.toEntryEval)
  obtain ⟨σ₅, ⟨hs₅⟩⟩ := callerSerial_snoc_entry hs₄ (c := .node 0 (.«Sort» 1#u32)) (args := witnessInp3_good)
    (ret := 1#u32) (out := witnessInp4_good) (delta := []) rfl rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 witnessInp4_good⟩
    (quietEval_node_type_good.toEntryEval)
  obtain ⟨dep, hdecl⟩ := quietEval_declare_def_good (tls := hs₅.tls₀) hs₅.tls₀Init
  obtain ⟨σ₆, ⟨hs₆⟩⟩ := callerSerial_snoc_entry hs₅
    (c := .declare 0 (declDef 1#u32)) (args := witnessInp4_good) (ret := .Ok ())
    (out := { witnessInp5_good with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 })
    (delta := [(1#u32, envDeclDef 1#u32)]) rfl rfl
    ⟨rfl, mapDeltaMatches_declDef 1#u32, canonicalDeltaOrder_declDef _ _ 1#u32,
      frameUpdateInput_setKey _ 0 _⟩
    (hdecl.toEntryEval)
  obtain ⟨inp₆, post, -, hexec⟩ := step_flush_good hs₆ host.sizeOfTotal rfl
  refine ⟨oneThread, 0, 1#u32, 1#u32, 0#u32, 1#u32, ?_⟩
  dsimp only
  rw [hdecl_eq]
  simpa [serialEvent] using runs_of_execPinnedConcurrent hexec

/-- Right conjunct of `NonVacuous (Runs b)` (5-call rejecting run `D : Prop := Prop`), assembled via
`callerSerial_nil`, four concrete `callerSerial_snoc_entry` steps, and `step_flush_bad`. -/
theorem non_vacuous_bad {b : BuildIdentity} (host : StdLibAndImagePremises b) :
    ∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
      let sig : Kernel.declaration.Signature :=
        ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
      let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
      Runs b ([
        ⟨.newInput threads, iid⟩,
        ⟨.mkStrName iid 0#u32 "D", nD⟩,
        ⟨.node iid (.«Sort» 0#u32), eProp⟩,
        ⟨.declare iid d, .Ok ()⟩,
        ⟨.flush iid, .Err err⟩
      ]) := by
  obtain ⟨σ₀, ⟨hs₀⟩⟩ := callerSerial_nil host.kernelImage
  have hdecl_eq : (declaration.Declaration.Definition
      ⟨1#u32, alloc.vec.Vec.from List.nil (by simp [Usize.max]), 0#u32⟩ 0#u32 .Abbrev .Safe) = declDef 0#u32 := by
    unfold declDef; congr 2
  obtain ⟨σ₁, ⟨hs₁⟩⟩ := callerSerial_snoc_entry hs₀ (c := .newInput oneThread) (args := ()) (ret := 0)
    (out := witnessInp0) (delta := []) rfl rfl
    ⟨rfl, fun j => if hj : j = 0 then by simp [endState, HostState.empty, setKey, sessionArmWitness, hj]; rfl else by simp [endState, HostState.empty, setKey, hj], rfl, rfl, rfl, rfl, rfl, rfl⟩
    (quietEval_newInput.toEntryEval)
  obtain ⟨σ₂, ⟨hs₂⟩⟩ := callerSerial_snoc_entry hs₁ (c := .mkStrName 0 0#u32 "D") (args := ⟨witnessInp0, strD_fits⟩)
    (ret := 1#u32) (out := witnessInp1) (delta := []) (sessionArgsAt_strName rfl strD_fits) rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 witnessInp1⟩
    (quietEval_strName_D.toEntryEval)
  obtain ⟨σ₃, ⟨hs₃⟩⟩ := callerSerial_snoc_entry hs₂ (c := .node 0 (.«Sort» 0#u32)) (args := witnessInp1)
    (ret := 0#u32) (out := witnessInp2_bad) (delta := []) rfl rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 witnessInp2_bad⟩
    (quietEval_node_prop_bad.toEntryEval)
  obtain ⟨dep, hdecl⟩ := quietEval_declare_def_bad (tls := hs₃.tls₀) hs₃.tls₀Init
  obtain ⟨σ₄, ⟨hs₄⟩⟩ := callerSerial_snoc_entry hs₃
    (c := .declare 0 (declDef 0#u32)) (args := witnessInp2_bad) (ret := .Ok ())
    (out := { witnessInp3_bad with dependencies := dep, dep_todo := alloc.vec.Vec.new U32 })
    (delta := [(1#u32, envDeclDef 0#u32)]) rfl rfl
    ⟨rfl, mapDeltaMatches_declDef 0#u32, canonicalDeltaOrder_declDef _ _ 0#u32,
      frameUpdateInput_setKey _ 0 _⟩
    (hdecl.toEntryEval)
  obtain ⟨err, inp₄, post, -, hexec⟩ := step_flush_bad hs₄ host.sizeOfTotal rfl
  refine ⟨oneThread, 0, 1#u32, 0#u32, err, ?_⟩
  dsimp only
  rw [hdecl_eq]
  simpa [serialEvent] using runs_of_execPinnedConcurrent hexec

/-- Full `NonVacuous (Runs b)` assembly directly from `(host : ExtractionAndHostPremises b)`. -/
theorem non_vacuous_of_host {b : BuildIdentity} (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) :=
  ⟨non_vacuous_good host, non_vacuous_bad host⟩

end Leap.Statement

end -- @[expose] public section
