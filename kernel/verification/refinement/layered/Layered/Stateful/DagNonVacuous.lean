import Layered.Stateful.DagSim
import Layered.Stateful.DagWitnessEval
import LeapRefinement.Statement.NonVacuous
import Aeneas.Std.Core.Core
import Aeneas.Std.Scalar.EqOrd
import Aeneas.Std.Alloc.Vec.IntoIter

/-!
# Concrete two-process non-vacuity witness (`Layered.Stateful.DagNonVacuous`)

Exhibits a concrete two-process family `[tr₀, tr₁]` with rank-based `DagWiring [tr₀, tr₁]` over an
empty module `M` (index `0`, fixed toolchain digest, no imports, no partial axioms, source provenance):
process 0 creates an ordinary input (`newInput oneThread`), names module `0` as `"M"`, opens the
module artifact (`beginModuleArtifact`), and commits it (`commitModuleArtifact`), emitting `(bytes, hash)`;
process 1 creates an ordinary input (`newInput oneThread`), names module `0` as `"M"`, and imports
the exact same `(bytes, hash)` (`importModuleArtifact`), returning `.source`.

This witness establishes that the hypotheses of `Leap.Statement.MultiProcess.kernel_sound` are jointly satisfiable on a
non-trivial cross-process module import without BLAKE3 collision. Because the example module is
empty, it makes no claim about replaying declarations.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Generated
  Leap.Host.Occurrence
open Leap.Host.Transfer (ArcReplyOK)
open Leap.Refinement.Fixpoint (bind_eq_ok)

/-! ### 1. Public statement -/

/-- A concrete two-process non-vacuity witness for `Leap.Statement.MultiProcess.kernel_sound` over an empty module:
process 0 commits an empty module artifact and process 1 imports the exact same bytes and hash,
satisfying `RunsM6`, `DagWiring`, and `¬ HasBlake3CollisionM6`. This exhibits a valid cross-process
module import over an empty module and makes no claim about replaying a declaration. -/
def TwoProcessCommitImportWitness (b : BuildIdentity) : Prop :=
  ∃ (tr₀ tr₁ : MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance [tr₀, tr₁]),
    (∀ (k : Nat) (tr : MultiProcess.Transcript), ([tr₀, tr₁] : List MultiProcess.Transcript)[k]? = some tr →
      MultiProcess.Runs b (MultiProcess.UsedSnapshotWrite W k) tr) ∧
    ¬ MultiProcess.HasBlake3Collision [tr₀, tr₁] ∧
    ∃ (iCommit iImport : Nat) (iid₀ iid₁ : InputId) (cp : MultiProcess.ModuleTokenId)
      (arg : MultiProcess.AbiModuleArg) (bytes : List UInt8) (hash : Model.Digest) (prov : Model.Provenance),
      tr₀[iCommit]? = some ⟨.commitModuleArtifact iid₀ cp arg prov, .Ok (bytes, hash)⟩ ∧
      tr₁[iImport]? = some ⟨.importModuleArtifact iid₁ arg bytes hash, .Ok prov⟩ ∧
      W.importSrc ⟨1, iImport⟩ = some ⟨0, iCommit⟩

/-! ### 2. Serial M6 replay with quiet sites and checkpoint draws -/

section SerialM6Replay

/-- Number of log labels emitted by replaying a `QuietOrDrawCursorOK` cursor: 3 labels per
checkpoint draw (`beginSite`, `draw`, `returnSite`), 2 labels per immediate quiet site. -/
private def qdLabelActions {p : Nat} (lane : ResourceId p .lane) :
    Cursor Generated.signature → List (AtomicEvent p)
  | [] => []
  | r :: rs =>
      match r.site with
      | .atomicUpdate =>
          ⟨lane, [], .other⟩ :: ⟨lane, [], .other⟩ :: ⟨lane, [], .other⟩ :: qdLabelActions lane rs
      | _ =>
          ⟨lane, [], .other⟩ :: ⟨lane, [], siteAction r⟩ :: qdLabelActions lane rs

private theorem qdLabelActions_quiet {p : Nat} (lane : ResourceId p .lane)
    {tls : ThreadLocal p} {r : ReplyAt Generated.signature} {rs : Cursor Generated.signature}
    (hr : QuietCursorOK tls (List.cons r List.nil)) :
    qdLabelActions lane (r :: rs) =
      ⟨lane, [], .other⟩ :: ⟨lane, [], siteAction r⟩ :: qdLabelActions lane rs := by
  rcases r with ⟨k, a, v, t⟩
  have hmem := hr _ List.mem_cons_self
  cases k <;> simp [qdLabelActions] at hmem ⊢

/-- A single-caller serial `ConcurrentRuntimeM6` on lane `lane₀`: all non-draw `CellState` fields
stay at `base.cells`, `draws.issued` is unissued at tickets `≥ now.nextTicket`, `OpenPublicM6` and
`OpenPublicPoolM6` are empty, every logged ticket is `< now.nextTicket`, no unwind has occurred,
and all lanes are idle. -/
private structure CallerSerialM6 (b : BuildIdentity) (relied : Nat → Prop)
    (pref : List MultiProcess.CallEvent) (σ : MultiProcess.ConcurrentRuntime) where
  exec : MultiProcess.ExecToConcurrent b relied pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  tls₀Init : tls₀.limits = ScopedLimits.initial σ.p
  heapEq : σ.now.cells.heap = σ.base.cells.heap
  threadsEq : σ.now.cells.threads = σ.base.cells.threads
  onceLocksEq : σ.now.cells.onceLocks = σ.base.cells.onceLocks
  mutexesEq : σ.now.cells.stdMutexes = σ.base.cells.stdMutexes
  filesEq : σ.now.cells.files = σ.base.cells.files
  drawsUnissued : ∀ t : ResourceId σ.p .invocation, σ.now.nextTicket ≤ t.serial →
    σ.now.cells.draws.issued t = none
  lane₀Reg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : MultiProcess.OpenPublic σ.log = []
  openPoolEmpty : MultiProcess.OpenPublicPool σ.log = []
  pubEq : σ.now.public = MultiProcess.endState pref
  ticketsBelow : ∀ l ∈ σ.log, l.activation.ticket.serial < σ.now.nextTicket
  noUnwind : ∀ l ∈ σ.log, ∀ c args, l.observation ≠ .leaveUnwoundABI c args
  siteCode : ∀ k a, σ.code (.site k a) = siteEntryCode k a
  allIdle : ∀ l, σ.now.stack l = []
  noWrite : ∀ k (hk : k < pref.length) iid path secs tc bytes,
    ({ call := (pref[k]'hk).call, ret := (pref[k]'hk).ret } : MultiProcess.Event) ≠
      { call := .writeBootstrap iid path secs tc, ret := .Ok bytes }

private theorem callerSerialM6_nil {b : BuildIdentity} {relied : Nat → Prop}
    (hb : b.kernel = extractedImage) :
    ∃ σ : MultiProcess.ConcurrentRuntime, σ.now.cells.draws.counter = 0 ∧
      Nonempty (CallerSerialM6 b relied ([] : List MultiProcess.CallEvent) σ) := by
  let code : CodeTable MultiProcess.abi := fun e =>
    match e with
    | .abi c args => MultiProcess.entryCode c args
    | .site k a => siteEntryCode k a
    | .thread start => threadEntryCode start
    | .stagedDrop path => stagedDropEntryCode path
  let tls₀ : ThreadLocal 0 := ThreadLocal.initial 0
  let atom : AtomicExecution 0 :=
    { event := fun _ => none, initial := fun _ => none,
      source := fun _ => .initial, modificationBefore := fun _ _ _ => False }
  let r : Resources code 0 :=
    { «public» := MultiProcess.HostState.empty
      cells := { CellState.empty 0 with heap := callerHeap }
      stack := fun _ => []
      nextTicket := 0 }
  have hnil : ∀ {α : Type _} (pre : List α) (l : α), ¬ (pre ++ [l] <+: []) := by
    intro α pre l h
    have := h.length_le
    simp at this
  let σ : MultiProcess.ConcurrentRuntime :=
    { p := 0, code := code, atom := atom, base := r, now := r, log := [],
      replay := .nil _ _,
      start := ⟨rfl, rfl, (HeapAtStart.empty.createLane : HeapAtStart callerHeap), rfl, rfl, rfl, rfl, FileState.empty_fresh⟩,
      pinned := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
      disjoint := ⟨fun pre l h => absurd h (hnil pre l),
        fun pre l h => absurd h (hnil pre l),
        fun pre l h => absurd h (hnil pre l)⟩,
      bracketed := ⟨fun pre l h => absurd h (hnil pre l),
        fun pre l h => absurd h (hnil pre l),
        fun pre l h => absurd h (hnil pre l)⟩,
      noReuse := fun pre l post h => by simp at h }
  refine ⟨σ, rfl, ⟨⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
      callerLane, tls₀, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, ?_, rfl, rfl, rfl,
      fun _ h => (nomatch h),
      fun _ h => (nomatch h),
      fun _ _ => rfl, fun _ => rfl,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩⟩
  change callerHeap.read ⟨.lane, callerLane, .threadLocal⟩ = some (ThreadLocal.initial 0)
  exact Heap.read_allocated _ _ _ _

/-- Replays a `QuietOrDrawCursorOK` cursor `q` on a registered caller lane, advancing
`cells.draws` along each checkpoint draw while leaving all other `CellState` fields and `public`
unchanged, and advancing `nextTicket` by `q.length`. -/
private theorem drawEntry_consumes_congr {p : Nat} {a : Generated.Arg DrawSite}
    {E : EntryCode (Entry.site (A := MultiProcess.abi) DrawSite a)}
    (hEq : E = siteEntryCode (A := MultiProcess.abi) DrawSite a)
    (tk : ResourceId p .invocation) (ans : Option UInt64) :
    BodyPrefix E.body (.running E.body.entry) (drawInputs (p := p) tk a ans)
      (cast (congrArg (fun E' : EntryCode (Entry.site (A := MultiProcess.abi) DrawSite a) =>
        CursorState E'.body.Frame) hEq.symm) (.running (some (drawReply ans)))) := by
  subst hEq
  exact drawEntry_consumes (A := MultiProcess.abi) (p := p) a tk ans

private theorem drawEntry_finished_congr {a : Generated.Arg DrawSite}
    {E : EntryCode (Entry.site (A := MultiProcess.abi) DrawSite a)}
    (hEq : E = siteEntryCode (A := MultiProcess.abi) DrawSite a)
    (j : Nat) (ans : Option UInt64) :
    FinishedFrom E.body
      (cast (congrArg (fun E' : EntryCode (Entry.site (A := MultiProcess.abi) DrawSite a) =>
        CursorState E'.body.Frame) hEq.symm) (.running (some (drawReply ans))))
      (returnInputs ⟨DrawSite, a, drawReply ans, j⟩)
      (E.pack (drawReply ans)) := by
  subst hEq
  exact ⟨some (drawReply ans), .stop _, rfl⟩

private theorem quiet_or_draw_replay {p : Nat} {code : CodeTable MultiProcess.abi}
    {atom : AtomicExecution p} {lane : ResourceId p .lane} {tls : ThreadLocal p}
    {owner : Activation p} (howner : owner.lane = lane)
    {e : Entry MultiProcess.abi} (hleaf : e.resourceLeaf = false)
    (hsite : ∀ k a, code (.site k a) = siteEntryCode k a)
    {R : Resources code p}
    (hreg : R.cells.heap.read ⟨.lane, lane, .threadLocal⟩ = some tls)
    {parent : Option (Activation p)} {restStack : List (Saved code p)}
    {c1 : UInt64} {q : Cursor Generated.signature} {j : Nat}
    {s s_end : CursorState (code e).body.Frame} {hist : List (Label MultiProcess.abi p)}
    (hunissued : ∀ t : ResourceId p .invocation, j ≤ t.serial → R.cells.draws.issued t = none)
    (hatom : ∀ i (hi : i < (qdLabelActions lane q).length),
      atom.event (hist.length + i) = some ((qdLabelActions lane q)[i]'hi))
    (hcur : QuietOrDrawCursorOK tls R.cells.draws.counter q c1)
    (hpref : BodyPrefix (code e).body s (cursorEvents (reticket id j q)) s_end) :
    ∃ (labels : List (Label MultiProcess.abi p)) (s' : CursorState (code e).body.Frame) (draws' : DrawState p),
      labels.length = (qdLabelActions lane q).length ∧
      draws'.counter = c1 ∧
      (∀ t : ResourceId p .invocation, j + q.length ≤ t.serial → draws'.issued t = none) ∧
      (∀ l ∈ labels, l.activation = owner ∧ l.isABI = false ∧
        ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code e).body s' List.nil s_end ∧
      BoundaryReplay (MultiProcess.publicOps p) atom hist
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s, false, []⟩ :: restStack)
          nextTicket := j }
        labels
        { R with
          cells := { R.cells with draws := draws' }
          stack := Function.update R.stack lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
          nextTicket := j + q.length } := by
  subst howner
  generalize hc0 : R.cells.draws.counter = c0 at hcur
  induction hcur generalizing R hreg j s hist with
  | nil _ =>
    exact ⟨[], s, R.cells.draws, rfl, hc0, fun t ht => hunissued t (by simpa using ht),
      (fun _ h => nomatch h), hpref, by simpa using BoundaryReplay.nil _ _⟩
  | @quiet c0 c1 r rs hr hrest ih =>
    rcases r with ⟨k, a, v, t⟩
    simp only [reticket, cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, id_eq] at hpref
    obtain ⟨g, hEnter, hAfterEnter⟩ := BodyPrefix.split_enter hpref
    obtain ⟨s₁, hLeave, hTail⟩ := BodyPrefix.split_leave hAfterEnter
    have hactEq := qdLabelActions_quiet owner.lane (rs := rs) hr
    have hat0 : atom.event hist.length = some ⟨owner.lane, [], .other⟩ := by
      have h := hatom 0 (by rw [hactEq]; simp)
      simpa [hactEq] using h
    have hat1 : atom.event (hist.length + 1) = some ⟨owner.lane, [], siteAction ⟨k, a, v, t⟩⟩ := by
      have h := hatom 1 (by rw [hactEq]; simp)
      simpa [hactEq] using h
    let l₁ : Label MultiProcess.abi p := ⟨owner, .beginSite ⟨j⟩ k a⟩
    let l₂ : Label MultiProcess.abi p := ⟨owner, .returnSite ⟨k, a, v, j⟩⟩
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
    have hstep1 : BoundaryStep (MultiProcess.publicOps p) atom hist R₀ l₁ R₁ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
        simpa [l₁, Label.action] using hat0
      · refine ⟨?_, fun l hl => by
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]⟩
        change BracketStep code owner j (Function.update R.stack owner.lane _ owner.lane)
          (some (.beginSite ⟨j⟩ k a)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
        rw [Function.update_self, Function.update_self]
        exact .beginSite hleaf rfl hEnter
    have hce4 := quietCursorOK_cellEffect (A := MultiProcess.abi) (owner := owner) (t' := j) hreg hr (hist.length + 1)
    have hce :
        CellEffect (A := MultiProcess.abi) R.cells ⟨owner, .returnSite ⟨k, a, v, j⟩⟩ (hist.length + 1) R.cells List.nil ∧
        (⟨owner, .returnSite ⟨k, a, v, j⟩⟩ : Label MultiProcess.abi p).drawEvent = none ∧
        isOnceLockGetOrInit k = false ∧
        isCatchErr ⟨k, a, v, j⟩ = false ∧
        bodySite k = false ∧
        UpdateDrops ([] : List DropItem) ⟨k, a, v, j⟩ List.nil :=
      ⟨hce4.1, hce4.2.1, hce4.2.2.1, hce4.2.2.2, quietCursorOK_bodySite_false hr,
        quietCursorOK_updateDrops hr ([] : List DropItem)⟩
    have hstep2 : BoundaryStep (MultiProcess.publicOps p) atom (hist ++ [l₁]) R₁ l₂ R₂ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨?_, ⟨[], by simpa [List.length_append] using hce.1, ?_⟩, fun _ _ _ h => by cases h⟩
        · change DrawAt R.cells.draws l₂ R.cells.draws
          unfold DrawAt; rw [hce.2.1]
        · have hact : l₂.action = siteAction ⟨k, a, v, t⟩ := siteAction_ticket_irrel j t
          simpa [l₂, hact, List.length_append] using hat1
      · refine ⟨?_, fun l hl => by
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]⟩
        change BracketStep code owner (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          (some (.returnSite ⟨k, a, v, j⟩)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
        rw [Function.update_self, Function.update_self]
        have hfin : FinishedFrom (code (.site k a)).body (.running (code (.site k a)).body.entry)
            (returnInputs ⟨k, a, v, j⟩) ((code (.site k a)).pack v) :=
          finishedFrom_entry_congr (hsite k a)
            (siteEntryCode_finished k a v j hce.2.2.2.2.1)
        exact .returnSite hce.2.2.1 hce.2.2.2.1 hfin hLeave hce.2.2.2.2.2
    have hatTail : ∀ i (hi : i < (qdLabelActions owner.lane rs).length),
        atom.event ((hist ++ [l₁, l₂]).length + i) = some ((qdLabelActions owner.lane rs)[i]'hi) := by
      intro i hi
      have h := hatom (i + 2) (by rw [hactEq]; simp; omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hidx : hist.length + (i + 2) = hist.length + 2 + i := by omega
      rw [← hidx]
      simpa [hactEq] using h
    obtain ⟨tailLabels, s', draws', hlen, hcnt, huniss', hmem, hpref', hrep⟩ :=
      ih (R := R) (j := j + 1) (s := s₁) (hist := hist ++ [l₁, l₂])
        (hreg := hreg) (hunissued := fun t ht => hunissued t (by omega))
        (hatom := hatTail) (hpref := hTail) hc0
    refine ⟨l₁ :: l₂ :: tailLabels, s', draws', ?_, hcnt, ?_, ?_, hpref', ?_⟩
    · rw [hactEq]; simp [hlen]
    · intro t ht; exact huniss' t (by simp at ht ⊢; omega)
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨rfl, rfl, fun _ h => by cases h⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨rfl, rfl, fun _ h => by cases h⟩
        · exact hmem l hl
    · have hrep' : BoundaryReplay (MultiProcess.publicOps p) atom ((hist ++ [l₁]) ++ [l₂]) R₂ tailLabels
          { R with
            cells := { R.cells with draws := draws' }
            stack := Function.update R.stack owner.lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
            nextTicket := j + (rs.length + 1) } := by
        have hstepEq : (hist ++ [l₁]) ++ [l₂] = hist ++ [l₁, l₂] := by simp
        rw [hstepEq]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrep
      exact .cons hstep1 (.cons hstep2 hrep')
  | @draw c0 cNext c1 a ans t rs hC hupd hrest ih =>
    simp only [reticket, cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, id_eq] at hpref
    obtain ⟨g, hEnter, hAfterEnter⟩ := BodyPrefix.split_enter hpref
    obtain ⟨s₁, hLeave, hTail⟩ := BodyPrefix.split_leave hAfterEnter
    have hactEq : qdLabelActions owner.lane (⟨DrawSite, a, drawReply ans, t⟩ :: rs) =
        ⟨owner.lane, [], .other⟩ :: ⟨owner.lane, [], .other⟩ :: ⟨owner.lane, [], .other⟩ ::
          qdLabelActions owner.lane rs := rfl
    have hat0 : atom.event hist.length = some ⟨owner.lane, [], .other⟩ := by
      have h := hatom 0 (by rw [hactEq]; simp); simpa [hactEq] using h
    have hat1 : atom.event (hist.length + 1) = some ⟨owner.lane, [], .other⟩ := by
      have h := hatom 1 (by rw [hactEq]; simp); simpa [hactEq] using h
    have hat2 : atom.event (hist.length + 2) = some ⟨owner.lane, [], .other⟩ := by
      have h := hatom 2 (by rw [hactEq]; simp); simpa [hactEq] using h
    let drec : DrawRecord p := ⟨⟨owner.lane, owner.ticket, ⟨j⟩, a⟩, ans⟩
    let drawsMid : DrawState p := ⟨cNext, R.cells.draws.mark drec false⟩
    let drawsAfter : DrawState p := { drawsMid with issued := drawsMid.mark drec true }
    let l₁ : Label MultiProcess.abi p := ⟨owner, .beginSite ⟨j⟩ DrawSite a⟩
    let l₂ : Label MultiProcess.abi p := ⟨owner, .draw ⟨j⟩ a ans⟩
    let l₃ : Label MultiProcess.abi p := ⟨owner, .returnSite ⟨DrawSite, a, drawReply ans, j⟩⟩
    let R₀ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane (⟨owner, parent, e, s, false, []⟩ :: restStack)
        nextTicket := j }
    let R₁ : Resources code p :=
      { R with
        stack := Function.update R.stack owner.lane
          (Saved.start code ⟨owner.lane, ⟨j⟩⟩ (some owner) (.site DrawSite a) ::
            ⟨owner, parent, e, .waiting g j, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    have hdrawConsume := drawEntry_consumes_congr (p := p) (hsite DrawSite a) ⟨j⟩ ans
    let stDrawDone : CursorState (code (.site DrawSite a)).body.Frame :=
      cast (congrArg (fun E : EntryCode (Entry.site (A := MultiProcess.abi) DrawSite a) => CursorState E.body.Frame)
        (hsite DrawSite a).symm) (.running (some (drawReply ans)))
    let R₂ : Resources code p :=
      { R with
        cells := { R.cells with draws := drawsMid }
        stack := Function.update R.stack owner.lane
          (⟨⟨owner.lane, ⟨j⟩⟩, some owner, .site DrawSite a, stDrawDone, false, []⟩ ::
            ⟨owner, parent, e, .waiting g j, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    let R₃base : Resources code p := { R with cells := { R.cells with draws := drawsAfter } }
    let R₃ : Resources code p :=
      { R₃base with
        stack := Function.update R.stack owner.lane (⟨owner, parent, e, s₁, false, []⟩ :: restStack)
        nextTicket := j + 1 }
    have hstep1 : BoundaryStep (MultiProcess.publicOps p) atom hist R₀ l₁ R₁ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨rfl, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
        simpa [l₁, Label.action] using hat0
      · refine ⟨?_, fun l hl => by
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]⟩
        change BracketStep code owner j (Function.update R.stack owner.lane _ owner.lane)
          (some (.beginSite ⟨j⟩ DrawSite a)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
        rw [Function.update_self, Function.update_self]
        exact .beginSite hleaf rfl hEnter
    have hstep2 : BoundaryStep (MultiProcess.publicOps p) atom (hist ++ [l₁]) R₁ l₂ R₂ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨?_, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
        · change DrawStep R.cells.draws (.linearize drec) drawsMid
          exact .linearize hC (hunissued ⟨j⟩ (Nat.le_refl _)) (hc0 ▸ hupd)
        · simpa [l₂, Label.action, List.length_append] using hat1
      · refine ⟨?_, fun l hl => by
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]⟩
        change BracketStep code owner (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          (some (.draw ⟨j⟩ a ans)) (j + 1) (Function.update R.stack owner.lane _ owner.lane)
        rw [Function.update_self, Function.update_self]
        exact .draw hdrawConsume
    have hreplyEq : replyDraw (drawReply ans) = ans := by
      cases ans with
      | none => rfl
      | some x =>
        simp only [drawReply, replyDraw, Option.some.injEq]
        cases x; simp
    have hstep3 : BoundaryStep (MultiProcess.publicOps p) atom ((hist ++ [l₁]) ++ [l₂]) R₂ l₃ R₃ := by
      refine ⟨rfl, ?_, ?_⟩
      · refine ⟨?_, ⟨[], ⟨tls, hreg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
        · change DrawAt drawsMid l₃ drawsAfter
          unfold DrawAt
          have hde : l₃.drawEvent = some (.returned drec) := by
            simp [l₃, Label.drawEvent, drec, hreplyEq]
          rw [hde]
          exact .returned (by simp [drawsMid, DrawState.mark])
        · simpa [l₃, Label.action, siteAction, List.length_append] using hat2
      · refine ⟨?_, fun l hl => by
          change Function.update R.stack owner.lane _ l = Function.update R.stack owner.lane _ l
          rw [Function.update_of_ne hl, Function.update_of_ne hl]⟩
        change BracketStep code owner (j + 1) (Function.update R.stack owner.lane _ owner.lane)
          (some (.returnSite ⟨DrawSite, a, drawReply ans, j⟩)) (j + 1)
          (Function.update R.stack owner.lane _ owner.lane)
        rw [Function.update_self, Function.update_self]
        have hfin : FinishedFrom (code (.site DrawSite a)).body stDrawDone
            (returnInputs ⟨DrawSite, a, drawReply ans, j⟩)
            ((code (.site DrawSite a)).pack (drawReply ans)) :=
          drawEntry_finished_congr (hsite DrawSite a) j ans
        exact .returnSite rfl rfl hfin hLeave rfl
    have hunissAfter : ∀ tk : ResourceId p .invocation, j + 1 ≤ tk.serial → drawsAfter.issued tk = none := by
      intro tk htk
      have hne : tk ≠ ⟨j⟩ := fun h => by subst h; simp at htk
      simp [drawsAfter, drawsMid, DrawState.mark, drec, hne, hunissued tk (by omega)]
    have hatTail : ∀ i (hi : i < (qdLabelActions owner.lane rs).length),
        atom.event ((hist ++ [l₁, l₂, l₃]).length + i) = some ((qdLabelActions owner.lane rs)[i]'hi) := by
      intro i hi
      have h := hatom (i + 3) (by rw [hactEq]; simp; omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hidx : hist.length + (i + 3) = hist.length + 3 + i := by omega
      rw [← hidx]
      simpa [hactEq] using h
    obtain ⟨tailLabels, s', draws', hlen, hcnt, huniss', hmem, hpref', hrep⟩ :=
      ih (R := R₃base) (j := j + 1) (s := s₁) (hist := hist ++ [l₁, l₂, l₃])
        (hreg := hreg) (hunissued := hunissAfter) (hatom := hatTail) (hpref := hTail) rfl
    refine ⟨l₁ :: l₂ :: l₃ :: tailLabels, s', draws', ?_, hcnt, ?_, ?_, hpref', ?_⟩
    · rw [hactEq]; simp [hlen]
    · intro tk htk; exact huniss' tk (by simp at htk; omega)
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨rfl, rfl, fun _ h => by cases h⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨rfl, rfl, fun _ h => by cases h⟩
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨rfl, rfl, fun _ h => by cases h⟩
          · exact hmem l hl
    · have hrep' : BoundaryReplay (MultiProcess.publicOps p) atom (((hist ++ [l₁]) ++ [l₂]) ++ [l₃]) R₃ tailLabels
          { R with
            cells := { R.cells with draws := draws' }
            stack := Function.update R.stack owner.lane (⟨owner, parent, e, s', false, []⟩ :: restStack)
            nextTicket := j + (rs.length + 1) } := by
        have hstepEq : ((hist ++ [l₁]) ++ [l₂]) ++ [l₃] = hist ++ [l₁, l₂, l₃] := by simp
        rw [hstepEq]
        simpa [R₃, R₃base, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrep
      exact .cons hstep1 (.cons hstep2 (.cons hstep3 hrep'))

private theorem openPublicM6_nonABI_fold {p : Nat} (acc : List (Activation p × ReceiverAccess))
    {ls : List (Label MultiProcess.abi p)} (h : ∀ l ∈ ls, l.isABI = false) :
    ls.foldl MultiProcess.openPublicStep acc = acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    have hno := h l List.mem_cons_self
    have hstep : MultiProcess.openPublicStep acc l = acc := by
      unfold MultiProcess.openPublicStep
      cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢
    simp only [List.foldl_cons, hstep]
    exact ih acc (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem openPublicPoolM6_nonABI_fold {p : Nat} (acc : List (Activation p × MultiProcess.PoolAccess))
    {ls : List (Label MultiProcess.abi p)} (h : ∀ l ∈ ls, l.isABI = false) :
    ls.foldl MultiProcess.openPublicPoolStep acc = acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    have hno := h l List.mem_cons_self
    have hstep : MultiProcess.openPublicPoolStep acc l = acc := by
      unfold MultiProcess.openPublicPoolStep
      cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢
    simp only [List.foldl_cons, hstep]
    exact ih acc (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem projectLeaveReturnsM6_nonABI {p : Nat} {ls : List (Label MultiProcess.abi p)}
    (h : ∀ l ∈ ls, l.isABI = false) : MultiProcess.projectLeaveReturns ls = [] := by
  unfold MultiProcess.projectLeaveReturns
  rw [List.filterMap_eq_nil_iff]
  intro l hl
  have hno := h l hl
  cases ho : l.observation <;> simp [Label.isABI, ho] at hno ⊢

/-- A serial M6 call event with no caller drops between calls. -/
private def serialEventM6 (st : MultiProcess.HostState) (c : MultiProcess.Call) (ret : MultiProcess.CallReturn c)
    (post : MultiProcess.HostState) : MultiProcess.CallEvent :=
  ⟨c, st, ret, post, ⟨[], [], [], [], [], st.limits⟩⟩

private theorem hostObsM6_apply_empty (st : MultiProcess.HostState) :
    (⟨[], [], [], [], [], st.limits⟩ : MultiProcess.HostObs).apply st = st := by
  cases st; rfl

/-- Evaluation of an `m6EntryCode c args` on a `QuietOrDrawCursorOK` cursor from counter `c0` to `c1`. -/
private def QDM6EntryEval {p : Nat} (tls : ThreadLocal p) (c0 : UInt64) (c : MultiProcess.Call)
    (args : MultiProcess.Args c) (ret : MultiProcess.CallReturn c) (out : MultiProcess.Writeback c args ret) (c1 : UInt64) : Prop :=
  ∃ q : Cursor Generated.signature,
    let entry := MultiProcess.entryCode c args
    entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨ret, out⟩, []) ∧
    QuietOrDrawCursorOK tls c0 q c1

/-- Appends one serial non-`writeBootstrap` M6 call to a `CallerSerialM6` runtime, replaying any
quiet immediate sites and checkpoint draws in its cursor and advancing `cells.draws.counter` from
`σ.now.cells.draws.counter` to `c1`. -/
private theorem callerSerialM6_snoc {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List MultiProcess.CallEvent} {σ : MultiProcess.ConcurrentRuntime}
    (hs : CallerSerialM6 b relied pref σ)
    {c : MultiProcess.Call} {args : MultiProcess.Args c} {ret : MultiProcess.CallReturn c}
    {out : MultiProcess.Writeback c args ret} {post : MultiProcess.HostState} {c1 : UInt64}
    (hnotWrite : ∀ iid path secs tc bytes,
      (⟨c, ret⟩ : MultiProcess.Event) ≠ ⟨.writeBootstrap iid path secs tc, .Ok bytes⟩)
    (hargs : MultiProcess.argsAt (MultiProcess.endState pref) c args)
    (hleave : MultiProcess.leaveState (MultiProcess.endState pref) c args ret out = some post)
    (heval : QDM6EntryEval hs.tls₀ σ.now.cells.draws.counter c args ret out c1) :
    ∃ (σ' : MultiProcess.ConcurrentRuntime),
      σ'.now.cells.draws.counter = c1 ∧
      Nonempty (CallerSerialM6 b relied (pref ++ [serialEventM6 (MultiProcess.endState pref) c ret post]) σ') := by
  obtain ⟨q, hEvalM6, hcur⟩ := heval
  let ev := serialEventM6 (MultiProcess.endState pref) c ret post
  let n0 := σ.log.length
  let j0 := σ.now.nextTicket
  let owner : Activation σ.p := ⟨hs.lane₀, ⟨j0⟩⟩
  let l_enter : Label MultiProcess.abi σ.p := ⟨owner, .enterABI c args⟩
  let l_leave : Label MultiProcess.abi σ.p := ⟨owner, .leaveABI c args ret out⟩
  have hEvalCode : (σ.code (.abi c args)).body.eval (σ.code (.abi c args)).body.entry q =
      .ok ((σ.code (.abi c args)).pack ⟨ret, out⟩, List.nil) :=
    entryEval_congr (σ.pinned.abi c args) hEvalM6
  obtain ⟨last, hpref0, hdone⟩ := Body.finished_of_eval hEvalCode
  have hpref : BodyPrefix (σ.code (.abi c args)).body (.running (σ.code (.abi c args)).body.entry)
      (cursorEvents (reticket id (j0 + 1) q)) (.running last) := by
    have hrt := BodyPrefix.retick hpref0 id (j0 + 1)
    rw [retickEvents_cursorEvents] at hrt
    simpa [retickState] using hrt
  let midActions : List (AtomicEvent σ.p) := qdLabelActions hs.lane₀ q
  let suffixActions : List (AtomicEvent σ.p) :=
    ⟨hs.lane₀, [], .other⟩ :: (midActions ++ [⟨hs.lane₀, [], .other⟩])
  let atom' : AtomicExecution σ.p :=
    { event := fun pos =>
        if pos < n0 then σ.atom.event pos else suffixActions[pos - n0]?
      initial := σ.atom.initial
      source := σ.atom.source
      modificationBefore := σ.atom.modificationBefore }
  let R_mid : Resources σ.code σ.p :=
    { σ.now with
      stack := Function.update σ.now.stack hs.lane₀ ([Saved.start σ.code owner none (.abi c args)])
      nextTicket := j0 + 1 }
  have hstepEnter : BoundaryStep (MultiProcess.publicOps σ.p) atom' σ.log σ.now l_enter R_mid := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hs.tls₀.limits, ?_, ?_⟩
      · simp [WorkerHeap.declaring, l_enter, owner, hs.lane₀Reg]
      · dsimp only [MultiProcess.publicOps, R_mid]
        rw [hs.pubEq]; simp only [hargs, ↓reduceIte]
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      have hnotlt : ¬ (n0 < n0) := Nat.lt_irrefl n0
      simp [atom', n0, suffixActions, l_enter, owner, Label.action]
    · refine ⟨?_, fun l hl => by
        change Function.update σ.now.stack hs.lane₀ _ l = σ.now.stack l
        exact Function.update_of_ne hl _ _⟩
      change BracketStep σ.code owner j0 (σ.now.stack hs.lane₀) (some (.enter c args))
        (j0 + 1) (Function.update σ.now.stack hs.lane₀ _ hs.lane₀)
      rw [hs.allIdle hs.lane₀, Function.update_self]
      exact .enter rfl
  have hatMid : ∀ i (hi : i < (qdLabelActions hs.lane₀ q).length),
      atom'.event ((σ.log ++ [l_enter]).length + i) = some ((qdLabelActions hs.lane₀ q)[i]'hi) := by
    intro i hi
    have hlen1 : (σ.log ++ [l_enter]).length = n0 + 1 := by simp [n0]
    rw [hlen1]
    have hnotlt : ¬ (n0 + 1 + i < n0) := by omega
    have hsub : n0 + 1 + i - n0 = i + 1 := by omega
    dsimp only [atom']
    simp only [hnotlt, ↓reduceIte, hsub]
    change (midActions ++ [⟨hs.lane₀, [], .other⟩])[i]? = some (midActions[i]'hi)
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  obtain ⟨labels, s', draws', hlabelsLen, hcnt', huniss', hlabelsProp, hprefEnd, hrepMid⟩ :=
    quiet_or_draw_replay (atom := atom') (lane := hs.lane₀) (tls := hs.tls₀) (owner := owner) rfl
      (e := .abi c args) rfl hs.siteCode (R := σ.now) hs.lane₀Reg (parent := none) (restStack := [])
      (q := q) (j := j0 + 1) (hist := σ.log ++ [l_enter])
      (fun t ht => hs.drawsUnissued t (by omega)) hatMid hcur hpref
  let R_beforeLeave : Resources σ.code σ.p :=
    { σ.now with
      cells := { σ.now.cells with draws := draws' }
      stack := Function.update σ.now.stack hs.lane₀ ([⟨owner, none, .abi c args, s', false, []⟩])
      nextTicket := j0 + 1 + q.length }
  let R_final : Resources σ.code σ.p :=
    { σ.now with
      «public» := post
      cells := { σ.now.cells with draws := draws' }
      nextTicket := j0 + 1 + q.length }
  have hstepLeave : BoundaryStep (MultiProcess.publicOps σ.p) atom' ((σ.log ++ [l_enter]) ++ labels)
      R_beforeLeave l_leave R_final := by
    refine ⟨?_, ?_, ?_⟩
    · change MultiProcess.leaveState σ.now.public c args ret out = some post
      rw [hs.pubEq, hleave]
    · refine ⟨rfl, ⟨[], ⟨hs.tls₀, hs.lane₀Reg, rfl, rfl⟩, ?_⟩, fun _ _ _ h => by cases h⟩
      have hlenL : ((σ.log ++ [l_enter]) ++ labels).length = n0 + 1 + midActions.length := by
        simp [n0, hlabelsLen, midActions]; omega
      rw [hlenL]
      have hnotlt : ¬ (n0 + 1 + midActions.length < n0) := by omega
      have hsub : n0 + 1 + midActions.length - n0 = midActions.length + 1 := by omega
      dsimp only [atom', l_leave, owner, Label.action]
      simp only [hnotlt, ↓reduceIte, hsub]
      change (midActions ++ [⟨hs.lane₀, [], .other⟩])[midActions.length]? = some ⟨hs.lane₀, [], .other⟩
      simp
    · refine ⟨?_, fun l hl => by
        change σ.now.stack l = Function.update σ.now.stack hs.lane₀ _ l
        exact (Function.update_of_ne hl _ _).symm⟩
      change BracketStep σ.code owner (j0 + 1 + q.length)
        (Function.update σ.now.stack hs.lane₀ _ hs.lane₀)
        (some (.leave c args ret out)) (j0 + 1 + q.length) (σ.now.stack hs.lane₀)
      rw [Function.update_self, hs.allIdle hs.lane₀]
      exact .leave ⟨last, hprefEnd, hdone⟩
  have hlabelsNoAbi : ∀ l ∈ labels, l.isABI = false := fun l hl => (hlabelsProp l hl).2.1
  have hlabelsNoDrop : ∀ l ∈ labels, ∀ d, l.observation ≠ .dropPublic d := fun l hl => (hlabelsProp l hl).2.2
  have hlabelsAct : ∀ l ∈ labels, l.activation = owner := fun l hl => (hlabelsProp l hl).1
  let suffix : List (Label MultiProcess.abi σ.p) := l_enter :: (labels ++ [l_leave])
  have hrepOld : BoundaryReplay (MultiProcess.publicOps σ.p) atom' List.nil σ.base σ.log σ.now := by
    refine boundaryReplay_atom_congr (fun pos _ h2 => ?_) σ.replay
    simp only [List.length_nil, Nat.zero_add] at h2
    exact ⟨by dsimp only [atom', n0]; simp only [h2, ↓reduceIte], rfl⟩
  have hrepAll : BoundaryReplay (MultiProcess.publicOps σ.p) atom' List.nil σ.base (σ.log ++ suffix) R_final :=
    hrepOld.append (.cons hstepEnter (hrepMid.append (.cons hstepLeave (.nil _ _))))
  have hOpenPubMid : MultiProcess.OpenPublic (σ.log ++ l_enter :: labels) = [(owner, MultiProcess.receiverAccess c)] := by
    unfold MultiProcess.OpenPublic
    rw [List.foldl_append]
    change (l_enter :: labels).foldl MultiProcess.openPublicStep (MultiProcess.OpenPublic σ.log) = _
    rw [hs.openEmpty, List.foldl_cons]
    exact openPublicM6_nonABI_fold [(owner, MultiProcess.receiverAccess c)] hlabelsNoAbi
  have hOpenPubFinal : MultiProcess.OpenPublic (σ.log ++ suffix) = [] := by
    have hsplit : σ.log ++ suffix = (σ.log ++ l_enter :: labels) ++ [l_leave] := by
      simp [suffix, List.append_assoc]
    rw [hsplit]
    unfold MultiProcess.OpenPublic
    rw [List.foldl_append]
    change [l_leave].foldl MultiProcess.openPublicStep (MultiProcess.OpenPublic (σ.log ++ l_enter :: labels)) = []
    rw [hOpenPubMid]
    simp [MultiProcess.openPublicStep, l_leave]
  have hOpenPoolMid : MultiProcess.OpenPublicPool (σ.log ++ l_enter :: labels) = [(owner, MultiProcess.poolAccess c)] := by
    unfold MultiProcess.OpenPublicPool
    rw [List.foldl_append]
    change (l_enter :: labels).foldl MultiProcess.openPublicPoolStep (MultiProcess.OpenPublicPool σ.log) = _
    rw [hs.openPoolEmpty, List.foldl_cons]
    exact openPublicPoolM6_nonABI_fold [(owner, MultiProcess.poolAccess c)] hlabelsNoAbi
  have hOpenPoolFinal : MultiProcess.OpenPublicPool (σ.log ++ suffix) = [] := by
    have hsplit : σ.log ++ suffix = (σ.log ++ l_enter :: labels) ++ [l_leave] := by
      simp [suffix, List.append_assoc]
    rw [hsplit]
    unfold MultiProcess.OpenPublicPool
    rw [List.foldl_append]
    change [l_leave].foldl MultiProcess.openPublicPoolStep (MultiProcess.OpenPublicPool (σ.log ++ l_enter :: labels)) = []
    rw [hOpenPoolMid]
    simp [MultiProcess.openPublicPoolStep, l_leave]
  have hSplitPref : ∀ (pre : List (Label MultiProcess.abi σ.p)) (l : Label MultiProcess.abi σ.p),
      pre ++ [l] <+: σ.log ++ suffix →
      (pre ++ [l] <+: σ.log) ∨
      (pre = σ.log ∧ l = l_enter) ∨
      (l ∈ labels ∧ ∃ m, pre = σ.log ++ l_enter :: m) ∨
      (pre = σ.log ++ l_enter :: labels ∧ l = l_leave) := by
    intro pre l hpr
    rcases prefix_append_cases hpr with h1 | ⟨m0, rfl, h2⟩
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
        rcases prefix_append_cases (xs := labels) (ys := [l_leave]) ⟨rest, htail⟩ with h3 | ⟨m', rfl, h4⟩
        · obtain ⟨r3, hr3⟩ := h3
          have hlmem : l ∈ labels := by rw [← hr3]; simp
          exact .inr (.inr (.inl ⟨hlmem, xs, rfl⟩))
        · cases m' with
          | nil =>
            obtain ⟨r4, hr4⟩ := h4
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr4
            exact .inr (.inr (.inr ⟨by simp, hr4.1⟩))
          | cons y ys =>
            have hle := h4.length_le; simp at hle
  have hDisjoint : MultiProcess.CallerBorrowing (σ.log ++ suffix) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pre l hpr c' args' hobs
      rcases hSplitPref pre l hpr with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.disjoint.1 pre l h1 c' args' hobs
      · cases hobs
        refine ⟨(fun _ _ hmem => by rw [hs.openEmpty] at hmem; cases hmem), ?_, ?_⟩
        · cases MultiProcess.receiverAccess c <;> simp [hs.openEmpty]
        · cases MultiProcess.poolAccess c <;> simp [hs.openPoolEmpty]
      · have := hlabelsNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
    · intro pre l hpr id hobs
      rcases hSplitPref pre l hpr with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.disjoint.2.1 pre l h1 id hobs
      · cases hobs
      · exact absurd hobs (hlabelsNoDrop l hlmem (.input id))
      · cases hobs
    · intro pre l hpr pid hobs
      rcases hSplitPref pre l hpr with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.disjoint.2.2 pre l h1 pid hobs
      · cases hobs
      · exact absurd hobs (hlabelsNoDrop l hlmem (.pool pid))
      · cases hobs
  have hBracketed : MultiProcess.CallReturnPairing (σ.log ++ suffix) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pre l hpr c' args' ret' out' hobs
      rcases hSplitPref pre l hpr with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨rfl, rfl⟩
      · exact σ.bracketed.1 pre l h1 c' args' ret' out' hobs
      · cases hobs
      · have := hlabelsNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
        exact ⟨by rw [hOpenPubMid]; exact List.mem_cons_self,
          σ.log, labels, rfl, fun l' hl' _ => hlabelsNoAbi l' hl'⟩
    · intro pre l hpr habi pre' l' hpr' htk
      rcases hSplitPref pre l hpr with h1 | ⟨rfl, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨rfl, rfl⟩
      · exact σ.bracketed.2.1 pre l h1 habi pre' l' hpr' htk
      · obtain ⟨r', hr'⟩ := hpr'
        have hl'mem : l' ∈ σ.log := by rw [← hr']; simp
        have hlt := hs.ticketsBelow l' hl'mem
        have : l'.activation.ticket.serial = j0 := congrArg ResourceId.serial htk
        omega
      · rw [hlabelsNoAbi l hlmem] at habi; cases habi
      · obtain ⟨r', hr'⟩ := hpr'
        have hl'mem : l' ∈ σ.log ++ l_enter :: labels := by rw [← hr']; simp
        rcases List.mem_append.mp hl'mem with hlog | hrest
        · have hlt := hs.ticketsBelow l' hlog
          have : l'.activation.ticket.serial = j0 := congrArg ResourceId.serial htk
          omega
        · rcases List.mem_cons.mp hrest with rfl | hlab
          · rfl
          · exact congrArg Activation.lane (hlabelsAct l' hlab)
    · intro pre l hpr c' args' hobs
      rcases hSplitPref pre l hpr with h1 | ⟨_, rfl⟩ | ⟨hlmem, _, _⟩ | ⟨_, rfl⟩
      · exact σ.bracketed.2.2 pre l h1 c' args' hobs
      · cases hobs
      · have := hlabelsNoAbi l hlmem; simp [Label.isABI, hobs] at this
      · cases hobs
  have hNoUnw : ∀ l ∈ σ.log ++ suffix, ∀ c' args', l.observation ≠ .leaveUnwoundABI c' args' := by
    intro l hl c' args' hobs
    rcases List.mem_append.mp hl with hlog | hsuf
    · exact hs.noUnwind l hlog c' args' hobs
    · rcases List.mem_cons.mp hsuf with rfl | hsuf
      · cases hobs
      · rcases List.mem_append.mp hsuf with hlab | hlv
        · have := hlabelsNoAbi l hlab; simp [Label.isABI, hobs] at this
        · simp only [List.mem_singleton] at hlv; subst hlv; cases hobs
  have hNoReuse : MultiProcess.NoReuseAfterUnwind (σ.log ++ suffix) := by
    intro pre l post' hEq c' args' hobs
    exact absurd hobs (hNoUnw l (by rw [hEq]; simp) c' args')
  have hprojSuffix : MultiProcess.projectLeaveReturns suffix = [⟨c, ret⟩] := by
    have h1 : MultiProcess.projectLeaveReturns labels = [] := projectLeaveReturnsM6_nonABI hlabelsNoAbi
    unfold MultiProcess.projectLeaveReturns at h1 ⊢
    simp [suffix, List.filterMap_append, h1, l_enter, l_leave]
  have hprojAll : (pref ++ [ev]).map (fun e => (⟨e.call, e.ret⟩ : (c : MultiProcess.Call) × MultiProcess.CallReturn c)) =
      MultiProcess.projectLeaveReturns (σ.log ++ suffix) := by
    rw [List.map_append, List.map_singleton, hs.exec.2.1]
    change MultiProcess.projectLeaveReturns σ.log ++ [⟨c, ret⟩] = MultiProcess.projectLeaveReturns (σ.log ++ suffix)
    unfold MultiProcess.projectLeaveReturns at hprojSuffix ⊢
    rw [List.filterMap_append]
    exact congrArg (MultiProcess.projectLeaveReturns σ.log ++ ·) hprojSuffix.symm
  let σ' : MultiProcess.ConcurrentRuntime :=
    { p := σ.p, code := σ.code, atom := atom', base := σ.base, now := R_final,
      log := σ.log ++ suffix, replay := hrepAll, start := σ.start, pinned := σ.pinned,
      disjoint := hDisjoint, bracketed := hBracketed, noReuse := hNoReuse }
  have hExecConc : MultiProcess.ExecToConcurrent b relied (pref ++ [ev]) σ' := by
    refine ⟨hs.exec.1, hprojAll, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · have hgetk : (pref ++ [ev])[k]'(by simp; omega) = pref[k]'hlt := List.getElem_append_left hlt
      have htakek : (pref ++ [ev]).take k = pref.take k :=
        List.take_append_of_le_length (Nat.le_of_lt hlt)
      obtain ⟨hpre, ownk, priork, innerk, laterk, argsk, outk, hlogk, hlenk, hretk, hwbk⟩ :=
        hs.exec.2.2 k hlt
      dsimp only
      rw [hgetk, htakek]
      refine ⟨hpre, ownk, priork, innerk, laterk ++ suffix, argsk, outk, ?_, hlenk, hretk, ?_⟩
      · change σ.log ++ suffix = _
        rw [hlogk]; simp [List.append_assoc]
      · intro iid path secs tc bytes hEq
        exact absurd hEq (hs.noWrite k hlt iid path secs tc bytes)
    · have hgetn : (pref ++ [ev])[pref.length]'(by simp) = ev := by simp
      have htaken : (pref ++ [ev]).take pref.length = pref := List.take_left
      dsimp only
      rw [hgetn, htaken]
      refine ⟨(hostObsM6_apply_empty (MultiProcess.endState pref)).symm,
        owner, σ.log, labels, [], args, out, rfl, ?_, ⟨hargs, hleave⟩, ?_⟩
      · have h1 : MultiProcess.projectLeaveReturns labels = [] := projectLeaveReturnsM6_nonABI hlabelsNoAbi
        have h2 : MultiProcess.projectLeaveReturns (σ.log ++ l_enter :: labels) = MultiProcess.projectLeaveReturns σ.log := by
          unfold MultiProcess.projectLeaveReturns at h1 ⊢
          rw [List.filterMap_append, List.filterMap_cons]
          change (σ.log.filterMap _) ++ (labels.filterMap _) = _
          rw [h1, List.append_nil]
        change (MultiProcess.projectLeaveReturns (σ.log ++ l_enter :: labels)).length = pref.length
        rw [h2, ← hs.exec.2.1, List.length_map]
      · intro iid path secs tc bytes hEq
        exact absurd hEq (hnotWrite iid path secs tc bytes)
  have hEndPost : MultiProcess.endState (pref ++ [ev]) = post := by
    simp [MultiProcess.endState, ev, serialEventM6]
  have hTickets : ∀ l ∈ σ'.log, l.activation.ticket.serial < σ'.now.nextTicket := by
    intro l hl
    rcases List.mem_append.mp hl with hlog | hsuf
    · have hlt := hs.ticketsBelow l hlog
      change l.activation.ticket.serial < j0 + 1 + q.length; omega
    · rcases List.mem_cons.mp hsuf with rfl | hsuf
      · change j0 < j0 + 1 + q.length; omega
      · rcases List.mem_append.mp hsuf with hlab | hlv
        · rw [hlabelsAct l hlab]; change j0 < j0 + 1 + q.length; omega
        · simp only [List.mem_singleton] at hlv; subst hlv
          change j0 < j0 + 1 + q.length; omega
  have hNoWrite' : ∀ k (hk : k < (pref ++ [ev]).length) iid path secs tc bytes,
      ({ call := ((pref ++ [ev])[k]'hk).call, ret := ((pref ++ [ev])[k]'hk).ret } : MultiProcess.Event) ≠
        { call := .writeBootstrap iid path secs tc, ret := .Ok bytes } := by
    intro k hk iid path secs tc bytes
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      exact hs.noWrite k hlt iid path secs tc bytes
    · rw [show (pref ++ [ev])[pref.length]'(by simp) = ev by simp]
      exact hnotWrite iid path secs tc bytes
  exact ⟨σ', hcnt', ⟨⟨hExecConc, hs.lane₀, hs.tls₀, hs.tls₀Init,
    hs.heapEq, hs.threadsEq, hs.onceLocksEq, hs.mutexesEq, hs.filesEq,
    huniss', hs.lane₀Reg, hOpenPubFinal, hOpenPoolFinal, hEndPost.symm,
    hTickets, hNoUnw, hs.siteCode, hs.allIdle, hNoWrite'⟩⟩⟩

end SerialM6Replay

/-! ### 3. Empty-module witness constants and two-process theorem -/

section ConcreteWitness

private def witnessToolchain : Model.Digest := Vector.replicate 32 0

private def witnessArg : MultiProcess.AbiModuleArg where
  index := 0#u32
  «name» := "M"
  toolchain := witnessToolchain
  imports := []
  partialAxioms := []
  exposeAll := true
  exposePrivateOf := []

private theorem witnessToolchainArr_eq : MultiProcess.abiDigest witnessToolchain = witnessToolchainArr := by
  apply Aeneas.Std.Array.ext
  unfold MultiProcess.abiDigest witnessToolchain witnessToolchainArr Array.make
  simp only [Array.from_val]
  decide

private theorem witnessRawModule_atABI : witnessArg.AtABI witnessRawModule := by
  refine ⟨strM_fits, by simp [witnessArg], by simp [witnessArg], by simp [witnessArg], ?_⟩
  unfold witnessRawModule witnessArg
  rw [witnessToolchainArr_eq]
  rfl

private def witnessBytes : List UInt8 := MultiProcess.bytesOfU8List witnessBytesU8

private theorem witnessBytes_fits : witnessBytes.length ≤ Usize.max := by
  unfold witnessBytes MultiProcess.bytesOfU8List
  simp only [List.length_map]
  exact witnessBytesU8_fits

private theorem u8OfUInt8_ofNat_val (b : U8) : MultiProcess.u8OfUInt8 (UInt8.ofNat b.val) = b := by
  unfold MultiProcess.u8OfUInt8
  apply UScalar.eq_of_val_eq
  simp only [UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt b.hBounds

private theorem map_u8OfUInt8_bytesOfU8List (xs : List U8) :
    (MultiProcess.bytesOfU8List xs).map MultiProcess.u8OfUInt8 = xs := by
  unfold MultiProcess.bytesOfU8List
  rw [List.map_map]
  have hcomp : MultiProcess.u8OfUInt8 ∘ (fun b : U8 => UInt8.ofNat b.val) = id := by
    funext b; exact u8OfUInt8_ofNat_val b
  simp only [hcomp, List.map_id]

private theorem abiBytes_witnessBytes :
    MultiProcess.abiBytes witnessBytes witnessBytes_fits = Slice.from witnessBytesU8 witnessBytesU8_fits := by
  apply Slice.ext
  unfold MultiProcess.abiBytes MultiProcess.abiSlice witnessBytes
  simp only [map_u8OfUInt8_bytesOfU8List]

private noncomputable def witnessHash : Model.Digest :=
  MultiProcess.digestOfArray witnessHashArr

private theorem abiDigest_witnessHash : MultiProcess.abiDigest witnessHash = witnessHashArr := by
  apply Aeneas.Std.Array.ext
  unfold MultiProcess.abiDigest witnessHash MultiProcess.digestOfArray
  simp only [Array.from_val]
  exact map_u8OfUInt8_bytesOfU8List witnessHashArr.val

/-- Shared two-step prefix for both processes: `newInput witnessOneThread` (returning input `0`)
followed by `nameNativeModule 0 0 "M"` (returning `.Ok ()`), ending at checkpoint counter `0`. -/
private theorem witness_shared_prefix {b : BuildIdentity} (hb : b.kernel = extractedImage)
    {inp0 inp1 : parse.Input}
    (hnew : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.Input.new witnessOneThread) inp0 0)
    (hname : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.views.Input.name_native_module inp0 0#u32 strM) (.Ok (), inp1) 0) :
    ∃ (pref : List MultiProcess.CallEvent) (σ : MultiProcess.ConcurrentRuntime),
      σ.now.cells.draws.counter = 0 ∧
      MultiProcess.endState pref = (MultiProcess.HostState.empty.allocInput inp1) ∧
      (pref.map (fun ev => (⟨ev.call, ev.ret⟩ : MultiProcess.Event))) = [
        ⟨.session (.newInput witnessOneThread), 0⟩,
        ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩
      ] ∧
      Nonempty (CallerSerialM6 b (fun _ => False) pref σ) := by
  obtain ⟨σ₀, hcnt0, ⟨hs₀⟩⟩ := callerSerialM6_nil (b := b) (relied := fun _ => False) hb
  -- Step 1: `.session (.newInput witnessOneThread)` -> `0`
  let st1 : MultiProcess.HostState := MultiProcess.HostState.empty.allocInput inp0
  have hev1 : QDM6EntryEval hs₀.tls₀ σ₀.now.cells.draws.counter
      (.session (.newInput witnessOneThread)) (ULift.up ()) 0 inp0 0 := by
    rw [hcnt0]
    obtain ⟨q, hq, hev⟩ := hnew (tls := hs₀.tls₀) []
    rw [List.append_nil] at hev
    exact ⟨q, hev, hq⟩
  obtain ⟨σ₁, hcnt1, ⟨hs₁⟩⟩ := callerSerialM6_snoc hs₀
    (c := .session (.newInput witnessOneThread)) (args := ULift.up ()) (ret := 0) (out := inp0)
    (post := st1) (c1 := 0)
    (fun _ _ _ _ _ h => by cases h)
    (by simp [MultiProcess.argsAt, MultiProcess.sessionArgsAt])
    (by simp [MultiProcess.endState, MultiProcess.leaveState, MultiProcess.sessionLeaveState, MultiProcess.HostState.empty, st1])
    hev1
  -- Step 2: `.nameNativeModule 0 0#u32 "M"` -> `.Ok ()`
  let st2 : MultiProcess.HostState := st1.updateInput 0 inp1
  have hst2_eq : st2 = MultiProcess.HostState.empty.allocInput inp1 := by
    simp only [st2, st1, MultiProcess.HostState.allocInput, MultiProcess.HostState.updateInput, MultiProcess.HostState.empty]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [MultiProcess.setFn, hi]
  have hev2 : QDM6EntryEval hs₁.tls₀ σ₁.now.cells.draws.counter
      (.nameNativeModule 0 0#u32 "M") (ULift.up ⟨inp0, strM_fits⟩) (.Ok ()) inp1 0 := by
    rw [hcnt1]
    obtain ⟨q, hq, hev⟩ := hname (tls := hs₁.tls₀) []
    rw [List.append_nil] at hev
    exact ⟨q, hev, hq⟩
  obtain ⟨σ₂, hcnt2, ⟨hs₂⟩⟩ := callerSerialM6_snoc hs₁
    (c := .nameNativeModule 0 0#u32 "M") (args := ULift.up ⟨inp0, strM_fits⟩)
    (ret := .Ok ()) (out := inp1) (post := st2) (c1 := 0)
    (fun _ _ _ _ _ h => by cases h)
    (by simp [MultiProcess.endState, serialEventM6, MultiProcess.argsAt, st1, MultiProcess.HostState.allocInput, MultiProcess.HostState.empty, MultiProcess.setFn])
    (by simp [MultiProcess.endState, serialEventM6, MultiProcess.leaveState, st2])
    hev2
  have hst2End : MultiProcess.endState
      ([serialEventM6 MultiProcess.HostState.empty (.session (.newInput witnessOneThread)) 0 st1] ++
       [serialEventM6 st1 (.nameNativeModule 0 0#u32 "M") (.Ok ()) st2]) =
      MultiProcess.HostState.empty.allocInput inp1 := by
    simp [MultiProcess.endState, serialEventM6, hst2_eq]
  exact ⟨_, σ₂, hcnt2, hst2End, rfl, ⟨hs₂⟩⟩

private theorem witness_run0 {b : BuildIdentity} (hb : b.kernel = extractedImage)
    {inp0 inp1 inpOpened : parse.Input} {modCp : parse.artifact.ModuleCheckpoint}
    (hnew : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.Input.new witnessOneThread) inp0 0)
    (hname : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.views.Input.name_native_module inp0 0#u32 strM) (.Ok (), inp1) 0)
    (hbegin : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.artifact.Input.begin_module_artifact inp1 witnessRawModule)
        (.Ok modCp, inpOpened) 2)
    (hcommit : ∀ {p : Nat} {tls : ThreadLocal p},
      ∃ inpFinal0, QDEval tls 2 (Body.Kernel.parse.artifact.io.Input.commit_module_artifact
          inpOpened modCp witnessRawModule .Source)
        (.Ok { bytes := witnessBytesVec, hash := witnessHashArr }, inpFinal0) 2) :
    MultiProcess.Runs b (fun _ => False) ([
      ⟨.session (.newInput witnessOneThread), 0⟩,
      ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩,
      ⟨.beginModuleArtifact 0 witnessArg, .Ok 0⟩,
      ⟨.commitModuleArtifact 0 0 witnessArg .source, .Ok (witnessBytes, witnessHash)⟩
    ]) := by
  obtain ⟨pref, σ₂, hcnt2, hEnd2, hMap2, ⟨hs₂⟩⟩ :=
    witness_shared_prefix hb (fun {_ _} => hnew) (fun {_ _} => hname)
  let st3 : MultiProcess.HostState := ((MultiProcess.HostState.empty.allocInput inp1).updateInput 0 inpOpened).allocModToken modCp
  have hev3 : QDM6EntryEval hs₂.tls₀ σ₂.now.cells.draws.counter
      (.beginModuleArtifact 0 witnessArg)
      (ULift.up (inp1, ⟨witnessRawModule, witnessRawModule_atABI⟩))
      (.Ok 0) (inpOpened, .Ok modCp) 2 := by
    rw [hcnt2]
    obtain ⟨q, hq, hev⟩ := hbegin (tls := hs₂.tls₀) []
    rw [List.append_nil] at hev
    refine ⟨q, ?_, hq⟩
    dsimp only [MultiProcess.entryCode]
    exact hev
  obtain ⟨σ₃, hcnt3, ⟨hs₃⟩⟩ := callerSerialM6_snoc hs₂
    (c := .beginModuleArtifact 0 witnessArg)
    (args := ULift.up (inp1, ⟨witnessRawModule, witnessRawModule_atABI⟩))
    (ret := .Ok 0) (out := (inpOpened, .Ok modCp)) (post := st3) (c1 := 2)
    (fun _ _ _ _ _ h => by cases h)
    (by rw [hEnd2]; simp [MultiProcess.argsAt, MultiProcess.HostState.allocInput, MultiProcess.HostState.empty, MultiProcess.setFn])
    (by rw [hEnd2]; simp [MultiProcess.leaveState, st3, MultiProcess.HostState.allocInput, MultiProcess.HostState.empty])
    hev3
  obtain ⟨inpFinal0, hcom⟩ := hcommit (tls := hs₃.tls₀)
  let st4 : MultiProcess.HostState := (st3.updateInput 0 inpFinal0).dropModToken 0
  have hev4 : QDM6EntryEval hs₃.tls₀ σ₃.now.cells.draws.counter
      (.commitModuleArtifact 0 0 witnessArg .source)
      (ULift.up (inpOpened, modCp, ⟨witnessRawModule, witnessRawModule_atABI⟩))
      (.Ok (witnessBytes, witnessHash))
      (inpFinal0, .Ok { bytes := witnessBytesVec, hash := witnessHashArr }) 2 := by
    rw [hcnt3]
    obtain ⟨q, hq, hev⟩ := hcom []
    rw [List.append_nil] at hev
    refine ⟨q, ?_, hq⟩
    dsimp only [MultiProcess.entryCode, MultiProcess.abiProvenance]
    exact hev
  obtain ⟨σ₄, _, ⟨hs₄⟩⟩ := callerSerialM6_snoc hs₃
    (c := .commitModuleArtifact 0 0 witnessArg .source)
    (args := ULift.up (inpOpened, modCp, ⟨witnessRawModule, witnessRawModule_atABI⟩))
    (ret := .Ok (witnessBytes, witnessHash))
    (out := (inpFinal0, .Ok { bytes := witnessBytesVec, hash := witnessHashArr }))
    (post := st4) (c1 := 2)
    (fun _ _ _ _ _ h => by cases h)
    (by simp [MultiProcess.endState, serialEventM6, MultiProcess.argsAt, st3, MultiProcess.HostState.allocModToken,
          MultiProcess.HostState.updateInput, MultiProcess.HostState.allocInput, MultiProcess.HostState.empty, MultiProcess.setFn])
    (by simp [MultiProcess.endState, serialEventM6, MultiProcess.leaveState, st4, witnessBytes, witnessBytesVec, witnessHash])
    hev4
  refine ⟨_, ⟨σ₄, hs₄.exec⟩, ?_⟩
  simp [hMap2, serialEventM6]

private theorem witness_run1 {b : BuildIdentity} (hb : b.kernel = extractedImage)
    {inp0 inp1 : parse.Input}
    (hnew : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.Input.new witnessOneThread) inp0 0)
    (hname : ∀ {p : Nat} {tls : ThreadLocal p},
      QDEval tls 0 (Body.Kernel.parse.views.Input.name_native_module inp0 0#u32 strM) (.Ok (), inp1) 0)
    (himport : ∀ {p : Nat} {tls : ThreadLocal p},
      ∃ inpFinal1, QDEval tls 0 (Body.Kernel.parse.artifact.io.Input.import_module_artifact
          inp1 witnessRawModule (Slice.from witnessBytesU8 witnessBytesU8_fits) witnessHashArr)
        (.Ok .Source, inpFinal1) 2) :
    MultiProcess.Runs b (fun _ => False) ([
      ⟨.session (.newInput witnessOneThread), 0⟩,
      ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩,
      ⟨.importModuleArtifact 0 witnessArg witnessBytes witnessHash, .Ok .source⟩
    ]) := by
  obtain ⟨pref, σ₂, hcnt2, hEnd2, hMap2, ⟨hs₂⟩⟩ :=
    witness_shared_prefix hb (fun {_ _} => hnew) (fun {_ _} => hname)
  obtain ⟨inpFinal1, himp⟩ := himport (tls := hs₂.tls₀)
  let st3 : MultiProcess.HostState := (MultiProcess.HostState.empty.allocInput inp1).updateInput 0 inpFinal1
  have hev3 : QDM6EntryEval hs₂.tls₀ σ₂.now.cells.draws.counter
      (.importModuleArtifact 0 witnessArg witnessBytes witnessHash)
      (ULift.up (inp1, ⟨witnessRawModule, witnessRawModule_atABI⟩, PLift.up witnessBytes_fits))
      (.Ok .source) (inpFinal1, .Ok .Source) 2 := by
    rw [hcnt2]
    obtain ⟨q, hq, hev⟩ := himp []
    rw [List.append_nil] at hev
    refine ⟨q, ?_, hq⟩
    dsimp only [MultiProcess.entryCode]
    rw [abiBytes_witnessBytes, abiDigest_witnessHash]
    exact hev
  obtain ⟨σ₃, _, ⟨hs₃⟩⟩ := callerSerialM6_snoc hs₂
    (c := .importModuleArtifact 0 witnessArg witnessBytes witnessHash)
    (args := ULift.up (inp1, ⟨witnessRawModule, witnessRawModule_atABI⟩, PLift.up witnessBytes_fits))
    (ret := .Ok .source) (out := (inpFinal1, .Ok .Source)) (post := st3) (c1 := 2)
    (fun _ _ _ _ _ h => by cases h)
    (by rw [hEnd2]; simp [MultiProcess.argsAt, MultiProcess.HostState.allocInput, MultiProcess.HostState.empty, MultiProcess.setFn])
    (by rw [hEnd2]; simp [MultiProcess.leaveState, st3, MultiProcess.provenanceOfRaw])
    hev3
  refine ⟨_, ⟨σ₃, hs₃.exec⟩, ?_⟩
  simp [hMap2, serialEventM6]

/-- Helper: wiring and collision-absence assembly from the two concrete transcripts. -/
private theorem twoProcess_wiring_and_noCollision {b : BuildIdentity}
    {tr₀ tr₁ : MultiProcess.Transcript}
    (htr₀ : tr₀ = [
      ⟨.session (.newInput witnessOneThread), 0⟩,
      ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩,
      ⟨.beginModuleArtifact 0 witnessArg, .Ok 0⟩,
      ⟨.commitModuleArtifact 0 0 witnessArg .source, .Ok (witnessBytes, witnessHash)⟩
    ])
    (htr₁ : tr₁ = [
      ⟨.session (.newInput witnessOneThread), 0⟩,
      ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩,
      ⟨.importModuleArtifact 0 witnessArg witnessBytes witnessHash, .Ok .source⟩
    ])
    (hrun₀ : MultiProcess.Runs b (fun _ => False) tr₀)
    (hrun₁ : MultiProcess.Runs b (fun _ => False) tr₁) :
    TwoProcessCommitImportWitness b := by
  let W : MultiProcess.ArtifactProvenance [tr₀, tr₁] :=
    { rank := fun s => 4 * s.run + s.step
      rankStep := fun r s => by dsimp only; omega
      importSrc := fun s => if s = ⟨1, 2⟩ then some ⟨0, 3⟩ else none
      snapshotSrc := fun _ => none
      acyclic := by
        intro s t h
        rcases h with himp | hsnap
        · split at himp
          · rename_i hs; subst hs; cases himp; decide
          · cases himp
        · cases hsnap
      importMatch := by
        intro k i trK iid arg bytes hash prov hk hi
        subst htr₀ htr₁
        match k with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          match i with
          | 0 | 1 | 2 | 3 => simp at hi
          | n + 4 => simp at hi
        | 1 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          match i with
          | 0 | 1 => simp at hi
          | 2 =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
              MultiProcess.Event.mk.injEq] at hi
            rcases hi with ⟨hcall, hret⟩
            cases hcall
            exact ⟨⟨0, 3⟩, _, 0, 0, witnessArg, .source, by simp, rfl, rfl⟩
          | n + 3 => simp at hi
        | n + 2 => simp at hk
      snapshotMatch := by
        intro k i trK ev bytes secsL tcL threads iid' hk hi hev
        subst htr₀ htr₁
        match k with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          match i with
          | 0 | 1 | 2 | 3 =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi
            subst hi
            rcases hev with h | h <;> cases h
          | n + 4 => simp at hi
        | 1 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          match i with
          | 0 | 1 | 2 =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi
            subst hi
            rcases hev with h | h <;> cases h
          | n + 3 => simp at hi
        | n + 2 => simp at hk }
  have hrelEq : ∀ k, MultiProcess.UsedSnapshotWrite W k = fun _ => False := by
    intro k
    funext i
    apply propext
    constructor
    · rintro ⟨_, _, _, hsnap, _⟩; simp [W] at hsnap
    · exact False.elim
  have hruns : ∀ (k : Nat) (tr : MultiProcess.Transcript), ([tr₀, tr₁] : List MultiProcess.Transcript)[k]? = some tr →
      MultiProcess.Runs b (MultiProcess.UsedSnapshotWrite W k) tr := by
    intro k tr hk
    rw [hrelEq k]
    match k with
    | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; exact hk ▸ hrun₀
    | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; exact hk ▸ hrun₁
    | n + 2 => simp at hk
  have hnoColl : ¬ MultiProcess.HasBlake3Collision [tr₀, tr₁] := by
    rintro ⟨s₁, hs₁, s₂, hs₂, hne, _⟩
    subst htr₀ htr₁
    have hem : MultiProcess.emittedSections [[
        ⟨.session (.newInput witnessOneThread), 0⟩,
        ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩,
        ⟨.beginModuleArtifact 0 witnessArg, .Ok 0⟩,
        ⟨.commitModuleArtifact 0 0 witnessArg .source, .Ok (witnessBytes, witnessHash)⟩
      ], [
        ⟨.session (.newInput witnessOneThread), 0⟩,
        ⟨.nameNativeModule 0 0#u32 "M", .Ok ()⟩,
        ⟨.importModuleArtifact 0 witnessArg witnessBytes witnessHash, .Ok .source⟩
      ]] = [witnessBytes] := by
      simp [MultiProcess.emittedSections]
    rw [hem] at hs₁ hs₂
    simp only [List.mem_singleton] at hs₁ hs₂
    exact hne (hs₁.trans hs₂.symm)
  exact ⟨tr₀, tr₁, W, hruns, hnoColl,
    3, 2, 0, 0, 0, witnessArg, witnessBytes, witnessHash, .source,
    by rw [htr₀]; rfl, by rw [htr₁]; rfl, rfl⟩

/-- Concrete two-process non-vacuity witness for `Leap.Statement.MultiProcess.kernel_sound` over an empty module `"M"`:
process 0 creates an ordinary input (`newInput witnessOneThread`), names module `0` as `"M"`,
opens and commits the empty module artifact (`beginModuleArtifact` + `commitModuleArtifact`), and
process 1 creates an ordinary input, names module `0` as `"M"`, and imports the exact same bytes
and BLAKE3 digest (`importModuleArtifact`), returning `.source`. Both transcripts satisfy
`RunsM6`, rank-based `DagWiring`, and `¬ HasBlake3CollisionM6`. Because the example module is
empty, it makes no claim about replaying a declaration. -/
theorem two_process_commit_import_witness (b : BuildIdentity)
    (host : StdLibAndImagePremises b) : TwoProcessCommitImportWitness b := by
  obtain ⟨inp0, inp1, inpOpened, modCp, hsteps⟩ := witness_qdeval_steps
  exact twoProcess_wiring_and_noCollision rfl rfl
    (witness_run0 host.kernelImage
      (fun {_ _} => (hsteps).1)
      (fun {_ _} => (hsteps).2.1)
      (fun {_ _} => (hsteps).2.2.1)
      (fun {_ _} => (hsteps).2.2.2.1))
    (witness_run1 host.kernelImage
      (fun {_ _} => (hsteps).1)
      (fun {_ _} => (hsteps).2.1)
      (fun {_ _} => (hsteps).2.2.2.2))

end ConcreteWitness

end Layered.Stateful
