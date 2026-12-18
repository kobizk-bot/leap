module

public import LeapRefinement.Session.ShapeCalls

/-!
# Open semantic obligations of the session theorem

The semantic fields are stated over a coupling the producer chooses: `C p D` relates the
session after the returned prefix `p` to the diagram `D` built so far, and `M p ev iid pre D`
relates a call `ev` that settles input `iid`'s queue to the diagram after the first submissions
`pre` of that queue. The composition threads both. Each field receives the call's graph
equation through `Reachable`, the physical invariant after the call and the physical exactness
of the call's own observations, all proved by T1.

Every call that does not settle a queue owes the preservation of `C` with the diagram unchanged;
caller drops of inputs and tokens are part of each event in this transcription and are covered by
the field of the call they precede. A settling call owes opening the cursor, one step per queued
submission by its kind (which also yields the world at the new cut), and closing it. A
successful query owes its postcondition in the world its coupling gives. The settlement and query
fields include the native reductions (`hNatStep`) until the native equations are proved.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value

namespace Leap.EndStatement

/-- The kind of a queued submission, which decides who owes its settlement. -/
inductive RecordKind where
  | constant
  | quotient
  | inductive
  | nestedInductive
  | flagged
  deriving DecidableEq

/-- The nested-auxiliary count recorded in the first installed former row of a submission. -/
def formerNested (q : SubmittedRecord) : Nat :=
  match q.rows.rows.head? with
  | some (_, d) =>
    match d.kind with
    | .Inductive _ _ _ _ _ n _ _ _ => n.val
    | _ => 0
  | none => 0

/-- Safe axioms, definitions, theorems and opaques are constants; a safe inductive block is
nested when its installed former records nested auxiliaries; unsafe and partial submissions,
mutual blocks included, are flagged. -/
def recordKind (q : SubmittedRecord) : RecordKind :=
  if q.captured.submittedSafe then
    match q.captured.decl with
    | .Quotient _ _ => .quotient
    | .Inductive _ => if formerNested q = 0 then .inductive else .nestedInductive
    | _ => .constant
  else .flagged

/-- The physical facts T1 proves about a returned call: the invariant after it and the exactness
of its own observations. -/
def StepFacts (p : RustPrefix) (ev : CallEvent) : Prop :=
  SessionInv (p ++ [ev]) ∧ ∀ o ∈ stepObs p ev, PhysicalAt (p ++ [ev]) o

/-! ### Which call owes what -/

/-- A new input. -/
def IsNewInput (_p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ th, ev.call = .newInput th

/-- A builder call. -/
def IsBuilder (_p : RustPrefix) (ev : CallEvent) : Prop :=
  (∃ i pfx s, ev.call = .mkStrName i pfx s) ∨ (∃ i pfx k, ev.call = .mkNumName i pfx k) ∨
  (∃ i u, ev.call = .level i u) ∨ (∃ i e, ev.call = .node i e)

/-- A successful `declare` whose submitted keys the journal does not hold. -/
def IsDeclareOkFresh (p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ iid d pre post obs ij, ev = ⟨.declare iid d, pre, .Ok (), post, obs⟩ ∧
    (journal p).inputs iid = some ij ∧ lookupEntries ij (submittedPrimaryNames d) = []

/-- A successful `declare` some of whose submitted keys the journal holds. -/
def IsDeclareOkDuplicate (p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ iid d pre post obs ij, ev = ⟨.declare iid d, pre, .Ok (), post, obs⟩ ∧
    (journal p).inputs iid = some ij ∧ lookupEntries ij (submittedPrimaryNames d) ≠ []

/-- A refused `declare`. -/
def IsDeclareErr (_p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ iid d pre e post obs, ev = ⟨.declare iid d, pre, .Err e, post, obs⟩

/-- A failed `flush`. -/
def IsFlushErr (_p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ iid pre e post obs, ev = ⟨.flush iid, pre, .Err e, post, obs⟩

/-- The input's post-state is not drained. -/
def NotDrainedAfter (post : Leap.Statement.HostState) (iid : Leap.Statement.InputId) : Prop :=
  ¬ ∃ inp, post.inputs iid = some inp ∧ drained inp

/-- A refused `checkpoint` or query that left its input undrained, or a refused
`commit_checkpoint` with the owning token: the input is poisoned. -/
def IsRefusalPoisoned (_p : RustPrefix) (ev : CallEvent) : Prop :=
  (∃ iid pre e post obs, ev = ⟨.checkpoint iid, pre, .Err e, post, obs⟩ ∧ NotDrainedAfter post iid) ∨
  (∃ iid tid pre e post obs, ev = ⟨.commitCheckpoint iid tid, pre, .Err e, post, obs⟩ ∧
    OwnsActiveCheckpoint pre iid tid) ∨
  (∃ iid ps x n pre e post obs, ev = ⟨.whnfUnder iid ps x n, pre, .Err e, post, obs⟩ ∧
    NotDrainedAfter post iid) ∨
  (∃ iid ps x n pre e post obs, ev = ⟨.inferUnder iid ps x n, pre, .Err e, post, obs⟩ ∧
    NotDrainedAfter post iid) ∨
  (∃ iid ps x y n pre e post obs, ev = ⟨.defEqUnder iid ps x y n, pre, .Err e, post, obs⟩ ∧
    NotDrainedAfter post iid)

/-- A `commit_checkpoint` refused for a token that does not own the active transaction, or a
refused `rollback`: the input is unchanged. -/
def IsRefusalUnchanged (_p : RustPrefix) (ev : CallEvent) : Prop :=
  (∃ iid tid pre e post obs, ev = ⟨.commitCheckpoint iid tid, pre, .Err e, post, obs⟩ ∧
    ¬ OwnsActiveCheckpoint pre iid tid) ∨
  (∃ iid tid pre e post obs, ev = ⟨.rollbackCheckpoint iid tid, pre, .Err e, post, obs⟩)

/-- An inspection. -/
def IsInspection (_p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ i op, ev.call = .inspect i op

/-- A view naming call. -/
def IsViewNaming (_p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ i op, ev.call = .viewOp i op

/-- A checking-memory call. -/
def IsMemory (_p : RustPrefix) (ev : CallEvent) : Prop :=
  (∃ i, ev.call = .releaseCheckingMemory i) ∨ ∃ i, ev.call = .takeRelease i

/-- A successful `rollback`. -/
def IsRollbackOk (_p : RustPrefix) (ev : CallEvent) : Prop :=
  ∃ iid tid pre post obs, ev = ⟨.rollbackCheckpoint iid tid, pre, .Ok (), post, obs⟩

/-! ### The session diagram -/

/-- The private seed at every fresh cut. -/
noncomputable def seedDiagram : Diagram where
  inDom h := ∃ i, h = .fresh i
  closed h hh := by obtain ⟨i, rfl⟩ := hh; trivial
  world _ _ := freshWorld

/-- What the composition knows about the diagram at a boundary of prefix `p`: it realizes every
cut it has, and holds every live settled cut and frame of the journal. -/
def DiagramOK (fullInd : Bool) (p : RustPrefix) (D : Diagram) : Prop :=
  (∀ h (hh : D.inDom h), CutOKCore fullInd D h hh) ∧
  ∀ iid ij, (journal p).inputs iid = some ij → D.inDom ij.H ∧ ∀ fr ∈ ij.frames, D.inDom fr.cut

/-! ### Field shapes -/

/-- A call of kind `P` that settles no queue preserves the coupling with the diagram unchanged. -/
def CouplingStep (fullInd : Bool) (b : Leap.Statement.BuildIdentity) (A : Leap.Statement.Call → Prop)
    (C : RustPrefix → Diagram → Prop) (P : RustPrefix → CallEvent → Prop) : Prop :=
  ∀ (p : RustPrefix) (ev : CallEvent) (D : Diagram),
    Reachable b A (p ++ [ev]) → StepFacts p ev → DiagramOK fullInd p D → P p ev → C p D →
      C (p ++ [ev]) D

/-- One queued submission of kind `k` settles: from the cursor before it, a world at the cut
after it realizes that cut, and the cursor advances over the extended diagram. -/
def SettleStep (fullInd : Bool) (b : Leap.Statement.BuildIdentity) (A : Leap.Statement.Call → Prop)
    (M : RustPrefix → CallEvent → Leap.Statement.InputId → List SubmittedRecord → Diagram → Prop)
    (k : RecordKind) : Prop :=
  ∀ (p : RustPrefix) (ev : CallEvent) (iid : Leap.Statement.InputId) (ij : InputJournal)
    (pre rest : List SubmittedRecord) (q : SubmittedRecord) (D : Diagram)
    (hh : D.inDom (ij.H.appendSubmitted pre)),
    Reachable b A (p ++ [ev]) → StepFacts p ev → DiagramOK fullInd p D →
    (journal p).inputs iid = some ij →
    ij.Q = pre ++ q :: rest → SettlesQueue iid ev → recordKind q = k → M p ev iid pre D →
    ∃ W, CutOKCore fullInd (D.extend (.snoc (ij.H.appendSubmitted pre) q) W hh)
        (.snoc (ij.H.appendSubmitted pre) q) (D.extend_self _ _ _) ∧
      M p ev iid (pre ++ [q]) (D.extend (.snoc (ij.H.appendSubmitted pre) q) W hh)

/-- A successful query of kind `kind` meets its postcondition in the world of its settled cut,
given the coupling after the call. -/
def QueryStep (fullInd : Bool) (b : Leap.Statement.BuildIdentity) (A : Leap.Statement.Call → Prop)
    (C : RustPrefix → Diagram → Prop) (kind : QueryKind) : Prop :=
  ∀ (p : RustPrefix) (ev : CallEvent) (iid : Leap.Statement.InputId) (ij : InputJournal) (params : List U32)
    (a1 : U32) (a2 : Option U32) (n : Usize) (res : QueryResultVal) (pa qa : CapturedArenas)
    (D : Diagram) (hh : D.inDom (ij.H.appendSubmitted ij.Q)),
    Reachable b A (p ++ [ev]) → StepFacts p ev → (journal p).inputs iid = some ij →
    Obs.queryObs p.length iid (ij.H.appendSubmitted ij.Q) kind params a1 a2 n res pa qa ∈
      (advance (journal p) ev).2 →
    DiagramOK fullInd (p ++ [ev]) D → C (p ++ [ev]) D →
    QueryPost (D.world _ hh) iid p.length kind params a1 a2 n res pa qa

/-- Open semantic obligations over a producer-chosen coupling `C` and settlement cursor `M`. -/
structure SemanticObligations (fullInd : Bool) (b : Leap.Statement.BuildIdentity) (A : Leap.Statement.Call → Prop)
    (C : RustPrefix → Diagram → Prop)
    (M : RustPrefix → CallEvent → Leap.Statement.InputId → List SubmittedRecord → Diagram → Prop) : Prop where
  /-- The empty session is coupled to the seed diagram. -/
  init : C ([] : RustPrefix) seedDiagram
  newInput : CouplingStep fullInd b A C IsNewInput
  builder : CouplingStep fullInd b A C IsBuilder
  declareOkFresh : CouplingStep fullInd b A C IsDeclareOkFresh
  declareOkDuplicate : CouplingStep fullInd b A C IsDeclareOkDuplicate
  declareErr : CouplingStep fullInd b A C IsDeclareErr
  flushErr : CouplingStep fullInd b A C IsFlushErr
  refusalPoisoned : CouplingStep fullInd b A C IsRefusalPoisoned
  refusalUnchanged : CouplingStep fullInd b A C IsRefusalUnchanged
  /-- A successful rollback re-couples the input to its saved frame's world. -/
  rollbackOk : CouplingStep fullInd b A C IsRollbackOk
  inspection : CouplingStep fullInd b A C IsInspection
  viewNaming : CouplingStep fullInd b A C IsViewNaming
  memory : CouplingStep fullInd b A C IsMemory
  /-- A call whose opening flush settles input `iid`'s queue opens the cursor before its first
  submission. -/
  openSettle : ∀ (p : RustPrefix) (ev : CallEvent) (iid : Leap.Statement.InputId) (ij : InputJournal) (D : Diagram),
    Reachable b A (p ++ [ev]) → StepFacts p ev → DiagramOK fullInd p D →
    (journal p).inputs iid = some ij → SettlesQueue iid ev → C p D → M p ev iid List.nil D
  settleConstant : SettleStep fullInd b A M .constant
  settleQuotient : SettleStep fullInd b A M .quotient
  settleInductive : SettleStep fullInd b A M .inductive
  settleNestedInductive : SettleStep fullInd b A M .nestedInductive
  settleFlagged : SettleStep fullInd b A M .flagged
  /-- The cursor past the whole queue gives the coupling after the call. -/
  closeSettle : ∀ (p : RustPrefix) (ev : CallEvent) (iid : Leap.Statement.InputId) (ij : InputJournal) (D : Diagram),
    Reachable b A (p ++ [ev]) → StepFacts p ev → DiagramOK fullInd p D →
    (journal p).inputs iid = some ij → SettlesQueue iid ev → M p ev iid ij.Q D → C (p ++ [ev]) D
  queryWhnf : QueryStep fullInd b A C .whnf
  queryInfer : QueryStep fullInd b A C .infer
  queryDefEq : QueryStep fullInd b A C .defEq

theorem SemanticObligations.settle {fullInd : Bool} {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop}
    {C : RustPrefix → Diagram → Prop}
    {M : RustPrefix → CallEvent → Leap.Statement.InputId → List SubmittedRecord → Diagram → Prop}
    (obl : SemanticObligations fullInd b A C M) (k : RecordKind) : SettleStep fullInd b A M k := by
  cases k
  · exact obl.settleConstant
  · exact obl.settleQuotient
  · exact obl.settleInductive
  · exact obl.settleNestedInductive
  · exact obl.settleFlagged

theorem SemanticObligations.query {fullInd : Bool} {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop}
    {C : RustPrefix → Diagram → Prop}
    {M : RustPrefix → CallEvent → Leap.Statement.InputId → List SubmittedRecord → Diagram → Prop}
    (obl : SemanticObligations fullInd b A C M) (kind : QueryKind) : QueryStep fullInd b A C kind := by
  cases kind
  · exact obl.queryWhnf
  · exact obl.queryInfer
  · exact obl.queryDefEq

/-! ### Every call either settles a queue or owes a coupling step -/

/-- The input of a returned call is live before it. -/
theorem StepGraph.input_live {st : Leap.Statement.HostState} {ev : CallEvent} {iid : Leap.Statement.InputId}
    (h : StepGraph st ev) (hi : ev.call.input? = some iid) : ∃ inp, ev.pre.inputs iid = some inp := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c <;> simp only [Leap.Statement.Call.input?, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;>
    simp only [StepGraph] at h
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩
  · obtain ⟨-, inp, -, h, -⟩ := h; exact ⟨inp, h⟩

/-- The input of a returned call has a journal entry before it. -/
theorem journal_entry_of_step {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId}
    (hI : SessionInv p) (h : StepGraph (endState p) ev) (hi : ev.call.input? = some iid) :
    ∃ ij, (journal p).inputs iid = some ij := by
  obtain ⟨inp, hinp⟩ := h.input_live hi
  have hF : HostFrameBetween (endState p) ev.hostObs ev.pre := by
    rcases ev with ⟨c, pre, ret, post, obs⟩
    cases c <;> exact h.1
  obtain ⟨-, hC⟩ := hI.frame hF
  obtain ⟨ij, hij, -⟩ := hC.entry hinp
  rw [erasedJournal_inputs] at hij
  split at hij
  · cases hij
  · exact ⟨ij, hij⟩

/-- A call that settles no queue of a live input falls under one of the coupling-step kinds. -/
theorem nonSettling_kind {p : RustPrefix} {ev : CallEvent} (hI : SessionInv p)
    (h : StepGraph (endState p) ev)
    (hn : ¬ ∃ iid ij, SettlesQueue iid ev ∧ (journal p).inputs iid = some ij) :
    IsNewInput p ev ∨ IsBuilder p ev ∨ IsDeclareOkFresh p ev ∨ IsDeclareOkDuplicate p ev ∨
      IsDeclareErr p ev ∨ IsFlushErr p ev ∨ IsRefusalPoisoned p ev ∨ IsRefusalUnchanged p ev ∨
      IsRollbackOk p ev ∨ IsInspection p ev ∨ IsViewNaming p ev ∨ IsMemory p ev := by
  have settles : ∀ {iid}, ev.call.input? = some iid → SettlesQueue iid ev → False := by
    intro iid hi hq
    obtain ⟨ij, hij⟩ := journal_entry_of_step hI h hi
    exact hn ⟨iid, ij, hq, hij⟩
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | newInput th => exact .inl ⟨th, rfl⟩
  | mkStrName i pfx s => exact .inr (.inl (.inl ⟨i, pfx, s, rfl⟩))
  | mkNumName i pfx k => exact .inr (.inl (.inr (.inl ⟨i, pfx, k, rfl⟩)))
  | level i u => exact .inr (.inl (.inr (.inr (.inl ⟨i, u, rfl⟩))))
  | node i e => exact .inr (.inl (.inr (.inr (.inr ⟨i, e, rfl⟩))))
  | declare i d =>
    cases ret with
    | Ok u =>
      cases u
      obtain ⟨ij, hij⟩ := journal_entry_of_step hI h (iid := i) rfl
      by_cases hl : lookupEntries ij (submittedPrimaryNames d) = []
      · exact .inr (.inr (.inl ⟨i, d, pre, post, obs, ij, rfl, hij, hl⟩))
      · exact .inr (.inr (.inr (.inl ⟨i, d, pre, post, obs, ij, rfl, hij, hl⟩)))
    | Err e => exact .inr (.inr (.inr (.inr (.inl ⟨i, d, pre, e, post, obs, rfl⟩))))
  | flush i =>
    cases ret with
    | Ok u => cases u; exact (settles (iid := i) rfl ⟨rfl, trivial⟩).elim
    | Err e => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, pre, e, post, obs, rfl⟩)))))
  | checkpoint i =>
    cases ret with
    | Ok t => exact (settles (iid := i) rfl ⟨rfl, trivial⟩).elim
    | Err e =>
      by_cases hd : ∃ inp, post.inputs i = some inp ∧ drained inp
      · exact (settles (iid := i) rfl ⟨rfl, hd⟩).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨i, pre, e, post, obs, rfl, hd⟩)))))))
  | commitCheckpoint i t =>
    cases ret with
    | Ok u => cases u; exact (settles (iid := i) rfl ⟨rfl, trivial⟩).elim
    | Err e =>
      by_cases ho : OwnsActiveCheckpoint pre i t
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl ⟨i, t, pre, e, post, obs, rfl, ho⟩))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨i, t, pre, e, post, obs, rfl, ho⟩))))))))
  | rollbackCheckpoint i t =>
    cases ret with
    | Ok u => cases u; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, t, pre, post, obs, rfl⟩))))))))
    | Err e => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr ⟨i, t, pre, e, post, obs, rfl⟩))))))))
  | whnfUnder i ps x n =>
    cases ret with
    | Ok r => exact (settles (iid := i) rfl ⟨rfl, trivial⟩).elim
    | Err e =>
      by_cases hd : ∃ inp, post.inputs i = some inp ∧ drained inp
      · exact (settles (iid := i) rfl ⟨rfl, hd⟩).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl ⟨i, ps, x, n, pre, e, post, obs, rfl, hd⟩)))))))))
  | inferUnder i ps x n =>
    cases ret with
    | Ok r => exact (settles (iid := i) rfl ⟨rfl, trivial⟩).elim
    | Err e =>
      by_cases hd : ∃ inp, post.inputs i = some inp ∧ drained inp
      · exact (settles (iid := i) rfl ⟨rfl, hd⟩).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨i, ps, x, n, pre, e, post, obs, rfl, hd⟩))))))))))
  | defEqUnder i ps x y n =>
    cases ret with
    | Ok r => exact (settles (iid := i) rfl ⟨rfl, trivial⟩).elim
    | Err e =>
      by_cases hd : ∃ inp, post.inputs i = some inp ∧ drained inp
      · exact (settles (iid := i) rfl ⟨rfl, hd⟩).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr ⟨i, ps, x, y, n, pre, e, post, obs, rfl, hd⟩))))))))))
  | inspect i op => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, op, rfl⟩)))))))))
  | viewOp i op => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, op, rfl⟩))))))))))
  | releaseCheckingMemory i => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl⟩)))))))))))
  | takeRelease i => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, rfl⟩)))))))))))

end Leap.EndStatement
