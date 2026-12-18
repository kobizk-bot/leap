module

public import LeapRefinement.EndStatement.Calls

/-!
# End Statement: M1–M3 History Fold (`Journal`), `advance`, `scan`, and Compulsory Observations

M1–M3 history fold (`Journal`), `advance`, `scan`, and compulsory observations for the M1–M3
alphabets. M4 acquisitions, module views, and published products are outside this M1–M3 fold.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-! ### Occurrences, captured arenas, submissions, and M1–M3 history cuts -/

/-- Unique identity of a live installed row occurrence across epochs and rollbacks. -/
structure Occurrence where
  epoch : Leap.Statement.InputId
  eventIdx : Nat
  rowInBlock : Nat
  deriving DecidableEq, Repr

/-- Captured physical arena extents and cell accessors at a call boundary. -/
structure CapturedArenas where
  nameCount : Nat
  levelCount : Nat
  nodeCount : Nat
  keys : Nat → Option Kernel.env.NameKey
  levels : Nat → Option Kernel.level_ast.Univ
  nodes : Nat → Option Kernel.expr_ast.Node

/-- Capture the physical arenas of a live `Input` through the extracted `Arena.try_get` lookup. -/
noncomputable def captureArenas (inp : Kernel.parse.Input) : CapturedArenas where
  nameCount := arenaLen inp.env.name_keys
  levelCount := arenaLen inp.t.u.levels
  nodeCount := arenaLen inp.t.scope.packed
  keys := arenaCell inp.env.name_keys
  levels := arenaCell inp.t.u.levels
  nodes := termCell inp.t.scope

/-- Whether a submitted `Declaration` is a fresh safe declaration (as opposed to an unsafe/partial
flagged declaration or a refused `MutualDefinitions _ .Safe`). Flags come from the submitted
argument. -/
def declSubmittedSafe : Kernel.declaration.Declaration → Bool
  | .Axiom _ unsafe_ => !unsafe_
  | .Definition _ _ _ .Safe => true
  | .Definition _ _ _ _ => false
  | .Theorem _ _ => true
  | .Opaque _ _ unsafe_ => !unsafe_
  | .Quotient _ _ => true
  | .Inductive blk =>
    blk.types.val.all fun ty =>
      !ty.unsafe_ && ty.constructors.val.all fun ct => !ct.unsafe_
  | .MutualDefinitions _ _ => false

/-- Whether a submitted `Declaration` is the refused `MutualDefinitions _ .Safe` variant
(`declaration.rs:304-307`). -/
def isRefusedSafeMutual : Kernel.declaration.Declaration → Bool
  | .MutualDefinitions _ .Safe => true
  | _ => false

/-- Ordered expected primary member name handles of a submitted `Declaration`
(`declaration.rs:136-163`), used to classify fresh vs duplicate submissions and to check
member presence. Generated recursors are tracked alongside primary rows in `installedKeys`. -/
def submittedPrimaryNames : Kernel.declaration.Declaration → List U32
  | .Axiom sig _ => [sig.«name»]
  | .Definition sig _ _ _ => [sig.«name»]
  | .Theorem sig _ => [sig.«name»]
  | .Opaque sig _ _ => [sig.«name»]
  | .Quotient sig _ => [sig.«name»]
  | .Inductive blk =>
    blk.types.val.flatMap fun ty =>
      ty.signature.«name» :: ty.constructors.val.map fun ct => ct.signature.«name»
  | .MutualDefinitions defs _ =>
    defs.val.map fun d => d.signature.«name»

/-- Caller-supplied declaration payload captured at submission (before any erasure) together with
its pre-call arenas and expected primary member names. -/
structure SubmittedBlock where
  eventIdx : Nat
  decl : Kernel.declaration.Declaration
  preArenas : CapturedArenas
  expectedNames : List U32
  submittedSafe : Bool

/-- Actual post-call physical declaration-map delta recorded for a submission. -/
structure RowDelta where
  rows : List (U32 × Kernel.env.Decl)
  removed : List U32
  postArenas : CapturedArenas

/-- Completed or queued submission event carried inside a `HistoryCut`. -/
structure SubmittedRecord where
  epoch : Leap.Statement.InputId
  captured : SubmittedBlock
  rows : RowDelta

/-- M1–M3 completed-history cut:
fresh seed (`Input::new`) or ordered extension by a submitted declaration block. -/
inductive HistoryCut where
  | fresh (epoch : Leap.Statement.InputId)
  | snoc (prev : HistoryCut) (ev : SubmittedRecord)

/-- Append an ordered list of queued `SubmittedRecord`s onto a settled `HistoryCut`. -/
def HistoryCut.appendSubmitted (h : HistoryCut) (q : List SubmittedRecord) : HistoryCut :=
  q.foldl HistoryCut.snoc h

/-- Epoch (`InputId`) of a `HistoryCut`. -/
def HistoryCut.epoch : HistoryCut → Leap.Statement.InputId
  | .fresh e => e
  | .snoc prev _ => prev.epoch

/-- Query kind for M3 query observations. -/
inductive QueryKind where
  | whnf
  | infer
  | defEq
  deriving DecidableEq, Repr

/-- Query result value carried by a successful M3 query observation. -/
inductive QueryResultVal where
  | expr (handle : U32)
  | flag (value : Bool)
  deriving DecidableEq, Repr

/-- Journalled entry for an installed key: `(key, occ, settled, decl)` where `settled = true`
iff the occurrence belongs to settled history `H` and `false` iff it is still pending in `Q`,
and `decl` is the exact installed `Kernel.env.Decl` row recorded at its creation delta. -/
structure InstalledEntry where
  key : U32
  occ : Occurrence
  settled : Bool
  decl : Kernel.env.Decl

/-- Saved checkpoint frame recorded on a live input's transaction stack.
Carries the exact event index of the `checkpoint` call, the saved cut `H`, the value owner ID,
the captured arenas, and the exact saved `InstalledEntry` catalogue of `H`. -/
structure FrameState where
  eventIdx : Nat
  cut : HistoryCut
  tokenId : Leap.Statement.TokenId
  ownerId : Nat
  capturedArenas : CapturedArenas
  capturedEntries : List InstalledEntry

/-- Per-input journal state tracking settled history `H`, pending queue `Q`, saved checkpoint
frames, poison bit, captured arenas, and installed `InstalledEntry` rows. -/
structure InputJournal where
  iid : Leap.Statement.InputId
  H : HistoryCut
  Q : List SubmittedRecord
  frames : List FrameState
  failed : Bool
  arenas : CapturedArenas
  installedKeys : List InstalledEntry

/-- Mark all currently pending entries in `installedKeys` as settled (used when `Q` promotes into `H`). -/
def settleInstalledKeys (ks : List InstalledEntry) : List InstalledEntry :=
  ks.map fun e => { e with settled := true }

/-- Global M1–M3 journal state across all live inputs. -/
structure Journal where
  nextEvent : Nat
  inputs : Leap.Statement.InputId → Option InputJournal
  liveIds : List Leap.Statement.InputId

/-- Initial empty journal before any calls (`scan [] = (Journal.empty, [])`). -/
def Journal.empty : Journal where
  nextEvent := 0
  inputs := fun _ => none
  liveIds := []

/-- Compulsory observations emitted by `scan` at every M1–M3 call boundary. Every observation carries the exact `eventIdx`
(`p[eventIdx]? = some ev`) at which it was emitted, never the end state of the prefix. -/
inductive Obs where
  | boundary (eventIdx : Nat) (ev : CallEvent)
  | currentState (eventIdx : Nat) (iid : Leap.Statement.InputId) (H : HistoryCut) (Q : List SubmittedRecord)
      (failed : Bool) (arenas : CapturedArenas) (installedKeys : List InstalledEntry)
  | savedFrame (eventIdx : Nat) (iid : Leap.Statement.InputId) (frame : FrameState)
  | settledState (eventIdx : Nat) (iid : Leap.Statement.InputId) (H : HistoryCut) (arenas : CapturedArenas)
  | retainedPrefix (eventIdx : Nat) (iid : Leap.Statement.InputId) (H : HistoryCut) (arenas : CapturedArenas)
  | freshReceipt (eventIdx : Nat) (iid : Leap.Statement.InputId) (settledBase : HistoryCut)
      (predecessor : HistoryCut) (sub : SubmittedRecord)
  | duplicateReceipt (eventIdx : Nat) (iid : Leap.Statement.InputId) (H : HistoryCut) (Q : List SubmittedRecord)
      (decl : Kernel.declaration.Declaration) (preArenas : CapturedArenas)
      (existing : List InstalledEntry) (delta : RowDelta)
  | queryObs (eventIdx : Nat) (iid : Leap.Statement.InputId) (H : HistoryCut)
      (kind : QueryKind) (params : List U32) (arg1 : U32) (arg2 : Option U32) (n : Usize)
      (result : QueryResultVal) (preArenas postArenas : CapturedArenas)
  | discrepancy (eventIdx : Nat) (reason : String)

/-- Current-state and saved-frame observations emitted at the end of event `eventIdx`.
Tagged with `eventIdx` (NOT `eventIdx + 1`) so `PhysicalAt` checks each historical observation
against its own event's post-state `p[eventIdx]?.post`. -/
def current (eventIdx : Nat) (s : Journal) : List Obs :=
  s.liveIds.foldr (fun iid acc =>
    match s.inputs iid with
    | none => acc
    | some ij =>
      Obs.currentState eventIdx iid ij.H ij.Q ij.failed ij.arenas ij.installedKeys ::
      (ij.frames.map (Obs.savedFrame eventIdx iid)) ++ acc) []

/-- Erase caller-dropped input IDs from a `Journal` before advancing the next call. -/
def eraseDropped (s : Journal) (dropped : List Leap.Statement.InputId) : Journal where
  nextEvent := s.nextEvent
  inputs := fun iid => if iid ∈ dropped then none else s.inputs iid
  liveIds := s.liveIds.filter fun iid => !(dropped.contains iid)

/-- Update one live `InputJournal` entry in `Journal`. -/
def Journal.setInput (s : Journal) (iid : Leap.Statement.InputId) (ij : InputJournal) : Journal where
  nextEvent := s.nextEvent
  inputs := fun j => if j = iid then some ij else s.inputs j
  liveIds := if s.liveIds.contains iid then s.liveIds else s.liveIds ++ [iid]

/-- Compute installed-key entries `{ key, occ, settled := false, decl }` introduced by a fresh
submission from its canonically ordered installed rows `rows` (so generated recursors and all
multi-row members enter `installedKeys` with the exact `rowInBlock` ordinal). -/
def freshRowEntries (epoch eventIdx : Nat) (rows : List (U32 × Kernel.env.Decl)) :
    List InstalledEntry :=
  (rows.zipIdx).map fun ((k, d), pos) =>
    { key := k, occ := { epoch, eventIdx, rowInBlock := pos }, settled := false, decl := d }

/-- Look up pre-existing `InstalledEntry` records for a list of names in an `InputJournal`. -/
def lookupEntries (ij : InputJournal) (names : List U32) : List InstalledEntry :=
  names.filterMap fun n => ij.installedKeys.find? fun e => e.key == n

/-- Whether an `Input` is physically drained (computable `Bool` companion to `drained`). -/
def drainedBool (r : Kernel.parse.Input) : Bool :=
  !r.transaction_failed && r.jobs.val.isEmpty

/-- M1–M3 journal transition of event `idx` on the journal `s` from which the caller's dropped
inputs are already erased, implementing every M1–M3 row of the table. Produces a
`discrepancy` observation on missing IDs or incompatible frame effects. -/
noncomputable def advanceAt (s : Journal) (idx : Nat) (ev : CallEvent) : Journal × List Obs :=
  match ev with
  | ⟨.newInput _, _, iid, post, _⟩ =>
    match post.inputs iid with
    | none => (s, [.discrepancy idx "newInput returned missing InputId in post-state"])
    | some inp =>
      let ij : InputJournal := {
        iid := iid
        H := .fresh iid
        Q := []
        frames := []
        failed := inp.transaction_failed
        arenas := captureArenas inp
        installedKeys := []
      }
      (s.setInput iid ij, [])
  | ⟨.mkStrName iid _ _, _, _, post, _⟩
  | ⟨.mkNumName iid _ _, _, _, post, _⟩
  | ⟨.level iid _, _, _, post, _⟩
  | ⟨.node iid _, _, _, post, _⟩
  | ⟨.inspect iid _, _, _, post, _⟩
  | ⟨.viewOp iid _, _, _, post, _⟩
  | ⟨.releaseCheckingMemory iid, _, _, post, _⟩
  | ⟨.takeRelease iid, _, _, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some inp =>
      (s.setInput iid { ij with
        failed := inp.transaction_failed
        arenas := captureArenas inp }, [])
    | _, _ => (s, [.discrepancy idx "builder, inspection, naming or memory call on missing InputId"])
  | ⟨.declare iid decl, pre, ret, post, obs⟩ =>
    match s.inputs iid, pre.inputs iid, post.inputs iid with
    | some ij, some preInp, some postInp =>
      let preArenas := captureArenas preInp
      let postArenas := captureArenas postInp
      let expected := submittedPrimaryNames decl
      let existing := lookupEntries ij expected
      let delta : RowDelta := {
        rows := obs.installedDelta,
        removed := obs.removedKeys,
        postArenas := postArenas
      }
      match ret with
      | .Ok () =>
        if existing.isEmpty then
          let sub : SubmittedBlock := {
            eventIdx := idx
            decl := decl
            preArenas := preArenas
            expectedNames := expected
            submittedSafe := declSubmittedSafe decl
          }
          let rec_ : SubmittedRecord := { epoch := iid, captured := sub, rows := delta }
          let pred := ij.H.appendSubmitted ij.Q
          let newKeys := freshRowEntries iid idx delta.rows
          let ij' : InputJournal := {
            ij with
            Q := ij.Q ++ [rec_]
            failed := postInp.transaction_failed
            arenas := postArenas
            installedKeys := ij.installedKeys ++ newKeys
          }
          (s.setInput iid ij', [.freshReceipt idx iid ij.H pred rec_])
        else
          let ij' : InputJournal := {
            ij with
            failed := postInp.transaction_failed
            arenas := postArenas
          }
          (s.setInput iid ij', [.duplicateReceipt idx iid ij.H ij.Q decl preArenas existing delta])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with
          failed := postInp.transaction_failed
          arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _, _ => (s, [.discrepancy idx "declare on missing InputId"])
  | ⟨.flush iid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      match ret with
      | .Ok () =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with
          H := H'
          Q := []
          failed := postInp.transaction_failed
          arenas := postArenas
          installedKeys := settleInstalledKeys ij.installedKeys
        }
        (s.setInput iid ij', [.settledState idx iid H' postArenas])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with
          failed := postInp.transaction_failed
          arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _ => (s, [.discrepancy idx "flush on missing InputId"])
  | ⟨.checkpoint iid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      match ret with
      | .Ok tid =>
        match post.tokenOwnerIds tid with
        | some oid =>
          let H' := ij.H.appendSubmitted ij.Q
          let settledKeys := settleInstalledKeys ij.installedKeys
          let fr : FrameState := {
            eventIdx := idx
            cut := H'
            tokenId := tid
            ownerId := oid
            capturedArenas := postArenas
            capturedEntries := settledKeys
          }
          let ij' : InputJournal := {
            ij with
            H := H'
            Q := []
            frames := fr :: ij.frames
            failed := postInp.transaction_failed
            arenas := postArenas
            installedKeys := settledKeys
          }
          (s.setInput iid ij', [.settledState idx iid H' postArenas])
        | none => (s, [.discrepancy idx "checkpoint returned Ok without recorded ownerId"])
      | .Err _ =>
        if drainedBool postInp then
          -- Opening flush succeeded before a later checkpoint error.
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with
            H := H'
            Q := []
            failed := postInp.transaction_failed
            arenas := postArenas
            installedKeys := settleInstalledKeys ij.installedKeys
          }
          (s.setInput iid ij', [.settledState idx iid H' postArenas])
        else
          let ij' : InputJournal := {
            ij with
            failed := postInp.transaction_failed
            arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _ => (s, [.discrepancy idx "checkpoint on missing InputId"])
  | ⟨.commitCheckpoint iid tid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      match ret with
      | .Ok () =>
        match ij.frames with
        | fr :: rest =>
          if fr.tokenId == tid then
            let H' := ij.H.appendSubmitted ij.Q
            let ij' : InputJournal := {
              ij with
              H := H'
              Q := []
              frames := rest
              failed := postInp.transaction_failed
              arenas := postArenas
              installedKeys := settleInstalledKeys ij.installedKeys
            }
            (s.setInput iid ij', [.settledState idx iid H' postArenas])
          else
            (s, [.discrepancy idx "commitCp Ok did not match top saved frame token"])
        | [] => (s, [.discrepancy idx "commitCp Ok with empty saved-frame stack"])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with
          failed := postInp.transaction_failed
          arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _ => (s, [.discrepancy idx "commitCp on missing InputId"])
  | ⟨.rollbackCheckpoint iid tid, _, ret, post, _⟩ =>
    match s.inputs iid, post.inputs iid with
    | some ij, some postInp =>
      let postArenas := captureArenas postInp
      match ret with
      | .Ok () =>
        match ij.frames with
        | fr :: rest =>
          if fr.tokenId == tid then
            let ij' : InputJournal := {
              ij with
              H := fr.cut
              Q := []
              frames := rest
              failed := postInp.transaction_failed
              arenas := postArenas
              installedKeys := fr.capturedEntries
            }
            (s.setInput iid ij', [.settledState idx iid fr.cut postArenas])
          else
            (s, [.discrepancy idx "rollbackCp Ok did not match top saved frame token"])
        | [] => (s, [.discrepancy idx "rollbackCp Ok with empty saved-frame stack"])
      | .Err _ =>
        let ij' : InputJournal := {
          ij with
          failed := postInp.transaction_failed
          arenas := postArenas
        }
        (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _ => (s, [.discrepancy idx "rollbackCp on missing InputId"])
  | ⟨.whnfUnder iid params e n, pre, ret, post, _⟩ =>
    match s.inputs iid, pre.inputs iid, post.inputs iid with
    | some ij, some preInp, some postInp =>
      let preArenas := captureArenas preInp
      let postArenas := captureArenas postInp
      match ret with
      | .Ok res =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with
          H := H'
          Q := []
          failed := postInp.transaction_failed
          arenas := postArenas
          installedKeys := settleInstalledKeys ij.installedKeys
        }
        (s.setInput iid ij',
          [.settledState idx iid H' postArenas,
           .queryObs idx iid H' .whnf params e none n (.expr res) preArenas postArenas])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with
            H := H'
            Q := []
            failed := postInp.transaction_failed
            arenas := postArenas
            installedKeys := settleInstalledKeys ij.installedKeys
          }
          (s.setInput iid ij', [.settledState idx iid H' postArenas])
        else
          let ij' : InputJournal := {
            ij with
            failed := postInp.transaction_failed
            arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _, _ => (s, [.discrepancy idx "whnfUnder on missing InputId"])
  | ⟨.inferUnder iid params e n, pre, ret, post, _⟩ =>
    match s.inputs iid, pre.inputs iid, post.inputs iid with
    | some ij, some preInp, some postInp =>
      let preArenas := captureArenas preInp
      let postArenas := captureArenas postInp
      match ret with
      | .Ok res =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with
          H := H'
          Q := []
          failed := postInp.transaction_failed
          arenas := postArenas
          installedKeys := settleInstalledKeys ij.installedKeys
        }
        (s.setInput iid ij',
          [.settledState idx iid H' postArenas,
           .queryObs idx iid H' .infer params e none n (.expr res) preArenas postArenas])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with
            H := H'
            Q := []
            failed := postInp.transaction_failed
            arenas := postArenas
            installedKeys := settleInstalledKeys ij.installedKeys
          }
          (s.setInput iid ij', [.settledState idx iid H' postArenas])
        else
          let ij' : InputJournal := {
            ij with
            failed := postInp.transaction_failed
            arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _, _ => (s, [.discrepancy idx "inferUnder on missing InputId"])
  | ⟨.defEqUnder iid params a b n, pre, ret, post, _⟩ =>
    match s.inputs iid, pre.inputs iid, post.inputs iid with
    | some ij, some preInp, some postInp =>
      let preArenas := captureArenas preInp
      let postArenas := captureArenas postInp
      match ret with
      | .Ok flag =>
        let H' := ij.H.appendSubmitted ij.Q
        let ij' : InputJournal := {
          ij with
          H := H'
          Q := []
          failed := postInp.transaction_failed
          arenas := postArenas
          installedKeys := settleInstalledKeys ij.installedKeys
        }
        (s.setInput iid ij',
          [.settledState idx iid H' postArenas,
           .queryObs idx iid H' .defEq params a (some b) n (.flag flag) preArenas postArenas])
      | .Err _ =>
        if drainedBool postInp then
          let H' := ij.H.appendSubmitted ij.Q
          let ij' : InputJournal := {
            ij with
            H := H'
            Q := []
            failed := postInp.transaction_failed
            arenas := postArenas
            installedKeys := settleInstalledKeys ij.installedKeys
          }
          (s.setInput iid ij', [.settledState idx iid H' postArenas])
        else
          let ij' : InputJournal := {
            ij with
            failed := postInp.transaction_failed
            arenas := postArenas
          }
          (s.setInput iid ij', [.retainedPrefix idx iid ij.H postArenas])
    | _, _, _ => (s, [.discrepancy idx "defEqUnder on missing InputId"])

/-- Total M1–M3 journal transition `advance(s, e)`: erase
the inputs the caller dropped before the call, then apply `advanceAt` at event `s.nextEvent`. -/
noncomputable def advance (s0 : Journal) (ev : CallEvent) : Journal × List Obs :=
  advanceAt { eraseDropped s0 ev.hostObs.droppedInputs with nextEvent := s0.nextEvent + 1 }
    s0.nextEvent ev

/-- Left-to-right history fold `scan`:
`scan [] = (Journal.empty, [])` and
`scan (p ++ [e]) = (s', os ++ [boundary idx e] ++ extra ++ current idx s')`,
where `idx = s.nextEvent = p.length`. -/
noncomputable def scanAux (s : Journal) (os : List Obs) : RustPrefix → Journal × List Obs
  | [] => (s, os)
  | ev :: rest =>
    let idx := s.nextEvent
    let (s', extra) := advance s ev
    scanAux s' (os ++ [.boundary idx ev] ++ extra ++ current idx s') rest

noncomputable def scan (p : RustPrefix) : Journal × List Obs :=
  scanAux Journal.empty [] p

/-- Final journal state of prefix `p`. -/
noncomputable def journal (p : RustPrefix) : Journal := (scan p).1

/-- Full list of compulsory observations emitted across prefix `p` (earlier observations survive
later drops and rollbacks). -/
noncomputable def observations (p : RustPrefix) : List Obs := (scan p).2

end Leap.EndStatement
