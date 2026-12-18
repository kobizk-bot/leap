module

public import LeapRefinement.Session.Fresh

/-!
# How a call moves the journal's cuts

Every call leaves each journal entry with its settled cut and frames, settles its queue (only on
a call whose opening flush succeeded), rolls it back to one of its frames, or creates a fresh
input; and each observation it adds is anchored at a cut of one of those kinds. This is a fact
about the journal alone.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-- The input a call operates on, if any. -/
def _root_.Leap.Statement.Call.input? : Leap.Statement.Call → Option Leap.Statement.InputId
  | .newInput _ => none
  | .mkStrName i _ _ | .mkNumName i _ _ | .level i _ | .node i _ | .declare i _ | .flush i
  | .checkpoint i | .commitCheckpoint i _ | .rollbackCheckpoint i _ | .whnfUnder i _ _ _ | .inferUnder i _ _ _
  | .defEqUnder i _ _ _ _ | .inspect i _ | .viewOp i _ | .releaseCheckingMemory i | .takeRelease i => some i

/-- The call's opening flush settled its input's queue: a successful flush, checkpoint, commit
or query, or a refused checkpoint or query that left its input drained. -/
def OpeningSettled : CallEvent → Prop
  | ⟨.flush _, _, .Ok (), _, _⟩ => True
  | ⟨.checkpoint _, _, .Ok _, _, _⟩ => True
  | ⟨.checkpoint i, _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp ∧ drained inp
  | ⟨.commitCheckpoint _ _, _, .Ok (), _, _⟩ => True
  | ⟨.whnfUnder _ _ _ _, _, .Ok _, _, _⟩ => True
  | ⟨.whnfUnder i _ _ _, _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp ∧ drained inp
  | ⟨.inferUnder _ _ _ _, _, .Ok _, _, _⟩ => True
  | ⟨.inferUnder i _ _ _, _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp ∧ drained inp
  | ⟨.defEqUnder _ _ _ _ _, _, .Ok _, _, _⟩ => True
  | ⟨.defEqUnder i _ _ _ _, _, .Err _, post, _⟩ => ∃ inp, post.inputs i = some inp ∧ drained inp
  | _ => False

/-- The call settled input `iid`'s queue in its opening flush. -/
def SettlesQueue (iid : Leap.Statement.InputId) (ev : CallEvent) : Prop :=
  ev.call.input? = some iid ∧ OpeningSettled ev

/-- How one entry's cuts move in a call. -/
def EntryMove (ev : CallEvent) (iid : Leap.Statement.InputId) (ij ij' : InputJournal) : Prop :=
  (ij'.H = ij.H ∧ ij'.frames = ij.frames) ∨
  (SettlesQueue iid ev ∧ ij'.H = ij.H.appendSubmitted ij.Q ∧
    ∀ fr ∈ ij'.frames, fr ∈ ij.frames ∨ fr.cut = ij'.H) ∨
  (∃ fr ∈ ij.frames, ij'.H = fr.cut ∧ ∀ f ∈ ij'.frames, f ∈ ij.frames)

/-- How every entry's cuts move in a call. -/
def EntriesMove (s : Journal) (ev : CallEvent) (s' : Journal) : Prop :=
  ∀ iid' ij', s'.inputs iid' = some ij' →
    (∃ ij, s.inputs iid' = some ij ∧ EntryMove ev iid' ij ij') ∨
      (ij'.H = .fresh iid' ∧ ij'.frames = [])

/-- The cut an observation a call adds is anchored at. -/
def ObsMove (s : Journal) (idx : Nat) (ev : CallEvent) (o : Obs) : Prop :=
  (∃ r, o = .discrepancy idx r) ∨
  ∃ iid ij, s.inputs iid = some ij ∧
    ((∃ pred sub, o = .freshReceipt idx iid ij.H pred sub) ∨
     (∃ Q d a ex δ, o = .duplicateReceipt idx iid ij.H Q d a ex δ) ∨
     (∃ a, o = .retainedPrefix idx iid ij.H a) ∨
     (∃ a, SettlesQueue iid ev ∧ o = .settledState idx iid (ij.H.appendSubmitted ij.Q) a) ∨
     (∃ fr ∈ ij.frames, ∃ a, o = .settledState idx iid fr.cut a) ∨
     (∃ k ps a1 a2 n res pa qa, SettlesQueue iid ev ∧
        o = .queryObs idx iid (ij.H.appendSubmitted ij.Q) k ps a1 a2 n res pa qa))

/-- The shape of one call's journal transition. -/
def ShapeAt (s : Journal) (idx : Nat) (ev : CallEvent) : Prop :=
  EntriesMove s ev (advanceAt s idx ev).1 ∧ ∀ o ∈ (advanceAt s idx ev).2, ObsMove s idx ev o

theorem entriesMove_self (s : Journal) (ev : CallEvent) : EntriesMove s ev s :=
  fun _ ij' h => .inl ⟨ij', h, .inl ⟨rfl, rfl⟩⟩

theorem entriesMove_setInput {s : Journal} {ev : CallEvent} {iid : Leap.Statement.InputId} {ij X : InputJournal}
    (hs : s.inputs iid = some ij) (hm : EntryMove ev iid ij X) :
    EntriesMove s ev (s.setInput iid X) := by
  intro iid' ij' h
  simp only [Journal.setInput] at h
  split at h
  · rename_i he
    subst he
    simp only [Option.some.injEq] at h
    subst h
    exact .inl ⟨ij, hs, hm⟩
  · exact .inl ⟨ij', h, .inl ⟨rfl, rfl⟩⟩

theorem entriesMove_fresh {s : Journal} {ev : CallEvent} {iid : Leap.Statement.InputId} {X : InputJournal}
    (hX : X.H = .fresh iid) (hF : X.frames = []) : EntriesMove s ev (s.setInput iid X) := by
  intro iid' ij' h
  simp only [Journal.setInput] at h
  split at h
  · rename_i he
    subst he
    simp only [Option.some.injEq] at h
    subst h
    exact .inr ⟨hX, hF⟩
  · exact .inl ⟨ij', h, .inl ⟨rfl, rfl⟩⟩

/-- The settled observation of a settling call. -/
theorem obsMove_settled {s : Journal} {idx : Nat} {ev : CallEvent} {iid : Leap.Statement.InputId}
    {ij : InputJournal} {a : CapturedArenas} (hs : s.inputs iid = some ij)
    (hq : SettlesQueue iid ev) :
    ObsMove s idx ev (.settledState idx iid (ij.H.appendSubmitted ij.Q) a) :=
  .inr ⟨iid, ij, hs, .inr (.inr (.inr (.inl ⟨a, hq, rfl⟩)))⟩

theorem obsMove_retained {s : Journal} {idx : Nat} {ev : CallEvent} {iid : Leap.Statement.InputId}
    {ij : InputJournal} {a : CapturedArenas} (hs : s.inputs iid = some ij) :
    ObsMove s idx ev (.retainedPrefix idx iid ij.H a) :=
  .inr ⟨iid, ij, hs, .inr (.inr (.inl ⟨a, rfl⟩))⟩

end Leap.EndStatement
