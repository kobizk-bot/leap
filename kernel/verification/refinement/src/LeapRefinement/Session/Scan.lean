module

public import LeapRefinement.EndStatement.Statement

/-!
# The history fold on a growing prefix

`scan` folds a prefix from the left. These lemmas give its value on `p ++ [ev]` in terms of its
value on `p`, so that a proof by induction on `ExecPinned` sees each step's observations as
`observations p ++ stepObs p ev`. Every observation is anchored at its own event index, so
`PhysicalAt` survives extending the prefix.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

theorem Journal.setInput_nextEvent (s : Journal) (iid : Leap.Statement.InputId) (ij : InputJournal) :
    (s.setInput iid ij).nextEvent = s.nextEvent := rfl

theorem advanceAt_nextEvent (s : Journal) (idx : Nat) (ev : CallEvent) :
    (advanceAt s idx ev).1.nextEvent = s.nextEvent := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c <;> simp only [advanceAt] <;> (repeat' split) <;> rfl

/-- Every call advances the event counter by one. -/
theorem advance_nextEvent (s : Journal) (ev : CallEvent) :
    (advance s ev).1.nextEvent = s.nextEvent + 1 :=
  advanceAt_nextEvent _ _ _

theorem scanAux_append (s : Journal) (os : List Obs) (p : RustPrefix) (ev : CallEvent) :
    scanAux s os (p ++ [ev]) =
      ((advance (scanAux s os p).1 ev).1,
        (scanAux s os p).2 ++ [.boundary (scanAux s os p).1.nextEvent ev] ++
          (advance (scanAux s os p).1 ev).2 ++
          current (scanAux s os p).1.nextEvent (advance (scanAux s os p).1 ev).1) := by
  induction p generalizing s os with
  | nil =>
    simp only [List.nil_append, scanAux]
  | cons e rest ih =>
    simp only [List.cons_append, scanAux]
    cases advance s e
    exact ih _ _

theorem scanAux_nextEvent (s : Journal) (os : List Obs) (p : RustPrefix) :
    (scanAux s os p).1.nextEvent = s.nextEvent + p.length := by
  induction p using List.reverseRecOn generalizing s os with
  | nil => rfl
  | append_singleton p ev ih =>
    rw [scanAux_append, advance_nextEvent, ih, List.length_append, List.length_singleton]
    omega

/-- The journal's event counter is the prefix length. -/
theorem journal_nextEvent (p : RustPrefix) : (journal p).nextEvent = p.length := by
  simp [journal, scan, scanAux_nextEvent, Journal.empty]

theorem journal_nil : journal [] = Journal.empty := rfl

theorem observations_nil : observations [] = [] := rfl

/-- The observations a call adds to a prefix: its boundary record, the call's own observations,
and the current-state observations of every live input after it. -/
noncomputable def stepObs (p : RustPrefix) (ev : CallEvent) : List Obs :=
  [.boundary p.length ev] ++ (advance (journal p) ev).2 ++
    current p.length (advance (journal p) ev).1

theorem journal_snoc (p : RustPrefix) (ev : CallEvent) :
    journal (p ++ [ev]) = (advance (journal p) ev).1 := by
  simp only [journal, scan, scanAux_append]

theorem observations_snoc (p : RustPrefix) (ev : CallEvent) :
    observations (p ++ [ev]) = observations p ++ stepObs p ev := by
  have h := journal_nextEvent p
  simp only [journal, scan] at h
  simp only [observations, scan, scanAux_append, stepObs, journal, h, List.append_assoc]

theorem endState_snoc (p : RustPrefix) (ev : CallEvent) : endState (p ++ [ev]) = ev.post := by
  simp [endState]

/-! ### `PhysicalAt` is anchored at its own event -/

theorem getElem?_snoc_of_some {p : RustPrefix} {q : RustPrefix} {i : Nat} {e : CallEvent}
    (h : p[i]? = some e) : (p ++ q)[i]? = some e := by
  have hi : i < p.length := by
    rcases Nat.lt_or_ge i p.length with hi | hi
    · exact hi
    · simp [List.getElem?_eq_none hi] at h
  rw [List.getElem?_append_left hi, h]

/-- An observation that holds on a prefix holds on every extension of it. -/
theorem PhysicalAt.append {p : RustPrefix} (q : RustPrefix) {o : Obs} (h : PhysicalAt p o) :
    PhysicalAt (p ++ q) o := by
  cases o with
  | discrepancy => exact h
  | boundary idx ev =>
    exact ⟨getElem?_snoc_of_some h.1, h.2⟩
  | currentState idx iid H Q failed arenas keys =>
    obtain ⟨ev, inp, h1, h2⟩ := h
    exact ⟨ev, inp, getElem?_snoc_of_some h1, h2⟩
  | savedFrame idx iid fr =>
    obtain ⟨ev, inp, sEv, sInp, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨ev, inp, sEv, sInp, getElem?_snoc_of_some h1, h2, h3, h4, getElem?_snoc_of_some h5, h6⟩
  | settledState idx iid H arenas =>
    obtain ⟨ev, inp, h1, h2⟩ := h
    exact ⟨ev, inp, getElem?_snoc_of_some h1, h2⟩
  | retainedPrefix idx iid H arenas =>
    obtain ⟨ev, inp, h1, h2⟩ := h
    exact ⟨ev, inp, getElem?_snoc_of_some h1, h2⟩
  | freshReceipt idx iid base pred sub =>
    obtain ⟨ev, pInp, inp, h1, h2⟩ := h
    exact ⟨ev, pInp, inp, getElem?_snoc_of_some h1, h2⟩
  | duplicateReceipt idx iid H Q d pa ex delta =>
    obtain ⟨ev, pInp, inp, h1, h2⟩ := h
    exact ⟨ev, pInp, inp, getElem?_snoc_of_some h1, h2⟩
  | queryObs idx iid H kind params a1 a2 n res pa qa =>
    obtain ⟨ev, pInp, inp, h1, h2⟩ := h
    exact ⟨ev, pInp, inp, getElem?_snoc_of_some h1, h2⟩

end Leap.EndStatement
