module

public import LeapRefinement.Session.Obligations

/-!
# Generic step lemmas for the physical session invariant

The journal transition of an event starts from the prefix's journal with the caller's dropped
inputs erased (`erasedJournal`). These lemmas carry the invariant across the caller's drops, across
an update of one input, and give the physical observations shared by several calls.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-- The journal a call's transition starts from: the prefix's journal with the inputs the caller
dropped before the call erased, and the event counter advanced. -/
def erasedJournal (s0 : Journal) (dropped : List Leap.Statement.InputId) : Journal :=
  { eraseDropped s0 dropped with nextEvent := s0.nextEvent + 1 }

theorem advance_eq (s0 : Journal) (ev : CallEvent) :
    advance s0 ev = advanceAt (erasedJournal s0 ev.hostObs.droppedInputs) s0.nextEvent ev := rfl

theorem erasedJournal_inputs (s0 : Journal) (dropped : List Leap.Statement.InputId) (iid : Leap.Statement.InputId) :
    (erasedJournal s0 dropped).inputs iid = if iid ∈ dropped then none else s0.inputs iid := rfl

/-- What a step owes: the invariant after it, its boundary record and its own observations. -/
def StepPhys (p : RustPrefix) (ev : CallEvent) : Prop :=
  SessionInv (p ++ [ev]) ∧ PhysicalAt (p ++ [ev]) (.boundary p.length ev) ∧
    ∀ o ∈ (advance (journal p) ev).2, PhysicalAt (p ++ [ev]) o

/-- The invariant survives the caller's drops before a call. -/
theorem SessionInv.frame {p : RustPrefix} {c : Leap.Statement.Call} {obs : HostObs c} {pre : Leap.Statement.HostState}
    (hI : SessionInv p) (hF : HostFrameBetween (endState p) obs pre) :
    HostInv pre ∧ Coupled p pre (erasedJournal (journal p) obs.droppedInputs) := by
  obtain ⟨hin, hnext, htok, hnt, hown, htown, _⟩ := hF
  obtain ⟨⟨hTN, hIF, hDO⟩, ⟨hlive, hinp⟩⟩ := hI
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t o h
    rw [htown] at h
    split at h
    · simp at h
    · exact hTN t o h
  · intro iid h
    rw [hin]
    split
    · rfl
    · exact hIF iid (hnext ▸ h)
  · intro iid h
    rw [hown]
    rw [hin] at h
    split
    · rfl
    · rename_i hd
      rw [ite_eq_right hd] at h
      exact hDO iid h
  · intro iid
    rw [erasedJournal_inputs, hin]
    split
    · rfl
    · exact hlive iid
  · intro iid ij inp hij hinp'
    rw [erasedJournal_inputs] at hij
    rw [hin] at hinp'
    split at hij
    · simp at hij
    · rename_i hd
      rw [ite_eq_right hd] at hinp'
      rw [hown, ite_eq_right hd]
      exact hinp iid ij inp hij hinp'

/-- Updating one live input preserves the host invariant. -/
theorem HostInv.update {pre post : Leap.Statement.HostState} {iid : Leap.Statement.InputId} {inp' : Kernel.parse.Input}
    (h : HostInv pre) (hlive : pre.inputs iid ≠ none)
    (hin : ∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j)
    (hnext : post.nextInputId = pre.nextInputId)
    (htown : ∀ t o, post.tokenOwnerIds t = some o → pre.tokenOwnerIds t = some o ∨ t = (o, 0))
    (hown : ∀ j, j ≠ iid → post.activeOwnerIds j = pre.activeOwnerIds j) : HostInv post := by
  refine ⟨?_, ?_, ?_⟩
  · intro t o ht
    rcases htown t o ht with h' | h'
    · exact h.tokensNamed t o h'
    · exact h'
  · intro j hj
    rw [hin]
    split
    · rename_i hji
      subst hji
      exact absurd (h.inputsFresh _ (hnext ▸ hj)) hlive
    · exact h.inputsFresh j (hnext ▸ hj)
  · intro j hj
    rw [hin] at hj
    split at hj
    · simp at hj
    · rename_i hji
      rw [hown j hji]
      exact h.deadOwners j hj

theorem HostInv.frameUpdate {pre post : Leap.Statement.HostState} {iid : Leap.Statement.InputId} {inp' : Kernel.parse.Input}
    (h : HostInv pre) (hlive : pre.inputs iid ≠ none) (hU : FrameUpdateInput pre post iid inp') :
    HostInv post := by
  obtain ⟨hin, hnext, _, _, hown, htown, _⟩ := hU
  exact h.update hlive hin hnext (fun t o ht => .inl (htown ▸ ht)) (fun j _ => by rw [hown])

/-- Updating one input's journal entry and value preserves the coupling. -/
theorem Coupled.update {p q : RustPrefix} {pre post : Leap.Statement.HostState} {s : Journal} {iid : Leap.Statement.InputId}
    {ij' : InputJournal} {inp' : Kernel.parse.Input} (hC : Coupled p pre s)
    (hin : ∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j)
    (hown : ∀ j, j ≠ iid → post.activeOwnerIds j = pre.activeOwnerIds j)
    (hij : ij'.iid = iid) (hc : InputCoupled (p ++ q) (post.activeOwnerIds iid) ij' inp') :
    Coupled (p ++ q) post (s.setInput iid ij') := by
  refine ⟨?_, ?_⟩
  · intro j
    simp only [Journal.setInput]
    rw [hin]
    split
    · rfl
    · exact hC.live j
  · intro j ij inp hj hinp
    simp only [Journal.setInput] at hj
    rw [hin] at hinp
    split at hj
    · rename_i hji
      subst hji
      simp only [ite_true, Option.some.injEq] at hj hinp
      subst hj hinp
      exact ⟨hij, hc⟩
    · rename_i hji
      rw [ite_eq_right hji] at hinp
      obtain ⟨h1, h2⟩ := hC.input j ij inp hj hinp
      exact ⟨h1, by rw [hown j hji]; exact h2.append q⟩

theorem Coupled.frameUpdate {p q : RustPrefix} {pre post : Leap.Statement.HostState} {s : Journal}
    {iid : Leap.Statement.InputId} {ij' : InputJournal} {inp' : Kernel.parse.Input} (hC : Coupled p pre s)
    (hU : FrameUpdateInput pre post iid inp') (hij : ij'.iid = iid)
    (hc : InputCoupled (p ++ q) (pre.activeOwnerIds iid) ij' inp') :
    Coupled (p ++ q) post (s.setInput iid ij') := by
  obtain ⟨hin, _, _, _, hown, _, _⟩ := hU
  exact hC.update hin (fun j _ => by rw [hown]) hij (by rw [hown]; exact hc)

/-- A live input of a coupled journal has a journal entry, coupled to it. -/
theorem Coupled.entry {p : RustPrefix} {st : Leap.Statement.HostState} {s : Journal} {iid : Leap.Statement.InputId}
    {inp : Kernel.parse.Input} (hC : Coupled p st s) (h : st.inputs iid = some inp) :
    ∃ ij, s.inputs iid = some ij ∧ ij.iid = iid ∧ InputCoupled p (st.activeOwnerIds iid) ij inp := by
  have hl := hC.live iid
  rw [h] at hl
  obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.mp (by simpa using hl)
  exact ⟨ij, hij, hC.input iid ij inp hij h⟩

/-! ### Journal entry updates -/

/-- A call that settled the queue: `Q` moves into `H`. -/
theorem InputCoupled.settle {p : RustPrefix} (q : RustPrefix) {owners : List Nat}
    {ij : InputJournal} {inp inp' : Kernel.parse.Input} (h : InputCoupled p owners ij inp)
    (hs : SettledPost inp inp') :
    InputCoupled (p ++ q) owners
      { ij with
        H := ij.H.appendSubmitted ij.Q
        Q := []
        failed := inp'.transaction_failed
        arenas := captureArenas inp'
        installedKeys := settleInstalledKeys ij.installedKeys } inp' where
  failed := rfl
  arenas := rfl
  keys := by
    change settleInstalledKeys ij.installedKeys =
      cutInstalledEntries (ij.H.appendSubmitted ij.Q) ++ pendingEntries []
    rw [h.keys, settle_keys]
    simp [pendingEntries]
  catalogue := by
    simp only [hs.2.1.not_failed, Bool.false_eq_true, ite_false]
    exact ((h.catalogueEq hs.1).settle).mapSame hs.2.2
  owners := h.owners
  frames := fun fr hfr => (h.frames fr hfr).append q

/-- A call that left its input poisoned: the settled cut and queue stay. -/
theorem InputCoupled.poison {p : RustPrefix} (q : RustPrefix) {owners : List Nat}
    {ij : InputJournal} {inp inp' : Kernel.parse.Input} (h : InputCoupled p owners ij inp)
    (hp : PoisonedPost inp inp') :
    InputCoupled (p ++ q) owners
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' where
  failed := rfl
  arenas := rfl
  keys := h.keys
  catalogue := by
    simp only [hp.1, ite_true]
    exact h.settledSub.mapKeeps hp.2
  owners := h.owners
  frames := fun fr hfr => (h.frames fr hfr).append q

/-- A call that kept the declaration map and the poison bit. -/
theorem InputCoupled.keep {p : RustPrefix} (q : RustPrefix) {owners : List Nat}
    {ij : InputJournal} {inp inp' : Kernel.parse.Input} (h : InputCoupled p owners ij inp)
    (hf : inp'.transaction_failed = inp.transaction_failed) (hs : MapSame inp inp') :
    InputCoupled (p ++ q) owners
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' where
  failed := rfl
  arenas := rfl
  keys := h.keys
  catalogue := by
    have hc := h.catalogue
    rw [h.failed] at hc
    change if inp'.transaction_failed = true then _ else _
    rw [hf]
    by_cases hb : inp.transaction_failed = true
    · rw [ite_eq_left hb] at hc ⊢
      exact hc.mapKeeps hs.keeps
    · rw [ite_eq_right hb] at hc ⊢
      exact hc.mapSame hs
  owners := h.owners
  frames := fun fr hfr => (h.frames fr hfr).append q

/-! ### Shared observations -/

theorem snoc_getElem_length (p : RustPrefix) (ev : CallEvent) : (p ++ [ev])[p.length]? = some ev := by
  simp

theorem physicalAt_settled {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId} {H : HistoryCut}
    {inp' : Kernel.parse.Input} (hpost : ev.post.inputs iid = some inp') (hd : drained inp')
    (hc : PhysicalCatalogueEq inp' (cutInstalledEntries H)) :
    PhysicalAt (p ++ [ev]) (.settledState p.length iid H (captureArenas inp')) :=
  ⟨ev, inp', snoc_getElem_length p ev, hpost, hd, rfl, hc⟩

theorem physicalAt_retained {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId} {H : HistoryCut}
    {inp' : Kernel.parse.Input} (hpost : ev.post.inputs iid = some inp')
    (hc : PhysicalCatalogueSub inp' (cutInstalledEntries H)) :
    PhysicalAt (p ++ [ev]) (.retainedPrefix p.length iid H (captureArenas inp')) :=
  ⟨ev, inp', snoc_getElem_length p ev, hpost, rfl, hc⟩

/-- After a call whose opening flush succeeded, the catalogue is the settled cut's. -/
theorem InputCoupled.settledCat {p : RustPrefix} {owners : List Nat} {ij : InputJournal}
    {inp inp' : Kernel.parse.Input} (h : InputCoupled p owners ij inp) (hs : SettledPost inp inp') :
    PhysicalCatalogueEq inp' (cutInstalledEntries (ij.H.appendSubmitted ij.Q)) := by
  rw [← settle_keys, ← h.keys]
  exact ((h.catalogueEq hs.1).settle).mapSame hs.2.2

/-- The settled observation of a call whose opening flush succeeded. -/
theorem InputCoupled.settledAt {p : RustPrefix} {owners : List Nat} {ij : InputJournal}
    {inp inp' : Kernel.parse.Input} {ev : CallEvent} {iid : Leap.Statement.InputId}
    (h : InputCoupled p owners ij inp) (hs : SettledPost inp inp')
    (hpost : ev.post.inputs iid = some inp') :
    PhysicalAt (p ++ [ev])
      (.settledState p.length iid (ij.H.appendSubmitted ij.Q) (captureArenas inp')) :=
  physicalAt_settled hpost hs.2.1 (h.settledCat hs)

theorem physicalAt_query {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId} {H : HistoryCut}
    {inp inp' : Kernel.parse.Input} {kind : QueryKind} {params : List U32} {a1 : U32}
    {a2 : Option U32} {n : Usize} {res : QueryResultVal}
    (hpre : ev.pre.inputs iid = some inp) (hpost : ev.post.inputs iid = some inp')
    (hd : drained inp') (hcat : PhysicalCatalogueEq inp' (cutInstalledEntries H))
    (hk : ArenasKeep inp inp') :
    PhysicalAt (p ++ [ev])
      (.queryObs p.length iid H kind params a1 a2 n res (captureArenas inp) (captureArenas inp')) :=
  ⟨ev, inp, inp', snoc_getElem_length p ev, hpre, hpost, hd, hcat, rfl, rfl, hk.1, hk.2.1, hk.2.2⟩

/-- The retained observation of a call that poisoned its input. -/
theorem InputCoupled.retainedAt {p : RustPrefix} {owners : List Nat} {ij : InputJournal}
    {inp inp' : Kernel.parse.Input} {ev : CallEvent} {iid : Leap.Statement.InputId}
    (h : InputCoupled p owners ij inp) (hk : MapKeeps inp inp')
    (hpost : ev.post.inputs iid = some inp') :
    PhysicalAt (p ++ [ev]) (.retainedPrefix p.length iid ij.H (captureArenas inp')) :=
  physicalAt_retained hpost (h.settledSub.mapKeeps hk)

end Leap.EndStatement
