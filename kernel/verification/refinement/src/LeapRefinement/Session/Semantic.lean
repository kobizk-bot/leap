module

public import LeapRefinement.Session.SemanticObligations

/-!
# T2: one growing diagram realizes every observation of a reachable prefix

The session keeps a single diagram, coupled to the session by the producer's coupling `C`. It
starts with the private seed at every fresh cut. A call whose opening flush settles an input's
queue opens the producer's cursor `M`, extends the diagram along the queue one submission at a
time and closes the cursor; every other call keeps the diagram and steps the coupling. Every world,
once added, stays, so every earlier observation stays exact. Any selection of observations is
realized by this diagram.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value

namespace Leap.EndStatement

/-- The semantic session invariant: the diagram realizes every cut it has, every observation so
far, every live settled cut and frame, and every fresh cut, and the producer's coupling holds. -/
structure SemInv (fullInd : Bool) (C : RustPrefix → Diagram → Prop) (p : RustPrefix) (D : Diagram) :
    Prop where
  cutOK : ∀ h (hh : D.inDom h), CutOKCore fullInd D h hh
  obs : ∀ o ∈ observations p, ExactIn fullInd D o
  live : ∀ iid ij, (journal p).inputs iid = some ij → D.inDom ij.H ∧ ∀ fr ∈ ij.frames, D.inDom fr.cut
  fresh : ∀ i, D.inDom (.fresh i)
  couple : C p D

theorem SemInv.nil (fullInd : Bool) {C : RustPrefix → Diagram → Prop}
    (hC : C ([] : RustPrefix) seedDiagram) : SemInv fullInd C ([] : RustPrefix) seedDiagram where
  cutOK h hh := by
    obtain ⟨i, rfl⟩ := hh
    exact cutOK_fresh fullInd _ i _ rfl
  obs o ho := by simp [observations_nil] at ho
  live iid ij h := by simp [journal_nil, Journal.empty] at h
  fresh i := ⟨i, rfl⟩
  couple := hC

theorem appendSubmitted_snoc (h : HistoryCut) (pre : List SubmittedRecord) (q : SubmittedRecord) :
    h.appendSubmitted (pre ++ [q]) = .snoc (h.appendSubmitted pre) q := by
  simp [HistoryCut.appendSubmitted, List.foldl_append]

section
variable {fullInd : Bool} {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} {C : RustPrefix → Diagram → Prop}
  {M : RustPrefix → CallEvent → Leap.Statement.InputId → List SubmittedRecord → Diagram → Prop}

theorem live_mono {p : RustPrefix} {D D' : Diagram}
    (h : ∀ iid ij, (journal p).inputs iid = some ij → D.inDom ij.H ∧ ∀ fr ∈ ij.frames, D.inDom fr.cut)
    (hle : D.Le D') :
    ∀ iid ij, (journal p).inputs iid = some ij → D'.inDom ij.H ∧ ∀ fr ∈ ij.frames, D'.inDom fr.cut :=
  fun iid ij hj => ⟨(hle _ (h iid ij hj).1).1, fun fr hfr => (hle _ ((h iid ij hj).2 fr hfr)).1⟩

/-- Settling a queue extends the diagram along it, one submission at a time, carrying the cursor. -/
theorem settle_chain (obl : SemanticObligations fullInd b A C M)
    {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId} {ij : InputJournal}
    (hR : Reachable b A (p ++ [ev])) (hF : StepFacts p ev) (hj : (journal p).inputs iid = some ij)
    (hq : SettlesQueue iid ev) :
    ∀ (pre : List SubmittedRecord), (∃ rest, ij.Q = pre ++ rest) → ∀ D : Diagram,
      DiagramOK fullInd p D → M p ev iid List.nil D →
      ∃ D', D.Le D' ∧ DiagramOK fullInd p D' ∧
        D'.inDom (ij.H.appendSubmitted pre) ∧ M p ev iid pre D' := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ D hD hM; exact ⟨D, .refl D, hD, (hD.2 iid ij hj).1, hM⟩
  | append_singleton pre q ih =>
    rintro ⟨rest, hrest⟩ D hD hM
    obtain ⟨D₁, hle₁, hD₁, hin₁, hM₁⟩ := ih ⟨q :: rest, by simp [hrest]⟩ D hD hM
    obtain ⟨W, hW, hMW⟩ := obl.settle (recordKind q) p ev iid ij pre rest q D₁ hin₁ hR hF hD₁ hj
      (by simp [hrest]) hq rfl hM₁
    let h' : HistoryCut := .snoc (ij.H.appendSubmitted pre) q
    have hle' := D₁.extend_le h' W hin₁
    rw [appendSubmitted_snoc]
    refine ⟨D₁.extend h' W hin₁, hle₁.trans hle', ⟨?_, live_mono hD₁.2 hle'⟩,
      D₁.extend_self h' W hin₁, hMW⟩
    intro h hh
    by_cases hold : D₁.inDom h
    · exact (hD₁.1 h hold).mono hle'
    · rcases hh with hh | rfl
      · exact absurd hh hold
      · exact hW

theorem SettlesQueue.unique {a a' : Leap.Statement.InputId} {ev : CallEvent} (ha : SettlesQueue a ev)
    (hb : SettlesQueue a' ev) : a = a' :=
  Option.some.inj (ha.1.symm.trans hb.1)

theorem erased_some {s0 : Journal} {dropped : List Leap.Statement.InputId} {iid : Leap.Statement.InputId} {ij : InputJournal}
    (h : (erasedJournal s0 dropped).inputs iid = some ij) : s0.inputs iid = some ij := by
  rw [erasedJournal_inputs] at h
  split at h
  · simp at h
  · exact h

/-- One call grows the diagram and steps the coupling. -/
theorem couple_step (obl : SemanticObligations fullInd b A C M)
    {p : RustPrefix} {ev : CallEvent} {D : Diagram} (hR : Reachable b A (p ++ [ev]))
    (hI : SessionInv p) (hF : StepFacts p ev) (hS : SemInv fullInd C p D) :
    ∃ D₁ : Diagram, D.Le D₁ ∧ (∀ h (hh : D₁.inDom h), CutOKCore fullInd D₁ h hh) ∧
      (∀ iid ij, SettlesQueue iid ev → (journal p).inputs iid = some ij →
        D₁.inDom (ij.H.appendSubmitted ij.Q)) ∧ C (p ++ [ev]) D₁ := by
  have hOK : DiagramOK fullInd p D := ⟨hS.cutOK, hS.live⟩
  by_cases hx : ∃ iid ij, SettlesQueue iid ev ∧ (journal p).inputs iid = some ij
  · obtain ⟨iid, ij, hq, hj⟩ := hx
    have hM := obl.openSettle p ev iid ij D hR hF hOK hj hq hS.couple
    obtain ⟨D₁, hle, hD₁, hin, hM₁⟩ := settle_chain obl hR hF hj hq ij.Q ⟨[], by simp⟩ D hOK hM
    refine ⟨D₁, hle, hD₁.1, fun iid' ij' hq' hj' => ?_,
      obl.closeSettle p ev iid ij D₁ hR hF hD₁ hj hq hM₁⟩
    obtain rfl := SettlesQueue.unique hq hq'
    rw [hj] at hj'
    cases hj'
    exact hin
  · refine ⟨D, .refl D, hS.cutOK, fun iid ij hq hj => absurd ⟨iid, ij, hq, hj⟩ hx, ?_⟩
    have hstep := hR.of_snoc.2.2.1
    rcases nonSettling_kind hI hstep hx with h | h | h | h | h | h | h | h | h | h | h | h
    · exact obl.newInput p ev D hR hF hOK h hS.couple
    · exact obl.builder p ev D hR hF hOK h hS.couple
    · exact obl.declareOkFresh p ev D hR hF hOK h hS.couple
    · exact obl.declareOkDuplicate p ev D hR hF hOK h hS.couple
    · exact obl.declareErr p ev D hR hF hOK h hS.couple
    · exact obl.flushErr p ev D hR hF hOK h hS.couple
    · exact obl.refusalPoisoned p ev D hR hF hOK h hS.couple
    · exact obl.refusalUnchanged p ev D hR hF hOK h hS.couple
    · exact obl.rollbackOk p ev D hR hF hOK h hS.couple
    · exact obl.inspection p ev D hR hF hOK h hS.couple
    · exact obl.viewNaming p ev D hR hF hOK h hS.couple
    · exact obl.memory p ev D hR hF hOK h hS.couple

/-- One call preserves the semantic invariant, growing the diagram. -/
theorem step_sem (obl : SemanticObligations fullInd b A C M)
    {p : RustPrefix} {ev : CallEvent} {D : Diagram} (hR : Reachable b A (p ++ [ev]))
    (hI : SessionInv p) (hI' : SessionInv (p ++ [ev]))
    (hT1 : ∀ o ∈ observations (p ++ [ev]), PhysicalAt (p ++ [ev]) o)
    (hS : SemInv fullInd C p D) : ∃ D', D.Le D' ∧ SemInv fullInd C (p ++ [ev]) D' := by
  have hF : StepFacts p ev := ⟨hI', fun o ho => hT1 o (by rw [observations_snoc]; exact List.mem_append_right _ ho)⟩
  obtain ⟨D₁, hle, hD₁, hsettled, hC₁⟩ := couple_step obl hR hI hF hS
  have inD : ∀ {h}, D.inDom h → D₁.inDom h := fun hh => (hle _ hh).1
  have hlive := hS.live
  have cut : ∀ {h}, D₁.inDom h → ∃ hh : D₁.inDom h, CutOKCore fullInd D₁ h hh :=
    fun hh => ⟨hh, hD₁ _ hh⟩
  have hshape := shapeAt (erasedJournal (journal p) ev.hostObs.droppedInputs) (journal p).nextEvent ev
  unfold ShapeAt at hshape
  rw [← advance_eq, journal_nextEvent] at hshape
  obtain ⟨hentries, hobs⟩ := hshape
  have hlive' : ∀ iid ij, (journal (p ++ [ev])).inputs iid = some ij →
      D₁.inDom ij.H ∧ ∀ fr ∈ ij.frames, D₁.inDom fr.cut := by
    intro iid' ij' h'
    rw [journal_snoc] at h'
    rcases hentries iid' ij' h' with ⟨ij, hs, hm⟩ | ⟨hfresh, hfr⟩
    · have hj := erased_some hs
      obtain ⟨hH, hFr⟩ := hlive iid' ij hj
      rcases hm with ⟨hH', hF'⟩ | ⟨hq, hH', hF'⟩ | ⟨fr, hfr, hH', hF'⟩
      · exact ⟨hH' ▸ inD hH, fun f hf => inD (hFr f (hF' ▸ hf))⟩
      · refine ⟨hH' ▸ hsettled iid' ij hq hj, fun f hf => ?_⟩
        rcases hF' f hf with hf | hf
        · exact inD (hFr f hf)
        · exact hf ▸ hH' ▸ hsettled iid' ij hq hj
      · exact ⟨hH' ▸ inD (hFr fr hfr), fun f hf => inD (hFr f (hF' f hf))⟩
    · exact ⟨hfresh ▸ inD (hS.fresh iid'), by simp [hfr]⟩
  refine ⟨D₁, hle, ⟨hD₁, ?_, hlive', fun i => inD (hS.fresh i), hC₁⟩⟩
  intro o ho
  rw [observations_snoc] at ho
  rcases List.mem_append.mp ho with ho | ho
  · exact (hS.obs o ho).mono hle
  have hoT1 : PhysicalAt (p ++ [ev]) o := hF.2 o ho
  simp only [stepObs, List.mem_append, List.mem_singleton] at ho
  rcases ho with (rfl | ho) | ho
  · trivial
  · rcases hobs o ho with ⟨r, rfl⟩ | ⟨iid, ij, hs, hk⟩
    · exact absurd hoT1 id
    have hj := erased_some hs
    obtain ⟨hH, hFr⟩ := hlive iid ij hj
    rcases hk with ⟨pred, sub, rfl⟩ | ⟨Q, d, a, ex, δ, rfl⟩ | ⟨a, rfl⟩ | ⟨a, hq, rfl⟩ |
        ⟨fr, hfr, a, rfl⟩ | ⟨k, ps, a1, a2, n, res, pa, qa, hq, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hx, _⟩ := hoT1
      exact ⟨cut (inD hH), hx.trivFp⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hdup, hr, hrm⟩ := hoT1
      exact ⟨cut (inD hH), hdup.trivFp, hr, hrm⟩
    · exact cut (inD hH)
    · exact cut (hsettled iid ij hq hj)
    · exact cut (inD (hFr fr hfr))
    · have hin := hsettled iid ij hq hj
      exact ⟨hin, hD₁ _ hin,
        obl.query k p ev iid ij ps a1 a2 n res pa qa D₁ hin hR hF hj ho ⟨hD₁, hlive'⟩ hC₁⟩
  · obtain ⟨iid, ij, hij, ho⟩ := mem_current ho
    rw [← journal_snoc] at hij
    obtain ⟨hH, hFr⟩ := hlive' iid ij hij
    rcases ho with rfl | ⟨fr, hfr, rfl⟩
    · exact cut hH
    · exact cut (hFr fr hfr)

/-- T2 core: on every reachable prefix one diagram, coupled to the session, realizes every
observation. -/
theorem session_semantic (pobl : PhysicalObligations b A)
    (sobl : SemanticObligations fullInd b A C M) (p : RustPrefix) (hR : Reachable b A p) :
    ∃ D, SemInv fullInd C p D := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨seedDiagram, SemInv.nil fullInd sobl.init⟩
  | append_singleton p ev ih =>
    obtain ⟨D, hD⟩ := ih hR.of_snoc.1
    obtain ⟨hI, -⟩ := session_physical pobl p hR.of_snoc.1
    obtain ⟨hI', hT1⟩ := session_physical pobl _ hR
    obtain ⟨D', -, hD'⟩ := step_sem sobl hR hI hI' hT1 hD
    exact ⟨D', hD'⟩

end

/-- The world family a session diagram gives any selection. -/
def SemInv.family {fullInd : Bool} {C : RustPrefix → Diagram → Prop} {p : RustPrefix} {D : Diagram}
    (hS : SemInv fullInd C p D) (J : Selection p) : WorldFamily p J where
  diagram := D
  coversReq h hh := by
    obtain ⟨j, -, hRoot, hmem, hpred⟩ := hh
    exact Diagram.inDom_of_cutPred hpred
      ((hS.obs _ (List.getElem_mem j.isLt)).support hRoot hmem)

theorem SemInv.familyOK {fullInd : Bool} {C : RustPrefix → Diagram → Prop} {p : RustPrefix}
    {D : Diagram} (hS : SemInv fullInd C p D) (J : Selection p) :
    FamilyOKCore fullInd (hS.family J) := by
  refine ⟨?_, fun h hh => hS.cutOK h _, fun j _ => ?_⟩
  · intro h hh
    obtain ⟨_, _, hcat, _⟩ := hS.cutOK h hh
    exact ⟨hcat.1, hcat.2.1, hcat.2.2.1⟩
  · rw [exactAtCore_iff]
    exact hS.obs _ (List.getElem_mem j.isLt)

/-! ### The conditional composition -/

/-- Every open obligation of the M1–M3 session theorem for build `b` and alphabet `A`: the
physical facts of each call, the semantic steps over some producer-chosen coupling and cursor,
and the two closed transcripts. -/
structure OpenObligations (fullInd : Bool) (b : Leap.Statement.BuildIdentity) (A : Leap.Statement.Call → Prop) : Prop where
  physical : PhysicalObligations b A
  semantic : ∃ (C : RustPrefix → Diagram → Prop)
    (M : RustPrefix → CallEvent → Leap.Statement.InputId → List SubmittedRecord → Diagram → Prop),
    SemanticObligations fullInd b A C M
  witnesses : M1Witnesses b

theorem kernel_sound_core_of_obligations {fullInd : Bool} {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop}
    (obl : OpenObligations fullInd b A) :
    M1Witnesses b ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
      (∀ o ∈ observations p, PhysicalAt p o) ∧
      ∀ (J : Selection p), ∃ D : WorldFamily p J, FamilyOKCore fullInd D := by
  obtain ⟨C, M, sobl⟩ := obl.semantic
  refine ⟨obl.witnesses, fun p hA hE hL => ⟨kernel_physical obl.physical p hA hE hL, fun J => ?_⟩⟩
  obtain ⟨D, hD⟩ := session_semantic obl.physical sobl p ⟨hA, hE, hL⟩
  exact ⟨hD.family J, hD.familyOK J⟩

/-- The conditional session theorem: `KernelSound b A` for an M1–M3 alphabet from the open
obligations. This is an integration theorem, not a result: its hypotheses are the open fields. -/
theorem kernel_sound_of_obligations {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop}
    (obl : OpenObligations true b A) : KernelSound b A :=
  kernel_sound_core_of_obligations obl

/-- The named positional variant from the open obligations with the positional inductive arm. -/
theorem positional_sound_of_obligations {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop}
    (obl : OpenObligations false b A) : PositionalInductiveOnlySound b A :=
  kernel_sound_core_of_obligations obl

end Leap.EndStatement
