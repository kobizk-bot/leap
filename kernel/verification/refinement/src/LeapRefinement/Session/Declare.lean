module

public import LeapRefinement.Session.Catalogue

/-!
# The `declare` step of the physical session invariant
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

theorem SessionInv.of_step {p : RustPrefix} {ev : CallEvent} (hH : HostInv ev.post)
    (hC : Coupled (p ++ [ev]) ev.post (advance (journal p) ev).1) : SessionInv (p ++ [ev]) :=
  ⟨by rw [endState_snoc]; exact hH, by rw [endState_snoc, journal_snoc]; exact hC⟩

theorem step_declare {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {d : Kernel.declaration.Declaration} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result Unit Leap.Statement.KernelError} {obs : HostObs (.declare iid d)}
    (hR : Reachable b A (p ++ [⟨.declare iid d, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.declare iid d, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hdelta, -, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hHpost : HostInv post := hHpre.frameUpdate (by simp [hpre]) hU
  have hadv := advance_eq (journal p) ⟨.declare iid d, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpre, hpost] at hadv
  cases ret with
  | Ok u =>
    cases u
    obtain ⟨hf0, hf1, hfresh, hdup⟩ := obl.declareOk p iid d pre post obs inp inp' hR hpre hcall
    have hcat := hc.catalogueEq hf0
    by_cases hex : lookupEntries ij (submittedPrimaryNames d) = []
    · -- fresh submission
      have habs : ∀ n ∈ submittedPrimaryNames d, ∀ r,
          lookupDeclInMap inp.env.decls n ≠ Result.ok (some r) := by
        intro n hn r hr
        obtain ⟨x, hx, hxk, _⟩ := hcat.2.2 n r hr
        exact lookupEntries_eq_nil.mp hex n hn x hx hxk
      obtain ⟨hnone, hdfresh, hexact⟩ := hfresh habs
      have hrem : obs.removedKeys = [] := hexact.2.2.1
      rw [hrem] at hdelta
      simp only [hex, List.isEmpty_nil, ite_true] at hadv
      refine ⟨SessionInv.of_step hHpost ?_, ?_, ?_⟩
      · rw [hadv]
        refine hCpre.frameUpdate hU hijid ?_
        exact
          { failed := rfl
            arenas := rfl
            keys := by simp [hc.keys, pendingEntries_snoc, List.append_assoc]
            catalogue := by
              simp only [hf1, Bool.false_eq_true, ite_false]
              exact hcat.extend hdelta hdfresh
            owners := hc.owners
            frames := fun fr hfr => (hc.frames fr hfr).append _ }
      · refine ⟨snoc_getElem_length p _, inp', hpost, hrem, ?_⟩
        intro r hr
        exact (hdelta.2.2.2.1 r hr).1
      · rw [hadv]
        intro o ho
        simp only [List.mem_singleton] at ho
        subst ho
        exact ⟨_, inp, inp', snoc_getElem_length p _, rfl, HEq.rfl, hpre, hpost, hnone, hexact,
          fun r hr => (hdelta.2.2.2.1 r hr).1⟩
    · -- duplicate submission
      have hsome : ∃ n ∈ submittedPrimaryNames d, ∃ r,
          lookupDeclInMap inp.env.decls n = Result.ok (some r) := by
        by_contra hno
        push Not at hno
        apply hex
        rw [lookupEntries_eq_nil]
        intro n hn x hx hxk
        exact hno n hn x.decl (hxk ▸ hcat.2.1 x hx)
      obtain ⟨hins, hrem, hne, hnd, hall, hshape⟩ := hdup hsome
      rw [hins, hrem] at hdelta
      have hsame : MapSame inp inp' := fun k => hdelta.same k
      have hexnil : (lookupEntries ij (submittedPrimaryNames d)).isEmpty = false := by
        simpa [List.isEmpty_iff] using hex
      simp only [hexnil, Bool.false_eq_true, ite_false] at hadv
      refine ⟨SessionInv.of_step hHpost ?_, ?_, ?_⟩
      · rw [hadv]
        exact hCpre.frameUpdate hU hijid (hc.keep _ (by rw [hf0, hf1]) hsame)
      · exact ⟨snoc_getElem_length p _, inp', hpost, hrem, by simp [hins]⟩
      · rw [hadv]
        intro o ho
        simp only [List.mem_singleton] at ho
        subst ho
        have hkeys : ∀ n ∈ submittedPrimaryNames d, ∃ e ∈ ij.installedKeys, e.key = n := by
          intro n hn
          obtain ⟨r, hr⟩ := hall n hn
          obtain ⟨x, hx, hxk, _⟩ := hcat.2.2 n r hr
          exact ⟨x, hx, hxk⟩
        have hmap := lookupEntries_map_key hkeys
        refine ⟨_, inp, inp', snoc_getElem_length p _, rfl, HEq.rfl, hpre, hpost, rfl, ?_,
          by simp [hins], by simp [hrem]⟩
        rw [DuplicateMatches_iff]
        refine ⟨hne, hnd, hmap, ?_, ?_⟩
        · intro x hx
          have := mem_lookupEntries hx
          rw [hc.keys] at this
          exact entryStatus_of_mem this
        · exact hshape _ hmap (fun x hx => hcat.2.1 x (mem_lookupEntries hx))
  | Err e =>
    have hpo := obl.declareErr p iid d pre e post obs inp inp' hR hpre hcall
    refine ⟨SessionInv.of_step hHpost ?_, ?_, ?_⟩
    · rw [hadv]
      exact hCpre.frameUpdate hU hijid (hc.poison _ hpo)
    · exact ⟨snoc_getElem_length p _, inp', hpost, hpo.1⟩
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc.retainedAt hpo.2 hpost

end Leap.EndStatement
