import Layered.Stateful.CheckedBlock
import SessionTheory.ListLemmas

/-! The session inductive declaration arm on its generated run. -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Transfer
open Leap.Refinement.Terms
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

/-- The marks of a session input stay valid after one more checked entry: the saved cuts are
bounded by the old entries, so the prefix each mark records is unchanged. -/
theorem RepMarks.append_entry {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : RepMarks s k g ctr) (e : Model.Entry) : RepMarks s { k with entries := k.entries ++ [e] } g ctr := by
  have take : ∀ (i : Nat) (hi : i < k.marks.length),
      (k.entries ++ [e]).take (k.marks[i]'hi) = k.entries.take (k.marks[i]'hi) := fun i hi =>
    List.take_append_of_le_length (h.model.markBounds _ (List.getElem_mem hi))
  refine
    { mark := h.mark, views := h.views, readers := h.readers, transaction := h.transaction, parents := h.parents,
      owners := h.owners, journaled := h.journaled, chain := h.chain, nameChain := h.nameChain,
      depUndo := h.depUndo, outermost := h.outermost, depUndoDesc := h.depUndoDesc,
      outermostUndo := h.outermostUndo, constant := h.constant,
      model :=
        { lenEq := h.model.lenEq,
          markBounds := fun c hc => (h.model.markBounds c hc).trans (by simp),
          markDesc := h.model.markDesc, markRows := ?_, markChecked := ?_ } }
  · intro i hi
    have rows := h.model.markRows i hi
    simp only at rows ⊢
    rw [take]
    exact rows
  · intro i hi
    have checked := h.model.markChecked i hi
    simp only at checked ⊢
    rw [take]
    exact checked

/-- On refusal, the neutral failed core of the checked block and the session's physical frame give
the session failed core. -/
theorem IndFailCore.of_neutral_fail {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) (fail : NeutralFailCore s s' g (Model.allRows k.entries))
    (phys : RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
      ∀ r ∈ Model.allRows k.entries, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r) :
    IndFailCore s k g ctr s' := by
  obtain ⟨rows', physFailed, forward⟩ := phys hrep.2.2.1
  exact ⟨fail.unpoisoned, fail.grow, rows', physFailed, forward,
    hrep.2.2.2.2.1.of_block_frame fail.grow fail.frame fail.kept fail.marks rows', fail.caches⟩

/-- The row representation of a session input after an accepted checked block. The old rows are kept
in the new table and denote at the output by growth, the block rows denote by the block's row equation, and the
identity, reference and literal clauses come from the block's conclusions. -/
theorem RepRows.of_checked_block {s s' : parse.Input} {k : Model.K} {g : RepGhost} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row} {raws : List env.Decl} {rows' : U32 → Option env.Decl}
    (rows : RepRows s k g) (grow : ArenasExtend s s') (store : RepStoreCore s' rows')
    (denote : List.Forall₂ (DenotesRow s') raws rs)
    (table : ∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h))
    (mentions : ∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
      ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false)
    (witness : BlockResolutionWitness s s' g.rows b sp rs)
    (identity : DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows') :
    RepRows s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
      { g with rows := rows' } := by
  have allEq : Model.allRows (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) =
      Model.allRows k.entries ++ rs := by
    simp [Model.allRows]
  have logicalEq : Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) =
      Model.logical k.entries ++ rs.filter Model.Row.safe := by
    simp [Model.logical, List.filter_append]
    rfl
  have keep : ∀ h d, g.rows h = some d → rows' h = some d := fun h d hd => (table h d).mpr (.inl hd)
  refine ⟨store.envRows, fun r hr => ?_, fun h raw hraw => ?_, identity, ?_, ?_⟩
  · change r ∈ Model.allRows (k.entries ++ _) at hr
    rw [allEq] at hr
    rcases List.mem_append.mp hr with old | new
    · obtain ⟨h, raw, row, den⟩ := rows.complete r old
      exact ⟨h, raw, keep h raw row, den.mono grow⟩
    · obtain ⟨raw, mem, den⟩ := List.Forall₂.mem_right denote _ new
      exact ⟨raw.«name», raw, (table _ _).mpr (.inr ⟨mem, rfl⟩), den⟩
  · change ∃ r ∈ Model.allRows (k.entries ++ _), _
    rw [allEq]
    rcases (table h raw).mp hraw with old | ⟨mem, -⟩
    · obtain ⟨r, hr, den⟩ := rows.sound h raw old
      exact ⟨r, List.mem_append_left _ hr, den.mono grow⟩
    · obtain ⟨r, hr, den⟩ := List.Forall₂.mem_right denote.flip _ mem
      exact ⟨r, List.mem_append_right _ hr, den⟩
  · intro n d hd unsafeD kindD m ment
    rcases (table n d).mp hd with old | ⟨mem, -⟩
    · obtain ⟨_, -, den⟩ := rows.sound n d old
      obtain ⟨d', row', u', p'⟩ :=
        rows.safeBlockRefs n d old unsafeD kindD m ((MentionsName.iff_of_denotes_mono grow den.type).mp ment)
      exact ⟨d', keep m d' row', u', p'⟩
    · exact mentions d mem unsafeD kindD m ment
  · intro r hr hstr nm hnm
    change r ∈ Model.logical (k.entries ++ _) at hr
    change nm ∈ (Model.logical (k.entries ++ _)).map (·.name)
    rw [logicalEq] at hr ⊢
    rw [List.map_append]
    rcases List.mem_append.mp hr with old | new
    · exact List.mem_append_left _ (rows.strLitSafe r old hstr nm hnm)
    · obtain ⟨hrs, safeR⟩ := List.mem_filter.mp new
      obtain ⟨h, d0, named, row0, u0, p0, -⟩ := witness.strLit ⟨r, hrs, safeR, hstr⟩ nm hnm
      obtain ⟨r0, hr0, den0⟩ := rows.sound h d0 row0
      have nameEq : r0.name = nm :=
        DenotesName.functional ((rows.envRows.names h d0 row0 ▸ den0.name).mono grow) named
      refine List.mem_append_left _ (List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0, ?_⟩, nameEq⟩)
      simp [← den0.unsafeEq, ← den0.partialEq, u0, p0]

/-- A generated `add_typed` run on a legal cursor either accepts with the checked inductive entry or refuses
with the failed core, cancellation included. It specializes `inductive_checked_block_runP` to the session input
through `BlockInputNeutral.of_rep`. -/
theorem inductive_add_typed_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ b sp rs g',
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        ArenasExtend s s' ∧
        g'.marks = g.marks ∧
        Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s') := by
  have post := inductive_checked_block_runP (BlockInputNeutral.of_rep hrep) hinv hq hrun
  refine ⟨fun settledDecls => ?_, fun err refused => ?_⟩
  · obtain ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, -, table, -, rowsOf, checks, cone, -,
      mentions, witness, store, -, -, caches, jobs, identity, -, -, grow, frame, reads, kept, -, -, physKeep⟩ :=
      post.1 settledDecls
    refine ⟨b, sp, rs, { g with rows := rows' }, den, spelled, rowsOf, checks, cone, grow, rfl, ?_⟩
    exact ⟨unpoisoned, hrep.2.1, physKeep hrep.2.2.1,
      RepRows.of_checked_block hrep.2.2.2.1 grow store denote table mentions witness identity,
      (hrep.2.2.2.2.1.of_block_frame grow frame kept reads rows').append_entry _, caches, jobs⟩
  · obtain ⟨fail, -, phys⟩ := post.2 err refused
    exact IndFailCore.of_neutral_fail hrep fail phys

/-- The inductive arm of `declare_inner` on the generated run. A new
inductive block is checked and installed by `add_typed` (`inductive_add_typed_runP`) and closed by
`finish_package` (`finish_package_frame`). -/
theorem declare_inductive_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Inductive block) = Result.ok (.Ok false))
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Inductive block)) q =
      Result.ok (result, s')) :
    DeclareInnerPost s k g ctr (.Inductive block) result s' := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureClosures o) mid := allReplies_suffix (hPre ▸ hq)
  obtain ⟨⟨res, s₁⟩, q₁, addRun, finRun⟩ := body_bind_ok run
  have post := inductive_add_typed_runP hrep hinv legalMid (bodyAt_of addRun)
  have fin : parse.Input.finish_package s₁ res = Result.ok (result, s') := (body_lift_ok finRun).1
  obtain ⟨sameResult, okShape, -, -, -, -, -, failKeep, -⟩ :=
    finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) fin
  subst sameResult
  cases result with
  | Err err =>
    have core := failKeep (post.2 err rfl)
    refine ⟨core.2.1, ?_, ?_⟩
    · intro bad
      cases bad
    · intro e he
      cases he
      exact core
  | Ok settledDecls =>
    cases settledDecls
    obtain ⟨b, sp, rs, g', den, spelled, rowsOf, checks, cone, grow, marks, rep⟩ := post.1 rfl
    have rep' := (finish_package_frame (s₀ := s) fin).2.2.2.2.2.2.2.2 rep
    have grow' : ArenasExtend s s' := by
      rw [okShape rfl]
      exact grow
    refine ⟨grow', fun _ => ⟨.inductive b.params b.types, _, g', den, ?_, ?_, marks, rep'⟩, ?_⟩
    · intro sig qk eq
      cases eq
    · exact .declareNow hrep.2.1 trivial spelled rowsOf checks (fun np types eq safe => by
        cases eq
        exact cone safe)
    · intro e bad
      cases bad

end Layered.Stateful
