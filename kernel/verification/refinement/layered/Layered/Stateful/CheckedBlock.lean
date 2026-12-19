import Layered.Stateful.DeclareInstallP
import SessionTheory.ListLemmas
import Layered.Stateful.EvalPollSimInductive
import Layered.Stateful.EvalPollSimNestedReplay
import Layered.Stateful.InductiveFrontP
import Layered.Stateful.PackedPhys
import Layered.Stateful.SaveDeclsBorrow
import Layered.Check.AddTyped
import Layered.Check.AddTypedRecords
import LeapRefinement.Transfer.Twin.InductiveDeclare
import LeapRefinement.Transfer.Twin.InductiveGroupOrder
import LeapRefinement.Transfer.Twin.InductiveHeader
import LeapRefinement.Transfer.Twin.InductiveInstall
import LeapRefinement.Transfer.Twin.InductiveRecursorNames

/-!
# The checked inductive block without the idle views

`inductive::add_typed` writes none of `views`, `root`, `root_view` and `transaction`. The checker proof is stated once,
over the generated run of `add_typed`, from an input that admits both storage representations and takes the reads of
the views as premises. `inductive_add_typed_runP` is its specialization under `Rep`, through `BlockInputNeutral.of_rep`.
The module declaration's generated run consumes it under `RepM`, through `BlockInputNeutral.of_repM`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Accessors
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-- The lowered input differs from the entry only in its terms, so the block frame from the lowered input is one from
the entry. -/
private theorem BlockFrame.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockFrame s₁ s') : BlockFrame s s' := by
  rw [shape] at h
  exact h

private theorem BlockMarksKept.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockMarksKept s₁ s') : BlockMarksKept s s' := by
  rw [shape] at h
  exact h

private theorem NeutralFailCore.of_lowered {s s₁ s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (shape : s₁ = { s with t := s₁.t }) (grow : ArenasExtend s s₁) (h : NeutralFailCore s₁ s' g rows) :
    NeutralFailCore s s' g rows :=
  ⟨h.unpoisoned, grow.trans h.grow, h.table, h.caches, h.marks, BlockMarksKept.of_lowered shape h.kept,
    BlockFrame.of_lowered shape h.frame⟩

/-- Consecutive failed cores compose. -/
private theorem NeutralFailCore.trans {s a b : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (h₁ : NeutralFailCore s a g rows) (h₂ : NeutralFailCore a b g rows) : NeutralFailCore s b g rows :=
  ⟨h₂.unpoisoned, h₁.grow.trans h₂.grow, h₂.table, h₂.caches, h₂.marks,
    ⟨h₂.kept.1.trans h₁.kept.1, h₂.kept.2.trans h₁.kept.2⟩,
    ⟨h₂.frame.1.trans h₁.frame.1, h₂.frame.2.1.trans h₁.frame.2.1, h₂.frame.2.2.1.trans h₁.frame.2.2.1,
      h₂.frame.2.2.2.1.trans h₁.frame.2.2.2.1, h₂.frame.2.2.2.2.trans h₁.frame.2.2.2.2⟩⟩

/-- Writing the package verdicts back keeps the failed core and the packed frame. -/
private theorem NeutralFailCore.packageVerdicts {s a : parse.Input} {g : RepGhost} {rows : List Model.Row} {pv}
    (h : NeutralFailCore s a g rows) : NeutralFailCore s { a with package_verdicts := pv } g rows :=
  ⟨h.unpoisoned, h.grow.trans arenasExtend_of_packageVerdicts,
    let ⟨rows', store, forward⟩ := h.table
    ⟨rows', { store with }, fun r mem => let ⟨n, raw, row, den⟩ := forward r mem; ⟨n, raw, row, den.mono arenasExtend_of_packageVerdicts⟩⟩,
    { h.caches with }, { h.marks with }, h.kept, h.frame⟩

private theorem BlockResolutionWitness.of_lowered {s s₁ out : parse.Input} {rows : U32 → Option env.Decl}
    {b : Model.BlockDecl} {sp : List Model.Name} {rs : List Model.Row} (shape : s₁ = { s with t := s₁.t })
    (declared : ∀ h, Declared s₁ h ↔ Declared s h) (w : BlockResolutionWitness s₁ out rows b sp rs) :
    BlockResolutionWitness s out rows b sp rs := by
  have views : s₁.views = s.views := by rw [shape]
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun hn nm hnm => ?_, fun hn nm hnm => ?_⟩
  · obtain ⟨fixed, spelled, h, den, dec⟩ := w.spelled n hn
    exact ⟨fixed, spelled, h, den, (declared h).mp dec⟩
  · rcases w.deps n hn with mem | ⟨h, den, dec⟩
    · exact .inl mem
    · exact .inr ⟨h, den, (declared h).mp dec⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.natLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.strLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩

/-- The records a successful lowering of `block` at `s` builds (`inductive.rs:724-759`). Each type
gives an `Ind` whose declaration is `Signature::into_decl` of its signature, with the block's parameters, the type's
indices, its constructor names in submission order and the names of all the block's types; each constructor, in
submission order, gives a `Ctor` whose declaration is `Signature::into_decl` of its signature, with its type's name
and its position among that type's constructors. `block_header` gives the header and the input `s₁` with the header's
levels interned; `ordered_ctors` orders the constructors by family. -/
structure LoweredBlock (s : parse.Input) (block : declaration.InductiveBlock) (inds : alloc.vec.Vec inductive.Ind)
    (ctors0 ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input) : Prop where
  types : List.Forall₂ (fun (tyb : declaration.Inductive) (ind : inductive.Ind) =>
      declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
      ind.params.val = block.params.val ∧ ind.indices.val = tyb.indices.val ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
      ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = block.types.val.map (·.signature.name))
    block.types.val inds.val
  submitted : List.Forall₂
    (fun (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) =>
      declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
      c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = block.params.val ∧
      c.fields.val = p.2.2.fields.val)
    (block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)) ctors0.val
  header : inductive.block_header s (alloc.vec.Vec.deref inds) = .ok (.Ok header, s₁)
  ordered : inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = .ok (.Ok ctors)

/-- The `Ind` the lowering builds from the type `tyb` at `s`, in a block with `np` parameters whose types are named
`names`. -/
private def LoweredInd (s : parse.Input) (np : U32) (names : List U32) (tyb : declaration.Inductive)
    (ind : inductive.Ind) : Prop :=
  declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
    ind.params.val = np.val ∧ ind.indices.val = tyb.indices.val ∧
    ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
    ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = names

/-- The `Ctor` the lowering builds at `s` from the constructor `p.2.2` at position `p.2.1` of the type `p.1`. -/
private def LoweredSubmitted (s : parse.Input) (np : U32)
    (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) : Prop :=
  declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
    c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = np.val ∧ c.fields.val = p.2.2.fields.val

/-- The constructors of `types` in submission order, each with its type and position. -/
private def submittedOf (types : List declaration.Inductive) :
    List (declaration.Inductive × Nat × declaration.Constructor) :=
  types.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)

/-- The outcome of the generated type loop of `add_typed` at `s` over the remaining `types`, after the records
`inds` and `ctors`: a refusal that leaves the input, or the records of the remaining types with the header
`block_header` gives, and either the refusal of `ordered_ctors` or the generated `check_block` run on a legal suffix
of the cursor `q`. -/
private def LoopOutcome (s : parse.Input) (np : U32) (names : List U32) (types : List declaration.Inductive)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (o : Option InputId)
    (q : Cursor pureSignature) (result : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (s' : parse.Input) : Prop :=
  (∃ err, result = .Err err ∧ s' = s) ∨
  ∃ (indsA : List inductive.Ind) (ctorsA : List inductive.Ctor) (inds' : alloc.vec.Vec inductive.Ind)
    (ctors' : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input),
    inds'.val = inds.val ++ indsA ∧ ctors'.val = ctors.val ++ ctorsA ∧
    List.Forall₂ (LoweredInd s np names) types indsA ∧
    List.Forall₂ (LoweredSubmitted s np) (submittedOf types) ctorsA ∧
    inductive.block_header s (alloc.vec.Vec.deref inds') = .ok (.Ok header, s₁) ∧
    ((∃ err, inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors' = .ok (.Err err) ∧
        result = .Err err ∧ s' = s₁) ∨
      ∃ ctorsO q₁, inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors' = .ok (.Ok ctorsO) ∧
        (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
        bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds' ctorsO header .Generated) q₁ = .ok (result, s'))

/-- `block_header` returns its input unchanged when it refuses. -/
private theorem block_header_err_input {s s' : parse.Input} {inds : Slice inductive.Ind}
    {err : error_ast.Error error.Diagnostic}
    (call : inductive.block_header s inds = .ok (.Err err, s')) : s' = s := by
  unfold inductive.block_header at call
  obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  · iterate 5 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1

private abbrev TypeLoopArgs :=
  alloc.vec.into_iter.IntoIter declaration.Inductive × parse.Input × U32 × alloc.vec.Vec U32 ×
    alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor

/-- The generated type loop of `add_typed` on a legal cursor: a refusal that leaves the input, or the records of the
remaining types, the header, and the `ordered_ctors` refusal or the `check_block` run on a legal suffix. -/
private theorem add_typed_loop_run {rows : U32 → Option env.Decl} {o : Option InputId}
    {iter : alloc.vec.into_iter.IntoIter declaration.Inductive} {s : parse.Input} {np : U32}
    {names : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {q rest : Cursor pureSignature} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s' : parse.Input}
    (store : RepStoreCore s rows) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.add_typed_loop0 iter s np names inds ctors).eval
      (Twin.Body.Kernel.inductive.add_typed_loop0 iter s np names inds ctors).entry q = .ok ((result, s'), rest)) :
    LoopOutcome s np names.val iter.val inds ctors o q result s' := by
  rw [Twin.Body.Kernel.inductive.add_typed_loop0.eq_body] at run
  let spec (_ : Unit) (p : TypeLoopArgs) (cursor : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)
      (_ : Cursor pureSignature) : Prop :=
    let (iter, s, np, names, inds, ctors) := p
    RepStoreCore s rows → AllReplies (LegalReply pureClosures o) cursor →
      LoopOutcome s np names.val iter.val inds ctors o cursor out.1 out.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, np, names, inds, ctors) q (result, s') rest run
    store legal
  intro _ ⟨iter, s, np, names, inds, ctors⟩ cc ih cursor out tail run store legal
  have wf := store.terms.store.terms.store
  obtain ⟨⟨item, nextIter⟩, iterRun, run⟩ := bind_lift_ok run
  rcases intoIter_next iterRun with ⟨rfl, empty⟩ | ⟨tyb, rfl, order⟩
  · obtain ⟨⟨r, s₁⟩, mid, headerRun, run⟩ := bind_body_ok run
    have header := Leap.Host.Transfer.inductive.block_header_src store.terms.levels.mem store.levelMap legal headerRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ headerRun
    cases r with
    | Err err =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      obtain rfl := Result.ok_injective eq
      exact .inl ⟨err, rfl, block_header_err_input header⟩
    | Ok hdr =>
      obtain ⟨r1, orderRun, run⟩ := bind_lift_ok run
      cases r1 with
      | Err err =>
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        obtain rfl := Result.ok_injective eq
        exact .inr ⟨[], [], inds, ctors, hdr, s₁, by simp, by simp, by simp [empty],
          by simp [empty, submittedOf], header, .inl ⟨err, orderRun, rfl, rfl⟩⟩
      | Ok ctorsO =>
        exact .inr ⟨[], [], inds, ctors, hdr, s₁, by simp, by simp, by simp [empty],
          by simp [empty, submittedOf], header,
          .inr ⟨ctorsO, mid, orderRun, ⟨used, rfl⟩, allReplies_suffix legal,
            bodyAt_of (MBody.evalWith_ofBody_ok run)⟩⟩
  · obtain ⟨sl, slRun, run⟩ := bind_lift_ok run
    obtain ⟨m, mapRun, run⟩ := bind_lift_ok run
    obtain ⟨ctorNames, collectRun, run⟩ := bind_lift_ok run
    obtain ⟨decl, mid, declRun, run⟩ := bind_body_ok run
    have lowered := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src store.keys.tables.1 wf.packed.base wf.extra.base
      wf.wide_masks.base wf.free_bounds.base legal declRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ declRun
    have legalMid := allReplies_suffix legal
    cases decl with
    | Err err =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      obtain rfl := Result.ok_injective eq
      exact .inl ⟨err, rfl, rfl⟩
    | Ok d =>
      obtain ⟨i3, cast1, run⟩ := bind_lift_ok run
      obtain ⟨i4, cast2, run⟩ := bind_lift_ok run
      obtain ⟨all, cloneRun, run⟩ := bind_lift_ok run
      obtain ⟨inds1, push, run⟩ := bind_lift_ok run
      obtain ⟨ii, intoRun, run⟩ := bind_lift_ok run
      obtain ⟨iter2, enumRun, run⟩ := bind_lift_ok run
      obtain ⟨branch, mid2, ctorRun, run⟩ := bind_body_ok run
      obtain ⟨ctorSrc, used2, rfl⟩ := Leap.Host.Transfer.inductive.add_typed_loop0_loop0_src store.keys.tables.1 wf.packed.base
        wf.extra.base wf.wide_masks.base wf.free_bounds.base legalMid ctorRun
      have legalMid2 := allReplies_suffix legalMid
      simp only [lift] at cast1 cast2
      cases Result.ok_injective cast1
      cases Result.ok_injective cast2
      rw [vec_clone_ok (fun _ => rfl)] at cloneRun
      cases Result.ok_injective cloneRun
      unfold alloc.vec.IntoIteratorVec.into_iter at intoRun
      cases Result.ok_injective intoRun
      simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default] at enumRun
      cases Result.ok_injective enumRun
      unfold core.slice.Slice.iter at slRun
      cases Result.ok_injective slRun
      simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
      cases Result.ok_injective mapRun
      have namesEq := collect_map_slice (g := fun c : declaration.Constructor => c.signature.name)
        (fun _ _ => ⟨(), rfl⟩) collectRun
      cases branch with
      | inr r =>
        obtain ⟨err, rfl⟩ := add_typed_ctors_err _ _ _ _ _ _ _ _ _ _ _ ctorSrc
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        obtain rfl := Result.ok_injective eq
        exact .inl ⟨err, rfl, rfl⟩
      | inl v1 =>
        obtain ⟨added, addedEq, records⟩ := add_typed_ctors_records _ _ _ _ _ _ _ _ _ _ _ ctorSrc
        have next := ih () (nextIter, s, np, names, inds1, v1) _ _ _ (MBody.evalWith_call_ok run) store legalMid2
        rcases next with refused | ⟨indsA, ctorsA, inds', ctors', hdr, s₁, indsEq, ctorsEq, indRows, ctorRows,
          header, finish⟩
        · exact .inl refused
        rw [order]
        let ind : inductive.Ind :=
          { d := d, params := UScalar.cast .Usize np, indices := UScalar.cast .Usize tyb.indices,
            ctors := ctorNames, nested := 0#usize, recursive := false, reflexive := false, all := names }
        refine .inr ⟨ind :: indsA, added ++ ctorsA, inds', ctors', hdr, s₁, ?_, ?_,
          .cons ⟨lowered, Layered.Terms.cast_usize_val np, Layered.Terms.cast_usize_val tyb.indices,
            by simpa [sliceRest, vec_deref_val] using namesEq, rfl, rfl, rfl, rfl⟩ indRows, ?_, header, ?_⟩
        · rw [indsEq, Layered.Nbe.vec_push push, List.append_assoc]
          rfl
        · rw [ctorsEq, addedEq, List.append_assoc]
        · simp only [submittedOf, List.flatMap_cons] at ctorRows ⊢
          exact List.rel_append (List.forall₂_map_left_iff.mpr (records.imp fun ⟨_, _⟩ _ h => h)) ctorRows
        · rcases finish with refusal | ⟨ctorsO, q₁, orderRun, ⟨used3, rfl⟩, legal₁, check⟩
          · exact .inl refusal
          · exact .inr ⟨ctorsO, q₁, orderRun, ⟨used ++ used2 ++ used3, by simp⟩, legal₁, check⟩

/-- Interning the header's parameter levels (`block_header`) changes only the terms, and keeps the
neutral block input, the packed storage and the session's physical facts. -/
theorem BlockInputNeutral.param_levels {s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {ps : Slice U32} {levels : alloc.vec.Vec U32} {t : term.Terms}
    (hin : BlockInputNeutral s k g rows) (names : ∀ p ∈ ps.val, p.val < arenaLen s.env.names)
    (call : term.Terms.param_levels s.t ps = .ok (levels, t)) :
    BlockInputNeutral { s with t } k g rows ∧ ArenasExtend s { s with t } ∧ BlockPackedFrame s { s with t } ∧
      (RepPhys s g.rows → RepPhys { s with t } g.rows) := by
  obtain ⟨terms, termNames, termPrefix, -⟩ :=
    terms_param_levels_frame hin.store.terms hin.store.termNames names call
  obtain ⟨scopeEq, -, -, -, -⟩ := (terms_param_levels_steps call).ok
    hin.store.terms.store hin.store.terms.levels hin.store.terms.inst
  have backing := termsParamLevelsBacking call
  have bases := termsParamLevelsPackedBacking call
  have utf8 : StrsUtf8 s.t → StrsUtf8 t := by
    intro valid
    unfold StrsUtf8 at valid ⊢
    rw [scopeEq]
    exact valid
  have grow : ArenasExtend s { s with t } := arenasExtend_terms_of_prefix hin.store.terms terms termPrefix
  have store : RepStoreCore { s with t } g.rows :=
    hin.store.of_terms_growth terms termNames termPrefix backing bases.2.2.2.2.2.2.2.2
  have frame := BlockPackedFrame.of_terms_growth (s := s) hin.store.terms terms termPrefix backing bases utf8
  have envGrow : ∀ {ctx : synthetic.Context}, EnvOK s.t s.env ctx g.rows → EnvOK t s.env ctx g.rows :=
    fun h => h.grow grow.2.2.1 hin.store.terms.store.terms.levelsWF terms.store.terms.levelsWF grow.2.2.2.1
  obtain ⟨caches, jobs⟩ :=
    term_growth_caches_jobs hin.live hin.store.terms terms hin.caches hin.jobs grow
  have live := envGrow hin.live
  refine ⟨{ hin with
      store, live, caches, jobs
      checkers := envGrow hin.checkers
      marks := ⟨hin.marks.holders, hin.marks.savedUndo, hin.marks.journaled, hin.marks.readers,
        hin.marks.transaction, hin.marks.depUndo, hin.marks.outermost⟩
      views := ⟨hin.views.closures⟩
      identity := hin.identity.of_arenasExtend grow
      forward := fun r mem => by
        obtain ⟨h, raw, row, den⟩ := hin.forward r mem
        exact ⟨h, raw, row, den.mono grow⟩
      backward := fun h raw row => by
        obtain ⟨r, mem, den⟩ := hin.backward h raw row
        exact ⟨r, mem, den.mono grow⟩ }, grow, frame, fun phys => ⟨phys.core.of_core_frame store frame,
      phys.partialShape, live⟩⟩

/-- The entry refusing: the input is unchanged and keeps the failed core. -/
private theorem BlockInputNeutral.failCore {s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    (hin : BlockInputNeutral s k g rows) : NeutralFailCore s s g rows :=
  ⟨hin.unpoisoned, ArenasExtend.refl _, ⟨g.rows, hin.store, hin.forward⟩,
    ⟨hin.caches.baseHolder, hin.caches.constant⟩, hin.marks, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The lowering of a generated `add_typed` run on a legal cursor. Either it refuses before
`check_block`, with the failed core, or it reaches `check_block` on a legal suffix of the cursor at the lowered input
`s₁`, which differs from `s` only in its terms (the header's universe levels), with the source facts of the lowering
(`LoweredBlock`). -/
theorem add_typed_lowering_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (∃ err, result = .Err err ∧ NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) ∨
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (s₁ : parse.Input) (q₁ : Cursor pureSignature),
      (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
      bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds ctors header .Generated) q₁ = .ok (result, s') ∧
      LoweredBlock s block inds ctors0 ctors header s₁ ∧
      s₁ = { s with t := s₁.t } ∧ (∀ h, Declared s₁ h ↔ Declared s h) ∧
      BlockInputNeutral s₁ k g rows ∧ ArenasExtend s s₁ ∧ BlockPackedFrame s s₁ ∧
      (RepPhys s g.rows → RepPhys s₁ g.rows) := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.inductive.add_typed.eq_body] at run
  obtain ⟨it, itRun, run⟩ := body_bind_lift_ok run
  obtain ⟨m, mapRun, run⟩ := body_bind_lift_ok run
  obtain ⟨names, namesRun, run⟩ := body_bind_lift_ok run
  obtain ⟨iter, iterRun, run⟩ := body_bind_lift_ok run
  unfold core.slice.Slice.iter at itRun
  cases Result.ok_injective itRun
  simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
  cases Result.ok_injective mapRun
  have namesEq : names.val = block.types.val.map (·.signature.name) := by
    simpa [sliceRest, vec_deref_val] using collect_map_slice (g := fun t : declaration.Inductive => t.signature.name)
      (fun _ _ => ⟨(), rfl⟩) namesRun
  unfold alloc.vec.IntoIteratorVec.into_iter at iterRun
  cases Result.ok_injective iterRun
  rcases add_typed_loop_run hin.store hq run with ⟨err, rfl, hs⟩ |
    ⟨indsA, ctorsA, inds, ctors0, header, s₁, indsEq, ctorsEq, indRows, ctorRows, headerRun, finish⟩
  · subst s'
    exact .inl ⟨err, rfl, hin.failCore, BlockPackedFrame.refl s, fun phys => ⟨g.rows, phys.core, hin.forward⟩⟩
  have indsVal : inds.val = indsA := by simpa [alloc.vec.Vec.new] using indsEq
  have ctorsVal : ctors0.val = ctorsA := by simpa [alloc.vec.Vec.new] using ctorsEq
  obtain ⟨-, i0, first, -, psEq, levelsRun, shape⟩ := block_header_ok headerRun
  have i0mem : i0 ∈ indsA := by
    rw [← indsVal]
    exact List.mem_of_getElem? (by simpa [vec_deref_val] using first)
  obtain ⟨tyb, -, lowered, -⟩ := List.Forall₂.mem_right indRows _ i0mem
  obtain ⟨-, -, -, -, -, -, -, hparams, -, -⟩ := into_decl_ok lowered
  have namesBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s.env.names := by
    intro p hp
    rw [psEq, vec_deref_val] at hp
    obtain ⟨_, cell⟩ := hparams p hp
    exact hin.store.keys.tables.1.some_lt cell
  obtain ⟨hin₁, grow, packed, physStep⟩ := BlockInputNeutral.param_levels hin namesBound levelsRun
  rw [← shape] at hin₁ grow packed physStep
  rcases finish with ⟨err, -, rfl, hs⟩ | ⟨ctors, q₁, orderRun, used, legal₁, check⟩
  · subst s'
    exact .inl ⟨err, rfl, NeutralFailCore.of_lowered shape grow hin₁.failCore, packed,
      fun phys => ⟨g.rows, (physStep phys).core, hin₁.forward⟩⟩
  refine .inr ⟨inds, ctors0, ctors, header, s₁, q₁, used, legal₁, check, ⟨?_, ?_, headerRun, orderRun⟩, shape,
    fun h => ?_, hin₁, grow, packed, physStep⟩
  · rw [indsVal]
    exact indRows.imp fun _ _ ⟨a, b, c, d, e, f, g', h'⟩ => ⟨a, b, c, d, e, f, g', h'.trans namesEq⟩
  · rw [ctorsVal]
    exact ctorRows
  · rw [shape]
    exact Iff.rfl

/-- A signature `Signature::into_decl` accepts as an axiom gives a row whose handles and names lie in the input's
arenas, named as the signature, with distinct parameters and no identity. -/
private theorem lowered_axiom_bounds {s : parse.Input}
    {raw : declaration.Signature} {u : Bool} {d : env.Decl}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (call : declaration.Signature.into_decl raw s .Axiom u false = .ok (.Ok d)) :
    DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧ d.name = raw.name ∧
      d.params.val.Nodup ∧ d.identity = none := by
  obtain ⟨same, _, _, kind, _, _, hname, hparams, nodup, hty⟩ := into_decl_ok call
  have identity := (signature_into_decl_ok call).2.2.2.2.2.2.1
  have nameBound := let ⟨_, cell⟩ := hname; keys.tables.1.some_lt cell
  have paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names := fun p hp =>
    let ⟨_, cell⟩ := hparams p hp; keys.tables.1.some_lt cell
  have typeBound := let ⟨_, cell⟩ := hty; terms.store.terms.store.packed.some_lt cell
  refine ⟨⟨typeBound, ?_⟩, ⟨nameBound, paramsBound, ?_⟩, same, nodup, identity⟩ <;> rw [kind] <;> trivial

/-- The lowered records and the header are well formed at the input with the header's levels. -/
private theorem LoweredBlock.inputsWF {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    (keys : NameKeysOK s₀.env) (terms : TermsPhysOK s₀.t) (termNames : TermNamesIn s₀.t s₀.env.names)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) :
    BlockInputsWF s inds.val ctors.val ∧ BlockHeaderWF s header := by
  obtain ⟨namesEq, i0, first, -, psEq, levelsRun, shape⟩ := block_header_ok lowered.header
  have env : s.env = s₀.env := by rw [shape]
  -- Each type's record and its name bound at the entry.
  have typeOf : ∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val,
      DeclHandlesIn s₀.t ind.d ∧ DeclNamesIn (arenaLen s₀.env.names) ind.d ∧ ind.d.name = tyb.signature.name ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧
      ind.all.val = block.types.val.map (·.signature.name) := by
    intro ind mem
    obtain ⟨tyb, tybMem, rel⟩ := List.Forall₂.mem_right lowered.types _ mem
    obtain ⟨h, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact ⟨tyb, tybMem, h, n, nm, rel.2.2.2.1, rel.2.2.2.2.2.2.2⟩
  have typeName : ∀ tyb ∈ block.types.val, tyb.signature.name.val < arenaLen s₀.env.names := by
    intro tyb mem
    obtain ⟨ind, -, rel⟩ := List.Forall₂.mem_right lowered.types.flip _ mem
    obtain ⟨-, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact nm ▸ n.1
  have submittedOf : ∀ c ∈ ctors0.val, ∃ tyb ∈ block.types.val,
      DeclHandlesIn s₀.t c.d ∧ DeclNamesIn (arenaLen s₀.env.names) c.d ∧ c.induct = tyb.signature.name := by
    intro c mem
    obtain ⟨p, pMem, rel⟩ := List.Forall₂.mem_right lowered.submitted _ mem
    obtain ⟨tyb, tybMem, inner⟩ := List.mem_flatMap.mp pMem
    obtain ⟨⟨cb, j⟩, -, rfl⟩ := List.mem_map.mp inner
    obtain ⟨h, n, -, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact ⟨tyb, tybMem, h, n, rel.2.1⟩
  have ctorName : ∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val,
      cb.signature.name.val < arenaLen s₀.env.names := by
    intro tyb tybMem cb cbMem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp cbMem
    have zmem : (cb, j) ∈ tyb.constructors.val.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [hj, hget])
    have pMem : (tyb, j, cb) ∈ block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb) :=
      List.mem_flatMap.mpr ⟨tyb, tybMem, List.mem_map.mpr ⟨(cb, j), zmem, rfl⟩⟩
    obtain ⟨c, -, rel⟩ := List.Forall₂.mem_right lowered.submitted.flip _ pMem
    obtain ⟨-, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact nm ▸ n.1
  -- The header's parameter levels.
  have i0Mem : i0 ∈ inds.val := List.mem_of_getElem? (by simpa [vec_deref_val] using first)
  obtain ⟨-, -, -, i0Names, -⟩ := typeOf i0 i0Mem
  have psBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s₀.env.names := by
    intro p hp
    rw [psEq, vec_deref_val] at hp
    exact i0Names.2.1 p hp
  obtain ⟨terms', -, pre, levelBounds⟩ := terms_param_levels_frame terms termNames psBound levelsRun
  obtain ⟨termLe, levelLe⟩ := terms_prefix_lens terms terms' pre
  refine ⟨⟨fun ind mem => ?_, fun c mem => ?_⟩, ⟨fun n mem => ?_, fun p mem => ?_, fun l mem => levelBounds l mem⟩⟩
  · obtain ⟨tyb, tybMem, h, n, -, ctorsEq, allEq⟩ := typeOf ind mem
    rw [env]
    refine ⟨DeclHandlesIn.grow_bounds termLe levelLe h, n, fun c cm => ?_, fun a am => ?_⟩
    · rw [ctorsEq] at cm
      obtain ⟨cb, cbMem, rfl⟩ := List.mem_map.mp cm
      exact ctorName tyb tybMem cb cbMem
    · rw [allEq] at am
      obtain ⟨tyb', tybMem', rfl⟩ := List.mem_map.mp am
      exact typeName tyb' tybMem'
  · obtain ⟨tyb, tybMem, h, n, induct⟩ := submittedOf c (ordered_ctors_mem lowered.ordered c mem)
    rw [env]
    exact ⟨DeclHandlesIn.grow_bounds termLe levelLe h, n, induct ▸ typeName tyb tybMem⟩
  · rw [namesEq] at mem
    obtain ⟨ind, indMem, rfl⟩ := List.mem_map.mp (by simpa [vec_deref_val] using mem)
    obtain ⟨-, -, -, n, -⟩ := typeOf ind indMem
    rw [env]; exact n.1
  · rw [env]; exact psBound p (by simpa [vec_deref_val] using mem)

/-- Every lowered constructor has `identity = none`, from `ordered_ctors_mem`,
`lowered.submitted`, and `signature_into_decl_ok`. -/
private theorem LoweredBlock.ctors_identity {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) : ∀ c ∈ ctors.val, c.d.identity = none := by
  intro c hc
  have hc0 : c ∈ ctors0.val := ordered_ctors_mem lowered.ordered c hc
  obtain ⟨p, -, hsub⟩ := List.Forall₂.mem_right lowered.submitted c hc0
  exact (signature_into_decl_ok hsub.1).2.2.2.2.2.2.1

/-- Every lowered constructor's field count fits in `U32` (so `≤ 2 ^ 32`), from
`ordered_ctors_mem`, `lowered.submitted`, and the source `U32` field bound. -/
private theorem LoweredBlock.ctors_fields {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) : ∀ c ∈ ctors.val, c.fields.val ≤ 2 ^ 32 := by
  intro c hc
  have hc0 : c ∈ ctors0.val := ordered_ctors_mem lowered.ordered c hc
  obtain ⟨p, -, hsub⟩ := List.Forall₂.mem_right lowered.submitted c hc0
  rw [hsub.2.2.2.2]
  exact Nat.le_of_lt p.2.2.fields.hBounds

/-- The constructor row built from one source constructor at its position in the former's list. -/
private def LoweredCtor (s : parse.Input) (np parent : U32)
    (raw : declaration.Constructor × Nat) (ctor : inductive.Ctor) : Prop :=
  declaration.Signature.into_decl raw.1.signature s .Axiom raw.1.unsafe_ false = .ok (.Ok ctor.d) ∧
  ctor.induct = parent ∧ ctor.index.val = raw.2 ∧ ctor.params.val = np.val ∧
  ctor.fields.val = raw.1.fields.val

/-- One former and its own constructors before the final ordering step. -/
private def LoweredFormer (s : parse.Input) (np : U32) (names : List U32)
    (raw : declaration.Inductive) (group : inductive.Ind × List inductive.Ctor) : Prop :=
  declaration.Signature.into_decl raw.signature s .Axiom raw.unsafe_ false = .ok (.Ok group.1.d) ∧
  group.1.params.val = np.val ∧ group.1.indices.val = raw.indices.val ∧
  group.1.all.val = names ∧
  group.1.ctors.val = raw.constructors.val.map (·.signature.name) ∧
  List.Forall₂ (LoweredCtor s np raw.signature.name) raw.constructors.val.zipIdx group.2

private theorem lowered_group_names {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    (groups.map fun g => g.1.d.name) = source.map (·.signature.name) := by
  induction lowered with
  | nil => rfl
  | cons lowered _ ih =>
    simp only [List.map_cons, (into_decl_ok lowered.1).1, ih]

private theorem lowered_group_ctor_names {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    groups.flatMap (fun g => g.1.ctors.val) = (groups.flatMap Prod.snd).map (·.d.name) := by
  induction lowered with
  | nil => rfl
  | @cons raw group raws groups first others ih =>
    have aligned := List.Forall₂.imp
      (S := fun (pair : declaration.Constructor × Nat) (c : inductive.Ctor) =>
        pair.1.signature.name = c.d.name) (fun _ _ h => (into_decl_ok h.1).1.symm)
      first.2.2.2.2.2
    have groupNames : raw.constructors.val.map (·.signature.name) = group.2.map (·.d.name) := by
      have namesEq : ∀ {xs ys}, List.Forall₂
          (fun (pair : declaration.Constructor × Nat) (c : inductive.Ctor) => pair.1.signature.name = c.d.name) xs ys →
          xs.map (fun p => p.1.signature.name) = ys.map (·.d.name) := by
        intro xs ys h
        induction h with
        | nil => rfl
        | cons h _ ih => simp only [List.map_cons, h, ih]
      have h := namesEq aligned
      change ((raw.constructors.val.zipIdx).map ((·.signature.name) ∘ Prod.fst)) = _ at h
      rw [← List.map_map, List.zipIdx_map_fst] at h
      exact h
    simp only [List.flatMap_cons, List.map_append, first.2.2.2.2.1, groupNames, ih]

private theorem ctor_position_loop_index (c : inductive.Ctor) :
    ∀ (iter out : core.slice.iter.Iter U32) (start : Usize) (found : Option Usize),
      StdModel.positionLoop (core.iter.traits.iterator.IteratorSliceIter U32)
        inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool iter c start =
          .ok (found, out) →
      start.val + (sliceRest iter).length ≤ Usize.max →
      c.d.name ∈ sliceRest iter →
      ∃ k, found = some k ∧ k.val = start.val + (sliceRest iter).idxOf c.d.name := by
  partial_induct StdModel.positionLoop
  intro loop ih iter out start found call fits member
  beta_reduce at call
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest next
  cases h : sliceRest iter with
  | nil => simp [h] at member
  | cons nm ns =>
    rw [h] at head tail
    simp only [List.head?_cons, List.tail_cons] at head tail
    subst o
    obtain ⟨⟨keep, c'⟩, tested, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    simp only [inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at tested
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tested)
    by_cases same : nm = c.d.name
    · simp [same] at call
      refine ⟨start, call.1.symm, ?_⟩
      simp [same]
    · simp only [same, decide_false] at call
      have fits' : start.val + (ns.length + 1) ≤ Usize.max := by simpa [h] using fits
      have inc := Leap.Refinement.Models.usize_wrapping_succ_val start
        (len := start.val + (ns.length + 1)) (by omega) fits'
      have mem' : c.d.name ∈ sliceRest iter' := by
        rw [tail]
        simpa [h, Ne.symm same] using member
      obtain ⟨k, hk, index⟩ := ih iter' out _ found call (by rw [tail, inc]; omega) mem'
      refine ⟨k, hk, ?_⟩
      rw [List.idxOf_cons_ne _ same, index, tail, inc]
      omega

private theorem ctor_position_index {order : Slice U32} {c : inductive.Ctor} {found : Option Usize}
    (call : inductive.ctor_position order c = .ok found) (mem : c.d.name ∈ order.val) :
    ∃ k, found = some k ∧ k.val = order.val.idxOf c.d.name := by
  unfold inductive.ctor_position at call
  simp only [core.slice.Slice.iter, bind_ok] at call
  obtain ⟨⟨o, out⟩, hpos, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective call
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position StdModel.position at hpos
  obtain ⟨k, hk, idx⟩ := ctor_position_loop_index c _ _ _ _ hpos
    (by have h := order.property; simp only [sliceRest, List.drop_zero]; change 0 + _ ≤ _; omega)
    (by simpa [sliceRest] using mem)
  exact ⟨k, hk, by simpa [sliceRest] using idx⟩

private theorem lowered_ctor_keys (order : alloc.vec.Vec U32) :
    ∀ (ctors : List inductive.Ctor) (keys : List (inductive.Ctor × Option Usize))
      (order' : alloc.vec.Vec U32),
      StdModel.mapKeys
        inductive.ordered_ctors.closure.Insts.CoreOpsFunctionFnMutTupleShared1CtorOptionUsize.call_mut
        order ctors = .ok (keys, order') →
      (∀ c ∈ ctors, c.d.name ∈ order.val) →
      keys.map Prod.fst = ctors ∧
        ∀ x ∈ keys, ∃ k, x.2 = some k ∧ k.val = order.val.idxOf x.1.d.name := by
  intro ctors
  induction ctors with
  | nil =>
    intro keys order' call _
    cases Result.ok_injective call
    exact ⟨rfl, by simp⟩
  | cons c cs ih =>
    intro keys order' call valid
    simp only [StdModel.mapKeys] at call
    obtain ⟨⟨i, mid⟩, key, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    unfold inductive.ordered_ctors.closure.Insts.CoreOpsFunctionFnMutTupleShared1CtorOptionUsize.call_mut at key
    obtain ⟨found, pos, key⟩ := Leap.Refinement.Fixpoint.bind_eq_ok key
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective key)
    obtain ⟨⟨rest, last⟩, hrest, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    obtain ⟨firsts, hk⟩ := ih rest last hrest (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [firsts], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have h := ctor_position_index (order := alloc.vec.Vec.deref order) (c := c) pos
        (by simpa [alloc.vec.Vec.deref] using valid c List.mem_cons_self)
      simpa [alloc.vec.Vec.deref] using h
    · exact hk x hx

private theorem insertByKey_append_of_gt {α β : Type} (cmp : β → β → Result Ordering)
    (x : α × β) (xs : List (α × β))
    (h : ∀ y ∈ xs, cmp x.2 y.2 = .ok .gt) :
    StdModel.insertByKey cmp x xs = .ok (xs ++ [x]) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [StdModel.insertByKey, h y List.mem_cons_self, bind_ok,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), List.cons_append]

private theorem insertionSortByKeyGo_of_ordered {α β : Type} (cmp : β → β → Result Ordering)
    (outer inner : List (α × β))
    (ord : List.Pairwise (fun a b => cmp b.2 a.2 = .ok .gt) (outer ++ inner)) :
    StdModel.insertionSortByKeyGo cmp outer inner = .ok (outer ++ inner) := by
  induction inner generalizing outer with
  | nil => simp only [StdModel.insertionSortByKeyGo, List.append_nil]
  | cons x xs ih =>
    have ins := insertByKey_append_of_gt cmp x outer
      (fun y hy => (List.pairwise_append.mp ord).2.2 y hy x List.mem_cons_self)
    simp only [StdModel.insertionSortByKeyGo, ins, bind_ok]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (outer ++ [x]) (by simpa only [List.append_assoc, List.singleton_append] using ord)

private theorem ordered_ctors_sorted_input {inds : Slice inductive.Ind}
    {ctors ordered : alloc.vec.Vec inductive.Ctor}
    (orderMatches : inds.val.flatMap (·.ctors.val) = ctors.val.map (·.d.name))
    (distinct : (ctors.val.map (·.d.name)).Nodup)
    (call : inductive.ordered_ctors inds ctors = .ok (.Ok ordered)) :
    ordered.val = ctors.val := by
  unfold inductive.ordered_ctors at call
  obtain ⟨order, generated, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have orderEq := (ctor_order_val generated).trans orderMatches
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases Result.ok_injective call
  · obtain ⟨b, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases b with
    | false =>
      obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
    | true =>
      simp only [↓reduceIte, lift, alloc.vec.Vec.deref_mut, bind_ok] at call
      obtain ⟨out, sort, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      unfold alloc.slice.Slice.sort_by_key at sort
      obtain ⟨⟨keyed, order'⟩, setKeys, sort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok sort
      obtain ⟨sorted, hsorted, sort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok sort
      have ⟨items, eachKey⟩ := lowered_ctor_keys order _ _ order' setKeys
        (fun c hc => by rw [orderEq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
      change keyed.map Prod.fst = ctors.val at items
      have fit : List.Pairwise (fun a b : inductive.Ctor × Option Usize =>
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp b.2 a.2 = .ok .gt) keyed := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj lt
        obtain ⟨ki, hki, vi⟩ := eachKey keyed[i] (List.getElem_mem hi)
        obtain ⟨kj, hkj, vj⟩ := eachKey keyed[j] (List.getElem_mem hj)
        have hkeyAt : ∀ (n : Nat) (hn : n < keyed.length),
            order.val.idxOf keyed[n].1.d.name = n := by
          intro n hn
          have hm : n < order.val.length := by rw [orderEq, List.length_map, ← items, List.length_map]; exact hn
          have atN : order.val[n] = keyed[n].1.d.name := by
            simp only [orderEq, ← items, List.getElem_map]
          have mem : keyed[n].1.d.name ∈ order.val := atN ▸ List.getElem_mem hm
          have index := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
          exact (List.Nodup.getElem_inj_iff (orderEq.symm ▸ distinct)).mp (index.trans atN.symm)
        rw [hkeyAt i hi] at vi
        rw [hkeyAt j hj] at vj
        rw [hki, hkj]
        change lift (core.cmp.impls.OrdUsize.cmp kj ki) = .ok .gt
        change lift (compare kj.val ki.val) = .ok .gt
        rw [Nat.compare_eq_gt.mpr (by omega : ki.val < kj.val)]
        rfl
      have fixed : StdModel.insertionSortByKey
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp keyed = .ok keyed := by
        cases keyed with
        | nil => rfl
        | cons a rest => exact insertionSortByKeyGo_of_ordered _ ([a]) rest fit
      rw [fixed] at hsorted
      cases Result.ok_injective hsorted
      dsimp only at sort
      split at sort
      · cases Result.ok_injective sort
        simpa only [alloc.vec.Vec.val, Slice.from_val] using items
      · simp at sort

private theorem lowered_parent {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    ∀ g ∈ groups, ∀ c ∈ g.2, c.induct = g.1.d.name := by
  intro g hg c hc
  obtain ⟨raw, _, lower⟩ := List.Forall₂.mem_right lowered _ hg
  obtain ⟨_, _, step⟩ := List.Forall₂.mem_right lower.2.2.2.2.2 _ hc
  exact step.2.1.trans (into_decl_ok lower.1).1.symm

private theorem filter_lowered_group
    (groups : List (inductive.Ind × List inductive.Ctor))
    (distinct : (groups.map (fun g => g.1.d.name)).Nodup)
    (parent : ∀ g ∈ groups, ∀ c ∈ g.2, c.induct = g.1.d.name)
    (g : inductive.Ind × List inductive.Ctor) (mem : g ∈ groups) :
    (groups.flatMap Prod.snd).filter (fun c => c.induct == g.1.d.name) = g.2 := by
  induction groups with
  | nil => cases mem
  | cons first tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | inTail
    · have hself : g.2.filter (fun c => c.induct == g.1.d.name) = g.2 := by
        apply List.filter_eq_self.mpr
        intro c hc
        simp [parent g List.mem_cons_self c hc]
      have hothers : (tail.flatMap Prod.snd).filter (fun c => c.induct == g.1.d.name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        obtain ⟨other, ho, hm⟩ := List.mem_flatMap.mp hc
        have hne : other.1.d.name ≠ g.1.d.name := fun eq =>
          distinct.1 (List.mem_map.mpr ⟨other, ho, eq⟩)
        simp [parent other (List.mem_cons_of_mem _ ho) c hm, hne]
      simp only [List.flatMap_cons, List.filter_append, hself, hothers, List.append_nil]
    · have hne : first.1.d.name ≠ g.1.d.name := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨g, inTail, eq.symm⟩)
      have hfirst : first.2.filter (fun c => c.induct == g.1.d.name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        simp [parent first List.mem_cons_self c hc, hne]
      have rest := ih distinct.2 (fun other ho => parent other (List.mem_cons_of_mem _ ho)) inTail
      simp only [List.flatMap_cons, List.filter_append, hfirst, List.nil_append, rest]

private theorem lowered_ctors_denote {s after : parse.Input}
    {np nm : U32} (phys : DenotationArenasOK s) (grow : ArenasExtend s after) :
    ∀ (raw : List declaration.Constructor) (ctors : List inductive.Ctor) (offset : Nat),
      List.Forall₂ (LoweredCtor s np nm) (raw.zipIdx offset) ctors →
      ∃ models,
        List.Forall₂ (DenotesCtorDecl s) raw models ∧
        List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
          DenotesSig after p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
          p.1.induct = nm ∧ p.1.index.val = p.2 ∧ p.1.params.val = np.val ∧
          p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
          (ctors.zipIdx offset) models := by
  intro raw
  induction raw with
  | nil =>
    intro ctors offset lower
    cases lower
    exact ⟨[], .nil, .nil⟩
  | cons src srcs ih =>
    intro ctors offset lower
    rw [List.zipIdx_cons] at lower
    cases lower with
    | @cons _ ctor _ rest step tail =>
      obtain ⟨sig, rawDen, den, nodup, _, safe, part, _⟩ := into_decl_denotes_of_arenas phys step.1
      obtain ⟨models, rawModels, ctorModels⟩ := ih rest (offset + 1) tail
      refine ⟨⟨sig, src.fields.val, src.unsafe_⟩ :: models, .cons ⟨rawDen, rfl, rfl⟩ rawModels, ?_⟩
      rw [List.zipIdx_cons]
      exact .cons ⟨den.mono grow, nodup, part, step.2.1, step.2.2.1, step.2.2.2.1,
        step.2.2.2.2, safe⟩ ctorModels

private theorem lowered_formers_denote {s after : parse.Input}
    {np : U32} {names : List U32}
    (phys : DenotationArenasOK s) (grow : ArenasExtend s after)
    (ctors : List inductive.Ctor) :
    ∀ (source : List declaration.Inductive) (groups : List (inductive.Ind × List inductive.Ctor)),
      List.Forall₂ (LoweredFormer s np names) source groups →
      (∀ g ∈ groups, (ctors.filter (fun c => c.induct == g.1.d.name)) = g.2) →
      ∃ models,
        List.Forall₂ (DenotesIndDecl s) source models ∧
        List.Forall₂ (fun (ind : inductive.Ind) (t : Model.IndDecl) =>
          DenotesSig after ind.d t.sig ∧ ind.d.params.val.Nodup ∧ ind.d.«partial» = false ∧
          ind.all.val = names ∧ ind.ctors.val = (ctors.filter (fun c => c.induct == ind.d.name)).map (·.d.name) ∧
          ind.params.val = np.val ∧ ind.indices.val = t.indices ∧ ind.d.unsafe_ = t.unsafeFlag ∧
          List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
            DenotesSig after p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
            p.1.induct = ind.d.name ∧ p.1.index.val = p.2 ∧ p.1.params.val = np.val ∧
            p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
            ((ctors.filter (fun c => c.induct == ind.d.name)).zipIdx) t.ctors)
          (groups.map Prod.fst) models := by
  intro source groups lower
  induction lower with
  | nil => intro _; exact ⟨[], .nil, .nil⟩
  | @cons raw g src gs h tail ih =>
    intro filtering
    obtain ⟨sig, rawDen, den, nodup, _, safe, part, _⟩ := into_decl_denotes_of_arenas phys h.1
    have nameEq := (into_decl_ok h.1).1
    obtain ⟨ctorsModel, rawCtors, ctorDen⟩ := lowered_ctors_denote phys grow _ _ 0 h.2.2.2.2.2
    have ctorNames := lowered_group_ctor_names
      (List.Forall₂.cons h (List.Forall₂.nil : List.Forall₂ (LoweredFormer s np names) ([]) ([])))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ctorNames
    have same := filtering g List.mem_cons_self
    obtain ⟨rest, rawRest, denRest⟩ := ih (fun other ho => filtering other (List.mem_cons_of_mem _ ho))
    refine ⟨⟨sig, raw.indices.val, ctorsModel, raw.unsafe_⟩ :: rest,
      .cons ⟨rawDen, rfl, rawCtors, rfl⟩ rawRest, .cons ?_ denRest⟩
    refine ⟨den.mono grow, nodup, part, h.2.2.2.1, ?_, h.2.1, h.2.2.1, safe, ?_⟩
    · rw [same]; exact ctorNames
    · rw [same, nameEq]; exact ctorDen

/-- Split the submission at the constructor count of each source former. -/
private theorem lowered_submission_groups {s : parse.Input} {np : U32} {names : List U32}
    {types : List declaration.Inductive} {inds : List inductive.Ind} {ctors : List inductive.Ctor}
    (typesRun : List.Forall₂ (LoweredInd s np names) types inds)
    (submitted : List.Forall₂ (LoweredSubmitted s np) (submittedOf types) ctors) :
    ∃ groups, List.Forall₂ (LoweredFormer s np names) types groups ∧
      groups.map Prod.fst = inds ∧ groups.flatMap Prod.snd = ctors := by
  induction typesRun generalizing ctors with
  | nil =>
    cases submitted
    exact ⟨[], .nil, rfl, rfl⟩
  | @cons raw ind types inds step _ ih =>
    unfold submittedOf at submitted
    rw [List.flatMap_cons] at submitted
    obtain ⟨cs, rest, rfl, first, tail⟩ := forall₂_append_left_inv submitted
    rw [List.forall₂_map_left_iff] at first
    obtain ⟨gs, other, rfl, rfl⟩ := ih tail
    exact ⟨(ind, cs) :: gs, .cons ⟨step.1, step.2.1, step.2.2.1, step.2.2.2.2.2.2.2,
      step.2.2.2.1, first⟩ other, rfl, rfl⟩

/-- Distinct names make the submitted family order stable under sorting and recover each group by filtering. -/
private theorem LoweredBlock.group_order {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s)
    (hdistinct : (blockNames inds.val ctors.val List.nil).Nodup) :
    ∃ groups, List.Forall₂ (LoweredFormer s₀ block.params header.names.val) block.types.val groups ∧
      groups.map Prod.fst = inds.val ∧ groups.flatMap Prod.snd = ctors.val ∧
      ∀ g ∈ groups, ctors.val.filter (fun c => c.induct == g.1.d.name) = g.2 := by
  obtain ⟨gs, rel, hi, hc⟩ := lowered_submission_groups
    (names := block.types.val.map (fun t : declaration.Inductive => t.signature.name))
    (types := block.types.val) (inds := inds.val) (ctors := ctors0.val)
    (np := block.params) (s := s₀) lowered.types lowered.submitted
  have hn := (block_header_ok lowered.header).1
  rw [vec_deref_val, ← hi, List.map_map] at hn
  have names : header.names.val = block.types.val.map (·.signature.name) :=
    hn.trans (lowered_group_names rel)
  simp only [blockNames, List.map_nil, List.append_nil, List.nodup_append] at hdistinct
  have orderEq : (alloc.vec.Vec.deref inds).val.flatMap (·.ctors.val) = ctors0.val.map (·.d.name) := by
    rw [vec_deref_val, ← hi, ← hc, List.flatMap_map]
    exact lowered_group_ctor_names rel
  have distinct := ((ordered_ctors_ok lowered.ordered).1.map (·.d.name)).nodup_iff.mp hdistinct.2.1
  have sorted := ordered_ctors_sorted_input orderEq distinct lowered.ordered
  have formerDistinct := hdistinct.1
  rw [← hi, List.map_map] at formerDistinct
  rw [names, sorted, ← hc]
  exact ⟨gs, rel, hi, rfl, filter_lowered_group gs formerDistinct (lowered_parent rel)⟩

/-- On acceptance, distinctness of the reserved block names together with the lowering records
and `ordered_ctors` sort equation yields the model block, its denotation at `s₀` and `s`, and `CtorsFamilyMajor`. -/
private theorem LoweredBlock.denotes {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {block : declaration.InductiveBlock} {inds : alloc.vec.Vec inductive.Ind}
    {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin₀ : BlockInputNeutral s₀ k g rows) (lowered : LoweredBlock s₀ block inds ctors0 ctors header s)
    (shape : s = { s₀ with t := s.t })
    (hdistinct : (blockNames inds.val ctors.val List.nil).Nodup) :
    ∃ b : Model.BlockDecl, DenotesInductiveBlock s₀ block b ∧ DenotesBlockInputs s inds.val ctors.val header b ∧
      CtorsFamilyMajor inds.val ctors.val := by
  obtain ⟨gs, rel, hi, hc, filtering⟩ := lowered.group_order hdistinct
  obtain ⟨names, i₀, first, np, ps, levels, -⟩ := block_header_ok lowered.header
  rw [vec_deref_val] at names first
  obtain ⟨raw, -, step⟩ := List.Forall₂.mem_right lowered.types _ (List.mem_of_getElem? first)
  obtain ⟨-, bounds, -, nodup, -⟩ := lowered_axiom_bounds hin₀.store.keys hin₀.store.terms step.1
  have psBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s₀.env.names := by
    rw [vec_deref_val, ps]
    exact bounds.2.1
  have grow := (hin₀.param_levels psBound levels).2.1
  rw [← shape] at grow
  have arenas : DenotationArenasOK s₀ := ⟨hin₀.store.keys, hin₀.store.terms, hin₀.store.termNames⟩
  obtain ⟨models, den, inputs⟩ := lowered_formers_denote arenas grow ctors.val _ _ rel filtering
  rw [hi] at inputs
  refine ⟨⟨block.params.val, models⟩, ⟨rfl, den⟩,
    ⟨?_, ?_, names, ?_, ?_, ?_, ?_, ?_, inputs⟩, ?_⟩
  · intro empty
    simp [empty] at first
  · rw [np]; exact step.2.1
  · rw [ps]; exact nodup
  · intro i rest eq
    rw [eq, List.getElem?_cons_zero] at first
    rw [ps, Option.some.inj first]
  · have cells := (terms_param_levels_cells levels hin₀.store.terms.levels).flip
    rwa [vec_deref_val] at cells
  · intro c mem
    rw [← hc] at mem
    obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp mem
    rw [names, ← hi, List.map_map, lowered_parent rel g hg c hm]
    exact List.mem_map_of_mem hg
  · obtain ⟨perm, -, len⟩ := ordered_ctors_ok lowered.ordered
    rw [vec_deref_val, List.length_flatMap] at len
    exact perm.length_eq.trans len.symm
  · unfold CtorsFamilyMajor
    rw [← hi, List.flatMap_map]
    exact hc.symm.trans (List.flatMap_congr fun g hg => (filtering g hg).symm)

/-- An accepting generated `check_block_with_store` run (`.Generated`) splits into the
actual sub-runs of its stages, on consecutive segments of the cursor, in the order of `inductive.rs:774-819`. The
stage bodies are kept as runs: the front stages, `install_inductive_metadata` and `validate_all` never poll and are
source calls through their transfers, while `generate_nested` reaches the cancellation poll. -/
private theorem check_block_with_store_accepted_runs {cfg : limits.Config} {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {q rest : Cursor pureSignature}
    (hrun : (Twin.Body.Kernel.inductive.check_block_with_store s cfg checks inds ctors header .Generated).eval
      (Twin.Body.Kernel.inductive.check_block_with_store s cfg checks inds ctors header .Generated).entry q =
        .ok ((.Ok (), s', checks'), rest)) :
    ∃ (first : inductive.Ind) (input1 input3 input4 input5 : parse.Input) (used : NameSet)
      (recnames : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize)
      (result : U32) (idx : alloc.vec.Vec U32) (used' : NameSet) (recs : Slice inductive.Rec)
      (q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ : Cursor pureSignature),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice inductive.Ind) inds 0#usize = .ok first ∧
      lift (Array.to_slice (Std.Array.empty inductive.Rec)) = .ok recs ∧
      (Twin.Body.Kernel.inductive.check_block_closed s inds.deref ctors.deref .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_closed s inds.deref ctors.deref .Generated).entry q =
          .ok (.Ok (), q₁) ∧
      (Twin.Body.Kernel.inductive.check_block_literals s inds.deref ctors.deref .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_literals s inds.deref ctors.deref .Generated).entry q₁ =
          .ok ((.Ok (), input1), q₂) ∧
      (Twin.Body.Kernel.inductive.reserve_names input1 inds.deref ctors.deref recs).eval
        (Twin.Body.Kernel.inductive.reserve_names input1 inds.deref ctors.deref recs).entry q₂ =
          .ok (.Ok used, q₃) ∧
      inductive.check_ind_metadata inds.deref header.np header.ps.deref header.names.deref first.d.unsafe_ =
        .ok (.Ok ()) ∧
      (Twin.Body.Kernel.inductive.check_ctor_params input1 ctors.deref header.ps.deref header.np header.names.deref
          header.levels.deref first.d.unsafe_).eval
        (Twin.Body.Kernel.inductive.check_ctor_params input1 ctors.deref header.ps.deref header.np header.names.deref
          header.levels.deref first.d.unsafe_).entry q₃ = .ok (.Ok (), q₄) ∧
      (Twin.Body.Kernel.inductive.reject_block_nested_names input1 inds.deref ctors.deref).eval
        (Twin.Body.Kernel.inductive.reject_block_nested_names input1 inds.deref ctors.deref).entry q₄ =
          .ok (.Ok (), q₅) ∧
      (Twin.Body.Kernel.inductive.reserved_recursor_names input1 header.names.deref).eval
        (Twin.Body.Kernel.inductive.reserved_recursor_names input1 header.names.deref).entry q₅ =
          .ok ((recnames, input3), q₆) ∧
      (Twin.Body.Kernel.inductive.check_recursor_names input3 recnames.deref header.names.deref ctors.deref).eval
        (Twin.Body.Kernel.inductive.check_recursor_names input3 recnames.deref header.names.deref ctors.deref).entry
          q₆ = .ok (.Ok (), q₇) ∧
      (Twin.Body.Kernel.inductive.generate_nested input3 cfg checks inds.deref ctors.deref recnames.deref
          .Generated).eval
        (Twin.Body.Kernel.inductive.generate_nested input3 cfg checks inds.deref ctors.deref recnames.deref
          .Generated).entry q₇ =
          .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), input4, checks'), q₈) ∧
      inductive.check_block_with_store_loop { slice := generated.slice, i := 0 } used = .ok used' ∧
      (Twin.Body.Kernel.inductive.install_inductive_metadata input4 inds.deref recursive reflexive nested result
          idx.deref).eval
        (Twin.Body.Kernel.inductive.install_inductive_metadata input4 inds.deref recursive reflexive nested result
          idx.deref).entry q₈ = .ok (input5, q₉) ∧
      (Twin.Body.Kernel.inductive.validate_all input5 used').eval
        (Twin.Body.Kernel.inductive.validate_all input5 used').entry q₉ = .ok ((.Ok (), s'), rest) := by
  rw [Twin.Body.Kernel.inductive.check_block_with_store.eq_body] at hrun
  obtain ⟨rClosed, q₁, closed, hrun⟩ := body_bind_ok hrun
  cases rClosed with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, q₂, lit, hrun⟩ := body_bind_ok hrun
  cases rLit with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨s4, q₃, front, hrun⟩ := body_bind_ok hrun
  obtain ⟨recs, hrecs, front⟩ := body_bind_lift_ok front
  obtain ⟨rNames, q₃', names, front⟩ := body_bind_ok front
  obtain ⟨hs4, hq₃⟩ := body_lift_ok front
  subst hq₃
  cases rNames with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at hrun
  obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨rMeta, hmeta, hrun⟩ := body_bind_lift_ok hrun
  cases rMeta with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨rParams, q₄, params, hrun⟩ := body_bind_ok hrun
  cases rParams with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨rNested, q₅, noNested, hrun⟩ := body_bind_ok hrun
  cases rNested with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨recnames, input3⟩, q₆, recRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨rRec, q₇, validRec, hrun⟩ := body_bind_ok hrun
  cases rRec with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨answer, input4, outChecks⟩, q₈, generate, hrun⟩ := body_bind_ok hrun
  cases answer with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok package =>
  obtain ⟨generated, recursive, reflexive, nested, result, idx⟩ := package
  dsimp only at hrun
  obtain ⟨iter, startIter, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨used', extend, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨input5, q₉, install, hrun⟩ := body_bind_ok hrun
  obtain ⟨⟨answer, out⟩, q₁₀, validate, hrun⟩ := body_bind_ok hrun
  obtain ⟨mapped, q₁₁, map, hrun⟩ := body_bind_ok hrun
  obtain ⟨h, hq⟩ := body_lift_ok hrun
  subst hq
  cases Result.ok_injective h
  cases answer with
  | Err _ =>
    obtain ⟨_, _, _, map⟩ := body_bind_ok map
    obtain ⟨h, -⟩ := body_lift_ok map; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨h, hq⟩ := body_lift_ok map
  subst hq
  cases Result.ok_injective h
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at startIter
  cases Result.ok_injective startIter
  exact ⟨first, input1, input3, input4, input5, used, recnames, generated, recursive, reflexive, nested, result,
    idx, used', recs, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, hfirst, hrecs, closed, lit,
    names, hmeta, params, noNested, recRun, validRec, generate, extend, install, validate⟩

private theorem declNamesIn_mono_bound {n m : Nat} {d : env.Decl} (hd : DeclNamesIn n d) (hle : n ≤ m) :
    DeclNamesIn m d := by
  refine ⟨hd.1.trans_le hle, fun p hp => (hd.2.1 p hp).trans_le hle, ?_⟩
  have hk := hd.2.2
  cases hkind : d.kind with
  | Inductive _ _ cs _ _ _ al _ _ =>
    rw [hkind] at hk; exact ⟨fun c hc => (hk.1 c hc).trans_le hle, fun x hx => (hk.2 x hx).trans_le hle⟩
  | Constructor _ _ _ => rw [hkind] at hk; exact hk.trans_le hle
  | Recursor _ _ _ _ rs _ _ =>
    rw [hkind] at hk; exact ⟨hk.1.trans_le hle, fun r hr => (hk.2 r hr).trans_le hle⟩
  | _ => trivial

private theorem nestedWF_grow_bounds {a b : parse.Input} {nst : inductive.Nested}
    (hn : NestedWF nst a) (htA : TermsPhysOK a.t) (htB : TermsPhysOK b.t)
    (hnA : ArenaWF a.env.names) (hnB : ArenaWF b.env.names) (hgrow : ArenasExtend a b) :
    NestedWF nst b := by
  have hnsLe := arenaLen_le_of_extends hnA hnB hgrow.2.2.2.2.1
  have htmLe := arenaLen_le_of_extends htA.store.terms.store.packed htB.store.terms.store.packed hgrow.2.2.1.packed
  have hlvLe := arenaLen_le_of_extends htA.levels.mem htB.levels.mem hgrow.2.2.2.1
  exact
    { terms :=
        { locals := fun p hp => ⟨(hn.terms.locals p hp).1.trans_le htmLe, fun v hv => ((hn.terms.locals p hp).2 v hv).trans_le htmLe⟩
          params := fun p hp => (hn.terms.params p hp).trans_le htmLe
          levels := fun l hl => (hn.terms.levels l hl).trans_le hlvLe
          inds := fun i hi => declHandlesIn_of_prefix (hn.terms.inds i hi) htA htB hgrow.1
          ctors := fun c hc => declHandlesIn_of_prefix (hn.terms.ctors c hc) htA htB hgrow.1
          mapping := fun p hp => (hn.terms.mapping p hp).trans_le htmLe
          groups := hn.terms.groups
          replaced := fun p hp => ⟨(hn.terms.replaced p hp).1.trans_le htmLe, (hn.terms.replaced p hp).2.trans_le htmLe⟩ }
      noLocalNames := hn.noLocalNames
      ps := fun p hp => (hn.ps p hp).trans_le hnsLe
      inds := fun i hi => ⟨declNamesIn_mono_bound (hn.inds i hi).1 hnsLe,
        ⟨fun c hc => ((hn.inds i hi).2.1 c hc).trans_le hnsLe, fun x hx => ((hn.inds i hi).2.2 x hx).trans_le hnsLe⟩⟩
      indNames := fun n hn' => (hn.indNames n hn').trans_le hnsLe
      ctors := fun c hc => ⟨declNamesIn_mono_bound (hn.ctors c hc).1 hnsLe, (hn.ctors c hc).2.trans_le hnsLe⟩
      mappingNames := fun p hp => (hn.mappingNames p hp).trans_le hnsLe
      ctorMapping := fun p hp => ⟨(hn.ctorMapping p hp).1.trans_le hnsLe,
        (hn.ctorMapping p hp).2.1.trans_le hnsLe, (hn.ctorMapping p hp).2.2.trans_le hnsLe⟩
      skipNames := fun x hx => (hn.skipNames x hx).trans_le hnsLe }

private theorem reset_keeping_verdicts_universes {st st' : nbe.Store}
    (h : nbe.Store.reset_keeping_verdicts st = .ok st') :
    ArenaWF st'.u.levels ∧ Layered.Nbe.LevelMapFlatOK st'.u := by
  unfold nbe.Store.reset_keeping_verdicts at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨fresh, hfresh, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  have hu0 := Layered.Stateful.EvalPollSim.store_default_universes hfresh
  exact ⟨(Layered.Nbe.Physical.universes_default_spec hu0).1.mem, Layered.Nbe.universes_default_uFlat hu0⟩

private noncomputable abbrev mapErrBody (f : error_ast.Error error.Diagnostic → Body pureSignature (error_ast.Error error.Diagnostic))
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) :
    Body pureSignature (core.result.Result Unit (error_ast.Error error.Diagnostic)) :=
  core.result.Result.casesOn (motive := fun _ => Body pureSignature (core.result.Result Unit (error_ast.Error error.Diagnostic))) r
    (fun a => Body.lift (Result.ok (core.result.Result.Ok a)))
    (fun e => (f e).bind fun mapped => Body.lift (Result.ok (core.result.Result.Err mapped)))

private noncomputable abbrev postDepsBody (cfg : limits.Config) (input9 : parse.Input) (checks6 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (restored : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nnested : Usize)
    (result : U32) (index_levels : alloc.vec.Vec U32) :
    Body pureSignature
      (core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
        (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) :=
  (Body.lift (inductive.without_rules restored.deref)).bind fun v =>
    (Twin.Body.Kernel.inductive.declare input9 v.deref).bind fun a10 =>
      (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a10.2, inds, ctors, restored) e) a10.1).bind fun r17 =>
        core.result.Result.casesOn r17
          (fun _ =>
            (Twin.Body.Kernel.inductive.check_all_restored a10.2 cfg checks6 restored.deref).bind fun a11 =>
              (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a11.2.1, inds, ctors, restored) e) a11.1).bind fun r19 =>
                core.result.Result.casesOn r19
                  (fun _ =>
                    (Twin.Body.Kernel.inductive.check_computation_rules a11.2.1 cfg a11.2.2 restored.deref).bind fun a12 =>
                      (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a12.2.1, inds, ctors, restored) e) a12.1).bind fun r21 =>
                        core.result.Result.casesOn r21
                          (fun _ =>
                            (Twin.Body.Kernel.inductive.install_rules a12.2.1 a12.2.2 restored.deref).bind fun a13 =>
                              Body.lift (Result.ok (core.result.Result.Ok (restored, recursive, reflexive, nnested, result, index_levels), a13.1, a13.2)))
                          (fun e => Body.lift (Result.ok (core.result.Result.Err e, a12.2.1, a12.2.2))))
                  (fun e => Body.lift (Result.ok (core.result.Result.Err e, a11.2.1, a11.2.2))))
          (fun e => Body.lift (Result.ok (core.result.Result.Err e, a10.2, checks6)))

private theorem generate_nested_post_deps_twin {cfg : limits.Config} {s₀ input4 input9 s' : parse.Input}
    {checks3 checks6 checks' : nbe.Store} {g : RepGhost} {rows : List Model.Row}
    {rows9 : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {restored : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nnested : Usize} {result : U32} {index_levels : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage4 : BlockStageCore s₀ g rows List.nil input4 checks3)
    (hcore9 : NeutralFailCore s₀ input9 g rows) (hphys9 : RepStoreCore input9 rows9)
    (hpackTo9 : BlockPackedFrame s₀ input9) (htrack9 : CacheTracked input9)
    (hviews9 : BlockViewReads input9)
    (hchk9 : StorePhysOK checks6 input9.t.scope input9.env.names)
    (hL6 : ArenaWF checks6.u.levels) (hM6 : Layered.Nbe.LevelMapFlatOK checks6.u)
    (hgrow49 : ArenasExtend input4 input9)
    (hform9 : ∀ ind ∈ inds.val, ∃ x, rows9 ind.d.«name» = some x)
    (hkept9 : ∀ n d, g.rows n = some d → rows9 n = some d)
    (hres4 : result.val < arenaLen input4.t.u.levels)
    (hidx4 : ∀ lv ∈ index_levels.val, lv.val < arenaLen input4.t.u.levels)
    (hrecs4 : ∀ d ∈ restored.val, DeclNamesIn (arenaLen input4.env.names) d ∧ DeclHandlesIn input4.t d ∧
      (∀ str, d.kind ≠ .Quot str) ∧ ∀ row ∈ rows, ¬ DenotesName input4 d.name row.name)
    (leg10m : AllReplies (LegalReply pureClosures o) q)
    (hrun : (postDepsBody cfg input9 checks6 inds ctors restored recursive reflexive nnested result index_levels).eval
      (postDepsBody cfg input9 checks6 inds ctors restored recursive reflexive nnested result index_levels).entry q =
        .ok ((r, s', checks'), rest)) :
    ArenasExtend input9 s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      CacheTracked s' ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x)) ∧
      (∀ n d, g.rows n = some d → lookupDeclInMap s'.env.decls n = .ok (some d)) ∧
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  dsimp only [postDepsBody, mapErrBody] at hrun
  obtain ⟨bare, hwr, hrun⟩ := body_bind_lift_ok hrun
  have hbareVal : bare.val = restored.val.map clearRules := by
    simpa [vec_deref_val] using without_rules_val hwr
  have hbounds : ∀ (finish : parse.Input) {rowsFn : U32 → Option env.Decl},
      RepStoreCore finish rowsFn → ArenasExtend input4 finish →
      ∀ d ∈ (alloc.vec.Vec.deref restored).val,
        DeclNamesIn (arenaLen finish.env.names) d ∧ DeclHandlesIn finish.t d ∧
        ∀ str, d.kind ≠ .Quot str := fun finish _ phys grow d hd => by
    have hm : d ∈ restored.val := by simpa [vec_deref_val] using hd
    obtain ⟨dn, dt, nq, _⟩ := hrecs4 d hm
    exact ⟨declNamesIn_mono_bound dn (arenaLen_le_of_extends hstage4.store.keys.tables.1 phys.keys.tables.1 grow.2.2.2.2.1),
      DeclHandlesIn.grow_bounds
        (arenaLen_le_of_extends hstage4.store.terms.store.terms.store.packed phys.terms.store.terms.store.packed grow.2.2.1.packed)
        (arenaLen_le_of_extends hstage4.store.terms.levels.mem phys.terms.levels.mem grow.2.2.2.1) dt, nq⟩
  obtain ⟨⟨r16, input10⟩, _, dRecRun, hrun⟩ := body_bind_ok hrun
  have hdRecSrc := Leap.Host.Transfer.inductive.declare_src hphys9.keys.tables.1 hphys9.nameMap hphys9.declMap
    hviews9.closures leg10m dRecRun
  obtain ⟨_, preDRec⟩ := body_prefix _ _ dRecRun
  have leg11 := allReplies_suffix (preDRec ▸ leg10m)
  obtain ⟨hgrow10, ht10, hn10, hcore10, hpack10⟩ := declare_recs_failed_core hcore9
    (recs := alloc.vec.Vec.deref bare) (fun d hd => by
      rw [vec_deref_val, hbareVal, List.mem_map] at hd
      obtain ⟨d0, hd0, rfl⟩ := hd
      exact clearRules_bounds (hbounds input9 hphys9 hgrow49 d0 (by simpa [vec_deref_val] using hd0))) hdRecSrc
  have hpackTo10 := hpackTo9.trans hpack10
  obtain ⟨r17, _, mapDRecRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preMapDRec⟩ := body_prefix _ _ mapDRecRun
  have leg11m := allReplies_suffix (preMapDRec ▸ leg11)
  cases r16 with
  | Err _ =>
    obtain ⟨_, _, _, mapDRecRun⟩ := body_bind_ok mapDRecRun
    cases Result.ok_injective (body_lift_ok mapDRecRun).1
    obtain ⟨hret, _⟩ := body_lift_ok hrun
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨hgrow10, hcore10, hpackTo10, fun _ _ _ _ _ _ hc => by cases hc⟩
  | Ok u16 =>
    cases u16
    cases Result.ok_injective (body_lift_ok mapDRecRun).1
    obtain ⟨rows10, hphys10, _⟩ := hcore10.table
    have htrack10 := declare_trackP cacheTracked_trackPred hdRecSrc htrack9
    have hchk10 : StorePhysOK checks6 input10.t.scope input10.env.names := by rwa [ht10, hn10]
    have hfresh10 : ∀ n d, rows9 n = some d → n ∉ (alloc.vec.Vec.deref restored).val.map (·.name) := by
      have habs := declare_rows_new_names hphys9.envRows hdRecSrc
      simpa only [vec_deref_val, hbareVal, List.map_map, Function.comp_def, clearRules_name] using habs
    obtain ⟨rows10e, htab10e, hkeep10e⟩ := declare_rows_existing_rows hphys9.envRows hdRecSrc
    have hbase10 : input10.base_verdicts = input9.base_verdicts := declare_recs_base hphys9.envRows hdRecSrc
    have hgrow410 := hgrow49.trans hgrow10
    -- Step 14: check_all_restored
    obtain ⟨⟨r18, input11, checks7⟩, _, carRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨hsh11, hgrow11, hphys11, hpack11, hchk11, hL7, hM7⟩ :=
      check_all_restored_twin_frame hphys10 htrack10
        (fun d hd => (hbounds input10 hphys10 hgrow410 d hd).1)
        hchk10 hL6 hM6 leg11m carRun
    have hcore11 := hcore10.of_terms_growth hphys11 (by rw [hsh11]) (by rw [hsh11]) hgrow11
    obtain ⟨_, preCar⟩ := body_prefix _ _ carRun
    have leg12 := allReplies_suffix (preCar ▸ leg11m)
    have hgrow911 := hgrow10.trans hgrow11
    have hpackTo11 := hpackTo10.trans hpack11
    obtain ⟨r19, _, mapCarRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, preMapCar⟩ := body_prefix _ _ mapCarRun
    have leg12m := allReplies_suffix (preMapCar ▸ leg12)
    cases r18 with
    | Err _ =>
      obtain ⟨_, _, _, mapCarRun⟩ := body_bind_ok mapCarRun
      cases Result.ok_injective (body_lift_ok mapCarRun).1
      obtain ⟨hret, _⟩ := body_lift_ok hrun
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow911, hcore11, hpackTo11, fun _ _ _ _ _ _ hc => by cases hc⟩
    | Ok u18 =>
      cases u18
      cases Result.ok_injective (body_lift_ok mapCarRun).1
      have htrack11 : CacheTracked input11 := htrack10.congr (by rw [hsh11]) (by rw [hsh11]) (by rw [hsh11]) (by rw [hsh11])
      have hgrow411 := hgrow410.trans hgrow11
      -- Step 15: check_computation_rules
      obtain ⟨⟨r20, input12, checks8⟩, _, ccrRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨hsh12, hgrow12, hphys12, hpack12, _⟩ :=
        check_computation_rules_twin_frame hphys11 htrack11
          (fun d hd => ⟨(hbounds input11 hphys11 hgrow411 d hd).2.1, (hbounds input11 hphys11 hgrow411 d hd).1⟩)
          hchk11 hL7 hM7 leg12m ccrRun
      have hcore12 := hcore11.of_terms_growth hphys12 (by rw [hsh12]) (by rw [hsh12]) hgrow12
      obtain ⟨_, preCcr⟩ := body_prefix _ _ ccrRun
      have leg13 := allReplies_suffix (preCcr ▸ leg12m)
      have hgrow912 := hgrow911.trans hgrow12
      have hpackTo12 := hpackTo11.trans hpack12
      obtain ⟨r21, _, mapCcrRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, preMapCcr⟩ := body_prefix _ _ mapCcrRun
      have leg13m := allReplies_suffix (preMapCcr ▸ leg13)
      cases r20 with
      | Err _ =>
        obtain ⟨_, _, _, mapCcrRun⟩ := body_bind_ok mapCcrRun
        cases Result.ok_injective (body_lift_ok mapCcrRun).1
        obtain ⟨hret, _⟩ := body_lift_ok hrun
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨hgrow912, hcore12, hpackTo12, fun _ _ _ _ _ _ hc => by cases hc⟩
      | Ok u20 =>
        cases u20
        cases Result.ok_injective (body_lift_ok mapCcrRun).1
        have hgrow412 := hgrow411.trans hgrow12
        -- Step 16: install_rules
        obtain ⟨⟨input13, checks9⟩, _, irRun, hrun⟩ := body_bind_ok hrun
        have hir := Leap.Host.Transfer.inductive.install_rules_src hphys12.declMap leg13m irRun
        obtain ⟨hret, _⟩ := body_lift_ok hrun
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        have henv1012 : input12.env = input10.env := by
          rw [show input12.env = input11.env by rw [hsh12], show input11.env = input10.env by rw [hsh11]]
        obtain ⟨hgrow13, hcore13, hpack13, _⟩ := install_rules_failed_core hcore12 hcore9.caches hphys9.envRows
          (by rw [show input12.base_verdicts = input11.base_verdicts by rw [hsh12],
            show input11.base_verdicts = input10.base_verdicts by rw [hsh11]]; exact hbase10)
          (hgrow10.trans (hgrow11.trans hgrow12))
          (fun n d hv => by rw [henv1012, htab10e.map, hkeep10e n d hv]) hfresh10
          (fun d hd => ⟨(hbounds input12 hphys12 hgrow412 d hd).2.1,
            (hbounds input12 hphys12 hgrow412 d hd).1, (hbounds input12 hphys12 hgrow412 d hd).2.2⟩)
          (fun d hd => fresh_names_extend (hrecs4 d (by simpa [vec_deref_val] using hd)).2.2.2
            hstage4.store.keys (hrecs4 d (by simpa [vec_deref_val] using hd)).1.1 hgrow412) hir
        have htrack12 : CacheTracked input12 := htrack11.congr (by rw [hsh12]) (by rw [hsh12]) (by rw [hsh12]) (by rw [hsh12])
        have hpres12 : ∀ d ∈ (alloc.vec.Vec.deref restored).val, ∃ x, lookupDeclInMap input12.env.decls d.name = .ok (some x) := by
          obtain ⟨rowsP, htabP, hpresP⟩ := declare_present hdRecSrc hphys9.envRows
          intro d hd
          have hmem : clearRules d ∈ (alloc.vec.Vec.deref bare).val := by
            rw [vec_deref_val, hbareVal]; exact List.mem_map_of_mem (by simpa [vec_deref_val] using hd)
          have hsome := hpresP (clearRules d) hmem
          cases hrow : rowsP (clearRules d).name with
          | none => simp [hrow] at hsome
          | some x =>
            exact ⟨x, by rw [henv1012, htabP.map]; simpa [clearRules_name] using congrArg Result.ok hrow⟩
        have htrack13 : CacheTracked input13 := install_rules_trackP cacheTracked_trackPred hir htrack12 hpres12
        have htab12 : EnvRows input12.env rows10e := by rw [henv1012]; exact htab10e
        refine ⟨hgrow912.trans hgrow13, hcore13, hpackTo12.trans hpack13, ?_⟩
        intro recs' rec' refl' nst' res' idx' hok
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨rows13, hphys13, _⟩ := hcore13.table
        have hgrow413 := hgrow412.trans hgrow13
        have hlv413 := arenaLen_le_of_extends hstage4.store.terms.levels.mem hphys13.terms.levels.mem hgrow413.2.2.2.1
        refine ⟨htrack13, ?_, ?_, ?_, hres4.trans_le hlv413, fun lv hlv => (hidx4 lv hlv).trans_le hlv413⟩
        · intro ind hi
          obtain ⟨x, hx9⟩ := hform9 ind hi
          exact ⟨x, install_rules_lookup htab12 (hkeep10e _ _ hx9) (hfresh10 _ _ hx9) hir⟩
        · intro n d hg
          have h9 := hkept9 n d hg
          exact install_rules_lookup htab12 (hkeep10e _ _ h9) (hfresh10 _ _ h9) hir
        · intro d hd
          have hb := hbounds input13 hphys13 hgrow413 d (by simpa [vec_deref_val] using hd)
          exact ⟨hb.1, hb.2.1⟩

private noncomputable abbrev postZeroRankBody (cfg : limits.Config) (input5 : parse.Input) (checks3 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (nst2 : inductive.Nested)
    (restored : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nnested : Usize)
    (result : U32) (index_levels : alloc.vec.Vec U32) :
    Body pureSignature
      (core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
        (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) :=
  (Twin.Body.Kernel.nbe.Store.reset_keeping_verdicts checks3).bind fun checks4 =>
    (Twin.Body.Kernel.inductive.declare_inductives input5 inds recursive result index_levels.deref).bind fun a6 =>
      (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a6.2, inds, ctors, restored) e) a6.1).bind fun r7 =>
        core.result.Result.casesOn r7
          (fun _ =>
            (Twin.Body.Kernel.inductive.Nested.check_original_ctors nst2 a6.2 checks4 inds ctors result).bind fun a7 =>
              (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a7.2.1, inds, ctors, restored) e) a7.1).bind fun r9 =>
                core.result.Result.casesOn r9
                  (fun _ =>
                    (Twin.Body.Kernel.inductive.Nested.check_occurrences nst2 a7.2.1 a7.2.2).bind fun a8 =>
                      (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a8.2.1, inds, ctors, restored) e) a8.1).bind fun r11 =>
                        core.result.Result.casesOn r11
                          (fun _ =>
                            (Body.lift (Slice.index_usize inds 0#usize)).bind fun i =>
                              (Twin.Body.Kernel.inductive.declare_constructors a8.2.1 ctors i.params).bind fun a9 =>
                                (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a9.2, inds, ctors, restored) e) a9.1).bind fun r13 =>
                                  core.result.Result.casesOn r13
                                    (fun _ =>
                                      (Body.lift (parse.views.Input.context a9.2)).bind fun a =>
                                        (Body.lift (lift a.deref)).bind fun c1 =>
                                          (Body.lift (synthetic.Context.impl.known c1)).bind fun known =>
                                            (Twin.Body.Kernel.inductive.dependencies.check a9.2 known inds ctors restored.deref).bind fun r14 =>
                                              (mapErrBody (fun e => Twin.Body.Kernel.inductive.generate_nested.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once (a9.2, inds, ctors, restored) e) r14).bind fun r15 =>
                                                core.result.Result.casesOn r15
                                                  (fun _ => postDepsBody cfg a9.2 a8.2.2 inds ctors restored recursive reflexive nnested result index_levels)
                                                  (fun e => Body.lift (Result.ok (core.result.Result.Err e, a9.2, a8.2.2))))
                                    (fun e => Body.lift (Result.ok (core.result.Result.Err e, a9.2, a8.2.2))))
                          (fun e => Body.lift (Result.ok (core.result.Result.Err e, a8.2.1, a8.2.2))))
                  (fun e => Body.lift (Result.ok (core.result.Result.Err e, a7.2.1, a7.2.2))))
          (fun e => Body.lift (Result.ok (core.result.Result.Err e, a6.2, checks4)))

private theorem generate_nested_post_zero_rank_twin {cfg : limits.Config} {s₀ input4 input5 s' : parse.Input}
    {checks3 checks' : nbe.Store} {g : RepGhost} {rows : List Model.Row}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {nst2 : inductive.Nested} {restored : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nnested : Usize} {result : U32} {index_levels : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage4 : BlockStageCore s₀ g rows List.nil input4 checks3)
    (hstage5 : BlockStageCore s₀ g rows List.nil input5 checks3)
    (hgrow45 : ArenasExtend input4 input5)
    (hwf5 : BlockInputsWF input5 inds.val ctors.val)
    (hnst4 : NestedWF nst2 input4)
    (hres4 : result.val < arenaLen input4.t.u.levels)
    (hidxLen4 : index_levels.val.length = inds.val.length)
    (hidx4 : ∀ lv ∈ index_levels.val, lv.val < arenaLen input4.t.u.levels)
    (hrecs4 : ∀ d ∈ restored.val, DeclNamesIn (arenaLen input4.env.names) d ∧ DeclHandlesIn input4.t d ∧
      (∀ str, d.kind ≠ .Quot str) ∧ ∀ row ∈ rows, ¬ DenotesName input4 d.name row.name)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : (postZeroRankBody cfg input5 checks3 inds ctors nst2 restored recursive reflexive nnested result index_levels).eval
      (postZeroRankBody cfg input5 checks3 inds ctors nst2 restored recursive reflexive nnested result index_levels).entry q =
        .ok ((r, s', checks'), rest)) :
    ArenasExtend input5 s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      CacheTracked s' ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x)) ∧
      (∀ n d, g.rows n = some d → lookupDeclInMap s'.env.decls n = .ok (some d)) ∧
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  dsimp only [postZeroRankBody, mapErrBody] at hrun
  obtain ⟨checks4, _, resetRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preReset⟩ := body_prefix _ _ resetRun
  have hqR := allReplies_suffix (preReset ▸ hq)
  have hreset : nbe.Store.reset_keeping_verdicts checks3 = .ok checks4 := by
    rw [Leap.Host.Twin.Body.Kernel.nbe.Store.reset_keeping_verdicts.eq_body] at resetRun
    unfold nbe.Store.reset_keeping_verdicts
    obtain ⟨⟨native, _⟩, takeRun, resetRun⟩ := body_bind_lift_ok resetRun
    obtain ⟨fresh, _, defaultRun, resetRun⟩ := body_bind_ok resetRun
    have defaultEq := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src hq defaultRun
    have tail := (body_lift_ok resetRun).1
    simp only [takeRun, defaultEq, bind_ok]
    exact tail
  obtain ⟨hL4, hM4⟩ := reset_keeping_verdicts_universes hreset
  have hlv45 := arenaLen_le_of_extends hstage4.store.terms.levels.mem hstage5.store.terms.levels.mem hgrow45.2.2.2.1
  have hres5 : result.val < arenaLen input5.t.u.levels := hres4.trans_le hlv45
  have hidx5 : ∀ l ∈ (alloc.vec.Vec.deref index_levels).val, l.val < arenaLen input5.t.u.levels :=
    fun l hl => (hidx4 l (by simpa [vec_deref_val] using hl)).trans_le hlv45
  obtain ⟨⟨r6, input6⟩, _, diRun, hrun⟩ := body_bind_ok hrun
  have hdiSrc := Leap.Host.Transfer.inductive.declare_inductives_src hstage5.store.keys.tables.1 hstage5.store.nameMap
    hstage5.store.declMap hstage5.views.closures hqR diRun
  obtain ⟨_, preDi⟩ := body_prefix _ _ diRun
  have leg6 := allReplies_suffix (preDi ▸ hqR)
  obtain ⟨hgrow6, ht6, hcore6, hpack6⟩ := declare_inductives_frame hstage5.neutralFailCore
    (fun i hi => ⟨(hwf5.1 i hi).1, (hwf5.1 i hi).2⟩) hres5 hidx5 hdiSrc
  have hpackTo6 := hstage5.packed.trans hpack6
  obtain ⟨r7, _, mapDiRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preMapDi⟩ := body_prefix _ _ mapDiRun
  have leg6m := allReplies_suffix (preMapDi ▸ leg6)
  cases r6 with
  | Err _ =>
    obtain ⟨_, _, _, mapDiRun⟩ := body_bind_ok mapDiRun
    cases Result.ok_injective (body_lift_ok mapDiRun).1
    obtain ⟨hret, _⟩ := body_lift_ok hrun
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨hgrow6, hcore6, hpackTo6, fun _ _ _ _ _ _ hc => by cases hc⟩
  | Ok u6 =>
    cases u6
    cases Result.ok_injective (body_lift_ok mapDiRun).1
    obtain ⟨⟨rows6i, htab6i, hkeep6i⟩, hform6⟩ :=
      declare_inductives_formers_present hstage5.store.envRows (by simpa [vec_deref_val] using hidxLen4) hdiSrc
    obtain ⟨rows6, hphys6, _⟩ := hcore6.table
    have htrack5 : CacheTracked input5 :=
      ⟨input5, CacheTrack.start hstage5.context hstage5.spellingRoute hstage5.nameMapTotal
        hstage5.store.envRows hstage5.store.keys.tables⟩
    have htrack6 := (declareInductivesFrame hdiSrc htrack5).1
    have hchk6 : StorePhysOK checks4 input6.t.scope input6.env.names := storePhysOK_reset_keeping_verdicts hreset
    have hgrow46 := hgrow45.trans hgrow6
    have hnst6 := nestedWF_grow_bounds hnst4 hstage4.store.terms hphys6.terms hstage4.store.keys.tables.1 hphys6.keys.tables.1 hgrow46
    have hwf6 := hwf5.extend hstage5.store hphys6 hgrow6
    have hres6 : result.val < arenaLen input6.t.u.levels := by rw [ht6]; exact hres5
    -- Step 9: check_original_ctors
    obtain ⟨⟨r8, input7, checks5⟩, _, ocRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨hsh7, hgrow7, hphys7, hpack7, hchk7, hL5, hM5⟩ :=
      nested_check_original_ctors_twin_frame hphys6 htrack6 hnst6 hwf6 hchk6 hL4 hM4 leg6m ocRun
    have hcore7 := hcore6.of_terms_growth hphys7 (by rw [hsh7]) (by rw [hsh7]) hgrow7
    obtain ⟨_, preOc⟩ := body_prefix _ _ ocRun
    have leg7 := allReplies_suffix (preOc ▸ leg6m)
    have hgrow57 := hgrow6.trans hgrow7
    have hpackTo7 := hpackTo6.trans hpack7
    obtain ⟨r9, _, mapOcRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, preMapOc⟩ := body_prefix _ _ mapOcRun
    have leg7m := allReplies_suffix (preMapOc ▸ leg7)
    cases r8 with
    | Err _ =>
      obtain ⟨_, _, _, mapOcRun⟩ := body_bind_ok mapOcRun
      cases Result.ok_injective (body_lift_ok mapOcRun).1
      obtain ⟨hret, _⟩ := body_lift_ok hrun
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow57, hcore7, hpackTo7, fun _ _ _ _ _ _ hc => by cases hc⟩
    | Ok u8 =>
      cases u8
      cases Result.ok_injective (body_lift_ok mapOcRun).1
      have htrack7 : CacheTracked input7 := htrack6.congr (by rw [hsh7]) (by rw [hsh7]) (by rw [hsh7]) (by rw [hsh7])
      have hnst7 := nestedWF_grow_bounds hnst6 hphys6.terms hphys7.terms hphys6.keys.tables.1 hphys7.keys.tables.1 hgrow7
      -- Step 10: check_occurrences
      obtain ⟨⟨r10, input8, checks6⟩, _, occRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨hsh8, hgrow8, hphys8, hpack8, hchk8, hL6, hM6⟩ :=
        nested_check_occurrences_twin_frame hphys7 htrack7 hnst7 hchk7 hL5 hM5 leg7m occRun
      have hcore8 := hcore7.of_terms_growth hphys8 (by rw [hsh8]) (by rw [hsh8]) hgrow8
      obtain ⟨_, preOcc⟩ := body_prefix _ _ occRun
      have leg8 := allReplies_suffix (preOcc ▸ leg7m)
      have hgrow58 := hgrow57.trans hgrow8
      have hpackTo8 := hpackTo7.trans hpack8
      obtain ⟨r11, _, mapOccRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, preMapOcc⟩ := body_prefix _ _ mapOccRun
      have leg8m := allReplies_suffix (preMapOcc ▸ leg8)
      cases r10 with
      | Err _ =>
        obtain ⟨_, _, _, mapOccRun⟩ := body_bind_ok mapOccRun
        cases Result.ok_injective (body_lift_ok mapOccRun).1
        obtain ⟨hret, _⟩ := body_lift_ok hrun
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨hgrow58, hcore8, hpackTo8, fun _ _ _ _ _ _ hc => by cases hc⟩
      | Ok u10 =>
        cases u10
        cases Result.ok_injective (body_lift_ok mapOccRun).1
        have htrack8 : CacheTracked input8 := htrack7.congr (by rw [hsh8]) (by rw [hsh8]) (by rw [hsh8]) (by rw [hsh8])
        have h6v : input6.views = input5.views := by
          have hloop (ns : alloc.vec.Vec U32) : ∀ it inp out,
              inductive.declare_inductives_loop inds it inp recursive result ns = .ok out →
              out.2.views = inp.views := by
            partial_induct inductive.declare_inductives_loop
            intro lp ih it inp out hr
            obtain ⟨⟨o0, _⟩, _, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
            cases o0 with
            | none => cases Result.ok_injective hr; rfl
            | some _ =>
              iterate 7 obtain ⟨_, _, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
              obtain ⟨⟨rv, nxt⟩, hins, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
              cases rv with
              | Err _ => cases Result.ok_injective hr; cases insert_decl_refused hins; rfl
              | Ok _ => exact (ih _ _ _ hr).trans (by rw [(insert_decl_frame hins).1])
          unfold inductive.declare_inductives at hdiSrc
          iterate 5 obtain ⟨_, _, hdiSrc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hdiSrc
          exact hloop _ _ _ _ hdiSrc
        -- Step 11: declare_constructors
        obtain ⟨i0, _, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨⟨r12, input9⟩, _, dcRun, hrun⟩ := body_bind_ok hrun
        have hdcSrc := Leap.Host.Transfer.inductive.declare_constructors_src hphys8.keys.tables.1 hphys8.nameMap
          hphys8.declMap
          (fun c => by rw [show input8.views = input7.views by rw [hsh8], show input7.views = input6.views by rw [hsh7], h6v]; exact hstage5.views.closures c)
          leg8m dcRun
        obtain ⟨_, preDc⟩ := body_prefix _ _ dcRun
        have leg9 := allReplies_suffix (preDc ▸ leg8m)
        have hwf8 := hwf5.extend hstage5.store hphys8 hgrow58
        obtain ⟨hgrow9, ht9, hcore9, hpack9⟩ := declare_constructors_frame hcore8
          (fun c hc => ⟨(hwf8.2 c hc).1, (hwf8.2 c hc).2⟩) hdcSrc
        have hgrow59 := hgrow58.trans hgrow9
        have hpackTo9 := hpackTo8.trans hpack9
        obtain ⟨r13, _, mapDcRun, hrun⟩ := body_bind_ok hrun
        obtain ⟨_, preMapDc⟩ := body_prefix _ _ mapDcRun
        have leg9m := allReplies_suffix (preMapDc ▸ leg9)
        cases r12 with
        | Err _ =>
          obtain ⟨_, _, _, mapDcRun⟩ := body_bind_ok mapDcRun
          cases Result.ok_injective (body_lift_ok mapDcRun).1
          obtain ⟨hret, _⟩ := body_lift_ok hrun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨hgrow59, hcore9, hpackTo9, fun _ _ _ _ _ _ hc => by cases hc⟩
        | Ok u12 =>
          cases u12
          cases Result.ok_injective (body_lift_ok mapDcRun).1
          obtain ⟨rows9, hphys9, _⟩ := hcore9.table
          have htrack9 := declare_constructors_trackP cacheTracked_trackPred hdcSrc htrack8
          have henv68 : input8.env = input6.env := by rw [show input8.env = input7.env by rw [hsh8], show input7.env = input6.env by rw [hsh7]]
          obtain ⟨rows9c, htab9c, hkeep9c⟩ := declare_ctors_existing_rows (by rw [henv68]; exact htab6i) hdcSrc
          have hns89 := arenaLen_le_of_extends hphys8.keys.tables.1 hphys9.keys.tables.1 hgrow9.2.2.2.2.1
          have hchk9 : StorePhysOK checks6 input9.t.scope input9.env.names := by
            rw [ht9]; exact ⟨hchk8.termsIn, ⟨fun i u hu => by
                have := hchk8.names.lvlNames i u hu; cases u <;> simp only [UnivNamesIn] at this ⊢; exact this.trans_le hns89,
              fun i v hv => by
                have := hchk8.names.valNames i v hv; cases hv0 : v.val with
                | Neutral hd args => rw [hv0] at this; cases hd <;> simp only at this ⊢ <;> exact this.trans_le hns89
                | _ => simp only⟩⟩
          -- Step 12: dependencies.check
          obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨r14, _, depRun, hrun⟩ := body_bind_ok hrun
          obtain ⟨_, preDep⟩ := body_prefix _ _ depRun
          have leg10 := allReplies_suffix (preDep ▸ leg9m)
          obtain ⟨r15, _, mapDepRun, hrun⟩ := body_bind_ok hrun
          obtain ⟨_, preMapDep⟩ := body_prefix _ _ mapDepRun
          have leg10m := allReplies_suffix (preMapDep ▸ leg10)
          cases r14 with
          | Err _ =>
            obtain ⟨_, _, _, mapDepRun⟩ := body_bind_ok mapDepRun
            cases Result.ok_injective (body_lift_ok mapDepRun).1
            obtain ⟨hret, _⟩ := body_lift_ok hrun
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
            exact ⟨hgrow59, hcore9, hpackTo9, fun _ _ _ _ _ _ hc => by cases hc⟩
          | Ok u14 =>
            cases u14
            cases Result.ok_injective (body_lift_ok mapDepRun).1
            have h9v : input9.views = input8.views := by
              have hloop : ∀ it inp out, inductive.declare_constructors_loop it inp i0.params = .ok out →
                  out.2.views = inp.views := by
                partial_induct inductive.declare_constructors_loop
                intro lp ih it inp out hr
                obtain ⟨⟨o0, _⟩, _, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
                cases o0 with
                | none => cases Result.ok_injective hr; rfl
                | some _ =>
                  obtain ⟨_, _, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
                  obtain ⟨⟨rv, nxt⟩, hins, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
                  cases rv with
                  | Err _ => cases Result.ok_injective hr; cases insert_decl_refused hins; rfl
                  | Ok _ => exact (ih _ _ _ hr).trans (by rw [(insert_decl_frame hins).1])
              unfold inductive.declare_constructors at hdcSrc
              obtain ⟨_, _, hdcSrc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hdcSrc
              exact hloop _ _ _ hdcSrc
            have hviews9 : BlockViewReads input9 :=
              ⟨fun c => by rw [h9v, show input8.views = input7.views by rw [hsh8], show input7.views = input6.views by rw [hsh7], h6v]; exact hstage5.views.closures c⟩
            have hkeep69 : ∀ n d, rows6i n = some d → rows9 n = some d := fun n d hd =>
              Result.ok_injective ((hphys9.envRows.map n).symm.trans ((htab9c.map n).trans (congrArg Result.ok (hkeep9c n d hd))))
            obtain ⟨hgrowPost, hcorePost, hpackPost, hokPost⟩ := generate_nested_post_deps_twin
              hstage4 hcore9 hphys9 hpackTo9 htrack9 hviews9 hchk9 hL6 hM6 (hgrow45.trans hgrow59)
              (fun ind hi => let ⟨x, hx⟩ := hform6 ind hi; ⟨x, hkeep69 ind.d.«name» x (Result.ok_injective ((htab6i.map ind.d.«name»).symm.trans hx))⟩)
              (fun n d hg => hkeep69 n d (hkeep6i n d hg)) hres4 hidx4 hrecs4 leg10m hrun
            exact ⟨hgrow59.trans hgrowPost, hcorePost, hpackPost, hokPost⟩

/-- A generated `generate_nested` run (`.Generated`) on a legal cursor, from the block stage,
keeps the neutral failed core and the packed storage on every result, cancellation included. On success it also keeps
the cache track, every lookup of the entry table and a row for every former, and bounds the generated rows and levels. -/
theorem generate_nested_run_frame {cfg : limits.Config} {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, ∀ row ∈ rows, ¬ DenotesName s ind.d.«name» row.name) ∧
      (∀ c ∈ ctors.val, ∀ row ∈ rows, ¬ DenotesName s c.d.«name» row.name) ∧
      (∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name))
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s cfg checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((r, s', checks'), rest)) :
    ArenasExtend s s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      CacheTracked s' ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x)) ∧
      (∀ n d, g.rows n = some d → lookupDeclInMap s'.env.decls n = .ok (some d)) ∧
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  dsimp only at hrun
  rw [Twin.Body.Kernel.inductive.generate_nested.eq_body] at hrun
  obtain ⟨b, _, mayRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preMay⟩ := body_prefix _ _ mayRun
  have leg1 := allReplies_suffix (preMay ▸ hq)
  cases b with
  | false =>
    replace hrun := (body_dite_neg (by decide : ¬ false = true)).symm.trans hrun
    obtain ⟨⟨rg, input1, checks1⟩, _, genRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨hgrow, hcore, hpack, hok⟩ := inductive_generate_twin_frame hstage hwf hrecn hfresh.2.2 hstoreLevels hstoreMap leg1 genRun
    cases rg with
    | Err _ =>
      obtain ⟨hret, _⟩ := body_lift_ok hrun
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow, hcore, hpack, fun _ _ _ _ _ _ hc => by cases hc⟩
    | Ok val =>
      obtain ⟨gen, rec, refl, res, idx⟩ := val
      obtain ⟨hret, _⟩ := body_lift_ok hrun
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      refine ⟨hgrow, hcore, hpack, fun recs' rec' refl' nst' res' idx' h0 => ?_⟩
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact hok _ _ _ _ _ rfl
  | true =>
    replace hrun := (body_dite_pos (rfl : true = true)).symm.trans hrun
    -- Step 1: Nested.new
    obtain ⟨⟨rNew, input1, checks1⟩, _, newRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨hgrow1, hstage1, hstL1, hstM1, hnst1⟩ := nested_new_twin_frame hstage hwf hstoreLevels hstoreMap leg1 newRun
    obtain ⟨_, preNew⟩ := body_prefix _ _ newRun
    have leg2 := allReplies_suffix (preNew ▸ leg1)
    cases rNew with
    | Err _ =>
      obtain ⟨hret, _⟩ := body_lift_ok hrun
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow1, hstage1.neutralFailCore, hstage1.packed, fun _ _ _ _ _ _ hc => by cases hc⟩
    | Ok nst0 =>
      -- Step 2: Nested.replace_ctors
      obtain ⟨⟨rRc, nst1, input2⟩, _, rcRun, hrun⟩ := body_bind_ok hrun
      have hrcSrc := EvalPollSim.inductive_nested_replace_ctors_src
        ⟨hstage1.store.terms.store.terms.store, hstage1.store.terms.levels.mem⟩ hstage1.store.levelMap
        hstage1.store.keys.tables.1 hstage1.store.keys.tables.2.1.base hstage1.store.nameIntern
        hstage1.store.declMap hstage1.store.nameMap leg2 rcRun
      obtain ⟨_, preRc⟩ := body_prefix _ _ rcRun
      have leg3 := allReplies_suffix (preRc ▸ leg2)
      obtain ⟨hgrow2, hstage2, hnst2⟩ := nested_replace_ctors_stage_core hstage1 (hnst1 nst0 rfl) hrcSrc
      have hgrow12 := hgrow1.trans hgrow2
      cases rRc with
      | Err _ =>
        obtain ⟨hret, _⟩ := body_lift_ok hrun
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨hgrow12, hstage2.neutralFailCore, hstage2.packed, fun _ _ _ _ _ _ hc => by cases hc⟩
      | Ok uRc =>
        cases uRc
        -- Step 3: Nested.group_order
        obtain ⟨rGo, _, goRun, hrun⟩ := body_bind_ok hrun
        obtain ⟨_, preGo⟩ := body_prefix _ _ goRun
        have leg4 := allReplies_suffix (preGo ▸ leg3)
        cases rGo with
        | Err _ =>
          obtain ⟨hret, _⟩ := body_lift_ok hrun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨hgrow12, hstage2.neutralFailCore, hstage2.packed, fun _ _ _ _ _ _ hc => by cases hc⟩
        | Ok uGo =>
          cases uGo
          -- Step 4: records = .Generated → Sum.inl checks1, then nnested = 0 check
          dsimp only at hrun
          obtain ⟨s0, hs0, hrun⟩ := body_bind_lift_ok hrun
          cases Result.ok_injective hs0
          by_cases hzero : alloc.vec.Vec.len nst1.mapping = 0#usize
          · replace hrun := (body_dite_pos hzero).symm.trans hrun
            obtain ⟨hret, _⟩ := body_lift_ok hrun
            obtain ⟨_, _, hret⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hret
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
            exact ⟨hgrow12, hstage2.neutralFailCore, hstage2.packed, fun _ _ _ _ _ _ hc => by cases hc⟩
          · replace hrun := (body_dite_neg hzero).symm.trans hrun
            -- Step 5: set_nested_count + recursor_names
            obtain ⟨nst2, hcnt, hrun⟩ := body_bind_lift_ok hrun
            obtain ⟨⟨rRn, input3⟩, _, rnRun, hrun⟩ := body_bind_ok hrun
            have hrnSrc := Leap.Host.Transfer.inductive.Nested.recursor_names_src
              hstage2.store.keys.tables.1.base hstage2.store.keys.tables.2.1.base
              hstage2.store.nameIntern hstage2.store.nameMap hstage2.store.declMap leg4 rnRun
            obtain ⟨_, preRn⟩ := body_prefix _ _ rnRun
            have leg5 := allReplies_suffix (preRn ▸ leg4)
            have hwf2 := hwf.extend hstage.store hstage2.store hgrow12
            have hns12 := arenaLen_le_of_extends hstage.store.keys.tables.1 hstage2.store.keys.tables.1 hgrow12.2.2.2.2.1
            obtain ⟨hgrow3, hstage3, hnst3, _, hallocOK⟩ := nested_recursor_names_stage_core hstage2 hnst2
              (fun i hi => (hwf2.1 i hi).2) (fun n hn => (hrecn n hn).trans_le hns12) hcnt hrnSrc
            have hgrow123 := hgrow12.trans hgrow3
            cases rRn with
            | Err _ =>
              obtain ⟨hret, _⟩ := body_lift_ok hrun
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
              exact ⟨hgrow123, hstage3.neutralFailCore, hstage3.packed, fun _ _ _ _ _ _ hc => by cases hc⟩
            | Ok allocated =>
              obtain ⟨aux, recmap⟩ := allocated
              obtain ⟨hauxNames, hauxB, hmapB⟩ := hallocOK aux recmap rfl
              -- Step 6: with_saved_decls_gen_aux
              obtain ⟨⟨rAux, input4, cap'⟩, _, auxRun, hrun⟩ := body_bind_ok hrun
              obtain ⟨_, preAux⟩ := body_prefix _ _ auxRun
              have leg6 := allReplies_suffix (preAux ▸ leg5)
              have hrmB : ∀ p ∈ recmap.val, p.1.val < arenaLen input3.env.names ∧ p.2.val < arenaLen input3.env.names :=
                fun p hp => ⟨(hmapB p hp).1, (hmapB p hp).2.1⟩
              obtain ⟨hauxOk, hauxErr⟩ := with_saved_decls_gen_aux_twin_frame hstage3 hnst3 hauxB hrmB hstL1 hstM1 leg5 auxRun
              cases rAux with
              | Err err =>
                obtain ⟨hgrow4, hcore4, hpack4, _⟩ := hauxErr err rfl
                obtain ⟨hret, _⟩ := body_lift_ok hrun
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
                exact ⟨hgrow123.trans hgrow4, hcore4, hpack4, fun _ _ _ _ _ _ hc => by cases hc⟩
              | Ok valAux =>
                obtain ⟨recursive, reflexive, result, index_levels, restored⟩ := valAux
                obtain ⟨hgrow4, hstage4, hnst4, hres4, hidxLen4, hidx4, hrest4, hnames4⟩ :=
                  hauxOk recursive reflexive result index_levels restored rfl
                have hgrow1234 := hgrow123.trans hgrow4
                -- Step 7: check_zero_rank
                obtain ⟨⟨rZr, input5⟩, _, zrRun, hrun⟩ := body_bind_ok hrun
                obtain ⟨_, preZr⟩ := body_prefix _ _ zrRun
                have leg7 := allReplies_suffix (preZr ▸ leg6)
                obtain ⟨hgrow5, hstage5⟩ := nested_check_zero_rank_twin_frame hstage4 hnst4.terms leg6 zrRun
                have hgrow12345 := hgrow1234.trans hgrow5
                cases rZr with
                | Err _ =>
                  obtain ⟨hret, _⟩ := body_lift_ok hrun
                  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
                  exact ⟨hgrow12345, hstage5.neutralFailCore, hstage5.packed, fun _ _ _ _ _ _ hc => by cases hc⟩
                | Ok uZr =>
                  cases uZr
                  dsimp only at hrun
                  have hfresh3 : ∀ n ∈ recnames.val ++ recmap.val.map Prod.snd, ∀ row ∈ rows, ¬ DenotesName input3 n row.name := by
                    intro n hn
                    rcases List.mem_append.mp hn with h1 | h2
                    · exact fresh_names_extend (hfresh.2.2 n h1) hstage.store.keys (hrecn n h1) hgrow123
                    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2; exact (hmapB p hp).2.2
                  have hrecs4 : ∀ d ∈ restored.val, DeclNamesIn (arenaLen input4.env.names) d ∧ DeclHandlesIn input4.t d ∧
                      (∀ str, d.kind ≠ .Quot str) ∧ ∀ row ∈ rows, ¬ DenotesName input4 d.name row.name := fun d hd => by
                    have h0 := hrest4 d hd
                    have hmem := hnames4 recnames.val (fun n hn => by rw [← hauxNames]; exact hn) d hd
                    have hn3 : d.name.val < arenaLen input3.env.names := by
                      rcases List.mem_append.mp hmem with h1 | h2
                      · exact (hrecn d.name h1).trans_le (arenaLen_le_of_extends hstage.store.keys.tables.1 hstage3.store.keys.tables.1 hgrow123.2.2.2.2.1)
                      · obtain ⟨p, hp, he⟩ := List.mem_map.mp h2; rw [← he]; exact (hmapB p hp).2.1
                    exact ⟨h0.1, h0.2.1, h0.2.2, fresh_names_extend (hfresh3 d.name hmem) hstage3.store.keys hn3 hgrow4⟩
                  obtain ⟨hgrowPost, hcorePost, hpackPost, hokPost⟩ :=
                    generate_nested_post_zero_rank_twin
                      (recursive := recursive) (reflexive := reflexive) (nnested := alloc.vec.Vec.len nst1.mapping)
                      hstage4 hstage5 hgrow5
                      (hwf.extend hstage.store hstage5.store hgrow12345) hnst4 hres4 hidxLen4 hidx4 hrecs4 leg7 hrun
                  exact ⟨hgrow12345.trans hgrowPost, hcorePost, hpackPost, hokPost⟩

/-- An accepted legal generated `generate_nested` run on the flat branch (`may_have_nested = false`)
replays to `generateNestedReply deviceReply`, using only the stage and store invariants. -/
private theorem generate_nested_accepted_replay_flat {cfg : limits.Config} {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hflat : inductive.may_have_nested s inds ctors .Generated = .ok false)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s cfg checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      generateNestedReply reply s cfg checks inds ctors recnames .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), s', checks') := by
  refine ⟨deviceReply, deviceReply_arcReplyOK, ?_⟩
  rw [generate_nested_eq_deviceReply]
  have hterms : EvalPollSim.TermsFlatWF s.t :=
    ⟨hstage.store.terms.store.terms.store, hstage.store.terms.levels.mem⟩
  exact EvalPollSim.inductive_generate_nested_flat_accepted hterms hstage.store.levelMap hstage.store.keys.tables.1
    hstage.store.keys.tables.2.1.base hstage.store.nameIntern hstage.store.declMap hstage.store.nameMap
    hstage.views.closures hstoreLevels hstoreMap hflat hq hrun

private theorem genInnerInputs_of_declare_inductives {s s' : parse.Input} {checks : nbe.Store}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    (wf : EvalPollSim.GenInnerInputs s checks)
    (h : inductive.declare_inductives s inds recursive result indexLevels = .ok (.Ok (), s')) :
    EvalPollSim.GenInnerInputs s' checks := by
  have hloop (ns : alloc.vec.Vec U32) : ∀ it inp out,
      inductive.declare_inductives_loop inds it inp recursive result ns = .ok (.Ok (), out) →
      EvalPollSim.GenInnerInputs inp checks → EvalPollSim.GenInnerInputs out checks := by
    partial_induct inductive.declare_inductives_loop
    intro lp ih it inp out hr wfIn
    obtain ⟨⟨o0, _⟩, _, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
    cases o0 with
    | none => cases Result.ok_injective hr; exact wfIn
    | some _ =>
      iterate 7 obtain ⟨_, _, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
      obtain ⟨⟨rv, nxt⟩, hins, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
      cases rv with
      | Err _ => cases Result.ok_injective hr
      | Ok _ => exact ih _ _ _ hr (wfIn.of_insert_decl hins)
  unfold inductive.declare_inductives at h
  iterate 5 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact hloop _ _ _ _ h wf

private theorem generate_nested_reply_of_steps {cfg : limits.Config} {reply : env.Environment → DeclMapReply}
    {s input1 input2 input3 input4 input5 input6 input7 input8 input9 input10 input11 input12 input13 : parse.Input}
    {checks checks1 checks4 checks5 checks6 checks7 checks8 checks9 : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {nst0 nst1 nst2 : inductive.Nested} {goOrd : alloc.vec.Vec Usize}
    {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {recV reflV : Bool} {resV : U32} {idxV : alloc.vec.Vec U32} {restored vWr : alloc.vec.Vec env.Decl}
    {cap' : inductive.generate_nested.closure_1}
    {i0 : inductive.Ind} {aCtx : alloc.sync.Arc synthetic.Context} {cCtx : synthetic.Context}
    {known : nbe.Known}
    (hmay : inductive.may_have_nested s inds ctors .Generated = .ok true)
    (hnew : inductive.Nested.new s cfg checks inds ctors = .ok (.Ok nst0, input1, checks1))
    (hrc : inductive.Nested.replace_ctors nst0 input1 = .ok (.Ok (), nst1, input2))
    (hgo : inductive.Nested.group_order nst1 input2 = .ok (.Ok goOrd))
    (hzero : alloc.vec.Vec.len nst1.mapping ≠ 0#usize)
    (hcnt : inductive.Nested.set_nested_count nst1 (alloc.vec.Vec.len nst1.mapping) = .ok nst2)
    (hrn : inductive.Nested.recursor_names nst2 input2 inds recnames = .ok (.Ok (aux, recmap), input3))
    (haux : withSavedDeclsGenAuxReply (reply input3.env) input3 (cfg, checks1, nst2, inds, ctors, aux, recmap) =
      .ok (.Ok (recV, reflV, resV, idxV, restored), input4, cap'))
    (hzr : inductive.Nested.check_zero_rank nst2 input4 resV = .ok (.Ok (), input5))
    (hreset : nbe.Store.reset_keeping_verdicts cap'.2.1 = .ok checks4)
    (hdi : inductive.declare_inductives input5 inds recV resV idxV.deref = .ok (.Ok (), input6))
    (hoc : inductive.Nested.check_original_ctors nst2 input6 checks4 inds ctors resV = .ok (.Ok (), input7, checks5))
    (hocc : inductive.Nested.check_occurrences nst2 input7 checks5 = .ok (.Ok (), input8, checks6))
    (hi0 : Slice.index_usize inds 0#usize = .ok i0)
    (hdc : inductive.declare_constructors input8 ctors i0.params = .ok (.Ok (), input9))
    (haCtx : parse.views.Input.context input9 = .ok aCtx)
    (hcCtx : lift (alloc.sync.Arc.deref aCtx) = .ok cCtx)
    (hkn : synthetic.Context.impl.known cCtx = .ok known)
    (hdep : inductive.dependencies.check input9 known inds ctors restored.deref = .ok (.Ok ()))
    (hvWr : inductive.without_rules restored.deref = .ok vWr)
    (hdec : inductive.declare input9 vWr.deref = .ok (.Ok (), input10))
    (hcar : inductive.check_all_restored input10 cfg checks6 restored.deref = .ok (.Ok (), input11, checks7))
    (hccr : inductive.check_computation_rules input11 cfg checks7 restored.deref = .ok (.Ok (), input12, checks8))
    (hir : inductive.install_rules input12 checks8 restored.deref = .ok (input13, checks9)) :
    generateNestedReply reply s cfg checks inds ctors recnames .Generated =
      .ok (.Ok (restored, recV, reflV, alloc.vec.Vec.len nst1.mapping, resV, idxV), input13, checks9) := by
  unfold generateNestedReply
  refine EvalPollSim.bind_ok_of hmay ?_
  refine (ite_eq_left rfl).trans ?_
  refine EvalPollSim.bind_ok_of hnew ?_
  refine EvalPollSim.bind_ok_of hrc ?_
  refine EvalPollSim.bind_ok_of hgo ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine (ite_eq_right hzero).trans ?_
  refine EvalPollSim.bind_ok_of hcnt ?_
  refine EvalPollSim.bind_ok_of hrn ?_
  refine EvalPollSim.bind_ok_of haux ?_
  refine EvalPollSim.bind_ok_of hzr ?_
  refine EvalPollSim.bind_ok_of hreset ?_
  refine EvalPollSim.bind_ok_of hdi ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of hoc ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of hocc ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of hi0 ?_
  refine EvalPollSim.bind_ok_of hdc ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of haCtx ?_
  refine EvalPollSim.bind_ok_of hcCtx ?_
  refine EvalPollSim.bind_ok_of hkn ?_
  refine EvalPollSim.bind_ok_of hdep ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of hvWr ?_
  refine EvalPollSim.bind_ok_of hdec ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of hcar ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  refine EvalPollSim.bind_ok_of hccr ?_
  refine EvalPollSim.bind_ok_of rfl ?_
  exact EvalPollSim.bind_ok_of hir rfl

private theorem generate_nested_accepted_post_deps {cfg : limits.Config} {input9 s' : parse.Input} {checks6 checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {restored generated : alloc.vec.Vec env.Decl} {recV reflV recursive reflexive : Bool}
    {nnested nested : Usize} {resV result : U32} {idxV idx : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf9 : EvalPollSim.GenInnerInputs input9 checks6)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : (postDepsBody cfg input9 checks6 inds ctors restored recV reflV nnested resV idxV).eval
      (postDepsBody cfg input9 checks6 inds ctors restored recV reflV nnested resV idxV).entry q =
        .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ vWr input10 input11 checks7 input12 checks8,
      inductive.without_rules restored.deref = .ok vWr ∧
      inductive.declare input9 vWr.deref = .ok (.Ok (), input10) ∧
      inductive.check_all_restored input10 cfg checks6 restored.deref = .ok (.Ok (), input11, checks7) ∧
      inductive.check_computation_rules input11 cfg checks7 restored.deref = .ok (.Ok (), input12, checks8) ∧
      inductive.install_rules input12 checks8 restored.deref = .ok (s', checks') ∧
      generated = restored ∧ recursive = recV ∧ reflexive = reflV ∧
      nested = nnested ∧ result = resV ∧ idx = idxV := by
  dsimp only [postDepsBody, mapErrBody] at hrun
  obtain ⟨vWr, hvWr, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨⟨r16, input10⟩, _, decRun, hrun⟩ := body_bind_ok hrun
  have hdecSrc := Leap.Host.Transfer.inductive.declare_src wf9.names wf9.nameMap wf9.decls wf9.closures hq decRun
  obtain ⟨_, preDec⟩ := body_prefix _ _ decRun
  have leg13 := allReplies_suffix (preDec ▸ hq)
  obtain ⟨r17, _, mapDecRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preMapDec⟩ := body_prefix _ _ mapDecRun
  have leg13m := allReplies_suffix (preMapDec ▸ leg13)
  cases r16 with
  | Err _ =>
    obtain ⟨_, _, _, mapDecRun⟩ := body_bind_ok mapDecRun
    cases Result.ok_injective (body_lift_ok mapDecRun).1
    cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
  | Ok u16 =>
    cases u16
    cases Result.ok_injective (body_lift_ok mapDecRun).1
    have wf10 := wf9.of_declare hdecSrc
    obtain ⟨⟨r18, input11, checks7⟩, _, carRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, preCar⟩ := body_prefix _ _ carRun
    have leg14 := allReplies_suffix (preCar ▸ leg13m)
    obtain ⟨r19, _, mapCarRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, preMapCar⟩ := body_prefix _ _ mapCarRun
    have leg14m := allReplies_suffix (preMapCar ▸ leg14)
    cases r18 with
    | Err _ =>
      obtain ⟨_, _, _, mapCarRun⟩ := body_bind_ok mapCarRun
      cases Result.ok_injective (body_lift_ok mapCarRun).1
      cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
    | Ok u18 =>
      cases u18
      cases Result.ok_injective (body_lift_ok mapCarRun).1
      obtain ⟨hcarSrc, henv11, hviews11, hT11, hLM11, hL7, hM7⟩ :=
        EvalPollSim.inductive_check_all_restored_accepted wf10.terms wf10.levelMap wf10.names
          wf10.decls wf10.nameMap wf10.storeLevels wf10.storeMap leg13m carRun
      have wf11 : EvalPollSim.GenInnerInputs input11 checks7 :=
        { terms := hT11, levelMap := hLM11, names := henv11.symm ▸ wf10.names,
          nameKeys := henv11.symm ▸ wf10.nameKeys,
          nameIntern := fun fm hf => wf10.nameIntern fm (henv11 ▸ hf),
          decls := fun fm hf => wf10.decls fm (henv11 ▸ hf),
          nameMap := fun fm hf => wf10.nameMap fm (henv11 ▸ hf),
          closures := hviews11.symm ▸ wf10.closures, storeLevels := hL7, storeMap := hM7 }
      obtain ⟨⟨r20, input12, checks8⟩, _, ccrRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, preCcr⟩ := body_prefix _ _ ccrRun
      have leg15 := allReplies_suffix (preCcr ▸ leg14m)
      obtain ⟨r21, _, mapCcrRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, preMapCcr⟩ := body_prefix _ _ mapCcrRun
      have leg15m := allReplies_suffix (preMapCcr ▸ leg15)
      cases r20 with
      | Err _ =>
        obtain ⟨_, _, _, mapCcrRun⟩ := body_bind_ok mapCcrRun
        cases Result.ok_injective (body_lift_ok mapCcrRun).1
        cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
      | Ok u20 =>
        cases u20
        cases Result.ok_injective (body_lift_ok mapCcrRun).1
        obtain ⟨hccrSrc, henv12, _⟩ :=
          EvalPollSim.inductive_check_computation_rules_accepted wf11.terms wf11.levelMap
            wf11.names wf11.decls wf11.nameMap wf11.storeLevels wf11.storeMap leg14m ccrRun
        obtain ⟨⟨input13, checks9⟩, _, irRun, hrun⟩ := body_bind_ok hrun
        have hirSrc := Leap.Host.Transfer.inductive.install_rules_src
          (fun fm hf => wf11.decls fm (henv12 ▸ hf)) leg15m irRun
        obtain ⟨hValEq, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hValEq
        rcases hValEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨vWr, input10, input11, checks7, input12, checks8, hvWr, hdecSrc, hcarSrc, hccrSrc, hirSrc,
          rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem generate_nested_accepted_post_zero_rank {cfg : limits.Config} {s₀ input5 s' : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {checks checks3 checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst2 : inductive.Nested}
    {restored generated : alloc.vec.Vec env.Decl} {recV reflV recursive reflexive : Bool}
    {nnested nested : Usize} {resV result : U32} {idxV idx : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage5 : BlockStageCore s₀ g rows List.nil input5 checks)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : (postZeroRankBody cfg input5 checks3 inds ctors nst2 restored recV reflV nnested resV idxV).eval
      (postZeroRankBody cfg input5 checks3 inds ctors nst2 restored recV reflV nnested resV idxV).entry q =
        .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ checks4 input6 input7 checks5 input8 checks6 i0 input9 aCtx cCtx known vWr input10 input11 checks7 input12 checks8,
      nbe.Store.reset_keeping_verdicts checks3 = .ok checks4 ∧
      inductive.declare_inductives input5 inds recV resV idxV.deref = .ok (.Ok (), input6) ∧
      inductive.Nested.check_original_ctors nst2 input6 checks4 inds ctors resV = .ok (.Ok (), input7, checks5) ∧
      inductive.Nested.check_occurrences nst2 input7 checks5 = .ok (.Ok (), input8, checks6) ∧
      Slice.index_usize inds 0#usize = .ok i0 ∧
      inductive.declare_constructors input8 ctors i0.params = .ok (.Ok (), input9) ∧
      parse.views.Input.context input9 = .ok aCtx ∧
      lift (alloc.sync.Arc.deref aCtx) = .ok cCtx ∧
      synthetic.Context.impl.known cCtx = .ok known ∧
      inductive.dependencies.check input9 known inds ctors restored.deref = .ok (.Ok ()) ∧
      inductive.without_rules restored.deref = .ok vWr ∧
      inductive.declare input9 vWr.deref = .ok (.Ok (), input10) ∧
      inductive.check_all_restored input10 cfg checks6 restored.deref = .ok (.Ok (), input11, checks7) ∧
      inductive.check_computation_rules input11 cfg checks7 restored.deref = .ok (.Ok (), input12, checks8) ∧
      inductive.install_rules input12 checks8 restored.deref = .ok (s', checks') ∧
      generated = restored ∧ recursive = recV ∧ reflexive = reflV ∧
      nested = nnested ∧ result = resV ∧ idx = idxV := by
  dsimp only [postZeroRankBody, mapErrBody] at hrun
  obtain ⟨checks4, _, resetRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preReset⟩ := body_prefix _ _ resetRun
  have legR := allReplies_suffix (preReset ▸ hq)
  have hreset : nbe.Store.reset_keeping_verdicts checks3 = .ok checks4 := by
    rw [Leap.Host.Twin.Body.Kernel.nbe.Store.reset_keeping_verdicts.eq_body] at resetRun
    unfold nbe.Store.reset_keeping_verdicts
    obtain ⟨⟨_, _⟩, takeRun, resetRun⟩ := body_bind_lift_ok resetRun
    obtain ⟨_, _, defaultRun, resetRun⟩ := body_bind_ok resetRun
    have defaultEq := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src hq defaultRun
    simp only [takeRun, defaultEq, bind_ok]
    exact (body_lift_ok resetRun).1
  obtain ⟨hL4, hM4⟩ := reset_keeping_verdicts_universes hreset
  have wf5 : EvalPollSim.GenInnerInputs input5 checks4 :=
    { terms := ⟨hstage5.store.terms.store.terms.store, hstage5.store.terms.levels.mem⟩
      levelMap := hstage5.store.levelMap
      names := hstage5.store.keys.tables.1
      nameKeys := hstage5.store.keys.tables.2.1.base
      nameIntern := hstage5.store.nameIntern
      decls := hstage5.store.declMap
      nameMap := hstage5.store.nameMap
      closures := hstage5.views.closures
      storeLevels := hL4
      storeMap := hM4 }
  obtain ⟨⟨r6, input6⟩, _, diRun, hrun⟩ := body_bind_ok hrun
  have hdiSrc := Leap.Host.Transfer.inductive.declare_inductives_src wf5.names wf5.nameMap wf5.decls wf5.closures legR diRun
  obtain ⟨_, preDi⟩ := body_prefix _ _ diRun
  have leg8 := allReplies_suffix (preDi ▸ legR)
  obtain ⟨r7, _, mapDiRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preMapDi⟩ := body_prefix _ _ mapDiRun
  have leg8m := allReplies_suffix (preMapDi ▸ leg8)
  cases r6 with
  | Err _ =>
    obtain ⟨_, _, _, mapDiRun⟩ := body_bind_ok mapDiRun
    cases Result.ok_injective (body_lift_ok mapDiRun).1
    cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
  | Ok u6 =>
    cases u6
    cases Result.ok_injective (body_lift_ok mapDiRun).1
    have wf6 := genInnerInputs_of_declare_inductives wf5 hdiSrc
    obtain ⟨⟨r8, input7, checks5⟩, _, ocRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, preOc⟩ := body_prefix _ _ ocRun
    have leg9 := allReplies_suffix (preOc ▸ leg8m)
    obtain ⟨r9, _, mapOcRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, preMapOc⟩ := body_prefix _ _ mapOcRun
    have leg9m := allReplies_suffix (preMapOc ▸ leg9)
    cases r8 with
    | Err _ =>
      obtain ⟨_, _, _, mapOcRun⟩ := body_bind_ok mapOcRun
      cases Result.ok_injective (body_lift_ok mapOcRun).1
      cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
    | Ok u8 =>
      cases u8
      cases Result.ok_injective (body_lift_ok mapOcRun).1
      obtain ⟨hocSrc, henv7, hviews7, hT7, hLM7, hL5, hM5⟩ :=
        EvalPollSim.inductive_nested_check_original_ctors_accepted wf6.terms wf6.levelMap wf6.names
          wf6.decls wf6.nameMap wf6.storeLevels wf6.storeMap leg8m ocRun
      have wf7 : EvalPollSim.GenInnerInputs input7 checks5 :=
        { terms := hT7, levelMap := hLM7, names := henv7.symm ▸ wf6.names,
          nameKeys := henv7.symm ▸ wf6.nameKeys,
          nameIntern := fun fm hf => wf6.nameIntern fm (henv7 ▸ hf),
          decls := fun fm hf => wf6.decls fm (henv7 ▸ hf),
          nameMap := fun fm hf => wf6.nameMap fm (henv7 ▸ hf),
          closures := hviews7.symm ▸ wf6.closures, storeLevels := hL5, storeMap := hM5 }
      obtain ⟨⟨r10, input8, checks6⟩, _, occRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, preOcc⟩ := body_prefix _ _ occRun
      have leg10 := allReplies_suffix (preOcc ▸ leg9m)
      obtain ⟨r11, _, mapOccRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, preMapOcc⟩ := body_prefix _ _ mapOccRun
      have leg10m := allReplies_suffix (preMapOcc ▸ leg10)
      cases r10 with
      | Err _ =>
        obtain ⟨_, _, _, mapOccRun⟩ := body_bind_ok mapOccRun
        cases Result.ok_injective (body_lift_ok mapOccRun).1
        cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
      | Ok u10 =>
        cases u10
        cases Result.ok_injective (body_lift_ok mapOccRun).1
        obtain ⟨hoccSrc, henv8, hviews8, hT8, hLM8, hL6, hM6⟩ :=
          EvalPollSim.inductive_nested_check_occurrences_accepted wf7.terms wf7.levelMap wf7.names
            wf7.decls wf7.nameMap wf7.storeLevels wf7.storeMap leg9m occRun
        have wf8 : EvalPollSim.GenInnerInputs input8 checks6 :=
          { terms := hT8, levelMap := hLM8, names := henv8.symm ▸ wf7.names,
            nameKeys := henv8.symm ▸ wf7.nameKeys,
            nameIntern := fun fm hf => wf7.nameIntern fm (henv8 ▸ hf),
            decls := fun fm hf => wf7.decls fm (henv8 ▸ hf),
            nameMap := fun fm hf => wf7.nameMap fm (henv8 ▸ hf),
            closures := hviews8.symm ▸ wf7.closures, storeLevels := hL6, storeMap := hM6 }
        obtain ⟨i0, hi0, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨⟨r12, input9⟩, _, dcRun, hrun⟩ := body_bind_ok hrun
        have hdcSrc := Leap.Host.Transfer.inductive.declare_constructors_src wf8.names wf8.nameMap
          wf8.decls wf8.closures leg10m dcRun
        obtain ⟨_, preDc⟩ := body_prefix _ _ dcRun
        have leg11 := allReplies_suffix (preDc ▸ leg10m)
        obtain ⟨r13, _, mapDcRun, hrun⟩ := body_bind_ok hrun
        obtain ⟨_, preMapDc⟩ := body_prefix _ _ mapDcRun
        have leg11m := allReplies_suffix (preMapDc ▸ leg11)
        cases r12 with
        | Err _ =>
          obtain ⟨_, _, _, mapDcRun⟩ := body_bind_ok mapDcRun
          cases Result.ok_injective (body_lift_ok mapDcRun).1
          cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
        | Ok u12 =>
          cases u12
          cases Result.ok_injective (body_lift_ok mapDcRun).1
          have wf9 := wf8.of_declare_constructors hdcSrc
          obtain ⟨aCtx, haCtx, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨cCtx, hcCtx, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨known, hkn, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨r14, _, depRun, hrun⟩ := body_bind_ok hrun
          have hdepSrc := Leap.Host.Transfer.inductive.dependencies.check_src wf9.names.base wf9.decls
            wf9.nameMap wf9.terms.storeWF.packed.base wf9.terms.storeWF.extra.base
            wf9.terms.storeWF.strs.base leg11m depRun
          obtain ⟨_, preDep⟩ := body_prefix _ _ depRun
          have leg12 := allReplies_suffix (preDep ▸ leg11m)
          obtain ⟨r15, _, mapDepRun, hrun⟩ := body_bind_ok hrun
          obtain ⟨_, preMapDep⟩ := body_prefix _ _ mapDepRun
          have leg12m := allReplies_suffix (preMapDep ▸ leg12)
          cases r14 with
          | Err _ =>
            obtain ⟨_, _, _, mapDepRun⟩ := body_bind_ok mapDepRun
            cases Result.ok_injective (body_lift_ok mapDepRun).1
            cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).1
          | Ok u14 =>
            cases u14
            cases Result.ok_injective (body_lift_ok mapDepRun).1
            obtain ⟨vWr, input10, input11, checks7, input12, checks8, hvWr, hdecSrc, hcarSrc, hccrSrc, hirSrc,
                h1, h2, h3, h4, h5, h6⟩ :=
              generate_nested_accepted_post_deps wf9 leg12m hrun
            exact ⟨checks4, input6, input7, checks5, input8, checks6, i0, input9, aCtx, cCtx, known,
              vWr, input10, input11, checks7, input12, checks8,
              hreset, hdiSrc, hocSrc, hoccSrc, hi0, hdcSrc, haCtx, hcCtx, hkn, hdepSrc,
              hvWr, hdecSrc, hcarSrc, hccrSrc, hirSrc, h1, h2, h3, h4, h5, h6⟩

/-- An accepted legal generated `generate_nested` run replays to `generateNestedReply` for some
observed `ArcReplyOK` borrow reply, on both the flat and nested branches. -/
private theorem generate_nested_accepted_replay {cfg : limits.Config} {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s cfg checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      generateNestedReply reply s cfg checks inds ctors recnames .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), s', checks') := by
  have hrun' := hrun
  rw [Twin.Body.Kernel.inductive.generate_nested.eq_body] at hrun'
  obtain ⟨b, _, mayRun, hrun'⟩ := body_bind_ok hrun'
  have hmay := Leap.Host.Transfer.inductive.may_have_nested_src
    hstage.store.terms.store.terms.store.packed.base hstage.store.terms.store.terms.store.extra.base
    hstage.store.declMap hstage.store.nameMap hq mayRun
  cases b with
  | false => exact generate_nested_accepted_replay_flat hstage hstoreLevels hstoreMap hmay hq hrun
  | true =>
    obtain ⟨_, preMay⟩ := body_prefix _ _ mayRun
    have leg1 := allReplies_suffix (preMay ▸ hq)
    replace hrun' := (body_dite_pos (rfl : true = true)).symm.trans hrun'
    obtain ⟨⟨rNew, input1, checks1⟩, _, newRun, hrun'⟩ := body_bind_ok hrun'
    obtain ⟨hgrow1, hstage1, hstL1, hstM1, hnst1⟩ := nested_new_twin_frame hstage hwf hstoreLevels hstoreMap leg1 newRun
    obtain ⟨_, preNew⟩ := body_prefix _ _ newRun
    have leg2 := allReplies_suffix (preNew ▸ leg1)
    cases rNew with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun').1)).1
    | Ok nst0 =>
      obtain ⟨hnewSrc, _⟩ := EvalPollSim.inductive_nested_new_accepted
        ⟨hstage.store.terms.store.terms.store, hstage.store.terms.levels.mem⟩ hstage.store.levelMap
        hstage.store.keys.tables.1 hstage.store.declMap hstage.store.nameMap hstoreLevels hstoreMap leg1 newRun
      obtain ⟨⟨rRc, nst1, input2⟩, _, rcRun, hrun'⟩ := body_bind_ok hrun'
      have hrcSrc := EvalPollSim.inductive_nested_replace_ctors_src
        ⟨hstage1.store.terms.store.terms.store, hstage1.store.terms.levels.mem⟩ hstage1.store.levelMap
        hstage1.store.keys.tables.1 hstage1.store.keys.tables.2.1.base hstage1.store.nameIntern
        hstage1.store.declMap hstage1.store.nameMap leg2 rcRun
      obtain ⟨_, preRc⟩ := body_prefix _ _ rcRun
      have leg3 := allReplies_suffix (preRc ▸ leg2)
      obtain ⟨hgrow2, hstage2, hnst2⟩ := nested_replace_ctors_stage_core hstage1 (hnst1 nst0 rfl) hrcSrc
      have hgrow12 := hgrow1.trans hgrow2
      cases rRc with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun').1)).1
      | Ok uRc =>
        cases uRc
        obtain ⟨rGo, _, goRun, hrun'⟩ := body_bind_ok hrun'
        have hgoSrc := Leap.Host.Transfer.inductive.Nested.group_order_src
          hstage2.store.terms.store.terms.store.packed.base hstage2.store.terms.store.terms.store.extra.base
          hstage2.store.terms.store.terms.store.level_args.base hstage2.store.terms.store.terms.store.nats.base
          hstage2.store.terms.store.terms.store.strs.base hstage2.store.terms.levels.mem.base
          hstage2.store.declMap hstage2.store.keys.tables.1 leg3 goRun
        obtain ⟨_, preGo⟩ := body_prefix _ _ goRun
        have leg4 := allReplies_suffix (preGo ▸ leg3)
        cases rGo with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun').1)).1
        | Ok goOrd =>
          dsimp only at hrun'
          obtain ⟨s0, hs0, hrun'⟩ := body_bind_lift_ok hrun'
          cases Result.ok_injective hs0
          by_cases hzero : alloc.vec.Vec.len nst1.mapping = 0#usize
          · replace hrun' := (body_dite_pos hzero).symm.trans hrun'
            obtain ⟨_, _, hret⟩ := Leap.Refinement.Fixpoint.bind_eq_ok (body_lift_ok hrun').1
            cases (Prod.mk.inj (Result.ok_injective hret)).1
          · replace hrun' := (body_dite_neg hzero).symm.trans hrun'
            obtain ⟨nst2, hcnt, hrun'⟩ := body_bind_lift_ok hrun'
            obtain ⟨⟨rRn, input3⟩, _, rnRun, hrun'⟩ := body_bind_ok hrun'
            have hrnSrc := Leap.Host.Transfer.inductive.Nested.recursor_names_src
              hstage2.store.keys.tables.1.base hstage2.store.keys.tables.2.1.base
              hstage2.store.nameIntern hstage2.store.nameMap hstage2.store.declMap leg4 rnRun
            obtain ⟨_, preRn⟩ := body_prefix _ _ rnRun
            have leg5 := allReplies_suffix (preRn ▸ leg4)
            have hwf2 := hwf.extend hstage.store hstage2.store hgrow12
            have hns12 := arenaLen_le_of_extends hstage.store.keys.tables.1 hstage2.store.keys.tables.1 hgrow12.2.2.2.2.1
            obtain ⟨_, hstage3, hnst3, _, hallocOK⟩ := nested_recursor_names_stage_core hstage2 hnst2
              (fun i hi => (hwf2.1 i hi).2) (fun n hn => (hrecn n hn).trans_le hns12) hcnt hrnSrc
            cases rRn with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun').1)).1
            | Ok allocated =>
              obtain ⟨aux, recmap⟩ := allocated
              obtain ⟨_, hauxB, hmapB⟩ := hallocOK aux recmap rfl
              obtain ⟨⟨rAux, input4, cap'⟩, _, auxRun, hrun'⟩ := body_bind_ok hrun'
              obtain ⟨_, preAux⟩ := body_prefix _ _ auxRun
              have leg6 := allReplies_suffix (preAux ▸ leg5)
              have hrmB : ∀ p ∈ recmap.val, p.1.val < arenaLen input3.env.names ∧ p.2.val < arenaLen input3.env.names :=
                fun p hp => ⟨(hmapB p hp).1, (hmapB p hp).2.1⟩
              obtain ⟨hauxOk, _⟩ := with_saved_decls_gen_aux_twin_frame hstage3 hnst3 hauxB hrmB hstL1 hstM1 leg5 auxRun
              cases rAux with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun').1)).1
              | Ok valAux =>
                obtain ⟨recV, reflV, resV, idxV, restored⟩ := valAux
                obtain ⟨r0, hr0Ok, hauxSrc⟩ := with_saved_decls_gen_aux_accepted_of_twin
                  ⟨hstage3.store.terms.store.terms.store, hstage3.store.terms.levels.mem⟩ hstage3.store.levelMap
                  hstage3.store.keys.tables.1 hstage3.store.keys.tables.2.1.base hstage3.store.nameIntern
                  hstage3.store.declMap hstage3.store.nameMap hstage3.views.closures hstL1 hstM1 leg5 auxRun
                obtain ⟨_, hstage4, hnst4, _⟩ := hauxOk recV reflV resV idxV restored rfl
                obtain ⟨⟨rZr, input5⟩, _, zrRun, hrun'⟩ := body_bind_ok hrun'
                obtain ⟨_, preZr⟩ := body_prefix _ _ zrRun
                have leg7 := allReplies_suffix (preZr ▸ leg6)
                obtain ⟨_, hstage5⟩ := nested_check_zero_rank_twin_frame hstage4 hnst4.terms leg6 zrRun
                cases rZr with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun').1)).1
                | Ok uZr =>
                  cases uZr
                  have hzrSrc := nested_check_zero_rank_accepted hstage4 hnst4.terms leg6 zrRun
                  obtain ⟨checks4, input6, input7, checks5, input8, checks6, i0, input9, aCtx, cCtx, known,
                      vWr, input10, input11, checks7, input12, checks8,
                      hreset, hdiSrc, hocSrc, hoccSrc, hi0, hdcSrc, haCtx, hcCtx, hkn, hdepSrc,
                      hvWr, hdecSrc, hcarSrc, hccrSrc, hirSrc, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
                    generate_nested_accepted_post_zero_rank hstage5 leg7 hrun'
                  let reply : env.Environment → DeclMapReply :=
                    fun ev => @ite _ (ev = input3.env) (Classical.propDecidable _) r0 (deviceReply ev)
                  refine ⟨reply, fun ev => ?_, ?_⟩
                  · dsimp only [reply]
                    split
                    · next he => exact he ▸ hr0Ok
                    · exact deviceReply_arcReplyOK ev
                  · have hrep : reply input3.env = r0 := by simp [reply]
                    exact generate_nested_reply_of_steps hmay hnewSrc hrcSrc hgoSrc hzero hcnt hrnSrc
                      (hrep.symm ▸ hauxSrc) hzrSrc hreset hdiSrc hocSrc hoccSrc hi0 hdcSrc haCtx hcCtx
                      hkn hdepSrc hvWr hdecSrc hcarSrc hccrSrc hirSrc

/-- Accepted name reservation leaves the formers and constructors untaken, so no caller row
denotes or holds them. -/
theorem BlockStageCore.reserve_names_fresh {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : Slice inductive.Rec}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hcall : inductive.reserve_names s inds ctors recs = .ok (.Ok used)) :
    (∀ ind ∈ inds.val, ∀ row ∈ rows, ¬ DenotesName s ind.d.«name» row.name) ∧
    (∀ c ∈ ctors.val, ∀ row ∈ rows, ¬ DenotesName s c.d.«name» row.name) ∧
    (∀ n d, g.rows n = some d → n ∉ inds.val.map (·.d.«name»)) := by
  obtain ⟨_, untaken, _⟩ := reserve_names_sound hcall
  have absent : ∀ n ∈ blockNames inds.val ctors.val recs.val, g.rows n = none :=
    fun n mem => taken_false_rows hstage.store.envRows (untaken n mem)
  have fresh : ∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ row ∈ rows, ¬ DenotesName s n row.name := by
    intro n mem row rowMem den
    obtain ⟨h, raw, present, rowDen⟩ := hstage.forward row rowMem
    change g.rows h = some raw at present
    have named : DenotesName s h row.name := hstage.store.envRows.names h raw present ▸ rowDen.name
    have same := DenotesName.inj hstage.store.keys den named
    subst same
    rw [absent n mem] at present
    cases present
  refine ⟨fun ind mem => fresh _ (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨ind, mem, rfl⟩))))),
    fun c mem => fresh _ (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨c, mem, rfl⟩))))),
    fun n d present mem => ?_⟩
  rw [absent n (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))] at present
  cases present

/-- An accepted recursor-name check leaves the primary recursor names untaken, so no caller row
denotes them. -/
theorem BlockStageCore.check_recursor_names_fresh {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} {recnames names : Slice U32} {ctors : Slice inductive.Ctor}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hcall : inductive.check_recursor_names s recnames names ctors = .ok (.Ok ())) :
    ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name := by
  intro n mem row rowMem den
  have absent := taken_false_rows hstage.store.envRows (check_recursor_names_sound hcall n mem).1
  obtain ⟨h, raw, present, rowDen⟩ := hstage.forward row rowMem
  have named : DenotesName s h row.name := hstage.store.envRows.names h raw present ▸ rowDen.name
  have same := DenotesName.inj hstage.store.keys den named
  subst same
  rw [absent] at present
  cases present

/-- Shared per-segment stage and source-equation derivations for `check_block_with_store`,
used by both `check_block_with_store_run_frame` (both exits) and `check_block_with_store_accepted_src` (accepted). -/
private theorem check_block_with_store_stages {s taken : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks : nbe.Store} {o : Option InputId}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header) :
    BlockStageCore taken g rows List.nil taken checks ∧
    (∀ r q q₁, AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_block_closed taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_closed taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).entry q = .ok (r, q₁) →
      inductive.check_block_closed taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated = .ok r) ∧
    (∀ r input1 q q₂, AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_block_literals taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_literals taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).entry q = .ok ((r, input1), q₂) →
      inductive.check_block_literals taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (r, input1) ∧
      BlockStageCore taken g rows List.nil input1 checks ∧ input1.env = taken.env) ∧
    (∀ input1 (recs : Slice inductive.Rec) r q q₃,
      BlockStageCore taken g rows List.nil input1 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.reserve_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) recs).eval
        (Twin.Body.Kernel.inductive.reserve_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) recs).entry q = .ok (r, q₃) →
      inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = .ok r ∧
      ∀ used, r = .Ok used →
        (∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input1 ind.d.«name» row.name) ∧
        (∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input1 c.d.«name» row.name) ∧
        (∀ n d, g.rows n = some d → n ∉ (alloc.vec.Vec.deref inds).val.map (·.d.«name»))) ∧
    (∀ input1 u r q q₄,
      BlockStageCore taken g rows List.nil input1 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref header.ps) header.np (alloc.vec.Vec.deref header.names)
          (alloc.vec.Vec.deref header.levels) u).eval
        (Twin.Body.Kernel.inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref header.ps) header.np (alloc.vec.Vec.deref header.names)
          (alloc.vec.Vec.deref header.levels) u).entry q = .ok (r, q₄) →
      inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps)
        header.np (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) u = .ok r) ∧
    (∀ input1 r q q₅,
      BlockStageCore taken g rows List.nil input1 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors)).eval
        (Twin.Body.Kernel.inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors)).entry q = .ok (r, q₅) →
      inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = .ok r) ∧
    (∀ input1 recnames input3 q q₆,
      BlockStageCore taken g rows List.nil input1 checks →
      input1.env = taken.env →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names)).eval
        (Twin.Body.Kernel.inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names)).entry q =
        .ok ((recnames, input3), q₆) →
      inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) ∧
      ArenasExtend input1 input3 ∧ BlockStageCore taken g rows List.nil input3 checks ∧
      (∀ n ∈ recnames.val, n.val < arenaLen input3.env.names) ∧
      BlockInputsWF input1 (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val ∧
      BlockInputsWF input3 (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val) ∧
    (∀ input3 recnames r q q₇,
      BlockStageCore taken g rows List.nil input3 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames)
          (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors)).eval
        (Twin.Body.Kernel.inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames)
          (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors)).entry q = .ok (r, q₇) →
      inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames) (alloc.vec.Vec.deref header.names)
        (alloc.vec.Vec.deref ctors) = .ok r ∧
      (r = .Ok () → ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName input3 n row.name)) ∧
    (∀ input3 input4 input5 (recursive reflexive : Bool) (nested : Usize) (result : U32) (idx : alloc.vec.Vec U32)
        q q₉,
      BlockStageCore taken g rows List.nil input3 checks →
      BlockInputsWF input3 (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val →
      ArenasExtend input3 input4 → NeutralFailCore taken input4 g rows → CacheTracked input4 →
      (∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∃ x, lookupDeclInMap input4.env.decls ind.d.«name» = .ok (some x)) →
      (∀ n d, g.rows n = some d → lookupDeclInMap input4.env.decls n = .ok (some d)) →
      (∀ n d, g.rows n = some d → n ∉ (alloc.vec.Vec.deref inds).val.map (·.d.«name»)) →
      result.val < arenaLen input4.t.u.levels →
      (∀ lv ∈ idx.val, lv.val < arenaLen input4.t.u.levels) →
      (∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name) →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive
          nested result (alloc.vec.Vec.deref idx)).eval
        (Twin.Body.Kernel.inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive
          nested result (alloc.vec.Vec.deref idx)).entry q = .ok (input5, q₉) →
      inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive nested result
        (alloc.vec.Vec.deref idx) = .ok input5 ∧
      ArenasExtend input4 input5 ∧ NeutralFailCore taken input5 g rows ∧ BlockPackedFrame input4 input5 ∧
      CacheTracked input5) ∧
    (∀ input5 used' r out q q₁₀,
      NeutralFailCore taken input5 g rows → CacheTracked input5 →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.validate_all input5 used').eval
        (Twin.Body.Kernel.inductive.validate_all input5 used').entry q = .ok ((r, out), q₁₀) →
      inductive.validate_all input5 used' = .ok (r, out) ∧
      NeutralFailCore taken out g rows ∧ BlockPackedFrame input5 out) := by
  have entry := BlockStageCore.of_split hin hsplit
  have wf0 : BlockInputsWF taken (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val := by
    simpa only [vec_deref_val] using hwf.extend hin.store entry.store hsplit.core.grow
  have headerNames : ∀ n ∈ header.names.val, n.val < arenaLen taken.env.names := by
    intro n mem
    rw [hsplit.env_eq]
    exact hhdr.1 n mem
  refine ⟨entry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r q q₁ hq closed
    exact Leap.Host.Transfer.inductive.check_block_closed_src entry.store.keys.tables.1
      entry.store.terms.store.terms.store.packed hq closed
  · intro r input1 q q₂ hq lit
    have litSrc := check_block_literals_src entry.store entry.views hq lit
    have stage1 := entry.check_block_literals litSrc
    obtain ⟨_, litShape⟩ := check_block_literals_spk litSrc
    exact ⟨litSrc, stage1, by rw [litShape]⟩
  · intro input1 recs r q q₃ stage1 hq names
    have namesSrc := Leap.Host.Transfer.inductive.reserve_names_src stage1.store.declMap
      stage1.store.keys.tables.2.1.base stage1.store.keys.tables.1.base hq names
    refine ⟨namesSrc, fun used hr => ?_⟩
    subst hr
    exact stage1.reserve_names_fresh namesSrc
  · intro input1 u r q q₄ stage1 hq params
    exact Leap.Host.Transfer.inductive.check_ctor_params_src stage1.store.terms.store.terms.store.packed
      stage1.store.terms.store.terms.store.extra stage1.store.terms.store.terms.store.level_args
      stage1.store.keys.tables.1 stage1.store.nameMap hq params
  · intro input1 r q q₅ stage1 hq noNested
    exact Leap.Host.Transfer.inductive.reject_block_nested_names_src stage1.store.terms.store.terms.store.packed
      stage1.store.terms.store.terms.store.extra stage1.store.keys.tables.2.1 stage1.store.keys.tables.1 hq noNested
  · intro input1 recnames input3 q q₆ stage1 env1 hq recRun
    have recSrc := Leap.Host.Transfer.inductive.reserved_recursor_names_src stage1.store.keys.tables.1.base
      stage1.store.keys.tables.2.1.base stage1.store.nameIntern stage1.store.nameMap hq recRun
    obtain ⟨grow3, stage3, recBound⟩ := stage1.reserved_recursor_names
      (by intro n mem; rw [env1]; exact headerNames n (by simpa only [vec_deref_val] using mem)) recSrc
    have wf1 := wf0.extend entry.store stage1.store stage1.arenas
    have wf3 := wf1.extend stage1.store stage3.store grow3
    exact ⟨recSrc, grow3, stage3, recBound, wf1, wf3⟩
  · intro input3 recnames r q q₇ stage3 hq validRec
    have recOk := Leap.Host.Transfer.inductive.check_recursor_names_src stage3.store.declMap
      stage3.store.keys.tables.2.1.base hq validRec
    refine ⟨recOk, fun hr => ?_⟩
    subst hr
    simpa only [vec_deref_val] using stage3.check_recursor_names_fresh recOk
  · intro input3 input4 input5 recursive reflexive nested result idx q q₉ stage3 wf3 grow4 core4 track4
      present4 kept4 baseFresh resultBound idxBound formers3 hq install
    obtain ⟨_, store4, _⟩ := core4.table
    have installSrc := Leap.Host.Transfer.inductive.install_inductive_metadata_src store4.declMap hq install
    have wf4 := wf3.extend stage3.store store4 grow4
    obtain ⟨grow5, core5, packed5⟩ := install_inductive_metadata_core core4 entry.caches entry.store.envRows
      core4.kept.1 core4.grow kept4 baseFresh wf4.1
      resultBound (by simpa only [vec_deref_val] using idxBound)
      (fun ind mem => fresh_names_extend (formers3 ind mem) stage3.store.keys ((wf3.1 ind mem).2.1.1) grow4)
      installSrc
    have track5 := install_inductive_metadata_trackP cacheTracked_trackPred installSrc track4 present4
    exact ⟨installSrc, grow5, core5, packed5, track5⟩
  · intro input5 used' r out q q₁₀ core5 track5 hq validate
    obtain ⟨_, store5, _⟩ := core5.table
    have views5 : BlockViewReads input5 := by
      have same : input5.views = taken.views := core5.frame.1
      exact ⟨fun current => same ▸ entry.views.closures current⟩
    have validateSrc := Leap.Host.Transfer.inductive.validate_all_src store5 views5.closures hq validate
    obtain ⟨-, -, core6, packed6⟩ := validate_all_neutral_frame core5 track5 validateSrc
    exact ⟨validateSrc, core6, packed6⟩

/-- On every result, cancellation included, the generated `check_block_with_store` run
(`.Generated`) from the recorded input of the split keeps the failed core without the views and the packed storage. -/
private theorem check_block_with_store_run_frame {cfg : limits.Config} {s taken checked : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken cfg checks inds ctors header .Generated
      body.eval body.entry q = .ok ((result, checked, checks'), rest)) :
    NeutralFailCore taken checked g rows ∧ BlockPackedFrame taken checked := by
  obtain ⟨entry, -, hLitStage, hReserveStage, -, -, hRecNameStage, hCheckRecStage, hInstallStage, hValStage⟩ :=
    check_block_with_store_stages (o := o) hin hsplit hwf hhdr
  have exit {cur : parse.Input} (stage : BlockStageCore taken g rows List.nil cur checks) :
      NeutralFailCore taken cur g rows ∧ BlockPackedFrame taken cur :=
    ⟨stage.neutralFailCore, stage.packed⟩
  dsimp only at hrun
  rw [Twin.Body.Kernel.inductive.check_block_with_store.eq_body] at hrun
  obtain ⟨rClosed, q₁, closed, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₁⟩ := body_prefix _ _ closed
  have hq₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (cut₁ ▸ hq)
  cases rClosed with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit entry
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, q₂, lit, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₂⟩ := body_prefix _ _ lit
  have hq₂ : AllReplies (LegalReply pureClosures o) q₂ := allReplies_suffix (cut₂ ▸ hq₁)
  obtain ⟨-, stage1, env1⟩ := hLitStage rLit input1 q₁ q₂ hq₁ lit
  cases rLit with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨s4, q₃, front, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, -, front⟩ := body_bind_lift_ok front
  obtain ⟨rNames, q₃', names, front⟩ := body_bind_ok front
  obtain ⟨hs4, hq₃⟩ := body_lift_ok front
  subst hq₃
  obtain ⟨_, cut₃⟩ := body_prefix _ _ names
  have hq₃ := allReplies_suffix (cut₃ ▸ hq₂)
  cases rNames with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at hrun
  obtain ⟨-, hFresh1⟩ := hReserveStage input1 _ (.Ok used) q₂ q₃ stage1 hq₂ names
  obtain ⟨formersFresh, ctorsFresh, baseFresh⟩ := hFresh1 used rfl
  obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨rMeta, hmeta, hrun⟩ := body_bind_lift_ok hrun
  cases rMeta with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨rParams, q₄, params, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₄⟩ := body_prefix _ _ params
  have hq₄ : AllReplies (LegalReply pureClosures o) q₄ := allReplies_suffix (cut₄ ▸ hq₃)
  cases rParams with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨rNested, q₅, noNested, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₅⟩ := body_prefix _ _ noNested
  have hq₅ : AllReplies (LegalReply pureClosures o) q₅ := allReplies_suffix (cut₅ ▸ hq₄)
  cases rNested with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨⟨recnames, input3⟩, q₆, recRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₆⟩ := body_prefix _ _ recRun
  have hq₆ : AllReplies (LegalReply pureClosures o) q₆ := allReplies_suffix (cut₆ ▸ hq₅)
  obtain ⟨-, grow3, stage3, recBound, wf1, wf3⟩ := hRecNameStage input1 recnames input3 q₅ q₆ stage1 env1 hq₅ recRun
  obtain ⟨rRec, q₇, validRec, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₇⟩ := body_prefix _ _ validRec
  have hq₇ : AllReplies (LegalReply pureClosures o) q₇ := allReplies_suffix (cut₇ ▸ hq₆)
  cases rRec with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage3
  | Ok _ =>
  obtain ⟨-, hRecFresh⟩ := hCheckRecStage input3 recnames (.Ok ()) q₆ q₇ stage3 hq₆ validRec
  have recFresh := hRecFresh rfl
  have formers3 : ∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name :=
    fun ind mem => fresh_names_extend (formersFresh ind mem) stage1.store.keys ((wf1.1 ind mem).2.1.1) grow3
  have ctors3 : ∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input3 c.d.«name» row.name :=
    fun c mem => fresh_names_extend (ctorsFresh c mem) stage1.store.keys ((wf1.2 c mem).2.1.1) grow3
  obtain ⟨⟨answer, input4, outChecks⟩, q₈, generate, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₈⟩ := body_prefix _ _ generate
  have hq₈ : AllReplies (LegalReply pureClosures o) q₈ := allReplies_suffix (cut₈ ▸ hq₇)
  obtain ⟨_, _, storeInv, -⟩ := hsplit.storeInv
  obtain ⟨grow4, core4, packed4, settledDecls⟩ := generate_nested_run_frame stage3 wf3
    (by simpa only [vec_deref_val] using recBound)
    ⟨formers3, ctors3, by simpa only [vec_deref_val] using recFresh⟩
    storeInv.levels.mem storeInv.clearable.uFlat hq₇ generate
  cases answer with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact ⟨core4, packed4⟩
  | Ok package =>
  obtain ⟨generated, recursive, reflexive, nested, result, idx⟩ := package
  dsimp only at hrun
  obtain ⟨track4, present4, kept4, -, resultBound, idxBound⟩ := settledDecls _ _ _ _ _ _ rfl
  obtain ⟨iter, startIter, hrun⟩ := body_bind_lift_ok hrun
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at startIter
  cases Result.ok_injective startIter
  obtain ⟨_, -, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨input5, q₉, install, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₉⟩ := body_prefix _ _ install
  have hq₉ : AllReplies (LegalReply pureClosures o) q₉ := allReplies_suffix (cut₉ ▸ hq₈)
  obtain ⟨-, -, core5, packed5, track5⟩ := hInstallStage input3 input4 input5 recursive reflexive nested result idx
    q₈ q₉ stage3 wf3 grow4 core4 track4 present4 kept4 baseFresh resultBound idxBound formers3 hq₈ install
  obtain ⟨⟨answer, out⟩, q₁₀, validate, hrun⟩ := body_bind_ok hrun
  obtain ⟨-, core6, packed6⟩ := hValStage input5 _ answer out q₉ q₁₀ core5 track5 hq₉ validate
  obtain ⟨mapped, q₁₁, map, hrun⟩ := body_bind_ok hrun
  obtain ⟨h, -⟩ := body_lift_ok hrun
  cases Result.ok_injective h
  exact ⟨core6, packed4.trans (packed5.trans packed6)⟩

/-- An accepted legal generated `check_block_with_store` run replays once to
`checkBlockWithStoreReply` for an `ArcReplyOK` borrow reply, carrying the written-out legal generation subrun.
The two store invariants for `generate_nested_accepted_replay` come from `hsplit.storeInv`. -/
private theorem check_block_with_store_accepted_src {cfg : limits.Config} {s taken checked : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken cfg checks inds ctors header .Generated
      body.eval body.entry q = .ok ((.Ok (), checked, checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      checkBlockWithStoreReply reply taken cfg checks inds ctors header .Generated = .ok (.Ok (), checked, checks') ∧
      (∀ input1 input3 recnames pkg out outStore,
        inductive.check_block_literals taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
          .ok (.Ok (), input1) →
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) →
        generateNestedReply reply input3 cfg checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) .Generated = .ok (.Ok pkg, out, outStore) →
        ∃ q' rest', AllReplies (LegalReply pureClosures o) q' ∧
          (Twin.Body.Kernel.inductive.generate_nested input3 cfg checks (alloc.vec.Vec.deref inds)
            (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref recnames) .Generated).eval
          (Twin.Body.Kernel.inductive.generate_nested input3 cfg checks (alloc.vec.Vec.deref inds)
            (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref recnames) .Generated).entry q' =
            .ok ((.Ok pkg, out, outStore), rest')) := by
  obtain ⟨first, input1, input3, input4, input5, used, recnames, generated, recursive, reflexive, nested, result,
    idx, used', recs, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, hfirst, hrecs, closed, lit, names, hmeta, params,
    noNested, recRun, validRec, generate, extend, install, validate⟩ := check_block_with_store_accepted_runs hrun
  obtain ⟨_, cut₁⟩ := body_prefix _ _ closed
  have hq₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (cut₁ ▸ hq)
  obtain ⟨_, cut₂⟩ := body_prefix _ _ lit
  have hq₂ : AllReplies (LegalReply pureClosures o) q₂ := allReplies_suffix (cut₂ ▸ hq₁)
  obtain ⟨_, cut₃⟩ := body_prefix _ _ names
  have hq₃ : AllReplies (LegalReply pureClosures o) q₃ := allReplies_suffix (cut₃ ▸ hq₂)
  obtain ⟨_, cut₄⟩ := body_prefix _ _ params
  have hq₄ : AllReplies (LegalReply pureClosures o) q₄ := allReplies_suffix (cut₄ ▸ hq₃)
  obtain ⟨_, cut₅⟩ := body_prefix _ _ noNested
  have hq₅ : AllReplies (LegalReply pureClosures o) q₅ := allReplies_suffix (cut₅ ▸ hq₄)
  obtain ⟨_, cut₆⟩ := body_prefix _ _ recRun
  have hq₆ : AllReplies (LegalReply pureClosures o) q₆ := allReplies_suffix (cut₆ ▸ hq₅)
  obtain ⟨_, cut₇⟩ := body_prefix _ _ validRec
  have hq₇ : AllReplies (LegalReply pureClosures o) q₇ := allReplies_suffix (cut₇ ▸ hq₆)
  obtain ⟨_, cut₈⟩ := body_prefix _ _ generate
  have hq₈ : AllReplies (LegalReply pureClosures o) q₈ := allReplies_suffix (cut₈ ▸ hq₇)
  obtain ⟨_, cut₉⟩ := body_prefix _ _ install
  have hq₉ : AllReplies (LegalReply pureClosures o) q₉ := allReplies_suffix (cut₉ ▸ hq₈)
  obtain ⟨-, hClosedStage, hLitStage, hReserveStage, hParamsStage, hNestedStage, hRecNameStage, hCheckRecStage,
    hInstallStage, hValStage⟩ := check_block_with_store_stages (o := o) hin hsplit hwf hhdr
  have closedSrc := hClosedStage (.Ok ()) q q₁ hq closed
  obtain ⟨litSrc, stage1, env1⟩ := hLitStage (.Ok ()) input1 q₁ q₂ hq₁ lit
  obtain ⟨namesSrc, hFresh1⟩ := hReserveStage input1 recs (.Ok used) q₂ q₃ stage1 hq₂ names
  obtain ⟨formersFresh, ctorsFresh, baseFresh⟩ := hFresh1 used rfl
  have paramsSrc := hParamsStage input1 first.d.unsafe_ (.Ok ()) q₃ q₄ stage1 hq₃ params
  have nestedSrc := hNestedStage input1 (.Ok ()) q₄ q₅ stage1 hq₄ noNested
  obtain ⟨recSrc, grow3, stage3, recBound, wf1, wf3⟩ := hRecNameStage input1 recnames input3 q₅ q₆ stage1 env1 hq₅ recRun
  obtain ⟨checkRecSrc, hRecFresh⟩ := hCheckRecStage input3 recnames (.Ok ()) q₆ q₇ stage3 hq₆ validRec
  have recFresh := hRecFresh rfl
  have formers3 : ∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name :=
    fun ind mem => fresh_names_extend (formersFresh ind mem) stage1.store.keys ((wf1.1 ind mem).2.1.1) grow3
  have ctors3 : ∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input3 c.d.«name» row.name :=
    fun c mem => fresh_names_extend (ctorsFresh c mem) stage1.store.keys ((wf1.2 c mem).2.1.1) grow3
  obtain ⟨_, _, storeInv, -⟩ := hsplit.storeInv
  obtain ⟨grow4, core4, -, settledDecls⟩ := generate_nested_run_frame stage3 wf3
    (by simpa only [vec_deref_val] using recBound)
    ⟨formers3, ctors3, by simpa only [vec_deref_val] using recFresh⟩
    storeInv.levels.mem storeInv.clearable.uFlat hq₇ generate
  obtain ⟨track4, present4, kept4, -, resultBound, idxBound⟩ := settledDecls _ _ _ _ _ _ rfl
  obtain ⟨reply, hreply, genSrc⟩ := generate_nested_accepted_replay stage3 wf3
    (by simpa only [vec_deref_val] using recBound) storeInv.levels.mem storeInv.clearable.uFlat hq₇ generate
  obtain ⟨installSrc, -, core5, -, track5⟩ := hInstallStage input3 input4 input5 recursive reflexive nested result idx
    q₈ q₉ stage3 wf3 grow4 core4 track4 present4 kept4 baseFresh resultBound idxBound formers3 hq₈ install
  obtain ⟨validateSrc, -, -⟩ := hValStage input5 used' (.Ok ()) checked q₉ rest core5 track5 hq₉ validate
  refine ⟨reply, hreply, ?_, ?_⟩
  · unfold checkBlockWithStoreReply
    have hiter : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
        alloc.alloc.Global generated = .ok { slice := generated.slice, i := 0 } := rfl
    have hmap : core.result.Result.map_err
        inductive.check_block_with_store.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
        (.Ok ()) (checked, inds, ctors, generated) = .ok (.Ok ()) := rfl
    exact EvalPollSim.bind_ok_of closedSrc
      (EvalPollSim.bind_ok_of litSrc
        (EvalPollSim.bind_ok_of
          (EvalPollSim.bind_ok_of hrecs (EvalPollSim.bind_ok_of namesSrc rfl))
          (EvalPollSim.bind_ok_of hfirst
            (EvalPollSim.bind_ok_of hmeta
              (EvalPollSim.bind_ok_of paramsSrc
                (EvalPollSim.bind_ok_of nestedSrc
                  (EvalPollSim.bind_ok_of recSrc
                    (EvalPollSim.bind_ok_of checkRecSrc
                      (EvalPollSim.bind_ok_of genSrc
                        (EvalPollSim.bind_ok_of hiter
                          (EvalPollSim.bind_ok_of extend
                            (EvalPollSim.bind_ok_of installSrc
                              (EvalPollSim.bind_ok_of validateSrc
                                (EvalPollSim.bind_ok_of hmap rfl))))))))))))))
  · intro input1' input3' recnames' pkg' out' outStore' hlit' hrecn' hgen'
    have h1 : input1' = input1 := by
      have := Result.ok_injective (hlit'.symm.trans litSrc)
      exact (Prod.mk.inj this).2
    subst h1
    have h3 := Result.ok_injective (hrecn'.symm.trans recSrc)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have h4 := Result.ok_injective (hgen'.symm.trans genSrc)
    obtain ⟨hOk, rfl, rfl⟩ := Prod.mk.inj h4
    cases hOk
    exact ⟨q₇, q₈, hq₇, generate⟩

/-- Arm-facing split for an accepted generated `check_block_with_store` run. Replays once via
`check_block_with_store_accepted_src`, derives distinctness for `LoweredBlock.denotes` from that replay, and invokes
`check_block_split_route`. -/
private theorem check_block_accepted_split {cfg : limits.Config} {s₀ s taken checked s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin₀ : BlockInputNeutral s₀ k g rows) (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) (shape : s = { s₀ with t := s.t })
    (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken cfg checks inds ctors header .Generated
      body.eval body.entry q = .ok ((.Ok (), checked, checks'), rest))
    (hreturn : parse.Input.return_package_verdicts checked checks' = .ok s') :
    ∃ b : Model.BlockDecl, DenotesInductiveBlock s₀ block b ∧
      ∃ (first : inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result : U32)
        (idx : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (sp : List Model.Name) (rs : List Model.Row),
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        (blockSafeB b = true → Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        DeclCountGrowth s.env s'.env
          (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val).length ∧
        ∃ rows' : U32 → Option env.Decl,
          List.Forall₂ (DenotesRow s')
            (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs ∧
          (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, g.rows d.«name» = none) ∧
          (∀ h d, rows' h = some d ↔ g.rows h = some d ∨
            (d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val ∧ d.«name» = h)) ∧
          ((blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val).map (·.«name»)).Nodup ∧
          Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
          (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
          SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
          (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val,
            d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
            ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
          RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
          RepCaches s' { g with rows := rows' } ∧
          RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
            { g with rows := rows' } ∧
          DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
          (RepPhys s g.rows → RepPhys s' rows') := by
  have wf := LoweredBlock.inputsWF hin₀.store.keys hin₀.store.terms hin₀.store.termNames lowered
  obtain ⟨reply, hreply, hcheck, hgenRun⟩ := check_block_with_store_accepted_src hin hsplit wf.1 wf.2 hq hrun
  obtain ⟨_, recs, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hrecs, -, -, hreserve, -⟩ :=
    check_block_with_store_reply_accepted hcheck
  have hdistinct : (blockNames inds.val ctors.val List.nil).Nodup := by
    simpa only [vec_deref_val, hrecs] using (reserve_names_sound hreserve).1
  obtain ⟨b, hdenBlock, hdenInputs, hord⟩ := LoweredBlock.denotes hin₀ lowered shape hdistinct
  have hidC := LoweredBlock.ctors_identity lowered
  have hfieldsC := LoweredBlock.ctors_fields lowered
  exact ⟨b, hdenBlock,
    check_block_split_route hin hinv wf.1 wf.2 hdenInputs
      (by rw [← hdenBlock.1]; exact block.params.hBounds) hidC hfieldsC hord hsplit hreply hcheck hgenRun hreturn⟩

/-- On every result, cancellation included, the generated `check_block` run (`.Generated`)
from the neutral block input keeps the failed core without the views and the packed storage frame. -/
private theorem check_block_run_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' := by
  obtain ⟨rest, run0⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.inductive.check_block.eq_body] at run0
  obtain ⟨lim, start, limRun, cont⟩ := body_bind_ok run0
  obtain ⟨_, rfl⟩ := body_read_ok limRun
  replace hq := allReplies_suffix (u := [_]) hq
  obtain ⟨⟨checks, taken⟩, mid, takeRun, run1⟩ := body_bind_ok cont
  have split := package_store_split_runP (g := g) (modelRows := rows) hin.store hin.unpoisoned hin.forward hin.marks
    ⟨hin.caches.baseHolder, hin.caches.constant⟩ hin.checkers hin.caches.cached hin.caches.declsClosed
    hin.caches.packageHolder hq takeRun
  obtain ⟨used, rfl⟩ := body_prefix _ _ takeRun
  obtain ⟨⟨r, checked, checks'⟩, mid₂, contRun, run2⟩ := body_bind_ok run1
  obtain ⟨cont, contPacked⟩ := check_block_with_store_run_frame hin split hwf hhdr (allReplies_suffix hq) contRun
  obtain ⟨writeback, -⟩ := body_lift_ok run2
  obtain ⟨s₃, returned, eq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok writeback
  cases Result.ok_injective eq
  rw [return_package_verdicts_eq returned]
  exact ⟨(split.core.trans cont).packageVerdicts, split.packed.trans (contPacked.trans { BlockPackedFrame.refl checked with
      extending := fun _ base => let ⟨witness⟩ := base; ⟨{ witness with }⟩ })⟩

/-- A generated `check_block` run (`.Generated`) on a legal cursor, from the neutral
input before and after the lowering, accepts with the checked block or refuses with the failed core without the views,
cancellation included. On acceptance the submitted block denotes the checked model block; a refusal carries no
denotation. Validation (S7) is part of this run. On acceptance the declaration map grows by the installed rows
when it has room (the `mapLen` conjunct), which the module route uses for its declaration count. -/
theorem check_block_neutral_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s₀ : parse.Input} {block : declaration.InductiveBlock} {ctors0 : alloc.vec.Vec inductive.Ctor}
    (hin₀ : BlockInputNeutral s₀ k g rows) (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) (shape : s = { s₀ with t := s.t })
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s₀ block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  have wf := LoweredBlock.inputsWF hin₀.store.keys hin₀.store.terms hin₀.store.termNames lowered
  obtain ⟨core, packed⟩ := check_block_run_frame hin wf.1 wf.2 hq hrun
  refine ⟨fun settledDecls => ?_, fun _ _ => ⟨core, packed, fun phys => ?_⟩⟩
  · subst settledDecls
    obtain ⟨rest, run0⟩ := of_bodyAt hrun
    rw [Twin.Body.Kernel.inductive.check_block.eq_body] at run0
    obtain ⟨lim, start, limRun, cont⟩ := body_bind_ok run0
    obtain ⟨_, rfl⟩ := body_read_ok limRun
    replace hq := allReplies_suffix (u := [_]) hq
    obtain ⟨⟨checks, taken⟩, mid, takeRun, run1⟩ := body_bind_ok cont
    have split := package_store_split_runP (g := g) (modelRows := rows) hin.store hin.unpoisoned hin.forward hin.marks
      ⟨hin.caches.baseHolder, hin.caches.constant⟩ hin.checkers hin.caches.cached hin.caches.declsClosed
      hin.caches.packageHolder hq takeRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ takeRun
    obtain ⟨⟨r, checked, checks'⟩, mid₂, contRun, run2⟩ := body_bind_ok run1
    obtain ⟨writeback, -⟩ := body_lift_ok run2
    obtain ⟨s₃, returned, eq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok writeback
    cases Result.ok_injective eq
    obtain ⟨b, denBlock, first, recursive, reflexive, nested, result, idx, generated, sp, rs, spelled, rowsOf, checksM,
      cone, witness, count, rows', denote, fresh, table, nodup, -, -, safeRefs, mentions, store, partialShape, live,
      caches, jobs, identity, physKeep⟩ :=
      check_block_accepted_split hin₀ hin hinv lowered shape split (allReplies_suffix hq) contRun returned
    exact ⟨b, sp, rs, _, rows', denBlock, spelled, core.unpoisoned, denote, fresh, table, nodup, rowsOf, checksM,
      cone, safeRefs, mentions, witness, store, partialShape, live, caches, jobs, identity,
      caches.stringPackageSafe, caches.cached, core.grow, core.frame, core.marks, core.kept, packed, count, physKeep⟩
  · obtain ⟨rows', store, forward⟩ := core.table
    exact ⟨rows', phys.core.of_core_frame store packed, forward⟩

/-- A generated `add_typed` run on a legal cursor, from the neutral input, accepts with the checked
block or refuses with the failed core without the views, cancellation included, from the lowering (`add_typed_lowering_runP`) and the check-block run
(`check_block_neutral_runP`). On a session input (`RepPhys`) the output keeps `RepPhys` on acceptance and `RepPhysFailed` on refusal. On both exits `BlockPackedFrame` gives what
the module caller needs to keep `RepPacked`. -/
theorem inductive_checked_block_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  rcases add_typed_lowering_runP hin hq hrun with ⟨err, rfl, fail, packed, phys⟩ |
    ⟨inds, ctors0, ctors, header, s₁, q₁, -, hq₁, hrun₁, lowered, shape, declared, hin₁, grow₁, packed₁, phys₁⟩
  · refine ⟨(fun bad => by cases bad), fun e he => ?_⟩
    cases he
    exact ⟨fail, packed, phys⟩
  have post := check_block_neutral_runP hin hin₁ hinv lowered shape hq₁ hrun₁
  have env : s₁.env = s.env := by rw [shape]
  refine ⟨fun settledDecls => ?_, fun err refused => ?_⟩
  · obtain ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks, cone,
      safeRefs, mentions, witness, store, partialShape, live, caches, jobs, identity, spk, cached, grow, frame,
      reads, kept, packed, count, physKeep⟩ := post.1 settledDecls
    refine ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks,
      cone, safeRefs, mentions, BlockResolutionWitness.of_lowered shape declared witness, store, partialShape, live,
      caches, jobs, identity, spk, cached, grow₁.trans grow, BlockFrame.of_lowered shape frame, reads,
      BlockMarksKept.of_lowered shape kept, packed₁.trans packed, fun n hn room => count n (by rw [env]; exact hn) room,
      fun p => physKeep (phys₁ p)⟩
  · obtain ⟨fail, packed, phys⟩ := post.2 err refused
    exact ⟨NeutralFailCore.of_lowered shape grow₁ fail, packed₁.trans packed, fun p => phys (phys₁ p)⟩


end Layered.Stateful
