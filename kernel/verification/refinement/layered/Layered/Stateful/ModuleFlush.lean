import Layered.Stateful.ModuleImport

/-! Module flush and query simulations, using the shared returning-run frames. -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical
open Leap.Statement Leap.Host Leap.Host.PureRun

theorem module_supplier {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : RepM s k g ctr) (inv : Model.KM.Inv k) :
    FlushInput s k.toK g ∧ SafeRowsFor s k.toK g := by
  let p := h.packed
  have levelMap : LevelMapBaseOK s.t := fun fm hit => (p.levelMapFlat.flatOK fm hit).1
  exact ⟨⟨h.notFailed,
    ⟨p.terms.phys, p.termNames, p.envRows, p.keys.keys, p.envNames, p.envHandles, p.quotValid,
      p.unleased, p.compactNone, levelMap, p.hintsOK, p.depsTail,
      (fun fm hit => (p.nameMapFlat.flatOK fm hit).1), (fun fm hit => (p.declsFlat.flatOK fm hit).1), fun _ _ => h.views.viewsBases.2⟩,
    h.partialShape, h.live, h.marks.journaled, h.caches, h.jobs⟩,
    SafeRowsFor.of_rows h.views.effectiveForward h.views.effectiveBackward (Model.KM.inv_effectiveRows_safe_eq inv)⟩

theorem FlushFrame.modulePhysical {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g) (old : RepPacked s g.rows) : RepPacked out g.rows := by
  let p := h.physical
  let wf := p.terms.store.terms.store
  let keys := p.keys.tables
  have nameCells := arenaCell_agree old.keys.keys.tables.1 keys.1 h.env.2.2.2.2.2.2.1
  obtain ⟨image, identity, extending⟩ := old.baseCoherence
  refine {
    envRows := p.envRows
    keys := ⟨p.keys, fun i nm hit => old.keys.displayUtf8 i nm (by rwa [← nameCells])⟩
    bounded := ⟨wf.packed.bounded, wf.extra.bounded, wf.level_args.bounded, wf.wide_masks.bounded,
      wf.nats.bounded, wf.strs.bounded, wf.free_bounds.bounded, p.terms.levels.mem.bounded,
      keys.1.bounded, keys.2.1.bounded⟩
    terms := ⟨p.terms, h.strings old.terms.strsUtf8⟩
    termNames := p.termNames
    envNames := p.envNames
    envHandles := p.envHandles
    quotValid := p.quotValid
    unleased := p.unleased
    compactNone := p.compactNone
    packedNodesBase := wf.packed.base
    extraBase := wf.extra.base
    levelArgsBase := wf.level_args.base
    wideMasksBase := wf.wide_masks.base
    natsBase := wf.nats.base
    strsBase := wf.strs.base
    freeBoundsBase := wf.free_bounds.base
    levelsBase := p.terms.levels.mem.base
    namesBase := keys.1.base
    nameKeysBase := keys.2.1.base
    levelMapFlat := levelMapOfSameFlat old.levelMapFlat h.mapKeep
    nameMapFlat := h.nameMap.symm ▸ old.nameMapFlat
    nameInternFlat := h.nameIntern.symm ▸ old.nameInternFlat
    declsFlat := h.decls.symm ▸ old.declsFlat
    baseCoherence := ⟨image, h.image image identity, ?_⟩
    ownerMapOK := h.views.symm ▸ old.ownerMapOK
    hintsOK := p.hintIndex
    hintChains := h.hintChains old.hintChains
    hintBasesUnpacked := p.terms.store.hints.hintBasesUnpacked
    depsTail := p.depsTail }
  intro img eq
  exact h.extendsImage img (eq ▸ identity) (extending img eq)

theorem FlushFrame.moduleViews {s out : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} (h : FlushFrame s out g) (old : RepM s k g ctr)
    (hrootView : out.root_view = s.root_view) : RepViews out k g.rows := by
  exact RepViews.tables_grow old.views h.growth h.views h.root hrootView h.decls
    (fun _ _ hg => by unfold nameGet at hg ⊢; rw [h.nameMap]; exact hg)
    old.packed.envRows.names
    (arenaLen_le_of_extends old.packed.keys.keys.tables.1 h.physical.keys.tables.1 h.growth.2.2.2.2.1)
    (arenaLen_le_of_extends old.packed.terms.phys.levels.mem h.physical.terms.levels.mem h.growth.2.2.2.1)

theorem moduleViews_failed {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (h : RepViews s k rows) : RepViews s { k with failed := true } rows :=
  { h with rootEq := h.rootEq }

private theorem noUnowned_flushed (k : Model.KM) : Model.NoUnowned k.flushed ↔ Model.NoUnowned k := by
  simp [Model.NoUnowned, Model.KM.flushed]

private theorem effectiveRows_flushed (k : Model.KM) : k.flushed.effectiveRows = k.effectiveRows := by
  simp only [Model.KM.effectiveRows, Model.allRows_flushed]
  rfl

theorem moduleViews_flushed {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (h : RepViews s k rows) : RepViews s k.flushed rows := by
  refine { h with
    ownersMatch := ?_
    viewMatch := ?_
    quotientCopyOwners := ⟨
      fun key cs hget => by
        obtain ⟨hb, dn, hdn, hnr⟩ := h.quotientCopyOwners.1 key cs hget
        exact ⟨hb, dn, hdn, fun hr qk hq heq => by
          simpa only [Model.KM.ownerOf_flushed] using hnr hr qk hq heq⟩,
      fun hr disp actual qk hrt hne hden => by
        simpa only [Model.KM.ownerOf_flushed] using h.quotientCopyOwners.2 hr disp actual qk hrt hne hden⟩
    rootQuotEqTether := fun hr fam eqName hlog hown => by
      have hlog0 : ∃ r ∈ Model.logical k.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName := by
        simpa only [Model.KM.toK_flushed, Model.logical, Model.K.flushed, List.flatMap_map] using hlog
      rw [Model.KM.ownerOf_flushed] at hown
      exact h.rootQuotEqTether hr fam eqName hlog0 hown
    effectiveForward := ?_
    effectiveBackward := ?_
    maskOwners := ?_
    fixedUnrelocated := ?_
    writerDisplay := ?_
    declarationCounts := by simpa only [effectiveRows_flushed] using h.declarationCounts
    fixedSupportCopyOwner := fun disp actual nm hco hne hdn hmem => by
      simpa only [Model.KM.ownerOf_flushed, show k.flushed.view = k.view from rfl] using
        h.fixedSupportCopyOwner disp actual nm hco hne hdn hmem }
  · refine ⟨h.ownersMatch.1.trans (noUnowned_flushed k).symm, ?_⟩
    simpa only [Model.KM.ownerOf_flushed] using h.ownersMatch.2
  · refine ⟨h.viewMatch.1, h.viewMatch.2.1, ?_, ?_⟩
    · intro v hv
      obtain ⟨ord, idx, current, id, index, closure, imports, reach, blocks⟩ := h.viewMatch.2.2.1 v hv
      refine ⟨ord, idx, current, id, index, closure, imports, reach, ?_⟩
      intro native
      obtain ⟨lengths, related⟩ := blocks native
      refine ⟨?_, ?_⟩
      · simpa only [Model.KM.flushed, List.filter_map, List.map_map, Function.comp_def, Model.MEntry.wireRows] using lengths
      · simpa only [Model.KM.flushed, List.filter_map, List.forall₂_map_right_iff, Function.comp_def,
          Model.MEntry.wireRows] using related
    · simpa only [Model.KM.Visible_flushed] using h.viewMatch.2.2.2
  · rw [effectiveRows_flushed]
    exact h.effectiveForward
  · simp only [effectiveRows_flushed]
    exact h.effectiveBackward
  · intro v hv m hm
    simpa only [Model.KM.ownerOf_flushed] using h.maskOwners v hv m hm
  · intro e he
    obtain ⟨e₀, mem, rfl⟩ := List.mem_map.mp he
    exact h.fixedUnrelocated e₀ mem
  · intro v hv native
    simpa only [WriterFixedCopyDisplay, Model.KM.ownerOf_flushed] using h.writerDisplay v hv native

theorem FlushFrame.moduleMarks {s out : parse.Input} {k k' : Model.KM} {g : RepGhost}
    {ctr : Nat} (h : FlushFrame s out g) (old : RepMarksM s k g ctr)
    (hrootView : out.root_view = s.root_view)
    (hmarksEq : k'.marks = k.marks)
    (model : RepMarksModelM k' g)
    (savedViews : ∀ (i : Nat) (m : SavedMark) (mk : Model.Mark), g.marks[i]? = some m → k'.marks[i]? = some mk →
      m.cp.views.current.isSome = mk.view.isSome ∧
      RepViews m.inpC
        { k' with
          entries := k'.entries.take mk.len
          artifacts := k'.artifactsAt mk.artLen
          view := mk.view
          masked := mk.masked } m.rowsC) : RepMarksM out k' g ctr := by
  refine {
    mark := old.mark
    readers := ?_
    transaction := h.transaction.trans old.transaction
    parents := old.parents
    owners := old.owners
    journaled := h.journals
    modules := h.views.symm ▸ old.modules
    ordinals := h.views.symm ▸ old.ordinals
    artifacts := h.views.symm ▸ old.artifacts
    copies := h.views.symm ▸ old.copies
    copyOf := h.views.symm ▸ old.copyOf
    ownerUndo := h.views.symm ▸ old.ownerUndo
    repeatedWF := h.views.symm ▸ old.repeatedWF
    parentsIdentitiesWF := h.views.symm ▸ old.parentsIdentitiesWF
    viewChain := h.views.symm ▸ old.viewChain
    chain := pairwise_append_last_mono old.chain (fun _ hz => hz.trans h.growth.1)
    nameChain := pairwise_append_last_mono old.nameChain (fun _ hz =>
      ⟨hz.1.trans h.growth.2.1.1, hz.2.trans h.growth.2.1.2⟩)
    depUndo := ?_
    outermost := h.dependencyUndo.symm ▸ old.outermost
    depUndoDesc := old.depUndoDesc
    outermostUndo := old.outermostUndo
    constant := ?_
    natives := ?_
    savedBaseLen := fun m hm => (baseLenKept h.termsBacking).trans (old.savedBaseLen m hm)
    savedPackedHints := fun m hm => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, eq, -⟩ := h.termsBacking
      exact eq.trans (old.savedPackedHints m hm)
    savedBaseImage := fun m hm img hi => h.image img (old.savedBaseImage m hm img hi)
    model := model
    markViews := savedViews
    rootView := fun i m mk hm hmk hv =>
      hrootView.trans (old.rootView i m mk hm (hmarksEq ▸ hmk) hv) }
  · rw [h.readers.1, h.readers.2.1, h.readers.2.2]
    exact old.readers
  · intro m hm
    simpa only [DepUndoAt, h.dependencyUndo, h.dependencies] using old.depUndo m hm
  · intro m hm
    simpa only [h.baseVerdicts, h.root, h.threads] using old.constant m hm
  · intro m hm
    simpa only [h.views] using old.natives m hm

private theorem alreadyCheckedModulePrefix {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (old : RepMarksM s k g ctr) {i : Nat} {m : SavedMark} {mk : Model.Mark}
    (hm : g.marks[i]? = some m) (hmk : k.marks[i]? = some mk) :
    k.flushed.entries.take mk.len = k.entries.take mk.len := by
  have hi := (List.getElem?_eq_some_iff.mp hm).1
  have hi' : i < k.marks.length := old.model.lenEq ▸ hi
  have cut : k.marks[i]'hi' = mk :=
    Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hmk)
  have oldChecked := old.model.markChecked i hi
  rw [cut] at oldChecked
  simp only [Model.KM.flushed, ← List.map_take]
  conv_rhs => rw [← List.map_id (k.entries.take mk.len)]
  refine List.map_congr_left fun e mem => ?_
  have checked : e.checked = true := oldChecked e mem
  cases e with
  | mk e owner =>
    cases e
    simp_all

theorem FlushFrame.moduleReady {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : RepM s k g ctr)
    (hrootView : out.root_view = s.root_view)
    (ready : FlushInput out k.toK.flushed g) : RepM out k.flushed g ctr := by
  have mkModel : RepMarksModelM k.flushed g := old.marks.model.of_flushed
  have mkOut := h.moduleMarks (k' := k.flushed) old.marks hrootView rfl mkModel
  refine ⟨ready.notFailed, h.modulePhysical old.packed, ready.partialShape, ready.live,
    moduleViews_flushed (h.moduleViews old hrootView), mkOut ?_, ready.caches, ?_, ?_, ?_⟩
  · intro i m mk hm hmk
    have oldMk : k.marks[i]? = some mk := hmk
    obtain ⟨cur, saved⟩ := old.marks.markViews i m mk hm oldMk
    refine ⟨cur, ?_⟩
    have cut := alreadyCheckedModulePrefix old.marks hm oldMk
    change RepViews m.inpC { k with
      entries := k.flushed.entries.take mk.len
      artifacts := k.artifactsAt mk.artLen
      view := mk.view
      masked := mk.masked } m.rowsC
    rwa [cut]
  · rw [Model.KM.toK_flushed]
    exact ready.jobs
  · intro n raw hrow
    have h0 := DeclIdentityOK.of_arenasExtend h.growth old.identityOK n raw hrow
    rw [Model.KM.toK_flushed]
    cases hid : raw.identity with
    | none => trivial
    | some id =>
      rw [hid] at h0
      cases id with
      | Body val isThm =>
        cases isThm
        · obtain ⟨e, he, sig, v, u, hd, hsig, hv, hu⟩ := h0
          exact ⟨{ e with checked := true }, List.mem_map.mpr ⟨e, he, rfl⟩, sig, v, u, hd, hsig, hv, hu⟩
        · obtain ⟨e, he, sig, v, hd, hsig, hv⟩ := h0
          exact ⟨{ e with checked := true }, List.mem_map.mpr ⟨e, he, rfl⟩, sig, v, hd, hsig, hv⟩
      | Theorem fp =>
        obtain ⟨e, he, sig, v, hd, hsig⟩ := h0
        exact ⟨{ e with checked := true }, List.mem_map.mpr ⟨e, he, rfl⟩, sig, v, hd, hsig⟩
      | Inductive _ _ _ _ _ _ _ _ => exact h0
      | Constructor _ _ _ _ => exact h0
  · exact PrefixSafeRowRefs.of_all_checked fun e he => by
      simp only [Model.KM.toK_flushed, Model.K.flushed, List.mem_map] at he
      obtain ⟨e0, _, rfl⟩ := he
      rfl

theorem FlushFrame.modulePoisoned {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : RepM s k g ctr)
    (hrootView : out.root_view = s.root_view)
    (poison : out.transaction_failed = true) : RepMFailed out { k with failed := true } g ctr := by
  have mkModel : RepMarksModelM { k with failed := true } g :=
    old.marks.model.of_same_entries_marks rfl rfl rfl
  have view := h.moduleViews old hrootView
  refine ⟨⟨poison, rfl⟩, h.modulePhysical old.packed, view.effectiveForward, ?_,
    h.moduleMarks old.marks hrootView rfl mkModel ?_, h.failedCaches old.caches.constant,
    view.localFlatNone, view.viewsBases.2⟩
  · exact ⟨fun n a hn => (view.displayRouting.2.1 n a hn).1,
      fun d cs hit c mem => (view.displayRouting.2.2.2 d cs hit c mem).1,
      fun n d hcop => (view.displayRouting.1 n d hcop).2.1,
      fun n d hmint => (view.displayRouting.2.2.1 n d hmint).2.1⟩
  · intro i m mk hm hmk
    obtain ⟨cur, saved⟩ := old.marks.markViews i m mk hm hmk
    exact ⟨cur, moduleViews_failed saved⟩

open Leap.Refinement.Fixpoint in

theorem module_flush_post {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {blake3 : List UInt8 → Model.Digest}
    (entry : RepM s k g ctr) (hrootView : out.root_view = s.root_view)
    (post : FlushPost s out k.toK g r) :
    ∃ k',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s out ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend out s ∧ out.jobs.val = [] ∧ RepM out k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed out k' g ctr) := by
  cases r with
  | Ok u =>
    cases u
    obtain ⟨checks, back, empty, ready⟩ := post.success rfl
    exact ⟨k.flushed, .flush entry.notFailed.2 checks, post.frame.growth,
      fun _ => ⟨rfl, back, empty, post.frame.moduleReady entry hrootView ready⟩,
      fun _ bad => by cases bad⟩
  | Err err =>
    exact ⟨{ k with failed := true }, .flushRefused, post.frame.growth,
      (fun bad => by cases bad),
      fun _ hit => ⟨rfl, post.frame.modulePoisoned entry hrootView (post.refusal _ hit)⟩⟩

theorem module_query_refusal {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {blake3 : List UInt8 → Model.Digest}
    (entry : RepM s k g ctr) (hrootView : out.root_view = s.root_view)
    (refusal : QueryRefusal s out k.toK g) (q : Model.Query) :
    ∃ k', Model.KM.Step blake3 k (.session (.query q)) .err k' ∧
      (k'.failed = false → RepM out k' g ctr) ∧ (k'.failed = true → RepMFailed out k' g ctr) := by
  cases refusal with
  | beforeFlush same =>
    subst out
    exact ⟨k, .sessionRefusedBefore (Or.inr (Or.inl ⟨q, rfl⟩)), fun _ => entry,
      fun bad => by rw [entry.notFailed.2] at bad; cases bad⟩
  | inFlush frame poison =>
    exact ⟨{ k with failed := true }, .sessionRefusedInFlush (Or.inl ⟨q, rfl⟩),
      (fun bad => by cases bad), fun _ => frame.modulePoisoned entry hrootView poison⟩
  | afterFlush frame checks state =>
    exact ⟨k.flushed, .sessionRefusedAfter (Or.inl ⟨q, rfl⟩) entry.notFailed.2 checks,
      fun _ => frame.moduleReady entry hrootView state,
      fun bad => by change k.failed = true at bad; rw [entry.notFailed.2] at bad; cases bad⟩

theorem module_query_answer {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {blake3 : List UInt8 → Model.Digest}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {a : parse.query.Answer}
    (entry : RepM s k g ctr) (hrootView : out.root_view = s.root_view)
    (post : QueryPost s out k.toK g params q n (.Ok a)) :
    ∃ ps mq ma,
      List.Forall₂ (DenotesName out) params.val ps ∧ ps.Nodup ∧
      QueryDenotes out ps n q mq ∧ AnswerDenotes out a ma ∧
      Model.KM.Step blake3 k (.session (.query mq)) (.answer ma) k.flushed ∧ RepM out k.flushed g ctr := by
  obtain ⟨frame, checks, ready, ps, mq, ma, paramsDenote, distinct, qDenotes, aDenotes, answers⟩ :=
    post.answer a rfl
  refine ⟨ps, mq, ma, paramsDenote, distinct, qDenotes, aDenotes,
    .query entry.notFailed.2 checks ?_, frame.moduleReady entry hrootView ready⟩
  rwa [Model.KM.toK_flushed]

open Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body MBody)

private theorem module_query_post {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {blake3 : List UInt8 → Model.Digest}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (entry : RepM s k g ctr) (hrootView : out.root_view = s.root_view)
    (post : QueryPost s out k.toK g params q n r) :
    ∃ k',
      (∀ a, r = .Ok a → ∃ ps mq ma,
        List.Forall₂ (DenotesName out) params.val ps ∧ ps.Nodup ∧
        QueryDenotes out ps n q mq ∧ AnswerDenotes out a ma ∧
        Model.KM.Step blake3 k (.session (.query mq)) (.answer ma) k' ∧ RepM out k' g ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM out k' g ctr) ∧
        (k'.failed = true → RepMFailed out k' g ctr)) := by
  cases r with
  | Ok a =>
    exact ⟨k.flushed, fun ans eq => by cases eq; exact module_query_answer entry hrootView post,
      (fun _ bad => by cases bad)⟩
  | Err err =>
    let query : Model.Query := .whnf [] (.sort .zero) 0
    obtain ⟨k', step, ready, poison⟩ := module_query_refusal entry hrootView (post.refusal err rfl) query
    exact ⟨k', (fun _ bad => by cases bad), fun _ _ => ⟨⟨query, step⟩, ready, poison⟩⟩

private theorem bodyRun_of_evalWith_ofBody {I : Type} {In Out : I → Type} {α : Type}
    {cc : ∀ i, In i → Cursor pureSignature → Result (Out i × Cursor pureSignature)}
    {b : Body pureSignature α} {q rest : Cursor pureSignature} {a : α}
    (h : (MBody.ofBody b).evalWith cc (MBody.ofBody b).entry q = .ok (a, rest)) :
    ∃ used, BodyRun b used rest a := by
  have he := MBody.evalWith_ofBody_ok h
  obtain ⟨used, rfl⟩ := body_prefix b b.entry he
  exact ⟨used, he⟩

private theorem pooled_store_body_root_view {s s' : parse.Input} {st : nbe.Store}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.pooled_store s) used rest (st, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.pooled_store.eq_body] at hrun
  obtain ⟨⟨o, v⟩, _, hrun⟩ := BodyRun.lift_bind hrun
  cases o with
  | none =>
    dsimp only at hrun
    obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨_, _, _, _, _, hfin⟩ := BodyRun.bind hrun
    obtain ⟨hfin, -⟩ := BodyRun.lift hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some _ =>
    dsimp only at hrun
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]

private theorem join_abandoned_body_root_view {s s' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned s dispatched) used rest s') :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned.eq_body] at hrun
  obtain ⟨iter, _, hrun⟩ := BodyRun.lift_bind hrun
  let spec := fun (_ : Unit) (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input)
      (_ : Cursor pureSignature) (out : parse.Input) (_ : Cursor pureSignature) =>
    out.root_view = args.2.root_view
  erw [Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned_loop.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s) (used ++ rest) s' rest hrun
  intro _ ⟨it, inp⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨item, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases item with
  | none =>
    obtain ⟨heq, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective heq; rfl
  | some d =>
    obtain ⟨_, _, _, run1⟩ := bind_body_ok run
    obtain ⟨_, _, run2⟩ := bind_lift_ok run1
    obtain ⟨_, _, run3⟩ := bind_lift_ok run2
    obtain ⟨⟨_, ms, _, _, _⟩, _, run4⟩ := bind_lift_ok run3
    cases ms with
    | none =>
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run4)
    | some st =>
      obtain ⟨_, _, run5⟩ := bind_lift_ok run4
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run5)

private theorem dispatch_loop_1_root_view {iter : core.ops.range.Range Usize} {s s' : parse.Input}
    {work : parse.Input.dispatch_batch.closure_1} {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1
      iter s work dispatched) used rest (r, s')) :
    s'.root_view = s.root_view := by
  let spec := fun (_ : Unit)
      (args : core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_1 × alloc.vec.Vec parse.Dispatched)
      (_ : Cursor pureSignature) (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
      (_ : Cursor pureSignature) =>
    out.2.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, work, dispatched) (used ++ rest) (r, s') rest hrun
  intro _ ⟨it, inp, wk, disp⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨o, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases o with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t⟩, mid1, hfork, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨st, s1⟩, mid2, hps, run⟩ := MBody.evalWith_bind_ok run
    have hs1 : s1.root_view = inp.root_view := by
      have ⟨u1, h1⟩ := bodyRun_of_evalWith_ofBody hps
      exact pooled_store_body_root_view (s := { inp with t := t }) h1
    obtain ⟨⟨w, wk1⟩, mid3, hwk, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨rRun, mid4, _, run⟩ := MBody.evalWith_bind_ok run
    cases rRun with
    | Ok handle =>
      obtain ⟨disp1, _, run1⟩ := bind_lift_ok run
      have hrec := ih () _ _ out tail (MBody.evalWith_call_ok run1)
      exact hrec.trans hs1
    | Err e =>
      obtain ⟨t1, _, run1⟩ := bind_lift_ok run
      obtain ⟨s2, _, hjoin, run2⟩ := bind_body_ok run1
      have hs2 : s2.root_view = s1.root_view := by
        obtain ⟨u2, rfl⟩ := body_prefix _ _ hjoin
        exact join_abandoned_body_root_view (s := { s1 with t := t1 }) hjoin
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run2
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hs2.trans hs1

private theorem dispatch_loop_3_root_view {iter : core.ops.range.Range Usize} {s s' : parse.Input}
    {work : parse.Input.dispatch_batch.closure_3} {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1
      iter s work dispatched) used rest (r, s')) :
    s'.root_view = s.root_view := by
  let spec := fun (_ : Unit)
      (args : core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_3 × alloc.vec.Vec parse.Dispatched)
      (_ : Cursor pureSignature) (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
      (_ : Cursor pureSignature) =>
    out.2.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, work, dispatched) (used ++ rest) (r, s') rest hrun
  intro _ ⟨it, inp, wk, disp⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨o, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases o with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t⟩, mid1, hfork, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨st, s1⟩, mid2, hps, run⟩ := MBody.evalWith_bind_ok run
    have hs1 : s1.root_view = inp.root_view := by
      have ⟨u1, h1⟩ := bodyRun_of_evalWith_ofBody hps
      exact pooled_store_body_root_view (s := { inp with t := t }) h1
    obtain ⟨⟨w, wk1⟩, mid3, hwk, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨rRun, mid4, _, run⟩ := MBody.evalWith_bind_ok run
    cases rRun with
    | Ok handle =>
      obtain ⟨disp1, _, run1⟩ := bind_lift_ok run
      have hrec := ih () _ _ out tail (MBody.evalWith_call_ok run1)
      exact hrec.trans hs1
    | Err e =>
      obtain ⟨t1, _, run1⟩ := bind_lift_ok run
      obtain ⟨s2, _, hjoin, run2⟩ := bind_body_ok run1
      have hs2 : s2.root_view = s1.root_view := by
        obtain ⟨u2, rfl⟩ := body_prefix _ _ hjoin
        exact join_abandoned_body_root_view (s := { s1 with t := t1 }) hjoin
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run2
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hs2.trans hs1

private theorem release_batch_root_view {s s' : parse.Input} {b : parse.Batch}
    (h : parse.Input.release_batch s b = .ok s') : s'.root_view = s.root_view := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem dispatch_batch_body_root_view {s s' : parse.Input}
    {p : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch) (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_batch s p useNsLex) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_batch.eq_body] at hrun
  obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨workers, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨s1, disp⟩, _, _, rfl, hdisp, hfin⟩ := BodyRun.bind hrun
  have hs1 : s1.root_view = s.root_view := by
    split at hdisp
    · obtain ⟨⟨d1, s2⟩, hd1, hret⟩ := BodyRun.bind_lift hdisp
      obtain ⟨h2, _⟩ := Prod.mk.inj (Result.ok_injective hret)
      rw [← h2]
      erw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hd1
      have h := dispatch_loop_1_root_view hd1
      exact h
    · obtain ⟨_, _, hdisp⟩ := BodyRun.lift_bind hdisp
      obtain ⟨_, _, _, rfl, _, hdisp⟩ := BodyRun.bind hdisp
      obtain ⟨_, _, hdisp⟩ := BodyRun.lift_bind hdisp
      obtain ⟨⟨d1, s2⟩, hd1, hret⟩ := BodyRun.bind_lift hdisp
      obtain ⟨h2, _⟩ := Prod.mk.inj (Result.ok_injective hret)
      rw [← h2]
      erw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hd1
      have h := dispatch_loop_3_root_view hd1
      exact h
  obtain ⟨hfin, -⟩ := BodyRun.lift hfin
  cases disp with
  | Ok _ =>
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact hs1
  | Err _ =>
    obtain ⟨s2, hs2, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact (release_batch_root_view hs2).trans hs1

private theorem recheck_body_root_view {s s' : parse.Input} {b : parse.Batch}
    {seen : Slice Bool} {before : Usize} {r : Option (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.recheck s b seen before) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.recheck.eq_body] at hrun
  obtain ⟨⟨_, t⟩, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨st, s1⟩, _, _, rfl, hps, hrun⟩ := BodyRun.bind hrun
  have hs1 : s1.root_view = s.root_view := pooled_store_body_root_view (s := { s with t := t }) hps
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨rc, _⟩, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨hfin, -⟩ := BodyRun.lift hrun
  cases rc with
  | Ok _ =>
    dsimp only at hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact hs1
  | Err _ =>
    dsimp only at hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact hs1

private theorem settle_batch_loop_body_root_view
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched} {s s' : parse.Input}
    {b : parse.Batch} {seen seen' : alloc.vec.Vec Bool} {cov cov' : Usize}
    {covOk covOk' : Bool} {ear ear' : Option (Usize × error_ast.Error error.Diagnostic)}
    {pan pan' : Option (Usize × error_ast.Error error.Diagnostic)} {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop iter s b seen cov covOk ear pan)
      used rest (s', seen', cov', covOk', ear', pan')) :
    s'.root_view = s.root_view := by
  let spec := fun (_ : Unit)
      (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input × parse.Batch ×
        alloc.vec.Vec Bool × Usize × Bool × Option (Usize × error_ast.Error error.Diagnostic) ×
        Option (Usize × error_ast.Error error.Diagnostic))
      (_ : Cursor pureSignature)
      (out : parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
        Option (Usize × error_ast.Error error.Diagnostic) × Option (Usize × error_ast.Error error.Diagnostic))
      (_ : Cursor pureSignature) =>
    out.1.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, b, seen, cov, covOk, ear, pan) (used ++ rest)
    (s', seen', cov', covOk', ear', pan') rest hrun
  intro _ ⟨it, inp, ba, sn, cv, ok0, er0, pn0⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨item, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨hOut, _⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some _ =>
    obtain ⟨_, _, _, run1⟩ := bind_body_ok run
    obtain ⟨_, _, run2⟩ := bind_lift_ok run1
    obtain ⟨_, _, run3⟩ := bind_lift_ok run2
    obtain ⟨_, _, run4⟩ := bind_lift_ok run3
    obtain ⟨_, _, run5⟩ := bind_lift_ok run4
    obtain ⟨_, _, run6⟩ := bind_lift_ok run5
    obtain ⟨_, _, run7⟩ := bind_lift_ok run6
    obtain ⟨_, _, run8⟩ := bind_lift_ok run7
    obtain ⟨⟨upd, _⟩, _, run9⟩ := bind_lift_ok run8
    cases upd with
    | none =>
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run9)
    | some _ =>
      obtain ⟨_, _, run10⟩ := bind_lift_ok run9
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run10)

private theorem settle_batch_body_root_view {s s' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {b : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched b) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch.eq_body] at hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨s1, seen1, covCount, covOk, earliest, panic1⟩, _, _, rfl, hloop, hrun⟩ := BodyRun.bind hrun
  have hs1 : s1.root_view = s.root_view := settle_batch_loop_body_root_view hloop
  cases panic1 with
  | some _ =>
    obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact (release_batch_root_view hs2).trans hs1
  | none =>
    dsimp only at hrun
    cases earliest with
    | some p =>
      dsimp only at hrun
      by_cases hreo : b.reordered = true
      · rw [dite_eq_left hreo] at hrun
        by_cases hgt : p.1 > 0#usize
        · rw [dite_eq_left hgt] at hrun
          obtain ⟨⟨_, s2⟩, _, _, rfl, hrec, hrun⟩ := BodyRun.bind hrun
          have hs2 : s2.root_view = s1.root_view := recheck_body_root_view hrec
          obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨s3, hs3, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact ((release_batch_root_view hs3).trans hs2).trans hs1
        · rw [dite_eq_right hgt] at hrun
          obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact (release_batch_root_view hs2).trans hs1
      · rw [dite_eq_right hreo] at hrun
        obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]; exact (release_batch_root_view hs2).trans hs1
    | none =>
      dsimp only at hrun
      by_cases hcov : covOk = true
      · rw [dite_eq_left hcov] at hrun
        split at hrun
        · obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨⟨allOk, _⟩, _, hrun⟩ := BodyRun.lift_bind hrun
          by_cases hall : allOk = true
          · rw [dite_eq_left hall] at hrun
            obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
            obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
            obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
            rw [← hOut]; exact (release_batch_root_view hs2).trans hs1
          · rw [dite_eq_right hall] at hrun
            obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
            obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
            obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
            obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
            rw [← hOut]; exact (release_batch_root_view hs2).trans hs1
        · obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact (release_batch_root_view hs2).trans hs1
      · rw [dite_eq_right hcov] at hrun
        obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]; exact (release_batch_root_view hs2).trans hs1

private theorem flush_body_root_view {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush.eq_body] at hrun
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hrun
  obtain ⟨ready, _, hrun⟩ := BodyRun.lift_bind hrun
  cases ready with
  | Err _ =>
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | Ok _ =>
    obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨⟨checked, mid⟩, _, _, rfl, hcheck, hfinish⟩ := BodyRun.bind hrun
    have hmid : mid.root_view = s.root_view := by
      rw [Leap.Host.Twin.Body.Kernel.parse.Input.check_queued_with_order.eq_body] at hcheck
      obtain ⟨empty, _, hcheck⟩ := BodyRun.lift_bind hcheck
      cases empty with
      | true =>
        rw [dite_eq_left rfl] at hcheck
        obtain ⟨hfin, -⟩ := BodyRun.lift hcheck
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]
      | false =>
        rw [dite_eq_right Bool.false_ne_true] at hcheck
        erw [Leap.Host.Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0.eq_body] at hcheck
        obtain ⟨⟨_, g1⟩, hbody, hret⟩ := BodyRun.bind_lift hcheck
        simp only [core.mem.replace] at hret
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hret)
        rw [← hOut]
        erw [Leap.Host.Twin.Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once.eq_body] at hbody
        obtain ⟨⟨disp, s1⟩, _, _, rfl, hdisp, hsettle⟩ := BodyRun.bind hbody
        have hs1 : s1.root_view = s.root_view :=
          dispatch_batch_body_root_view (s := { s with transaction_failed := true }) hdisp
        cases disp with
        | Err _ =>
          obtain ⟨hfin, -⟩ := BodyRun.lift hsettle
          obtain ⟨_, hOut2⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut2]; exact hs1
        | Ok p =>
          exact (settle_batch_body_root_view hsettle).trans hs1
    obtain ⟨_, _, htrans⟩ := BodyRun.bind_lift hfinish
    unfold parse.transaction.Input.transaction_result at htrans
    obtain ⟨bErr, _, htrans⟩ := bind_eq_ok htrans
    cases bErr with
    | true =>
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective htrans)
      rw [← hOut]; exact hmid
    | false =>
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective htrans)
      rw [← hOut]; exact hmid

private theorem string_literal_support_root_view {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.string_literal_support s) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.string_literal_support.eq_body] at hrun
  split at hrun
  · obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  · obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨rl, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
    cases rl with
    | Err _ =>
      obtain ⟨hfin, -⟩ := BodyRun.lift hrun
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]
    | Ok _ =>
      obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
      obtain ⟨b, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
      cases b with
      | true =>
        obtain ⟨hfin, -⟩ := BodyRun.lift hrun
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]
      | false =>
        obtain ⟨hfin, -⟩ := BodyRun.lift hrun
        simp only [Bool.false_eq_true, ↓reduceIte] at hfin
        obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]

private def sumRootView (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)) : Option U32 :=
  match res with | .inl s1 => s1.root_view | .inr (_, s1) => s1.root_view

private theorem check_string_literals_body_root_view {s s' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.check_string_literals s root) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.check_string_literals.eq_body] at hrun
  split at hrun
  · obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  · obtain ⟨todo, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨seen, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨res, hloop, hfin⟩ := BodyRun.bind_lift hrun
    have hloopRv : sumRootView res = s.root_view := by
      let spec := fun (_ : Unit)
          (args : alloc.vec.Vec U32 × parse.Input ×
            std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (_ : Cursor pureSignature)
          (out : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))
          (_ : Cursor pureSignature) =>
        sumRootView out = args.2.1.root_view
      rw [Leap.Host.Twin.Body.Kernel.parse.Input.check_string_literals_loop.eq_body] at hloop
      have hspec : spec () (alloc.slice.Slice.into_vec seen, s, todo) (used ++ rest) res rest := by
        refine Body.mutual_spec (spec := spec) _ ?_ () (alloc.slice.Slice.into_vec seen, s, todo) (used ++ rest) res rest hloop
        intro _ ⟨ret, inp, seen⟩ calls ih start out tail run
        dsimp only [spec] at run ⊢
        obtain ⟨⟨o, ret1⟩, _, run1⟩ := bind_lift_ok run
        cases o with
        | none =>
          obtain ⟨hEnd, -⟩ := MBody.evalWith_lift_ok run1
          cases Result.ok_injective hEnd; rfl
        | some e =>
          obtain ⟨⟨b, seen1⟩, _, run2⟩ := bind_lift_ok run1
          by_cases hb : b = true
          · replace run2 := (evalWith_dite_pos hb).symm.trans run2
            obtain ⟨_, _, run3⟩ := bind_lift_ok run2
            obtain ⟨nv, _, _, run4⟩ := bind_body_ok run3
            obtain ⟨s1, _, hs1, run5⟩ := MBody.evalWith_bind_ok run4
            have hs1Rv : ∀ r0 inp0, s1 = .inr (.inr (r0, inp0)) → inp0.root_view = inp.root_view := by
              cases nv <;> intro r0 inp0 heq
              all_goals
                try (obtain ⟨hLift, -⟩ := MBody.evalWith_lift_ok hs1; rw [heq] at hLift; cases Result.ok_injective hLift)
              · obtain ⟨hLift, -⟩ := MBody.evalWith_lift_ok hs1
                obtain ⟨_, _, hLift⟩ := bind_eq_ok hLift
                obtain ⟨_, _, hLift⟩ := bind_eq_ok hLift
                obtain ⟨_, _, hLift⟩ := bind_eq_ok hLift
                rw [heq] at hLift; cases Result.ok_injective hLift
              · obtain ⟨hLift, -⟩ := MBody.evalWith_lift_ok hs1
                obtain ⟨_, _, hLift⟩ := bind_eq_ok hLift
                rw [heq] at hLift; cases Result.ok_injective hLift
              · obtain ⟨⟨rS, inpS⟩, _, hsup, hs1b⟩ := bind_body_ok hs1
                obtain ⟨hLift, -⟩ := MBody.evalWith_lift_ok hs1b
                rw [heq] at hLift; cases Result.ok_injective hLift
                obtain ⟨uS, rfl⟩ := body_prefix _ _ hsup
                exact string_literal_support_root_view hsup
            obtain ⟨s2, _, hs2, run6⟩ := MBody.evalWith_bind_ok run5
            have hs2Rv : ∀ r0 inp0, s2 = .inr (r0, inp0) → inp0.root_view = inp.root_view := by
              intro r0 inp0 heq
              cases s1 with
              | inl _ =>
                obtain ⟨hLift, -⟩ := MBody.evalWith_lift_ok hs2
                obtain ⟨_, _, hLift⟩ := bind_eq_ok hLift
                obtain ⟨_, _, hLift⟩ := bind_eq_ok hLift
                rw [heq] at hLift; cases Result.ok_injective hLift
              | inr s1' =>
                obtain ⟨hLift, -⟩ := MBody.evalWith_lift_ok hs2
                have hEq := Result.ok_injective hLift
                rw [heq] at hEq
                exact hs1Rv r0 inp0 (by rw [← hEq])
            cases s2 with
            | inl _ => exact ih () _ _ _ _ (MBody.evalWith_call_ok run6)
            | inr p =>
              obtain ⟨hEnd, -⟩ := MBody.evalWith_lift_ok run6
              cases Result.ok_injective hEnd
              exact hs2Rv p.1 p.2 rfl
          · replace run2 := (evalWith_dite_neg hb).symm.trans run2
            exact ih () _ _ _ _ (MBody.evalWith_call_ok run2)
      exact hspec
    cases res with
    | inl s1 =>
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hloopRv
    | inr p =>
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hloopRv

private theorem query_loop0_loop0_body_root_view {cfg : limits.Config} {live : synthetic.Context} {s s' : parse.Input}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.query_loop0_loop0 s params q n st cfg live)
      used rest (r, s')) :
    s'.root_view = s.root_view :=
  congrArg (·.root_view) (queryLoopRecordUpdate hrun)

private theorem query_body_root_view {s s' : parse.Input}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.query' s params q n) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.query.Input.query'.eq_body] at hrun
  obtain ⟨iter, _, hrun⟩ := BodyRun.lift_bind hrun
  let spec := fun (_ : Unit)
      (args : core.slice.iter.Iter U32 × parse.Input × alloc.vec.Vec U32 × parse.query.Query × Usize)
      (_ : Cursor pureSignature)
      (out : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input)
      (_ : Cursor pureSignature) =>
    out.2.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.query.Input.query_loop0.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, params, q, n) (used ++ rest) (r, s') rest hrun
  intro _ ⟨it, inp, ps, q0, n0⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨o, it1⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases o with
  | some param =>
    obtain ⟨rv, _, hvn, run⟩ := MBody.evalWith_bind_ok run
    cases rv with
    | Ok _ => exact ih () (it1, inp, ps, q0, n0) _ out tail (MBody.evalWith_call_ok run)
    | Err _ =>
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]
  | none =>
    obtain ⟨s0, _, hs0, run⟩ := MBody.evalWith_bind_ok run
    have hs0Rv : ∀ r0 inp0, s0 = .inr (.inr (r0, inp0)) → inp0.root_view = inp.root_view := by
      intro r0 inp0 heq
      cases q0 with
      | Whnf _ | Infer _ =>
        obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs0; rw [heq] at hL; cases Result.ok_injective hL
      | DefEq a b =>
        obtain ⟨r1, _, _, hs0⟩ := MBody.evalWith_bind_ok hs0
        cases r1 with
        | Err _ =>
          obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs0; rw [heq] at hL
          obtain ⟨_, hO⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Result.ok_injective hL)))
          rw [← hO]
        | Ok _ =>
          obtain ⟨r2, _, _, hs0⟩ := MBody.evalWith_bind_ok hs0
          cases r2 with
          | Err _ =>
            obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs0; rw [heq] at hL
            obtain ⟨_, hO⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Result.ok_injective hL)))
            rw [← hO]
          | Ok _ =>
            obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs0; rw [heq] at hL; cases Result.ok_injective hL
    obtain ⟨s1, _, hs1, run⟩ := MBody.evalWith_bind_ok run
    have hs1Rv : ∀ r0 inp0, s1 = .inr (r0, inp0) → inp0.root_view = inp.root_view := by
      intro r0 inp0 heq
      cases s0 with
      | inl p =>
        obtain ⟨r1, _, _, hs1⟩ := MBody.evalWith_bind_ok hs1
        cases r1 with
        | Ok _ =>
          obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs1; rw [heq] at hL; cases Result.ok_injective hL
        | Err _ =>
          obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs1; rw [heq] at hL
          obtain ⟨_, hO⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hL))
          rw [← hO]
      | inr s0' =>
        obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs1
        have hEq := Result.ok_injective hL; rw [heq] at hEq
        exact hs0Rv r0 inp0 (by rw [← hEq])
    cases s1 with
    | inr p =>
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hs1Rv p.1 p.2 rfl
    | inl q1 =>
      obtain ⟨⟨rf, inp1⟩, _, hfl, run⟩ := MBody.evalWith_bind_ok run
      have hinp1 : inp1.root_view = inp.root_view := by
        have ⟨uF, hF⟩ := bodyRun_of_evalWith_ofBody hfl
        exact flush_body_root_view hF
      cases rf with
      | Err _ =>
        obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]; exact hinp1
      | Ok _ =>
        obtain ⟨s2, _, hs2, run⟩ := MBody.evalWith_bind_ok run
        have hs2Rv : (match s2 with | .inl x => x.root_view | .inr (_, x) => x.root_view) = inp1.root_view := by
          by_cases hgt : alloc.vec.Vec.len ps > 1#usize
          · replace hs2 := (evalWith_dite_pos hgt).symm.trans hs2
            obtain ⟨bDup, _, hs2a⟩ := bind_lift_ok hs2
            by_cases hbd : bDup = true
            · replace hs2a := (evalWith_dite_pos hbd).symm.trans hs2a
              obtain ⟨_, _, _, hs2b⟩ := bind_body_ok hs2a
              obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs2b; cases Result.ok_injective hL; rfl
            · replace hs2a := (evalWith_dite_neg hbd).symm.trans hs2a
              obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs2a; cases Result.ok_injective hL; rfl
          · replace hs2 := (evalWith_dite_neg hgt).symm.trans hs2
            obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs2; cases Result.ok_injective hL; rfl
        cases s2 with
        | inr p =>
          obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact hs2Rv.trans hinp1
        | inl inp2 =>
          have hinp2 : inp2.root_view = inp.root_view := hs2Rv.trans hinp1
          obtain ⟨s3, _, hs3, run⟩ := MBody.evalWith_bind_ok run
          have hs3Rv :
              (match s3 with
                | .inl _ => inp2.root_view
                | .inr (.inl (x, _)) => x.root_view
                | .inr (.inr (_, x)) => x.root_view) = inp2.root_view := by
            cases q1 with
            | Whnf _ | Infer _ =>
              obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs3; cases Result.ok_injective hL; rfl
            | DefEq a b =>
              obtain ⟨_, _, hs3a⟩ := bind_lift_ok hs3
              obtain ⟨b1, _, _, hs3b⟩ := bind_body_ok hs3a
              by_cases hb1 : b1 = true
              · replace hs3b := (evalWith_dite_pos hb1).symm.trans hs3b
                obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs3b
                obtain ⟨_, _, hL⟩ := bind_eq_ok hL
                cases Result.ok_injective hL; rfl
              · replace hs3b := (evalWith_dite_neg hb1).symm.trans hs3b
                obtain ⟨_, _, hs3c⟩ := bind_lift_ok hs3b
                obtain ⟨b2, _, _, hs3d⟩ := bind_body_ok hs3c
                by_cases hb2 : b2 = true
                · replace hs3d := (evalWith_dite_pos hb2).symm.trans hs3d
                  obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs3d
                  obtain ⟨_, _, hL⟩ := bind_eq_ok hL
                  cases Result.ok_injective hL; rfl
                · replace hs3d := (evalWith_dite_neg hb2).symm.trans hs3d
                  obtain ⟨⟨r1, inp3⟩, _, hc1, hs3e⟩ := MBody.evalWith_bind_ok hs3d
                  have hinp3 : inp3.root_view = inp2.root_view := by
                    have ⟨u1, h1⟩ := bodyRun_of_evalWith_ofBody hc1
                    exact check_string_literals_body_root_view h1
                  cases r1 with
                  | Err _ =>
                    obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs3e; cases Result.ok_injective hL; exact hinp3
                  | Ok _ =>
                    obtain ⟨⟨r2, inp4⟩, _, hc2, hs3f⟩ := MBody.evalWith_bind_ok hs3e
                    have hinp4 : inp4.root_view = inp3.root_view := by
                      have ⟨u2, h2⟩ := bodyRun_of_evalWith_ofBody hc2
                      exact check_string_literals_body_root_view h2
                    cases r2 with
                    | Err _ =>
                      obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs3f; cases Result.ok_injective hL; exact hinp4.trans hinp3
                    | Ok _ =>
                      obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs3f; cases Result.ok_injective hL; exact hinp4.trans hinp3
          obtain ⟨s4, _, hs4, run⟩ := MBody.evalWith_bind_ok run
          have hs4Rv : (match s4 with | .inl (x, _) => x.root_view | .inr (_, x) => x.root_view) = inp2.root_view := by
            cases s3 with
            | inr s3' =>
              obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs4; cases Result.ok_injective hL
              cases s4 <;> exact hs3Rv
            | inl p =>
              obtain ⟨_, _, hs4a⟩ := bind_lift_ok hs4
              obtain ⟨b1, _, _, hs4b⟩ := bind_body_ok hs4a
              by_cases hb1 : b1 = true
              · replace hs4b := (evalWith_dite_pos hb1).symm.trans hs4b
                obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs4b
                obtain ⟨_, _, hL⟩ := bind_eq_ok hL
                cases Result.ok_injective hL; rfl
              · replace hs4b := (evalWith_dite_neg hb1).symm.trans hs4b
                obtain ⟨⟨r1, inp3⟩, _, hc1, hs4c⟩ := MBody.evalWith_bind_ok hs4b
                have hinp3 : inp3.root_view = inp2.root_view := by
                  have ⟨u1, h1⟩ := bodyRun_of_evalWith_ofBody hc1
                  exact check_string_literals_body_root_view h1
                cases r1 with
                | Err _ =>
                  obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs4c; cases Result.ok_injective hL; exact hinp3
                | Ok _ =>
                  obtain ⟨hL, -⟩ := MBody.evalWith_lift_ok hs4c; cases Result.ok_injective hL; exact hinp3
          cases s4 with
          | inr p =>
            obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
            obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
            rw [← hOut]; exact hs4Rv.trans hinp2
          | inl p =>
            obtain ⟨_, _, _, run1⟩ := bind_body_ok run
            obtain ⟨_, _, run2⟩ := bind_lift_ok run1
            obtain ⟨_, _, _, run3⟩ := bind_body_ok run2
            obtain ⟨_, _, _, run4⟩ := bind_body_ok run3
            obtain ⟨_, _, run5⟩ := bind_lift_ok run4
            have ⟨uQ, hQ⟩ := bodyRun_of_evalWith_ofBody run5
            exact (query_loop0_loop0_body_root_view hQ).trans (hs4Rv.trans hinp2)

/-- Lifted `parse.Input.flush` simulation under `RepM` over `BodyRun` and `SimpleReplies`: steps
`KM.Step.flush` / `flushRefused`, preserving `RepViews` and `RepMarksM`. -/
theorem flush_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    ∃ k',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ RepM s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed s' k' g ctr) := by
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have legal := (poolHandleFrame (flush_balanced s) hrun hq).2
  exact module_flush_post hrep (flush_body_root_view hrun)
    (flush_with_order_simP entry rows hinv.base legal hrun)

/-- Lifted `whnf_under` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem whnf_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s params e n) used rest (r, s')) :
    ∃ k',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.whnf ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g ctr) ∧
        (k'.failed = true → RepMFailed s' k' g ctr)) := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have post := query_simP entry rows hinv.base hq hb
  obtain ⟨k', hok, herr⟩ := module_query_post (blake3 := blake3) hrep (query_body_root_view hb) post
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', post.growth, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only [QueryDenotes] at hmq
        rename_i ps' tm m
        obtain ⟨h1, htm, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only [AnswerDenotes] at hmans
        exact ⟨ps', tm, _, hps, hnd, htm, hmans, hstep, hrep'⟩
      · intro err hr
        cases hr
    | DefEq b => simp at hf
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', post.growth, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-- Lifted `infer_under` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem infer_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s params e n) used rest (r, s')) :
    ∃ k',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.infer ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g ctr) ∧
        (k'.failed = true → RepMFailed s' k' g ctr)) := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have post := query_simP entry rows hinv.base hq hb
  obtain ⟨k', hok, herr⟩ := module_query_post (blake3 := blake3) hrep (query_body_root_view hb) post
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', post.growth, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only [QueryDenotes] at hmq
        rename_i ps' tm m
        obtain ⟨h1, htm, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only [AnswerDenotes] at hmans
        exact ⟨ps', tm, _, hps, hnd, htm, hmans, hstep, hrep'⟩
      · intro err hr
        cases hr
    | DefEq b => simp at hf
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', post.growth, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-- Lifted `is_def_eq_under` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem is_def_eq_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s params a b n) used rest (r, s')) :
    ∃ k',
      ArenasExtend s s' ∧
      (∀ eq, r = .Ok eq →
        ∃ ps ta tb,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
          Model.KM.Step blake3 k (.session (.query (.defEq ps ta tb n.val))) (.answer (.flag eq)) k' ∧
          RepM s' k' g ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g ctr) ∧
        (k'.failed = true → RepMFailed s' k' g ctr)) := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have post := query_simP entry rows hinv.base hq hb
  obtain ⟨k', hok, herr⟩ := module_query_post (blake3 := blake3) hrep (query_body_root_view hb) post
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w => simp at hf
    | DefEq b0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', post.growth, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only [QueryDenotes] at hmq
        rename_i ps' ta tb m
        obtain ⟨h1, hta, htb, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only [AnswerDenotes] at hmans
        subst hmans
        exact ⟨ps', ta, tb, hps, hnd, hta, htb, hstep, hrep'⟩
      · intro err hr
        cases hr
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', post.growth, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

section M6ArtifactBalanced

open Leap.Host.Twin.Body

/-- Generated `commit_artifact_checkpoint` body balances its worker-pool handles. -/
theorem commit_artifact_checkpoint_balanced
    (self : parse.Input) (checkpoint : parse.transaction.Checkpoint) :
    HandlesBalanced (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint self checkpoint) := by
  unfold Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
  refine HandlesBalanced.bind (commit_checkpoint_balanced self checkpoint) fun _ =>
    HandlesBalanced.result_cases
      (fun _ => HandlesBalanced.lift _)
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))

/-- Generated `open_module_artifact` body balances its worker-pool handles. -/
theorem open_module_artifact_balanced
    (self : parse.Input) (module : parse.artifact.Module) (imports : parse.artifact.ResolvedImports) :
    HandlesBalanced (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact self module imports) := by
  unfold Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.dite (fun _ => HandlesBalanced.lift _) (fun _ => ?_)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.dite (fun _ => HandlesBalanced.lift _) (fun _ => ?_)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.dite (fun _ => HandlesBalanced.lift _) (fun _ => ?_)
  refine HandlesBalanced.bind (checkpoint_balanced _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (checkpoint_balanced _) fun _ =>
    HandlesBalanced.result_cases
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))

/-- Generated `begin_module_artifact` body balances its worker-pool handles. -/
theorem begin_module_artifact_balanced
    (self : parse.Input) (module : parse.artifact.Module) :
    HandlesBalanced (Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact self module) := by
  unfold Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases
      (fun val => open_module_artifact_balanced self module val)
      (fun _ => HandlesBalanced.lift _)

/-- Generated `commit_module_artifact` body balances its worker-pool handles. -/
theorem commit_module_artifact_balanced
    (self : parse.Input) (checkpoint : parse.artifact.ModuleCheckpoint)
    (module : parse.artifact.Module) (provenance : parse.artifact.manifest.Provenance) :
    HandlesBalanced (Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
      self checkpoint module provenance) := by
  unfold Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.dite
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
      (fun _ => ?_)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_)
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (commit_artifact_checkpoint_balanced _ _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_)
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_)
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (commit_artifact_checkpoint_balanced _ _) fun _ =>
    HandlesBalanced.lift _

/-- Generated `import_module_artifact` body balances its worker-pool handles. -/
theorem import_module_artifact_balanced
    (self : parse.Input) (module : parse.artifact.Module)
    (bytes : Slice U8) (expected_hash : Aeneas.Std.Array U8 32#usize) :
    HandlesBalanced (Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      self module bytes expected_hash) := by
  unfold Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.dite (fun _ => HandlesBalanced.lift _) (fun _ => ?_)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (open_module_artifact_balanced _ _ _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_)
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
  refine HandlesBalanced.bind (commit_artifact_checkpoint_balanced _ _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_)
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
  refine HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (commit_artifact_checkpoint_balanced _ _) fun _ =>
    HandlesBalanced.lift _

end M6ArtifactBalanced

end Layered.Stateful
