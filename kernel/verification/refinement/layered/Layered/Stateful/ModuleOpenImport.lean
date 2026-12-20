import Layered.Stateful.ModuleCommit
import SessionTheory.ListLemmas
import Layered.Stateful.ModuleImport
import Layered.Check.ModuleLocalPlacement

/-! # Module artifact import simulation -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Layered.Sim Layered.Check Layered.Session
open Leap.Host
open Leap.Host.PureRun
open Leap.Statement hiding Declared

/-- Reader helper R9a (`open_module_artifact`) over `BodyRun` and `SimpleReplies`: flushes pending
jobs, verifies `k.nativeNameOf M.index = some M.name` and `k.artifactOf M.index = none`, opens the
paired `(publication, module)` checkpoints with fresh drawn owners, and enters `M`'s module view
inside `import_module_artifact` (for both session and root importers), preserving `ArenasExtend`
and establishing `OpenImportInv k k' M` and `RepM` on `.Ok mcp` or `RepM`/`RepMFailed` on `.Err`. -/
theorem import_open_module_artifact_sim
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            MultiProcess.digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            MultiProcess.digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s rawMod imports)
      used rest (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        FreshDraw rs.draws iid mcp.publication.owner ∧
        FreshDraw rs.draws iid mcp.module.owner ∧
        mcp.publication.owner.val < mcp.module.owner.val ∧
        (iid, mcp.publication.owner) ∈ rs'.draws ∧
        (iid, mcp.module.owner) ∈ rs'.draws ∧
        ctr' = mcp.module.owner.val ∧
        OpenImportInv k k' M ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks.map EnterViewProof.clearMarkDeps ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ smOut.rowsC = g.rows) ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  obtain ⟨k', g', ctr', bound, growth, opened, refused⟩ :=
    open_module_artifact_checked hrep hinv hmod himps.1 hctr hq hrun
  refine ⟨k', g', ctr', bound, growth, ?_, refused⟩
  intro mcp returned
  obtain ⟨freshOut, freshIn, order, outDrawn, inDrawn, counter, inv,
    ⟨smIn, smOut, hgm, hcpIn, hcpOut, heOut, _, _, _, hrows⟩, _, rep⟩ :=
    opened mcp returned
  exact ⟨freshOut, freshIn, order, outDrawn, inDrawn, counter, inv,
    ⟨smIn, smOut, hgm, hcpIn, hcpOut, heOut, hrows⟩, rep⟩

private def importMark (k : Model.KM) (kind : Model.MarkKind) : Model.Mark :=
  ⟨k.entries.length, k.artifacts.length, kind, k.view, k.masked⟩

private theorem import_saved_marks_inactive {k : Model.KM}
    (inv : Model.KM.Inv k) (inactive : k.view = none) :
    ∀ mark ∈ k.marks, mark.view = none ∧ mark.masked = [] := by
  intro mark mem
  obtain ⟨i, atMark⟩ := List.getElem?_of_mem mem
  have knownInactive : mark.view = none := by
    cases atView : mark.view with
    | none => rfl
    | some view =>
      have same := (inv.marksView i mark atMark (by simp [atView])).1
      simp [inactive, atView] at same
  exact ⟨knownInactive, by
    simpa only [Model.ViewOK, knownInactive] using (inv.marksViewOK mark mem).1⟩

private theorem import_replay_marks_append {s : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {suffixEntries : List Model.MEntry}
    (prior : RepMarksM s k g ctr) :
    RepMarksM s { k with entries := k.entries ++ suffixEntries } g ctr := by
  let k' : Model.KM := { k with entries := k.entries ++ suffixEntries }
  have model : RepMarksModelM k' g := {
    lenEq := prior.model.lenEq
    markBounds := fun mk mem => (prior.model.markBounds mk mem).trans (by simp [k'])
    markDesc := prior.model.markDesc
    markArtBounds := prior.model.markArtBounds
    markArtDesc := prior.model.markArtDesc
    markChecked := fun i hi => by
      have hi' : i < k.marks.length := prior.model.lenEq ▸ hi
      have bound := prior.model.markBounds (k.marks[i]'hi') (List.getElem_mem hi')
      simpa only [k', List.take_append_of_le_length bound] using prior.model.markChecked i hi
    markIdentity := fun i hi => by
      have hi' : i < k.marks.length := prior.model.lenEq ▸ hi
      have bound := prior.model.markBounds (k.marks[i]'hi') (List.getElem_mem hi')
      have takes : k'.toK.entries.take (k.marks[i]'hi').len = k.toK.entries.take (k.marks[i]'hi').len := by
        simp only [k', Model.KM.toK, List.map_append]
        exact List.take_append_of_le_length (by simpa [Model.KM.toK] using bound)
      simpa only [k', takes] using prior.model.markIdentity i hi }
  refine { prior with model := model, markViews := ?_ }
  intro i m mk atMark saved
  have bound := prior.model.markBounds mk (List.mem_of_getElem? saved)
  simpa only [k', Model.KM.artifactsAt, List.take_append_of_le_length bound] using prior.markViews i m mk atMark saved

private theorem import_retained_counter {before after : parse.Input} {k k' : Model.KM}
    {g g' : RepGhost} {ctr ctr' : Nat}
    (prior : RepM before k g ctr) (restored : RepM after k' g' ctr')
    (marks : g'.marks = g.marks.map EnterViewProof.clearMarkDeps) :
    RepM after k' g' ctr := by
  have bound : ∀ mark ∈ g'.marks, mark.cp.owner.val ≤ ctr := by
    intro mark mem
    rw [marks] at mem
    obtain ⟨old, inPrior, rfl⟩ := List.mem_map.mp mem
    exact prior.marks.owners.2 old inPrior
  exact { restored with marks := { restored.marks with owners := ⟨restored.marks.owners.1, bound⟩ } }

private theorem restore_open_import
    {before opened failed out : parse.Input} {k₀ k : Model.KM} {g₀ g : RepGhost}
    {ctr : Nat} {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {smIn smOut : SavedMark} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (inv : OpenImportInv k₀ k M)
    (openRep : RepM opened k g ctr)
    (shape : g.marks = smIn :: smOut :: g₀.marks.map EnterViewProof.clearMarkDeps)
    (innerToken : smIn.cp = mcp.module) (outerToken : smOut.cp = mcp.publication)
    (savedGrow : ArenasExtend before smOut.inpC) (savedRows : smOut.rowsC = g₀.rows)
    (tx : failed.transaction = opened.transaction)
    (packed : RepPacked failed rows) (marks : RepMarksM failed k { g with rows } ctr)
    (caches : RepCachesFailed failed)
    (rollback : parse.artifact.Input.rollback_module_artifact failed mcp = .ok (r, out)) :
    r = .Ok () ∧ ArenasExtend before out ∧
      RepM out k₀.flushed { g₀ with marks := g₀.marks.map EnterViewProof.clearMarkDeps } ctr := by
  obtain ⟨inv₀, healthy, inactive, _, _, _, _, model⟩ := inv
  let tail := g₀.marks.map EnterViewProof.clearMarkDeps
  have maskEmpty := inv₀.viewOK
  rw [inactive] at maskEmpty
  change k₀.masked = [] at maskEmpty
  have stack : k.marks = importMark k₀ .modInner :: importMark k₀ .modOuter :: k₀.marks := by
    rw [model]; rfl
  have idleSaved := import_saved_marks_inactive inv₀ inactive
  have idleOuter (mark : Model.Mark) (mem : mark ∈ importMark k₀ .modOuter :: k₀.marks) :
      mark.view = none ∧ mark.masked = [] := by
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨inactive, maskEmpty⟩
    · exact idleSaved mark old
  have allInactive : ∀ mark ∈ k.marks, mark.view = none ∧ mark.masked = [] := by
    intro mark member
    rw [stack] at member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨inactive, maskEmpty⟩
    · exact idleOuter mark old
  have marked : RepMarksM failed k ⟨rows, smIn :: smOut :: tail⟩ ctr := by
    simpa only [shape, tail] using marks
  have innerOwner : failed.transaction = some mcp.module.owner := by
    rw [tx, openRep.marks.transaction, shape]
    simp [innerToken]
  unfold parse.artifact.Input.rollback_module_artifact at rollback
  obtain ⟨⟨rInner, mid⟩, innerRollback, outerRollback⟩ := bind_eq_ok rollback
  have innerOK := rollback_returns_ok_of_tx innerOwner innerRollback
  subst rInner
  have innerCall : parse.transaction.Input.rollback failed smIn.cp = .ok (.Ok (), mid) :=
    innerToken.symm ▸ innerRollback
  obtain ⟨_, midRep⟩ := ModuleRollbackProof.rollbackPackedOwned_inactive packed marked caches
    allInactive stack innerCall
  have outerAt : parse.transaction.Input.rollback mid mcp.publication = .ok (r, out) := outerRollback
  have outerOwner : mid.transaction = some mcp.publication.owner := by
    rw [midRep.marks.transaction]
    simp [outerToken]
  have outerOK := rollback_returns_ok_of_tx outerOwner outerAt
  subst r
  have outerCall : parse.transaction.Input.rollback mid smOut.cp = .ok (.Ok (), out) :=
    outerToken.symm ▸ outerAt
  obtain ⟨outGrow, finalRep⟩ := ModuleRollbackProof.rollbackPackedOwned_inactive
    midRep.packed midRep.marks ⟨midRep.caches.baseHolder, midRep.caches.constant⟩
    idleOuter rfl outerCall
  let midModel : Model.KM := { k with
    entries := k.entries.take k₀.entries.length, artifacts := k.artifactsAt k₀.artifacts.length
    marks := importMark k₀ .modOuter :: k₀.marks, view := k₀.view, masked := k₀.masked, failed := false }
  change RepM out { midModel with
    entries := midModel.entries.take k₀.entries.length, marks := k₀.marks
    artifacts := midModel.artifactsAt k₀.artifacts.length
    view := k₀.view, masked := k₀.masked, failed := false } ⟨smOut.rowsC, tail⟩ ctr at finalRep
  dsimp only [midModel] at finalRep
  rw [model, savedRows] at finalRep
  have entriesTaken : k₀.flushed.entries.take k₀.entries.length = k₀.flushed.entries := by
    apply List.take_of_length_le
    simp [Model.KM.flushed]
  have artifactsTaken : k₀.flushed.artifactsAt k₀.artifacts.length = k₀.artifacts := by
    simp [Model.KM.flushed, Model.KM.artifactsAt]
  let trimmed : Model.KM := { k₀.flushed with artifacts := k₀.flushed.artifactsAt k₀.artifacts.length }
  have normalized : RepM out { k₀.flushed with
    entries := (k₀.flushed.entries.take k₀.entries.length).take k₀.entries.length
    artifacts := trimmed.artifactsAt k₀.artifacts.length
    failed := false } ⟨g₀.rows, tail⟩ ctr := finalRep
  dsimp only [trimmed] at normalized
  rw [entriesTaken, entriesTaken, artifactsTaken] at normalized
  refine ⟨rfl, savedGrow.trans outGrow, ?_⟩
  simpa only [Model.KM.artifactsAt, Model.KM.flushed, List.drop_zero, Nat.sub_self,
    healthy, tail] using normalized

private theorem import_close_masked_find {k kReplay : Model.KM}
    {M : Model.ModuleArg} {new : List Model.MEntry}
    (entries : kReplay.entries = k.entries ++ new)
    (masked : kReplay.masked = Model.maskOf k M.partialAxioms) :
    ∀ m ∈ kReplay.masked, ∃ r, Model.findRow kReplay.toK.entries m.actualName = some r ∧
      r = m.original := by
  intro m mem
  rw [masked] at mem
  obtain ⟨p, _, found, actualName⟩ := Model.maskOf_mem mem
  refine ⟨m.original, ?_, rfl⟩
  rw [actualName, Model.KM.toK, entries, List.map_append]
  exact Model.findRow_append_of_some found

private theorem import_clear_mark_deps_twice (marks : List SavedMark) :
    (marks.map EnterViewProof.clearMarkDeps).map EnterViewProof.clearMarkDeps =
      marks.map EnterViewProof.clearMarkDeps := by
  rw [List.map_map]
  rfl

private theorem import_close_masked_flags {k₀ opened replayed : Model.KM} {M : Model.ModuleArg}
    (inv : OpenImportInv k₀ opened M) (masked : replayed.masked = opened.masked)
    (valid : Model.ValidMask k₀.flushed (Model.closureOf' k₀ (M.imports.map Prod.fst)) M.partialAxioms) :
    ∀ m ∈ replayed.masked, m.original.partialFlag = true ∧ m.original.unsafeFlag = false := by
  intro m mem
  rw [masked, inv.2.2.2.2.2.2.2] at mem
  obtain ⟨pair, present, original, _⟩ := Model.maskOf_mem mem
  obtain ⟨_, _, row, found, isPartial, safe⟩ := valid.2 pair present
  have same := Option.some.inj (found.symm.trans original)
  exact ⟨same ▸ isPartial, same ▸ safe⟩

private theorem import_close_all_rows_nodup {k₀ k kReplay : Model.KM}
    {M : Model.ModuleArg} {σ : Model.ASection} {ν : Nat → Model.Name}
    {new : List Model.MEntry}
    (prior : Model.KM.Inv k₀)
    (flushedEntries : k.entries = k₀.flushed.entries)
    (entries : kReplay.entries = k.entries ++ new)
    (realized : Model.Realized k M σ ν new) :
    ((Model.allRows kReplay.toK.entries).map (·.name)).Nodup := by
  have prefixRows : Model.allRows k.toK.entries = Model.allRows k₀.toK.entries := by
    rw [Model.allRows_toK, flushedEntries, ← Model.allRows_toK, Model.allRows_flushed]
  have projected : (new.flatMap (·.wireRows)).map (·.name) =
      (List.finRange σ.rowCount).map (fun i => ν i.val) := by
    rw [realized.2.2.2.2.2.1, Model.ASection.inst_map_name]
  have ordering := (Model.flatMap_wireRows_perm new).map (fun r => r.name)
  rw [Model.allRows_toK, entries, List.flatMap_append, List.map_append, List.nodup_append,
    ← Model.allRows_toK, prefixRows]
  refine ⟨Model.KM.allRows_names_nodup prior, ordering.nodup_iff.mp ?_, ?_⟩
  · rw [projected]
    exact (List.nodup_finRange σ.rowCount).map fun i j same =>
      Fin.ext (realized.2.1 i.val j.val i.isLt j.isLt same)
  · intro n inOld n' inNew same
    subst n'
    have keyIn : n ∈ (List.finRange σ.rowCount).map (fun i => ν i.val) :=
      projected ▸ ordering.mem_iff.mpr inNew
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp keyIn
    have fresh := realized.2.2.1 i.val i.isLt
    unfold Model.FreshName at fresh
    rw [prefixRows] at fresh
    exact fresh.2.1 inOld

private theorem import_close_owned_checked {k₀ kClosed : Model.KM}
    {k : Model.KM} {M : Model.ModuleArg} {σ : Model.ASection}
    {ν : Nat → Model.Name} {new : List Model.MEntry}
    (prior : Model.NoUnowned k₀)
    (entries : kClosed.entries = k₀.flushed.entries ++ new)
    (realized : Model.Realized k M σ ν new) :
    Model.NoUnowned kClosed ∧ Model.AllChecked kClosed := by
  have fields : ∀ e ∈ kClosed.entries, e.owner.isSome ∧ e.checked = true := by
    intro e mem
    rw [entries] at mem
    rcases List.mem_append.mp mem with old | added
    · obtain ⟨before, inPrior, rfl⟩ := List.mem_map.mp old
      exact ⟨prior before inPrior, rfl⟩
    · obtain ⟨checked, owner, _⟩ := realized.2.2.2.2.2.2.2.1 e added
      exact ⟨by simp [owner], checked⟩
  exact ⟨fun e mem => (fields e mem).1, fun e mem => (fields e mem).2⟩

private theorem import_close_owner_of_logical {k : Model.KM}
    (owned : Model.NoUnowned k) {r : Model.Row}
    (logical : r ∈ Model.logical k.toK.entries) : k.ownerOf r.name ≠ none := by
  have found : r ∈ k.entries.flatMap (·.rows) := by
    have mem : r ∈ Model.allRows k.toK.entries := (List.mem_filter.mp logical).1
    rwa [Model.allRows_toK] at mem
  obtain ⟨witness, inEntries, inRows⟩ := List.mem_flatMap.mp found
  unfold Model.KM.ownerOf
  cases entry : k.entries.find? (fun e => e.rows.any (·.name == r.name)) with
  | none =>
    have keyMatches : witness.rows.any (fun row => row.name == r.name) = true :=
      List.any_eq_true.mpr ⟨r, inRows, by simp⟩
    exact False.elim (List.find?_eq_none.mp entry witness inEntries keyMatches)
  | some e =>
    simpa [Option.isSome_iff_ne_none] using owned e (List.mem_of_find?_eq_some entry)

private theorem import_closed_prefix_no_module {k : Model.KM} {M : Model.ModuleArg}
    (inv : Model.KM.Inv k) (inactive : k.view = none)
    (unpublished : k.artifactOf M.index = none) :
    k.flushed.entries.filter (·.owner == some M.index) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e mem
  obtain ⟨before, inPrior, rfl⟩ := List.mem_map.mp mem
  intro eq
  have owner : before.owner = some M.index := by simpa using eq
  rcases inv.ownersClosed before inPrior M.index owner with artifact | active
  · simp [unpublished] at artifact
  · simp [inactive] at active
private theorem import_close_owned_entries {k₀ kClosed k : Model.KM}
    {M : Model.ModuleArg} {σ : Model.ASection}
    {ν : Nat → Model.Name} {new : List Model.MEntry}
    (inv : Model.KM.Inv k₀) (inactive : k₀.view = none)
    (unpublished : k₀.artifactOf M.index = none)
    (entries : kClosed.entries = k₀.flushed.entries ++ new)
    (realized : Model.Realized k M σ ν new) :
    kClosed.entries.filter (·.owner == some M.index) = new := by
  rw [entries, List.filter_append]
  have included : new.filter (·.owner == some M.index) = new := by
    apply List.filter_eq_self.mpr
    intro e mem
    simp [(realized.2.2.2.2.2.2.2.1 e mem).2.1]
  rw [included]
  rw [import_closed_prefix_no_module (M := M) inv inactive unpublished, List.nil_append]

private theorem import_open_jobs_empty {s : parse.Input} {k₀ k : Model.KM}
    {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    (inv : OpenImportInv k₀ k M) (rep : RepM s k g ctr) : s.jobs.val = [] := by
  apply List.length_eq_zero_iff.mp
  rw [rep.jobs.model.lenEq]
  have noDeferred : deferredIndices k.toK.entries = [] := by
    apply deferredIndices_eq_nil_iff.mpr
    rw [inv.2.2.2.2.2.2.2]
    intro e mem
    simp only [Model.KM.toK, Model.KM.flushed, List.map_map, List.mem_map, Function.comp_apply] at mem
    obtain ⟨entry, _, rfl⟩ := mem
    rfl
  simp [noDeferred]

private theorem import_replay_close_fields
    {opened replayed : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {M : Model.ModuleArg} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (call : ModuleCodec.ReplayBinds opened replayed reader arg tag rows addresses) :
    replayed.transaction_failed = false ∧ replayed.clique = none ∧ replayed.jobs.val = [] ∧
      replayed.views.installed_blocks = alloc.vec.Vec.new _ ∧
      ∃ curOrd, replayed.views.current = some curOrd := by
  obtain ⟨_, _, _, _, viewFields, _, work, _⟩ := call.registration_frame rep.packed.envRows
  have emptyWork : replayed.jobs.val = [] :=
    (congrArg (fun fields => fields.1.val) work).trans (import_open_jobs_empty inv rep)
  obtain ⟨baseInv, _, inactive, _, native, unpublished, _, openedModel⟩ := inv
  let view : Model.View := ⟨M.index, Model.closureOf k₀ M, false⟩
  have active : k.view = some view := by rw [openedModel]
  have nativeHere : (k.nativeNameOf view.module).isSome := by
    change (k.nativeNameOf M.index).isSome
    rw [openedModel]
    change (k₀.nativeNameOf M.index).isSome
    rw [native]; rfl
  obtain ⟨ord, _, current, _, _, _, _, _, blocks⟩ := rep.views.viewMatch.2.2.1 view active
  have noneOwned : k.entries.filter (·.owner == some view.module) = [] := by
    rw [openedModel]
    exact import_closed_prefix_no_module (M := M) baseInv inactive unpublished
  have noBlocks : opened.views.installed_blocks = alloc.vec.Vec.new _ := by
    have lengthColumns := (blocks nativeHere).1
    rw [noneOwned] at lengthColumns
    apply alloc.vec.Vec.ext
    apply List.length_eq_zero_iff.mp
    simpa only [List.length_map, List.length_nil] using congrArg List.length lengthColumns
  exact ⟨(congrArg (fun fields => fields.2.2) work).trans rep.notFailed.1,
    (congrArg (fun fields => fields.2.1) work).trans rep.caches.entry.2,
    emptyWork, (congrArg (fun fields => fields.2.2.2) viewFields).trans noBlocks,
    ord, (congrArg (fun fields => fields.2.1) viewFields).trans current⟩

section
open Leap.Host (AllReplies)

private structure QuietCheckpointPost (s s' : parse.Input) (cp : parse.transaction.Checkpoint) : Prop where
  transaction : s'.transaction = cp.parent
  healthy : s'.transaction_failed = false
  growth : ArenasExtend s s'
  empty : s'.jobs.val = []
  complete : s'.clique = none
  inactive : cp.views.current = none → s'.views.current = none

-- Invert the generated commit body through the root-view guard and empty flush.
private theorem checkpoint_commit_quiet
    {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (owner : s.transaction = some cp.owner)
    (healthy : s.transaction_failed = false) (empty : s.jobs.val = [])
    (complete : s.clique = none)
    (run : BodyRun (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp)
      used rest (r, s')) :
    (r = .Ok () ∧ QuietCheckpointPost s s' cp) ∨
      ∃ err, r = .Err err ∧ s' = s ∧ s.views.current ≠ none := by
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at run
  obtain ⟨check, checkAt, run⟩ := BodyRun.lift_bind run
  have checkOK : check = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at checkAt
    rw [owner] at checkAt
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, liftFun2, decide_true, bind_ok, ↓reduceIte] at checkAt
    exact (Result.ok_injective checkAt).symm
  subst checkOK
  obtain ⟨closes, closesAt, run⟩ := BodyRun.lift_bind run
  obtain ⟨⟨_, _⟩, vis, run⟩ := BodyRun.lift_bind run
  cases commitVisibility vis
  obtain ⟨selection, _, _, _, guard, run⟩ := BodyRun.bind run
  cases selection with
  | inr refused =>
    obtain ⟨err, closes, rfl⟩ : ∃ err, closes = true ∧ refused = (.Err err, s) := by
      cases closes with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at guard
        cases Result.ok_injective (BodyRun.lift guard).1
      | true =>
        simp only [↓reduceDIte] at guard
        obtain ⟨b, _, _, _, _, finish⟩ := BodyRun.bind guard
        have verdict := (BodyRun.lift finish).1
        cases b with
        | false => cases Result.ok_injective verdict
        | true =>
          simp only [↓reduceIte] at verdict
          obtain ⟨err, _, result⟩ := bind_eq_ok verdict
          exact ⟨err, rfl, (Sum.inr.inj (Result.ok_injective result)).symm⟩
    obtain ⟨status, final⟩ := Prod.mk.inj (Result.ok_injective (BodyRun.lift run).1)
    refine .inr ⟨err, status.symm, final.symm, ?_⟩
    intro inactive
    rw [closes] at closesAt
    simp [parse.views.Input.in_module, inactive, core.option.Option.is_some] at closesAt
  | inl selected =>
    cases selected
    obtain ⟨⟨flushed, afterFlush⟩, _, _, _, flush, run⟩ := BodyRun.bind run
    obtain ⟨flushedOK, afterFlushEq⟩ := flush_when_empty_twin healthy empty complete flush
    subst flushed
    subst afterFlush
    obtain ⟨status, transaction, ready, growth, jobs, clique, inactive⟩ :=
      commit_checkpoint_after_flush s cp closes run
    exact .inl ⟨status, transaction, ready, growth, (congrArg (·.val) jobs).trans empty,
      clique.trans complete, inactive⟩


private theorem artifact_commit_refusal_rollback
    {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    {err : error_ast.Error error.Diagnostic}
    {used rest : Cursor pureSignature} {o : Option InputId} {rs rs' : ReplyState}
    (owner : s.transaction = some cp.owner)
    (healthy : s.transaction_failed = false) (empty : s.jobs.val = [])
    (complete : s.clique = none)
    (replies : SimpleReplies pureSessionProgram.closures o rs used rs')
    (run : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint s cp)
      used rest (.Err err, s')) :
    ∃ (status : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (undoUsed undoRest : Cursor pureSignature) (undoStart undoEnd : ReplyState),
      BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s cp)
        undoUsed undoRest (status, s') ∧
      SimpleReplies pureSessionProgram.closures o undoStart undoUsed undoEnd := by
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at run
  obtain ⟨⟨status, committed⟩, _, _, rfl, commit, continuation⟩ := BodyRun.bind run
  obtain ⟨undoStart, _, replies⟩ := SimpleReplies.split replies
  rcases checkpoint_commit_quiet owner healthy empty complete commit with succeeded | ⟨_, rfl, rfl, _⟩
  · obtain ⟨rfl, _⟩ := succeeded
    cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift continuation).1)).1
  · obtain ⟨⟨status, recovered⟩, undoUsed, _, split, rollback, finish⟩ := BodyRun.bind continuation
    rw [split] at replies
    obtain ⟨undoEnd, undoReplies, _⟩ := SimpleReplies.split replies
    cases status <;>
      (have same := (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).2
       subst recovered
       exact ⟨_, undoUsed, _, undoStart, undoEnd, rollback, undoReplies⟩)
private theorem import_publication_quiet_success
    {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (owner : s.transaction = some cp.owner)
    (healthy : s.transaction_failed = false) (empty : s.jobs.val = [])
    (complete : s.clique = none) (inactive : s.views.current = none)
    (run : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint s cp)
      used rest (r, s')) : r = .Ok () := by
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at run
  obtain ⟨⟨status, middle⟩, _, _, _, committed, finish⟩ := BodyRun.bind run
  rcases checkpoint_commit_quiet owner healthy empty complete committed with
    ⟨rfl, _⟩ | ⟨_, _, _, active⟩
  · exact (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1.symm
  · exact False.elim (active inactive)

private theorem import_rollback_pair_source
    {opened before mid out : parse.Input} {k₀ k : Model.KM} {g : RepGhost}
    {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {smIn smOut : SavedMark} {saved : List SavedMark}
    {rows : U32 → Option env.Decl} {ctr : Nat}
    {o : Option InputId} {uIn tIn uOut tOut : Cursor pureSignature}
    {rIn rOut : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (shape : g.marks = smIn :: smOut :: saved)
    (innerToken : smIn.cp = mcp.module) (outerToken : smOut.cp = mcp.publication)
    (packed : RepPacked before rows) (marks : RepMarksM before k { g with rows } ctr)
    (inReplies : AllReplies (LegalReply pureSessionProgram.closures o) uIn)
    (outReplies : AllReplies (LegalReply pureSessionProgram.closures o) uOut)
    (inRun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback before mcp.module) uIn tIn (rIn, mid))
    (outRun : rIn = .Ok () →
      BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback mid mcp.publication) uOut tOut (rOut, out)) :
    parse.artifact.Input.rollback_module_artifact before mcp = .ok (rOut, out) := by
  let inMark := importMark k₀ .modInner
  let outMark := importMark k₀ .modOuter
  have stack : k.marks = inMark :: outMark :: k₀.marks := by rw [inv.2.2.2.2.2.2.2]; rfl
  have marked : RepMarksM before k ⟨rows, smIn :: smOut :: saved⟩ ctr := by
    simpa only [shape] using marks
  have idle {i : Nat} {sm : SavedMark} {mk : Model.Mark}
      (physical : g.marks[i]? = some sm) (model : k.marks[i]? = some mk)
      (noView : mk.view = none) : sm.cp.views.current = none := by
    have answer := (rep.marks.markViews i sm mk physical model).1
    rw [noView] at answer
    cases hc : sm.cp.views.current
    · rfl
    · rw [hc] at answer
      cases answer
  have hIdleIn : smIn.cp.views.current = none :=
    idle (i := 0) (by rw [shape]; rfl) (by rw [stack]; rfl) (show inMark.view = none from inv.2.2.1)
  have hIdleOut : smOut.cp.views.current = none :=
    idle (i := 1) (by rw [shape]; rfl) (by rw [stack]; rfl) (show outMark.view = none from inv.2.2.1)
  have truncate {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
      {used rest : Cursor pureSignature} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (run : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s cp) used rest (r,s')) :
      BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s cp) used ([] : Cursor pureSignature) (r, s') := by
    simpa only [BodyRun, List.append_nil] using run.truncate
  have sourceIn := rollback_body_packed_src packed marked stack
    (by simpa only [List.append_nil] using inReplies) (truncate (innerToken.symm ▸ inRun))
  have owner : before.transaction = some smIn.cp.owner := by
    rw [marked.transaction]
    rfl
  have rInOk := rollback_returns_ok_of_tx owner sourceIn
  have publicationRun := outRun rInOk
  subst rIn
  have sourceOut := rollback_body_packed_src_after_one packed marked stack hIdleIn hIdleOut
    sourceIn (by simpa only [List.append_nil] using outReplies) (truncate (outerToken.symm ▸ publicationRun))
  unfold parse.artifact.Input.rollback_module_artifact
  rw [← innerToken, sourceIn, bind_ok]
  exact outerToken ▸ sourceOut

private theorem import_rollback_refused_step
    {before opened replayed out : parse.Input}
    {k₀ k : Model.KM} {g₀ g : RepGhost} {ctr₀ ctr : Nat}
    {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {smIn smOut : SavedMark} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {bytes : List UInt8} {hash : Model.Digest}
    (prior : RepM before k₀ g₀ ctr₀) (quot : QuotEqNameM6 k₀)
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (shape : g.marks = smIn :: smOut :: g₀.marks.map EnterViewProof.clearMarkDeps)
    (innerToken : smIn.cp = mcp.module) (outerToken : smOut.cp = mcp.publication)
    (savedGrow : ArenasExtend before smOut.inpC) (savedRows : smOut.rowsC = g₀.rows)
    (owner : replayed.transaction = opened.transaction)
    (packed : RepPacked replayed rows) (marks : RepMarksM replayed k { g with rows } ctr)
    (caches : RepCachesFailed replayed)
    (undo : parse.artifact.Input.rollback_module_artifact replayed mcp = .ok (r, out)) :
    let g' := { g₀ with marks := g₀.marks.map EnterViewProof.clearMarkDeps }
    r = .Ok () ∧ ArenasExtend before out ∧ QuotEqNameM6 k₀.flushed ∧
      Model.KM.Step MultiProcess.blake3 k₀ (.importModule M bytes hash) .err k₀.flushed ∧
      RepM out k₀.flushed g' ctr₀ := by
  obtain ⟨done, growth, restored⟩ :=
    restore_open_import inv rep shape innerToken outerToken savedGrow savedRows owner packed marks caches undo
  refine ⟨done, growth, ?_, .importModuleRefusedAfter inv.2.1 inv.2.2.2.2.2.2.1,
    import_retained_counter prior restored rfl⟩
  intro e found row contains q fam eqName kind
  obtain ⟨before, member, rfl⟩ := List.mem_map.mp found
  exact quot before member row contains q fam eqName kind

private theorem import_refused_inner_commit
    {before opened replayed mid out : parse.Input}
    {k₀ k : Model.KM} {g₀ g : RepGhost} {ctr₀ ctr : Nat}
    {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {smIn smOut : SavedMark} {rows : U32 → Option env.Decl}
    {err : error_ast.Error error.Diagnostic}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {bytes : List UInt8} {hash : Model.Digest}
    {o : Option InputId} {closeUsed closeRest undoUsed undoRest : Cursor pureSignature}
    {closeStart closeEnd undoEnd : ReplyState}
    (prior : RepM before k₀ g₀ ctr₀) (quot : QuotEqNameM6 k₀)
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (shape : g.marks = smIn :: smOut :: g₀.marks.map EnterViewProof.clearMarkDeps)
    (innerToken : smIn.cp = mcp.module) (outerToken : smOut.cp = mcp.publication)
    (savedGrow : ArenasExtend before smOut.inpC) (savedRows : smOut.rowsC = g₀.rows)
    (packed : RepPacked replayed rows) (marks : RepMarksM replayed k { g with rows } ctr)
    (caches : RepCachesFailed replayed)
    (healthy : replayed.transaction_failed = false) (empty : replayed.jobs.val = [])
    (complete : replayed.clique = none)
    (close : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed mcp.module)
      closeUsed closeRest (.Err err, mid))
    (closeReplies : SimpleReplies pureSessionProgram.closures o closeStart closeUsed closeEnd)
    (undo : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback mid mcp.publication)
      undoUsed undoRest (r, out))
    (undoReplies : SimpleReplies pureSessionProgram.closures o closeEnd undoUsed undoEnd) :
    let g' := { g₀ with marks := g₀.marks.map EnterViewProof.clearMarkDeps }
    r = .Ok () ∧ ArenasExtend before out ∧ QuotEqNameM6 k₀.flushed ∧
      Model.KM.Step MultiProcess.blake3 k₀ (.importModule M bytes hash) .err k₀.flushed ∧
      RepM out k₀.flushed g' ctr₀ := by
  have owner : replayed.transaction = some mcp.module.owner := by
    rw [marks.transaction]
    change (g.marks.head?).map (fun m => m.cp.owner) = _
    rw [shape]
    simp [innerToken]
  have tx : replayed.transaction = opened.transaction := by
    rw [owner, rep.marks.transaction, shape]
    simp [innerToken]
  obtain ⟨_, _, _, _, _, undoInner, innerReplies⟩ :=
    artifact_commit_refusal_rollback owner healthy empty complete closeReplies close
  have undoBoth := import_rollback_pair_source inv rep shape innerToken outerToken packed marks
    (SimpleReplies.allLegal innerReplies) (SimpleReplies.allLegal undoReplies) undoInner (fun _ => undo)
  exact import_rollback_refused_step prior quot inv rep shape innerToken outerToken savedGrow savedRows
    tx packed marks caches undoBoth

end


section
open Leap.Host.PureRun
open Layered.Check.ModuleCodec

/-- The successful host run visits the same states used by the reader and
publication simulations, with each effectful call retaining its reply slice. -/
private structure ImportSuccessRun
    (input output : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (hash : Array U8 32#usize)
    (provenance : parse.artifact.manifest.Provenance)
    (iid : InputId) (rs : ReplyState) : Type where
  imports : parse.artifact.ResolvedImports
  start : parse.artifact.wire.Reader
  payload : parse.artifact.wire.Reader
  checkpoint : parse.artifact.ModuleCheckpoint
  opened : parse.Input
  replayed : parse.Input
  closed : parse.Input
  rows : parse.artifact.arena.Rows
  addresses : alloc.vec.Vec (Array U8 32#usize × U32)
  packed : parse.artifact.InstalledRows
  ownedName : alloc.sync.Arc Str
  registry : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)
  usedResolve : Cursor pureSignature
  restResolve : Cursor pureSignature
  usedOpen : Cursor pureSignature
  restOpen : Cursor pureSignature
  usedReplay : Cursor pureSignature
  restReplay : Cursor pureSignature
  usedClose : Cursor pureSignature
  restClose : Cursor pureSignature
  usedPack : Cursor pureSignature
  restPack : Cursor pureSignature
  usedInsert : Cursor pureSignature
  restInsert : Cursor pureSignature
  usedPublish : Cursor pureSignature
  restPublish : Cursor pureSignature
  openStart : ReplyState
  openReplies : ReplyState
  hashResult : parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher.hash () bytes = .ok hash
  resolve : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Module.resolve_imports arg input)
    usedResolve restResolve (.Ok imports)
  resolveReplies : SimpleReplies pureSessionProgram.closures (some iid) rs usedResolve openStart
  initReader : parse.artifact.wire.Reader.new bytes = .ok start
  manifest : parse.artifact.manifest.read start arg imports.modules.deref = .ok (.Ok provenance, payload)
  openModule : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact input arg imports)
    usedOpen restOpen (.Ok checkpoint, opened)
  openLegal : SimpleReplies pureSessionProgram.closures (some iid) openStart usedOpen openReplies
  replay : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.replay opened payload arg provenance)
    usedReplay restReplay (.Ok (rows, addresses), replayed)
  replayLegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures (some iid)) usedReplay
  closeModule : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed checkpoint.module)
    usedClose restClose (.Ok (), closed)
  closeStart : ReplyState
  closeEnd : ReplyState
  closeLegal : SimpleReplies pureSessionProgram.closures (some iid) closeStart usedClose closeEnd
  pack : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned closed rows addresses.deref)
    usedPack restPack packed
  packLegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures (some iid)) usedPack
  ownName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from arg.name = .ok ownedName
  insert : BodyRun
    (Leap.Host.Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3
      closed.views.artifacts arg.index
      (alloc.sync.Arc.new ⟨ownedName, hash, arg.toolchain, provenance, imports.direct, packed⟩))
    usedInsert restInsert registry
  insertLegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures (some iid)) usedInsert
  publish : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
    { closed with views := { closed.views with artifacts := registry } } checkpoint.publication)
    usedPublish restPublish (.Ok (), output)
  publishStart : ReplyState
  publishEnd : ReplyState
  publishLegal : SimpleReplies pureSessionProgram.closures (some iid) publishStart usedPublish publishEnd

private theorem import_success_run
    {s out : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {hash : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    {iid : InputId} {rs rs' : ReplyState} {used rest : Cursor pureSignature}
    (replies : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (ran : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s arg bytes hash) used rest (.Ok tag, out)) :
    Nonempty (ImportSuccessRun s out arg bytes hash tag iid rs) := by
  rw [Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact.eq_body,
    Leap.Host.Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L046_0.eq_body] at ran
  obtain ⟨actual, hashAt, hashing⟩ := BodyRun.lift_bind ran
  obtain ⟨marked, compared, checked⟩ := BodyRun.lift_bind hashing
  by_cases differs : marked = true
  · rw [dite_eq_left differs] at checked
    obtain ⟨e, _, result⟩ := Leap.Refinement.Fixpoint.bind_eq_ok (BodyRun.lift checked).1
    cases (Prod.mk.inj (Result.ok_injective result)).1
  · rw [dite_eq_right differs] at checked
    rw [u8_array_ne] at compared
    have hashMatches : actual = hash := of_not_not (by
      intro mismatch
      rw [decide_eq_true mismatch] at compared
      exact differs (Result.ok_injective compared).symm)
    have hashResult := hashMatches ▸ hashAt
    obtain ⟨rResolve, resolveUsed, afterResolve, rfl, resolved, ran⟩ := BodyRun.bind checked
    obtain ⟨resolvedState, resolveReplies, replies⟩ := SimpleReplies.split replies
    cases rResolve with
    | Err _ =>
      cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).1
    | Ok imports =>
      obtain ⟨start, reader, ran⟩ := BodyRun.lift_bind ran
      obtain ⟨⟨rManifest, payload⟩, manifest, ran⟩ := BodyRun.lift_bind ran
      cases rManifest with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).1
      | Ok prov =>
        obtain ⟨⟨rOpen, opened⟩, openUsed, afterOpen, rfl, opening, ran⟩ := BodyRun.bind ran
        obtain ⟨openState, openReplies, replies⟩ := SimpleReplies.split replies
        cases rOpen with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).1
        | Ok checkpoint =>
          obtain ⟨⟨rReplay, replayed⟩, replayUsed, afterReplay, rfl, replay, ran⟩ := BodyRun.bind ran
          obtain ⟨replayState, replayReplies, replies⟩ := SimpleReplies.split replies
          cases rReplay with
          | Err _ =>
            obtain ⟨⟨rRollback, _⟩, _, _, _, _, finish⟩ := BodyRun.bind ran
            cases rRollback <;> cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1
          | Ok payloadRows =>
            obtain ⟨rows, addresses⟩ := payloadRows
            obtain ⟨⟨rClose, closed⟩, closeUsed, afterClose, rfl, close, ran⟩ := BodyRun.bind ran
            obtain ⟨closeState, closeReplies, replies⟩ := SimpleReplies.split replies
            cases rClose with
            | Err _ =>
              obtain ⟨⟨rRollback, _⟩, _, _, _, _, finish⟩ := BodyRun.bind ran
              cases rRollback <;> cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1
            | Ok done =>
              cases done
              obtain ⟨packed, packUsed, afterPack, rfl, pack, ran⟩ := BodyRun.bind ran
              obtain ⟨packState, packReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨ownedName, madeName, ran⟩ := BodyRun.lift_bind ran
              obtain ⟨witness, arc, ran⟩ := BodyRun.lift_bind ran
              simp only [lift, Result.ok.injEq] at arc
              subst witness
              obtain ⟨registry, insertUsed, afterInsert, rfl, insert, ran⟩ := BodyRun.bind ran
              obtain ⟨insertState, insertReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨⟨rPublish, published⟩, publish, ran⟩ := BodyRun.bind_lift ran
              cases rPublish with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective ran)).1
              | Ok u =>
                cases u
                have eq := Prod.mk.inj (Result.ok_injective ran)
                have sameOutput : published = out := eq.2
                subst published
                cases core.result.Result.Ok.inj eq.1
                exact ⟨{
                  imports := imports, start := start, payload := payload, checkpoint := checkpoint
                  opened := opened, replayed := replayed, closed := closed, rows := rows, addresses := addresses
                  packed := packed, ownedName := ownedName, registry := registry
                  usedResolve := resolveUsed, restResolve := _, usedOpen := openUsed, restOpen := _
                  usedReplay := replayUsed, restReplay := _, usedClose := closeUsed, restClose := _
                  usedPack := packUsed, restPack := _, usedInsert := insertUsed, restInsert := _
                  usedPublish := afterInsert, restPublish := rest, openStart := resolvedState, openReplies := openState
                  hashResult := hashResult, resolve := resolved, resolveReplies := resolveReplies
                  initReader := reader, manifest := manifest, openModule := opening
                  openLegal := openReplies
                  replay := replay, replayLegal := SimpleReplies.allLegal replayReplies, closeModule := close
                  closeStart := replayState, closeEnd := closeState, closeLegal := closeReplies
                  pack := pack, packLegal := SimpleReplies.allLegal packReplies, ownName := madeName
                  insert := insert, insertLegal := SimpleReplies.allLegal insertReplies, publish := publish
                  publishStart := insertState, publishEnd := rs', publishLegal := replies }⟩
end


private theorem open_module_artifact_ok_guards
    {s s' : parse.Input} {rawMod : parse.artifact.Module} {imports : parse.artifact.ResolvedImports}
    {mcp : parse.artifact.ModuleCheckpoint} {q rest : Cursor pureSignature}
    (hrun : (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
      s rawMod imports).eval
      (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
      s rawMod imports).entry q = .ok ((.Ok mcp, s'), rest)) :
    s.transaction_failed = false ∧
    s.views.current = none ∧
    parse.views.Input.has_unowned_declarations s = .ok false := by
  rw [Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at hrun
  obtain ⟨r0, hr0, h1⟩ := Leap.Host.PureRun.body_bind_lift_ok hrun
  cases r0 with
  | Err e =>
    obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h1
    cases (Prod.mk.inj (Result.ok_injective hv)).1
  | Ok _ =>
    have hnf : s.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hr0
      cases htf : s.transaction_failed
      · rfl
      · simp [htf] at hr0
        obtain ⟨_, _, hr0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr0
        cases Result.ok_injective hr0
    obtain ⟨bIn, hbIn, h2⟩ := Leap.Host.PureRun.body_bind_lift_ok h1
    by_cases hbt : bIn = true
    · subst hbt
      rw [dite_eq_left rfl] at h2
      obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h2
      obtain ⟨_, _, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
      cases (Prod.mk.inj (Result.ok_injective hv)).1
    · have hbInF : bIn = false := Bool.eq_false_iff.mpr hbt
      subst hbInF
      rw [dite_eq_right hbt] at h2
      have hcur : s.views.current = none := by
        unfold parse.views.Input.in_module at hbIn
        cases hc : s.views.current
        · rfl
        · simp [hc, core.option.Option.is_some] at hbIn
      obtain ⟨oNat, _, _, h3⟩ := Leap.Host.PureRun.body_bind_ok h2
      obtain ⟨bNe, _, h4⟩ := Leap.Host.PureRun.body_bind_lift_ok h3
      by_cases hbNeT : bNe = true
      · subst hbNeT
        rw [dite_eq_left rfl] at h4
        obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h4
        obtain ⟨_, _, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
        cases (Prod.mk.inj (Result.ok_injective hv)).1
      · rw [dite_eq_right hbNeT] at h4
        obtain ⟨bUn, hbUn, h5⟩ := Leap.Host.PureRun.body_bind_lift_ok h4
        by_cases hbUnT : bUn = true
        · subst hbUnT
          rw [dite_eq_left rfl] at h5
          obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h5
          obtain ⟨_, _, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
          cases (Prod.mk.inj (Result.ok_injective hv)).1
        · have hbUnF : bUn = false := Bool.eq_false_iff.mpr hbUnT
          subst hbUnF
          exact ⟨hnf, hcur, hbUn⟩

/-- A successful `import_module_artifact` run establishes that the input had not failed,
was outside any active module view, and had no unowned declarations. -/
theorem import_ok_guards
    {s out : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {hash : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    {iid : InputId} {rs rs' : ReplyState} {used rest : Cursor pureSignature}
    (replies : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (ran : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s arg bytes hash) used rest (.Ok tag, out)) :
    s.transaction_failed = false ∧ s.views.current = none ∧
      parse.views.Input.has_unowned_declarations s = .ok false := by
  obtain ⟨observed⟩ := import_success_run replies ran
  exact open_module_artifact_ok_guards observed.openModule

/-- The decoded reader rows determine the renamed writer entries and their
declaration identities and reserved-name safety. -/
theorem certified_import_entries
    {k kW : Model.KM} {M MW : Model.ModuleArg} {σ : Model.ASection}
    {ν : Nat → Model.Name} {decoded : List Model.MEntry}
    {secOfHash : Model.Digest → Option Model.ASection} {bytes : List UInt8} {hash : Model.Digest}
    (hinv : Model.KM.Inv k) (hinvW : Model.KM.Inv kW)
    (hquot : QuotEqNameM6 k) (hquotW : QuotEqNameM6 kW) (notRootW : kW.isRoot = false)
    (cert : Model.ArtifactsCertified secOfHash k) (certW : Model.ArtifactsCertified secOfHash kW)
    (checkedW : ∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true)
    (closureW : ∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW)
    (sectionW : Model.SectionOf kW MW σ)
    (healthy : k.failed = false) (inactive : k.view = none) (owned : Model.NoUnowned k)
    (flushed : k.toK.FlushOK)
    (hashAt : MultiProcess.blake3 bytes = hash) (encoding : Model.Encodes σ bytes)
    (refs : Model.RefsInstalled k.flushed M σ) (realized : Model.Realized k.flushed M σ ν decoded)
    (noncopy : ∀ e ∈ decoded, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) :
    ∃ φ : Model.Renaming,
      let installed := (kW.entries.filter (·.owner == some MW.index)).map
        (Model.MEntry.renameForImport φ M.index)
      let after : Model.KM :=
        { k.flushed with
          entries := k.flushed.entries ++ installed
          artifacts := (M.index, k.flushed.entries.length + installed.length,
            ⟨M.name, hash, M.toolchain, σ.provenance, M.imports.map Prod.fst,
              Model.rowNamesOf installed⟩) :: k.artifacts }
      Model.Realized k.flushed M σ ν installed ∧
      σ.IdentitiesAgree ν (Model.depRowOf k.flushed σ) installed ∧
      (∀ e ∈ installed, ∀ r ∈ e.rows, Model.isReservedName r.name = true →
        r.unsafeFlag = false ∧ r.partialFlag = false) ∧
      QuotEqNameM6 after ∧ Model.KM.Step MultiProcess.blake3 k (.importModule M bytes hash) .ok after := by
  have invFlushed := Model.KM.inv_flushed hinv flushed
  have certFlushed := cert.of_flushed
  obtain ⟨bijection, _, readback, parents⟩ :=
    Model.deps_correspond hinvW invFlushed certW certFlushed sectionW refs realized
  obtain ⟨φ, extending, _⟩ := Model.renaming_of_partial bijection parents
  have wire := (readback φ extending).2
  have installed := Model.import_realized_transfer sectionW realized wire
  have identities := Model.import_identities_agree hinvW invFlushed certW certFlushed sectionW refs extending
  have safe := Model.import_reserved_safe (M_W := MW) (M_R := M) (φ := φ) hinvW
  have copies := Model.import_noncopy_transfer (M_R := M) wire noncopy
  have valid := Model.import_entries_valid hinvW hinv certW cert checkedW closureW sectionW refs realized extending
  refine ⟨φ, installed, identities, safe, ?_,
    .importModule healthy inactive owned flushed hashAt encoding refs installed copies valid⟩
  intro e member row rowMem kind family eqName quot
  rcases List.mem_append.mp member with old | new
  · obtain ⟨e₀, e₀Mem, rfl⟩ := List.mem_map.mp old
    exact hquot e₀ e₀Mem row rowMem kind family eqName quot
  · obtain ⟨eW, memberW, rfl⟩ := List.mem_map.mp new
    obtain ⟨rowW, rowMemW, rfl⟩ := List.mem_map.mp rowMem
    cases kindW : rowW.kind <;>
      simp only [Model.Row.rename, Model.Kind.rename, kindW, Model.Kind.quotient.injEq] at quot <;>
      try contradiction
    case quotient kind₀ fam₀ eq₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := quot
      have validW := hquotW eW (List.mem_filter.mp memberW).1 rowW rowMemW kind₀ fam₀ eq₀ kindW
      simp only [notRootW, Bool.false_eq_true, ↓reduceIte] at validW
      obtain ⟨rfl, rfl⟩ := validW
      have quotFixed := φ.fixed `Quot (by simp [Model.fixedNames])
      have eqFixed := φ.fixed `Eq (by simp [Model.fixedNames])
      cases k.isRoot <;> simp [Model.KM.flushed, quotFixed, eqFixed, MultiProcess.IsEqName]


section
open Leap.Host Leap.Host.PureRun
open Layered.Check.ModuleCodec

/-- The selected native imports agree with the requested indices, hashes, and
toolchain in the reader's model registry. -/
private theorem import_resolved_matches {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {raw : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    (views : RepViews s k rows) (arg : DenotesModuleArg s raw M)
    (resolved : parse.artifact.Module.resolve_imports raw s = .ok (.Ok imports)) :
    imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
    List.Forall₂
      (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
        ∃ model, k.artifactOf imp.1 = some model ∧
          strToUTF8? art.«name» = some model.name ∧
          MultiProcess.digestOfArray art.hash = model.hash ∧ model.hash = imp.2 ∧
          MultiProcess.digestOfArray art.toolchain = model.toolchain ∧ model.toolchain = M.toolchain)
      imports.modules.val M.imports := by
  obtain ⟨direct, ordered⟩ := resolve_imports_at resolved
  constructor
  · rw [direct, ← arg.importsEq, List.map_map, List.map_map]
    rfl
  · rw [← arg.importsEq]
    -- The raw registry is keyed by the raw U32, before translating to Model.ModIdx.
    apply List.forall₂_map_right_iff.mpr
    have swapped : List.Forall₂ (fun art request => DirectImportAt s raw.toolchain request art)
        imports.modules.val raw.imports.val := List.Forall₂.flip ordered
    apply swapped.imp
    intro art imp ⟨read, hash, toolchain⟩
    change lookupArtifactMap s.views.artifacts imp.module = .ok (some art) at read
    obtain ⟨observed, got, existsModel, relation⟩ := views.artifactsMatch imp.module
    have observedAt : observed = some art := Result.ok_injective (got.symm.trans read)
    subst observed
    obtain ⟨model, atModel⟩ := Option.isSome_iff_exists.mp (existsModel.mp rfl)
    obtain ⟨dn, dh, dt, _, _, _, _⟩ := relation art model rfl atModel
    refine ⟨model, atModel, dn, dh, ?_, dt, ?_⟩
    · exact dh.symm.trans (congrArg MultiProcess.digestOfArray hash)
    · exact dt.symm.trans ((congrArg MultiProcess.digestOfArray toolchain).trans arg.toolchainEq)

section
open Layered.Check.ModuleCodec ModuleWire

private theorem import_artifact_wire_handles {s : parse.Input} {k : Model.KM}
    {M : Model.ModuleArg} {σ : Model.ASection} {ν : Nat → Model.Name}
    {new : List Model.MEntry} {keys : List U32}
    (realized : Model.Realized k M σ ν new)
    (len : keys.length = (new.flatMap (·.wireRows)).length)
    (handles : ∀ i h, keys[i]? = some h → DenotesName s h (ν i)) :
    List.Forall₂ (fun h (r : Model.Row) => DenotesName s h r.name)
      keys (new.flatMap (·.wireRows)) := by
  rw [List.forall₂_iff_get]
  refine ⟨len, ?_⟩
  intro i left right
  have wireOrder := realized.2.2.2.2.2.1
  have inside : i < σ.rowCount := by
    rwa [wireOrder, Model.ASection.inst_length] at right
  have rowAt := Model.ASection.inst_getElem? σ ν (Model.depRowOf k σ) i inside
  rw [← wireOrder, List.getElem?_eq_getElem right] at rowAt
  have rowEq := Option.some.inj rowAt
  have handle := handles i _ (List.getElem?_eq_getElem left)
  change DenotesName s (getElem keys i left) (getElem (new.flatMap Model.MEntry.wireRows) i right).name
  rw [rowEq]
  exact handle

private theorem import_close_artifact_tables
    {replayed closed : parse.Input} {replayRows closedRows : U32 → Option env.Decl}
    {rows : parse.artifact.arena.Rows} {wireRows : List Model.Row}
    (prior : RepPacked replayed replayRows) (post : RepPacked closed closedRows)
    (growth : ArenasExtend replayed closed)
    (ordered : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name)
      rows.declarations.val wireRows)
    (declKeys : ∀ h ∈ rows.declarations.val, h.val < arenaLen replayed.env.names)
    (names : ∀ h ∈ rows.names.val, h.val < arenaLen replayed.env.names)
    (levels : LocalUniversesOK replayed.t.u.levels rows) :
    List.Forall₂ (fun h (row : Model.Row) => DenotesName closed h row.name)
      rows.declarations.val wireRows ∧
    (∀ h ∈ rows.declarations.val, h.val < arenaLen closed.env.names) ∧
    (∀ h ∈ rows.names.val, h.val < arenaLen closed.env.names) ∧
    LocalUniversesOK closed.t.u.levels rows := by
  have nameBound := arenaLen_le_of_extends prior.keys.keys.tables.1 post.keys.keys.tables.1 growth.2.2.2.2.1
  refine ⟨ordered.imp (fun _ _ denoted => denoted.mono growth),
    fun h mem => (declKeys h mem).trans_le nameBound,
    fun h mem => (names h mem).trans_le nameBound, levels.1, ?_⟩
  intro i h flag atLevel atFlag
  exact (levels.2 i h flag atLevel atFlag).mono growth.2.2.2.1 prior.terms.phys.levels post.terms.phys.levels

private theorem import_artifact_level_evidence {s : parse.Input} {rows : parse.artifact.arena.Rows}
    (levels : LocalUniversesOK s.t.u.levels rows) :
    (∀ h ∈ rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
    (∀ (i : Nat) (h : U32) (flag : Bool), rows.levels.val[i]? = some h → rows.level_parameters.val[i]? = some flag →
      flag = false → Layered.Terms.LevelClosedA (arenaCell s.t.u.levels) h) := by
  refine ⟨?_, ?_⟩
  · intro h mem
    obtain ⟨i, atLevel⟩ := List.mem_iff_getElem?.mp mem
    have inFlags : i < rows.level_parameters.val.length :=
      levels.1 ▸ (List.getElem?_eq_some_iff.mp atLevel).1
    exact (levels.2 i h _ atLevel (List.getElem?_eq_getElem inFlags)).1
  · intro i h _ atLevel atFlag rfl
    exact (levels.2 i h false atLevel atFlag).2 rfl

private theorem import_replay_no_fixed_copy {opened after : parse.Input}
    {k₀ k : Model.KM} {M : Model.ModuleArg} {rows : U32 → Option env.Decl}
    (prior : RepViews opened k rows) (openInv : OpenImportInv k₀ k M)
    (growth : ArenasExtend opened after)
    (oldRoute : ∀ disp actual nm, DenotesName after disp nm → nm ∈ Model.fixedNames →
      lookupModU32 after.views.copy_of actual = .ok (some disp) →
      lookupModU32 opened.views.copy_of actual = .ok (some disp)) :
    ∀ disp actual nm, lookupModU32 after.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName after disp nm → nm ∈ fixedSupportNames → False := by
  have fixedSubset : ∀ nm ∈ fixedSupportNames, nm ∈ Model.fixedNames := by decide
  intro disp actual nm route distinct named fixed
  have old := oldRoute disp actual nm named (fixedSubset nm fixed) route
  obtain ⟨_, _, _, originalName, _, known, _⟩ := prior.displayRouting.1 actual disp old
  have same := DenotesName.functional (known.mono growth) named
  subst originalName
  obtain ⟨v, copiedName, active, _, owned⟩ := prior.fixedSupportCopyOwner disp actual nm old distinct known fixed
  have current : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by
    rw [openInv.2.2.2.2.2.2.2]
  have viewEq := Option.some.inj (active.symm.trans current)
  rw [viewEq] at owned
  exact openInv.owner_ne copiedName owned

private theorem import_replay_root_eq_candidates {before replayed : parse.Input}
    {k : Model.KM} {oldRows newRows : U32 → Option env.Decl} {installed : List U32}
    (prior : RepViews before k oldRows) (table : EnvRows before.env oldRows)
    (root : replayed.root = before.root) (growth : ArenasExtend before replayed)
    (origins : ∀ h d, newRows h = some d → oldRows h = some d ∨ h ∈ installed)
    (kept : ∀ disp key, DenotesName replayed disp `Eq →
      QuotientCandidate before disp key → QuotientCandidate replayed disp key)
    (fresh : ∀ key ∈ installed, DenotesName replayed key `Eq → QuotientCandidate replayed key key)
    (oldRoute : ∀ disp key, DenotesName replayed disp `Eq →
      lookupModU32 replayed.views.copy_of key = .ok (some disp) →
      lookupModU32 before.views.copy_of key = .ok (some disp)) :
    replayed.root = true → ∀ disp key, DenotesName replayed disp `Eq →
      (newRows key).isSome →
      (key = disp ∨ lookupModU32 replayed.views.copy_of key = .ok (some disp)) →
      QuotientCandidate replayed disp key := by
  intro isRoot disp key named present routed
  have wasRoot := root.symm.trans isRoot
  rcases routed with rfl | viaCopy
  · obtain ⟨d, row⟩ := Option.isSome_iff_exists.mp present
    rcases origins key d row with original | added
    · obtain ⟨r, _, denoted⟩ := prior.effectiveBackward key d original
      have beforeName := (table.names key d original) ▸ denoted.name
      have nameEq := DenotesName.functional (beforeName.mono growth) named
      exact kept key key named (prior.rootEqCandidates wasRoot key key
        (nameEq ▸ beforeName) (by simp [original]) (.inl rfl))
    · exact fresh key added named
  · have route := oldRoute disp key named viaCopy
    obtain ⟨d, original⟩ := Option.isSome_iff_exists.mp (prior.copyOfInstalled key disp route)
    obtain ⟨_, _, _, nm, _, beforeName, _⟩ := prior.displayRouting.1 key disp route
    have nameEq := DenotesName.functional (beforeName.mono growth) named
    exact kept disp key named (prior.rootEqCandidates wasRoot disp key
      (nameEq ▸ beforeName) (by simp [original]) (.inr route))

private theorem transport_import_eq_candidates {replayed closed : parse.Input}
    {beforeRows closedRows : U32 → Option env.Decl}
    (sameRoot : closed.root = replayed.root)
    (arenasBack : ArenasExtend closed replayed)
    (sameDomain : ∀ key, (closedRows key).isSome ↔ (beforeRows key).isSome)
    (copyOf : ∀ key, lookupModU32 closed.views.copy_of key = lookupModU32 replayed.views.copy_of key)
    (copies : ∀ key, lookupCopiesMap closed.views.copies key = lookupCopiesMap replayed.views.copies key)
    (candidate : replayed.root = true → ∀ disp key,
      DenotesName replayed disp `Eq → (beforeRows key).isSome →
      (key = disp ∨ lookupModU32 replayed.views.copy_of key = .ok (some disp)) →
      QuotientCandidate replayed disp key) :
    closed.root = true → ∀ disp key,
      DenotesName closed disp `Eq → (closedRows key).isSome →
      (key = disp ∨ lookupModU32 closed.views.copy_of key = .ok (some disp)) →
      QuotientCandidate closed disp key := by
  intro root disp key named installed routed
  have kept := candidate (sameRoot.symm.trans root) disp key (named.mono arenasBack)
    ((sameDomain key).mp installed) (by rwa [← copyOf])
  change (key = disp ∧ ∀ cs, lookupCopiesMap replayed.views.copies disp ≠ .ok (some cs)) ∨
    (∃ cs, lookupCopiesMap replayed.views.copies disp = .ok (some cs) ∧ key ∈ cs.val) at kept
  change (key = disp ∧ ∀ cs, lookupCopiesMap closed.views.copies disp ≠ .ok (some cs)) ∨
    (∃ cs, lookupCopiesMap closed.views.copies disp = .ok (some cs) ∧ key ∈ cs.val)
  rwa [copies]

open Leap.Refinement.Models (vec_index_val)

private def ReplayCopySource (s : parse.Input) (prior out : parse.views.ModuleViews)
    (keys : List U32) : Prop :=
  ∀ actual display, lookupModU32 out.copy_of actual = .ok (some display) →
    lookupModU32 prior.copy_of actual = .ok (some display) ∨
      actual ∈ keys ∧ actual ≠ display ∧ ∃ actualNm displayNm,
        DenotesName s actual actualNm ∧ DenotesName s display displayNm ∧
        ViewNamePlacement displayNm actualNm ∧ displayNm ≠ .anonymous ∧ displayNm ∉ Model.fixedNames

private theorem ArtifactRegistrationTrace.fixed_frame
    {dir : parse.artifact.decls.Directory} {before after : parse.views.ModuleViews}
    {writes : List (Usize × U32 × U32)} {ord : U32}
    {final : parse.Input} {rows : parse.artifact.arena.Rows}
    (steps : ArtifactRegistrationTrace dir writes before after)
    (active : before.current = some ord)
    (layout : ∀ i key disp, (i, key, disp) ∈ writes → rows.declarations.val[i.val]? = some key)
    (fixed : DirectoryDisplays final dir rows) :
    ReplayCopySource final before after rows.declarations.val ∧
    (∀ disp key nm, DenotesName final disp nm → nm ∈ Model.fixedNames →
      QuotientCandidate { final with views := before } disp key →
      QuotientCandidate { final with views := after } disp key) ∧
    (∀ i key display nm, (i, key, display) ∈ writes →
      DenotesName final key nm → nm ∈ Model.fixedNames →
      QuotientCandidate { final with views := after } key key) := by
  induction steps with
  | nil => exact ⟨fun _ _ h => .inl h, fun _ _ _ _ _ h => h, by simp⟩
  | @cons i key display rest before middle after ev changed displayAt wrote tail ih =>
    have current : middle.current = before.current :=
      congrArg (fun (fields : _ × Option U32 × _ × _) => fields.2.1) (register_view_fields wrote).1
    have readKey := layout i key display List.mem_cons_self
    obtain ⟨displayBound, displayRead⟩ := vec_index_val displayAt
    have readDisplay : dir.display.val[i.val]? = some display :=
      List.getElem?_eq_some_iff.mpr ⟨displayBound, displayRead.symm⟩
    obtain ⟨keyNm, dispNm, namedKey, namedDisplay, placement, nonanon, agree⟩ := fixed i.val key display readKey readDisplay
    obtain ⟨oldRoutes, keepTail, addTail⟩ := ih (current.trans active)
      (fun i k d mem => layout i k d (List.mem_cons_of_mem _ mem))
    obtain ⟨added, kept⟩ := register_fixed_quotient_candidates
      (s := { final with views := before, env := ev }) (out := { final with views := middle })
      active wrote rfl
    refine ⟨?_, ?_, ?_⟩
    · intro actual disp outRoute
      rcases oldRoutes actual disp outRoute with route | written
      · rw [register_copy_lookup active wrote actual] at route
        by_cases copied : actual = key ∧ key ≠ display
        · rw [ite_eq_left copied] at route
          obtain ⟨rfl, different⟩ := copied
          cases Option.some.inj (Result.ok_injective route)
          exact .inr ⟨List.mem_of_getElem? readKey, different, keyNm, dispNm,
            namedKey, namedDisplay, placement, nonanon, fun fixedName => different (agree (.inr fixedName))⟩
        · exact .inl (by rwa [ite_eq_right copied] at route)
      · exact .inr written
    · intro disp h nm named fixedName existing
      apply keepTail disp h nm named fixedName
      apply kept disp h ?_ existing
      intro same
      subst disp
      have nameEq := DenotesName.functional namedDisplay named
      exact agree (.inr (nameEq.symm ▸ fixedName))
    · intro j h disp nm mem named fixedName
      rcases List.mem_cons.mp mem with same | inTail
      · cases same
        have nameEq := DenotesName.functional namedKey named
        have equal := agree (.inl (nameEq.symm ▸ fixedName))
        exact keepTail key key nm named fixedName (by simpa only [← equal] using added)
      · exact addTail j h disp nm inTail named fixedName

private theorem PayloadBlocksRead.registration_directory_indices {cfgAt : Std.Usize → limits.Config}
    {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {rows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {index block : Usize} {input out : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {declarations : List (List env.Decl)}
    (payload : PayloadBlocksRead cfgAt imports needs rows dir index block input reader declarations out tail)
    (bound : index.val + declarations.flatten.length ≤ Usize.max)
    {prior : U32 → Option env.Decl} (beforeRows : EnvRows input.env prior)
    (distinct : (declarations.flatten.map (·.name)).Nodup) :
    ∃ writes, writes.map (fun (_, key, _) => key) = declarations.flatten.map env.Decl.name ∧
      ArtifactRegistrationTrace dir writes input.views out.views ∧
      ∀ (j : Nat) (i : Usize) (key display : U32), writes[j]? = some (i, key, display) →
        i.val = index.val + j := by
  induction payload generalizing prior with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | @cons index block input reader group size ordinal decoded after complete
      next middle rest out tail groupAt sizeAt numbered memberCount read decodedAt publication call following ih =>
    simp only [List.flatten_cons, List.length_append] at bound
    have nextPos := Leap.Refinement.Models.usize_wrapping_add_val index size (by omega)
    have restBound : (index.wrapping_add size).val + rest.flatten.length ≤ Usize.max := by omega
    have parts : (decoded.map (·.name) ++ rest.flatten.map (·.name)).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headDistinct, tailDistinct, _⟩ := List.nodup_append.mp parts
    have fits : index.val + complete.val.length ≤ Usize.max := by rw [decodedAt]; omega
    obtain ⟨headWrites, headKeys, headTrace, headOffsets⟩ :=
      block_publication_registration_trace fits publication fun operands check envEq =>
        (rechecked_registration_rows beforeRows operands check envEq).2.1
    have published := (block_publication_calls publication).2
    have afterRows := (published.rows_frame beforeRows (by simpa only [decodedAt] using headDistinct)).1
    obtain ⟨tailWrites, tailKeys, tailTrace, tailOffsets⟩ := ih restBound afterRows tailDistinct
    have headLength : headWrites.length = decoded.length := by
      have same := congrArg List.length headKeys
      simpa only [List.length_map, decodedAt] using same
    refine ⟨headWrites ++ tailWrites, ?_, headTrace.append tailTrace, ?_⟩
    · simp only [List.map_append, headKeys, decodedAt, tailKeys, List.flatten_cons]
    · intro j i key display atPosition
      by_cases inside : j < headWrites.length
      · rw [List.getElem?_append_left inside] at atPosition
        exact headOffsets j i key display atPosition
      · have tailPosition : headWrites.length ≤ j := Nat.le_of_not_gt inside
        rw [List.getElem?_append_right tailPosition] at atPosition
        have atTail := tailOffsets _ i key display atPosition
        omega

private theorem replay_fixed_registration_frame
    {opened replayed : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    {prior : U32 → Option env.Decl} {ord : U32}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    (table : EnvRows opened.env prior)
    (active : call.afterTerms.views.current = some ord)
    (fixed : DirectoryDisplays replayed call.directory rows) :
    ReplayCopySource replayed call.afterTerms.views replayed.views rows.declarations.val ∧
    (∀ disp key nm, DenotesName replayed disp nm → nm ∈ Model.fixedNames →
      QuotientCandidate call.afterTerms disp key → QuotientCandidate replayed disp key) ∧
    (∀ key ∈ rows.declarations.val, ∀ nm, DenotesName replayed key nm → nm ∈ Model.fixedNames →
      QuotientCandidate replayed key key) := by
  obtain ⟨blocks, payload, order⟩ := call.payload_order
  obtain ⟨prepared, distinct⟩ := call.payload_prefix_fresh
  have count := congrArg List.length order
  simp only [List.length_map] at count
  have bounds : (0#usize : Usize).val + blocks.flatten.length ≤ Usize.max := by
    simpa only [count, show (0#usize : Usize).val = 0 from rfl, Nat.zero_add] using rows.declarations.property
  obtain ⟨writes, keys, trace, offsets⟩ := PayloadBlocksRead.registration_directory_indices payload bounds
    (table.kept prepared.1.1) (by rwa [order])
  have keysAt : writes.map (fun (_, key, _) => key) = rows.declarations.val := keys.trans order
  have layout i key disp (mem : (i, key, disp) ∈ writes) :
      rows.declarations.val[i.val]? = some key := by
    obtain ⟨j, atWrite⟩ := List.mem_iff_getElem?.mp mem
    have jEq : i.val = j := by
      simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_add] using offsets j i key disp atWrite
    rw [jEq, ← keysAt, List.getElem?_map, atWrite, Option.map_some]
  obtain ⟨routes, existing, fresh⟩ := ArtifactRegistrationTrace.fixed_frame (final := replayed) trace active layout fixed
  refine ⟨routes, existing, ?_⟩
  intro key found nm named fixedName
  rw [← keysAt] at found
  obtain ⟨⟨idx, actual, display⟩, mem, rfl⟩ := List.mem_map.mp found
  exact fresh idx actual display nm mem named fixedName

private structure ReplayFixedCandidates (opened replayed : parse.Input) (keys : List U32) : Prop where
  kept : ∀ disp key nm, DenotesName replayed disp nm → nm ∈ Model.fixedNames →
    QuotientCandidate opened disp key → QuotientCandidate replayed disp key
  added : ∀ key ∈ keys, ∀ nm, DenotesName replayed key nm → nm ∈ Model.fixedNames →
    QuotientCandidate replayed key key

private theorem import_replay_fixed_routes_and_eq
    {opened replayed : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    {k₀ k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {after : U32 → Option env.Decl}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    (rep : RepM opened k g ctr) (openInv : OpenImportInv k₀ k M)
    (growth : ArenasExtend opened replayed) (root : replayed.root = opened.root)
    (origins : ∀ key d, after key = some d → g.rows key = some d ∨ key ∈ rows.declarations.val)
    (fixed : DirectoryDisplays replayed call.directory rows) :
    (∀ disp actual nm, lookupModU32 replayed.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName replayed disp nm → nm ∈ fixedSupportNames → False) ∧
    (replayed.root = true → ∀ disp key, DenotesName replayed disp `Eq →
      (after key).isSome →
      (key = disp ∨ lookupModU32 replayed.views.copy_of key = .ok (some disp)) →
      QuotientCandidate replayed disp key) ∧
    ReplayCopySource replayed opened.views replayed.views rows.declarations.val ∧
    ReplayFixedCandidates opened replayed rows.declarations.val := by
  have view : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by
    rw [openInv.2.2.2.2.2.2.2]
  obtain ⟨ordinal, _, openedCurrent, _⟩ := rep.views.viewMatch.2.2.1 _ view
  obtain ⟨prepared, _⟩ := call.payload_prefix_fresh
  have current : call.afterTerms.views.current = some ordinal :=
    (congrArg (fun fields => fields.2.1) prepared.1.views).trans openedCurrent
  have prefixViews := import_replay_prefix_view_frame rep call
  have prefixCopyOf := congrArg (·.copy_of) prefixViews
  have prefixCopies := congrArg (·.copies) prefixViews
  obtain ⟨old, keep, fresh⟩ :=
    replay_fixed_registration_frame call rep.packed.envRows current fixed
  have source : ReplayCopySource replayed opened.views replayed.views rows.declarations.val := by
    intro actual disp route
    simpa only [prefixCopyOf] using old actual disp route
  have oldRoute disp actual nm (named : DenotesName replayed disp nm) (fixedName : nm ∈ Model.fixedNames)
      (route : lookupModU32 replayed.views.copy_of actual = .ok (some disp)) :
      lookupModU32 opened.views.copy_of actual = .ok (some disp) := by
    rcases source actual disp route with read | ⟨_, _, _, _, _, shown, _, _, outside⟩
    · exact read
    · exact (outside ((shown.functional named).symm ▸ fixedName)).elim
  have candidates : ReplayFixedCandidates opened replayed rows.declarations.val := by
    refine ⟨?_, fresh⟩
    intro disp key nm named fixedName prior
    apply keep disp key nm named fixedName
    change
      (key = disp ∧ ∀ cs, lookupCopiesMap call.afterTerms.views.copies disp ≠ .ok (some cs)) ∨
        ∃ cs, lookupCopiesMap call.afterTerms.views.copies disp = .ok (some cs) ∧ key ∈ cs.val
    rw [prefixCopies]
    exact prior
  have eqFixed : `Eq ∈ Model.fixedNames := by decide
  refine ⟨import_replay_no_fixed_copy rep.views openInv growth oldRoute, ?_, source, candidates⟩
  apply import_replay_root_eq_candidates rep.views rep.packed.envRows root growth origins
  · intro disp key named candidate
    exact candidates.kept disp key `Eq named eqFixed candidate
  · intro key member named
    exact candidates.added key member `Eq named eqFixed
  · intro disp key named route
    exact oldRoute disp key `Eq named eqFixed route

private theorem import_close_accepted
    {opened replayed closed : parse.Input}
    {k₀ k : Model.KM} {g₀ g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {σ : Model.ASection} {ν : Nat → Model.Name} {installed : List Model.MEntry}
    {mcp : parse.artifact.ModuleCheckpoint} {smIn smOut : SavedMark}
    {after : U32 → Option env.Decl} {o : Option InputId}
    {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (valid : Model.ValidMask k₀.flushed (Model.closureOf' k₀ (M.imports.map Prod.fst)) M.partialAxioms)
    (shape : g.marks = smIn :: smOut :: g₀.marks.map EnterViewProof.clearMarkDeps)
    (innerToken : smIn.cp = mcp.module)
    (realized : Model.Realized k M σ ν installed)
    (packed : RepPacked replayed after) (partialShape : PartialShape replayed.env)
    (live : EnvOK replayed.t replayed.env synthetic.Context.LIVE after)
    (caches : ModuleCloseCaches replayed { g with rows := after })
    (identity : DeclIdentityOK replayed ({ k with entries := k.entries ++ installed } : Model.KM).toK.entries after)
    (marks : RepMarksM replayed k { g with rows := after } ctr)
    (views : RepViewsCloseInput replayed { k with entries := k.entries ++ installed } M after)
    (healthy : replayed.transaction_failed = false) (empty : replayed.jobs.val = [])
    (blocks : replayed.views.installed_blocks = alloc.vec.Vec.new _)
    {ord : U32} (current : replayed.views.current = some ord)
    (replies : SimpleReplies pureSessionProgram.closures o rs used rs')
    (run : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed mcp.module)
      used rest (.Ok (), closed)) :
    let kClose : Model.KM := { k₀.flushed with
      entries := k₀.flushed.entries ++ installed
      marks := importMark k₀ .modOuter :: k₀.marks }
    let gClose : RepGhost :=
      ⟨unmaskedRows replayed.views.partial_definitions.val after,
        (smOut :: g₀.marks).map EnterViewProof.clearMarkDeps⟩
    RepMPrePublish closed kClose M gClose ctr ∧
    InnerCommitPostExtra replayed closed kClose gClose ∧
    ArenasExtend replayed closed ∧
    (∀ key, lookupCopiesMap closed.views.copies key = lookupCopiesMap replayed.views.copies key) ∧
    (∀ key, (gClose.rows key).isSome ↔ (after key).isSome) := by
  let kReplay : Model.KM := { k with entries := k.entries ++ installed }
  let gReplay : RepGhost := { g with rows := after }
  let inMark := importMark k₀ .modInner
  let outMark := importMark k₀ .modOuter
  let view : Model.View := ⟨M.index, Model.closureOf k₀ M, false⟩
  have openedModel := inv.2.2.2.2.2.2.2
  have openedEntries : k.entries = k₀.flushed.entries := congrArg (·.entries) openedModel
  have entryEq : kReplay.entries = k₀.flushed.entries ++ installed := by
    change k.entries ++ installed = _
    rw [openedEntries]
  have stack : k.marks = inMark :: outMark :: k₀.marks := congrArg (·.marks) openedModel
  have native : kReplay.nativeNameOf M.index = some M.name := by
    change k.nativeNameOf M.index = _
    rw [openedModel]
    exact inv.2.2.2.2.1
  have absent : kReplay.artifactOf M.index = none := by
    change k.artifactOf M.index = _
    rw [openedModel]
    exact inv.2.2.2.2.2.1
  have modelHealthy : kReplay.failed = false := rep.notFailed.2
  have active : kReplay.view = some view ∧ view.module = M.index ∧ view.root = false ∧
      (∀ owner, owner ∈ view.closure ↔ owner ∈ Model.closureOf kReplay M) := by
    refine ⟨congrArg (·.view) openedModel, rfl, rfl, ?_⟩
    intro owner
    unfold view Model.closureOf Model.closureOf'
    change _ ↔ owner ∈ M.index :: Model.closureReach k.artifacts (M.imports.map Prod.fst)
    rw [openedModel]
    rfl
  have inactiveTail : ∀ m ∈ outMark :: k₀.marks, m.view = none := by
    intro mark mem
    rcases List.mem_cons.mp mem with rfl | prior
    · exact inv.2.2.1
    · exact (import_saved_marks_inactive inv.1 inv.2.2.1 mark prior).1
  have savedInactive : smIn.cp.views.current = none := by
    have saved := (rep.marks.markViews 0 smIn inMark (by rw [shape]; rfl) (by rw [stack]; rfl)).1
    have noView : inMark.view = none := inv.2.2.1
    rw [noView] at saved
    cases current : smIn.cp.views.current
    · rfl
    · rw [current] at saved
      cases saved
  have masked : kReplay.masked = Model.maskOf k₀.flushed M.partialAxioms :=
    congrArg (·.masked) openedModel
  have maskedFind := import_close_masked_find (M := M) entryEq masked
  have maskedFlags := import_close_masked_flags inv (show kReplay.masked = k.masked from rfl) valid
  have distinct := import_close_all_rows_nodup inv.1 openedEntries
    (show kReplay.entries = k.entries ++ installed from rfl) realized
  have deferred : deferredIndices kReplay.toK.entries = [] := by
    apply deferredIndices_eq_nil_iff.mpr
    intro e mem
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp mem
    exact (import_close_owned_checked inv.2.2.2.1 entryEq realized).2 entry present
  obtain ⟨closedRep, extra, growth, _, copies, domain⟩ :=
    commit_import_inner_physical (g := gReplay) packed partialShape live caches identity
      (import_replay_marks_append marks) views healthy modelHealthy empty caches.entry.2 deferred
      blocks absent maskedFind maskedFlags distinct native active stack shape inactiveTail savedInactive
      current replies (innerToken.symm ▸ run)
  have closedModel : { kReplay with view := none, masked := [], marks := outMark :: k₀.marks } =
      { k₀.flushed with entries := k₀.flushed.entries ++ installed, marks := outMark :: k₀.marks } := by
    have noView : k₀.view = none := inv.2.2.1
    have noMask : k₀.masked = [] := by
      have viewOK := inv.1.viewOK
      rwa [noView] at viewOK
    dsimp only [kReplay]
    rw [openedModel]
    simp only [Model.KM.flushed, noView, noMask]
  have closedMarks :
      (smOut :: g₀.marks.map EnterViewProof.clearMarkDeps).map EnterViewProof.clearMarkDeps =
        (smOut :: g₀.marks).map EnterViewProof.clearMarkDeps := by
    simp only [List.map_cons, import_clear_mark_deps_twice]
  rw [closedModel, closedMarks] at closedRep extra
  exact ⟨closedRep, extra, growth, copies, domain⟩

private theorem import_pack_matches
    {before output : parse.Input} {arg : parse.artifact.Module} {M : Model.ModuleArg}
    {bytes : Slice U8} {hash : Array U8 32#usize}
    {tag : parse.artifact.manifest.Provenance}
    {iid : InputId} {rs : ReplyState}
    {k kClosed : Model.KM} {gClosed : RepGhost} {ctr : Nat}
    {σ : Model.ASection} {ν : Nat → Model.Name} {installed : List Model.MEntry}
    {replayRows : U32 → Option env.Decl}
    (run : ImportSuccessRun before output arg bytes hash tag iid rs)
    (moduleArg : DenotesModuleArg before arg M)
    (rep : RepMPrePublish run.closed kClosed M gClosed ctr)
    (prior : RepPacked run.replayed replayRows)
    (growth : ArenasExtend run.replayed run.closed)
    (direct : run.imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst)
    (moduleEntries : kClosed.entries.filter (·.owner == some M.index) = installed)
    (realized : Model.Realized k M σ ν installed)
    (length : run.rows.declarations.val.length = (installed.flatMap (·.wireRows)).length)
    (handles : ∀ i h, run.rows.declarations.val[i]? = some h → DenotesName run.replayed h (ν i))
    (declKeys : ∀ h ∈ run.rows.declarations.val, h.val < arenaLen run.replayed.env.names)
    (names : ∀ h ∈ run.rows.names.val, h.val < arenaLen run.replayed.env.names)
    (levels : LocalUniversesOK run.replayed.t.u.levels run.rows) :
    InstalledArtifactMatches run.closed
      { «name» := run.ownedName, hash, toolchain := arg.toolchain,
        provenance := tag, direct := run.imports.direct, rows := run.packed }
      ⟨M.name, MultiProcess.digestOfArray hash, M.toolchain, MultiProcess.provenanceOfRaw tag, M.imports.map Prod.fst,
        Model.rowNamesOf installed⟩ := by
  have ordered := import_artifact_wire_handles realized length handles
  obtain ⟨wireOrder, declBounds, nameBounds, closedLevels⟩ :=
    import_close_artifact_tables prior rep.packed growth ordered declKeys names levels
  obtain ⟨levelBounds, levelClosed⟩ := import_artifact_level_evidence (s := run.closed) closedLevels
  have packed := Leap.Host.Transfer.parse.artifact.InstalledRows.from_owned_src
    run.packLegal (BodyRun.truncate run.pack)
  have checked := installedRows_from_owned_matches (rawProv := tag) (direct := run.imports.direct) (rawHash := hash)
    rep moduleArg.nameEq moduleArg.toolchainEq run.ownName direct packed
    (by rwa [moduleEntries]) declBounds nameBounds levelBounds levelClosed
  simpa only [moduleEntries] using checked

private theorem import_publish_closed
    {before output : parse.Input} {arg : parse.artifact.Module} {M : Model.ModuleArg}
    {bytes : Slice U8} {hash : Array U8 32#usize}
    {tag : parse.artifact.manifest.Provenance}
    {iid : InputId} {rs : ReplyState}
    {kClosed : Model.KM} {gClosed : RepGhost} {ctr : Nat}
    {installed : List Model.MEntry} {publication : Model.Mark} {tail : List Model.Mark}
    {saved : SavedMark} {savedTail : List SavedMark}
    (run : ImportSuccessRun before output arg bytes hash tag iid rs)
    (moduleArg : DenotesModuleArg before arg M)
    (rep : RepMPrePublish run.closed kClosed M gClosed ctr)
    (extra : InnerCommitPostExtra run.replayed run.closed kClosed gClosed)
    (complete : Model.ArtifactsClosed kClosed.artifacts)
    (checked : ∀ entry ∈ kClosed.entries, entry.checked = true)
    (modelMarks : kClosed.marks = publication :: tail) (clearMask : kClosed.masked = [])
    (savedMarks : gClosed.marks = (saved :: savedTail).map EnterViewProof.clearMarkDeps)
    (savedToken : saved.cp = run.checkpoint.publication)
    (artifact : InstalledArtifactMatches run.closed
      { «name» := run.ownedName, hash, toolchain := arg.toolchain,
        provenance := tag, direct := run.imports.direct, rows := run.packed }
      ⟨M.name, MultiProcess.digestOfArray hash, M.toolchain, MultiProcess.provenanceOfRaw tag, M.imports.map Prod.fst,
        Model.rowNamesOf installed⟩)
    (relocation : ∀ entry ∈ kClosed.entries, entry.owner = some M.index →
      ∀ row ∈ entry.rows, ∀ fixed ∈ Model.fixedNames, ¬ Model.IsCopyOf fixed row.name)
    (fixedRoutes : ∀ disp actual nm, lookupModU32 run.replayed.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName run.replayed disp nm → nm ∈ fixedSupportNames → False)
    (ownedFamilies : ∀ fam eqName, (∃ row ∈ Model.logical kClosed.toK.entries,
      row.name = fam ∧ row.kind = .quotient .type fam eqName) → kClosed.ownerOf fam ≠ none)
    (eqCandidates : run.closed.root = true → ∀ disp key,
      DenotesName run.closed disp `Eq → (gClosed.rows key).isSome →
      (key = disp ∨ lookupModU32 run.closed.views.copy_of key = .ok (some disp)) →
      QuotientCandidate run.closed disp key) :
    let published : Model.Installed :=
      ⟨M.name, MultiProcess.digestOfArray hash, M.toolchain, MultiProcess.provenanceOfRaw tag, M.imports.map Prod.fst,
        Model.rowNamesOf installed⟩
    let finalModel : Model.KM := { kClosed with
      marks := tail
      artifacts := (M.index, kClosed.entries.length, published) :: kClosed.artifacts }
    ArenasExtend run.closed output ∧
      RepM output finalModel ⟨gClosed.rows, savedTail.map EnterViewProof.clearMarkDeps⟩ ctr := by
  let packed : parse.artifact.Installed :=
    ⟨run.ownedName, hash, arg.toolchain, tag, run.imports.direct, run.packed⟩
  have inserted : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord run.closed.views.artifacts arg.index
      (alloc.sync.Arc.new packed) = .ok run.registry :=
    Leap.Host.Accessors.mapInsert_U32_Arc_Installed_EqU32_CloneU32_PairU32ArcInstalled run.insertLegal run.insert.truncate
  have closedFixed disp actual nm
      (route : lookupModU32 run.closed.views.copy_of actual = .ok (some disp))
      (distinct : actual ≠ disp) (named : DenotesName run.closed disp nm)
      (fixed : nm ∈ fixedSupportNames) : False :=
    fixedRoutes disp actual nm (extra.copyOfAgree actual ▸ route) distinct (named.mono extra.arenasBack) fixed
  exact (commit_outer_publication_sim (artEntryLen := kClosed.entries.length)
    rep extra complete checked moduleArg.indexEq modelMarks clearMask savedMarks savedToken
    rfl rfl rfl inserted artifact relocation closedFixed
    (fun _ _ _ family absent => (ownedFamilies _ _ family absent).elim) eqCandidates
    run.publishLegal run.publish).2

private theorem import_manifest_at_payload
    {s : parse.Input} {arg : parse.artifact.Module} {M : Model.ModuleArg}
    {k : Model.KM} {imports : parse.artifact.ResolvedImports} {bytes : Slice U8}
    {start payload : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    (model : DenotesModuleArg s arg M)
    (resolved : List.Forall₂
      (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
        ∃ installed, k.artifactOf imp.1 = some installed ∧
          strToUTF8? art.«name» = some installed.name ∧
          MultiProcess.digestOfArray art.hash = installed.hash ∧ installed.hash = imp.2 ∧
          MultiProcess.digestOfArray art.toolchain = installed.toolchain ∧ installed.toolchain = M.toolchain)
      imports.modules.val M.imports)
    (reader : parse.artifact.wire.Reader.new bytes = .ok start)
    (manifest : parse.artifact.manifest.read start arg imports.modules.deref = .ok (.Ok tag, payload)) :
    ∃ header : ModuleWire.Manifest,
      ModuleWire.readManifestPrefix (MultiProcess.bytesOfU8List bytes.val) =
        some (header, MultiProcess.bytesOfU8List payload.remaining.val) ∧
      header.name = M.name ∧ header.toolchain = M.toolchain ∧
      MultiProcess.provenanceOfRaw tag = Model.decodeProvenance header.tag ∧
      List.Forall₂
        (fun (imp : Model.ModIdx × Model.Digest) (pair : String × Model.Digest) =>
          ∃ installed, k.artifactOf imp.1 = some installed ∧
            installed.name = pair.1 ∧ installed.hash = pair.2 ∧ installed.hash = imp.2 ∧
            installed.toolchain = M.toolchain)
        M.imports header.direct := by
  obtain ⟨header, parsed, storedName, storedToolchain, storedTag, _, direct⟩ := read_manifest_fields manifest
  have startEq : start = { remaining := bytes } := (Result.ok_injective reader).symm
  have modelName := Option.some.inj (storedName.symm.trans model.nameEq)
  have modelToolchain : header.toolchain = M.toolchain := by
    refine (Vector.toArray_inj.mp ?_).trans model.toolchainEq
    exact storedToolchain
  have modelTag : MultiProcess.provenanceOfRaw tag = Model.decodeProvenance header.tag := by
    rw [storedTag]
    cases tag <;> rfl
  refine ⟨header, ?_, modelName, modelToolchain, modelTag, ?_⟩
  · rw [startEq] at parsed
    exact parsed
  · have readable : List.Forall₂
        (fun (art : parse.artifact.Installed) (pair : String × Model.Digest) =>
          strToUTF8? art.«name» = some pair.1 ∧ MultiProcess.digestOfArray art.hash = pair.2)
        imports.modules.val header.direct := by
      simp only [alloc.vec.Vec.deref, Slice.from_val] at direct
      exact direct.imp fun art pair ⟨nm, hash⟩ =>
        ⟨by simpa only [alloc.sync.Arc.as_ref] using nm, by
          apply Vector.toArray_inj.mp
          simpa only [MultiProcess.digestOfArray, alloc.sync.Arc.as_ref] using hash.symm⟩
    obtain ⟨resolvedLen, modelAt⟩ := List.forall₂_iff_get.mp resolved.flip
    obtain ⟨directLen, rawAt⟩ := List.forall₂_iff_get.mp readable
    apply List.forall₂_iff_get.mpr
    refine ⟨resolvedLen.trans directLen, ?_⟩
    intro i atImport atDirect
    have atRaw : i < imports.modules.val.length := resolvedLen ▸ atImport
    obtain ⟨installed, found, nm, hash, digest, _, tool⟩ := modelAt i atImport atRaw
    obtain ⟨rawName, rawHash⟩ := rawAt i atRaw atDirect
    exact ⟨installed, found, Option.some.inj (nm.symm.trans rawName),
      hash.symm.trans rawHash, digest, tool⟩

private def ReadsSuffix {α : Type} (f : ModuleWire.Field α) : Prop :=
  ∀ input value rest, f input = some (value, rest) → rest <:+ input

private theorem suffix_pure {α : Type} (a : α) : ReadsSuffix (pure a : ModuleWire.Field α) := by
  intro input value rest read
  cases Option.some.inj read
  exact ⟨[], rfl⟩

private theorem suffix_bind {α β : Type} {f : ModuleWire.Field α} {g : α → ModuleWire.Field β}
    (first : ReadsSuffix f) (next : ∀ a, ReadsSuffix (g a)) :
    ReadsSuffix (f >>= g) := by
  intro input value rest read
  change ((f input).bind fun pair => g pair.1 pair.2) = some (value, rest) at read
  obtain ⟨⟨a, mid⟩, head, tail⟩ := Option.bind_eq_some_iff.mp read
  exact (next a mid value rest tail).trans (first input a mid head)

private theorem suffix_guard (P : Prop) [Decidable P] :
    ReadsSuffix (guard P : ModuleWire.Field Unit) := by
  by_cases allowed : P
  · simpa only [guard, allowed, ite_true] using suffix_pure ()
  · intro input value rest read
    simp [guard, allowed] at read
    cases read

private theorem suffix_takeBytes (n : Nat) : ReadsSuffix (takeBytes n) := by
  intro input value rest read
  unfold takeBytes at read
  split at read
  · cases Option.some.inj read
    exact ⟨input.take n, List.take_append_drop n input⟩
  · cases read

private theorem suffix_readU32 : ReadsSuffix readU32 := by
  intro input value rest read
  unfold readU32 at read
  obtain ⟨⟨bytes, tail⟩, first, final⟩ := Option.bind_eq_some_iff.mp read
  have kept := suffix_takeBytes 4 input bytes tail first
  cases Option.some.inj final
  exact kept

private theorem suffix_readCount (minWidth : Nat) : ReadsSuffix (readCount minWidth) := by
  intro input value rest read
  unfold readCount at read
  obtain ⟨⟨n, tail⟩, first, final⟩ := Option.bind_eq_some_iff.mp read
  simp only [guard] at final
  split at final
  · have kept := suffix_readU32 input n tail first
    cases Option.some.inj final
    exact kept
  · cases final

private theorem suffix_readText : ReadsSuffix readText := by
  unfold readText
  apply suffix_bind (suffix_readCount 1)
  intro n
  apply suffix_bind (suffix_takeBytes n)
  intro bytes
  split
  · exact suffix_pure _
  · intro _ _ _ absent
    cases absent

private theorem suffix_readByte : ReadsSuffix readByte := by
  intro input value rest read
  cases input with
  | nil => cases read
  | cons first tail =>
    have kept : tail <:+ first :: tail := ⟨[first], rfl⟩
    cases Option.some.inj read
    exact kept

private theorem suffix_readDigest : ReadsSuffix readDigest := by
  intro input value rest read
  unfold readDigest at read
  split at read
  · cases Option.some.inj read
    exact ⟨input.take 32, List.take_append_drop 32 input⟩
  · cases read

private theorem suffix_readMany {α : Type} {f : ModuleWire.Field α} (keeps : ReadsSuffix f) :
    ∀ n, ReadsSuffix (readMany n f) := by
  intro n
  induction n with
  | zero => exact suffix_pure _
  | succ n ih =>
    unfold readMany
    apply suffix_bind keeps
    intro x
    exact suffix_bind ih (fun xs => suffix_pure (x :: xs))

private theorem suffix_readVec {α : Type} {f : ModuleWire.Field α} (keeps : ReadsSuffix f) (width : Nat) :
    ReadsSuffix (readVec width f) :=
  suffix_bind (suffix_readCount width) (suffix_readMany keeps)

private theorem suffix_provenance : ReadsSuffix readProvenance := by
  unfold readProvenance
  apply suffix_bind suffix_readByte
  intro k
  split <;> first | exact suffix_pure _ | (intro _ _ _ absent; cases absent)

private theorem suffix_dependency : ReadsSuffix readDependency := by
  unfold readDependency
  apply suffix_bind suffix_readText
  intro text
  exact suffix_bind suffix_readDigest (fun digest => suffix_pure (text, digest))

private theorem manifest_prefix_suffix : ReadsSuffix readManifestPrefix := by
  unfold readManifestPrefix
  apply suffix_bind (suffix_takeBytes 19)
  intro magic
  apply suffix_bind (suffix_guard _)
  intro _
  apply suffix_bind suffix_readU32
  intro version
  apply suffix_bind (suffix_guard (version = 2))
  intro _
  apply suffix_bind suffix_readDigest
  intro toolchain
  apply suffix_bind suffix_provenance
  intro tag
  apply suffix_bind suffix_readText
  intro displayed
  apply suffix_bind (suffix_readVec suffix_dependency 36)
  intro direct
  exact suffix_pure _

private theorem replay_manifest_input {k₀ k : Model.KM} {M : Model.ModuleArg}
    {σ : Model.ASection} {hd : ModuleWire.Manifest} {bytes payload : List UInt8}
    {prov : parse.artifact.manifest.Provenance}
    (opened : OpenImportInv k₀ k M)
    (encoding : Model.Encodes σ bytes)
    (parsed : ModuleWire.readManifestPrefix bytes = some (hd, payload))
    (nameEq : hd.name = M.name) (toolchain : hd.toolchain = M.toolchain)
    (tag : MultiProcess.provenanceOfRaw prov = Model.decodeProvenance hd.tag)
    (direct : List.Forall₂
      (fun imp pair => ∃ art, k₀.artifactOf imp.1 = some art ∧
        art.name = pair.1 ∧ art.hash = pair.2 ∧ art.hash = imp.2 ∧ art.toolchain = M.toolchain)
      M.imports hd.direct) :
    ∃ wirePrefix, bytes = wirePrefix ++ payload ∧ MultiProcess.provenanceOfRaw prov = σ.provenance ∧
      ∃ hd,
        ModuleWire.readManifestPrefix (wirePrefix ++ payload) = some (hd, payload) ∧
        hd.name = M.name ∧ hd.toolchain = M.toolchain ∧
        List.Forall₂
          (fun imp pair => ∃ art, k.artifactOf imp.1 = some art ∧
            art.name = pair.1 ∧ art.hash = pair.2 ∧ art.hash = imp.2 ∧ art.toolchain = M.toolchain)
          M.imports hd.direct := by
  obtain ⟨wirePrefix, bytesEq⟩ := manifest_prefix_suffix _ _ _ parsed
  have provenance : σ.provenance = Model.decodeProvenance hd.tag := by
    obtain ⟨records, read, decoded⟩ := Option.bind_eq_some_iff.mp encoding
    have sameTag : records.manifest.tag = hd.tag := by
      unfold ModuleWire.decodeSection at read
      simp only [Bind.bind, parsed, Option.bind_some] at read
      iterate 6 obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_, _, remains⟩ := Option.bind_eq_some_iff.mp read
      have same := Option.some.inj remains
      cases same
      rfl
    unfold Model.decodeASection at decoded
    iterate 4 obtain ⟨_, _, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj decoded
    rw [sameTag]
  refine ⟨wirePrefix, bytesEq.symm, tag.trans provenance.symm, hd, bytesEq.symm ▸ parsed, nameEq, toolchain, ?_⟩
  rw [opened.2.2.2.2.2.2.2]
  exact direct

end

section
open Layered.Check.ModuleCodec

private theorem import_replay_effective_rows
    {opened replayed : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {σ : Model.ASection} {ν : Nat → Model.Name} {installed : List Model.MEntry}
    {keys : List U32} {after : U32 → Option env.Decl}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (growth : ArenasExtend opened replayed)
    (realized : Model.Realized k M σ ν installed)
    (coverage : List.Forall₂ (fun h (row : Model.Row) =>
      DenotesName replayed h row.name ∧ ∃ d, after h = some d ∧ DenotesRow replayed d row)
      keys (installed.flatMap (·.wireRows)))
    (kept : ∀ h d, g.rows h = some d → after h = some d)
    (origins : ∀ h d, after h = some d → g.rows h = some d ∨ h ∈ keys) :
    let effective := ({ k with entries := k.entries ++ installed } : Model.KM).effectiveRows
    effective = k.effectiveRows ++ installed.flatMap (·.rows) ∧
    (∀ row ∈ effective, ∃ h d, after h = some d ∧ DenotesRow replayed d row) ∧
    (∀ h d, after h = some d → ∃ row ∈ effective, DenotesRow replayed d row) := by
  dsimp only
  have openedModel := inv.2.2.2.2.2.2.2
  have priorEntries : k.toK.entries = k₀.flushed.toK.entries := by
    rw [openedModel]
    rfl
  have priorMasked : k.masked = Model.maskOf k₀.flushed M.partialAxioms :=
    congrArg (fun state : Model.KM => state.masked) openedModel
  have appended : ({ k with entries := k.entries ++ installed } : Model.KM).effectiveRows =
      k.effectiveRows ++ installed.flatMap (·.rows) := by
    have unchanged : ∀ row ∈ installed.flatMap (·.rows), Model.maskRow k.masked row = row := by
      intro row inNew
      have wire := (Model.flatMap_wireRows_perm installed).mem_iff.mpr inNew
      have named : row.name ∈ (installed.flatMap (·.wireRows)).map (·.name) :=
        List.mem_map.mpr ⟨row, wire, rfl⟩
      rw [realized.2.2.2.2.2.1, Model.ASection.inst_map_name] at named
      obtain ⟨i, _, nameAt⟩ := List.mem_map.mp named
      have fresh := realized.2.2.1 i.val i.isLt
      rw [nameAt] at fresh
      unfold Model.maskRow
      split
      · rename_i masked
        obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp masked
        rw [priorMasked] at hm
        obtain ⟨p, _, found, mName⟩ := Model.maskOf_mem hm
        have hmem : m.original ∈ Model.allRows k₀.flushed.toK.entries :=
          List.mem_of_find?_eq_some found
        have hname : m.original.name = p.2 := beq_iff_eq.mp (List.find?_some (p := fun r : Model.Row => r.name == p.2) found)
        have hitName : m.actualName = row.name := beq_iff_eq.mp hit
        exfalso
        apply fresh.2.1
        rw [priorEntries]
        exact List.mem_map.mpr ⟨m.original, hmem, hname.trans (mName.symm.trans hitName)⟩
      · rfl
    simp only [Model.KM.effectiveRows, Model.allRows_toK, List.flatMap_append, List.map_append]
    congr 1
    exact (List.map_congr_left unchanged).trans (List.map_id _)
  rw [appended]
  refine ⟨rfl, ?_, ?_⟩
  · intro row member
    rcases List.mem_append.mp member with prior | new
    · obtain ⟨h, d, read, denotes⟩ := rep.views.effectiveForward row prior
      exact ⟨h, d, kept h d read, denotes.mono growth⟩
    · obtain ⟨i, atRow⟩ := List.mem_iff_getElem?.mp ((Model.flatMap_wireRows_perm installed).mem_iff.mpr new)
      obtain ⟨right, equal⟩ := List.getElem?_eq_some_iff.mp atRow
      obtain ⟨length, pair⟩ := List.forall₂_iff_get.mp coverage
      have left : i < keys.length := length ▸ right
      obtain ⟨_, d, read, corresponds⟩ := pair i left right
      exact ⟨keys[i], d, read, equal ▸ corresponds⟩
  · intro h d read
    rcases origins h d read with prior | new
    · obtain ⟨row, member, denotes⟩ := rep.views.effectiveBackward h d prior
      exact ⟨row, List.mem_append_left _ member, denotes.mono growth⟩
    · obtain ⟨i, atKey⟩ := List.mem_iff_getElem?.mp new
      obtain ⟨left, equal⟩ := List.getElem?_eq_some_iff.mp atKey
      obtain ⟨length, pair⟩ := List.forall₂_iff_get.mp coverage
      have right : i < (installed.flatMap (·.wireRows)).length := length ▸ left
      obtain ⟨_, d', found, denotes⟩ := pair i left right
      have lookup : after (keys.get ⟨i, left⟩) = some d := by
        change after keys[i] = some d
        rwa [equal]
      have rowEq : d' = d := Option.some.inj (found.symm.trans lookup)
      exact ⟨(installed.flatMap (·.wireRows))[i], List.mem_append_right _
        ((Model.flatMap_wireRows_perm installed).mem_iff.mp (List.getElem_mem _)), rowEq ▸ denotes⟩

private theorem import_replay_fixed_views
    {opened replayed : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {installed : List Model.MEntry} {keys : List U32}
    {after : U32 → Option env.Decl} (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (growth : ArenasExtend opened replayed)
    (coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name ∧
      ∃ d, after h = some d ∧ DenotesRow replayed d row)
      keys (installed.flatMap (·.wireRows)))
    (origins : ∀ h d, after h = some d → g.rows h = some d ∨ h ∈ keys)
    (noCopy : ∀ e ∈ installed, ∀ r ∈ e.rows, ∀ fixed ∈ Model.fixedNames, ¬ Model.IsCopyOf fixed r.name) :
    let k' : Model.KM := { k with entries := k.entries ++ installed }
    Model.FixedNamesUnrelocated k' ∧ WriterFixedCopyDisplay replayed k' M.index after := by
  let k' : Model.KM := { k with entries := k.entries ++ installed }
  refine ⟨?_, ?_⟩
  · intro entry member owner owned published
    rcases List.mem_append.mp member with old | new
    · exact rep.views.fixedUnrelocated entry old owner owned published
    · exact noCopy entry new
  · intro h d nm read denotes owner fixed mem copy
    rcases origins h d read with old | new
    · obtain ⟨row, member, meaning⟩ := rep.views.effectiveBackward h d old
      have named : DenotesName replayed h row.name :=
        (rep.packed.envRows.names h d old) ▸ meaning.name.mono growth
      have same := DenotesName.functional denotes named
      obtain ⟨unmasked, oldRow, atRow⟩ := List.mem_map.mp member
      have keepsName : (Model.maskRow k.masked unmasked).name = unmasked.name := by
        unfold Model.maskRow
        split <;> rfl
      have inOld : nm ∈ (Model.allRows k.toK.entries).map Model.Row.name :=
        List.mem_map.mpr ⟨unmasked, oldRow, keepsName.symm.trans ((congrArg Model.Row.name atRow).trans same.symm)⟩
      rw [Model.KM.ownerOf_append_of_mem (new := installed) rfl inOld] at owner
      exact (inv.owner_ne nm owner).elim
    · obtain ⟨row, member, named, _⟩ := List.Forall₂.mem_left coverage new
      obtain ⟨e, inEntries, atRow⟩ :=
        List.mem_flatMap.mp ((Model.flatMap_wireRows_perm installed).mem_iff.mp member)
      exact (noCopy e inEntries row atRow fixed mem ((DenotesName.functional denotes named) ▸ copy)).elim

private theorem import_replay_mask_rows
    {opened replayed : parse.Input}
    {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat} {M : Model.ModuleArg}
    {installed : List Model.MEntry} {after : U32 → Option env.Decl}
    (maskSame : replayed.views.partial_definitions = opened.views.partial_definitions)
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (growth : ArenasExtend opened replayed) (keep : ∀ h d, g.rows h = some d → after h = some d) :
    let k' : Model.KM := { k with entries := k.entries ++ installed }
    List.Forall₂ (fun (raw : env.Decl) (m : Model.MaskedDef) =>
      DenotesRow replayed raw m.original ∧
      ∃ d', after raw.name = some d' ∧ DenotesName replayed raw.name m.actualName ∧
        d'.kind = .Axiom ∧ d'.unsafe_ = true ∧ raw.ty = d'.ty)
      replayed.views.partial_definitions.val k'.masked ∧
    (replayed.views.partial_definitions.val.map env.Decl.name).Nodup ∧
    (∀ m ∈ k'.masked, k'.ownerOf m.actualName ≠ some M.index) := by
  let k' : Model.KM := { k with entries := k.entries ++ installed }
  have modelMask : k.masked = Model.maskOf k₀.flushed M.partialAxioms :=
    congrArg (·.masked) inv.2.2.2.2.2.2.2
  have view : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by
    rw [inv.2.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [maskSame]
    exact rep.views.maskedExact.imp (fun _ _ ⟨denotes, d, read, named, kind, unsafeFlag, ty⟩ =>
      ⟨denotes.mono growth, d, keep _ d read, named.mono growth, kind, unsafeFlag, ty⟩)
  · rw [maskSame]
    exact rep.views.maskedNodup
  · intro m member
    have old : m.actualName ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
      change m ∈ k.masked at member
      rw [modelMask] at member
      obtain ⟨p, _, found, named⟩ := Model.maskOf_mem member
      have actual := beq_iff_eq.mp (List.find?_some (p := fun r : Model.Row => r.name == p.2) found)
      have entries : k.toK.entries = k₀.flushed.toK.entries := by
        rw [inv.2.2.2.2.2.2.2]
        rfl
      rw [entries]
      exact List.mem_map.mpr ⟨m.original, List.mem_of_find?_eq_some found, actual.trans named.symm⟩
    rw [Model.KM.ownerOf_append_of_mem (new := installed) rfl old]
    exact rep.views.maskOwners _ view m member

private theorem import_replay_registration_rows
    {replayed : parse.Input} {keys : List U32} {decoded : List env.Decl}
    {prior after : U32 → Option env.Decl} {installed : List Model.MEntry}
    (afterRows : EnvRows replayed.env after)
    (inserted : EnvRows replayed.env (installedByKey decoded prior))
    (keyOrder : decoded.map env.Decl.name = keys)
    (distinct : keys.Nodup) (vacant : ∀ h ∈ keys, prior h = none)
    (coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name ∧
      ∃ d, after h = some d ∧ DenotesRow replayed d row)
      keys (installed.flatMap Model.MEntry.wireRows)) :
    List.Forall₂ (DenotesRow replayed) decoded (installed.flatMap Model.MEntry.wireRows) ∧
      (∀ h d, after h = some d ↔ prior h = some d ∨ (d ∈ decoded ∧ d.name = h)) := by
  have byKey h : after h = installedByKey decoded prior h :=
    Result.ok_injective ((afterRows.map h).symm.trans (inserted.map h))
  have distinct : (decoded.map env.Decl.name).Nodup := keyOrder.symm ▸ distinct
  have vacantKeys h (mem : h ∈ decoded.map env.Decl.name) : prior h = none :=
    vacant h (keyOrder ▸ mem)
  refine ⟨?_, ?_⟩
  · have covered := keyOrder.symm ▸ coverage
    obtain ⟨length, paired⟩ := List.forall₂_iff_get.mp covered
    refine List.forall₂_iff_get.mpr ⟨by simpa only [List.length_map] using length, ?_⟩
    intro i left right
    have mapped : i < (decoded.map env.Decl.name).length := by simpa only [List.length_map] using left
    obtain ⟨_, d, read, denotes⟩ := paired i mapped right
    have installedAt : after decoded[i].name = some decoded[i] := by
      rw [byKey]
      exact installedByKey_member distinct (List.getElem_mem left)
    have readAt : after decoded[i].name = some d := by
      simpa only [List.get_eq_getElem, List.getElem_map] using read
    have same : d = decoded.get ⟨i, left⟩ := Option.some.inj (readAt.symm.trans installedAt)
    exact same ▸ denotes
  · intro h d
    constructor
    · intro read
      rw [byKey h, installedByKey] at read
      cases selected : decoded.find? (fun row => row.name == h) with
      | none => exact .inl (by simpa only [selected, Option.orElse_none] using read)
      | some found =>
        have same : found = d := Option.some.inj (by simpa only [selected, Option.orElse_some] using read)
        subst found
        exact .inr ⟨List.mem_of_find?_eq_some selected, beq_iff_eq.mp (List.find?_some (p := fun row : env.Decl => row.name == h) selected)⟩
    · rintro (old | ⟨mem, rfl⟩)
      · have absent : decoded.find? (fun row => row.name == h) = none := by
          apply List.find?_eq_none.mpr
          intro row present found
          have named : row.name = h := beq_iff_eq.mp found
          have empty := vacantKeys h (named ▸ List.mem_map_of_mem present)
          rw [old] at empty
          cases empty
        rw [byKey h, installedByKey, absent, Option.orElse_none]
        exact old
      · rw [byKey]
        exact installedByKey_member distinct mem

private theorem replay_quotient_kind {s t : parse.Input} {raw : env.Decl} {row other : Model.Row}
    {q : Model.QuotKind} {fam eq : Model.Name}
    (meaning : DenotesRow s raw row) (otherMeaning : DenotesRow t raw other)
    (kind : row.kind = .quotient q fam eq) : ∃ f e, other.kind = .quotient q f e := by
  have first := meaning.kind
  have second := otherMeaning.kind
  rw [kind] at first
  cases physical : raw.kind <;> simp [physical, DenotesKind] at first
  cases shape : other.kind <;> simp [physical, shape, DenotesKind, first] at second
  cases second
  exact ⟨_, _, rfl⟩

private theorem import_replay_close_views
    {opened replayed : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat} {M : Model.ModuleArg}
    {σ : Model.ASection} {ν : Nat → Model.Name} {installed : List Model.MEntry}
    {after : U32 → Option env.Decl}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (growth : ArenasExtend opened replayed) (packed : RepPacked replayed after)
    (realized : Model.Realized k M σ ν installed)
    (coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name ∧
      ∃ d, after h = some d ∧ DenotesRow replayed d row)
      rows.declarations.val (installed.flatMap (·.wireRows)))
    (copySource : ReplayCopySource replayed opened.views replayed.views rows.declarations.val)
    (candidates : ReplayFixedCandidates opened replayed rows.declarations.val)
    (quotientNames : ∀ r ∈ installed.flatMap (·.wireRows), ∀ q fam eq,
      r.kind = .quotient q fam eq → r.name = Model.quotName q)
    (rootKept : replayed.root = opened.root)
    (kept : ∀ h d, g.rows h = some d → after h = some d)
    (origins : ∀ h d, after h = some d → g.rows h = some d ∨ h ∈ rows.declarations.val)
    (noCopy : ∀ e ∈ installed, ∀ r ∈ e.rows, ∀ fixed ∈ Model.fixedNames, ¬ Model.IsCopyOf fixed r.name) :
    RepViewsCloseInput replayed { k with entries := k.entries ++ installed } M after ∧
    (∀ key id, parse.views.Input.declaration_identity opened key = .ok (some id) →
      parse.views.Input.declaration_identity replayed key = .ok (some id)) ∧
    (∀ key, Declared opened key → Declared replayed key) ∧
    (∀ nm, Spelled opened.env nm → Spelled replayed.env nm) := by
  let k' : Model.KM := { k with entries := k.entries ++ installed }
  obtain ⟨effective, forward, backward⟩ :=
    import_replay_effective_rows inv rep growth realized coverage kept origins
  obtain ⟨fixed, display⟩ := import_replay_fixed_views inv rep growth coverage origins noCopy
  obtain ⟨_, trace, keyOrder, inserted, shared, registered, _, countGrowth⟩ :=
    call.registration_frame rep.packed.envRows
  obtain ⟨prepared, distinct⟩ := call.payload_prefix_fresh
  have vacant h (mem : h ∈ rows.declarations.val) : g.rows h = none :=
    Result.ok_injective ((rep.packed.envRows.map h).symm.trans (prepared.2 h mem))
  obtain ⟨ordered, lookup⟩ :=
    import_replay_registration_rows packed.envRows inserted keyOrder distinct vacant coverage
  have priorEntries : k.toK.entries = k₀.flushed.toK.entries := by
    rw [inv.2.2.2.2.2.2.2]
    rfl
  have beforeDistinct : ((Model.allRows k.toK.entries).map Model.Row.name).Nodup := by
    rw [priorEntries]
    exact Model.KM.allRows_names_nodup (Model.KM.inv_flushed inv.1 inv.2.2.2.2.2.2.1)
  have oldBound := arenaLen_le_of_extends rep.packed.keys.keys.tables.1 packed.keys.keys.tables.1 growth.2.2.2.2.1
  have keyBound h (mem : h ∈ rows.declarations.val) : h.val < arenaLen replayed.env.names := by
    obtain ⟨_, _, _, raw, read, _⟩ := List.Forall₂.mem_left coverage mem
    exact (packed.envRows.names h raw read) ▸ (packed.envNames h raw read).1
  have room := effectiveRows_room_at_fresh_keys rep beforeDistinct distinct vacant oldBound
    packed.bounded.names keyBound
  obtain ⟨nd, _, ndRead, _, ndSize, _⟩ := rep.views.declarationCounts
  obtain ⟨newCount, newRead, newSize⟩ := countGrowth nd ndRead (ndSize.symm ▸ room)
  have wireLength : rows.declarations.val.length = (installed.flatMap (·.wireRows)).length :=
    coverage.length_eq
  rw [ndSize, wireLength] at newSize
  have view : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by
    rw [inv.2.2.2.2.2.2.2]
  have ownerFields := registered.moduleIdentity.trans (congrArg (fun fields => fields.2.2.2) prepared.1.owners)
  have modules : replayed.views.modules = opened.views.modules := congrArg (·.2.1) ownerFields
  have freshRow r (member : r ∈ installed.flatMap Model.MEntry.wireRows) :
      r.name ∉ (Model.allRows k.toK.entries).map Model.Row.name := by
    have nameAt : r.name ∈ (installed.flatMap (·.wireRows)).map (·.name) :=
      List.mem_map_of_mem member
    rw [realized.2.2.2.2.2.1, Model.ASection.inst_map_name] at nameAt
    obtain ⟨i, _, eq⟩ := List.mem_map.mp nameAt
    exact eq ▸ (realized.2.2.1 i.val i.isLt).2.1
  obtain ⟨owners, ⟨ownerCount, ownerRead, countBound⟩, ownerSupport⟩ :=
    append_active_block_owners (entries := installed) rep.views view (keyOrder.symm ▸ registered)
      (List.Perm.refl _) (congrArg (·.2.1) prepared.1.views) (congrArg (·.2.2.1) prepared.1.owners)
      rfl modules growth (keyOrder.symm ▸ distinct)
      (fun raw member => vacant raw.name (keyOrder ▸ List.mem_map_of_mem member))
      ordered (fun _ => (Model.flatMap_wireRows_perm installed).mem_iff) freshRow lookup
      (fun e member => (realized.2.2.2.2.2.2.2.1 e member).2.1) newRead newSize
  have prefixViews := import_replay_prefix_view_frame rep call
  obtain ⟨ordinal, _, active, _⟩ := rep.views.viewMatch.2.2.1 _ view
  have atPayload : call.afterTerms.views.current = some ordinal := by rw [prefixViews]; exact active
  obtain ⟨registeredCurrent, _, names, parents, identities, base, ordinals, _, _, copyFlat⟩ :=
    registered_block_columns registered atPayload
  have namesEq : replayed.views.names = opened.views.names := names.trans (congrArg (·.names) prefixViews)
  have parentsEq : replayed.views.parents = opened.views.parents := parents.trans (congrArg (·.parents) prefixViews)
  have identitiesEq : replayed.views.identities = opened.views.identities :=
    identities.trans (congrArg (·.identities) prefixViews)
  have ordinalsEq : replayed.views.ordinals_by_name = opened.views.ordinals_by_name :=
    ordinals.trans (congrArg (·.ordinals_by_name) prefixViews)
  have closuresEq : replayed.views.closures = opened.views.closures := congrArg Prod.fst ownerFields
  have nativesEq : replayed.views.native_modules = opened.views.native_modules := congrArg (·.2.2.1) ownerFields
  have nativeIndicesEq : replayed.views.native_indices = opened.views.native_indices := congrArg (·.2.2.2) ownerFields
  have artifactsEq : replayed.views.artifacts = opened.views.artifacts := congrArg (·.2.2.1) shared
  have includeFrame {left right : U32} :
      replayed.views.includes left right = opened.views.includes left right := by
    unfold parse.views.ModuleViews.includes
    rw [closuresEq]
  obtain ⟨repeated, copiesRepeated⟩ := registered_block_repeated opened registered atPayload
    (by rw [prefixViews]; exact rep.views.repeatedFlatOK)
    (by rw [prefixViews]; exact rep.views.copiesRepeated)
  obtain ⟨prefixKeys, prefixCompact, prefixBindings⟩ :=
    prepared.1.2.2.2.2.name_keys rep.packed.keys.keys rep.packed.compactNone
  obtain ⟨_, _, payloadBindings⟩ :=
    trace.preserves_name_keys (rep.packed.envRows.kept prepared.1.1) prefixKeys prefixCompact
      (keyOrder.symm ▸ distinct)
  have spellings : ∀ nm, Spelled opened.env nm → Spelled replayed.env nm := by
    intro nm spelling
    obtain ⟨key, raw, read, denotes, declaration⟩ := spelling
    have prior : g.rows key = some raw :=
      Result.ok_injective ((rep.packed.envRows.map key).symm.trans declaration)
    exact ⟨key, raw, payloadBindings _ _ (prefixBindings _ _ read),
      NameKeyDenotes.mono growth.2.2.2.2.2 denotes,
      (packed.envRows.map key).trans (congrArg Result.ok (kept key raw prior))⟩
  have masks : replayed.views.partial_definitions = opened.views.partial_definitions :=
    congrArg Prod.fst shared
  obtain ⟨masked, maskedDistinct, maskOwners⟩ :=
    import_replay_mask_rows masks inv rep growth kept (installed := installed)
  have copyOutside key (outside : key ∉ rows.declarations.val) :
      lookupModU32 replayed.views.copy_of key = lookupModU32 opened.views.copy_of key := by
    rw [registration_copy_outside registered atPayload key outside, prefixViews]
  have levelBound := arenaLen_le_of_extends rep.packed.terms.phys.levels.mem
    packed.terms.phys.levels.mem growth.2.2.2.1
  have denotedBound {key nm} (denoted : DenotesName replayed key nm) :
      key.val < arenaLen replayed.env.names := by
    rw [packed.keys.keys.tables.2.2.1]
    cases denoted <;> exact packed.keys.keys.tables.2.1.some_lt ‹_›
  have keepPresent {key} (read : (g.rows key).isSome) : (after key).isSome := by
    obtain ⟨raw, atKey⟩ := Option.isSome_iff_exists.mp read
    exact Option.isSome_iff_exists.mpr ⟨raw, kept key raw atKey⟩
  have newPresent {key} (member : key ∈ rows.declarations.val) : (after key).isSome := by
    obtain ⟨_, _, _, raw, read, _⟩ := List.Forall₂.mem_left coverage member
    exact Option.isSome_iff_exists.mpr ⟨raw, read⟩
  have prefixCopies : call.afterTerms.views.copies = opened.views.copies := congrArg (·.copies) prefixViews
  obtain ⟨bucketKey, bucketMember⟩ := registration_copy_buckets opened registered atPayload distinct
  have displayOrigin {c disp} (read : lookupModU32 replayed.views.copy_of c = .ok (some disp)) :
      ∃ nm, DenotesName replayed disp nm := by
    rcases copySource c disp read with before | ⟨_, _, _, nm, _, named, _, _⟩
    · obtain ⟨_, _, _, nm, _, named, _⟩ := rep.views.displayRouting.1 c disp before
      exact ⟨nm, named.mono growth⟩
    · exact ⟨nm, named⟩
  have oldQuotientRoute {c disp qk} (read : lookupModU32 opened.views.copy_of c = .ok (some disp))
      (different : c ≠ disp) (named : DenotesName replayed disp (Model.quotName qk))
      (root : replayed.root = false) :
      (after disp).isSome ∨ (qk ≠ .type ∧ k'.ownerOf `Quot ≠ none) := by
    obtain ⟨_, _, _, dn, _, oldName, _⟩ := rep.views.displayRouting.1 c disp read
    have same := (oldName.mono growth).functional named
    rcases rep.views.quotientCopyOwners.2 (rootKept.symm.trans root) disp c qk
      (.inr (.inr read)) different (same ▸ oldName) with installed | ⟨kind, owns⟩
    · exact .inl (keepPresent installed)
    · exact .inr ⟨kind, ownerOf_append_ne_none (new := installed) rfl owns⟩
  have quotientFixed (qk : Model.QuotKind) : Model.quotName qk ∈ Model.fixedNames := by cases qk <;> decide
  have counts : newCount.val = k'.effectiveRows.length := by
    rw [effective, List.length_append, ← (Model.flatMap_wireRows_perm installed).length_eq]
    exact newSize
  have ownersOutside key (outside : key ∉ rows.declarations.val) :
      replayed.views.owners.lookup_entry key = opened.views.owners.lookup_entry key := by
    have prefixOwners := congrArg (fun views : parse.views.ModuleViews => views.owners.lookup_entry key) prefixViews
    exact (registration_owner_entry_outside registered outside).trans prefixOwners
  have declsOutside key (outside : key ∉ rows.declarations.val) :
      lookupDeclInMap replayed.env.decls key = lookupDeclInMap opened.env.decls key := by
    rw [packed.envRows.map, rep.packed.envRows.map]
    congr 1
    cases read : g.rows key with
    | some row => exact kept key row read
    | none =>
      cases selected : after key with
      | none => rfl
      | some row =>
        rcases origins key row selected with oldRead | member
        · rw [read] at oldRead
          cases oldRead
        · exact (outside member).elim
  have oldIdentity := declaration_identity_of_fresh_keys
    (base.trans (congrArg (·.base) prefixViews)) identitiesEq
    (fun key member => (rep.packed.envRows.map key).trans (congrArg Result.ok (vacant key member)))
    (fun key member => rep.views.ownerSupport key (vacant key member))
    declsOutside ownersOutside
  have currentEq : replayed.views.current = opened.views.current := registeredCurrent.trans active.symm
  have oldDeclared key (decl : Declared opened key) : Declared replayed key := by
    obtain ⟨raw, run⟩ := decl
    obtain ⟨visible, read⟩ := get_dependency_fields run
    have old := (env_get_rows rep.packed.envRows key raw).mp read
    have outside : key ∉ rows.declarations.val := by
      intro member
      rw [vacant key member] at old
      cases old
    have stillVisible : replayed.views.visible key = .ok true := by
      unfold parse.views.ModuleViews.visible storage.packed.OwnerMap.owner
      rw [currentEq, ownersOutside key outside]
      simp only [includeFrame]
      exact visible
    refine ⟨raw, ?_⟩
    unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
    rw [stillVisible, bind_ok]
    simpa only [↓reduceIte, bind_ok] using (env_get_rows packed.envRows key raw).mpr (kept key raw old)
  refine ⟨{
    rootEq := rootKept.trans rep.views.rootEq
    ownersMatch := owners
    effectiveForward := forward
    effectiveBackward := backward
    maskedExact := masked
    maskedNodup := maskedDistinct
    maskOwners := maskOwners
    fixedUnrelocated := fixed
    writerDisplay := display
    declarationCounts := ⟨newCount, ownerCount, newRead, ownerRead, counts, countBound⟩
    ownerSupport := ownerSupport
    nativesByIdx := by
      simpa only [parse.views.Input.native_module_name, nativesEq, k', Model.KM.nativeNameOf] using rep.views.nativesByIdx
    nativesValid := by
      simpa only [parse.views.Input.native_module_name, nativesEq] using rep.views.nativesValid
    nativesByName := by
      simpa only [parse.views.Input.native_module_index, nativeIndicesEq, k', Model.KM.nativeIdxOf] using rep.views.nativesByName
    artifactsMatch := by
      intro idx
      obtain ⟨entry, read, presence, linked⟩ := rep.views.artifactsMatch idx
      refine ⟨entry, artifactsEq.symm ▸ read, presence, ?_⟩
      intro raw art selected installedAt
      have installedOld : k.artifactOf (UInt32.ofNat idx.val) = some art := installedAt
      have foundOld := installedOld
      unfold Model.KM.artifactOf at foundOld
      obtain ⟨p, found, result⟩ := Option.map_eq_some_iff.mp foundOld
      obtain ⟨modIdx, ts, oldArt⟩ := p
      have inRegistry := List.mem_of_find?_eq_some found
      cases result
      apply artifactMatches_after_fresh_rows rep ?_ (linked raw oldArt selected installedOld)
        growth oldBound levelBound vacant copyOutside
      intro nm member
      have priorArtifacts : k.artifacts = k₀.flushed.artifacts := by
        rw [inv.2.2.2.2.2.2.2]
      rw [priorEntries]
      rw [priorArtifacts] at inRegistry
      exact Model.KM.artifact_rows_mem (Model.KM.inv_flushed inv.1 inv.2.2.2.2.2.2.1) inRegistry nm member
    registryMatch := by
      simpa only [k', Model.KM.artifactOf, Model.KM.nativeNameOf, Model.closureOfAt, namesEq,
        parentsEq, identitiesEq, closuresEq, artifactsEq, modules, includeFrame, ordinalsEq] using rep.views.registryMatch
    maskedDeclOK := by
      intro raw member
      rw [masks] at member
      refine (rep.views.maskedDeclOK raw member).mono growth ?_ spellings
      intro key present
      obtain ⟨d, read⟩ := Option.isSome_iff_exists.mp present
      exact Option.isSome_iff_exists.mpr ⟨d, kept key d read⟩
    viewsBases := by simpa only [namesEq, closuresEq] using rep.views.viewsBases
    copyOfFlatNone := by rw [copyFlat, prefixViews]; exact rep.views.copyMapsUnpacked.2
    nativeIndicesFlatNone := nativeIndicesEq.symm ▸ rep.views.nativeIndicesFlatNone
    ordinalsByNameFlatNone := ordinalsEq.symm ▸ rep.views.ordinalsByNameFlatNone
    identitiesFlatOK := identitiesEq.symm ▸ rep.views.identitiesFlatOK
    closureSupport := by
      simpa only [k', Model.closureOfAt, modules, includeFrame] using rep.views.closureSupport
    copyOfPlacement := by
      intro c disp read
      rcases copySource c disp read with before | ⟨_, _, cn, dn, denC, denD, placed, _, _⟩
      · obtain ⟨cb, db, cn, dn, denC, denD, placed⟩ := rep.views.displayRouting.1 c disp before
        exact ⟨cb.trans_le oldBound, db.trans_le oldBound, cn, dn, denC.mono growth, denD.mono growth, placed⟩
      · exact ⟨denotedBound denC, denotedBound denD, cn, dn, denC, denD, placed⟩
    copiesRouting := by
      intro disp bucket read key member
      rcases bucketMember disp bucket key read member with ⟨old, oldRead, oldMember⟩ | same | ⟨fresh, copy⟩
      · rw [prefixCopies] at oldRead
        obtain ⟨bound, route⟩ := rep.views.displayRouting.2.2.2 disp old oldRead key oldMember
        refine ⟨bound.trans_le oldBound, route.imp id ?_⟩
        intro beforeCopy
        have outside : key ∉ rows.declarations.val := by
          intro found
          have installedAt := rep.views.copyOfInstalled key disp beforeCopy
          rw [vacant key found] at installedAt
          cases installedAt
        exact (copyOutside key outside).trans beforeCopy
      · subst key
        rcases bucketKey disp bucket read with ⟨old, oldRead⟩ | fresh | ⟨c, _, copy⟩
        · rw [prefixCopies] at oldRead
          obtain ⟨bound, _, _, _⟩ := rep.views.quotientCopyOwners.1 disp old oldRead
          exact ⟨bound.trans_le oldBound, .inl rfl⟩
        · exact ⟨keyBound disp fresh, .inl rfl⟩
        · obtain ⟨_, named⟩ := displayOrigin copy
          exact ⟨denotedBound named, .inl rfl⟩
      · exact ⟨keyBound key fresh, .inr copy⟩
    copyOfInstalled := by
      intro c disp read
      rcases copySource c disp read with before | ⟨fresh, _⟩
      · exact keepPresent (rep.views.copyOfInstalled c disp before)
      · exact newPresent fresh
    quotientDisplay := by
      intro h raw model qk fam eq read meaning kind primitive
      have present (disp : U32) (named : DenotesName replayed disp (Model.quotName qk))
          (candidate : QuotientCandidate replayed disp h) :
          (DenotesName replayed h (Model.quotName qk) ∧
            ∀ bucket, lookupCopiesMap replayed.views.copies h ≠ .ok (some bucket)) ∨
          ∃ disp bucket, DenotesName replayed disp (Model.quotName qk) ∧
            lookupCopiesMap replayed.views.copies disp = .ok (some bucket) ∧ h ∈ bucket.val := by
        rcases candidate with ⟨rfl, empty⟩ | ⟨bucket, found, member⟩
        · exact .inl ⟨named, empty⟩
        · exact .inr ⟨disp, bucket, named, found, member⟩
      rcases (lookup h raw).mp read with before | ⟨decoded, rfl⟩
      · obtain ⟨old, _, denotes⟩ := rep.views.effectiveBackward h raw before
        obtain ⟨f, e, oldKind⟩ := replay_quotient_kind meaning denotes kind
        have retain disp (shown : DenotesName opened disp (Model.quotName qk))
            (candidate : QuotientCandidate opened disp h) :=
          present disp (shown.mono growth)
            (candidates.kept disp h (Model.quotName qk) (shown.mono growth) (quotientFixed qk) candidate)
        rcases rep.views.quotientDisplay h raw old qk f e before denotes oldKind primitive with
          ⟨named, empty⟩ | ⟨disp, bucket, named, found, member⟩
        · exact retain h named (.inl ⟨rfl, empty⟩)
        · exact retain disp named (.inr ⟨bucket, found, member⟩)
      · obtain ⟨wire, member, denotes⟩ := List.Forall₂.mem_left ordered decoded
        obtain ⟨f, e, wireKind⟩ := replay_quotient_kind meaning denotes kind
        have named := quotientNames wire member qk f e wireKind ▸ denotes.name
        have keyMember : raw.name ∈ rows.declarations.val := keyOrder ▸ List.mem_map_of_mem decoded
        exact present raw.name named
          (candidates.added raw.name keyMember (Model.quotName qk) named (quotientFixed qk))
    quotientCopyOwners := by
      constructor
      · intro key bucket read
        rcases bucketKey key bucket read with ⟨old, oldRead⟩ | fresh | ⟨actual, _, copy⟩
        · rw [prefixCopies] at oldRead
          obtain ⟨bound, nm, named, support⟩ := rep.views.quotientCopyOwners.1 key old oldRead
          refine ⟨bound.trans_le oldBound, nm, named.mono growth, ?_⟩
          intro root kind primitive same
          exact (support (rootKept.symm.trans root) kind primitive same).imp keepPresent
            (ownerOf_append_ne_none (new := installed) rfl)
        · obtain ⟨row, _, named, _⟩ := List.Forall₂.mem_left coverage fresh
          exact ⟨keyBound key fresh, row.name, named, fun _ _ _ _ => .inl (newPresent fresh)⟩
        · rcases copySource actual key copy with before | ⟨_, _, _, nm, _, named, _, _, outside⟩
          · obtain ⟨_, _, _, nm, _, named, _⟩ := rep.views.displayRouting.1 actual key before
            refine ⟨denotedBound (named.mono growth), nm, named.mono growth, ?_⟩
            intro root kind primitive eq
            have other := rep.views.copyRoutesDistinct.1 actual key before
            exact (oldQuotientRoute before other (eq ▸ named.mono growth) root).imp id
              (fun ⟨_, owner⟩ => owner)
          · exact ⟨denotedBound named, nm, named, fun _ qk _ eq => (outside (eq.symm ▸ quotientFixed qk)).elim⟩
      · intro root disp actual qk read different named
        rcases copySource actual disp read with before | ⟨_, _, _, _, _, shown, _, _, outside⟩
        · exact oldQuotientRoute before different named root
        · exact (outside ((shown.functional named).symm ▸ quotientFixed qk)).elim
    eqCopyIsEqName := by
      intro c disp cn read shown named
      rcases copySource c disp read with before | ⟨_, _, _, _, _, display, _, _, outside⟩
      · obtain ⟨_, _, cn₀, dn₀, atC, atDisplay, _⟩ := rep.views.displayRouting.1 c disp before
        have actualEq := (atC.mono growth).functional named
        have displayEq := (atDisplay.mono growth).functional shown
        exact actualEq ▸ rep.views.eqCopyIsEqName c disp cn₀ (.inl before) (displayEq ▸ atDisplay) atC
      · exact (outside ((display.functional shown).symm ▸ (by decide : `Eq ∈ Model.fixedNames))).elim
    anonNotCopied := by
      intro disp actual read different named
      rcases copySource actual disp read with before | ⟨_, _, _, _, _, shown, _, nonanon, _⟩
      · obtain ⟨_, _, _, oldNm, _, oldName, _⟩ := rep.views.displayRouting.1 actual disp before
        exact rep.views.anonNotCopied disp actual (.inr (.inr before)) different
          ((oldName.mono growth).functional named ▸ oldName)
      · exact nonanon (shown.functional named)
    repeatedFlatOK := repeated
    copiesRepeated := copiesRepeated
    copyRoutesDistinct := by
      intro c disp read
      rcases copySource c disp read with before | ⟨_, different, _⟩
      · exact rep.views.copyRoutesDistinct.1 c disp before
      · exact different }, oldIdentity, oldDeclared, spellings⟩

private theorem replay_term_const {s : parse.Input} {root key : U32} {tm : Model.Term}
    (denotes : DenotesTerm s root tm) (reach : ConstReach (termCell s.t.scope) root key) :
    ∃ nm ∈ tm.mentions, DenotesName s key nm := by
  induction reach generalizing tm with
  | here atCell found =>
    cases denotes <;> simp_all only [Option.some.injEq, nodeConsts, List.not_mem_nil, Model.Term.mentions, List.mem_cons]
    all_goals aesop
  | @child u c n node atCell child next ih =>
    cases denotes <;> rename_i cell <;>
      have same := Option.some.inj (atCell.symm.trans cell) <;> subst node
    all_goals simp_all only [nodeChildren, List.mem_cons,
      List.not_mem_nil, or_false, Model.Term.mentions, List.mem_append]
    all_goals repeat' first | (rcases child with rfl | child) | (cases child)
    all_goals
      obtain ⟨nm, named, read⟩ := ih (by assumption)
      exact ⟨nm, by tauto, read⟩

private theorem section_term_ref {own : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {tm : Model.STerm} {nm : Model.Name} (member : nm ∈ (tm.inst own deps).mentions) :
    ∃ ref ∈ tm.refs, ref.inst own deps = nm := by
  induction tm <;> simp_all only [Model.STerm.inst, Model.STerm.refs, Model.Term.mentions,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_append]
  all_goals aesop

private theorem replay_decl_root {s : parse.Input} {d : env.Decl} {row : Model.SRow}
    {own : Nat → Model.Name} {deps : Nat → Nat → Model.Name} {i : Nat} {root : U32}
    (denotes : DenotesRow s d (row.inst own deps i))
    (member : root ∈ declRoots d) :
    ∃ tm : Model.STerm, DenotesTerm s root (tm.inst own deps) ∧
      (∀ ref ∈ tm.refs, ref ∈ row.refs) ∧
      (Model.TermHasNatTree (tm.inst own deps) → Model.RowHasNatTree (row.inst own deps i)) ∧
      (Model.TermHasStrTree (tm.inst own deps) → Model.RowHasStrTree (row.inst own deps i)) := by
  rw [declRoots, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨row.type, denotes.type, fun _ found => List.mem_append_left _ (List.mem_append_left _ found),
      Or.inl, Or.inl⟩
  have kind := denotes.kind
  change DenotesKind s d.kind (row.kind.inst own deps) at kind
  cases h : d.kind <;> simp only [h, List.not_mem_nil] at member kind
  all_goals cases sk : row.kind <;> simp only [sk, Model.SKind.inst, DenotesKind] at kind
  · cases List.mem_singleton.mp member
    refine ⟨_, kind.1, ?_, ?_, ?_⟩
    · intro ref found
      simp [Model.SRow.refs, sk, Model.SKind.refs, found]
    · intro found
      exact .inr (by simpa only [Model.SRow.inst, sk, Model.SKind.inst] using found)
    · intro found
      exact .inr (by simpa only [Model.SRow.inst, sk, Model.SKind.inst] using found)
  · obtain ⟨rule, inRules, rfl⟩ := List.mem_map.mp member
    obtain ⟨rl, rlMem, read⟩ := List.Forall₂.mem_left kind.2.2.2.2.1 inRules
    obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp rlMem
    refine ⟨source.rhs, read.2.2, ?_, ?_, ?_⟩
    · intro ref found
      apply List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [sk, Model.SKind.refs]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨source, sourceMem, List.mem_cons_of_mem _ found⟩)
    · intro found
      apply Or.inr
      simp only [Model.SRow.inst, sk, Model.SKind.inst]
      exact ⟨source.inst own deps, List.mem_map_of_mem sourceMem, found⟩
    · intro found
      apply Or.inr
      simp only [Model.SRow.inst, sk, Model.SKind.inst]
      exact ⟨source.inst own deps, List.mem_map_of_mem sourceMem, found⟩

private theorem replay_term_below {s : parse.Input} {root e : U32} {tm : Model.Term}
    (denotes : DenotesTerm s root tm) (below : NodeBelow (termCell s.t.scope) root e) :
    ∃ sub, DenotesTerm s e sub ∧ (Model.TermHasNatTree sub → Model.TermHasNatTree tm) ∧
      (Model.TermHasStrTree sub → Model.TermHasStrTree tm) := by
  induction below with
  | root => exact ⟨tm, denotes, id, id⟩
  | @child e node c parent atCell child ih =>
    obtain ⟨sub, read, nat, str⟩ := ih
    cases read <;> rename_i cell <;>
      have same := Option.some.inj (atCell.symm.trans cell) <;> subst node
    all_goals simp_all only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false,
      Model.TermHasNatTree, Model.TermHasStrTree]
    all_goals repeat' first | (rcases child with rfl | child) | (cases child)
    all_goals
      refine ⟨_, by assumption, fun hit => nat ?_, fun hit => str ?_⟩
      all_goals first
      | exact hit
      | exact Or.inl hit
      | exact Or.inr hit
      | exact Or.inr (Or.inl hit)
      | exact Or.inr (Or.inr hit)

private theorem replay_term_nat {s : parse.Input} {root e : U32} {tm : Model.Term}
    {value : alloc.sync.Arc num_bigint.biguint.BigUint}
    (denotes : DenotesTerm s root tm) (below : NodeBelow (termCell s.t.scope) root e)
    (cell : termCell s.t.scope e.val = some (.Nat value)) : Model.TermHasNatTree tm := by
  obtain ⟨_, read, hasNat, _⟩ := replay_term_below denotes below
  apply hasNat
  cases read <;> simp_all only [Option.some.injEq, reduceCtorEq, Model.TermHasNatTree]

private theorem replay_term_str {s : parse.Input} {root e : U32} {tm : Model.Term}
    {value : alloc.sync.Arc String}
    (denotes : DenotesTerm s root tm) (below : NodeBelow (termCell s.t.scope) root e)
    (cell : termCell s.t.scope e.val = some (.Str value)) : Model.TermHasStrTree tm := by
  obtain ⟨_, read, _, hasStr⟩ := replay_term_below denotes below
  apply hasStr
  cases read <;> simp_all only [Option.some.injEq, reduceCtorEq, Model.TermHasStrTree]

private theorem replay_decls_closed
    {opened replayed : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {σ : Model.ASection} {ν : Nat → Model.Name}
    {installed : List Model.MEntry} {keys : List U32} {after : U32 → Option env.Decl}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (growth : ArenasExtend opened replayed) (packed : RepPacked replayed after)
    (view : RepViewsCloseInput replayed { k with entries := k.entries ++ installed } M after)
    (realized : Model.Realized k M σ ν installed)
    (coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name ∧
      ∃ d, after h = some d ∧ DenotesRow replayed d row)
      keys (installed.flatMap (·.wireRows)))
    (literalNames : ∀ r ∈ installed.flatMap (·.wireRows),
      (Model.RowHasNatTree r → ∀ nm ∈ natLitNames, Spelled replayed.env nm) ∧
      (Model.RowHasStrTree r → ∀ nm ∈ strLitNames, Spelled replayed.env nm))
    (kept : ∀ h d, g.rows h = some d → after h = some d)
    (origins : ∀ h d, after h = some d → g.rows h = some d ∨ h ∈ keys)
    (partialShape : PartialShape replayed.env)
    (blockMeta : ∀ h d, lookupDeclInMap replayed.env.decls h = .ok (some d) → ∀ n ∈ declMeta d,
      ∃ d', lookupDeclInMap replayed.env.decls n = .ok (some d'))
    (spellings : ∀ nm, Spelled opened.env nm → Spelled replayed.env nm) :
    DeclsClosed replayed.t replayed.env := by
  let extended : Model.KM := { k with entries := k.entries ++ installed }
  have beforeRegistry : k.artifacts = k₀.flushed.artifacts := by rw [inv.2.2.2.2.2.2.2]
  have beforeEntries : k.toK.entries = k₀.flushed.toK.entries := by
    simp only [inv.2.2.2.2.2.2.2, Model.KM.toK]
  have allRows : Model.allRows extended.toK.entries =
      Model.allRows k.toK.entries ++ installed.flatMap (·.rows) := by
    simp only [extended, Model.allRows_toK, List.flatMap_append]
  have resolvesRef (ref : Model.DRef) (member : ref ∈ σ.refs) :
      ∃ row ∈ Model.allRows extended.toK.entries, row.name = ref.inst ν (Model.depRowOf k σ) := by
    cases ref with
    | self i =>
      have within := realized.1.1 i member
      have atRow := Model.ASection.inst_getElem? σ ν (Model.depRowOf k σ) i within
      rw [← realized.2.2.2.2.2.1] at atRow
      rw [allRows]
      exact ⟨_, List.mem_append_right _ ((Model.flatMap_wireRows_perm installed).mem_iff.mp
        (List.mem_of_getElem? atRow)), rfl⟩
    | dep slot i =>
      obtain ⟨nm, hash, idx, art, source, resolved, within⟩ := realized.1.2 slot i member
      obtain ⟨stamp, registry, _⟩ := Model.KM.artifactByName_some resolved
      rw [beforeRegistry] at registry
      have present := Model.KM.artifact_rows_mem (Model.KM.inv_flushed inv.1 inv.2.2.2.2.2.2.1)
        registry (art.rows[i]'within) (List.getElem_mem within)
      rw [← beforeEntries] at present
      obtain ⟨row, found, named⟩ := List.mem_map.mp present
      refine ⟨row, allRows.symm ▸ List.mem_append_left _ found, ?_⟩
      simpa only [Model.DRef.inst, Model.depRowOf, source, resolved, List.getElem?_eq_getElem within,
        Option.getD_some] using named
  have locate h d (lookup : lookupDeclInMap replayed.env.decls h = .ok (some d)) :
      lookupDeclInMap opened.env.decls h = .ok (some d) ∨ ∃ (i : Nat) (within : i < σ.rowCount),
        DenotesRow replayed d ((σ.flatRows[i]'within).inst ν (Model.depRowOf k σ) i) := by
    have row := Result.ok_injective ((packed.envRows.map h).symm.trans lookup)
    rcases origins h d row with old | new
    · exact .inl ((rep.packed.envRows.map h).trans (congrArg Result.ok old))
    obtain ⟨i, atKey⟩ := List.mem_iff_getElem?.mp new
    obtain ⟨left, equal⟩ := List.getElem?_eq_some_iff.mp atKey
    obtain ⟨length, pair⟩ := List.forall₂_iff_get.mp coverage
    have right : i < (installed.flatMap (·.wireRows)).length := length ▸ left
    have within : i < σ.rowCount := by
      rwa [realized.2.2.2.2.2.1, Model.ASection.inst_length] at right
    obtain ⟨_, raw, found, denotes⟩ := pair i left right
    have installedAt : after keys[i] = some d := by rwa [equal]
    have same : raw = d := Option.some.inj (found.symm.trans installedAt)
    subst raw
    have source := Model.ASection.inst_getElem? σ ν (Model.depRowOf k σ) i within
    rw [← realized.2.2.2.2.2.1, List.getElem?_eq_getElem right] at source
    change DenotesRow replayed d ((installed.flatMap Model.MEntry.wireRows)[i]'right) at denotes
    rw [Option.some.inj source] at denotes
    exact .inr ⟨i, within, denotes⟩
  have installedAt (i : Nat) (inside : i < σ.rowCount) :
      ((σ.flatRows[i]'inside).inst ν (Model.depRowOf k σ) i) ∈ installed.flatMap (·.wireRows) := by
    rw [realized.2.2.2.2.2.1]
    exact List.mem_of_getElem? (Model.ASection.inst_getElem? σ ν (Model.depRowOf k σ) i inside)
  have oldClosed := rep.caches.declsClosed.grow rep.live growth.2.2.1
  refine ⟨partialShape, ?_, blockMeta, ?_, ?_⟩
  · intro h d lookup root inRoots key reach
    rcases locate h d lookup with old | ⟨i, within, denotes⟩
    · obtain ⟨d', found⟩ := oldClosed.consts h d old root inRoots key reach
      have oldRow := Result.ok_injective ((rep.packed.envRows.map key).symm.trans found)
      exact ⟨d', (packed.envRows.map key).trans (congrArg Result.ok (kept key d' oldRow))⟩
    obtain ⟨tm, rootAt, refs, _, _⟩ := replay_decl_root denotes inRoots
    obtain ⟨nm, mentions, atKey⟩ := replay_term_const rootAt reach
    obtain ⟨ref, inTerm, rfl⟩ := section_term_ref mentions
    have inRow := refs ref inTerm
    have flat : σ.flatRows[i]'within ∈ σ.flatRows := List.getElem_mem within
    obtain ⟨model, present, keyName⟩ := resolvesRef ref (List.mem_flatMap.mpr ⟨_, flat, inRow⟩)
    obtain ⟨actual, d', atActual, relation⟩ := view.effectiveForward (Model.maskRow k.masked model)
      (show Model.maskRow k.masked model ∈ extended.effectiveRows from List.mem_map_of_mem present)
    have preserves : (Model.maskRow k.masked model).name = ref.inst ν (Model.depRowOf k σ) := by
      unfold Model.maskRow
      split <;> exact keyName
    have sameName : DenotesName replayed actual (ref.inst ν (Model.depRowOf k σ)) :=
      preserves ▸ (packed.envRows.names actual d' atActual ▸ relation.name)
    have keyEq := DenotesName.inj packed.keys.keys sameName atKey
    exact ⟨d', (packed.envRows.map key).trans (congrArg Result.ok (keyEq ▸ atActual))⟩
  · intro h d lookup root inRoots e n below cell nm member
    rcases locate h d lookup with old | ⟨i, within, denotes⟩
    · exact spellings nm (oldClosed.nat h d old root inRoots e n below cell nm member)
    obtain ⟨_, rootAt, _, nat, _⟩ := replay_decl_root denotes inRoots
    exact (literalNames _ (installedAt i within)).1 (nat (replay_term_nat rootAt below cell)) nm member
  · intro h d lookup root inRoots e str below cell nm member
    rcases locate h d lookup with old | ⟨i, within, denotes⟩
    · exact spellings nm (oldClosed.str h d old root inRoots e str below cell nm member)
    obtain ⟨_, rootAt, _, _, string⟩ := replay_decl_root denotes inRoots
    exact (literalNames _ (installedAt i within)).2 (string (replay_term_str rootAt below cell)) nm member

private theorem import_replay_close_backing
    {opened replayed : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {after : U32 → Option env.Decl} (rep : RepM opened k g ctr)
    (growth : ArenasExtend opened replayed) (packed : RepPacked replayed after)
    (live : EnvOK replayed.t replayed.env synthetic.Context.LIVE after)
    (declsClosed : DeclsClosed replayed.t replayed.env)
    (kept : ∀ h d, g.rows h = some d → after h = some d)
    (rollback : RepCachesFailed replayed) (data : replayCacheData replayed = replayCacheData opened)
    (identity : ∀ key id, parse.views.Input.declaration_identity opened key = .ok (some id) →
      parse.views.Input.declaration_identity replayed key = .ok (some id))
    (declared : ∀ key, Declared opened key → Declared replayed key)
    (progress : ContextProgress replayed opened) (context : ContextWellFormed replayed)
    (idle : replayed.jobs.val = []) (complete : replayed.clique = none) :
    ModuleCloseCaches replayed { g with rows := after } := by
  have keptRows : RowsKept opened.env replayed.env := by
    intro key raw read
    have prior := Result.ok_injective ((rep.packed.envRows.map key).symm.trans read)
    exact ⟨raw, (packed.envRows.map key).trans (congrArg Result.ok (kept key raw prior)), RowKept.refl raw⟩
  have holder {known verdicts} (prior : HolderOK opened.t opened.env known verdicts) :
      HolderOK replayed.t replayed.env known verdicts :=
    prior.grow growth.2.2.1 growth.2.2.2.1
      (.of_extends growth.2.2.2.2.2) (.of_extends growth.2.2.2.2.1) keptRows
  have stores : replayed.stores = opened.stores := congrArg (·.2.1) data
  have deps : replayed.dependencies = opened.dependencies := congrArg (·.2.2.2.2.2.2) data
  refine {
    context := context
    rollback := rollback
    packageHolder := by
      have verdicts : replayed.package_verdicts = opened.package_verdicts := congrArg Prod.fst data
      rw [verdicts]
      exact holder rep.caches.packageHolder
    pool := by
      intro st member
      rw [stores] at member
      rcases rep.caches.pool st member with ⟨gen, receipt, all⟩ | ⟨tag, tagEq, dead, issued, receipt, handles, readers⟩
      · exact .inl ⟨gen, holder receipt, all⟩
      · have namesGrow := growth.2.2.2.2.1
        have length := arenaLen_le_of_extends rep.packed.keys.keys.tables.1 packed.keys.keys.tables.1 namesGrow
        refine .inr ⟨tag, tagEq, dead, issued.trans progress.1, holder receipt,
          fun key read => (handles key read).trans_le length, ?_⟩
        intro reader ctx eligible gen
        cases eligible with
        | queued queued => simp [idle] at queued
        | captured =>
          rcases progress.2 with same | fresh
          · obtain ⟨tagCtx, oldRows, ghost, rowsEq, known, envOK, inv, locals⟩ :=
              readers opened.env opened.context .captured (gen.trans (congrArg (·.generation) same))
            obtain rfl := rowsEq rfl
            subst tag
            have envNew := EnvOK.nonlive_grow dead envOK live namesGrow
            have world := staticWorld_extends_grow (kn := opened.context.known) dead envOK envNew
              growth.2.2.1 growth.2.2.2.1 namesGrow growth.2.2.2.2.2 kept
            refine ⟨same.symm, after, ghost, fun _ => rfl, ?_, same.symm ▸ envNew, ?_, locals⟩
            · rw [same]
              intro i txt read
              rw [resolve_nonlive_env dead txt (ev := opened.env)]
              exact known i txt read
            · rw [same]
              exact (Layered.Check.StoreInv.env_grow inv envOK envNew kept).mono_world world
                (fun key op read hop => staticWorld_natOp_back_of_lt envOK.namesWF namesGrow key op
                  (handles key read) hop)
          · have equal := congrArg (fun x : U64 => x.val) gen
            change tag.generation.val = replayed.context.generation.val at equal
            omega
    poolPhys := by
      intro st member
      rw [stores] at member
      exact storePhysOK_mono rep.packed.terms.phys.store.terms.store packed.terms.phys.store.terms.store
        rep.packed.keys.keys.tables.1 packed.keys.keys.tables.1 (rep.caches.poolPhys st member) growth.1 growth.2.1
    entry := by
      have prior := rep.caches.entry.1
      refine ⟨⟨⟨?_, ?_, ?_⟩, rollback.constant.1, ?_⟩, complete⟩
      · rw [show replayed.names = opened.names from congrArg (·.2.2.2.1) data]
        exact prior.1.1.mono fun _ h => NameOK.mono growth.2.2.2.2.2 h
      · rw [show replayed.levels = opened.levels from congrArg (·.2.2.2.2.1) data]
        exact prior.1.2.1.mono fun _ ⟨u, h⟩ => ⟨u, growth.2.2.2.1 _ _ h⟩
      · rw [show replayed.exprs = opened.exprs from congrArg (·.2.2.2.2.2.1) data]
        exact prior.1.2.2.mono fun _ ⟨raw, h, bound⟩ => ⟨raw, h.mono growth.2.2.1.cells, bound⟩
      · let noStream := { replayed with stream_memo := opened.stream_memo }
        have closed : DepClosed noStream := DepClosed.grow prior.2.2
          growth.2.2.1 declared (rollback.constant.1.trans prior.2.1.symm) rfl
          deps
        have off : noStream.recording_deps = false := rollback.constant.1
        simp only [DepClosed, off, Bool.false_eq_true, ↓reduceIte] at closed
        simp only [DepClosed, rollback.constant.1, Bool.false_eq_true, ↓reduceIte]
        exact closed.mono_declared fun _ h => h
    declsClosed := declsClosed
    fingerprints := by
      have fingerprints : replayed.fingerprints = opened.fingerprints := congrArg (·.2.2.1) data
      rw [fingerprints]
      exact rep.caches.fingerprints.mono
        (.of_arenaExtends growth.2.2.1 growth.2.2.2.1 growth.2.2.2.2.2 identity) }

private theorem import_accepted_commit_storage
    {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    {used rest : Cursor pureSignature}
    (owner : s.transaction = some cp.owner)
    (healthy : s.transaction_failed = false) (empty : s.jobs.val = []) (complete : s.clique = none)
    (run : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint s cp)
      used rest (.Ok (), s')) :
    QuietCheckpointPost s s' cp := by
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at run
  obtain ⟨⟨status, middle⟩, _, _, _, commit, finish⟩ := BodyRun.bind run
  rcases checkpoint_commit_quiet owner healthy empty complete commit with
    ⟨rfl, post⟩ | ⟨_, rfl, _, _⟩
  · have same := (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).2
    rw [← same]
    exact post
  · obtain ⟨⟨status, _⟩, _, _, _, _, finish⟩ := BodyRun.bind finish
    cases status <;> cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1

private theorem import_open_checkpoint_ready
    {opened replayed : parse.Input} {k₀ k : Model.KM} {g₀ g : RepGhost}
    {M : Model.ModuleArg} {ctr : Nat} {mcp : parse.artifact.ModuleCheckpoint}
    {inner outer : SavedMark} {rows : U32 → Option env.Decl}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (marks : RepMarksM replayed k { g with rows } ctr)
    (saved : g.marks = inner :: outer :: g₀.marks.map EnterViewProof.clearMarkDeps)
    (innerToken : inner.cp = mcp.module) (outerToken : outer.cp = mcp.publication) :
    replayed.transaction = some mcp.module.owner ∧
      mcp.module.parent = some mcp.publication.owner ∧ mcp.module.views.current = none := by
  have atInner : g.marks[0]? = some inner := by rw [saved]; rfl
  have owner : replayed.transaction = some mcp.module.owner := by
    rw [marks.transaction]
    change g.marks.head?.map (·.cp.owner) = _
    rw [saved, ← innerToken]
    rfl
  have parent := marks.parents 0 inner (show ({ g with rows } : RepGhost).marks[0]? = some inner from atInner)
  change inner.cp.parent = (g.marks[1]?).map (·.cp.owner) at parent
  rw [saved] at parent
  have inactive := (rep.marks.markViews 0 inner (importMark k₀ .modInner)
    atInner (by rw [inv.2.2.2.2.2.2.2]; rfl)).1
  have noView : (importMark k₀ .modInner).view = none := inv.2.2.1
  rw [noView, innerToken] at inactive
  have idle : mcp.module.views.current = none := by
    cases current : mcp.module.views.current
    · rfl
    · rw [current] at inactive
      cases inactive
  have parentAt : inner.cp.parent = some outer.cp.owner := parent
  exact ⟨owner, by simpa only [innerToken, outerToken] using parentAt, idle⟩

end

/-- Reader lemma R (`import_realizes`): simulates the generated
`import_module_artifact` body over `BodyRun` and `SimpleReplies` (BLAKE3 hash check, manifest read,
`open_module_artifact`, `replay`, and inner/outer `commit_artifact_checkpoint`), establishing
`RefsInstalled` and `Realized` at the post-import state. Artifact replay performs no
`builtins::validate` check except on the partial-block recheck (`artifact/decls.rs:704-718, 742`),
so reserved-name safety (`Model.isReservedName`) for the realized entries is supplied by the
producer's `SectionOf` and `KM.Inv` alongside the decoded declaration identities. -/
theorem import_realizes
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (henc : Model.Encodes σ (MultiProcess.bytesOfU8List rawBytes.val))
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s rawMod rawBytes rawHash) used rest (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      MultiProcess.provenanceOfRaw prov = σ.provenance ∧
      k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧
      Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
      (∀ installed : List Model.MEntry,
        Model.Realized k.flushed M σ ν installed →
        σ.IdentitiesAgree ν (Model.depRowOf k.flushed σ) installed →
        (∀ e ∈ installed, ∀ r ∈ e.rows, Model.isReservedName r.name = true →
          r.unsafeFlag = false ∧ r.partialFlag = false) →
        RepM s'
          { k.flushed with
            entries := k.flushed.entries ++ installed
            artifacts := (M.index, k.flushed.entries.length + installed.length,
              ⟨M.name, MultiProcess.digestOfArray rawHash, M.toolchain, σ.provenance,
                M.imports.map Prod.fst, Model.rowNamesOf installed⟩) :: k.artifacts }
          g' ctr) := by
  obtain ⟨run⟩ := import_success_run hq hrun
  have resolvedAt := resolve_imports_twin_src (SimpleReplies.allLegal run.resolveReplies) run.resolve.truncate
  have imports := import_resolved_matches hrep.views hmod resolvedAt
  have counter : ctr = 0 ∨ ∃ v, (iid, v) ∈ run.openStart.draws ∧ ctr ≤ v.val :=
    hctr.imp id fun ⟨v, present, lower⟩ => ⟨v, simpleReplies_draws_sub run.resolveReplies _ present, lower⟩
  obtain ⟨openedModel, openedGhost, openedCtr, _, growOpen, openOk, _⟩ :=
    open_module_artifact_checked hrep hinv hmod imports.1 counter run.openLegal run.openModule
  obtain ⟨_, _, _, _, _, _, openedInv,
    ⟨innerMark, publicationMark, openMarks, innerToken, publicationToken, _, _, _, _, _⟩, validMask, openedRep⟩ :=
      openOk run.checkpoint rfl
  obtain ⟨header, parsed, matchingName, matchingToolchain, tag, direct⟩ :=
    import_manifest_at_payload hmod imports.2 run.initReader run.manifest
  obtain ⟨wirePrefix, bytesEq, provEq, manifest⟩ :=
    replay_manifest_input openedInv henc parsed matchingName matchingToolchain tag direct
  have encoded : Model.Encodes σ (wirePrefix ++ MultiProcess.bytesOfU8List run.payload.remaining.val) := bytesEq ▸ henc
  obtain ⟨⟨_, replaySource⟩, _⟩ :=
    import_replay_success_src openedRep _ _ _ _ run.replayLegal run.replay.truncate
  obtain ⟨growReplay, ν, new, replayRows, packed, kept, origins, references, realized, noncopy,
    _, rowCount, addresses, addressCount, handles, identities, nameBounds, declBounds,
    levelBounds, canonical, call, fixedDisplays, replayLiterals⟩ :=
    import_replay_sim_with_tables openedRep openedInv hmod.indexEq hmod.toolchainEq
      encoded manifest provEq replaySource
  have refsFlushed : Model.RefsInstalled k.flushed M σ := by
    rw [openedInv.2.2.2.2.2.2.2] at references
    exact references
  have realizedFlushed : Model.Realized k.flushed M σ ν new := by
    rw [openedInv.2.2.2.2.2.2.2] at realized
    exact realized
  let postGhost : RepGhost :=
    ⟨unmaskedRows run.replayed.views.partial_definitions.val replayRows,
      g.marks.map EnterViewProof.clearMarkDeps⟩
  obtain ⟨rollbackGrowth, transaction, _, _, rollbackRows, rollbackPacked, rollbackMarks, rollbackCaches, cacheData, contextProgress, context⟩ :=
    import_replay_success_frame openedRep openedInv replaySource
  have rollbackRowEq : rollbackRows = replayRows := by
    funext h
    exact Result.ok_injective ((rollbackPacked.envRows.map h).symm.trans (packed.envRows.map h))
  subst rollbackRows
  obtain ⟨safeReplay, noClique, idle, blocks, ordinal, current⟩ :=
    import_replay_close_fields openedInv openedRep call
  obtain ⟨owner, parent, _⟩ :=
    import_open_checkpoint_ready openedInv openedRep rollbackMarks openMarks innerToken publicationToken
  have closed := import_accepted_commit_storage owner safeReplay idle noClique run.closeModule
  have published := import_accepted_commit_storage
    (s := { run.closed with views := { run.closed.views with artifacts := run.registry } })
    (closed.transaction.trans parent) closed.healthy closed.empty closed.complete run.publish
  have growOutput : ArenasExtend run.replayed s' := closed.growth.trans published.growth
  refine ⟨ν, new, postGhost, provEq, openedInv.2.2.2.2.2.2.1, refsFlushed, realizedFlushed,
    noncopy, growOpen.trans (growReplay.trans growOutput), rfl, ?_⟩
  intro installed installedFlushed agrees safe
  have installedOpen : Model.Realized openedModel M σ ν installed := by
    rw [openedInv.2.2.2.2.2.2.2]
    exact installedFlushed
  have agreesOpen : σ.IdentitiesAgree ν (Model.depRowOf openedModel σ) installed := by
    rw [openedInv.2.2.2.2.2.2.2]
    exact agrees
  have sameWireRows : installed.flatMap (·.wireRows) = new.flatMap (·.wireRows) :=
    installedOpen.2.2.2.2.2.1.trans realized.2.2.2.2.2.1.symm
  have rowOrigin {e : Model.MEntry} {r : Model.Row}
      (mem : e ∈ installed) (row : r ∈ e.rows) : ∃ e' ∈ new, r ∈ e'.rows := by
    have inWire : r ∈ installed.flatMap (·.wireRows) :=
      List.mem_flatMap.mpr ⟨e, mem, (Model.MEntry.wireRows_mem_iff _ _).mpr row⟩
    rw [sameWireRows] at inWire
    obtain ⟨e', mem', row'⟩ := List.mem_flatMap.mp inWire
    exact ⟨e', mem', (Model.MEntry.wireRows_mem_iff _ _).mp row'⟩
  have installedNoCopy : ∀ e ∈ installed, ∀ r ∈ e.rows, ∀ fixed ∈ Model.fixedNames,
      ¬ Model.IsCopyOf fixed r.name := by
    intro e mem r row fixed inFixed
    obtain ⟨e', mem', row'⟩ := rowOrigin mem row
    exact noncopy e' mem' r row' fixed inFixed
  have installedLength : run.rows.declarations.val.length = (installed.flatMap (·.wireRows)).length :=
    rowCount.trans (congrArg List.length sameWireRows).symm
  have wireLength : run.rows.declarations.val.length = σ.rowCount := by
    rw [installedLength, installedOpen.2.2.2.2.2.1, Model.ASection.inst_length]
  have identity := identities.declIdentityOK packed.keys.keys growReplay openedRep.identityOK origins
    wireLength installedOpen.2.2.2.2.2.2.1 agreesOpen
  have coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName run.replayed h row.name ∧
      ∃ d, replayRows h = some d ∧ DenotesRow run.replayed d row)
      run.rows.declarations.val (installed.flatMap (·.wireRows)) := by
    rw [List.forall₂_iff_get]
    refine ⟨installedLength, ?_⟩
    intro i left right
    have inside : i < σ.rowCount := wireLength ▸ left
    obtain ⟨key, d, keyAt, lookup, denote, _⟩ := identities i inside
    have keyEq := (List.getElem?_eq_some_iff.mp keyAt).2
    have rowAt := Model.ASection.inst_getElem? σ ν (Model.depRowOf openedModel σ) i inside
    rw [← installedOpen.2.2.2.2.2.1, List.getElem?_eq_getElem right] at rowAt
    have named := (handles i _ (List.getElem?_eq_getElem left)).1
    change DenotesName run.replayed (run.rows.declarations.val[i]'left)
      ((installed.flatMap Model.MEntry.wireRows)[i]'right).name ∧
      ∃ d, replayRows (run.rows.declarations.val[i]'left) = some d ∧
        DenotesRow run.replayed d ((installed.flatMap Model.MEntry.wireRows)[i]'right)
    rw [Option.some.inj rowAt]
    change DenotesName run.replayed _ (ν i) ∧ _
    exact ⟨named, d, keyEq.symm ▸ lookup, denote⟩
  have headMark : innerMark ∈ openedGhost.marks := by rw [openMarks]; simp
  have root : run.replayed.root = run.opened.root :=
    (rollbackMarks.constant innerMark (show innerMark ∈ ({ openedGhost with rows := replayRows } : RepGhost).marks
      from headMark)).2.1.symm.trans (openedRep.marks.constant innerMark headMark).2.1
  obtain ⟨partialShape, live, blockMeta⟩ :=
    import_replay_env_invariants call openedInv openedRep growReplay packed kept coverage origins safe
  obtain ⟨fixedRoutes, eqCandidates, copySource, candidates⟩ :=
    import_replay_fixed_routes_and_eq call openedRep openedInv growReplay root origins fixedDisplays
  have quotientNames r (member : r ∈ installed.flatMap Model.MEntry.wireRows) :=
    canonical r (sameWireRows ▸ member)
  obtain ⟨views, oldIdentity, oldDeclared, oldSpellings⟩ := import_replay_close_views call openedInv openedRep
    growReplay packed installedOpen coverage copySource candidates quotientNames root kept origins installedNoCopy
  have declarations := replay_decls_closed openedInv openedRep growReplay packed views
    installedOpen coverage (sameWireRows.symm ▸ replayLiterals) kept origins partialShape blockMeta oldSpellings
  have caches := import_replay_close_backing openedRep growReplay packed live declarations
    kept rollbackCaches cacheData oldIdentity oldDeclared contextProgress context idle noClique
  let kClosed : Model.KM := { k.flushed with
    entries := k.flushed.entries ++ installed
    marks := importMark k .modOuter :: k.marks }
  let gClosed : RepGhost := ⟨postGhost.rows, (publicationMark :: g.marks).map EnterViewProof.clearMarkDeps⟩
  have ⟨closedRep, extra, growth, copies, domain⟩ :=
    import_close_accepted openedInv openedRep validMask openMarks innerToken installedOpen
      packed partialShape live caches (by simpa only [Model.KM.toK, List.map_append] using identity) rollbackMarks views
      safeReplay idle blocks current run.closeLegal run.closeModule
  change RepMPrePublish run.closed kClosed M gClosed openedCtr at closedRep
  have owned := import_close_owned_entries (kClosed := kClosed) hinv openedInv.2.2.1 openedInv.2.2.2.2.2.1
    rfl installedOpen
  have ⟨noUnowned, allChecked⟩ :=
    import_close_owned_checked (kClosed := kClosed) openedInv.2.2.2.1 rfl installedOpen
  have artifact := import_pack_matches run hmod closedRep packed growth imports.1 owned installedOpen
    installedLength (fun i h read => (handles i h read).1) declBounds nameBounds levelBounds
  have relocation : ∀ entry ∈ kClosed.entries, entry.owner = some M.index →
      ∀ row ∈ entry.rows, ∀ fixed ∈ Model.fixedNames, ¬ Model.IsCopyOf fixed row.name := by
    intro entry mem owner row inRow fixed inFixed
    have installedAt : entry ∈ installed := by
      rw [← owned]
      exact List.mem_filter.mpr ⟨mem, by simp [owner]⟩
    exact installedNoCopy entry installedAt row inRow fixed inFixed
  have clearMask : kClosed.masked = [] := by
    have viewOK := hinv.viewOK
    rw [openedInv.2.2.1] at viewOK
    exact viewOK
  have closedRoot : run.closed.root = run.replayed.root := by
    rw [closedRep.views.rootFlag, views.rootEq, openedInv.2.2.2.2.2.2.2]
  have candidates := transport_import_eq_candidates
    closedRoot extra.arenasBack domain extra.copyOfAgree copies eqCandidates
  obtain ⟨_, published⟩ := import_publish_closed run hmod closedRep extra hinv.artifactsClosed allChecked
    rfl clearMask rfl publicationToken artifact relocation fixedRoutes
    (fun _ _ found => by
      obtain ⟨r, mem, rfl, _⟩ := found
      exact import_close_owner_of_logical noUnowned mem) candidates
  simpa only [kClosed, gClosed, postGhost, Model.KM.flushed, List.length_append, provEq] using
    import_retained_counter hrep published rfl

private abbrev ImportError := error_ast.Error error.Diagnostic

private structure ImportOpenRun (s : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (iid : InputId) (rs : ReplyState) : Type where
  imports : parse.artifact.ResolvedImports
  start : parse.artifact.wire.Reader
  payload : parse.artifact.wire.Reader
  tag : parse.artifact.manifest.Provenance
  usedResolve : Cursor pureSignature
  restResolve : Cursor pureSignature
  openStart : ReplyState
  resolve : BodyRun (Twin.Body.Kernel.parse.artifact.Module.resolve_imports arg s)
    usedResolve restResolve (.Ok imports)
  resolveLegal : SimpleReplies pureSessionProgram.closures (some iid) rs usedResolve openStart
  reader : parse.artifact.wire.Reader.new bytes = .ok start
  manifest : parse.artifact.manifest.read start arg imports.modules.deref = .ok (.Ok tag, payload)

private theorem import_late_open
    {s opened : parse.Input} {arg : parse.artifact.Module} {bytes : Slice U8}
    {iid : InputId} {beginAt endAt : ReplyState} {used rest : Cursor pureSignature}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {M : Model.ModuleArg}
    {mcp : parse.artifact.ModuleCheckpoint}
    (rep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (inv : Model.KM.Inv k) (moduleArg : DenotesModuleArg s arg M)
    (counter : ctr = 0 ∨ ∃ v, (iid, v) ∈ beginAt.draws ∧ ctr ≤ v.val)
    (prepared : ImportOpenRun s arg bytes iid beginAt)
    (openedRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
      used rest (.Ok mcp, opened))
    (legal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart used endAt) :
    RepM s k g ctr ∧
      ∃ kOpen gOpen ctrOpen, OpenImportInv k kOpen M ∧
        (∃ inner outer : SavedMark, gOpen.marks = inner :: outer :: g.marks.map EnterViewProof.clearMarkDeps ∧
          inner.cp = mcp.module ∧ outer.cp = mcp.publication ∧
          ArenasExtend s outer.inpC ∧ outer.rowsC = g.rows) ∧
        RepM opened kOpen gOpen ctrOpen := by
  have ready := (open_module_artifact_ok_guards openedRun).1
  have healthy : k.failed = false := by
    cases failed : k.failed
    · rfl
    · simp only [failed, ↓reduceIte] at rep
      rw [rep.failed.1] at ready
      cases ready
  simp only [healthy, Bool.false_eq_true, ↓reduceIte] at rep
  have resolved := resolve_imports_twin_src (SimpleReplies.allLegal prepared.resolveLegal) prepared.resolve.truncate
  have direct := import_resolved_matches rep.views moduleArg resolved
  have safeCounter : ctr = 0 ∨ ∃ v, (iid, v) ∈ prepared.openStart.draws ∧ ctr ≤ v.val :=
    counter.imp id fun ⟨v, mem, lower⟩ => ⟨v, simpleReplies_draws_sub prepared.resolveLegal _ mem, lower⟩
  obtain ⟨kOpen, gOpen, ctrOpen, _, _, settledDecls, _⟩ :=
    import_open_module_artifact_sim rep inv moduleArg direct safeCounter legal openedRun
  obtain ⟨_, _, _, _, _, _, openedInv, marks, openedRep⟩ := settledDecls mcp rfl
  exact ⟨rep, kOpen, gOpen, ctrOpen, openedInv, marks, openedRep⟩

private inductive ImportLateFailureRun (s out : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (hash : Array U8 32#usize) (iid : InputId) (rs rs' : ReplyState) : Prop
  | replayRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (mcp : parse.artifact.ModuleCheckpoint) (opened failed : parse.Input)
      (err : ImportError) (status : core.result.Result Unit ImportError)
      (useOpen tailOpen useReplay tailReplay useRollback tailRollback : Cursor pureSignature)
      (openEnd replayEnd : ReplyState)
      (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        useOpen tailOpen (.Ok mcp, opened))
      (openLegal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart useOpen openEnd)
      (replayRun : BodyRun (Twin.Body.Kernel.parse.artifact.replay opened prepared.payload arg prepared.tag)
        useReplay tailReplay (.Err err, failed))
      (replayLegal : SimpleReplies pureSessionProgram.closures (some iid) openEnd useReplay replayEnd)
      (rollback : BodyRun (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact failed mcp)
        useRollback tailRollback (status, out))
      (rollbackLegal : SimpleReplies pureSessionProgram.closures (some iid) replayEnd useRollback rs')
  | closeRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (mcp : parse.artifact.ModuleCheckpoint) (opened replayed failed : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec (Array U8 32#usize × U32))
      (err : ImportError) (status : core.result.Result Unit ImportError)
      (useOpen tailOpen useReplay tailReplay useClose tailClose useRollback tailRollback : Cursor pureSignature)
      (openEnd replayEnd closeEnd : ReplyState)
      (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        useOpen tailOpen (.Ok mcp, opened))
      (openLegal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart useOpen openEnd)
      (replayRun : BodyRun (Twin.Body.Kernel.parse.artifact.replay opened prepared.payload arg prepared.tag)
        useReplay tailReplay (.Ok (rows, addresses), replayed))
      (replayLegal : SimpleReplies pureSessionProgram.closures (some iid) openEnd useReplay replayEnd)
      (closeRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed mcp.module)
        useClose tailClose (.Err err, failed))
      (closeLegal : SimpleReplies pureSessionProgram.closures (some iid) replayEnd useClose closeEnd)
      (rollback : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback failed mcp.publication)
        useRollback tailRollback (status, out))
      (rollbackLegal : SimpleReplies pureSessionProgram.closures (some iid) closeEnd useRollback rs')
  | publishRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (mcp : parse.artifact.ModuleCheckpoint) (opened replayed closed : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec (Array U8 32#usize × U32))
      (encoded : parse.artifact.InstalledRows) (rawName : alloc.sync.Arc Str)
      (registry : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed))
      (err : ImportError)
      (useOpen tailOpen useReplay tailReplay useClose tailClose usePack tailPack
        useInsert tailInsert usePublish tailPublish : Cursor pureSignature)
      (openEnd replayEnd closeEnd packEnd insertEnd : ReplyState)
      (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        useOpen tailOpen (.Ok mcp, opened))
      (openLegal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart useOpen openEnd)
      (replayRun : BodyRun (Twin.Body.Kernel.parse.artifact.replay opened prepared.payload arg prepared.tag)
        useReplay tailReplay (.Ok (rows, addresses), replayed))
      (replayLegal : SimpleReplies pureSessionProgram.closures (some iid) openEnd useReplay replayEnd)
      (closeRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed mcp.module)
        useClose tailClose (.Ok (), closed))
      (closeLegal : SimpleReplies pureSessionProgram.closures (some iid) replayEnd useClose closeEnd)
      (packRun : BodyRun (Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned closed rows addresses.deref)
        usePack tailPack encoded)
      (packLegal : SimpleReplies pureSessionProgram.closures (some iid) closeEnd usePack packEnd)
      (ownsName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from arg.name = .ok rawName)
      (insertRun : BodyRun
        (Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3
          closed.views.artifacts arg.index
          (alloc.sync.Arc.new ⟨rawName, hash, arg.toolchain, prepared.tag, prepared.imports.direct, encoded⟩))
        useInsert tailInsert registry)
      (insertLegal : SimpleReplies pureSessionProgram.closures (some iid) packEnd useInsert insertEnd)
      (published : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
        { closed with views := { closed.views with artifacts := registry } } mcp.publication)
        usePublish tailPublish (.Err err, out))
      (publishLegal : SimpleReplies pureSessionProgram.closures (some iid) insertEnd usePublish rs')

private inductive ImportFailureRun (s out : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (hash : Array U8 32#usize) (iid : InputId) (rs rs' : ReplyState) : Prop
  | beforeOpen (state : out = s)
  | openRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (err : ImportError) (use tail : Cursor pureSignature)
      (opened : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        use tail (.Err err, out))
      (replies : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart use rs')
  | afterOpen (late : ImportLateFailureRun s out arg bytes hash iid rs rs')

private theorem import_failure_run {s out : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {hash : Array U8 32#usize} {err : ImportError}
    {iid : InputId} {rs rs' : ReplyState} {used rest : Cursor pureSignature}
    (replies : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (ran : BodyRun (Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact s arg bytes hash)
      used rest (.Err err, out)) : ImportFailureRun s out arg bytes hash iid rs rs' := by
  rw [Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact.eq_body,
    Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L046_0.eq_body] at ran
  obtain ⟨actual, hashAt, hashing⟩ := BodyRun.lift_bind ran
  obtain ⟨marked, compared, checked⟩ := BodyRun.lift_bind hashing
  by_cases differs : marked = true
  · rw [dite_eq_left differs] at checked
    obtain ⟨e, _, result⟩ := bind_eq_ok (BodyRun.lift checked).1
    exact .beforeOpen (Prod.mk.inj (Result.ok_injective result)).2.symm
  · rw [dite_eq_right differs] at checked
    obtain ⟨status, resolveUsed, afterResolve, rfl, resolved, ran⟩ := BodyRun.bind checked
    obtain ⟨resolvedState, resolveReplies, replies⟩ := SimpleReplies.split replies
    cases status with
    | Err _ =>
      exact .beforeOpen (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).2.symm
    | Ok imports =>
      obtain ⟨start, reader, ran⟩ := BodyRun.lift_bind ran
      obtain ⟨⟨rManifest, payload⟩, manifest, ran⟩ := BodyRun.lift_bind ran
      cases rManifest with
      | Err _ => exact .beforeOpen (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).2.symm
      | Ok prov =>
        let prep : ImportOpenRun s arg bytes iid rs :=
          ⟨imports, start, payload, prov, resolveUsed, _, resolvedState, resolved, resolveReplies, reader, manifest⟩
        obtain ⟨⟨rOpen, opened⟩, openUsed, afterOpen, rfl, opening, ran⟩ := BodyRun.bind ran
        obtain ⟨openedState, openReplies, replies⟩ := SimpleReplies.split replies
        cases rOpen with
        | Err e =>
          have ⟨eq, empty⟩ := BodyRun.lift ran
          have same : opened = out := (Prod.mk.inj (Result.ok_injective eq)).2
          subst opened
          subst afterOpen
          cases replies
          exact .openRefused prep e _ _ opening openReplies
        | Ok checkpoint =>
          obtain ⟨⟨rReplay, replayed⟩, replayUsed, afterReplay, rfl, replay, ran⟩ := BodyRun.bind ran
          obtain ⟨replayState, replayReplies, replies⟩ := SimpleReplies.split replies
          cases rReplay with
          | Err e =>
            obtain ⟨⟨status, undone⟩, rollbackUsed, afterRollback, rfl, rollback, finish⟩ := BodyRun.bind ran
            obtain ⟨rollbackState, rollbackReplies, replies⟩ := SimpleReplies.split replies
            cases status <;>
              (have ⟨eq, empty⟩ := BodyRun.lift finish
               have same : undone = out := (Prod.mk.inj (Result.ok_injective eq)).2
               subst undone
               subst afterRollback
               cases replies
               exact .afterOpen (.replayRefused prep checkpoint _ _ e _ _ _ _ _ _ _ _ _ opening openReplies
                 replay replayReplies rollback rollbackReplies))
          | Ok decoded =>
            obtain ⟨rows, addresses⟩ := decoded
            obtain ⟨⟨rClose, closed⟩, closeUsed, afterClose, rfl, close, ran⟩ := BodyRun.bind ran
            obtain ⟨closeState, closeReplies, replies⟩ := SimpleReplies.split replies
            cases rClose with
            | Err e =>
              obtain ⟨⟨status, undone⟩, rollbackUsed, afterRollback, rfl, rollback, finish⟩ := BodyRun.bind ran
              obtain ⟨rollbackState, rollbackReplies, replies⟩ := SimpleReplies.split replies
              cases status <;>
                (have ⟨eq, empty⟩ := BodyRun.lift finish
                 have same : undone = out := (Prod.mk.inj (Result.ok_injective eq)).2
                 subst undone
                 subst afterRollback
                 cases replies
                 exact .afterOpen (.closeRefused prep checkpoint _ _ _ rows addresses e _ _ _ _ _ _ _ _ _ _ _ _
                   opening openReplies replay replayReplies close closeReplies rollback rollbackReplies))
            | Ok done =>
              cases done
              obtain ⟨packed, packUsed, afterPack, rfl, pack, ran⟩ := BodyRun.bind ran
              obtain ⟨packState, packReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨ownedName, madeName, ran⟩ := BodyRun.lift_bind ran
              obtain ⟨witness, arc, ran⟩ := BodyRun.lift_bind ran
              simp only [lift, Result.ok.injEq] at arc
              subst witness
              obtain ⟨registry, insertUsed, afterInsert, rfl, insert, ran⟩ := BodyRun.bind ran
              obtain ⟨insertState, insertReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨⟨rPublish, published⟩, publish, ran⟩ := BodyRun.bind_lift ran
              cases rPublish with
              | Err e =>
                have same : published = out := (Prod.mk.inj (Result.ok_injective ran)).2
                subst published
                exact .afterOpen (.publishRefused prep checkpoint _ _ _ rows addresses packed ownedName registry e
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  opening openReplies replay replayReplies close closeReplies pack packReplies madeName
                  insert insertReplies publish replies)
              | Ok u => cases (Prod.mk.inj (Result.ok_injective ran)).1

private theorem import_open_refusal_model
    {s s' : parse.Input} {k k' : Model.KM} {g g' : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {bytes : List UInt8} {hash : Model.Digest}
    (quot : QuotEqNameM6 k)
    (healthy : k.failed = false)
    (growth : ArenasExtend s s')
    (marks : g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps)
    (outcome : k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed))
    (rep : if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) :
    ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      Model.KM.Step MultiProcess.blake3 k (.importModule M bytes hash) .err k' ∧
      (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  refine ⟨growth, ?_, marks, ?_, rep⟩
  · rcases outcome with rfl | rfl | ⟨_, rfl⟩
    · exact quot
    · exact quot
    · intro e found row contains q fam eqName kind
      obtain ⟨before, member, rfl⟩ := List.mem_map.mp found
      exact quot before member row contains q fam eqName kind
  · rcases outcome with rfl | rfl | ⟨flushed, rfl⟩
    · exact .importModuleRefusedBefore
    · exact .importModuleRefusedInFlush
    · exact .importModuleRefusedAfter healthy flushed


private theorem import_open_poisoned_same {s out : parse.Input}
    {arg : parse.artifact.Module} {imports : parse.artifact.ResolvedImports}
    {err : ImportError} {used rest : Cursor pureSignature}
    (failed : s.transaction_failed = true)
    (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg imports)
      used rest (.Err err, out)) : out = s := by
  rw [Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at openRun
  obtain ⟨result, ready, openRun⟩ := BodyRun.lift_bind openRun
  unfold parse.transaction.Input.transaction_ready at ready
  simp only [failed, ↓reduceIte] at ready
  obtain ⟨diag, _, ready⟩ := bind_eq_ok ready
  cases Result.ok_injective ready
  exact (Prod.mk.inj (Result.ok_injective (BodyRun.lift openRun).1)).2.symm

private theorem import_open_refused_of_frame
    {s out : parse.Input} {arg : parse.artifact.Module}
    {M : Model.ModuleArg} {imports : parse.artifact.ResolvedImports} {k : Model.KM}
    {bytes : List UInt8} {hash : Model.Digest} {g : RepGhost} {ctr : Nat}
    {err : ImportError} {used rest : Cursor pureSignature}
    (rep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (quot : QuotEqNameM6 k)
    (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg imports)
      used rest (.Err err, out))
    (recover : RepM s k g ctr → ∃ k' g',
      ArenasExtend s out ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
      (if k'.failed then RepMFailed out k' g' ctr else RepM out k' g' ctr)) :
    ∃ k' g', ArenasExtend s out ∧ QuotEqNameM6 k' ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      Model.KM.Step MultiProcess.blake3 k (.importModule M bytes hash) .err k' ∧
      (if k'.failed then RepMFailed out k' g' ctr else RepM out k' g' ctr) := by
  cases healthy : k.failed
  · have ready : RepM s k g ctr := by simpa only [healthy, Bool.false_eq_true, ↓reduceIte] using rep
    obtain ⟨k', g', growth, marks, outcome, represented⟩ := recover ready
    exact ⟨k', g', import_open_refusal_model quot healthy growth marks outcome represented⟩
  · have poisoned : RepMFailed s k g ctr := by simpa only [healthy, ↓reduceIte] using rep
    have same := import_open_poisoned_same poisoned.failed.1 openRun
    subst out
    exact ⟨k, g, .refl _, quot, .inl rfl, .importModuleRefusedBefore, rep⟩


end

/-- Full `import_module_artifact` simulation over `BodyRun` and `SimpleReplies`, combining
`import_realizes` (R) with the DAG writer's certified `SectionOf kW MW σ` and
`Model.Module.ImportSound` (`deps_correspond` + `renaming_of_partial` + `import_entries_valid`) to
step `KM.Step.importModule` on `.Ok` (producing the renaming `φ` and preserving `QuotEqNameM6`),
while covering `.Err` on arbitrary inputs (including poisoned `k.failed = true`, bad bytes, hash
mismatches, or uncertified sections) with no writer-certification premise. -/
theorem import_module_artifact_sim
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    {secOfHash : Model.Digest → Option Model.ASection}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hcertR : Model.ArtifactsCertified secOfHash k)
    (hmod : DenotesModuleArg s rawMod M)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s rawMod rawBytes rawHash) used rest (r, s')) :
    (∀ prov (kW : Model.KM) (MW : Model.ModuleArg) (σ : Model.ASection),
      r = .Ok prov →
      Model.KM.Inv kW → kW.isRoot = false → QuotEqNameM6 kW → Model.ArtifactsCertified secOfHash kW →
      (∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true) →
      (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) →
      Model.SectionOf kW MW σ →
      MultiProcess.blake3 (MultiProcess.bytesOfU8List rawBytes.val) = MultiProcess.digestOfArray rawHash →
      Model.Encodes σ (MultiProcess.bytesOfU8List rawBytes.val) →
      secOfHash (MultiProcess.digestOfArray rawHash) = some σ →
      ∃ (φ : Model.Renaming) (k' : Model.KM) (g' : RepGhost),
        let new := (kW.entries.filter (·.owner == some MW.index)).map
          (Model.MEntry.renameForImport φ M.index)
        k' = { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, MultiProcess.digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
        Model.KM.Step MultiProcess.blake3 k (.importModule M (MultiProcess.bytesOfU8List rawBytes.val) (MultiProcess.digestOfArray rawHash))
          .ok k' ∧
        RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ (k' : Model.KM) (g' : RepGhost),
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        Model.KM.Step MultiProcess.blake3 k (.importModule M (MultiProcess.bytesOfU8List rawBytes.val) (MultiProcess.digestOfArray rawHash))
          .err k' ∧
        if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  constructor
  · intro prov kW MW σ returned invW notRootW quotW certW checkedW closureW sectionW
      hash encoding _certified
    subst r
    obtain ⟨ready, current, noUnowned⟩ := import_ok_guards hq hrun
    have healthy : k.failed = false := by
      cases failed : k.failed
      · rfl
      · simp only [failed, ↓reduceIte] at hrep
        rw [hrep.failed.1] at ready
        cases ready
    simp only [healthy, Bool.false_eq_true, ↓reduceIte] at hrep
    have inactive := hrep.views.viewMatch.1.mp current
    have owned := hrep.views.ownersMatch.1.mp noUnowned
    obtain ⟨ν, decoded, postGhost, _, flushed, refs, realized, noncopy, growth, marks, publish⟩ :=
      import_realizes hrep hinv hmod hctr hq encoding hrun
    obtain ⟨φ, installed, identities, safe, quot, step⟩ :=
      certified_import_entries hinv invW hquot quotW notRootW hcertR certW checkedW closureW sectionW
        healthy inactive owned flushed hash encoding refs realized noncopy
    exact ⟨φ, _, postGhost, rfl, growth, quot, marks, step, publish _ installed identities safe⟩
  · intro err result
    subst r
    cases import_failure_run hq hrun with
    | beforeOpen same =>
      subst s'
      exact ⟨k, g, ArenasExtend.refl _, hquot, Or.inl rfl, .importModuleRefusedBefore, hrep⟩
    | openRefused prep refusal usedOpen restOpen openRun openReplies =>
      apply import_open_refused_of_frame hrep hquot openRun
      intro ready
      have resolved := resolve_imports_twin_src (SimpleReplies.allLegal prep.resolveLegal) prep.resolve.truncate
      have direct := import_resolved_matches ready.views hmod resolved
      have safeCounter : ctr = 0 ∨ ∃ v, (iid, v) ∈ prep.openStart.draws ∧ ctr ≤ v.val :=
        hctr.imp id fun ⟨v, mem, lower⟩ => ⟨v, simpleReplies_draws_sub prep.resolveLegal _ mem, lower⟩
      obtain ⟨k', g', ctr', _, grow, _, refused⟩ :=
        import_open_module_artifact_sim ready hinv hmod direct safeCounter openReplies openRun
      obtain ⟨rfl, marks, outcome, rep⟩ := refused refusal rfl
      exact ⟨k', g', grow, marks, outcome, rep⟩
    | afterOpen late =>
      cases late with
      | replayRefused prep mcp opened failed replayError status
          useOpen tailOpen useReplay tailReplay useRollback tailRollback openEnd replayEnd
          openRun openLegal replayRun replayLegal rollback rollbackLegal =>
        obtain ⟨hrep, kOpen, gOpen, ctrOpen, openInv,
          ⟨inner, outer, shape, innerToken, outerToken, savedGrow, savedRows⟩, openRep⟩ :=
          import_late_open hrep hinv hmod hctr prep openRun openLegal
        have rollbackInput : failed.transaction = opened.transaction ∧ failed.views.«local».flat = none ∧
            ∃ rows, RepPacked failed rows ∧ RepMarksM failed kOpen { gOpen with rows } ctrOpen ∧
              RepCachesFailed failed := by
          rcases import_replay_failed_block_frame_run (cfgAt := fun _ => (⟨0#u64, ()⟩ : limits.Config)) openInv openRep
              (SimpleReplies.allLegal replayLegal) replayRun.truncate with ⟨source, localFlat⟩ | frame
          · obtain ⟨_, transaction, _, _, rows, packed, marks, caches⟩ :=
              import_replay_err_frame openRep openInv source
            exact ⟨transaction, localFlat, rows, packed, marks, caches⟩
          · exact frame
        obtain ⟨transaction, -, _, packed, marks, caches⟩ := rollbackInput
        rw [Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact.eq_body] at rollback
        obtain ⟨⟨undoStatus, middle⟩, _, _, split, undoIn, undoOut⟩ := BodyRun.bind rollback
        rw [split] at rollbackLegal
        obtain ⟨_, repliesIn, repliesOut⟩ := SimpleReplies.split rollbackLegal
        have undo := import_rollback_pair_source openInv openRep shape innerToken outerToken
          packed marks (SimpleReplies.allLegal repliesIn) (SimpleReplies.allLegal repliesOut)
          undoIn (fun returned => by simpa only [returned] using undoOut)
        obtain ⟨_, growth, quot, step, restored⟩ :=
          import_rollback_refused_step hrep hquot openInv openRep shape innerToken outerToken
            savedGrow savedRows transaction packed marks caches undo
        exact ⟨k.flushed, _, growth, quot, Or.inr rfl, step, by
          simp only [restored.notFailed.2, Bool.false_eq_true, ↓reduceIte]
          exact restored⟩
      | closeRefused prep mcp opened replayed failed rows addresses closeError status
          useOpen tailOpen useReplay tailReplay useClose tailClose useRollback tailRollback openEnd replayEnd closeEnd
          openRun openLegal replayRun replayLegal closeRun closeLegal rollback rollbackLegal =>
        obtain ⟨hrep, kOpen, gOpen, ctrOpen, openInv,
          ⟨inner, outer, shape, innerToken, outerToken, savedGrow, savedRows⟩, openRep⟩ :=
          import_late_open hrep hinv hmod hctr prep openRun openLegal
        obtain ⟨⟨_, replaySource⟩, -⟩ :=
          import_replay_success_src openRep _ _ _ _ (SimpleReplies.allLegal replayLegal) replayRun.truncate
        obtain ⟨call⟩ := Layered.Check.ModuleCodec.replay_binds replaySource
        obtain ⟨_, _, _, _, _, packed, marks, caches, _, _, _, _⟩ :=
          import_replay_success_frame openRep openInv replaySource
        obtain ⟨readyReplay, noClique, idle, _, _⟩ := import_replay_close_fields openInv openRep call
        obtain ⟨_, growth, quot, step, restored⟩ :=
          import_refused_inner_commit hrep hquot openInv openRep shape innerToken outerToken
            savedGrow savedRows packed marks caches readyReplay idle noClique
            closeRun closeLegal rollback rollbackLegal
        have modelReady := restored.notFailed.2
        exact ⟨k.flushed, _, growth, quot, Or.inr rfl, step, by
          simp only [modelReady, Bool.false_eq_true, ↓reduceIte]
          exact restored⟩
      | publishRefused prep mcp opened replayed closed rows addresses encoded rawName registry err
          useOpen tailOpen useReplay tailReplay useClose tailClose usePack tailPack
          useInsert tailInsert usePublish tailPublish openEnd replayEnd closeEnd packEnd insertEnd
          openRun openLegal replayRun replayLegal closeRun closeLegal packRun packLegal ownsName
          insertRun insertLegal publishRun publishLegal =>
        obtain ⟨hrep, kOpen, gOpen, ctrOpen, openInv,
          ⟨inner, outer, shape, innerToken, outerToken, _, _⟩, openRep⟩ :=
          import_late_open hrep hinv hmod hctr prep openRun openLegal
        obtain ⟨_, replaySource⟩ := (import_replay_success_src openRep _ _ _ _
          (SimpleReplies.allLegal replayLegal) replayRun.truncate).1
        obtain ⟨call⟩ := Layered.Check.ModuleCodec.replay_binds replaySource
        obtain ⟨_, _, _, _, _, _, marks, _, _, _, _, _⟩ :=
          import_replay_success_frame openRep openInv replaySource
        obtain ⟨readyReplay, noClique, idle, _, _⟩ := import_replay_close_fields openInv openRep call
        obtain ⟨owner, parent, inactiveMark⟩ :=
          import_open_checkpoint_ready openInv openRep marks shape innerToken outerToken
        have closedPost := import_accepted_commit_storage owner readyReplay idle noClique closeRun
        have impossible := import_publication_quiet_success
          (s := { closed with views := { closed.views with artifacts := registry } }) (closedPost.transaction.trans parent)
          closedPost.healthy closedPost.empty closedPost.complete (closedPost.inactive inactiveMark) publishRun
        cases impossible



end Layered.Stateful
