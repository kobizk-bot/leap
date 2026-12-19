import Layered.Check.MapJournal
import Layered.Check.DeclarationCount
import Layered.Check.ModulePublicationCursor
import Layered.Check.ModulePayloadReads
import Layered.Check.ModuleClosure
import Layered.Check.InstallUninterpreted
import Layered.Check.EnvTransaction
import Layered.Check.PackageContext

/-! # Declaration map updates while publishing a decoded block -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.EndStatement (arenaLen lookupDeclInMap)

namespace Layered.Check.ModuleCodec

/-- Look up a newly installed row, falling back to the predecessor map for
keys outside the decoded block. -/
def installedByKey (declarations : List env.Decl) (prior : U32 → Option env.Decl) : U32 → Option env.Decl :=
  fun key => (declarations.find? (fun row => row.name == key)).orElse (fun _ => prior key)

theorem installedByKey_append (first last : List env.Decl) (prior : U32 → Option env.Decl) :
    installedByKey (first ++ last) prior = installedByKey first (installedByKey last prior) := by
  funext key
  simp only [installedByKey, List.find?_append]
  cases first.find? (fun row => row.name == key) <;> rfl

private theorem installedByKey_singleton (row : env.Decl) (prior : U32 → Option env.Decl) :
    installedByKey [row] prior = Function.update prior row.name (some row) := by
  funext key
  by_cases same : key = row.name
  · subst key
    simp [installedByKey]
  · have different : row.name ≠ key := Ne.symm same
    simp [installedByKey, different, Function.update_of_ne same]

theorem installedByKey_reverse {declarations : List env.Decl} (prior : U32 → Option env.Decl)
    (distinct : (declarations.map (·.name)).Nodup) :
    installedByKey declarations.reverse prior = installedByKey declarations prior := by
  induction declarations generalizing prior with
  | nil => rfl
  | cons row rest ih =>
    have keys := List.nodup_cons.mp distinct
    rw [List.reverse_cons, installedByKey_append, ih _ keys.2, installedByKey_singleton]
    rw [show row :: rest = [row] ++ rest from rfl, installedByKey_append, installedByKey_singleton]
    funext key
    by_cases same : key = row.name
    · subst key
      have vacant : rest.find? (fun old => old.name == row.name) = none := by
        apply List.find?_eq_none.mpr
        intro old present equal
        apply keys.1
        have presentKey : old.name ∈ rest.map (·.name) := List.mem_map_of_mem present
        rwa [beq_iff_eq.mp equal] at presentKey
      simp [installedByKey, vacant]
    · simp [installedByKey, Function.update_of_ne same]

private theorem register_artifact_keeps_env {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = Result.ok after) :
    after.env = before.env := by
  rw [register_artifact_keeps_input call]

private abbrev InsertReturn :=
  (parse.Input × parse.artifact.wire.Reader) ⊕
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)

private def insertRowsResult (input : parse.Input) (prior : U32 → Option env.Decl) (declarations : List env.Decl) :
    InsertReturn → Prop
  | .inl (out, _) =>
      EnvRows out.env (installedByKey declarations prior) ∧
      (∀ row ∈ declarations, prior row.name = none) ∧
      moduleViewFields out.views = moduleViewFields input.views ∧ envNameFields out.env = envNameFields input.env ∧
      DeclCountGrowth input.env out.env declarations.length
  | .inr _ => True

private theorem register_decoded_rows {directory : parse.artifact.decls.Directory}
    {reader : parse.artifact.wire.Reader} {start : Usize} :
    ∀ declarations input index returned prior,
      EnvRows input.env prior →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        Result.ok returned →
      insertRowsResult input prior declarations.val returned := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index returned prior before call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨restEq, itemEq⟩ := vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp itemEq.symm
    simp only [insertRowsResult, empty]
    exact ⟨before, by simp, trivial, trivial, DeclCountGrowth.empty input.env⟩
  | some row =>
    obtain ⟨⟨status, insertedInput⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      trivial
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨display, _, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      obtain ⟨keyFree, wrote, names, nameMap, nameKeys, nameIntern⟩ :=
        env_insert_rows before (insert_decl_env inserted)
      obtain ⟨hrec, _⟩ := insert_decl_frame inserted
      have namesAt : envNameFields next.env = envNameFields input.env := by
        rw [register_artifact_keeps_env registered]
        simp only [envNameFields, names, nameMap, nameKeys, nameIntern]
      have ready : EnvRows next.env (Function.update prior row.name (some row)) := by
        rw [register_artifact_keeps_env registered]
        exact wrote
      have following := ih rest next (index.wrapping_add 1#usize) returned _ ready call
      cases returned with
      | inr _ => trivial
      | inl complete =>
        rcases complete with ⟨out, tail⟩
        obtain ⟨post, fresh, maskKept, namesKept, countGrowth⟩ := following
        have registeredMask : moduleViewFields next.views = moduleViewFields input.views := by
          rw [register_artifact_keeps_view_fields (before := insertedInput) registered, hrec]
        obtain ⟨preceding, listEq⟩ := List.getLast?_eq_some_iff.mp itemEq.symm
        have restList : rest.val = preceding := by simp [restEq, listEq]
        refine ⟨?_, ?_, maskKept.trans registeredMask, namesKept.trans namesAt, ?_⟩
        · rw [restList] at post
          rw [listEq, installedByKey_append, installedByKey_singleton]
          exact post
        · intro member included
          rw [listEq, List.mem_append] at included
          rcases included with earlier | last
          · have free := fresh member (restList.symm ▸ earlier)
            by_cases same : member.name = row.name
            · simp [same] at free
            · simpa only [Function.update_of_ne same] using free
          · have : member = row := by simpa using last
            subst member
            exact keyFree
        · have first : DeclCountGrowth input.env next.env 1 := by
            rw [register_artifact_keeps_env registered]
            exact DeclCountGrowth.insert before keyFree (insert_decl_env inserted)
          rw [listEq, List.length_append, ← restList, List.length_singleton, Nat.add_comm]
          exact first.trans countGrowth

/-- The ordinary publication loop preserves all earlier declaration lookups and
installs the decoded rows at their reserved keys. -/
theorem insert_registration_rows {directory : parse.artifact.decls.Directory}
    {reader tail : parse.artifact.wire.Reader} {start index : Usize}
    {input output : parse.Input} {declarations : alloc.vec.Vec env.Decl} {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior)
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
      Result.ok (.inl (output, tail))) :
    EnvRows output.env (installedByKey declarations.val prior) ∧
    (∀ row ∈ declarations.val, prior row.name = none) ∧
    moduleViewFields output.views = moduleViewFields input.views ∧ envNameFields output.env = envNameFields input.env ∧
      DeclCountGrowth input.env output.env declarations.val.length :=
  register_decoded_rows declarations input index _ prior before call

private theorem installedByKey_reverse_fold (rows : List env.Decl) (prior : U32 → Option env.Decl) :
    rows.foldl (fun (table : U32 → Option env.Decl) row => Function.update table row.name (some row)) prior =
      installedByKey rows.reverse prior := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, installedByKey_append, installedByKey_singleton]

private theorem rechecked_definitions {rows : List env.Decl} {defs : List (env.Decl × U32)}
    (operands : List.Forall₂ RecheckedDefinition rows defs) :
    defs.map Prod.fst = rows ∧ ∀ (pair : env.Decl × U32), pair ∈ defs →
      ∃ hints, pair.1.kind = .Definition pair.2 hints := by
  induction operands with
  | nil => simp
  | @cons row pair rows defs binding rest ih =>
    obtain ⟨eq, value⟩ := binding
    refine ⟨by simp only [List.map_cons, eq, ih.1], ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | earlier
    · rwa [eq]
    · exact ih.2 _ earlier

private theorem mutual_insert_rows {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input output prior,
      parse.Input.mutual_definitions_loop0_loop0 iter input names scope = Result.ok (.inl output) →
      EnvRows input.env prior →
      EnvRows output.env (installedByKey (iter.val.map Prod.fst).reverse prior) ∧ output.views = input.views ∧ output.t = input.t ∧
      replayControlFields output = replayControlFields input ∧ envNameFields output.env = envNameFields input.env ∧
      DeclCountGrowth input.env output.env iter.val.length := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input output prior call rows
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, _⟩, rfl, order⟩
  · cases Result.ok_injective call
    rw [empty]
    exact ⟨rows, rfl, rfl, rfl, rfl, DeclCountGrowth.empty input.env⟩
  · obtain ⟨⟨status, insertedInput⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ => cases Result.ok_injective call
    | Ok _ =>
      simp only [lift, bind_ok] at call
      obtain ⟨fresh, next, names, nameMap, nameKeys, nameIntern⟩ :=
        env_insert_rows rows (insert_decl_env inserted)
      obtain ⟨hrec, _⟩ := insert_decl_frame inserted
      obtain ⟨final, kept, terms, work, finalNames, countGrowth⟩ := ih rest _ output _ call next
      have namesAt : envNameFields insertedInput.env = envNameFields input.env := by
        simp only [envNameFields, names, nameMap, nameKeys, nameIntern]
      rw [order, List.map_cons, List.reverse_cons, installedByKey_append, installedByKey_singleton]
      refine ⟨final, kept.trans (by rw [hrec]), terms.trans (by rw [hrec]),
        work.trans (by rw [hrec]), finalNames.trans namesAt, ?_⟩
      rw [List.length_cons, Nat.add_comm _ 1]
      exact (DeclCountGrowth.insert rows fresh (insert_decl_env inserted)).trans countGrowth

private theorem mutual_check_rows {decls : alloc.vec.Vec (env.Decl × U32)}
    {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ input iter output prior result,
      parse.Input.mutual_definitions_loop0 input decls names scope iter = Result.ok result →
      (result = .inr output ∨ result = .inl (.Ok (), output)) →
      EnvRows input.env prior →
      (∀ pair ∈ sliceRest iter, ∃ hints, pair.1.kind = .Definition pair.2 hints) →
      EnvRows output.env (installedByKey (decls.val.map Prod.fst).reverse prior) ∧ output.views = input.views ∧ output.t = input.t ∧
      replayControlFields output = replayControlFields input ∧ envNameFields output.env = envNameFields input.env ∧
      DeclCountGrowth input.env output.env decls.val.length := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih input iter output prior result call success rows definitions
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨step, checked, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨iter, began, checked⟩ := bind_eq_ok checked
    obtain ⟨inserted, write, checked⟩ := bind_eq_ok checked
    cases inserted with
    | inr _ =>
      cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      rcases success with impossible | left
      · cases impossible
      · exact (mutual_insert_loop_err names scope _ _ _ write output (congrArg Sum.inr (Sum.inl.inj left))).elim
    | inl next =>
      cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      rcases success with right | impossible
      · cases right
        have contents : iter.val = decls.val := by
          unfold alloc.vec.IntoIteratorVec.into_iter at began
          cases Result.ok_injective began
          rfl
        simpa only [contents] using mutual_insert_rows iter input _ prior write rows
      · cases impossible
  | some member =>
    obtain ⟨head, remainder⟩ := slice_next_rest popped
    have bound : member ∈ sliceRest iter := List.mem_of_head? head.symm
    obtain ⟨hints, defKind⟩ := definitions member bound
    have restDefs : ∀ pair ∈ sliceRest rest, ∃ hints, pair.1.kind = .Definition pair.2 hints := by
      intro pair present
      rw [remainder] at present
      exact definitions pair (List.mem_of_mem_tail present)
    obtain ⟨row, term⟩ := member
    cases step with
    | inl rejected =>
      have bad : rejected.1 ≠ .Ok () := by
        unwind checked
        all_goals first
          | (cases Result.ok_injective checked; intro both; cases both)
          | cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      rcases success with impossible | left
      · cases impossible
      · exact (bad (congrArg Prod.fst (Sum.inl.inj left))).elim
    | inr step =>
      cases step with
      | inr _ =>
        unwind checked
        all_goals cases Result.ok_injective checked
      | inl state =>
        obtain ⟨next, nextDecls, nextNames, nextScope, nextIter⟩ := state
        have same : next.env = input.env ∧ next.views = input.views ∧ next.t = input.t ∧
            replayControlFields next = replayControlFields input ∧ nextDecls = decls ∧ nextNames = names ∧ nextScope = scope ∧ nextIter = rest := by
          unwind checked using [check_uninterpreted_expr_sp]
          all_goals (cases Result.ok_injective checked)
          have frame : SPOnly _ input := SPOnly.trans (by assumption) (by assumption)
          obtain ⟨_, nextAt⟩ := frame
          refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
          · simpa only [] using congrArg parse.Input.env nextAt
          · simpa only [] using congrArg parse.Input.views nextAt
          · have termFrame := congrArg parse.Input.t nextAt
            simp only [] at termFrame
            simp only []
            rw [← termFrame]
            exact builtins_validate_definition_eq defKind (by assumption)
          · simpa only [] using congrArg replayControlFields nextAt
        obtain ⟨sameEnv, sameViews, sameTerms, sameWork, declsEq, namesEq, scopeEq, iterEq⟩ := same
        have nextRows : EnvRows next.env prior := sameEnv.symm ▸ rows
        simp only [declsEq, namesEq, scopeEq, iterEq] at call
        obtain ⟨outRows, views, terms, work, names, countGrowth⟩ := ih _ _ _ _ _ call success nextRows restDefs
        exact ⟨outRows, views.trans sameViews, terms.trans sameTerms, work.trans sameWork,
          names.trans (congrArg envNameFields sameEnv), sameEnv ▸ countGrowth⟩

private theorem mutual_definitions_rows {input output : parse.Input} {defs : alloc.vec.Vec (env.Decl × U32)}
    {prior : U32 → Option env.Decl} (before : EnvRows input.env prior)
    (definitions : ∀ pair ∈ defs.val, ∃ hints, pair.1.kind = .Definition pair.2 hints)
    (call : parse.Input.mutual_definitions input defs = Result.ok (.Ok (), output)) :
    EnvRows output.env (installedByKey (defs.val.map Prod.fst).reverse prior) ∧ output.views = input.views ∧ output.t = input.t ∧
      replayControlFields output = replayControlFields input ∧ envNameFields output.env = envNameFields input.env ∧
      DeclCountGrowth input.env output.env defs.val.length := by
  have atEntry : ∀ it, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global defs = Result.ok it →
      ∀ pair ∈ sliceRest it, ∃ hints, pair.1.kind = .Definition pair.2 hints := by
    intro it iterAt pair found
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at iterAt
    have initial : sliceRest it = defs.val := by
      unfold core.slice.Slice.iter at iterAt
      cases Result.ok_injective iterAt
      simp [sliceRest, alloc.vec.Vec.val]
    exact definitions pair (initial ▸ found)
  unfold parse.Input.mutual_definitions at call
  unwind call
  all_goals first
    | (cases Result.ok_injective call; exact mutual_check_rows _ _ _ _ _ (by assumption) (.inr rfl) before
         (atEntry _ (by assumption)))
    | (cases Result.ok_injective call; exact mutual_check_rows _ _ _ _ _ (by assumption) (.inl rfl) before
         (atEntry _ (by assumption)))
    | cases Result.ok_injective call

/-- At the recheck branch's actual mask, the installed declaration map uses the same
decoded rows as the ordinary insertion branch. Later restoration uses the checkpoint's saved rows. -/
theorem rechecked_registration_rows {input checked output : parse.Input}
    {declarations : alloc.vec.Vec env.Decl} {defs : alloc.vec.Vec (env.Decl × U32)}
    {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior)
    (operands : List.Forall₂ RecheckedDefinition declarations.val defs.val)
    (check : parse.Input.mutual_definitions input defs = Result.ok (.Ok (), checked))
    (published : output.env = checked.env) :
    EnvRows output.env (installedByKey declarations.val.reverse prior) ∧
    checked.views = input.views ∧ checked.t = input.t ∧ replayControlFields checked = replayControlFields input ∧
      envNameFields output.env = envNameFields input.env ∧
      DeclCountGrowth input.env output.env declarations.val.length := by
  obtain ⟨keys, definitions⟩ := rechecked_definitions operands
  obtain ⟨rows, views, terms, work, names, countGrowth⟩ := mutual_definitions_rows before definitions check
  rw [← keys, List.length_map, published]
  exact ⟨rows, views, terms, work, names, countGrowth⟩

/-- Insertion and masked rechecking agree on the decoded rows and preserve
the saved partial definitions and replay controls through registration. -/
theorem BlockPublication.rows_frame {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior)
    (distinct : (declarations.val.map (·.name)).Nodup) :
    EnvRows output.env (installedByKey declarations.val prior) ∧
    moduleViewFields output.views = moduleViewFields input.views ∧
      OwnerRegistrations (declarations.val.map env.Decl.name) input.views output.views ∧
      replayControlFields output = replayControlFields input ∧
      DeclCountGrowth input.env output.env declarations.val.length := by
  cases publication with
  | @inserted directory checked count reversed order kept saved _ _ work owners call =>
    obtain ⟨rows, _, mask, _, countGrowth⟩ := insert_registration_rows (input := { checked with count }) (before.kept kept) call
    rw [order, installedByKey_reverse prior distinct] at rows
    change DeclCountGrowth checked.env output.env reversed.val.length at countGrowth
    simp only [DeclCountGrowth, kept.1, order, List.length_reverse] at countGrowth
    exact ⟨rows, mask.trans (congrArg moduleViewFields saved), saved ▸ owners, work, countGrowth⟩
  | rechecked _ _ operands check post saved owners _ work =>
    obtain ⟨rows, kept, _, controls, _, countGrowth⟩ := rechecked_registration_rows before operands check post
    rw [installedByKey_reverse prior distinct] at rows
    exact ⟨rows, saved.trans (congrArg moduleViewFields kept), kept ▸ owners, work.trans controls, countGrowth⟩

/-- The stored terms through a payload block are unchanged unless the actual
first declaration is checked as a quotient primitive. -/
theorem BlockPublication.preserves_terms {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior) {P : term.Terms → Prop} (entry : P input.t)
    (quotient : ∀ cfg row display checked, declarations.val[0]? = some row →
      quotientReplayedAt cfg input row display = Result.ok (.Ok (), checked) → P checked.t) : P output.t := by
  cases publication with
  | inserted _ _ _ checking terms _ _ _ =>
    rw [terms]
    rcases checking with rfl | ⟨cfg, row, display, selected, call⟩
    · exact entry
    · exact quotient cfg row display _ selected call
  | rechecked _ _ operands check post _ _ terms _ =>
    obtain ⟨_, _, checkedTerms, _⟩ := rechecked_registration_rows before operands check post
    rwa [terms, checkedTerms]

/-- The payload reader publishes blocks in directory order, retaining the
same mask across the complete sequence. -/
theorem PayloadBlocksRead.rows_frame {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead cfgAt imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior) (distinct : (declarations.flatten.map (·.name)).Nodup) :
    EnvRows output.env (installedByKey declarations.flatten prior) ∧
      moduleViewFields output.views = moduleViewFields input.views ∧
      OwnerRegistrations (declarations.flatten.map env.Decl.name) input.views output.views ∧
      replayControlFields output = replayControlFields input ∧
      DeclCountGrowth input.env output.env declarations.flatten.length := by
  induction trace generalizing prior with
  | nil => exact ⟨before, rfl, .nil, rfl, DeclCountGrowth.empty _⟩
  | @cons _ _ _ _ _ _ _ decoded _ complete _ _ rest _ _ _ _ _ _ _ decodedAt publication _ _ ih =>
    have parts : (decoded.map (·.name) ++ rest.flatten.map (·.name)).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    obtain ⟨afterHead, headMask, headOwners, headWork, headCount⟩ :=
      published.rows_frame before (by simpa only [decodedAt] using headKeys)
    rw [decodedAt] at afterHead headOwners headCount
    obtain ⟨afterRest, restMask, restOwners, restWork, restCount⟩ := ih afterHead restKeys
    refine ⟨?_, restMask.trans headMask, ?_, restWork.trans headWork, ?_⟩
    · rw [← installedByKey_reverse prior distinct, List.flatten_cons, List.reverse_append,
        installedByKey_append, installedByKey_reverse prior headKeys, installedByKey_reverse _ restKeys]
      exact afterRest
    · simpa only [List.flatten_cons, List.map_append] using headOwners.append restOwners

    · simpa only [List.flatten_cons, List.length_append] using headCount.trans restCount

/-- Replay appends the payload rows, retaining the open view and the host job queue. -/
theorem ReplayBinds.registration_frame
    {before after : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds before after reader arg tag rows addresses)
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.cfgAt call.imported.deref call.needs.deref rows call.directory
        0#usize 0#usize call.afterTerms call.termsTail declarations after call.finalTail ∧
      declarations.flatten.map (·.name) = rows.declarations.val ∧
      EnvRows after.env (installedByKey declarations.flatten prior) ∧
      moduleViewFields after.views = moduleViewFields before.views ∧
      OwnerRegistrations rows.declarations.val call.afterTerms.views after.views ∧
      replayControlFields after = replayControlFields before ∧
      DeclCountGrowth before.env after.env rows.declarations.val.length := by
  obtain ⟨decls, trace, order⟩ := call.payload_order
  obtain ⟨prepared, distinct⟩ := call.payload_prefix_fresh
  obtain ⟨installed, viewFields, registrations, work, countGrowth⟩ :=
    trace.rows_frame (table.kept prepared.1.1) (order.symm ▸ distinct)
  rw [order] at registrations
  have length := congrArg List.length order
  rw [List.length_map] at length
  have count : DeclCountGrowth before.env after.env rows.declarations.val.length := by
    intro size read bound
    rw [← length] at bound ⊢
    exact countGrowth size (by simpa only [prepared.1.1.1] using read) bound
  exact ⟨decls, trace, order, installed, viewFields.trans prepared.1.views, registrations,
    work.trans prepared.1.2.2.2.1, count⟩

private theorem replace_saved_row (arc : ArcGetMutLaw)
    {before after : env.Environment} {rows : U32 → Option env.Decl} {row : env.Decl}
    (envRows : EnvRows before rows)
    (replaced : env.Environment.replace_view_declaration before row = Result.ok after) :
    EnvRows after (Function.update rows row.name (some row)) ∧ envNameFields after = envNameFields before := by
  unfold env.Environment.replace_view_declaration at replaced
  obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨⟨label, next⟩, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨⟨map, back⟩, opened, replaced⟩ := bind_eq_ok replaced
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at replaced
  obtain ⟨newMap, updated, replaced⟩ := bind_eq_ok replaced
  cases Result.ok_injective replaced
  obtain ⟨rfl, written⟩ := arc_exclusive_mut_ok arc opened
  refine ⟨⟨fun key => ?_, fun key decl found => ?_, fun _ _ absent => ?_, fun _ _ absent => ?_,
    fun _ _ absent => ?_, fun _ _ absent => ?_, fun _ _ absent => ?_⟩, rfl⟩
  · change lookupDeclInMap (back newMap) key = _
    rw [written]
    unfold lookupDeclInMap
    rw [map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32 (f := id) (fun _ => rfl)
      lawfulEq_u32 updated key]
    by_cases same : key = row.name
    · subst key
      simp only [id_eq, ↓reduceIte, Function.update_self]
    · simp only [id_eq, same, ↓reduceIte, Function.update_of_ne same]
      exact envRows.map key
  · by_cases same : key = row.name
    · subst key
      simp at found
      rw [← found]
    · rw [Function.update_of_ne same] at found
      exact envRows.names key decl found
  all_goals cases absent

theorem add_module_loop_views {imports : Slice U32} {views : parse.views.ModuleViews}
    {module : U32} :
    ∀ closure parents i result,
      parse.views.ModuleViews.add_module_loop imports views module closure parents i = Result.ok (.inr result) →
      result.1 = views := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih closure parents i result call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨owner, _, call⟩ := bind_eq_ok call
    cases owner with
    | none =>
      dsimp only at call
      iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    | some _ =>
      dsimp only at call
      simp only [lift, bind_ok] at call
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      exact ih _ _ _ _ call
  · exact (congrArg Prod.fst (Sum.inr.inj (Result.ok_injective call))).symm

private theorem restore_rows_loop (arc : ArcGetMutLaw) (saved : List env.Decl)
    {before after : env.Environment} {rows : U32 → Option env.Decl}
    (envRows : EnvRows before rows)
    (restored : parse.views.ModuleViews.restore_partial_definitions_loop ⟨saved⟩ before = Result.ok after) :
    EnvRows after (saved.foldl (fun (map : U32 → Option env.Decl) row =>
      Function.update map row.name (some row)) rows) ∧ after.name_keys = before.name_keys := by
  induction saved generalizing before rows with
  | nil =>
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at restored
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at restored
    cases Result.ok_injective restored
    exact ⟨envRows, rfl⟩
  | cons row rest ih =>
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at restored
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at restored
    obtain ⟨next, replaced, iterated⟩ := bind_eq_ok restored
    obtain ⟨inserted, keys⟩ := replace_saved_row arc envRows replaced
    obtain ⟨final, kept⟩ := ih inserted iterated
    exact ⟨final, kept.trans (congrArg (fun f => f.2.2.1) keys)⟩

/-- The mask restoration replaces exactly the saved keys, in drain order. -/
theorem restore_partial_rows (arc : ArcGetMutLaw)
    {views afterViews : parse.views.ModuleViews} {before after : env.Environment}
    {rows : U32 → Option env.Decl} (table : EnvRows before rows)
    (restored : parse.views.ModuleViews.restore_partial_definitions views before = Result.ok (afterViews, after)) :
    EnvRows after (installedByKey views.partial_definitions.val.reverse rows) ∧
      after.name_keys = before.name_keys := by
  unfold parse.views.ModuleViews.restore_partial_definitions at restored
  obtain ⟨⟨iter, drained⟩, drainedAt, restored⟩ := bind_eq_ok restored
  have iterAt : iter = ⟨views.partial_definitions.val⟩ := by
    unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds at drainedAt
    simp only [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound, alloc.vec.Vec.len, bind_ok] at drainedAt
    split at drainedAt
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective drainedAt)
      simp
    · simp at drainedAt
  obtain ⟨final, loop, restored⟩ := bind_eq_ok restored
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective restored)
  obtain ⟨readback, keys⟩ := restore_rows_loop arc _ table (iterAt ▸ loop)
  rw [installedByKey_reverse_fold] at readback
  exact ⟨readback, keys⟩

end Layered.Check.ModuleCodec
