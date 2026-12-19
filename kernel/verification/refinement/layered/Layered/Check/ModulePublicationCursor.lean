import Layered.Check.ModuleDirectory
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.ModuleOwnerTrace
import Layered.Check.IntoDecl
import Layered.Check.PackageContext

/-! # The cursor across artifact block publication -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_index_val)

namespace Layered.Check.ModuleCodec

private abbrev Reader := parse.artifact.wire.Reader
private abbrev BlockReader := parse.artifact.decls.BlockReader
private abbrev Group := parse.artifact.decls.Group
private abbrev Directory := parse.artifact.decls.Directory

local macro "open_publication " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

local macro "reject_publication " h:ident : tactic => `(tactic|
  (repeat' first
    | solve | contradiction | cases Result.ok_injective $h:ident
    | (directory_next_bind $h
       obtain ⟨stepValue, stepAt, $h⟩ := bind_eq_ok $h)
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
    | split at $h:ident))

theorem register_artifact_keeps_view_fields {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = Result.ok after) :
    moduleViewFields after.views = moduleViewFields before.views := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨flag, views⟩, registered, call⟩ := bind_eq_ok call
  simp only [uncurry] at call
  have hv : after.views = views := by
    split at call
    · rw [(refresh_context_progress call).1]
    · cases Result.ok_injective call; rfl
  rw [hv]
  exact (register_view_fields registered).1

private theorem replayed_quotient_publication_frame {cfg : limits.Config} {input after : parse.Input} {row : env.Decl} {display : U32}
    (call : quotientReplayedAt cfg input row display = Result.ok (.Ok (), after)) :
    Layered.Check.DeclsKept input.env after.env ∧ after.views = input.views ∧ replayControlFields after = replayControlFields input := by
  unfold quotientReplayedAt at call
  cases kind : row.kind <;> simp only [kind] at call
  all_goals simp at call
  case Quot k =>
    simp only [lift, bind_ok] at call
    iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨primitive, _, call⟩ := bind_eq_ok call
    cases primitive with
    | Err _ =>
      dsimp only at call
      cases Result.ok_injective call
    | Ok _ =>
      dsimp only at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨family, _, call⟩ := bind_eq_ok call
        cases family with
        | Err _ =>
          dsimp only at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
        | Ok _ =>
          dsimp only at call
          iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨named, namesAt, call⟩ := bind_eq_ok call
          cases named with
          | inr stopped =>
            rcases stopped with ⟨status, endInput⟩
            have bad : ∃ e, status = .Err e := by
              split at namesAt
              · iterate 2 obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                obtain ⟨member, _, namesAt⟩ := bind_eq_ok namesAt
                cases member with
                | Ok _ => exact nomatch Result.ok_injective namesAt
                | Err _ =>
                  dsimp only at namesAt
                  obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                  cases Sum.inr.inj (Result.ok_injective namesAt)
                  exact ⟨_, rfl⟩
              · exact nomatch Result.ok_injective namesAt
            obtain ⟨_, rfl⟩ := bad
            cases Result.ok_injective call
          | inl named =>
            rcases named with ⟨environment, mk⟩
            have kept : Layered.Check.DeclsKept input.env environment := by
              split at namesAt
              · obtain ⟨⟨_, namedEnv⟩, nameAt, namesAt⟩ := bind_eq_ok namesAt
                obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                obtain ⟨member, _, namesAt⟩ := bind_eq_ok namesAt
                cases member with
                | Ok _ =>
                  cases Sum.inl.inj (Result.ok_injective namesAt)
                  exact Layered.Check.name_kept nameAt
                | Err _ =>
                  dsimp only at namesAt
                  obtain ⟨_, _, namesAt⟩ := bind_eq_ok namesAt
                  exact nomatch Result.ok_injective namesAt
              · cases Sum.inl.inj (Result.ok_injective namesAt)
                exact Layered.Check.DeclsKept.refl _
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨eq, eqAt, call⟩ := bind_eq_ok call
            cases eq with
            | inr stopped =>
              rcases stopped with ⟨status, endInput⟩
              have bad : ∃ e, status = .Err e := by
                split at eqAt
                · obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨provided, _, eqAt⟩ := bind_eq_ok eqAt
                  cases provided with
                  | Ok _ => exact nomatch Result.ok_injective eqAt
                  | Err _ =>
                    dsimp only at eqAt
                    obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                    cases Sum.inr.inj (Result.ok_injective eqAt)
                    exact ⟨_, rfl⟩
                · exact nomatch Result.ok_injective eqAt
              obtain ⟨_, rfl⟩ := bad
              cases Result.ok_injective call
            | inl eq =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨verified, checked⟩, primitiveAt, call⟩ := bind_eq_ok call
              have checkedFrame := Layered.Check.quotient_primitive_frame primitiveAt
              cases verified with
              | Err _ => cases Result.ok_injective call
              | Ok _ =>
                unwind call
                all_goals cases Result.ok_injective call
                all_goals rw [checkedFrame]
                all_goals exact ⟨kept, rfl, rfl⟩

/-- Registering an artifact declaration changes only the module views and, when the registration refreshes the
spelling context, the context and its generation. -/
theorem register_artifact_keeps_input {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = Result.ok after) :
    after = { before with views := after.views, context := after.context, generations := after.generations } := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨flag, views⟩, -, call⟩ := bind_eq_ok call
  simp only [uncurry] at call
  split at call
  · have h := (refresh_context_progress call).1
    have hv : after.views = views := by rw [h]
    rw [hv]
    exact h
  · cases Result.ok_injective call
    rfl

private theorem partial_registration_outputs {block : BlockReader} {number : U32}
    {reader : Reader} {group partialGroup : Group} {size start index : Usize} :
    ∀ iter input result tail,
      block.read_block_loop0_loop0 iter number input reader group size start index partialGroup =
        Result.ok (result, tail) → tail = reader ∧ result.env = input.env ∧
        moduleViewFields result.views = moduleViewFields input.views ∧
        OwnerRegistrations iter.iter.val input.views result.views ∧
        result.t = input.t ∧ replayControlFields result = replayControlFields input := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter input result tail call
  dsimp only at call
  obtain ⟨⟨entry, remaining⟩, step, call⟩ := bind_eq_ok call
  rcases Layered.Check.enumIntoIter_next_count step with ⟨rfl, empty⟩ | ⟨key, rfl, order, -⟩
  · cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl, empty.symm ▸ .nil, rfl, rfl⟩
  · open_publication call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨next, registered, call⟩ := bind_eq_ok call
    obtain ⟨sameReader, envEq, maskEq, trace, terms, work⟩ := ih _ _ _ _ call
    have registrations := OwnerRegistrations.artifact_cons registered trace
    have maskKept := register_artifact_keeps_view_fields registered
    have returned := register_artifact_keeps_input registered
    exact ⟨sameReader, envEq.trans (by rw [returned]), maskEq.trans maskKept, order.symm ▸ registrations,
      terms.trans (by rw [returned]), work.trans (by rw [returned])⟩

private abbrev InsertReturn :=
  (parse.Input × Reader) ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × Reader)

private def insertCursor : InsertReturn → Reader
  | .inl (_, tail) => tail
  | .inr (_, _, tail) => tail

private theorem insert_registration_outputs {directory : Directory} {reader : Reader} {start : Usize} :
    ∀ declarations input index (result : InsertReturn),
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        Result.ok result → insertCursor result = reader ∧
        (∀ out tail, result ≠ .inr (.Ok (), out, tail)) ∧
        (∀ out tail, result = .inl (out, tail) →
          OwnerRegistrations (declarations.val.reverse.map env.Decl.name) input.views out.views ∧ out.t = input.t ∧ replayControlFields out = replayControlFields input) := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index result call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨remaining, last⟩ := Layered.Check.vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp last.symm
    simp only [empty, List.reverse_nil, List.map_nil]
    exact ⟨rfl, by simp, fun out tail h => by cases h; exact ⟨.nil, rfl, rfl⟩⟩
  | some row =>
    obtain ⟨rows, contents⟩ := List.getLast?_eq_some_iff.mp last.symm
    have restOrder : rest.val = rows := by simp [remaining, contents]
    obtain ⟨⟨status, inserted⟩, insertedAt, call⟩ := bind_eq_ok call
    have insertFrame := (insert_decl_frame insertedAt).1
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      exact ⟨rfl, by simp, by simp⟩
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨registeredInput, registered, call⟩ := bind_eq_ok call
      obtain ⟨cursor, rejected, trace⟩ := ih _ _ _ _ call
      refine ⟨cursor, rejected, fun out tail accepted => ?_⟩
      obtain ⟨registrations, terms, work⟩ := trace out tail accepted
      rw [contents, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
      rw [restOrder] at registrations
      have returned := register_artifact_keeps_input registered
      have views : inserted.views = input.views := by rw [insertFrame]
      have insertedT : inserted.t = input.t := by rw [insertFrame]
      have insertedControl : replayControlFields inserted = replayControlFields input := by rw [insertFrame]
      have nextT : registeredInput.t = inserted.t := by rw [returned]
      have nextControl : replayControlFields registeredInput = replayControlFields inserted := by rw [returned]
      exact ⟨views ▸ OwnerRegistrations.artifact_cons (before := inserted) registered registrations,
        terms.trans (nextT.trans insertedT), work.trans (nextControl.trans insertedControl)⟩

private abbrev PartialNameMap :=
  core.iter.adapters.map.Map (core.slice.iter.Iter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure

private abbrev partialNameIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure.Insts.CoreOpsFunctionFnMutTupleShared2DeclU32

private theorem partial_names_in_order {declarations : alloc.vec.Vec env.Decl}
    {m : PartialNameMap} {names : alloc.vec.Vec U32}
    (sourceAt : Layered.Check.sliceRest m.iter = declarations.val)
    (collected : core.iter.traits.iterator.Iterator.collect.default partialNameIterator
      (core.iter.traits.collect.FromIteratorVec U32) m = Result.ok names) :
    names.val = declarations.val.map env.Decl.name := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at collected
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collected
  obtain ⟨list, elements, collected⟩ := bind_eq_ok collected
  have order := Layered.Check.iterToList_spec
    (Layered.Check.map_pops (f := parse.artifact.decls.BlockReader.read_block.closure.Insts.CoreOpsFunctionFnMutTupleShared2DeclU32)
      Layered.Check.slice_pops (g := fun _ row => row.name) (by
        intro closure row key after called
        cases closure
        cases Result.ok_injective called
        exact ⟨rfl, rfl⟩)) m ([] : List _) list elements
  split at collected
  · cases Result.ok_injective collected
    simpa [alloc.vec.Vec.from_val, sourceAt] using order
  · simp at collected

private abbrev PartialDefinitionMap :=
  core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure_1

private abbrev partialDefinitionIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorVecIntoIter env.Decl)
    parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32

/-- The selected value belongs to the decoded definition in this slot. -/
def RecheckedDefinition (row : env.Decl) (checked : env.Decl × U32) : Prop :=
  checked.1 = row ∧ ∃ hints, row.kind = .Definition checked.2 hints

private theorem partial_definition_list :
    ∀ (m : PartialDefinitionMap) (acc out : List (env.Decl × U32)),
      alloc.vec.FromIteratorVec.iterToList partialDefinitionIterator m acc = Result.ok out →
      ∃ remaining, out = acc.reverse ++ remaining ∧
        List.Forall₂ RecheckedDefinition m.iter.val remaining := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro loop ih m acc out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, nextAt, call⟩ := bind_eq_ok call
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.mapIterator, StdModel.mapNext] at nextAt
  obtain ⟨⟨source, remaining⟩, nativeNext, nextAt⟩ := bind_eq_ok nextAt
  change alloc.vec.into_iter.IteratorIntoIter.next m.iter = Result.ok (source, remaining) at nativeNext
  unfold alloc.vec.into_iter.IteratorIntoIter.next at nativeNext
  split at nativeNext
  · rename_i empty
    cases Result.ok_injective nativeNext
    simp only [Aeneas.Std.uncurry_apply_pair] at nextAt
    cases Result.ok_injective nextAt
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    cases Result.ok_injective call
    exact ⟨[], by simp, empty.symm ▸ .nil⟩
  · rename_i row rest pending
    cases Result.ok_injective nativeNext
    open_publication nextAt
    obtain ⟨⟨value, nextFn⟩, mapped, nextAt⟩ := bind_eq_ok nextAt
    change parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32.call_mut
      m.f _ = _ at mapped
    unfold parse.artifact.decls.BlockReader.read_block.closure_1.Insts.CoreOpsFunctionFnMutTupleDeclPairDeclU32.call_mut
      at mapped
    cases kind : row.kind <;> rw [kind] at mapped <;> dsimp only at mapped <;> try (solve | simp at mapped)
    case Definition decodedValue hints =>
      cases Result.ok_injective mapped
      simp only [Aeneas.Std.uncurry_apply_pair] at nextAt
      cases Result.ok_injective nextAt
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      obtain ⟨remaining, content, paired⟩ := ih _ _ _ call
      have restPaired : List.Forall₂ RecheckedDefinition rest remaining := by
        simpa only [alloc.vec.Vec.from_val] using paired
      exact ⟨(row, decodedValue) :: remaining, by simpa [List.append_assoc] using content,
        pending.symm ▸ .cons ⟨rfl, hints, kind⟩ restPaired⟩

theorem partial_definitions_in_order {declarations : alloc.vec.Vec env.Decl}
    {m : PartialDefinitionMap} {defs : alloc.vec.Vec (env.Decl × U32)}
    (sourceAt : m.iter = declarations)
    (collected : core.iter.traits.iterator.Iterator.collect.default partialDefinitionIterator
      (core.iter.traits.collect.FromIteratorVec (env.Decl × U32)) m = Result.ok defs) :
    List.Forall₂ RecheckedDefinition declarations.val defs.val := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at collected
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collected
  obtain ⟨list, elements, collected⟩ := bind_eq_ok collected
  obtain ⟨remaining, rfl, paired⟩ := partial_definition_list m ([] : List _) list elements
  split at collected
  · cases Result.ok_injective collected
    rw [← sourceAt]
    simpa only [alloc.vec.Vec.from_val] using paired
  · simp at collected

/-- The selected publication path, viewed at the actual checker and insertion calls. -/
inductive BlockPublication (input output : parse.Input) (group : Group)
    (declarations : alloc.vec.Vec env.Decl) (reader tail : Reader) (start : Usize) : Prop
  | rechecked {defs : alloc.vec.Vec (env.Decl × U32)} {checked : parse.Input}
      (partialGroup : group = .Partial)
      (mask : parse.views.Input.has_partial_axioms input = Result.ok true)
      (operands : List.Forall₂ RecheckedDefinition declarations.val defs.val)
      (check : parse.Input.mutual_definitions input defs = Result.ok (.Ok (), checked))
      (post : output.env = checked.env)
      (saved : moduleViewFields output.views = moduleViewFields checked.views)
      (owners : OwnerRegistrations (declarations.val.map env.Decl.name) checked.views output.views)
      (terms : output.t = checked.t)
      (work : replayControlFields output = replayControlFields checked) :
      BlockPublication input output group declarations reader tail start
  | inserted {directory : Directory} {checked : parse.Input} {count : Usize}
      {reversed : alloc.vec.Vec env.Decl}
      (order : reversed.val = declarations.val.reverse)
      (kept : Layered.Check.DeclsKept input.env checked.env)
      (saved : checked.views = input.views)
      (checking : checked = input ∨ ∃ cfg row display, declarations.val[0]? = some row ∧
        quotientReplayedAt cfg input row display = Result.ok (.Ok (), checked))
      (terms : output.t = checked.t)
      (work : replayControlFields output = replayControlFields input)
      (owners : OwnerRegistrations (declarations.val.map env.Decl.name) checked.views output.views)
      (publish : parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory reversed
        { checked with count } reader start 0#usize = Result.ok (.inl (output, tail))) :
      BlockPublication input output group declarations reader tail start

/-- The registration writes in payload order, recording each directory display read. -/
inductive ArtifactRegistrationTrace (dir : parse.artifact.decls.Directory) :
    List (Usize × U32 × U32) → parse.views.ModuleViews → parse.views.ModuleViews → Prop where
  | nil {views} : ArtifactRegistrationTrace dir ([] : List _) views views
  | cons {idx key display rest before middle after env changed}
      (displayAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) dir.display idx =
        .ok display)
      (write : before.register key display env = .ok (changed, middle))
      (tail : ArtifactRegistrationTrace dir rest middle after) :
      ArtifactRegistrationTrace dir ((idx, key, display) :: rest) before after

private theorem ArtifactRegistrationTrace.artifact_cons {dir : parse.artifact.decls.Directory}
    {before middle : parse.Input} {after : parse.views.ModuleViews}
    {idx : Usize} {key display : U32} {rest : List (Usize × U32 × U32)}
    (displayAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) dir.display idx =
      .ok display)
    (write : parse.views.Input.register_artifact_declaration before key display = .ok middle)
    (remaining : ArtifactRegistrationTrace dir rest middle.views after) :
    ArtifactRegistrationTrace dir ((idx, key, display) :: rest) before.views after := by
  unfold parse.views.Input.register_artifact_declaration at write
  obtain ⟨⟨flag, views⟩, registered, write⟩ := bind_eq_ok write
  simp only [Aeneas.Std.uncurry_apply_pair] at write
  have viewsAt : middle.views = views := by
    split at write
    · rw [(refresh_context_progress write).1]
    · cases Result.ok_injective write
      rfl
  rw [viewsAt] at remaining
  exact .cons displayAt registered remaining

theorem ArtifactRegistrationTrace.append {dir : parse.artifact.decls.Directory}
    {first second : List (Usize × U32 × U32)} {before mid after : parse.views.ModuleViews}
    (initial : ArtifactRegistrationTrace dir first before mid)
    (remaining : ArtifactRegistrationTrace dir second mid after) :
    ArtifactRegistrationTrace dir (first ++ second) before after := by
  induction initial with
  | nil => exact remaining
  | cons display write _ ih => exact .cons display write (ih remaining)

private theorem partial_registration_directory_indices
    {block : parse.artifact.decls.BlockReader} {number : U32}
    {reader : parse.artifact.wire.Reader} {group partialGroup : parse.artifact.decls.Group}
    {size start index : Usize} :
    ∀ iter input result tail,
      start.val + iter.count.val + iter.iter.val.length ≤ Usize.max →
      block.read_block_loop0_loop0 iter number input reader group size start index partialGroup =
        .ok (result, tail) →
      ∃ writes, writes.map (fun (_, key, _) => key) = iter.iter.val ∧
        ArtifactRegistrationTrace block.directory writes input.views result.views ∧
        ∀ (j : Nat) (i : Usize) (key display : U32), writes[j]? = some (i, key, display) →
          i.val = start.val + iter.count.val + j := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter input result tail fits call
  dsimp only at call
  obtain ⟨⟨entry, remaining⟩, step, call⟩ := bind_eq_ok call
  rcases Layered.Check.enumIntoIter_next_count step with ⟨rfl, empty⟩ | ⟨key, rfl, order, nextCount⟩
  · cases Result.ok_injective call
    exact ⟨[], empty.symm, .nil, by simp⟩
  · dsimp! only at call
    simp only [lift, bind_ok] at call
    obtain ⟨display, displayAt, call⟩ := bind_eq_ok call
    obtain ⟨next, registered, call⟩ := bind_eq_ok call
    have total := congrArg List.length order
    simp only [List.length_cons] at total
    have startIndex := Leap.Refinement.Models.usize_wrapping_add_val start iter.count (by omega)
    have nextFits : start.val + remaining.count.val + remaining.iter.val.length ≤ Usize.max := by omega
    obtain ⟨writes, keys, rest, offsets⟩ := ih _ _ _ _ nextFits call
    refine ⟨(start.wrapping_add iter.count, key, display) :: writes, by rw [order, List.map_cons, keys],
      ArtifactRegistrationTrace.artifact_cons displayAt registered rest, ?_⟩
    intro j i k d located
    cases j with
    | zero =>
      have equality := congrArg Prod.fst (Option.some.inj located)
      change start.wrapping_add iter.count = i at equality
      rw [← equality, startIndex, Nat.add_zero]
    | succ j =>
      have atTail : writes[j]? = some (i, k, d) := located
      have indexAt := offsets j i k d atTail
      omega

private theorem insert_registration_directory_indices
    {dir : parse.artifact.decls.Directory} {reader : parse.artifact.wire.Reader} {start : Usize} :
    ∀ declarations input index out tail,
      start.val + index.val + declarations.val.length ≤ Usize.max →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 dir declarations input reader start index =
        .ok (.inl (out, tail)) →
      ∃ writes, writes.map (fun (_, key, _) => key) = declarations.val.reverse.map env.Decl.name ∧
        ArtifactRegistrationTrace dir writes input.views out.views ∧
        ∀ (j : Nat) (i : Usize) (key display : U32), writes[j]? = some (i, key, display) →
          i.val = start.val + index.val + j := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index out tail fits call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨remaining, last⟩ := Layered.Check.vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp last.symm
    exact ⟨[], by simp [empty], .nil, by simp⟩
  | some row =>
    obtain ⟨rows, contents⟩ := List.getLast?_eq_some_iff.mp last.symm
    have restOrder : rest.val = rows := by simp [remaining, contents]
    obtain ⟨⟨status, inserted⟩, insertedAt, call⟩ := bind_eq_ok call
    have frame := (insert_decl_frame insertedAt).1
    cases status with
    | Err _ =>
      cases Result.ok_injective call
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨display, displayAt, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      have total := congrArg List.length contents
      simp only [List.length_append, List.length_singleton] at total
      have stepIndex := Leap.Refinement.Models.usize_wrapping_add_val index 1#usize (by
        change index.val + 1 ≤ Usize.max
        omega)
      have startIndex := Leap.Refinement.Models.usize_wrapping_add_val start index (by omega)
      have nextFits : start.val + (index.wrapping_add 1#usize).val + rest.val.length ≤ Usize.max := by
        rw [restOrder]
        change (index.wrapping_add 1#usize).val = index.val + 1 at stepIndex
        omega
      obtain ⟨writes, keys, trace, offsets⟩ := ih _ _ _ _ _ nextFits call
      have views : inserted.views = input.views := by rw [frame]
      refine ⟨(start.wrapping_add index, row.name, display) :: writes, ?_, ?_, ?_⟩
      · simp only [List.map_cons, contents, List.reverse_append, List.reverse_singleton, List.singleton_append]
        rw [keys, restOrder]
      · rw [← views]
        exact ArtifactRegistrationTrace.artifact_cons displayAt registered trace
      · intro j i k d located
        cases j with
        | zero =>
          cases Option.some.inj located
          omega
        | succ j =>
          have atTail : writes[j]? = some (i, k, d) := located
          have indexAt := offsets j i k d atTail
          change (index.wrapping_add 1#usize).val = index.val + 1 at stepIndex
          omega

-- Invert the nested results for partial groups, inductives and singleton quotient checks.
private theorem block_publication_calls_with_registration {cfg : limits.Config} {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader}
    (call : readBlockLoop0At cfg block number input reader group size start declarations size =
      Result.ok (.Ok (), output, tail)) :
    tail = reader ∧ BlockPublication input output group declarations reader tail start ∧
      (start.val + declarations.val.length ≤ Usize.max →
        (∀ {defs checked}, List.Forall₂ RecheckedDefinition declarations.val defs.val →
          parse.Input.mutual_definitions input defs = .ok (.Ok (), checked) →
          output.env = checked.env → checked.views = input.views) →
        ∃ writes, writes.map (fun (_, key, _) => key) = declarations.val.map env.Decl.name ∧
          ArtifactRegistrationTrace block.directory writes input.views output.views ∧
          ∀ (j : Nat) (i : Usize) (key display : U32), writes[j]? = some (i, key, display) →
            i.val = start.val + j) := by
  rw [readBlockLoop0At.eq_def] at call
  simp only [lt_irrefl, ↓reduceIte] at call
  obtain ⟨isPartial, groupAt, call⟩ := bind_eq_ok call
  obtain ⟨checked, partialAt, call⟩ := bind_eq_ok call
  cases checked with
  | inr accepted =>
    cases Result.ok_injective call
    split at partialAt
    · rename_i selected
      obtain ⟨_, mask, partialAt⟩ := bind_eq_ok partialAt
      split at partialAt
      · rename_i enabled
        obtain ⟨slice, sliced, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨nameMap, mappedNames, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨names, collectedNames, partialAt⟩ := bind_eq_ok partialAt
        have sourceAt : Layered.Check.sliceRest nameMap.iter = declarations.val := by
          cases Result.ok_injective mappedNames
          exact Layered.Check.slice_iter_rest sliced
        have namesInOrder := partial_names_in_order sourceAt collectedNames
        obtain ⟨native, started, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨mapped, mappedAt, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨definitions, collected, partialAt⟩ := bind_eq_ok partialAt
        have nativeAt : native = declarations := (Result.ok_injective started).symm
        have readAt : mapped.iter = declarations := by
          have := Result.ok_injective mappedAt
          cases this
          exact nativeAt
        have operands := partial_definitions_in_order readAt collected
        obtain ⟨⟨status, input'⟩, checked, partialAt⟩ := bind_eq_ok partialAt
        cases status with
        | Err _ => cases Result.ok_injective partialAt
        | Ok _ =>
          open_publication partialAt
          obtain ⟨nativeNames, beganNames, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨enumerated, enumeratedAt, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨⟨_, _⟩, lease, partialAt⟩ := bind_eq_ok partialAt
          cases Result.ok_injective partialAt
          obtain ⟨sameReader, envEq, maskEq, owners, terms, work⟩ := partial_registration_outputs _ _ _ _ lease
          have iterKeys : enumerated.iter.val = declarations.val.map env.Decl.name := by
            cases Result.ok_injective enumeratedAt
            cases Result.ok_injective beganNames
            exact namesInOrder
          rw [iterKeys] at owners
          have selectedGroup : group = .Partial := by
            simp only [selected] at groupAt
            cases group <;>
              simp [parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq,
                parse.artifact.decls.Group.read_discriminant] at groupAt ⊢
          refine ⟨sameReader,
            .rechecked selectedGroup (enabled ▸ mask) operands checked envEq maskEq owners terms work, ?_⟩
          intro bounds checkedViews
          have initial : enumerated.count.val = 0 := by
            cases Result.ok_injective enumeratedAt
            rfl
          have fits : start.val + enumerated.count.val + enumerated.iter.val.length ≤ Usize.max := by
            simpa only [initial, Nat.add_zero, iterKeys, List.length_map] using bounds
          obtain ⟨writes, keys, trace, offsets⟩ := partial_registration_directory_indices
            (block := block) (number := number) (reader := reader) (group := group)
            (partialGroup := .Partial) (size := size) (start := start) (index := size)
            enumerated input' output tail fits lease
          refine ⟨writes, keys.trans iterKeys, ?_, by simpa only [initial, Nat.add_zero] using offsets⟩
          rwa [← checkedViews operands checked envEq]
      · cases Result.ok_injective partialAt
    · cases Result.ok_injective partialAt
  | inl proceed =>
    cases proceed
    open_publication call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨links, linksAt, call⟩ := bind_eq_ok call
    cases links with
    | inr abort =>
      cases Result.ok_injective call
      reject_publication linksAt
    | inl proceed =>
      cases proceed
      open_publication call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨bootstrap, bootstrapAt, call⟩ := bind_eq_ok call
      cases bootstrap with
      | inr abort =>
        cases Result.ok_injective call
        reject_publication bootstrapAt
      | inl proceed =>
        cases proceed
        open_publication call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨quotient, quotientAt, call⟩ := bind_eq_ok call
        cases quotient with
        | inr abort =>
          cases Result.ok_injective call
          split at quotientAt
          · obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
            cases selected with
            | inl _ => cases Result.ok_injective quotientAt
            | inr _ =>
              cases Result.ok_injective quotientAt
              split at selectedAt
              · iterate 2 obtain ⟨_, _, selectedAt⟩ := bind_eq_ok selectedAt
                obtain ⟨⟨status, _⟩, _, selectedAt⟩ := bind_eq_ok selectedAt
                cases status <;> cases Result.ok_injective selectedAt
              · cases Result.ok_injective selectedAt
          · cases Result.ok_injective quotientAt
        | inl pair =>
          rcases pair with ⟨directory, checked⟩
          have checkedFrame : Layered.Check.DeclsKept input.env checked.env ∧
              checked.views = input.views ∧ replayControlFields checked = replayControlFields input ∧
              (checked = input ∨ ∃ cfg row display, declarations.val[0]? = some row ∧
                quotientReplayedAt cfg input row display = Result.ok (.Ok (), checked)) ∧
              directory = block.directory := by
            split at quotientAt
            · obtain ⟨row, first, quotientAt⟩ := bind_eq_ok quotientAt
              obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
              obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
              have chosen : selected = .inl (directory, checked) := by
                cases selected <;> exact Result.ok_injective quotientAt
              subst selected
              split at selectedAt
              · rw [first, bind_ok] at selectedAt
                obtain ⟨_, _, selectedAt⟩ := bind_eq_ok selectedAt
                obtain ⟨⟨status, after⟩, replayed, selectedAt⟩ := bind_eq_ok selectedAt
                cases status with
                | Err _ => exact nomatch Result.ok_injective selectedAt
                | Ok accepted =>
                  cases accepted
                  obtain ⟨atDirectory, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective selectedAt))
                  obtain ⟨kept, views, work⟩ := replayed_quotient_publication_frame replayed
                  obtain ⟨bound, atRow⟩ := vec_index_val first
                  have selected : declarations.val[0]? = some row :=
                    List.getElem?_eq_some_iff.mpr ⟨bound, atRow.symm⟩
                  exact ⟨kept, views, work, .inr ⟨_, row, _, selected, replayed⟩, atDirectory.symm⟩
              · obtain ⟨atDirectory, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective selectedAt))
                exact ⟨Layered.Check.DeclsKept.refl _, rfl, rfl, .inl rfl, atDirectory.symm⟩
            · obtain ⟨atDirectory, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective quotientAt))
              exact ⟨Layered.Check.DeclsKept.refl _, rfl, rfl, .inl rfl, atDirectory.symm⟩
          open_publication call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨status, _, call⟩ := bind_eq_ok call
          cases status with
          | Err _ =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
          | Ok _ =>
            open_publication call
            obtain ⟨installed, registered, call⟩ := bind_eq_ok call
            obtain ⟨frame, rejects, registrations⟩ := insert_registration_outputs _ _ _ _ registered
            cases installed with
            | inl record =>
              rcases record with ⟨returned, endReader⟩
              cases Result.ok_injective call
              have reversed :
                  ((alloc.vec.Vec.deref_mut declarations).2
                    (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut declarations).1)).val =
                    declarations.val.reverse := by
                simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse,
                  Slice.from_val]
              obtain ⟨owners, terms, work⟩ := registrations returned endReader rfl
              rw [reversed, List.reverse_reverse] at owners
              refine ⟨frame, .inserted reversed checkedFrame.1 checkedFrame.2.1 checkedFrame.2.2.2.1
                terms (work.trans checkedFrame.2.2.1) owners registered, ?_⟩
              intro bounds _
              have fits : start.val + (0#usize : Usize).val +
                  ((alloc.vec.Vec.deref_mut declarations).2
                    (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut declarations).1)).val.length ≤ Usize.max := by
                simpa only [reversed, List.length_reverse, show (0#usize : Usize).val = 0 from rfl,
                  Nat.add_zero] using bounds
              obtain ⟨writes, keys, trace, offsets⟩ := insert_registration_directory_indices _ _ _ _ _ fits registered
              rw [checkedFrame.2.2.2.2] at trace
              exact ⟨writes, by simpa only [reversed, List.reverse_reverse] using keys,
                checkedFrame.2.1 ▸ trace,
                by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero] using offsets⟩
            | inr record =>
              exact (rejects output tail (congrArg Sum.inr (Result.ok_injective call))).elim

/-- The selected publication path at the checker and insertion calls. -/
theorem block_publication_calls {cfg : limits.Config} {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader}
    (call : readBlockLoop0At cfg block number input reader group size start declarations size =
      Result.ok (.Ok (), output, tail)) :
    tail = reader ∧ BlockPublication input output group declarations reader tail start := by
  obtain ⟨same, publication, _⟩ := block_publication_calls_with_registration call
  exact ⟨same, publication⟩

/-- Successful publication registers each row using the display from its wire slot. -/
theorem block_publication_registration_trace {cfg : limits.Config} {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader} (bounds : start.val + declarations.val.length ≤ Usize.max)
    (call : readBlockLoop0At cfg block number input reader group size start declarations size =
      Result.ok (.Ok (), output, tail))
    (checkedViews : ∀ {defs checked}, List.Forall₂ RecheckedDefinition declarations.val defs.val →
      parse.Input.mutual_definitions input defs = .ok (.Ok (), checked) →
      output.env = checked.env → checked.views = input.views) :
    ∃ writes, writes.map (fun (_, key, _) => key) = declarations.val.map env.Decl.name ∧
      ArtifactRegistrationTrace block.directory writes input.views output.views ∧
      ∀ (j : Nat) (i : Usize) (key display : U32), writes[j]? = some (i, key, display) →
        i.val = start.val + j :=
  (block_publication_calls_with_registration call).2.2 bounds checkedViews

theorem block_publication_cursor {cfg : limits.Config} {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader}
    (call : readBlockLoop0At cfg block number input reader group size start declarations size =
      Result.ok (.Ok (), output, tail)) : tail = reader :=
  (block_publication_calls call).1

end Layered.Check.ModuleCodec
