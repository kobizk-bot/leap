import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleTermReads
import Layered.Check.ModulePublicationCursor

/-! # Declaration payload reads in section order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_add_val usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

/-- Declaration reads follow the reserving directory's flattened indices. The
whole block is decoded against the input at its predecessor. -/
inductive DeclarationReads
    (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (start : Usize) :
    Usize → parse.artifact.wire.Reader → List env.Decl → parse.artifact.wire.Reader → Prop
  | nil {index reader} : DeclarationReads block input group start index reader ([] : List _) reader
  | cons {index reader middle tail row rows}
      (read : block.declaration input reader group (start.wrapping_add index) = Result.ok (.Ok row, middle))
      (rest : DeclarationReads block input group start (index.wrapping_add 1#usize) middle rows tail) :
    DeclarationReads block input group start index reader (row :: rows) tail

-- Use the same extracted function at the decode boundary to retain all of its
-- group-specific checks, including successful mutual reconsideration.
private theorem block_payload_loop {cfg : limits.Config} {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {size start : Usize} {out : parse.Input}
    {tail : parse.artifact.wire.Reader} :
    ∀ index reader declarations,
      index.val ≤ size.val →
      readBlockLoop0At cfg block block.block input reader group size start
        declarations index = Result.ok (.Ok (), out, tail) →
      ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
        decoded.length = size.val - index.val ∧
        DeclarationReads block input group start index reader decoded after ∧
        complete.val = declarations.val ++ decoded ∧
        readBlockLoop0At cfg block block.block input after group size start
          complete size = Result.ok (.Ok (), out, tail) := by
  intro index reader declarations within
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index reader declarations with
  | ind remaining ih =>
    intro call
    by_cases more : index.val < size.val
    · have hstep := call
      rw [readBlockLoop0At.eq_def] at hstep
      have test : index < size := more
      simp only [test, ↓reduceIte, lift, bind_ok] at hstep
      obtain ⟨⟨status, middle⟩, read, hstep⟩ := bind_eq_ok hstep
      cases status with
      | Err _ => cases Result.ok_injective hstep
      | Ok row =>
        obtain ⟨extended, pushed, hstep⟩ := bind_eq_ok hstep
        let next := index.wrapping_add 1#usize
        have advance : next.val = index.val + 1 := usize_wrapping_succ_val index more (by scalar_tac)
        have smaller : size.val - next.val < remaining := by omega
        obtain ⟨decoded, after, complete, len, readRest, membersAt, finalized⟩ :=
          ih _ smaller next middle extended (by omega) rfl hstep
        refine ⟨row :: decoded, after, complete, by simp only [List.length_cons]; omega,
          .cons read readRest, ?_, finalized⟩
        rw [membersAt, vec_push_val pushed, List.append_assoc, List.singleton_append]
    · have atEnd : index = size := UScalar.eq_of_val_eq (by omega)
      subst index
      exact ⟨[], reader, declarations, (Nat.sub_self _).symm.trans measured, .nil, by simp, call⟩

/-- Successful replay reads a complete block before publishing any member from
that block. The following phase receives the ordered list returned by those reads. -/
theorem read_block_payloads {cfg : limits.Config} {block : parse.artifact.decls.BlockReader}
    {input output : parse.Input} {group : parse.artifact.decls.Group} {size start : Usize}
    {reader tail : parse.artifact.wire.Reader}
    (call : readBlockAt cfg block input reader group size start = Result.ok (.Ok (), output, tail)) :
    ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
      decoded.length = size.val ∧ DeclarationReads block input group start 0#usize reader decoded after ∧
      complete.val = decoded ∧
      readBlockLoop0At cfg block block.block input after group size start
        complete size = Result.ok (.Ok (), output, tail) := by
  obtain ⟨decoded, after, complete, len, trace, members, finished⟩ :=
    block_payload_loop 0#usize reader (alloc.vec.Vec.new env.Decl) (by scalar_tac) call
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, alloc.vec.Vec.new,
    alloc.vec.Vec.from_val, List.nil_append] at len members
  exact ⟨decoded, after, complete, len, trace, members, finished⟩

/-- Per-block declaration traces at the exact input and output of each
successful publication in the receiver. -/
inductive PayloadBlocksRead (cfgAt : Std.Usize → limits.Config) (imports : Slice parse.artifact.InstalledRows)
    (needs : Slice parse.artifact.arena.Needs) (rows : parse.artifact.arena.Rows)
    (directory : parse.artifact.decls.Directory) :
    Usize → Usize → parse.Input → parse.artifact.wire.Reader → List (List env.Decl) →
    parse.Input → parse.artifact.wire.Reader → Prop
  | nil {index block input reader} :
    PayloadBlocksRead cfgAt imports needs rows directory index block input reader ([] : List _) input reader
  | cons {index block input reader group size ordinal decoded after complete
      next middle rest out tail}
      (groupAt : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice parse.artifact.decls.Group) directory.groups block = Result.ok group)
      (sizeAt : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice Usize) directory.sizes block = Result.ok size)
      (numbered : parse.artifact.wire.index32 (block.wrapping_add 1#usize) = Result.ok (.Ok ordinal))
      (memberCount : decoded.length = size.val)
      (read : DeclarationReads ⟨imports, rows, needs, directory, ordinal⟩
        input group index 0#usize reader decoded after)
      (decodedAt : complete.val = decoded)
      (publication : readBlockLoop0At (cfgAt block)
        ⟨imports, rows, needs, directory, ordinal⟩ ordinal input after group size index complete size =
        Result.ok (.Ok (), next, middle))
      (call : readBlockAt (cfgAt block) ⟨imports, rows, needs, directory, ordinal⟩
        input reader group size index = Result.ok (.Ok (), next, middle))
      (following : PayloadBlocksRead cfgAt imports needs rows directory (index.wrapping_add size)
        (block.wrapping_add 1#usize) next middle rest out tail) :
    PayloadBlocksRead cfgAt imports needs rows directory index block input reader (decoded :: rest) out tail

private theorem read_payload_blocks_loop {cfgAt : Std.Usize → limits.Config}
    (imports : Slice parse.artifact.InstalledRows) (needs : Slice parse.artifact.arena.Needs)
    (rows : parse.artifact.arena.Rows) (directory : parse.artifact.decls.Directory)
    (out : parse.Input) (tail : parse.artifact.wire.Reader) :
    ∀ index block input reader,
      readBlocksLoopAt cfgAt imports needs input reader rows directory index block =
        Result.ok (.Ok (), out, tail) →
      ∃ declarations, declarations.length = directory.groups.val.length - block.val ∧
        PayloadBlocksRead cfgAt imports needs rows directory index block input reader declarations out tail := by
  intro index block input reader
  generalize measured : directory.groups.val.length - block.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index block input reader with
  | ind remaining ih =>
    intro call
    rw [readBlocksLoopAt] at call
    split at call
    · rename_i more
      simp only [lift, bind_ok] at call
      obtain ⟨group, groupAt, call⟩ := bind_eq_ok call
      obtain ⟨size, sizeAt, call⟩ := bind_eq_ok call
      obtain ⟨number, numbered, call⟩ := bind_eq_ok call
      cases number with
      | Err _ => cases Result.ok_injective call
      | Ok ordinal =>
        obtain ⟨⟨status, next, middle⟩, published, call⟩ := bind_eq_ok call
        cases status with
        | Err _ => cases Result.ok_injective call
        | Ok _ =>
          let nextBlock := block.wrapping_add 1#usize
          have advance : nextBlock.val = block.val + 1 := usize_wrapping_succ_val block more (by scalar_tac)
          have within : block.val < directory.groups.val.length := by simpa using more
          have shorter : directory.groups.val.length - nextBlock.val < remaining := by omega
          obtain ⟨rest, len, follows⟩ := ih _ shorter _ nextBlock next middle rfl call
          obtain ⟨decoded, after, complete, count, read, recorded, publication⟩ := read_block_payloads published
          exact ⟨decoded :: rest, by simp only [List.length_cons, len]; omega,
            .cons groupAt sizeAt numbered count read recorded publication published follows⟩
    · rename_i done
      cases Result.ok_injective call
      have past : directory.groups.val.length ≤ block.val := by simpa using Nat.le_of_not_gt done
      exact ⟨[], (Nat.sub_eq_zero_of_le past).symm.trans measured, .nil⟩

/-- An accepted section supplies the ordered payload reads and the exact
publication call for every directory block. -/
theorem read_blocks_payloads {cfgAt : Std.Usize → limits.Config} {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {rows : parse.artifact.arena.Rows} {directory : parse.artifact.decls.Directory}
    {input output : parse.Input} {reader tail : parse.artifact.wire.Reader}
    (call : readBlocksAt cfgAt input reader imports rows directory needs =
      Result.ok (.Ok (), output, tail)) :
    ∃ declarations, declarations.length = directory.groups.val.length ∧
      PayloadBlocksRead cfgAt imports needs rows directory 0#usize 0#usize input reader declarations output tail := by
  obtain ⟨declarations, len, trace⟩ :=
    read_payload_blocks_loop imports needs rows directory output tail 0#usize 0#usize input reader call
  exact ⟨declarations, by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] using len, trace⟩

theorem vector_index_at {α : Type} {entries : alloc.vec.Vec α} {i : Usize} {value : α}
    (call : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) entries i = Result.ok value) :
    entries.val[i.val]? = some value := by
  simp only [alloc.vec.Vec.index, Slice.index_usize, Slice.getElem?_Usize_eq] at call
  cases found : entries.slice.val[i.val]? with
  | none => simp [found] at call
  | some entry => simpa [alloc.vec.Vec.val, found] using call

theorem DeclarationReads.key_at {block input group start index reader decoded tail}
    (trace : DeclarationReads block input group start index reader decoded tail)
    {i : Nat} {row : env.Decl} (atRow : decoded[i]? = some row)
    (bound : start.val + index.val + i < Usize.max) :
    block.rows.declarations.val[start.val + index.val + i]? = some row.name := by
  induction trace generalizing i with
  | nil => simp at atRow
  | @cons index reader middle tail actual rest atCurrent _ ih =>
    cases i with
    | zero =>
      have same : actual = row := by simpa using atRow
      subst actual
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, indexed, _⟩ :=
        declaration_payload_header atCurrent
      have readKey := vector_index_at indexed
      have placed := usize_wrapping_add_val start index (show start.val + index.val ≤ Usize.max by omega)
      simpa only [placed, Nat.add_zero] using readKey
    | succ i =>
      have advance : (index.wrapping_add 1#usize).val = index.val + 1 := by
        apply usize_wrapping_succ_val index (show index.val < Usize.max by omega)
        omega
      have restBound : start.val + (index.wrapping_add 1#usize).val + i < Usize.max := by omega
      have next := ih (i := i) (by simpa using atRow) restBound
      have flat : start.val + (index.wrapping_add 1#usize).val + i = start.val + index.val + (i + 1) := by omega
      rwa [flat] at next

/-- A payload row's key comes from the same directory slot as its flattened ordinal. -/
private theorem DeclarationReads.partial_definitions {block input group start index reader rows tail}
    (trace : DeclarationReads block input group start index reader rows tail) :
    ∀ row ∈ rows, row.«partial» = true → ∃ value hints, row.kind = .Definition value hints := by
  induction trace with
  | nil => simp
  | cons read _ ih =>
    intro row included partialFlag
    rcases List.mem_cons.mp included with rfl | earlier
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _⟩ :=
        declaration_payload_header read
      exact shape partialFlag
    · exact ih row earlier partialFlag

theorem PayloadBlocksRead.partial_definitions {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead cfgAt imports needs rows directory index block input reader decoded output tail) :
    ∀ row ∈ decoded.flatten, row.«partial» = true → ∃ value hints, row.kind = .Definition value hints := by
  induction trace with
  | nil => simp
  | cons _ _ _ _ read _ _ _ _ ih =>
    intro row included partialFlag
    rcases List.mem_append.mp included with head | rest
    · exact read.partial_definitions row head partialFlag
    · exact ih row rest partialFlag

theorem PayloadBlocksRead.key_at {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead cfgAt imports needs rows directory index block input reader decoded output tail)
    {i : Nat} {row : env.Decl} (atRow : decoded.flatten[i]? = some row)
    (bound : index.val + i < Usize.max) :
    rows.declarations.val[index.val + i]? = some row.name := by
  induction trace generalizing i with
  | nil => simp at atRow
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ _ _ count read _ _ _ _ ih =>
    simp only [List.flatten_cons] at atRow
    by_cases inBlock : i < decoded.length
    · rw [List.getElem?_append_left inBlock] at atRow
      exact read.key_at atRow (by simpa using bound)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inBlock)] at atRow
      have sum : index.val + size.val ≤ Usize.max := by omega
      have advance := usize_wrapping_add_val index size sum
      have laterBound : (index.wrapping_add size).val + (i - decoded.length) < Usize.max := by omega
      have nextKey := ih atRow laterBound
      have flat : (index.wrapping_add size).val + (i - decoded.length) = index.val + i := by omega
      rwa [flat] at nextKey

private theorem PayloadBlocksRead.sizes {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead cfgAt imports needs rows directory index block input reader decoded output tail)
    (len : decoded.length = directory.groups.val.length - block.val)
    (sizes : directory.sizes.val.length = directory.groups.val.length) :
    decoded.map List.length = (directory.sizes.val.drop block.val).map UScalar.val := by
  induction trace with
  | @nil index block input reader =>
    have past : directory.sizes.val.length ≤ block.val := by simp only [List.length_nil] at len; omega
    rw [List.drop_eq_nil_of_le past]
    rfl
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ sizeAt _ count _ _ _ _ _ ih =>
    have hit := vector_index_at sizeAt
    obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp hit
    have advance := usize_wrapping_succ_val block within directory.sizes.slice.property
    have restLen : rest.length = directory.groups.val.length - (block.wrapping_add 1#usize).val := by
      simp only [List.length_cons] at len
      omega
    have following := ih restLen
    rw [advance] at following
    rw [List.drop_eq_getElem_cons within, entry, List.map_cons, List.map_cons, count, following]

private theorem DirectoryMembersAligned.key_count {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks) :
    (blocks.flatMap (fun b => b.placed.map (·.key))).length =
      (blocks.map (fun b => b.size.val)).sum := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨_, indices, _⟩ := aligned block (by simp)
    have count : block.placed.length = block.size.val := by
      simpa using congrArg List.length indices
    have tail := ih (fun b inTail => aligned b (List.mem_cons_of_mem _ inTail))
    simp [count, tail]

private theorem ReplayBinds.tables_declarations_empty
    {before after : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds before after reader arg tag rows addresses) :
    call.tables.declarations.val = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, _, levels⟩ := read_tables_rows call.readTables
  have initialized := call.init
  have initialEmpty : call.initialRows.declarations.val = [] := by
    simp only [parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initialized
    rw [← Result.ok_injective initialized]
    rfl
  rw [levels.decl_frame.2, names.decl_frame.2]
  exact initialEmpty

private theorem ReplayBinds.payload_order_of_columns
    {before after : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds before after reader arg tag rows addresses)
    {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks)
    (columns : DirectoryColumns emptyDirectory call.directory call.tables call.dirRows blocks) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.cfgAt call.imported.deref call.needs.deref rows call.directory
        0#usize 0#usize call.afterTerms call.termsTail declarations after call.finalTail ∧
      declarations.flatten.map (·.name) = rows.declarations.val ∧
      declarations.map List.length = blocks.map (fun b => b.size.val) ∧
      rows.declarations.val = blocks.flatMap (fun b => b.placed.map (·.key)) := by
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  have tableEmpty := call.tables_declarations_empty
  obtain ⟨declarations, length, trace⟩ := read_blocks_payloads call.readBlocks
  have groups : call.directory.groups.val = blocks.map (·.group) := columns.1
  have sizes : call.directory.sizes.val = blocks.map (·.size) := columns.2.1
  have sizesLength : call.directory.sizes.val.length = call.directory.groups.val.length := by
    rw [sizes, groups, List.length_map, List.length_map]
  have decodedSizes := trace.sizes (by simpa using length) sizesLength
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, sizes, List.map_map, Function.comp_def] at decodedSizes
  have keyColumn : rows.declarations.val = blocks.flatMap (fun b => b.placed.map (·.key)) := by
    rw [terms.decl_frame.2, columns.2.2.1, tableEmpty, List.nil_append]
  have flatCount : declarations.flatten.length = rows.declarations.val.length := by
    rw [List.length_flatten, decodedSizes, keyColumn, aligned.key_count]
  have keyOrder : declarations.flatten.map (·.name) = rows.declarations.val := by
    apply List.ext_getElem (by simpa only [List.length_map] using flatCount)
    intro i inPayload inDirectory
    have inRows : i < declarations.flatten.length := by simpa only [List.length_map] using inPayload
    have fits : i < Usize.max := inDirectory.trans_le rows.declarations.slice.property
    have nameAt := trace.key_at (List.getElem?_eq_getElem inRows) (by simpa using fits)
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add,
      List.getElem?_eq_getElem inDirectory] at nameAt
    simpa only [List.getElem_map] using (Option.some.inj nameAt).symm
  exact ⟨declarations, trace, keyOrder, decodedSizes, keyColumn⟩

/-- Successful replay reads each payload at the declaration index reserved by the directory. -/
theorem ReplayBinds.payload_order
    {before after : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds before after reader arg tag rows addresses) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.cfgAt call.imported.deref call.needs.deref rows call.directory
        0#usize 0#usize call.afterTerms call.termsTail declarations after call.finalTail ∧
      declarations.flatten.map (·.name) = rows.declarations.val := by
  obtain ⟨_, _, _, aligned, columns, _, _, _⟩ := directory_placement call.readDirectory
  obtain ⟨declarations, trace, order, _, _⟩ := call.payload_order_of_columns aligned columns
  exact ⟨declarations, trace, order⟩

theorem DeclarationReads.decoded {block input group start index reader declarations tail}
    (trace : DeclarationReads block input group start index reader declarations tail) :
    ∃ (records : List (PayloadRec × env.Decl)),
      records.map Prod.snd = declarations ∧
      reads (readMany declarations.length readPayload) (remainingBytes reader)
        (records.map Prod.fst) (remainingBytes tail) ∧
      List.Forall₂ (PayloadFieldsRead block.rows block.imported) (records.map Prod.fst) declarations := by
  induction trace with
  | nil => exact ⟨[], rfl, rfl, .nil⟩
  | @cons _ _ _ _ row _ read _ ih =>
    obtain ⟨record, here, fields⟩ := declaration_payload_decoded read
    obtain ⟨records, rows, following, fieldsRest⟩ := ih
    refine ⟨(record, row) :: records, by simp only [List.map_cons, rows], ?_, .cons fields fieldsRest⟩
    simp only [reads] at here following
    simp only [reads, List.length_cons, List.map_cons, readMany, Bind.bind, StateT.bind, Pure.pure,
      StateT.pure, here, following, Option.bind_some]

private theorem forall₂_append_of {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem PayloadBlocksRead.decoded {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader declarations output tail}
    (trace : PayloadBlocksRead cfgAt imports needs rows directory index block input reader declarations output tail) :
    ∃ (records : List (PayloadRec × env.Decl)),
      records.map Prod.snd = declarations.flatten ∧
      reads (readMany declarations.flatten.length readPayload) (remainingBytes reader)
        (records.map Prod.fst) (remainingBytes tail) ∧
      List.Forall₂ (PayloadFieldsRead rows imports) (records.map Prod.fst) declarations.flatten := by
  induction trace with
  | nil => exact ⟨[], rfl, rfl, .nil⟩
  | cons _ _ _ _ readsAt _ publication _ _ ih =>
    obtain ⟨records, headRows, headRead, headFields⟩ := readsAt.decoded
    obtain ⟨rest, restRows, restRead, restFields⟩ := ih
    rw [block_publication_cursor publication] at restRead
    refine ⟨records ++ rest, by simp only [List.map_append, headRows, restRows, List.flatten_cons], by
      simpa only [List.flatten_cons, List.length_append, List.map_append] using
        readMany_append_of_reads headRead restRead, ?_⟩
    simpa only [List.map_append, List.flatten_cons] using forall₂_append_of headFields restFields

end Layered.Check.ModuleCodec
