import Layered.Check.ModuleBinds
import Layered.Check.EnvInsert
import Layered.Check.MapJournal
import Layered.Check.ModuleArtifactReady

/-! # Ordered section assembly from the writer's successful calls -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val vec_push_val usize_wrapping_succ_val)
open Layered.Terms

namespace Layered.Check.ModuleCodec

private theorem slice_drop_head {T : Type} {xs : Slice T} {i : Usize} {x : T}
    (read : Slice.index_usize xs i = Result.ok x) : xs.val.drop i.val = x :: xs.val.drop (i.val + 1) := by
  obtain ⟨bound, h⟩ := slice_index_val read
  rw [List.drop_eq_getElem_cons bound, h]

abbrev ReferenceMap :=
  std.collections.hash.map.HashMap U32 parse.artifact.wire.Row
    rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Local references point into the committed member vector in wire order. -/
def LocalReferenceRows (refs : ReferenceMap) (members : List U32) : Prop :=
  ∀ key row, fmLook refs.contents key = some row →
    row.slot = parse.artifact.wire.SELF_SLOT ∧ members[row.index.val]? = some key

private theorem local_row_index {index : Usize} {row : parse.artifact.wire.Row}
    (call : parse.artifact.wire.Row.local index = Result.ok (.Ok row)) :
    row.slot = parse.artifact.wire.SELF_SLOT ∧ row.index.val = index.val := by
  unfold parse.artifact.wire.Row.local at call
  obtain ⟨status, checked, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok index =>
    cases Result.ok_injective call
    exact ⟨rfl, index32_value checked⟩

/-- Building local declaration references appends the original member handles
in submission order. The map is built alongside this ordered row vector. -/
theorem append_reference_rows (members : Slice U32) :
    ∀ refs names index refsOut namesOut,
      parse.artifact.append_references_loop members refs names index =
        Result.ok (.Ok (), refsOut, namesOut) →
      namesOut.val = names.val ++ members.val.drop index.val ∧
        (LocalReferenceRows refs names.val → LocalReferenceRows refsOut namesOut.val) := by
  partial_induct parse.artifact.append_references_loop
  intro rec ih refs names index refsOut namesOut call
  dsimp only at call
  split at call
  · obtain ⟨memberName, selected, call⟩ := bind_eq_ok call
    obtain ⟨status, chosenRow, call⟩ := bind_eq_ok call
    cases status with
    | Err error => cases congrArg Prod.fst (Result.ok_injective call)
    | Ok ref =>
      obtain ⟨⟨_, refs1⟩, remembered, call⟩ := bind_eq_ok call
      obtain ⟨names1, pushed, call⟩ := bind_eq_ok call
      simp only [lift, bind_ok] at call
      let next := index.wrapping_add 1#usize
      have bound := (slice_index_val selected).1
      have nextAt : next.val = index.val + 1 := usize_wrapping_succ_val index bound (by scalar_tac)
      obtain ⟨order, nextRefs⟩ := ih _ _ _ _ _ call
      refine ⟨?_, fun valid => nextRefs ?_⟩
      · rw [order, vec_push_val pushed, nextAt, slice_drop_head selected,
          List.append_assoc, List.singleton_append]
      · have retained : LocalReferenceRows refs names1.val := by
          intro key row present
          obtain ⟨self, address⟩ := valid key row present
          have earlier := (List.getElem?_eq_some_iff.mp address).1
          exact ⟨self, by rwa [vec_push_val pushed, List.getElem?_append_left earlier]⟩
        have location := local_row_index chosenRow
        obtain ⟨updated, _⟩ := hm_insert _ core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 remembered
        intro key row lookup
        rw [updated] at lookup
        by_cases same : key = memberName
        · subst key
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          refine ⟨location.1, ?_⟩
          rw [vec_push_val pushed, location.2, alloc.vec.Vec.len_val,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        · rw [Function.update_of_ne same] at lookup
          exact retained _ _ lookup
  · rename_i done
    cases Result.ok_injective call
    have skipped : members.val.length ≤ index.val := by
      have order := le_of_not_gt done
      change (Slice.len members).val ≤ index.val at order
      simpa only [Slice.len_val] using order
    simp [List.drop_eq_nil_iff.mpr skipped]

abbrev BlockAddress := Array U8 32#usize × U32
abbrev AddressMap := std.collections.hash.map.HashMap U32 BlockAddress
  rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Member addresses carry the block's digest and the member's ordinal. -/
def MemberAddresses (digest : Array U8 32#usize) (start : Nat)
    (addresses : List BlockAddress) : Prop :=
  ∀ i address, addresses[i]? = some address →
    address.1 = digest ∧ address.2.val = start + i

private theorem append_addresses_order (block : Slice U32) (digest : Array U8 32#usize) :
    ∀ known addresses index finalKnown finalAddresses,
      parse.artifact.append_addresses_loop block digest known addresses index =
        Result.ok (.Ok (), finalKnown, finalAddresses) →
      ∃ added, finalAddresses.val = addresses.val ++ added ∧
        added.length = block.val.length - index.val ∧ MemberAddresses digest index.val added := by
  partial_induct parse.artifact.append_addresses_loop
  intro rec ih known addresses index finalKnown finalAddresses call
  dsimp only at call
  split at call
  · obtain ⟨indexResult, readIndex, call⟩ := bind_eq_ok call
    cases indexResult with
    | Err error => cases congrArg Prod.fst (Result.ok_injective call)
    | Ok ordinal =>
      obtain ⟨_, readMember, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, nextKnown⟩, _, call⟩ := bind_eq_ok call
      obtain ⟨nextAddresses, pushed, call⟩ := bind_eq_ok call
      simp only [lift, bind_ok] at call
      have inside := (slice_index_val readMember).1
      have advance : (index.wrapping_add 1#usize).val = index.val + 1 :=
        usize_wrapping_succ_val index inside (by scalar_tac)
      obtain ⟨rest, final, len, order⟩ := ih _ _ _ _ _ call
      rw [advance] at len order
      refine ⟨(digest, ordinal) :: rest, ?_, ?_, ?_⟩
      · rw [final, vec_push_val pushed, List.append_assoc, List.singleton_append]
      · simp only [List.length_cons]
        omega
      · intro i address found
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst address
          exact ⟨rfl, by simpa using index32_value readIndex⟩
        | succ i =>
          obtain ⟨sameDigest, ordinalAt⟩ := order i address found
          exact ⟨sameDigest, by omega⟩
  · rename_i done
    cases Result.ok_injective call
    have past : block.val.length ≤ index.val := by
      have bounds := le_of_not_gt done
      change (Slice.len block).val ≤ index.val at bounds
      simpa only [Slice.len_val] using bounds
    refine ⟨[], by simp, by simp [Nat.sub_eq_zero_of_le past], ?_⟩
    intro i address found
    simp at found

theorem append_addresses_fields {block : Slice U32} {digest : Array U8 32#usize}
    {known finalKnown : AddressMap} {addresses finalAddresses : alloc.vec.Vec BlockAddress}
    (call : parse.artifact.append_addresses block digest known addresses =
      Result.ok (.Ok (), finalKnown, finalAddresses)) :
    ∃ added, finalAddresses.val = addresses.val ++ added ∧ added.length = block.val.length ∧
      MemberAddresses digest 0 added := by
  simpa using append_addresses_order block digest _ _ _ _ _ call

/-- Each block is hashed with the earlier addresses, emitted using that
digest, then added to the address map before the next block. -/
inductive BlockWrites {H : Type} (inst : parse.artifact.SectionHasher H)
    (input : parse.Input) (module : parse.artifact.Module) (hasher : H) :
    parse.artifact.arena.Encoder → parse.artifact.wire.Writer → parse.artifact.wire.Writer →
    AddressMap → alloc.vec.Vec BlockAddress →
    List (alloc.vec.Vec U32) → parse.artifact.arena.Encoder → parse.artifact.wire.Writer →
    parse.artifact.wire.Writer → alloc.vec.Vec BlockAddress → Prop
  | nil {encoder directory payload known addresses} :
      BlockWrites inst input module hasher encoder directory payload known addresses ([] : List _)
        encoder directory payload addresses
  | cons {encoder directory payload known addresses block blocks address nextKnown nextAddresses
      nextEncoder nextDirectory nextPayload final outputDirectory outputPayload outputAddresses}
      (hashed : parse.artifact.block_address inst input module block.deref known hasher = Result.ok (.Ok address))
      (written : parse.artifact.decls.write_block input block.deref address encoder directory
        payload = Result.ok (.Ok (), nextEncoder, nextDirectory, nextPayload))
      (indexed : parse.artifact.append_addresses block.deref address known addresses =
        Result.ok (.Ok (), nextKnown, nextAddresses))
      (following : BlockWrites inst input module hasher nextEncoder nextDirectory nextPayload nextKnown
        nextAddresses blocks final outputDirectory outputPayload outputAddresses) :
      BlockWrites inst input module hasher encoder directory payload known addresses
        (block :: blocks) final outputDirectory outputPayload outputAddresses

/-- A successful block write emits the group, the member count and the block
digest before it enters the member and payload loop. -/
theorem write_block_header {input : parse.Input} {names : Slice U32}
    {address : Array U8 32#usize} {encoder final : parse.artifact.arena.Encoder}
    {directory payload outputDirectory outputPayload : parse.artifact.wire.Writer}
    (call : parse.artifact.decls.write_block input names address encoder directory payload =
      Result.ok (.Ok (), final, outputDirectory, outputPayload)) :
    ∃ (first : U32) (row : env.Decl) (kind : env.Kind) (group : parse.artifact.decls.Group)
      (tag : U8) (tagEnd countEnd : parse.artifact.wire.Writer) (header : alloc.vec.Vec U8)
      (earlier : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global),
      Slice.index_usize names 0#usize = Result.ok first ∧
      env.Environment.get input.env first = Result.ok (.Ok row) ∧
      pendingGroup row = Result.ok group ∧
      IScalar.hcast .U8 (parse.artifact.decls.Group.read_discriminant group) = tag ∧
      directory.byte tag = Result.ok tagEnd ∧
      tagEnd.count (Slice.len names) = Result.ok (.Ok (), countEnd) ∧
      header.val = countEnd.bytes.val ++ address.val ∧
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
        U32 Usize rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok earlier ∧
      ∃ result, parse.artifact.decls.write_block_loop names input encoder { bytes := header } payload
        { row with kind } group earlier 0#usize first encoder.input = Result.ok result ∧
        (match result with
        | .inl stopped => Result.ok stopped
        | .inr returned => Result.ok (.Ok (), returned.1, returned.2.1, returned.2.2)) =
          Result.ok (.Ok (), final, outputDirectory, outputPayload) := by
  unfold parse.artifact.decls.write_block at call
  obtain ⟨first, selected, call⟩ := bind_eq_ok call
  obtain ⟨status, fetched, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok row =>
    dsimp! only at call
    obtain ⟨⟨kind, flag⟩, kindAt, call⟩ := bind_eq_ok call
    dsimp! only at call
    obtain ⟨selection, bootstrapAt, call⟩ := bind_eq_ok call
    obtain ⟨group, groupAt, call⟩ := bind_eq_ok call
    have kindEq : kind = row.kind := by
      cases physical : row.kind <;>
        simp only [physical] at kindAt <;>
        exact (Prod.mk.inj (Result.ok_injective kindAt)).1.symm
    have selectionAt : pendingSelection row = Result.ok selection := by
      cases physical : row.kind <;>
        simp only [physical] at kindAt <;>
        have flagEq := (Prod.mk.inj (Result.ok_injective kindAt)).2.symm <;>
        rw [flagEq] at bootstrapAt <;>
        first
        | simpa [pendingSelection, physical] using bootstrapAt
        | simp only [↓reduceIte] at bootstrapAt
          obtain ⟨identity, selectedAt, returned⟩ := bind_eq_ok bootstrapAt
          unfold pendingSelection
          rw [physical, selectedAt, bind_ok]
          cases identity with
          | none => exact returned
          | some identity => cases identity <;> exact returned
    have pending : pendingGroup row = Result.ok group := by
      unfold pendingGroup
      rw [selectionAt, bind_ok]
      cases selection <;> simpa only [kindEq] using groupAt
    simp only [lift, bind_ok] at call
    obtain ⟨tagEnd, wroteTag, call⟩ := bind_eq_ok call
    obtain ⟨⟨countStatus, countEnd⟩, wroteCount, call⟩ := bind_eq_ok call
    cases countStatus with
    | Err err => cases Result.ok_injective call
    | Ok _ =>
      obtain ⟨header, appended, call⟩ := bind_eq_ok call
      obtain ⟨earlier, initialized, call⟩ := bind_eq_ok call
      obtain ⟨result, loop, recorded⟩ := bind_eq_ok call
      exact ⟨first, row, kind, group, _, tagEnd, countEnd, header, earlier, selected, fetched, pending, rfl,
        wroteTag, wroteCount, by simpa only [Array.to_slice, Slice.from_val] using append_bytes appended,
        initialized, result, loop, recorded⟩

/-- The order of block hashes and their member addresses in the returned vector. -/
inductive BlockAddressOrder : List (alloc.vec.Vec U32) → List BlockAddress → Prop
  | nil : BlockAddressOrder ([] : List _) []
  | cons {block blocks digest members tail} (size : members.length = block.val.length)
      (ordered : MemberAddresses digest 0 members) (rest : BlockAddressOrder blocks tail) :
      BlockAddressOrder (block :: blocks) (members ++ tail)

theorem BlockAddressOrder.length_eq {blocks : List (alloc.vec.Vec U32)} {written : List BlockAddress}
    (order : BlockAddressOrder blocks written) :
    written.length = (blocks.flatMap (fun block => block.val)).length := by
  induction order with
  | nil => rfl
  | cons size _ _ ih => simp only [List.length_append, List.flatMap_cons, size, ih]

/-- The writer's flattened declaration index identifies its source block and
member, together with the corresponding supplied address. -/
theorem BlockAddressOrder.member_at {blocks : List (alloc.vec.Vec U32)} {written : List BlockAddress}
    (order : BlockAddressOrder blocks written) {i : Nat} {key : U32}
    (keyAt : (blocks.flatMap (fun block => block.val))[i]? = some key) :
    ∃ (blockIndex memberIndex : Nat) (members : alloc.vec.Vec U32) (address : BlockAddress),
      blocks[blockIndex]? = some members ∧ members.val[memberIndex]? = some key ∧
      i = ((blocks.take blockIndex).map (fun b => b.val.length)).sum + memberIndex ∧
      written[i]? = some address ∧ address.2.val = memberIndex := by
  induction order generalizing i with
  | nil => simp at keyAt
  | @cons block blocks digest members tail count ordinals rest ih =>
    simp only [List.flatMap_cons] at keyAt
    by_cases inBlock : i < block.val.length
    · rw [List.getElem?_append_left inBlock] at keyAt
      have inside : i < members.length := count.symm ▸ inBlock
      let address := members[i]
      have hit : members[i]? = some address := List.getElem?_eq_getElem inside
      obtain ⟨_, ordinal⟩ := ordinals i address hit
      refine ⟨0, i, block, address, rfl, keyAt, by simp, ?_, by simpa using ordinal⟩
      rwa [List.getElem?_append_left inside]
    · have passed : block.val.length ≤ i := Nat.le_of_not_gt inBlock
      rw [List.getElem?_append_right passed] at keyAt
      obtain ⟨blockIndex, memberIndex, memberRows, address, foundBlock, foundMember, flat, foundAddress, ordinal⟩ :=
        ih keyAt
      refine ⟨blockIndex + 1, memberIndex, memberRows, address, foundBlock, foundMember, ?_, ?_, ordinal⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      · rw [List.getElem?_append_right (by omega), count]
        exact foundAddress

theorem BlockWrites.address_order {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {module : parse.artifact.Module} {hasher : H}
    {encoder final : parse.artifact.arena.Encoder} {directory payload outputDirectory outputPayload}
    {known : AddressMap} {addresses outputAddresses : alloc.vec.Vec BlockAddress}
    {blocks : List (alloc.vec.Vec U32)}
    (writes : BlockWrites inst input module hasher encoder directory payload known addresses
      blocks final outputDirectory outputPayload outputAddresses) :
    ∃ added, outputAddresses.val = addresses.val ++ added ∧ BlockAddressOrder blocks added := by
  induction writes with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons _ _ indexed _ ih =>
    obtain ⟨members, appended, size, order⟩ := append_addresses_fields indexed
    obtain ⟨tail, final, rest⟩ := ih
    refine ⟨members ++ tail, by rw [final, appended, List.append_assoc], .cons ?_ order rest⟩
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using size

def SectionBytesAssembly {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (toolchain : Array U8 32#usize)
    (provenance : parse.artifact.manifest.Provenance) (imports : parse.artifact.ResolvedImports)
    (hasher : H) (built : parse.artifact.Section) (rows : parse.artifact.arena.Rows)
    (encoder : parse.artifact.arena.Encoder) (start directory payload : parse.artifact.wire.Writer) : Prop :=
  ∃ (manifest tables terms : parse.artifact.wire.Writer) (directoryEnd : alloc.vec.Vec U8),
    rows = { encoder.rows with declarations := rows.declarations } ∧
    parse.artifact.manifest.write start module.name toolchain provenance
      imports.modules.deref encoder.imported.deref = Result.ok (.Ok (), manifest) ∧
    encoder.write_tables manifest = Result.ok (.Ok (), tables) ∧
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tables.bytes directory.bytes.deref =
      Result.ok directoryEnd ∧
    encoder.write_terms { bytes := directoryEnd } = Result.ok (.Ok (), terms) ∧
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 terms.bytes payload.bytes.deref =
      Result.ok built.bytes ∧
    inst.hash hasher built.bytes.deref = Result.ok built.hash

private theorem write_table_bytes {encoder : parse.artifact.arena.Encoder}
    {start final : parse.artifact.wire.Writer}
    (call : encoder.write_tables start = Result.ok (.Ok (), final)) :
    ∃ names levels : U32,
      names.val = encoder.rows.names.val.length ∧ levels.val = encoder.rows.levels.val.length ∧
        final.bytes.val = start.bytes.val ++ (core.num.U32.to_le_bytes names).val ++
          encoder.names.bytes.val ++ (core.num.U32.to_le_bytes levels).val ++ encoder.levels.bytes.val := by
  unfold parse.artifact.arena.Encoder.write_tables at call
  obtain ⟨⟨status, afterNames⟩, wroteNames, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨nameBytes, addedNames, call⟩ := bind_eq_ok call
    obtain ⟨⟨status, afterLevels⟩, wroteLevels, call⟩ := bind_eq_ok call
    cases status with
    | Err err => cases Result.ok_injective call
    | Ok _ =>
      obtain ⟨levelBytes, addedLevels, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨names, nameCount, namesWritten⟩ := written_count_word wroteNames
      obtain ⟨levels, levelCount, levelsWritten⟩ := written_count_word wroteLevels
      refine ⟨names, levels, ?_, ?_, ?_⟩
      · simpa only [alloc.vec.Vec.len_val] using index32_value nameCount
      · simpa only [alloc.vec.Vec.len_val] using index32_value levelCount
      · simp only [append_bytes addedLevels, write_u32_bytes levelsWritten,
          append_bytes addedNames, write_u32_bytes namesWritten, alloc.vec.Vec.deref, Slice.from_val]

private theorem write_term_bytes {encoder : parse.artifact.arena.Encoder}
    {start final : parse.artifact.wire.Writer}
    (call : encoder.write_terms start = Result.ok (.Ok (), final)) :
    ∃ terms : U32, terms.val = encoder.rows.terms.val.length ∧
      final.bytes.val = start.bytes.val ++ (core.num.U32.to_le_bytes terms).val ++ encoder.terms.bytes.val := by
  unfold parse.artifact.arena.Encoder.write_terms at call
  obtain ⟨⟨status, countEnd⟩, counted, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨_, appended, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨terms, narrowed, counted⟩ := written_count_word counted
    exact ⟨terms, by simpa only [alloc.vec.Vec.len_val] using index32_value narrowed, by
      simp only [append_bytes appended, write_u32_bytes counted, alloc.vec.Vec.deref, Slice.from_val]⟩

/-- The output buffer consists of the manifest, the counted name and level
tables, the directory, the counted term table and the declaration payload. -/
theorem SectionBytesAssembly.buffers {H : Type} {inst : parse.artifact.SectionHasher H}
    {module : parse.artifact.Module} {toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance} {imports : parse.artifact.ResolvedImports}
    {hasher : H} {built : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {encoder : parse.artifact.arena.Encoder} {start directory payload : parse.artifact.wire.Writer}
    (assembly : SectionBytesAssembly inst module toolchain provenance imports hasher built rows encoder
      start directory payload) :
    ∃ (manifest : parse.artifact.wire.Writer) (names levels terms : U32),
      parse.artifact.manifest.write start module.name toolchain provenance
        imports.modules.deref encoder.imported.deref = Result.ok (.Ok (), manifest) ∧
      names.val = rows.names.val.length ∧ levels.val = rows.levels.val.length ∧
      terms.val = rows.terms.val.length ∧
      built.bytes.val = manifest.bytes.val ++ (core.num.U32.to_le_bytes names).val ++
        encoder.names.bytes.val ++ (core.num.U32.to_le_bytes levels).val ++ encoder.levels.bytes.val ++
        directory.bytes.val ++ (core.num.U32.to_le_bytes terms).val ++ encoder.terms.bytes.val ++
        payload.bytes.val ∧ inst.hash hasher built.bytes.deref = Result.ok built.hash := by
  obtain ⟨manifest, tables, writtenTerms, endDirectory, hrows, manifestAt, tablesAt, directoryAt, termsAt,
    payloadAt, hashAt⟩ := assembly
  obtain ⟨names, levels, hn, hl, tablesBytes⟩ := write_table_bytes tablesAt
  obtain ⟨terms, ht, termsBytes⟩ := write_term_bytes termsAt
  refine ⟨manifest, names, levels, terms, manifestAt, ?_, ?_, ?_, ?_, hashAt⟩
  · rw [hrows]
    exact hn
  · rw [hrows]
    exact hl
  · rw [hrows]
    exact ht
  · simp only [append_bytes payloadAt, termsBytes, append_bytes directoryAt, tablesBytes,
      alloc.vec.Vec.deref, Slice.from_val]

/-- The accepted block writes and the ordered assembly of their section bytes. -/
def SectionAssembly {H : Type} (inst : parse.artifact.SectionHasher H)
    (input : parse.Input) (module : parse.artifact.Module) (toolchain : Array U8 32#usize)
    (provenance : parse.artifact.manifest.Provenance) (imports : parse.artifact.ResolvedImports)
    (hasher : H) (blocks : Slice (alloc.vec.Vec U32)) (built : parse.artifact.Section)
    (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec BlockAddress) : Prop :=
  ∃ references initial encoder header directoryStart directory payload known,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      U32 BlockAddress rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok known ∧
    parse.artifact.arena.Encoder.new input references module.index = Result.ok initial ∧
    parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok header ∧
    header.count (Slice.len blocks) = Result.ok (.Ok (), directoryStart) ∧
    BlockWrites inst input { module with toolchain } hasher initial directoryStart header known
      (alloc.vec.Vec.new BlockAddress) blocks.val encoder directory payload addresses ∧
    LocalReferenceRows references rows.declarations.val ∧
    SectionBytesAssembly inst module toolchain provenance imports hasher built rows encoder header
      directory payload

private theorem encoded_directory_rows {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (header : parse.artifact.wire.Writer)
    (empty : parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default = Result.ok header) :
    ∀ input moduleIndex toolchain all provenance imports hasher known names index encoder directory
        payload addresses writerInput out,
      parse.artifact.encode_loop0_loop0 inst module blocks input moduleIndex toolchain all
        provenance imports hasher known names index encoder directory payload addresses writerInput =
          Result.ok out →
      match out with
      | .inl (.Ok _) => False
      | .inl (.Err _) => True
      | .inr (built, rows, outputAddresses) => rows.declarations = names ∧
          ∃ final outputDirectory outputPayload,
            BlockWrites inst input { module with index := moduleIndex, toolchain, expose_all := all } hasher
              encoder directory payload known addresses (blocks.val.drop index.val) final
              outputDirectory outputPayload outputAddresses ∧
            SectionBytesAssembly inst module toolchain provenance imports hasher built rows final
              header outputDirectory outputPayload := by
  intro input moduleIndex toolchain all provenance imports hasher known names index
    encoder directory payload addresses writerInput out
  generalize measured : blocks.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input moduleIndex toolchain all
      provenance imports hasher known names index encoder directory payload addresses writerInput out with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.encode_loop0_loop0] at call
    split at call
    · rename_i more
      obtain ⟨block, selected, call⟩ := bind_eq_ok call
      obtain ⟨hashed, computed, call⟩ := bind_eq_ok call
      cases hashed with
      | Err error =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok address =>
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨⟨written, encoder1, directory1, payload1⟩, wroteBlock, call⟩ := bind_eq_ok call
        cases written with
        | Err error =>
          dsimp! only at call
          simp only [bind_ok] at call
          cases Result.ok_injective call
          trivial
        | Ok written =>
          cases written
          dsimp! only at call
          simp only [Aeneas.Std.bind_assoc] at call
          obtain ⟨⟨appended, known1, addresses1⟩, recorded, call⟩ := bind_eq_ok call
          cases appended with
          | Err error =>
            dsimp! only at call
            simp only [bind_ok] at call
            cases Result.ok_injective call
            trivial
          | Ok accepted =>
            cases accepted
            dsimp! only at call
            simp only [Aeneas.Std.bind_assoc] at call
            simp only [lift, bind_ok] at call
            let next := index.wrapping_add 1#usize
            have bounds : index.val < blocks.val.length := by
              change index.val < (Slice.len blocks).val at more
              simpa only [Slice.len_val] using more
            have next_eq : next.val = index.val + 1 := usize_wrapping_succ_val index bounds (by scalar_tac)
            have shorter : blocks.val.length - next.val < remaining := by omega
            have following := ih _ shorter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl call
            cases out with
            | inl status => cases status <;> exact following
            | inr complete =>
              obtain ⟨built, rows, addresses⟩ := complete
              obtain ⟨order, final, dir, body, rest, bytes⟩ := following
              rw [next_eq] at rest
              rw [slice_drop_head selected]
              exact ⟨order, final, dir, body, .cons computed wroteBlock recorded rest, bytes⟩
    · rename_i stop
      rw [empty, bind_ok] at call
      obtain ⟨⟨manifest, manifestWriter⟩, wroteManifest, call⟩ := bind_eq_ok call
      cases manifest with
      | Err error =>
        cases Result.ok_injective call
        trivial
      | Ok manifest =>
        cases manifest
        obtain ⟨⟨tables, tableWriter⟩, wroteTables, call⟩ := bind_eq_ok call
        cases tables with
        | Err error =>
          cases Result.ok_injective call
          trivial
        | Ok tables =>
          cases tables
          obtain ⟨directoryBytes, wroteDirectory, call⟩ := bind_eq_ok call
          obtain ⟨⟨terms, termWriter⟩, wroteTerms, call⟩ := bind_eq_ok call
          cases terms with
          | Err error =>
            cases Result.ok_injective call
            trivial
          | Ok terms =>
            cases terms
            obtain ⟨sectionBytes, wrotePayload, call⟩ := bind_eq_ok call
            obtain ⟨hash, hashed, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have finalIndex : blocks.val.length ≤ index.val := by
              have order := le_of_not_gt stop
              change (Slice.len blocks).val ≤ index.val at order
              simpa only [Slice.len_val] using order
            refine ⟨rfl, encoder, directory, payload, ?_, manifestWriter, tableWriter,
              termWriter, directoryBytes, rfl, wroteManifest, wroteTables, wroteDirectory,
              wroteTerms, wrotePayload, hashed⟩
            rw [List.drop_eq_nil_iff.mpr finalIndex]
            exact .nil

private theorem encode_rows_loop {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (input : parse.Input) (moduleIndex : U32) (moduleAt : moduleIndex = module.index) (toolchain : Array U8 32#usize)
    (provenance : parse.artifact.manifest.Provenance) (imports : parse.artifact.ResolvedImports)
    (hasher : H) (known : std.collections.hash.map.HashMap U32 (Array U8 32#usize × U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global)
    (knownAt : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      U32 BlockAddress rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok known) :
    ∀ refs names index publishedSection rows addresses,
      parse.artifact.encode_loop0 inst module blocks input moduleIndex toolchain module.expose_all provenance
        imports hasher refs known names index = Result.ok (.Ok (publishedSection, rows, addresses)) →
      LocalReferenceRows refs names.val →
      rows.declarations.val = names.val ++ ((blocks.val.drop index.val).flatMap fun block => block.val) ∧
        SectionAssembly inst input module toolchain provenance imports hasher blocks publishedSection rows addresses := by
  partial_induct parse.artifact.encode_loop0
  intro rec ih refs names index publishedSection rows addresses call localRows
  dsimp only at call
  split at call
  · obtain ⟨block, selected, call⟩ := bind_eq_ok call
    obtain ⟨⟨status, refs1, names1⟩, appended, call⟩ := bind_eq_ok call
    cases status with
    | Err error => cases Result.ok_injective call
    | Ok accepted =>
      cases accepted
      simp only [lift, bind_ok] at call
      let next := index.wrapping_add 1#usize
      have bound := (slice_index_val selected).1
      have nextAt : next.val = index.val + 1 := usize_wrapping_succ_val index bound (by scalar_tac)
      obtain ⟨order, sound⟩ := append_reference_rows (alloc.vec.Vec.deref block) _ _ 0#usize _ _ appended
      have zero : (0#usize).val = 0 := by decide
      simp only [alloc.vec.Vec.deref, Slice.from_val, zero, List.drop_zero] at order
      obtain ⟨ordered, layout⟩ := ih _ _ _ _ _ _ call (sound localRows)
      refine ⟨?_, layout⟩
      rw [ordered, order, nextAt, slice_drop_head selected, List.flatMap_cons, List.append_assoc]
  · rename_i done
    obtain ⟨encoder, initialized, call⟩ := bind_eq_ok call
    obtain ⟨header, empty, call⟩ := bind_eq_ok call
    rw [empty, bind_ok] at call
    obtain ⟨⟨count, directory⟩, counted, call⟩ := bind_eq_ok call
    cases count with
    | Err error => cases Result.ok_injective call
    | Ok accepted =>
      cases accepted
      obtain ⟨out, write, call⟩ := bind_eq_ok call
      have order := encoded_directory_rows inst module blocks header empty
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ write
      rcases out with status | ⟨written, writtenRows, writtenAddresses⟩
      · have impossible := Result.ok_injective call
        subst status
        cases order
      · have transferred := Result.ok_injective call
        injection transferred with h
        cases h
        have skipped : blocks.val.length ≤ index.val := by
          have order := le_of_not_gt done
          change (Slice.len blocks).val ≤ index.val at order
          simpa only [Slice.len_val] using order
        obtain ⟨rowOrder, final, finalDirectory, payload, blocksWritten, bytes⟩ := order
        have zero : (0#usize).val = 0 := by decide
        simp only [zero, List.drop_zero] at blocksWritten
        exact ⟨by simp [List.drop_eq_nil_iff.mpr skipped, rowOrder],
          refs, encoder, final, header, directory, finalDirectory, payload, known, knownAt,
          by simpa only [moduleAt] using initialized, empty, counted,
          by simpa only [moduleAt] using blocksWritten, rowOrder.symm ▸ localRows, bytes⟩

/-- A committed section encodes the submitted member handles in acceptance
order and exposes the actual assembly of its bytes. -/
theorem encode_assembly {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {module : parse.artifact.Module} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {blocks : Slice (alloc.vec.Vec U32)}
    {hasher : H} {publishedSection : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (written : parse.artifact.encode inst input module provenance imports blocks hasher =
      Result.ok (.Ok (publishedSection, rows, addresses))) :
    rows.declarations.val = blocks.val.flatMap (fun block => block.val) ∧
      SectionAssembly inst input module module.toolchain provenance imports hasher blocks
        publishedSection rows addresses := by
  unfold parse.artifact.encode at written
  obtain ⟨refs, created, written⟩ := bind_eq_ok written
  obtain ⟨known, knownAt, written⟩ := bind_eq_ok written
  have initial : LocalReferenceRows refs (alloc.vec.Vec.new U32).val := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at created
    obtain ⟨_, _, created⟩ := bind_eq_ok created
    cases Result.ok_injective created
    intro key row member
    simp [fmLook, KernelModel.FiniteMap.empty] at member
  have order := encode_rows_loop inst module blocks input module.index rfl module.toolchain
    provenance imports hasher known knownAt refs (alloc.vec.Vec.new U32) 0#usize
    publishedSection rows addresses written initial
  simpa [alloc.vec.Vec.new, alloc.vec.Vec.from_val] using order

/-- At successful publication, the packed declaration handles and their
addresses have the same flattened block order as the section writer. -/
theorem WriterBinds.section_assembly {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section}
    (call : WriterBinds inst hasher before after cp arg tag product) :
    call.rows.declarations.val = call.blocks.val.flatMap (fun block => block.val) ∧
      BlockAddressOrder call.blocks.val call.addresses.val ∧
      SectionAssembly inst call.closed arg arg.toolchain tag call.imports hasher call.blocks.deref
        product call.rows call.addresses := by
  obtain ⟨rowOrder, assembly⟩ := encode_assembly call.encode
  have order : BlockAddressOrder call.blocks.val call.addresses.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, written, _, _⟩ := assembly
    obtain ⟨added, final, addressOrder⟩ := written.address_order
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at final
    simpa only [final, alloc.vec.Vec.deref, Slice.from_val] using addressOrder
  exact ⟨by simpa only [alloc.vec.Vec.deref, Slice.from_val] using rowOrder, order, assembly⟩

theorem WriterBinds.member_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    {i : Nat} {key : U32} (keyAt : call.rows.declarations.val[i]? = some key) :
    ∃ (blockIndex memberIndex : Nat) (members : alloc.vec.Vec U32) (address : BlockAddress),
      call.blocks.val[blockIndex]? = some members ∧ members.val[memberIndex]? = some key ∧
      i = ((call.blocks.val.take blockIndex).map (fun b => b.val.length)).sum + memberIndex ∧
      call.addresses.val[i]? = some address ∧ address.2.val = memberIndex := by
  obtain ⟨keys, order, _⟩ := call.section_assembly
  rw [keys] at keyAt
  exact order.member_at keyAt

/-- The declaration directory uses precisely the submitted member handles. -/
theorem encode_declaration_order {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {module : parse.artifact.Module} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {blocks : Slice (alloc.vec.Vec U32)}
    {hasher : H} {publishedSection : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (written : parse.artifact.encode inst input module provenance imports blocks hasher =
      Result.ok (.Ok (publishedSection, rows, addresses))) :
    rows.declarations.val = blocks.val.flatMap fun block => block.val :=
  (encode_assembly written).1

end Layered.Check.ModuleCodec
