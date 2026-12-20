import Layered.Check.ModuleReplayNames
import Layered.Check.QuotientReplayFrame
import Layered.Check.ModuleLocalPlacement
import Layered.Session.Import
import SessionTheory.World
import Layered.Nbe.Physical.EngineTermsFrame

/-! # Physical stores through an artifact payload -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session

namespace Layered.Check.ModuleCodec

section
open ModuleWire

private theorem leValue_bound (bytes : List UInt8) : leValue bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b rest ih =>
    have byte := UInt8.toNat_lt b
    change b.toNat + 256 * leValue rest < 256 ^ (rest.length + 1)
    rw [Nat.pow_succ]
    omega

private theorem readU32_bound {bytes tail : List UInt8} {value : Nat}
    (read : readU32 bytes = some (value, tail)) : value < 2 ^ 32 := by
  by_cases fits : 4 ≤ bytes.length
  · have same : leValue (bytes.take 4) = value := by
      exact (Prod.mk.inj (Option.some.inj (by simpa [readU32, takeBytes, fits] using read))).1
    have bound := leValue_bound (bytes.take 4)
    rwa [List.length_take_of_le fits, same] at bound
  · simp [readU32, takeBytes, fits] at read

private theorem read_ctor_fields_bound {bytes tail : List UInt8} {owner : WireRow}
    {params fields : Nat} (read : reads readKind bytes (.ctor owner params fields) tail) :
    fields ≤ 2 ^ 32 := by
  unfold reads readKind at read
  simp only [Bind.bind, StateT.bind] at read
  obtain ⟨⟨tag, afterTag⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  all_goals try simp only [StateT.bind, StateT.pure, Pure.pure] at read
  all_goals try
    (solve
      | repeat obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
        cases Option.some.inj read
      | contradiction)
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, _⟩, fieldAt, read⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj read
  exact Nat.le_of_lt (readU32_bound fieldAt)

private theorem declaration_ctor_fields_bound {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl} {parent : U32}
    {params fields : Usize}
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail))
    (kind : row.kind = .Constructor parent params fields) : fields.val ≤ 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, storedKind, _,
    kindAt, _, exactKind, _⟩ := declaration_payload_header call
  rw [kind] at exactKind
  cases storedKind <;> simp only [PayloadKindRead] at exactKind
  rename_i owner arguments count
  rw [← exactKind.2.2]
  exact read_ctor_fields_bound kindAt

end

private theorem replay_term_value_closed {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {ref : parse.artifact.wire.Row} {allowed : Bool} {ty : U32}
    (store : StoreOK input.t.u.levels input.t.scope)
    (call : block.term input ref allowed = Result.ok (.Ok ty)) : ValueClosed input.t ty := by
  obtain ⟨_, _, metadata, derefAt, metaAt, noFree, noLoose⟩ := block_term_fields call
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at derefAt
  cases Result.ok_injective derefAt
  have inBounds : ty.val < termLen input.t.scope := by
    have hm := metaAt
    unfold scope_backend.Storage.meta_at at hm
    simp only [lift, bind_ok] at hm
    obtain ⟨p, hp, _⟩ := bind_eq_ok hm
    have hc := store.terms.store.packed.arenaCell_of_packed_uncached hp
    rw [cast_usize_val] at hc
    rw [arenaCell_eq_vals store.terms.store.packed] at hc
    have hlen : termLen input.t.scope = (arenaVals input.t.scope.packed).length :=
      (arenaVals_length store.terms.store.packed).symm
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨raw, decoded⟩ := store.terms.decodes ty inBounds
  have ex := store.terms.exact metaAt decoded
  have free := ex.free
  rw [noFree] at free
  have loose := ex.loose_ok noLoose
  rw [← RawTerm.maxBound_eq_looseBound] at loose
  exact ⟨raw, decoded, by simpa using free.symm, by simpa using loose.symm⟩

/-- Closed term operands and a bounded constructor field count for a decoded payload row. -/
structure ReplayDeclSyntaxOK (t : term.Terms) (row : env.Decl) : Prop where
  type : TermClosed t row.ty
  value : ∀ val hints, row.kind = .Definition val hints → ValueClosed t val
  rhs : ∀ np ni nm nmin rules k ind r,
    row.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val → TermClosed t r.rhs
  ctorFields : ∀ parent params fields, row.kind = .Constructor parent params fields → fields.val ≤ 2 ^ 32

private theorem DeclarationReads.terms_closed {block input group start index reader declarations tail}
    (read : DeclarationReads block input group start index reader declarations tail)
    (store : StoreOK input.t.u.levels input.t.scope) :
    ∀ row ∈ declarations, ReplayDeclSyntaxOK input.t row := by
  induction read with
  | nil => simp
  | cons call _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | earlier
    · obtain ⟨⟨_, _, typeAt⟩, terms⟩ := declaration_payload_term_reads call
      refine ⟨(replay_term_value_closed store typeAt).toTermClosed, ?_, ?_,
        fun _ _ _ => declaration_ctor_fields_bound call⟩
      · intro val hints kind
        rw [kind] at terms
        obtain ⟨_, _, valueAt⟩ := terms
        exact replay_term_value_closed store valueAt
      · intro np ni nm nmin rules k ind rule kind mem
        rw [kind] at terms
        obtain ⟨_, rhsAt⟩ := terms rule mem
        exact (replay_term_value_closed store rhsAt).toTermClosed
    · exact ih row earlier

theorem closed_at_growing_nodes {entry exit : term.Terms} {ty : U32}
    (closed : TermClosed entry ty) (grows : TermCellsExtends entry.scope exit.scope) :
    TermClosed exit ty := by
  obtain ⟨T, read, bound⟩ := closed
  exact ⟨T, read.mono grows, bound⟩

private theorem ReplayDeclSyntaxOK.mono {entry exit : term.Terms} {row : env.Decl}
    (closed : ReplayDeclSyntaxOK entry row) (grows : TermCellsExtends entry.scope exit.scope) :
    ReplayDeclSyntaxOK exit row :=
  ⟨closed_at_growing_nodes closed.type grows,
    fun _ _ kind => (closed.value _ _ kind).mono grows,
    fun _ _ _ _ _ _ _ _ kind mem => closed_at_growing_nodes (closed.rhs _ _ _ _ _ _ _ _ kind mem) grows,
    closed.ctorFields⟩

/-- The evaluator preserves the term store on both successful calls in sort
inference. The trailing universe writes preserve the store and old cells. -/
private theorem quotient_sort_preserves_store {stage checked : check.Checker} {ty l : U32}
    (entry : ImportTermsOK stage.en.t)
    (call : check.Checker.infer_sort stage ty true = Result.ok (.Ok l, checked)) :
    ImportTermsOK checked.en.t ∧ TermCellsExtends stage.en.t.scope checked.en.t.scope ∧
      ArenaExtends stage.en.t.u.levels checked.en.t.u.levels := by
  obtain ⟨mid, normalized, v, w, inferred, head, writes⟩ := infer_sort_level_steps call
  have kept := (engine_whnf_terms_frame head).trans (engine_infer_terms_frame inferred)
  rw [kept] at writes
  obtain ⟨scope, store, levels, memo, univs⟩ := writes.ok entry.store entry.levels entry.inst
  refine ⟨⟨store, levels, memo⟩, ?_, univs⟩
  rw [scope]
  exact fun _ _ h => h

/-- Each publication reads its types in the predecessor's store. A quotient
uses the actual checker and sort call before its declaration is installed. -/
theorem PayloadBlocksRead.preserves_store {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead cfgAt imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (table : EnvRows input.env prior) (entry : ImportTermsOK input.t)
    (types : ∀ key row, prior key = some row → TermClosed input.t row.ty)
    (distinct : (declarations.flatten.map env.Decl.name).Nodup) :
    ImportTermsOK output.t ∧ TermCellsExtends input.t.scope output.t.scope ∧
      ArenaExtends input.t.u.levels output.t.u.levels ∧
      (∀ key row, installedByKey declarations.flatten prior key = some row → TermClosed output.t row.ty) ∧
      (∀ row ∈ declarations.flatten, ReplayDeclSyntaxOK output.t row) := by
  induction trace generalizing prior with
  | nil => exact ⟨entry, fun _ _ h => h, .refl _, types, by simp⟩
  | @cons _ _ input _ _ _ _ decoded _ complete next _ rest out _ _ _ _ _ read decodedAt publication _ _ ih =>
    have parts : (decoded.map env.Decl.name ++ rest.flatten.map env.Decl.name).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    have rowClosed := read.terms_closed entry.store
    obtain ⟨nextRows, _, _⟩ := published.rows_frame table (by simpa only [decodedAt] using headKeys)
    rw [decodedAt] at nextRows
    obtain ⟨nextStore, nextNodes, nextLevels⟩ := published.preserves_terms table
      (P := fun t => ImportTermsOK t ∧ TermCellsExtends input.t.scope t.scope ∧
        ArenaExtends input.t.u.levels t.u.levels) ⟨entry, fun _ _ h => h, .refl _⟩ (by
        intro _ row display checked selected replayed
        rw [decodedAt] at selected
        obtain ⟨T, decoded, _⟩ := (rowClosed row (List.mem_of_getElem? selected)).type
        obtain ⟨_, _, _, _, _, stage, final, _, _, _, _, _, _, store, levels,
          inst, nodes, univs, _, sorted, outputAt⟩ :=
          replayed_quotient_sort_entry replayed table entry.store entry.levels entry.inst
            (fun key row found => by
              obtain ⟨raw, typed, _⟩ := types key row found
              exact ⟨raw, typed⟩) decoded
        obtain ⟨finished, finalNodes, finalLevels⟩ :=
          quotient_sort_preserves_store ⟨store, levels, inst⟩ sorted
        rw [outputAt]
        exact ⟨finished, fun k v h => finalNodes k v (nodes.cells k v h), univs.trans finalLevels⟩)
    have nextTypes key row (found : installedByKey decoded prior key = some row) : TermClosed next.t row.ty := by
      apply closed_at_growing_nodes _ nextNodes
      unfold installedByKey at found
      cases selected : decoded.find? (fun d => d.name == key) with
      | none => exact types key row (by simpa only [selected, Option.orElse_none] using found)
      | some foundRow =>
        have same : foundRow = row := Option.some.inj (by simpa only [selected, Option.orElse_some] using found)
        subst foundRow
        exact (rowClosed row (List.mem_of_find?_eq_some selected)).type
    obtain ⟨final, finalNodes, finalLevels, finalTypes, finalClosed⟩ := ih nextRows nextStore nextTypes restKeys
    have grow : TermCellsExtends input.t.scope out.t.scope :=
      fun key value atCell => finalNodes key value (nextNodes key value atCell)
    refine ⟨final, grow, nextLevels.trans finalLevels, ?_, ?_⟩
    · rw [← installedByKey_reverse prior distinct, List.flatten_cons, List.reverse_append,
        installedByKey_append, installedByKey_reverse prior headKeys, installedByKey_reverse _ restKeys]
      exact finalTypes
    · intro row member
      rcases List.mem_append.mp (show row ∈ decoded ++ rest.flatten from member) with here | later
      · exact (rowClosed row here).mono grow
      · exact finalClosed row later

end Layered.Check.ModuleCodec
