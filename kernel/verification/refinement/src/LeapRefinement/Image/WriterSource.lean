module

public import LeapRefinement.Image.WriterHost
public import LeapRefinement.Image.MappedLookup

/-!
# Statements of the encoder's selected-source theorems

These statements relate the encoder's uncached storage reads (`storage/producer.rs`) to the cached
reads the rest of the proof uses, and state what the fresh branch of `encode` produces (format v10,
twenty sections).

- `UncachedAgrees`: under the arena's layout, an uncached read of an arena whose cache is in a
  family, at a record whose page decodes, is the arena's cell.
- `SortedSourcesAgrees`: when the flat declaration rows, as `Base::get_uncached` reads them, have
  distinct keys and the map's lookups are those rows or absent (`DeclRowsLookup`),
  `Map::sorted_sources_uncached` returns strictly ascending keys that resolve via
  `Map::get_sorted_value_uncached` to the map's lookups, and any absent key is looked up as absent.
- `FreshWriter`: the fresh branch of `encode` with an empty bootstrap registry, the stream
  `snapshot::write` writes, over an input satisfying `WriterInputOK`, writes a stream the loader
  accepts whose declaration lookup is the input's at every key (`CatalogueEqAt`). It says nothing
  of nodes, levels or names.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement

/-- Record `i` of a cache family is in range, its page decodes, and its page start plus `PAGE` is
representable. -/
def PageOK {T : Type} (inst : Kernel.storage.PageRecord T) (image : alloc.sync.Arc Kernel.flat.Image)
    (len : Usize) (i : Usize) : Prop :=
  ∃ p : Usize, inst.PAGE = Result.ok p ∧ 0 < p.val ∧
    i.val < len.val ∧ i.val / p.val * p.val + p.val ≤ Usize.max ∧
    ∃ vs, pageValues inst p.val image len.val i.val = Result.ok vs

/-- The layout an arena's reads agree on: materialized values within the base, the image prefix
within the sealed part, and the whole arena within `usize` (`Base::get_with_tail` reads the tail
at a wrapped index). -/
structure MappedBaseWF {T : Type} (a : Kernel.verified_arena.Arena T) : Prop where
  values : a.base.values.val.length ≤ a.base.len.val
  sealed : ∀ fl, a.base.flat = some fl → fl.prefix_len.val ≤ fl.sealed_len.val
  bounded : a.base.len.val + a.tail.val.length ≤ Usize.max

def UncachedAgrees : Prop :=
  ∀ {T : Type} [ArenaRecord T] (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (a : Kernel.verified_arena.Arena T) (i : Usize) (v : T),
    MappedBaseWF a → ProvAt (ArenaRecord.record (α := T)) image len a.base →
    PagesFamilyReturn (ArenaRecord.record (α := T)) image len →
    PagesFamilyHostReads (ArenaRecord.record (α := T)) image len →
    (∀ fl, a.base.flat = some fl → i.val < fl.prefix_len.val → PageOK (ArenaRecord.record (α := T)) image len i) →
    ArenaUncached (ArenaRecord.record (α := T)) a i v → arenaCell a i.val = some v

/-- The flat declaration rows of a map as `Base::get_uncached` reads them, with distinct keys, are
its lookups: an unshadowed key is looked up as its row if a row has it, and as absent otherwise.
This is a lookup-level invariant; producing it from the rows and the dense-index slots is the work
of the page premises. -/
def DeclRowsLookup (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) : Prop :=
  ∀ fa, m.flat = some fa →
    ∃ rows : List (U32 × Kernel.env.Decl),
      rows.length = fa.entries.len.val ∧
      (∀ (i : Usize) (h : i.val < rows.length), BaseUncached DeclInst fa.entries i rows[i.val]) ∧
      (rows.map Prod.fst).Nodup ∧
      ∀ k, (∀ d, (k, d) ∈ rows → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ rows) → ¬ Shadowed m k → lookupDeclInMap m k = Result.ok none)

/-- `Map::sorted_sources_uncached` over a declaration map satisfying `DeclRowsLookup`: the returned
`(key, source)` list has strictly ascending keys, every entry resolves via
`Map::get_sorted_value_uncached` to the map's lookup at its key, and every absent key is looked up
as absent. -/
def SortedSourcesAgrees : Prop :=
  ∀ (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (v : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)),
    DeclRowsLookup m →
    Kernel.storage.producer.Map.sorted_sources_uncached Kernel.U32.Insts.CoreHashHash
      core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32
      core.clone.CloneU32 DeclInst m = Result.ok v →
    (v.val.map fun e => e.1.val).Pairwise (· < ·) ∧
    (∀ e ∈ v.val, ∃ er d,
      Kernel.storage.producer.Map.get_sorted_value_uncached Kernel.U32.Insts.CoreHashHash
        core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash DeclInst m e.1 e.2 = Result.ok er ∧
      Kernel.storage.producer.EntryRef.as_ref er = Result.ok d ∧
      lookupDeclInMap m e.1 = Result.ok (some d)) ∧
    (∀ k, (∀ s, (k, s) ∉ v.val) → lookupDeclInMap m k = Result.ok none)

/-- The writer input of the fresh branch, by its invariants: every declaration it looks up sits at
its own key, and its declaration map's flat rows, if any, read through `Base::get_uncached`, are
its lookups. -/
structure WriterInputOK (input : Kernel.parse.Input) : Prop where
  keyName : ∀ k d, lookupDeclInMap input.env.decls k = Result.ok (some d) → d.«name» = k
  flat : DeclRowsLookup input.env.decls

/-- The fresh branch of `encode` with an empty bootstrap registry, as `snapshot::write` calls it
(`snapshot.rs:104`): the catalogue of the stream it writes is the input's. Its scope is an input
whose declaration map has no flat part or whose flat rows read through `Base::get_uncached` are its
lookups. -/
def FreshWriter : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode' wi si input (Slice.from [] (by simp)) (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    (∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)) →
    ∃ d, loadDirectory (formatOf source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      CatalogueEqAt input (.mapped (bytesOfL (abs w).bytes) d List.nil)

end Leap.Image
