module

public import LeapRefinement.Image.Bootstrap

/-!
# The decoded projection of an image

The independent traversal of a
whole image. After the directory checks it decodes every record of the name, level, literal
(`NATS`, `STRS`), packed-node (node and metadata) and declaration sections in order, validates the
sorted `FREE_BOUNDS` table, and decodes the bootstrap registry with its own cursor (an export base
has an empty bootstrap section).

The derived sections (the hash tables, the dense declaration index, the hint index and the
free-variable cache) are not part of the projection; `Image/Index.lean` states what they must be
relative to it, and `hintIds` and `freeNamePairs` read the last two. Padding, alignment bytes and
unreferenced `BYTES`, `WORDS`, `EXTRA`, `LEVEL_ARGS` and `WIDE_MASKS` entries are unconstrained;
every `NATS` and `STRS` record is decoded because both sections are page-cached.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

structure ImageProjection where
  keys : Array (KeyView Nat)
  display : Array String
  levels : Array (LevelView Nat)
  nodes : Array (NodeView Nat)
  metadata : Array WireMeta
  decls : Array (RowView Nat)
  count : Nat
  registry : Option RegistryProjection

/-- Decode records `0 … n - 1`. -/
def decodeAll {α : Type} (decode : Nat → Option α) (n : Nat) : Option (Array α) :=
  ((List.range n).mapM decode).map List.toArray

/-- The bytes of section `id`. -/
def sectionBytes (b : ByteArray) (d : Directory) (id : Nat) : Option (List UInt8) :=
  bytesAt b (d.lo id) (d.hi id - d.lo id)

/-- The node ids of the `HINTS` records `(low word, id)`, in record order. -/
def hintIds (b : ByteArray) (d : Directory) : Option (List Nat) :=
  (List.range (d.countOf HINTS)).mapM fun j => u32At b d HINTS (2 * j + 1)

/-- The `(variable, node)` pairs of the `FREE_NAMES` records, in record order. -/
def freeNamePairs (b : ByteArray) (d : Directory) : Option (List (Nat × Nat)) :=
  (List.range (d.countOf FREE_NAMES)).mapM fun j => do
    pure ((← u32At b d FREE_NAMES (2 * j)), (← u32At b d FREE_NAMES (2 * j + 1)))

/-- Check that `FREE_BOUNDS` pairs have strictly increasing node ids below `packedLen` and
bounds at least `freeSat` (`scope_backend.rs::from_image_parts`). -/
def freeBoundsOK (packedLen : Nat) (pairs : List (Nat × Nat)) : Bool :=
  go none pairs
where
  go : Option Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | prev, (id, bound) :: rest =>
    decide (id < packedLen ∧ freeSat ≤ bound ∧ (∀ p, prev = some p → p < id)) && go (some id) rest

/-- `decodeProjection`: the directory, then every record of every decoded section and `FREE_BOUNDS`. -/
def decodeProjection (f : ImageFormat) (b : ByteArray) : Option ImageProjection := do
  let d ← (loadDirectory f b).toOption
  let keys ← decodeAll (decodeName b d) (d.countOf NAMES)
  let display ← decodeAll (decodeDisplay b d) (d.countOf NAMES)
  let levels ← decodeAll (decodeLevel b d) (d.countOf LEVELS)
  let _ ← decodeAll (decodeNat b d) (d.countOf NATS)
  let _ ← decodeAll (decodeStr b d) (d.countOf STRS)
  let fb ← freeBoundPairs b d
  if !freeBoundsOK (d.countOf PACKED_NODES) fb then none
  let nodes ← decodeAll (decodeNode b d) (d.countOf PACKED_NODES)
  let metadata ← decodeAll (decodeMeta b d) (d.countOf PACKED_NODES)
  let decls ← decodeAll (decodeDecl b d) (d.countOf DECLS)
  let boot ← sectionBytes b d BOOTSTRAP
  let registry ← if f.bootstrap then
      (decodeRegistry boot (d.countOf DECLS) (d.countOf NAMES)).map some
    else if boot = [] then some none else none
  pure ⟨keys, display, levels, nodes, metadata, decls.map (·.2), d.count, registry⟩

end Leap.Image
