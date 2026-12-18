module

public import LeapRefinement.Image.Index
public import LeapRefinement.Image.Metadata
public import LeapRefinement.Image.Registry

/-!
# The flat image decoder

The `decode` specification for a flat image: the partial structural format equations on the
exact bytes under the format `f`. It decodes the whole projection (`decodeProjection`) and succeeds when the
derived sections agree with it (`IndexIntegrity`), the node and metadata records satisfy `MetadataAgrees` and, for
a bootstrap image, the registry's owner table agrees with the declaration records (`RegistryOwnership`) and its
level entries marked without parameters are closed levels (`RegistryLevelsClosed`). Only
success or failure is exposed.

Its result is the rows a source determines (`ImageRows`): the name keys and displays, the levels and nodes as the
arrays they are in the file, the declaration records, the group count and the registry. Node and level handles are
not canonical, so a source supplies these arrays exactly, order and duplicates included: a handle-indexed
source projection whose syntax the source premises relate to its captured cells. The
metadata, the hash tables, the declaration index, the hinted set and the free-variable cache are constrained only
by the agreement. The group count is the number of declaration groups admitted into the source (a block counts
once), not the number of declaration records. Padding, alignment bytes and unreferenced `BYTES`, `WORDS`, `EXTRA`,
`LEVEL_ARGS` and `WIDE_MASKS` entries are unconstrained; every `NATS` and `STRS` record is decoded because both
sections are page-cached.

This file is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The rows of an image a source determines. -/
structure ImageRows where
  keys : Array (KeyView Nat)
  display : Array String
  levels : Array (LevelView Nat)
  nodes : Array (NodeView Nat)
  decls : Array (RowView Nat)
  count : Nat
  registry : Option RegistryProjection

/-- The source-determined rows of a projection. -/
def ImageProjection.rows (V : ImageProjection) : ImageRows :=
  ⟨V.keys, V.display, V.levels, V.nodes, V.decls, V.count, V.registry⟩

/-- The derived sections and metadata of the image `b` agree with its projection `V`. -/
def DerivedAgree (f : ImageFormat) (b : ByteArray) (V : ImageProjection) : Prop :=
  IndexIntegrity f b V ∧ MetadataAgrees V ∧
    ∀ R, V.registry = some R → RegistryOwnership V R ∧ RegistryLevelsClosed V R

/-- The flat image decoder. -/
noncomputable def decode (f : ImageFormat) (b : ByteArray) : Option ImageRows := by
  classical
  exact ((decodeProjection f b).filter fun V => decide (DerivedAgree f b V)).map ImageProjection.rows

theorem decode_eq_some {f : ImageFormat} {b : ByteArray} {r : ImageRows} :
    decode f b = some r ↔ ∃ V, decodeProjection f b = some V ∧ DerivedAgree f b V ∧ V.rows = r := by
  classical
  unfold decode
  cases h : decodeProjection f b with
  | none => simp
  | some W =>
    by_cases hA : DerivedAgree f b W
    · simp [Option.filter_some, hA]
    · simp [Option.filter_some, hA]

/-- The decoder is a partial function of the bytes. -/
theorem decode_functional {f : ImageFormat} {b : ByteArray} {r r' : ImageRows}
    (h : decode f b = some r) (h' : decode f b = some r') : r = r' :=
  Option.some.inj (h.symm.trans h')

end Leap.Image
