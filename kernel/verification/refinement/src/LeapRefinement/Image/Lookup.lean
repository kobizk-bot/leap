module

public import LeapRefinement.Image.Records

/-!
# Lookups on a flat image

The three-valued result of a lazy lookup, the page a record access forces, and the independent
declaration lookup through the dense declaration index (`storage.rs::Map::get_base`, the
`MappedDense` branch, over `Pages::get`).
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The outcome of a lookup: a value, absence, or no return (a panic on malformed data). -/
inductive Readback (α : Type) where
  | present (value : α)
  | absent
  | nonreturn
  deriving DecidableEq, Repr

/-- `Pages::get i` over a sequence of `len` records with `pageLen` records per page: decoding the
record's whole page, which fails if any record of that page is malformed. Outside the sequence it is
a panic. -/
def pageGet {α : Type} (pageLen : Nat) (decode : Nat → Option α) (len i : Nat) : Option α :=
  if i < len then
    let lo := i / pageLen * pageLen
    if (List.range (min len (lo + pageLen) - lo)).all fun k => (decode (lo + k)).isSome then
      decode i
    else none
  else none

/-- The declaration at numeric key `k` of the image's base: the dense index slot, then the
indicated one-based row, whose stored key must be `k`. -/
def baseDecl (b : ByteArray) (d : Directory) (k : Nat) : Readback (RowView Nat) :=
  if k < d.countOf DECL_INDEX then
    match u32At b d DECL_INDEX k with
    | none => .nonreturn
    | some 0 => .absent
    | some (id + 1) =>
      match pageGet 4 (decodeDecl b d) (d.countOf DECLS) id with
      | none => .nonreturn
      | some (k', row) => if k' = k then .present row else .absent
  else .absent

/-- A cell of a packed base sequence of `len` records: present when its page decodes, absent
outside the sequence (`Base::get` returns `None` there), no return on a malformed page. -/
def baseCell {α : Type} (pageLen : Nat) (decode : Nat → Option α) (len i : Nat) : Readback α :=
  if i < len then
    match pageGet pageLen decode len i with
    | some v => .present v
    | none => .nonreturn
  else .absent

/-- The node, metadata, level, name-key and display cells of a mapped base. -/
def nodeCell (b : ByteArray) (d : Directory) : Nat → Readback (NodeView Nat) :=
  baseCell 64 (decodeNode b d) (d.countOf PACKED_NODES)
def metaCell (b : ByteArray) (d : Directory) : Nat → Readback WireMeta :=
  baseCell 64 (decodeMeta b d) (d.countOf PACKED_NODES)
def levelCell (b : ByteArray) (d : Directory) : Nat → Readback (LevelView Nat) :=
  baseCell 64 (decodeLevel b d) (d.countOf LEVELS)
def keyCell (b : ByteArray) (d : Directory) : Nat → Readback (KeyView Nat) :=
  baseCell 8 (decodeName b d) (d.countOf NAMES)
def displayCell (b : ByteArray) (d : Directory) : Nat → Readback String :=
  baseCell 8 (decodeDisplay b d) (d.countOf NAMES)

end Leap.Image
