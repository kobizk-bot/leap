module

public import LeapRefinement.Image.Directory
public import SessionTheory.Views

/-!
# Records of a flat image

The record layouts of a flat image's sections, and one decoder per record. Pool references are `(offset, length)`
word pairs into `WORDS`, or `(lo, hi, length)` triples into `BYTES` at byte offset `lo + hi * 2^32`.
- A packed node (`PACKED_NODES`) is four `u32` words `[a, b, u, metaWord]`, combining payload and inline metadata:
  `kind = metaWord % 256` (tags 0–10: bound, free, sort, const, app, lam, pi, let, proj, nat literal, string literal),
  `flags = metaWord / 256 % 256` (polymorphic bit at bit 0 and 7-bit saturated free-variable bound in bits 1–7, with
  `127` resolved by lookup in `FREE_BOUNDS`), and `rng = metaWord / 65536` (loose-variable bound saturated at
  `2^16 - 1`). Unary kinds (`0, 1, 2, 9, 10`) require `b = 0`; `let` and `proj` index a `[u32; 2]` pair in `EXTRA`;
  `const` encodes empty (`b = 0`), single inline (`b` with bit 31 set), or length-prefixed pooled levels in
  `LEVEL_ARGS` at `b - 1`; `nat` and `str` index `NATS` and `STRS` (`[lo, hi, len]` triples into `BYTES`, UTF-8 for
  `STRS`). The metadata regime `(u, rng)` is `WideBound` (`rng = 2^16 - 1`, `u` indexing `WIDE_MASKS` with bit 31 set
  and `u ≠ 2^32 - 1`, value `≥ 2^16 - 1`, mask `2^64 - 1`), `AllShort` (`rng < 2^16 - 1`, `u = 2^32 - 1`, mask
  `2^64 - 1`), `Inline` (`rng < 2^16 - 1`, bit 31 of `u` clear), or `WideMask` (`rng ≤ 64`, `u` indexing `WIDE_MASKS`
  with bit 31 set, value `≥ 2^31` and `≠ 2^64 - 1`).
- A level is three words: tag (zero, param, succ, max, imax) and operands.
- A name is eight words: tag (root, string, number), parent, the component's byte reference and the display
  string's byte reference.
- A declaration is eight words: key, parameter list reference, type, kind tag, flags (unsafe bit 0, partial bit 1,
  nothing above), and its payload reference in `WORDS`: the kind's fields, then from `identityPrefix` on the
  identity suffix.

A decoder is partial: it fails on an index outside its section, an unknown tag, an invalid escape or flag word,
or bytes that are not UTF-8. The correspondence with the kernel's decoder is the agreement lemma's.

This file defines the record format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The byte range of section `id` in a loaded directory. -/
abbrev Directory.lo (d : Directory) (id : Nat) : Nat := (d.rangeOf id).1
abbrev Directory.hi (d : Directory) (id : Nat) : Nat := (d.rangeOf id).2

/-- The `j`-th little-endian word of `width` bytes of section `id`, within the section. -/
def wordAt (b : ByteArray) (d : Directory) (id width j : Nat) : Option Nat :=
  if d.lo id + width * (j + 1) ≤ d.hi id then leNat b (d.lo id + width * j) width else none

def u32At (b : ByteArray) (d : Directory) (id j : Nat) : Option Nat := wordAt b d id 4 j
def u64At (b : ByteArray) (d : Directory) (id j : Nat) : Option Nat := wordAt b d id 8 j

/-- The `u32` words `[start, start + len)` of section `id` (`&image.u32s(id)[start..start + len]`):
`none` when the range leaves the section's words, including an empty range starting past them. -/
def u32Slice (b : ByteArray) (d : Directory) (id start len : Nat) : Option (List Nat) :=
  if start + len ≤ (d.hi id - d.lo id) / 4 then (List.range len).mapM fun k => u32At b d id (start + k)
  else none

/-- Record `i` of `width` words of section `id` (`snapshot.rs::record`). -/
def record (b : ByteArray) (d : Directory) (id width i : Nat) : Option (List Nat) :=
  u32Slice b d id (i * width) width

/-- `snapshot.rs::bytes`: `len` bytes of `BYTES` at the offset `lo | hi << 32`. -/
def poolBytes (b : ByteArray) (d : Directory) (lo hi len : Nat) : Option (List UInt8) :=
  let offset := lo + hi * 2 ^ 32
  if d.lo BYTES + offset + len ≤ d.hi BYTES then bytesAt b (d.lo BYTES + offset) len else none

/-- `snapshot.rs::words`: `len` words of `WORDS` at `offset`. -/
def poolWords (b : ByteArray) (d : Directory) (offset len : Nat) : Option (List Nat) :=
  u32Slice b d WORDS offset len

/-- The little-endian natural number of a byte string (`BigUint::from_bytes_le`). -/
def natOfBytesLE : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * natOfBytesLE xs

def utf8 (bs : List UInt8) : Option String := String.fromUTF8? (ByteArray.mk bs.toArray)

/-- Index into a decoded list; out of range is a panic. -/
def idx (xs : List Nat) (i : Nat) : Option Nat := xs[i]?

def wideBit : Nat := 2 ^ 31
def uAll : Nat := 2 ^ 32 - 1
def u16Max : Nat := 2 ^ 16 - 1
def freeSat : Nat := 127

/-- A validated v10 packed node record `[a, b, u, metaWord]` of `PACKED_NODES`. -/
structure PackedRecord where
  a : Nat
  b : Nat
  u : Nat
  kind : Nat
  flags : Nat
  rng : Nat
  deriving DecidableEq, Repr

/-- `decode_nat`: a `NATS` record `[lo, hi, len]` decoded as a little-endian natural from `BYTES`. -/
def decodeNat (b : ByteArray) (d : Directory) (i : Nat) : Option Nat := do
  let r ← record b d NATS 3 i
  pure (natOfBytesLE (← poolBytes b d (← idx r 0) (← idx r 1) (← idx r 2)))

/-- `decode_str`: a `STRS` record `[lo, hi, len]` decoded as a UTF-8 string from `BYTES`. -/
def decodeStr (b : ByteArray) (d : Directory) (i : Nat) : Option String := do
  let r ← record b d STRS 3 i
  utf8 (← poolBytes b d (← idx r 0) (← idx r 1) (← idx r 2))

/-- The `(nodeId, freeBound)` pairs of the `FREE_BOUNDS` records, in record order. -/
def freeBoundPairs (b : ByteArray) (d : Directory) : Option (List (Nat × Nat)) :=
  (List.range (d.countOf FREE_BOUNDS)).mapM fun j => do
    pure ((← u32At b d FREE_BOUNDS (2 * j)), (← u32At b d FREE_BOUNDS (2 * j + 1)))

/-- `PackedNode::from_raw_words` followed by `snapshot/decode.rs::decode_packed_node` checks on
record `i` of `PACKED_NODES`. -/
def decodePacked (b : ByteArray) (d : Directory) (i : Nat) : Option PackedRecord := do
  let r ← record b d PACKED_NODES 4 i
  let a ← idx r 0
  let b' ← idx r 1
  let u ← idx r 2
  let metaWord ← idx r 3
  let kind := metaWord % 256
  let flags := metaWord / 256 % 256
  let rng := metaWord / 65536
  if kind > 10 then none
  if rng = u16Max ∧ (u / wideBit % 2 = 0 ∨ u = uAll) then none
  match kind with
  | 0 | 1 | 2 | 9 | 10 => if b' ≠ 0 then none
  | _ => pure ()
  if rng = u16Max then
    let w ← u64At b d WIDE_MASKS (u % wideBit)
    if w < u16Max then none
  else if u = uAll then
    pure ()
  else if u / wideBit % 2 = 0 then
    pure ()
  else
    let mask ← u64At b d WIDE_MASKS (u % wideBit)
    if mask < 2 ^ 31 ∨ mask = 2 ^ 64 - 1 then none
    if rng > 64 then none
  match kind with
  | 7 | 8 =>
    if b' ≥ d.countOf EXTRA then none
  | 3 =>
    if b' = 0 ∨ b' / wideBit % 2 = 1 then
      pure ()
    else
      let off := b' - 1
      let len ← u32At b d LEVEL_ARGS off
      let _ ← u32Slice b d LEVEL_ARGS (off + 1) len
      pure ()
  | 9 =>
    if a ≥ d.countOf NATS then none
  | 10 =>
    if a ≥ d.countOf STRS then none
  | _ => pure ()
  pure ⟨a, b', u, kind, flags, rng⟩

/-- `decode_node`: v10 packed node at `PACKED_NODES[i]` projected to `NodeView Nat`. -/
def decodeNode (b : ByteArray) (d : Directory) (i : Nat) : Option (NodeView Nat) := do
  let p ← decodePacked b d i
  match p.kind with
  | 0 => pure (.bound p.a)
  | 1 => pure (.free p.a)
  | 2 => pure (.sort p.a)
  | 3 => do
    let ls ← if p.b = 0 then pure []
      else if p.b / wideBit % 2 = 1 then pure [p.b % wideBit]
      else do
        let off := p.b - 1
        let len ← u32At b d LEVEL_ARGS off
        u32Slice b d LEVEL_ARGS (off + 1) len
    pure (.const p.a ls)
  | 4 => pure (.app p.a p.b)
  | 5 => pure (.lam p.a p.b)
  | 6 => pure (.pi p.a p.b)
  | 7 => do
    let e ← record b d EXTRA 2 p.b
    pure (.letE p.a (← idx e 0) (← idx e 1))
  | 8 => do
    let e ← record b d EXTRA 2 p.b
    pure (.proj (← idx e 0) (← idx e 1) p.a)
  | 9 => do pure (.natLit (← decodeNat b d p.a))
  | 10 => do pure (.strLit (← decodeStr b d p.a))
  | _ => none

/-- Term metadata on the wire: loose-variable bound, dependency mask, free-variable field and
polymorphic bit. -/
structure WireMeta where
  loose : Nat
  mask : Nat
  free : Nat
  poly : Bool
  deriving DecidableEq, Repr

/-- `decode_meta`: v10 metadata decoded from `PACKED_NODES[i]`, resolving `WIDE_MASKS` and
`FREE_BOUNDS` (`scope_backend.rs::meta_from_packed`, `meta_slow`). -/
def decodeMeta (b : ByteArray) (d : Directory) (i : Nat) : Option WireMeta := do
  let p ← decodePacked b d i
  let freeInline := p.flags / 2
  let free ← if freeInline < freeSat then pure freeInline
    else do
      let fb ← freeBoundPairs b d
      fb.lookup i
  let poly := decide (p.flags % 2 = 1)
  if p.rng = u16Max then
    let w ← u64At b d WIDE_MASKS (p.u % wideBit)
    pure ⟨w, 2 ^ 64 - 1, free, poly⟩
  else if p.u = uAll then
    pure ⟨p.rng, 2 ^ 64 - 1, free, poly⟩
  else if p.u / wideBit % 2 = 0 then
    pure ⟨p.rng, p.u, free, poly⟩
  else
    let mask ← u64At b d WIDE_MASKS (p.u % wideBit)
    pure ⟨p.rng, mask, free, poly⟩

/-- `decode_level`. -/
def decodeLevel (b : ByteArray) (d : Directory) (i : Nat) : Option (LevelView Nat) := do
  let r ← record b d LEVELS 3 i
  match ← idx r 0 with
  | 0 => pure .zero
  | 1 => do pure (.param (← idx r 1))
  | 2 => do pure (.succ (← idx r 1))
  | 3 => do pure (.max (← idx r 1) (← idx r 2))
  | 4 => do pure (.imax (← idx r 1) (← idx r 2))
  | _ => none

/-- `decode_name`. -/
def decodeName (b : ByteArray) (d : Directory) (i : Nat) : Option (KeyView Nat) := do
  let r ← record b d NAMES 8 i
  match ← idx r 0 with
  | 0 => pure .root
  | 1 => do pure (.str (← idx r 1) (← utf8 (← poolBytes b d (← idx r 2) (← idx r 3) (← idx r 4))))
  | 2 => do pure (.num (← idx r 1) (natOfBytesLE (← poolBytes b d (← idx r 2) (← idx r 3) (← idx r 4))))
  | _ => none

/-- `decode_display`. -/
def decodeDisplay (b : ByteArray) (d : Directory) (i : Nat) : Option String := do
  let r ← record b d NAMES 8 i
  utf8 (← poolBytes b d (← idx r 5) (← idx r 6) (← idx r 7))

/-- The kind payload of a declaration record. -/
def decodeKind (b : ByteArray) (d : Directory) (tag : Nat) (p : List Nat) :
    Option (KindView Nat) :=
  match tag with
  | 0 => pure .axiomRow
  | 1 => do
    let hints ← match ← idx p 1 with
      | 0 => pure Metalean.Export.Hints.opaque
      | 1 => pure .abbrev
      | 2 => do pure (.regular (← idx p 2))
      | _ => none
    pure (.definition (← idx p 0) hints)
  | 2 => pure .opaqueRow
  | 3 => do
    let np ← idx p 0
    let ni ← idx p 1
    let recursive ← idx p 2
    let reflexive ← idx p 7
    let nested ← idx p 8
    let ctors ← poolWords b d (← idx p 3) (← idx p 4)
    let all ← poolWords b d (← idx p 5) (← idx p 6)
    pure (.former np ni ctors (recursive ≠ 0) (reflexive ≠ 0) nested all (← idx p 9) (← idx p 10))
  | 4 => do pure (.ctor (← idx p 0) (← idx p 1) (← idx p 2))
  | 5 => do
    let n ← idx p 7
    let offset ← idx p 6
    -- `checked_mul` of the rule count by three.
    if n * 3 ≥ 2 ^ 32 then none
    let ws ← poolWords b d offset (n * 3)
    let rules ← (List.range n).mapM fun k => do
      pure (⟨← idx ws (3 * k), ← idx ws (3 * k + 1), ← idx ws (3 * k + 2)⟩ : RuleView Nat)
    pure (.recursor (← idx p 0) (← idx p 1) (← idx p 2) (← idx p 3) rules ((← idx p 4) ≠ 0)
      (← idx p 5))
  | 6 => do pure (.quotient (← utf8 (← poolBytes b d (← idx p 0) (← idx p 1) (← idx p 2))))
  | _ => none

/-- The identity suffix of a declaration record. -/
def decodeIdentity (b : ByteArray) (d : Directory) (q : List Nat) :
    Option (Option (IdentityView Nat)) := do
  match ← idx q 0 with
  | 0 => pure none
  | 1 => do pure (some (.body (← idx q 1) false))
  | 2 => do pure (some (.body (← idx q 1) true))
  | 5 => do
    let ws ← (List.range 4).mapM fun k => idx q (k + 1)
    -- The four words form a 128-bit value, the first word most significant.
    pure (some (.theoremHash (ws.foldl (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) 0)))
  | 3 => do
    let np ← idx q 1
    let ni ← idx q 2
    let nested ← idx q 3
    let recursive ← idx q 4
    let reflexive ← idx q 5
    let ctors ← poolWords b d (← idx q 6) (← idx q 7)
    let all ← poolWords b d (← idx q 8) (← idx q 9)
    pure (some (.former np ni ctors all nested (recursive ≠ 0) (reflexive ≠ 0) ((← idx q 10) ≠ 0)))
  | 4 => do pure (some (.ctor (← idx q 1) (← idx q 2) (← idx q 3) ((← idx q 4) ≠ 0)))
  | _ => none

/-- Where the identity suffix starts in the payload of each kind: after the eight recursor fields for tag 5. An
unknown kind tag has already failed in `decodeKind`. -/
def identityPrefix : Nat → Nat
  | 0 | 2 => 0
  | 1 | 4 | 6 => 3
  | 3 => 11
  | 5 => 8
  | _ => 8

/-- `decode_decl_entry`: the declaration's key and its row. -/
def decodeDecl (b : ByteArray) (d : Directory) (i : Nat) : Option (Nat × RowView Nat) := do
  let r ← record b d DECLS 8 i
  let p ← poolWords b d (← idx r 6) (← idx r 7)
  let tag ← idx r 4
  let kind ← decodeKind b d tag p
  let pre := identityPrefix tag
  if pre > p.length then none
  let identity ← decodeIdentity b d (p.drop pre)
  let flags ← idx r 5
  if flags / 4 ≠ 0 then none
  let name ← idx r 0
  let params ← poolWords b d (← idx r 1) (← idx r 2)
  let ty ← idx r 3
  let row : RowView Nat :=
    { name := name, params := params, ty := ty, kind := kind,
      unsafeFlag := decide (flags % 2 = 1), partialFlag := decide (flags / 2 % 2 = 1),
      identity := identity }
  pure (name, row)

end Leap.Image
