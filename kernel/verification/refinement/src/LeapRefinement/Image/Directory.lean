module

/-!
# The flat image envelope and section directory

A flat image's header and section directory (format v10, twenty sections), read with bounds checked in natural
numbers. It returns the declaration count and each section's record count and byte range, or the check that
fails. The format is indexed by the reading context `ImageFormat`: the build's ABI fingerprint, the expected source
identity, the target's `usize` and `isize` bounds and whether a bootstrap image is expected. An image valid at one
index is not valid at another.

Checks that are properties of the format: the magic, version and hash id; the ABI fingerprint and the source
identity; the section count and the file length; each directory entry's id, width, offset (contiguous after the
previous section, a multiple of eight) and its end within the file; the last section ending at the file length;
the count relations of `countsOK`; the hint table's length and its final word; and the table capacities of
`capacityOK`. Checks that are resource bounds of the reading target, not of the format: a record count at most
`usize::MAX` (`countRange`), a section's byte length at most `isize::MAX` (`bounds`), and the `u64` overflow
checks of `checkedU64` (`overflow`).

This file defines the directory format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

/-! ### Bytes -/

/-- The little-endian natural number of `len` bytes at `off`, if they are in bounds. -/
def leNat (b : ByteArray) (off len : Nat) : Option Nat :=
  if off + len ≤ b.size then
    some ((List.range len).foldr (fun i acc => (b.get! (off + i)).toNat + 256 * acc) 0)
  else none

/-- The bytes `[off, off + len)`, if they are in bounds. -/
def bytesAt (b : ByteArray) (off len : Nat) : Option (List UInt8) :=
  if off + len ≤ b.size then some ((List.range len).map fun i => b.get! (off + i)) else none

/-! ### The format -/

/-- Section identifiers, one-based, in directory order. -/
def PACKED_NODES := 1
def EXTRA := 2
def LEVEL_ARGS := 3
def WIDE_MASKS := 4
def NATS := 5
def STRS := 6
def LEVELS := 7
def NAMES := 8
def DECLS := 9
def WORDS := 10
def BYTES := 11
def HINTS := 12
def HINT_TABLE := 13
def LEVEL_TABLE := 14
def NAME_TABLE := 15
def DISPLAY_TABLE := 16
def DECL_INDEX := 17
def FREE_NAMES := 18
def FREE_BOUNDS := 19
def BOOTSTRAP := 20

def sectionCount : Nat := 20

/-- The record width of each section. -/
def widths : List Nat := [16, 8, 4, 8, 12, 12, 12, 32, 32, 4, 1, 8, 4, 8, 8, 8, 4, 8, 8, 1]

/-- `b"leapbase"`. -/
def magic : List UInt8 := [0x6c, 0x65, 0x61, 0x70, 0x62, 0x61, 0x73, 0x65]

def version : Nat := 10

/-- `b"leap-splitmix32-v1\0\0\0\0\0\0"`. -/
def hashId : List UInt8 :=
  [0x6c, 0x65, 0x61, 0x70, 0x2d, 0x73, 0x70, 0x6c, 0x69, 0x74, 0x6d, 0x69, 0x78, 0x33, 0x32, 0x2d,
    0x76, 0x31, 0, 0, 0, 0, 0, 0]

/-- Header bytes: magic, seven words, the hash identifier and one 32-byte directory entry per
section. -/
def headerLen : Nat := 8 + 8 * 7 + 24 + sectionCount * 32

/-- The build's view of an image: its ABI fingerprint, the expected source identity (the export's
length and timestamp, or zeros for a bootstrap image), the target's pointer-sized bounds, and
whether it is a bootstrap image (with a registry) or an export base (with none). -/
structure ImageFormat where
  abi : Nat
  source : Nat × Nat
  usizeMax : Nat
  isizeMax : Nat
  bootstrap : Bool

/-- The error branches of `Image::load`. `eof` is a short read of the header. -/
inductive LoadError where
  | eof
  | format
  | hashAbi
  | identity
  | sizeMismatch
  | overflow
  | directory
  | bounds
  | countRange
  | counts
  | hints
  | capacity
  deriving DecidableEq, Repr

/-- A loaded directory: the declaration count, each section's record count and byte range
`[offset, offset + count * width)`. -/
structure Directory where
  count : Nat
  counts : List Nat
  offsets : List Nat
  deriving Repr

/-! ### The loader -/

/-- Read a word at the cursor, or fail with a short read. -/
def readWord (b : ByteArray) (pos : Nat) : Except LoadError (Nat × Nat) :=
  match leNat b pos 8 with
  | some w => .ok (w, pos + 8)
  | none => .error .eof

/-- Read `len` raw bytes at the cursor, or fail with a short read. -/
def readBytes (b : ByteArray) (pos len : Nat) : Except LoadError (List UInt8 × Nat) :=
  match bytesAt b pos len with
  | some bs => .ok (bs, pos + len)
  | none => .error .eof

/-- `u64` arithmetic: `none` on overflow. -/
def checkedU64 (n : Nat) : Option Nat := if n < 2 ^ 64 then some n else none

/-- `v & !7` on a word. -/
def alignDown8 (v : Nat) : Nat := v / 8 * 8

/-- The next multiple of eight. -/
def alignUp8 (v : Nat) : Nat := alignDown8 (v + 7)

/-- One directory entry: section `i` (zero-based) starting at the aligned end `endPos`. Returns
the record count, the offset and the next aligned end. -/
def readEntry (f : ImageFormat) (b : ByteArray) (i endPos pos : Nat) :
    Except LoadError ((Nat × Nat × Nat) × Nat) := do
  let (id, pos) ← readWord b pos
  let (width, pos) ← readWord b pos
  let (n, pos) ← readWord b pos
  let (offset, pos) ← readWord b pos
  let some bytes := checkedU64 (n * width) | .error .overflow
  if id ≠ i + 1 ∨ width ≠ widths.getD i 0 ∨ offset ≠ endPos ∨ offset % 8 ≠ 0 then
    .error .directory
  let some sum := checkedU64 (offset + bytes) | .error .overflow
  let some padded := checkedU64 (sum + 7) | .error .overflow
  let next := alignDown8 padded
  if next > b.size ∨ bytes > f.isizeMax then .error .bounds
  if n > f.usizeMax then .error .countRange
  .ok ((n, offset, next), pos)

/-- The directory loop over sections `i, …, sectionCount - 1`. -/
def readEntries (f : ImageFormat) (b : ByteArray) :
    (fuel i endPos pos : Nat) → Except LoadError (List Nat × List Nat × Nat)
  | 0, _, endPos, _ => .ok ([], [], endPos)
  | fuel + 1, i, endPos, pos => do
    let ((n, offset, next), pos) ← readEntry f b i endPos pos
    let (ns, offs, last) ← readEntries f b fuel (i + 1) next pos
    .ok (n :: ns, offset :: offs, last)

/-- The record count of section `id` (one-based). -/
def Directory.countOf (d : Directory) (id : Nat) : Nat := d.counts.getD (id - 1) 0

/-- The byte range of section `id` (one-based). -/
def Directory.rangeOf (d : Directory) (id : Nat) : Nat × Nat :=
  let off := d.offsets.getD (id - 1) 0
  (off, off + d.countOf id * widths.getD (id - 1) 0)

/-- The count relations `Image::load` checks after the directory. -/
def countsOK (c : Nat → Nat) (u32Max : Nat) : Bool :=
  c EXTRA ≤ u32Max ∧ c LEVEL_ARGS < 2 ^ 31 ∧ c WIDE_MASKS < 2 ^ 31 - 1 ∧
    c NATS ≤ u32Max ∧ c STRS ≤ u32Max ∧ c FREE_BOUNDS ≤ c PACKED_NODES ∧
    c DECL_INDEX = c NAMES ∧ c LEVELS ≠ 0 ∧ c NAMES ≠ 0 ∧ c DECLS ≤ c NAMES ∧
    c PACKED_NODES < u32Max ∧ c NAMES ≤ u32Max ∧ c LEVELS ≤ u32Max

/-- The number of hint keys of an image of `nodes` nodes and `names` names
(`hint_index::keys`). -/
def hintKeys (nodes names : Nat) : Nat := nodes + names + 1

/-- A table's capacity: at least sixteen slots, a power of two, at most half full. -/
def capacityOK (slots entries : Nat) : Bool :=
  16 ≤ slots ∧ slots.isPowerOfTwo ∧ entries ≤ slots / 2

/-- `flat.rs::Image::load` on the bytes of a backing: the envelope, the directory and the checks
on counts, the hint directory and the table capacities. -/
def loadDirectory (f : ImageFormat) (b : ByteArray) : Except LoadError Directory := do
  let (mg, pos) ← readBytes b 0 8
  if mg ≠ magic then .error .format
  let (ver, pos) ← readWord b pos
  if ver ≠ version then .error .format
  let (h, pos) ← readBytes b pos 24
  if h ≠ hashId then .error .hashAbi
  let (abi, pos) ← readWord b pos
  if abi ≠ f.abi then .error .hashAbi
  let (len, pos) ← readWord b pos
  let (stamp, pos) ← readWord b pos
  if (len, stamp) ≠ f.source then .error .identity
  let (count, pos) ← readWord b pos
  if count > f.usizeMax then .error .countRange
  let (nsec, pos) ← readWord b pos
  if nsec ≠ sectionCount then .error .sizeMismatch
  let (flen, pos) ← readWord b pos
  if flen ≠ b.size then .error .sizeMismatch
  let (counts, offsets, last) ← readEntries f b sectionCount 0 headerLen pos
  let d : Directory := ⟨count, counts, offsets⟩
  if last ≠ b.size ∨ ¬ countsOK d.countOf (2 ^ 32 - 1) then .error .counts
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 then .error .hints
  if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  .ok d

end Leap.Image
