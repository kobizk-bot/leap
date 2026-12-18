module

public import LeapRefinement.Image.Records

/-!
# The bootstrap registry of an image

The `BOOTSTRAP` section read with its own cursor: the magic and the toolchain digest, the section identities
(module, section digest, provenance), zero padding to a word, the `(ordinal, row)` owner table with one entry per
declaration record, then per module its name, its direct imports, its section-local row tables and its
declaration rows, and nothing after.

A module's row tables map the local name, level and term indices of its section to handles of the image, a level
entry with the byte recording whether the level mentions a universe parameter; a declaration row holds the name
and display handles and the row's qualified address in the section (section digest and member index). A later
section that depends on the module resolves its references through these tables, so their contents are part of
the projection; where they lie in the section is not.

The toolchain and the identities are compared by the reader with the sections and toolchain its caller expects,
and a mismatch is refused; a returning load therefore has them equal to the expected ones, and the format does
not mention the expectation. An entry of a row table that is out of range, or a level byte above `1`, makes the
reader's accessor fail where it is used; the format does not exclude them.

This file defines the bootstrap format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

/-- `b"leap-stock-bootstrp2"`. -/
def bootMagic : List UInt8 :=
  [0x6c, 0x65, 0x61, 0x70, 0x2d, 0x73, 0x74, 0x6f, 0x63, 0x6b, 0x2d, 0x62, 0x6f, 0x6f, 0x74, 0x73,
    0x74, 0x72, 0x70, 0x32]

/-- A cursor over the bootstrap bytes: the remaining suffix. -/
abbrev Cursor := StateT (List UInt8) Option

def take (n : Nat) : Cursor (List UInt8) := fun rest =>
  if n ≤ rest.length then some (rest.take n, rest.drop n) else none

def u32LE (bs : List UInt8) : Nat := natOfBytesLE bs

def readU32 : Cursor Nat := do pure (u32LE (← take 4))

def readByte : Cursor Nat := do
  let bs ← take 1
  match bs with
  | [b] => pure b.toNat
  | _ => failure

/-- `Reader::count`: a `u32` count bounded by the remaining bytes over a minimum width. -/
def readCount (minWidth : Nat) : Cursor Nat := do
  let n ← readU32
  let rest ← get
  if n > rest.length / minWidth then failure
  pure n

def readText : Cursor String := do
  let len ← readCount 1
  match utf8 (← take len) with
  | some s => pure s
  | none => failure

def remaining : Cursor Nat := do pure (← get).length

/-- One module's identity in the registry. -/
structure BootIdentity where
  module : Nat
  digest : List UInt8
  provenance : Nat
  deriving DecidableEq, Repr

/-- A declaration row of a module: its name and display handles, and the qualified address of the row in the
module's section (the section digest and the member index). -/
structure BootRow where
  name : Nat
  display : Nat
  digest : List UInt8
  member : Nat
  deriving DecidableEq, Repr

/-- A module of the registry: its name, direct imports, and its section-local row tables, which map the
section's local name, level, term and declaration indices to handles of the image. A level entry carries the
level handle and the byte recording whether the level mentions a universe parameter. -/
structure BootModule where
  name : String
  direct : List Nat
  names : List Nat
  levels : List (Nat × Nat)
  terms : List Nat
  rows : List BootRow
  deriving DecidableEq, Repr

/-- The registry of a bootstrap image. -/
structure RegistryProjection where
  toolchain : List UInt8
  identities : List BootIdentity
  owners : List (Nat × Nat)
  modules : List BootModule
  deriving DecidableEq, Repr

def readIdentity : Cursor BootIdentity := do
  let module ← readU32
  let digest ← take 32
  let provenance ← readByte
  if provenance > 2 then failure
  pure ⟨module, digest, provenance⟩

/-- A counted table of `u32` entries. -/
def readU32Table : Cursor (List Nat) := do
  let n ← readCount 4
  (List.range n).mapM fun _ => readU32

/-- A counted table of 5-byte level entries: a `u32` handle and a byte. -/
def readLevelTable : Cursor (List (Nat × Nat)) := do
  let n ← readCount 5
  (List.range n).mapM fun _ => do pure ((← readU32), (← readByte))

/-- `read_id`: a handle below `bound`. -/
def readId (bound : Nat) : Cursor Nat := do
  let id ← readU32
  if id ≥ bound then failure
  pure id

def readRow (nameBound : Nat) : Cursor BootRow := do
  let name ← readId nameBound
  let display ← readId nameBound
  let digest ← take 32
  let member ← readU32
  pure ⟨name, display, digest, member⟩

def readModule (nameBound : Nat) : Cursor BootModule := do
  let name ← readText
  let direct ← readU32Table
  let names ← readU32Table
  let levels ← readLevelTable
  let terms ← readU32Table
  let n ← readCount 44
  let rows ← (List.range n).mapM fun _ => readRow nameBound
  pure ⟨name, direct, names, levels, terms, rows⟩

/-- The registry of a bootstrap section `bs` of an image with `declCount` declarations and
`nameBound` names. -/
def decodeRegistry (bs : List UInt8) (declCount nameBound : Nat) : Option RegistryProjection :=
  (go.run bs).bind fun (r, rest) => if rest = [] then some r else none
where
  go : Cursor RegistryProjection := do
    let mg ← take bootMagic.length
    if mg ≠ bootMagic then failure
    let toolchain ← take 32
    let count ← readCount 37
    let identities ← (List.range count).mapM fun _ => readIdentity
    let pad := (4 - (bs.length - (← remaining)) % 4) % 4
    let zeros ← take pad
    if zeros.any (· ≠ 0) then failure
    let n ← readCount 8
    if n ≠ declCount then failure
    let owners ← (List.range n).mapM fun _ => do
      let o ← readU32
      let r ← readU32
      pure (o, r)
    let modules ← identities.mapM fun _ => readModule nameBound
    pure ⟨toolchain, identities, owners, modules⟩

end Leap.Image
