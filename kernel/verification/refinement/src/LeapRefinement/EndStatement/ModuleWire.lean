module

/-! # Independent decoder for kernel section artifacts

`decodeSection` decodes wire structure only: row references (`WireRow` slot and index) are neither
resolved nor range-checked here. State-dependent checks
(registry lookups, self-reference ordering, arity, closedness, duplicate names, quotient/inductive
and partial-recheck guards) belong to `ReceiverAt`.

Every guard `decodeSection` enforces is checked by the Rust section reader
(`kernel/src/artifact/{wire,manifest,arena,decls,mod}.rs` at `f7b82d7bdb`), with no narrowing
beyond what the reader checks:
- magic `"leap-kernel-section"` and version `2` (`manifest.rs:63`, `wire.rs:3-4`);
- strict boolean flags (`0`/`1`) and valid UTF-8 text (`wire.rs:54-60,80-82`);
- strict discriminant tags for provenance (`manifest.rs:69-74`), names/levels/terms (`arena.rs`),
  block groups (`decls.rs:31-40`), hints, quotient kinds (`"type"|"ctor"|"lift"|"ind"`),
  declaration kinds, and identities (`decls.rs`);
- vector and text counts bounded by `rest.length / minWidth` (`wire.rs:67-73`);
- canonical `BigUint` limbs in `readBig`, rejecting a trailing zero limb (`arena.rs:399-401`);
- non-empty directory block (`0 < count`), `single → count = 1`, and
  `bootstrapInductive → tag = .stockBootstrap` (`decls.rs:37,311-313`);
- empty trailing bytes after the declaration payloads (`mod.rs:519`, `wire.rs:91-97`).

This file defines the section format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures. -/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement.ModuleWire

abbrev WireBytes := List UInt8
abbrev Field := StateT WireBytes Option
abbrev Digest := Vector UInt8 32

inductive TableKind where
  | name | level | term | decl
  deriving DecidableEq

inductive Provenance where
  | source | standIn | stockBootstrap
  deriving DecidableEq

structure SectionId where
  moduleName : String
  toolchain : Digest
  digest : Digest
  deriving DecidableEq

structure RowAddress where
  sectionId : SectionId
  table : TableKind
  index : Nat
  deriving DecidableEq

structure WireRow where
  slot : UInt32
  index : UInt32
  deriving DecidableEq

structure Manifest where
  toolchain : Digest
  tag : Provenance
  name : String
  direct : List (String × Digest)
  sparse : List (String × Digest)
  deriving DecidableEq

inductive NameRec where
  | root
  | str (parent : WireRow) (component : String)
  | num (parent : WireRow) (limbs : List Nat)
  deriving DecidableEq

inductive LevelRec where
  | zero
  | param (name : WireRow)
  | succ (u : WireRow)
  | max (u v : WireRow)
  | imax (u v : WireRow)
  deriving DecidableEq

inductive TermRec where
  | bound (index : Nat)
  | sort (level : WireRow)
  | const (decl : WireRow) (levels : List WireRow)
  | app (fn arg : WireRow)
  | lam (type body : WireRow)
  | pi (type body : WireRow)
  | letE (type value body : WireRow)
  | proj (owner : WireRow) (field : Nat) (subject : WireRow)
  | natLit (limbs : List Nat)
  | strLit (text : String)
  deriving DecidableEq

inductive BlockGroup where
  | single
  | «inductive»
  | «unsafe»
  | «partial»
  | bootstrapInductive
  deriving DecidableEq

structure DirMember where
  display : WireRow
  parent : Option Nat
  arity : Nat
  deriving DecidableEq

structure DirBlock where
  group : BlockGroup
  digest : Digest
  members : List DirMember
  deriving DecidableEq

inductive DefHint where
  | opaque | abbrev | regular (priority : Nat)
  deriving DecidableEq

structure RuleRec where
  ctor : WireRow
  fields : Nat
  rhs : WireRow
  deriving DecidableEq

inductive QuotKind where
  | type | ctor | lift | ind
  deriving DecidableEq

inductive KindRec where
  | axiom
  | definition (value : WireRow) (hint : DefHint)
  | opaque
  | inductive (params indices : Nat) (ctors : List WireRow) (recursive reflexive : Bool)
      (nested : Nat) (all : List WireRow) (resultLevel indexLevel : WireRow)
  | ctor (owner : WireRow) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (k : Bool) (owner : WireRow)
      (rules : List RuleRec)
  | quotient (kind : QuotKind)
  deriving DecidableEq

inductive IdentityRec where
  | absent
  | opaqueBody (body : WireRow)
  | theoremFingerprint (fingerprint : Nat)
  | former (params indices : Nat) (ctors all : List WireRow) (nested : Nat)
      (recursive reflexive unsafeFlag : Bool)
  | ctor (parent : WireRow) (params fields : Nat) (unsafeFlag : Bool)
  deriving DecidableEq

structure PayloadRec where
  unsafeFlag : Bool
  partialFlag : Bool
  params : List WireRow
  ty : WireRow
  kind : KindRec
  identity : IdentityRec
  deriving DecidableEq

structure SectionRecords where
  manifest : Manifest
  names : List NameRec
  levels : List LevelRec
  directory : List DirBlock
  terms : List TermRec
  payload : List PayloadRec
  deriving DecidableEq

def takeBytes (n : Nat) : Field WireBytes := fun xs =>
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

def reads {α : Type} (f : Field α) (input : WireBytes) (v : α) (rest : WireBytes) : Prop :=
  f input = some (v, rest)

def leValue (bs : WireBytes) : Nat :=
  bs.foldr (fun b n => b.toNat + 256 * n) 0

def readU32 : Field Nat := fun input => do
  let (bytes, rest) ← takeBytes 4 input
  pure (leValue bytes, rest)

def readCount (minWidth : Nat) : Field Nat := fun input => do
  let (n, rest) ← readU32 input
  guard (0 < minWidth ∧ n ≤ rest.length / minWidth)
  pure (n, rest)

def readByte : Field UInt8
  | [] => none
  | b :: rest => some (b, rest)

def readMany {α : Type} : Nat → Field α → Field (List α)
  | 0, _ => pure []
  | n + 1, f => do
    let x ← f
    let xs ← readMany n f
    pure (x :: xs)

def readVec {α : Type} (minWidth : Nat) (f : Field α) : Field (List α) := do
  let n ← readCount minWidth
  readMany n f

def readText : Field String := do
  let n ← readCount 1
  let bytes ← takeBytes n
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some text => pure text
  | none => failure

def readDigest : Field Digest := fun input =>
  if h : 32 ≤ input.length then
    some (⟨(input.take 32).toArray, by simp [Nat.min_eq_left h]⟩, input.drop 32)
  else
    none

def readFlag : Field Bool := do
  match ← readByte with
  | 0 => pure false
  | 1 => pure true
  | _ => failure

def readRawRow : Field (Nat × Nat) := do
  let slot ← readU32
  let index ← readU32
  pure (slot, index)

def readRow : Field WireRow := do
  let (slot, index) ← readRawRow
  pure ⟨UInt32.ofNat slot, UInt32.ofNat index⟩

def readBig : Field (List Nat) := do
  let limbs ← readVec 4 readU32
  guard (limbs.getLast?.all (· != 0))
  pure limbs

def readDependency : Field (String × Digest) := do
  let name ← readText
  let digest ← readDigest
  pure (name, digest)

def readProvenance : Field Provenance := do
  match ← readByte with
  | 0 => pure .source
  | 1 => pure .standIn
  | 2 => pure .stockBootstrap
  | _ => failure

def readManifestPrefix : Field Manifest := do
  let magic ← takeBytes 19
  guard (magic = "leap-kernel-section".toUTF8.data.toList)
  guard ((← readU32) = 2)
  let toolchain ← readDigest
  let tag ← readProvenance
  let name ← readText
  let direct ← readVec 36 readDependency
  pure ⟨toolchain, tag, name, direct, []⟩

def readName : Field NameRec := do
  match ← readByte with
  | 0 => pure .root
  | 1 => pure (.str (← readRow) (← readText))
  | 2 => pure (.num (← readRow) (← readBig))
  | _ => failure

def readLevel : Field LevelRec := do
  match ← readByte with
  | 0 => pure .zero
  | 1 => pure (.param (← readRow))
  | 2 => pure (.succ (← readRow))
  | 3 => pure (.max (← readRow) (← readRow))
  | 4 => pure (.imax (← readRow) (← readRow))
  | _ => failure

def readGroup : Field BlockGroup := do
  match ← readByte with
  | 0 => pure .single
  | 1 => pure .inductive
  | 2 => pure .unsafe
  | 3 => pure .partial
  | 4 => pure .bootstrapInductive
  | _ => failure

def readDirMember : Field DirMember := do
  let display ← readRow
  let hasParent ← readFlag
  let parent ← if hasParent then some <$> readU32 else pure none
  let arity ← readU32
  pure ⟨display, parent, arity⟩

def readDirBlock (tag : Provenance) : Field DirBlock := do
  let group ← readGroup
  let count ← readCount 13
  guard (0 < count)
  guard (group = .single → count = 1)
  guard (group = .bootstrapInductive → tag = .stockBootstrap)
  let digest ← readDigest
  let members ← readMany count readDirMember
  pure ⟨group, digest, members⟩

def readTerm : Field TermRec := do
  match ← readByte with
  | 0 => pure (.bound (← readU32))
  | 1 => pure (.sort (← readRow))
  | 2 => pure (.const (← readRow) (← readVec 8 readRow))
  | 3 => pure (.app (← readRow) (← readRow))
  | 4 => pure (.lam (← readRow) (← readRow))
  | 5 => pure (.pi (← readRow) (← readRow))
  | 6 => pure (.letE (← readRow) (← readRow) (← readRow))
  | 7 => pure (.proj (← readRow) (← readU32) (← readRow))
  | 8 => pure (.natLit (← readBig))
  | 9 => pure (.strLit (← readText))
  | _ => failure

def readHint : Field DefHint := do
  match ← readByte with
  | 0 => pure .opaque
  | 1 => pure .abbrev
  | 2 => pure (.regular (← readU32))
  | _ => failure

def readQuotKind : Field QuotKind := do
  match ← readText with
  | "type" => pure .type
  | "ctor" => pure .ctor
  | "lift" => pure .lift
  | "ind" => pure .ind
  | _ => failure

def readRule : Field RuleRec := do
  pure ⟨← readRow, ← readU32, ← readRow⟩

def readKind : Field KindRec := do
  match ← readByte with
  | 0 => pure .axiom
  | 1 => pure (.definition (← readRow) (← readHint))
  | 2 => pure .opaque
  | 3 => pure (.inductive (← readU32) (← readU32) (← readVec 8 readRow)
      (← readFlag) (← readFlag) (← readU32) (← readVec 8 readRow) (← readRow) (← readRow))
  | 4 => pure (.ctor (← readRow) (← readU32) (← readU32))
  | 5 => pure (.recursor (← readU32) (← readU32) (← readU32) (← readU32)
      (← readFlag) (← readRow) (← readVec 20 readRule))
  | 6 => pure (.quotient (← readQuotKind))
  | _ => failure

def readIdentity : Field IdentityRec := do
  match ← readByte with
  | 0 => pure .absent
  | 1 => pure (.opaqueBody (← readRow))
  | 2 => pure (.theoremFingerprint (leValue (← takeBytes 16)))
  | 3 => pure (.former (← readU32) (← readU32) (← readVec 8 readRow) (← readVec 8 readRow)
      (← readU32) (← readFlag) (← readFlag) (← readFlag))
  | 4 => pure (.ctor (← readRow) (← readU32) (← readU32) (← readFlag))
  | _ => failure

def readPayload : Field PayloadRec := do
  pure ⟨← readFlag, ← readFlag, ← readVec 8 readRow, ← readRow, ← readKind, ← readIdentity⟩

def decodeSection (bs : WireBytes) : Option SectionRecords := do
  let (hd, rest) ← readManifestPrefix bs
  let (sparse, rest) ← readVec 36 readDependency rest
  let (names, rest) ← readVec 1 readName rest
  let (levels, rest) ← readVec 1 readLevel rest
  let (directory, rest) ← readVec 37 (readDirBlock hd.tag) rest
  let (terms, rest) ← readVec 1 readTerm rest
  let count := (directory.map (·.members.length)).sum
  let (payload, rest) ← readMany count readPayload rest
  guard rest.isEmpty
  pure ⟨{ hd with sparse }, names, levels, directory, terms, payload⟩

end Leap.EndStatement.ModuleWire
