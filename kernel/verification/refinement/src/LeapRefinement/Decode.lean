module

public import Kernel
public import Metalean.Level.Quot.Order

/-!
# Shared Arena, Name, and Universe Decoding Relations

Single authoritative home for the reviewed low-level decoding definitions shared by both
`LeapRefinement.EndStatement.*` and the proof libraries (`LeapRefinement.Terms.*`,
`LeapRefinement.Levels.*`):
- `ArenaRecord`, `MapRecord`, `arenaLen`, `arenaCell`, `termCell`
- `strToUTF8?`, `NameKeyDenotes`
- `UniverseArgs.toList`
- `RawUnivDenotes`, `UnivDenotes`

Every definition here is moved verbatim from the reviewed `EndStatement/Calls.lean` and
`EndStatement/Syntax.lean` files.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean

namespace Leap.EndStatement

/-- The `PageRecord` dictionary Rust selects for an arena element type: arena reads go through
`Arena::try_get`, which decodes a packed base through it. -/
class ArenaRecord (α : Type) where
  record : Kernel.storage.PageRecord α

noncomputable instance : ArenaRecord Kernel.scope_backend.PackedNode := ⟨Kernel.scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (Array U32 2#usize) := ⟨Kernel.ArrayU322.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord U32 := ⟨Kernel.U32.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord U64 := ⟨Kernel.U64.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (alloc.sync.Arc num_bigint.biguint.BigUint) := ⟨Kernel.alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (alloc.sync.Arc String) := ⟨Kernel.alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (alloc.sync.Arc Str) := ⟨Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord Kernel.level_ast.Univ := ⟨Kernel.level_ast.Univ.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord Kernel.env.NameKey := ⟨Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (alloc.vec.Vec U32) := ⟨Kernel.alloc.vec.VecU32.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (alloc.vec.Vec U64) := ⟨Kernel.alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : ArenaRecord (Option (alloc.sync.Arc Str)) := ⟨Kernel.core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord⟩

/-- The `PageRecord` dictionary Rust selects for the entry pair type of a `storage::Map`: map reads
through `Map::get` decode a packed base through it. -/
class MapRecord (α : Type) where
  record : Kernel.storage.PageRecord α

noncomputable instance : MapRecord (U32 × U32) := ⟨Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : MapRecord (U32 × alloc.vec.Vec U32) :=
  ⟨Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord⟩
noncomputable instance : MapRecord (U32 × alloc.sync.Arc Kernel.parse.artifact.Installed) :=
  ⟨Kernel.PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord⟩

/-- Total number of entries in a `verified_arena.Arena` (frozen base plus private tail). -/
def arenaLen {α : Type} (a : Kernel.verified_arena.Arena α) : Nat :=
  a.base.len.val + a.tail.val.length

/-- Physical cell reading of a `verified_arena.Arena` at index `i`, routed directly through the
extracted `Kernel.verified_arena.Arena.try_get` function (covering both in-memory bases and
packed bases without bypassing the extracted lookup). -/
noncomputable def arenaCell {α : Type} [ArenaRecord α] (a : Kernel.verified_arena.Arena α) (i : Nat) :
    Option α :=
  if hi : i ≤ Usize.max then
    let idx := Usize.ofNatCore i (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega)
    letI := Classical.propDecidable
    if h : ∃ o : Option α, Kernel.verified_arena.Arena.try_get ArenaRecord.record a idx =
        Result.ok o then
      Classical.choose h
    else
      none
  else
    none

/-! ### Packed term cells -/

/-- The universe-level handles of a packed `Const` node, as `Storage::const_universe_args_from_packed`
reads them: none (`b = 0`), one inline level (wide bit set), or the length-prefixed run that starts
at `level_args[b - 1]`. -/
noncomputable def constLevels (sc : Kernel.scope_backend.Storage) (p : Kernel.scope_backend.PackedNode) : Option (List U32) :=
  if p.b = 0#u32 then some []
  else if (p.b &&& 0x80000000#u32) ≠ 0#u32 then some [p.b &&& 0x7fffffff#u32]
  else do
    let off := p.b.val - 1
    let len ← arenaCell sc.level_args off
    (List.range len.val).mapM fun j => arenaCell sc.level_args (off + 1 + j)

/-- The `UniverseArgs` that `UniverseArgs::new` builds from a level list. -/
def universeArgsOfList (ls : List U32) : Option Kernel.expr_ast.universe_args.UniverseArgs :=
  if ls = [] then some none
  else if h : ls.length ≤ Usize.max then
    some (some (⟨Slice.from ls h⟩ : alloc.vec.Vec U32))
  else none

/-- The node at handle `i` of the packed term storage, decoded as `Storage::unpack` decodes it. -/
noncomputable def termCell (sc : Kernel.scope_backend.Storage) (i : Nat) : Option Kernel.expr_ast.Node := do
  let p ← arenaCell sc.packed i
  match p.kind with
  | .Bound => some (.Bound p.a)
  | .Free => some (.Free p.a)
  | .«Sort» => some (.«Sort» p.a)
  | .Const => do
    let ls ← constLevels sc p
    let us ← universeArgsOfList ls
    some (.Const p.a us)
  | .App => some (.App p.a p.b)
  | .Lam => some (.Lam p.a p.b)
  | .Pi => some (.Pi p.a p.b)
  | .Let => do
    let x ← arenaCell sc.extra p.b.val
    let v ← x.val[0]?
    let b ← x.val[1]?
    some (.Let p.a v b)
  | .Proj => do
    let x ← arenaCell sc.extra p.b.val
    let n ← x.val[0]?
    let k ← x.val[1]?
    some (.Proj n k p.a)
  | .Nat => do
    let n ← arenaCell sc.nats p.a.val
    some (.Nat n)
  | .Str => do
    let str ← arenaCell sc.strs p.a.val
    some (.Str str)

/-- Exact lossless UTF-8 decoding of an Aeneas `Str` (`Slice U8`): returns `none` on invalid
UTF-8 byte sequences rather than lossily substituting U+FFFD. -/
def strToUTF8? (s : Str) : Option String :=
  String.fromUTF8? (ByteArray.mk (s.val.toArray.map fun b => b.val.toUInt8))

/-- Structural decoding of a Rust `NameKey` arena slot into `Lean.Name`:
requires valid UTF-8 (`strToUTF8? s = some str`) and exact nonnegative `BigUint` value. -/
inductive NameKeyDenotes (keys : Nat → Option Kernel.env.NameKey) : U32 → Lean.Name → Prop where
  | root {n} :
      keys n.val = some .Root → NameKeyDenotes keys n .anonymous
  | str {n p s str m} :
      keys n.val = some (.Str p s) → strToUTF8? s = some str → NameKeyDenotes keys p m →
      NameKeyDenotes keys n (.str m str)
  | num {n p k m} :
      keys n.val = some (.Num p k) → NameKeyDenotes keys p m →
      NameKeyDenotes keys n (.num m k.val)

/-- Ordered list of universe-argument handles stored in `expr_ast.Node.Const`. -/
def UniverseArgs.toList (us : Kernel.expr_ast.universe_args.UniverseArgs) : List U32 :=
  match us with
  | none => []
  | some v => v.val

/-- Raw ordered universe-tree reading under a duplicate-free parameter vector `ps` (`ps.Nodup`).
Preserves exact tree syntax for source comparison and nested specialization keys. -/
inductive RawUnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32)
    (hnodup : ps.Nodup) : U32 → RawLevel ps.length → Prop where
  | zero {l} :
      levels l.val = some .Zero → RawUnivDenotes levels ps hnodup l .zero
  | param {l p} {i : Fin ps.length} :
      levels l.val = some (.Param p) → ps[i] = p →
      RawUnivDenotes levels ps hnodup l (.param i)
  | succ {l a u} :
      levels l.val = some (.Succ a) → RawUnivDenotes levels ps hnodup a u →
      RawUnivDenotes levels ps hnodup l (.succ u)
  | max {l a b u v} :
      levels l.val = some (.Max a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.max u v)
  | imax {l a b u v} :
      levels l.val = some (.IMax a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.imax u v)

/-- Calculus universe reading: projects the raw tree into `Metalean.Level ps.length`
(extensional equality at every natural valuation). -/
def UnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32) (hnodup : ps.Nodup)
    (l : U32) (u : Level ps.length) : Prop :=
  ∃ r, RawUnivDenotes levels ps hnodup l r ∧ u = ⟦r⟧

end Leap.EndStatement
