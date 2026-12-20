module

public import LeapRefinement.Image.Lookup

/-!
# Stable hashes and hash-table lookups

The hash the image envelope names by `hashId` (`leap-splitmix32-v1`): `mix`, `wordsHash` and the three key
hashes below, of level views, name keys and display strings.

The three hash tables `LEVEL_TABLE`, `NAME_TABLE` and `DISPLAY_TABLE` index `LEVELS`, `NAMES` and the display
strings of `NAMES`. A key of `LEVEL_TABLE` is a level view (`LevelView Nat`, the structure of a `LEVELS` record),
a key of `NAME_TABLE` a name key (`KeyView Nat`, the structural part of a `NAMES` record), a key of
`DISPLAY_TABLE` a display string. A table is a sequence of `u64` slots: `0` is empty, otherwise the high word is
the key's hash and the low word one plus a record index. The probe of a key starts at `slot hash len` and reads at
most `len` slots (`len` the table's slot count), stepping to the next slot cyclically. It returns the first
referenced record holding the key, `absent` at an empty slot or when the `len` slots are exhausted, and no return
when a needed slot or record does not decode or a slot whose hash matches references record `0`. Where the bytes
agree with the projection (`Image/Index.lean`), `absent` is returned exactly for the keys no record holds.

This file defines part of the format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

deriving instance DecidableEq for LevelView
deriving instance DecidableEq for KeyView

/-- `storage.rs::mix`. -/
def mix (h word : UInt64) : UInt64 :=
  let h := h ^^^ word
  let h := h * 0x9e3779b97f4a7c15
  let h := h ^^^ (h >>> 31)
  let h := h * 0xbf58476d1ce4e5b9
  let h := h ^^^ (h >>> 29)
  h * 0x94d049bb133111eb

def high (h : UInt64) : Nat := (h >>> 32).toNat

def foldMix (h : UInt64) (ws : List Nat) : UInt64 := ws.foldl (fun h w => mix h (UInt64.ofNat w)) h

/-- `storage.rs::words_hash`. -/
def wordsHash (ws : List Nat) : Nat := high (foldMix 0 ws)

/-- The stable hash of a level (`term.rs`, over `level_record`). -/
def levelHash : LevelView Nat → Nat
  | .zero => wordsHash [0, 0, 0]
  | .param p => wordsHash [1, p, 0]
  | .succ a => wordsHash [2, a, 0]
  | .max a b => wordsHash [3, a, b]
  | .imax a b => wordsHash [4, a, b]

/-- The stable hash of a display string (`impl StableHash for str`). -/
def strHash (s : String) : Nat := high (foldMix 0 (s.toUTF8.toList.map UInt8.toNat))

/-- The little-endian `u32` digits of a natural number (`BigUint::to_u32_digits`). -/
def u32Digits (n : Nat) : List Nat :=
  if h : n = 0 then [] else n % 2 ^ 32 :: u32Digits (n / 2 ^ 32)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- The stable hash of a name key (`env.rs`). -/
def keyHash : KeyView Nat → Nat
  | .root => 0
  | .str p s => high (foldMix (mix 1 (UInt64.ofNat p)) (s.toUTF8.toList.map UInt8.toNat))
  | .num p n => high (foldMix (mix 2 (UInt64.ofNat p)) (u32Digits n))

/-- The slot a hash starts its probe at in a table of `len` slots. -/
def slot (hash len : Nat) : Nat := (hash * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32) % len

/-- The probe of hash table `table` for a key of hash `hash`, over the entries `entry` (record
`id` of a sequence of `len` with `pageLen` records per page), comparing keys by `same`: at most
`remaining` slots from `s`. -/
def probe {K : Type} (pageLen : Nat) (b : ByteArray) (d : Directory) (table : Nat) (entry : Nat → Option K)
    (len hash : Nat) (same : K → Bool) : (remaining s : Nat) → Readback Nat
  | 0, _ => .absent
  | remaining + 1, s =>
    match u64At b d table s with
    | none => .nonreturn
    | some 0 => .absent
    | some e =>
      if e / 2 ^ 32 = hash then
        if e % 2 ^ 32 = 0 then .nonreturn
        else
          let id := e % 2 ^ 32 - 1
          match pageGet pageLen entry len id with
          | none => .nonreturn
          | some k =>
            if same k then .present id
            else probe pageLen b d table entry len hash same remaining ((s + 1) % d.countOf table)
      else probe pageLen b d table entry len hash same remaining ((s + 1) % d.countOf table)

/-- The handle of a key in a hash table of the image, found by probing from its slot. -/
def hashLookup {K : Type} (pageLen : Nat) (b : ByteArray) (d : Directory) (table : Nat) (entry : Nat → Option K)
    (len hash : Nat) (same : K → Bool) : Readback Nat :=
  probe pageLen b d table entry len hash same (d.countOf table) (slot hash (d.countOf table))

/-- The level handle of `u` (`LEVEL_TABLE` over `LEVELS`). -/
def lookupLevel (b : ByteArray) (d : Directory) (u : LevelView Nat) : Readback Nat :=
  hashLookup 64 b d LEVEL_TABLE (decodeLevel b d) (d.countOf LEVELS) (levelHash u) (· = u)

/-- The name handle of key `k` (`NAME_TABLE` over `NAMES`). -/
def lookupName (b : ByteArray) (d : Directory) (k : KeyView Nat) : Readback Nat :=
  hashLookup 8 b d NAME_TABLE (decodeName b d) (d.countOf NAMES) (keyHash k) (· = k)

/-- The name handle of a display string (`DISPLAY_TABLE` over `NAMES`). -/
def lookupDisplay (b : ByteArray) (d : Directory) (s : String) : Readback Nat :=
  hashLookup 64 b d DISPLAY_TABLE (decodeDisplay b d) (d.countOf NAMES) (strHash s) (· = s)

end Leap.Image
