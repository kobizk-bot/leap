import JS.RegExp.Unicode

/-!
# Character sets

A CharSet (§22.2.2.1) of single characters as sorted, disjoint, non-adjacent inclusive intervals
of character values, which are code points under either Unicode flag and code units otherwise.
The class strings of the `v` flag are kept beside the intervals (`ClassValue`, in the matcher).

Canonicalize (§22.2.2.7.3) reads the generated Unicode tables of `JS.RegExp.Unicode`.
-/

namespace JS.RegExp

/-- Sorted, disjoint, non-adjacent inclusive intervals. -/
abbrev Intervals := List (Nat × Nat)

namespace Intervals

/-- Sorts and merges overlapping and adjacent intervals. -/
def normalize (xs : Intervals) : Intervals :=
  let sorted := (xs.filter fun (a, b) => a ≤ b).mergeSort fun x y => x.1 ≤ y.1
  (sorted.foldl (fun acc (a, b) =>
    match acc with
    | (c, d) :: rest => if a ≤ d + 1 then (c, max b d) :: rest else (a, b) :: acc
    | [] => [(a, b)]) []).reverse

def single (c : Nat) : Intervals := [(c, c)]

def ofList (cs : List Nat) : Intervals := normalize (cs.map fun c => (c, c))

def union (xs ys : Intervals) : Intervals := normalize (xs ++ ys)

/-- The values of `[0, top]` not in the set. -/
def complement (top : Nat) (xs : Intervals) : Intervals := Id.run do
  let mut out : Intervals := []
  let mut next := 0
  for (a, b) in xs do
    if next < a && next ≤ top then out := out ++ [(next, min (a - 1) top)]
    next := b + 1
  if next ≤ top then out := out ++ [(next, top)]
  return out

def inter (xs ys : Intervals) : Intervals :=
  normalize (xs.flatMap fun (a, b) => ys.filterMap fun (c, d) =>
    if max a c ≤ min b d then some (max a c, min b d) else none)

def diff (xs ys : Intervals) : Intervals :=
  let top := (xs.map (·.2)).foldl max 0
  inter xs (complement top ys)

def contains (xs : Intervals) (c : Nat) : Bool := xs.any fun (a, b) => a ≤ c && c ≤ b

end Intervals

/-- Binary search for the entry of a sorted table whose first component is `c`. -/
def tableLookup (t : Array (Nat × Nat)) (c : Nat) : Option Nat :=
  go 64 0 t.size
where
  go : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let (k, v) := t[mid]!
        if c < k then go fuel lo mid else if k < c then go fuel (mid + 1) hi else some v
      else none

/-- Whether a value lies in the intervals of a sorted table. -/
def intervalsContain (t : Array (Nat × Nat)) (c : Nat) : Bool :=
  go 64 0 t.size
where
  go : Nat → Nat → Nat → Bool
    | 0, _, _ => false
    | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let (a, b) := t[mid]!
        if c < a then go fuel lo mid else if b < c then go fuel (mid + 1) hi else true
      else false

/-- Decodes a table of space-separated hexadecimal pairs `a:b`. -/
def decodePairs (s : String) : Array (Nat × Nat) :=
  let hex (t : String) : Nat := t.foldl (fun n c =>
    n * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)) 0
  ((s.splitOn " ").filter (· ≠ "")).toArray.map fun p =>
    match p.splitOn ":" with
    | [a, b] => (hex a, hex b)
    | _ => (0, 0)

/-- Simple case folding `scf`, by code point. -/
def simpleCaseFolding : Array (Nat × Nat) := decodePairs Unicode.simpleCaseFoldingData

/-- Canonicalize without either Unicode flag and with IgnoreCase, where it is not the identity. -/
def canonicalizeTable : Array (Nat × Nat) := decodePairs Unicode.canonicalizeData

def idStart : Array (Nat × Nat) := decodePairs Unicode.idStartData

def idContinue : Array (Nat × Nat) := decodePairs Unicode.idContinueData

def scf (c : Nat) : Nat := (tableLookup simpleCaseFolding c).getD c

/-- The flags of a RegExp Record (§22.2.2.1.1) that the matchers read: IgnoreCase, Multiline,
DotAll, Unicode and UnicodeSets. Modifiers change the first three for a subpattern. -/
structure Rer where
  ignoreCase : Bool
  multiline : Bool
  dotAll : Bool
  unicode : Bool
  unicodeSets : Bool
  deriving Inhabited

/-- HasEitherUnicodeFlag (§22.2.2.9.2). -/
def Rer.eitherUnicode (rer : Rer) : Bool := rer.unicode || rer.unicodeSets

/-- Canonicalize (§22.2.2.7.3). -/
def canonicalize (rer : Rer) (ch : Nat) : Nat :=
  if rer.eitherUnicode && rer.ignoreCase then scf ch
  else if !rer.ignoreCase then ch
  else (tableLookup canonicalizeTable ch).getD ch

/-- The characters Canonicalize moves, with their canonical values, in order. -/
def canonicalizeMoves (rer : Rer) : Array (Nat × Nat) :=
  if rer.eitherUnicode then simpleCaseFolding else canonicalizeTable

/-- The largest character value. -/
def Rer.top (rer : Rer) : Nat := if rer.eitherUnicode then 0x10FFFF else 0xFFFF

/-- The code points with a simple case folding mapping. -/
def foldedDomain : Intervals := Intervals.ofList (simpleCaseFolding.toList.map (·.1))

/-- AllCharacters (§22.2.2.9.4). -/
def allCharacters (rer : Rer) : Intervals :=
  if rer.unicodeSets && rer.ignoreCase then Intervals.diff [(0, 0x10FFFF)] foldedDomain
  else [(0, rer.top)]

/-- CharacterComplement (§22.2.2.9.6). -/
def characterComplement (rer : Rer) (s : Intervals) : Intervals :=
  Intervals.diff (allCharacters rer) s

/-- MaybeSimpleCaseFolding (§22.2.2.9.5) of single characters. -/
def maybeSimpleCaseFolding (rer : Rer) (a : Intervals) : Intervals :=
  if !rer.unicodeSets || !rer.ignoreCase then a
  else
    let images := simpleCaseFolding.toList.filterMap fun (c, d) =>
      if a.contains c then some (d, d) else none
    Intervals.normalize (Intervals.diff a foldedDomain ++ images)

def lineTerminators : Intervals := [(0x0A, 0x0A), (0x0D, 0x0D), (0x2028, 0x2029)]

/-- IsLineTerminator: LineTerminator (§12.3). -/
def isLineTerminator (c : Nat) : Bool := lineTerminators.contains c

/-- WhiteSpace (§12.2) and LineTerminator (§12.3): `\s`. The space separators are those of the
category Zs. -/
def whiteSpaceOrLineTerminator : Intervals :=
  [(0x09, 0x0D), (0x20, 0x20), (0xA0, 0xA0), (0x1680, 0x1680), (0x2000, 0x200A), (0x2028, 0x2029),
   (0x202F, 0x202F), (0x205F, 0x205F), (0x3000, 0x3000), (0xFEFF, 0xFEFF)]

def digits : Intervals := [(0x30, 0x39)]

def basicWordCharacters : Intervals := [(0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A)]

/-- WordCharacters (§22.2.2.9.3): the basic word characters and those whose canonical value is
one. -/
def wordCharacters (rer : Rer) : Intervals :=
  let extra := (canonicalizeMoves rer).toList.filterMap fun (c, d) =>
    if rer.ignoreCase && basicWordCharacters.contains d && !basicWordCharacters.contains c then
      some c else none
  Intervals.union basicWordCharacters (Intervals.ofList extra)

/-- IsWordChar (§22.2.2.4.1) at an index of the input, `none` standing for the index -1. -/
def isWordChar (words : Array (Nat × Nat)) (input : Array Nat) (e : Option Nat) : Bool :=
  match e with
  | some e => if h : e < input.size then intervalsContain words input[e] else false
  | none => false

/-- The membership test of CharacterSetMatcher (§22.2.2.7.1): whether some member of the set has
the canonical value `cc`. Its members' canonical values are those of its members Canonicalize
fixes and the images of those it moves. -/
def canonicalMembership (rer : Rer) (a : Intervals) : Nat → Bool :=
  let table := a.toArray
  if !rer.ignoreCase then fun cc => intervalsContain table cc
  else
    let images := ((canonicalizeMoves rer).toList.filterMap fun (c, d) =>
      if a.contains c then some (d, d) else none)
    let imageTable := (Intervals.normalize images).toArray
    fun cc => (intervalsContain table cc && canonicalize rer cc == cc) || intervalsContain imageTable cc

end JS.RegExp
