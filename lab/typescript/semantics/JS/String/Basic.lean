import Std

namespace JS

/-- A String value is a finite sequence of UTF-16 code units, including lone surrogates (ECMA-262 §6.1.4). -/
structure JSString where
  units : List UInt16
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace JSString

/-- The number of code units in a String value (ECMA-262 §6.1.4). -/
def length (s : JSString) : Nat := s.units.length

/-- Concatenation of String values (ECMA-262 §6.1.4). -/
def append (s t : JSString) : JSString := ⟨s.units ++ t.units⟩

instance : Append JSString := ⟨append⟩

/-- The code unit at a zero-based position, or `none` outside the string (ECMA-262 §6.1.4). -/
def codeUnitAt? (s : JSString) (position : Nat) : Option UInt16 := s.units[position]?

/-- The substring from inclusiveStart to exclusiveEnd (ECMA-262 §6.1.4). Bounds are clamped to the length; reversed bounds give the empty string. This is the specification's substring notation, not String.prototype.substring's argument-swapping operation. -/
def substring (s : JSString) (inclusiveStart exclusiveEnd : Nat) : JSString :=
  ⟨(s.units.drop inclusiveStart).take (exclusiveEnd - inclusiveStart)⟩

/-- A leading surrogate code unit (ECMA-262 §6.1.4). -/
def isLeadingSurrogate (u : UInt16) : Bool := 0xD800 ≤ u.toNat && u.toNat ≤ 0xDBFF

/-- A trailing surrogate code unit (ECMA-262 §6.1.4). -/
def isTrailingSurrogate (u : UInt16) : Bool := 0xDC00 ≤ u.toNat && u.toNat ≤ 0xDFFF

/-- UTF16SurrogatePairToCodePoint (ECMA-262 §11.1.3); its arguments are a leading and a trailing surrogate. -/
def surrogatePairToCodePoint (lead trail : UInt16) : Nat :=
  (lead.toNat - 0xD800) * 0x400 + (trail.toNat - 0xDC00) + 0x10000

/-- The record returned by CodePointAt (ECMA-262 §11.1.4). Lone surrogates retain their numeric value. -/
structure CodePoint where
  codePoint : Nat
  codeUnitCount : Nat
  isUnpairedSurrogate : Bool
  deriving DecidableEq, Repr

/-- CodePointAt on a suffix (ECMA-262 §11.1.4); `none` denotes an empty suffix. -/
def codePointAtUnits : List UInt16 → Option CodePoint
  | [] => none
  | u :: rest =>
    if isLeadingSurrogate u then
      match rest with
      | v :: _ =>
        if isTrailingSurrogate v then
          some ⟨surrogatePairToCodePoint u v, 2, false⟩
        else some ⟨u.toNat, 1, true⟩
      | [] => some ⟨u.toNat, 1, true⟩
    else some ⟨u.toNat, 1, isTrailingSurrogate u⟩

/-- CodePointAt (ECMA-262 §11.1.4). The specification requires position < length; positions outside that domain return `none`. -/
def codePointAt (s : JSString) (position : Nat) : Option CodePoint :=
  codePointAtUnits (s.units.drop position)

/-- The code point sequence of a UTF-16 code-unit list (StringToCodePoints, ECMA-262 §11.1.5). -/
def codePoints : List UInt16 → List Nat
  | [] => []
  | [u] => [u.toNat]
  | u :: v :: tail =>
    if isLeadingSurrogate u && isTrailingSurrogate v then
      surrogatePairToCodePoint u v :: codePoints tail
    else u.toNat :: codePoints (v :: tail)

/-- StringToCodePoints (ECMA-262 §11.1.5), including the numeric values of unpaired surrogates. -/
def stringToCodePoints (s : JSString) : List Nat := codePoints s.units

/-- UTF16EncodeCodePoint for a Unicode scalar value (ECMA-262 §11.1.1). -/
def encodeChar (c : Char) : List UInt16 :=
  let n := c.toNat
  if n < 0x10000 then [UInt16.ofNat n]
  else [UInt16.ofNat ((n - 0x10000) / 0x400 + 0xD800),
        UInt16.ofNat ((n - 0x10000) % 0x400 + 0xDC00)]

/-- Encode a Lean string as UTF-16, using surrogate pairs for astral characters (ECMA-262 §6.1.4 and §11.1.1). -/
def ofString (s : String) : JSString := ⟨s.toList.flatMap encodeChar⟩

/-- Decode UTF-16 for display (ECMA-262 §6.1.4 and §11.1.4). Unpaired surrogates become U+FFFD; this is not an ECMAScript String coercion. -/
def toString (s : JSString) : String :=
  String.ofList (s.stringToCodePoints.map fun n =>
    if 0xD800 ≤ n && n ≤ 0xDFFF then '�' else Char.ofNat n)

/-- Code-unit lexicographic ordering, including the proper-prefix rule (IsLessThan, ECMA-262 §7.2.13). -/
def lessThan (s t : JSString) : Bool := decide (s.units < t.units)

instance : LT JSString := ⟨fun s t => s.units < t.units⟩
instance (s t : JSString) : Decidable (s < t) := inferInstanceAs (Decidable (s.units < t.units))

/-- The first matching code-unit position at or after fromIndex (StringIndexOf, ECMA-262 §6.1.4.1). An empty search matches at fromIndex when it is at most length. -/
def indexOf (s search : JSString) (fromIndex : Nat) : Option Nat :=
  (List.range (s.length + 1)).find? fun i =>
    fromIndex ≤ i && search.units.isPrefixOf (s.units.drop i)

/-- The last matching code-unit position at or before fromIndex (StringLastIndexOf, ECMA-262 §6.1.4.2). The upper bound is clamped to length. -/
def lastIndexOf (s search : JSString) (fromIndex : Nat) : Option Nat :=
  (List.range (min fromIndex s.length + 1)).reverse.find? fun i =>
    search.units.isPrefixOf (s.units.drop i)

/-- String.prototype.includes after position conversion and clamping (ECMA-262 §22.1.3.8). -/
def includes (s search : JSString) (position : Nat) : Bool :=
  (s.indexOf search (min position s.length)).isSome

/-- String.prototype.startsWith after position conversion and clamping (ECMA-262 §22.1.3.24). -/
def startsWith (s search : JSString) (position : Nat) : Bool :=
  search.units.isPrefixOf (s.units.drop (min position s.length))

/-- String.prototype.endsWith with an explicit end position after conversion (ECMA-262 §22.1.3.7). -/
def endsWith (s search : JSString) (endPosition : Nat) : Bool :=
  let stop := min endPosition s.length
  search.length ≤ stop && search.units == (s.substring (stop - search.length) stop).units

/-- WhiteSpace and LineTerminator (ECMA-262 §12.2 and §12.3). The BMP Zs characters are explicitly enumerated; U+FEFF is also WhiteSpace. -/
def isWhiteSpaceOrLineTerminator (u : UInt16) : Bool :=
  u.toNat ∈ [0x0009, 0x000B, 0x000C, 0xFEFF,
    0x0020, 0x00A0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004,
    0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x202F, 0x205F, 0x3000,
    0x000A, 0x000D, 0x2028, 0x2029]

/-- TrimString with start direction (ECMA-262 §22.1.3.32.1). -/
def trimStart (s : JSString) : JSString := ⟨s.units.dropWhile isWhiteSpaceOrLineTerminator⟩

/-- TrimString with end direction (ECMA-262 §22.1.3.32.1). -/
def trimEnd (s : JSString) : JSString :=
  ⟨(s.units.reverse.dropWhile isWhiteSpaceOrLineTerminator).reverse⟩

/-- TrimString with start+end direction (ECMA-262 §22.1.3.32.1). -/
def trim (s : JSString) : JSString := s.trimStart.trimEnd

/-- The canonical decimal representation of a natural number (ECMA-262 §6.1.7). For safe integers this equals Number::toString (§6.1.6.1.20). -/
def ofNat (n : Nat) : JSString := ofString (Nat.repr n)

/-- Accumulate ASCII decimal code units for canonical integer-index recognition (ECMA-262 §6.1.7). Non-digit code units are rejected. -/
def decimalValue : List UInt16 → Nat → Option Nat
  | [], acc => some acc
  | u :: rest, acc =>
    if 48 ≤ u.toNat ∧ u.toNat ≤ 57 then decimalValue rest (10 * acc + (u.toNat - 48))
    else none

/-- Recognize array-index property keys: canonical decimal integers from 0 through 2^32 − 2 (ECMA-262 §6.1.7). The equality check excludes leading zeros and the empty string. -/
def isArrayIndex? (s : JSString) : Option Nat := do
  let n ← decimalValue s.units 0
  if n < 2^32 - 1 && s == ofNat n then some n else none

end JSString
end JS
