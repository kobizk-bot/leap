import JS.Number.Math
import JS.String

namespace JS.Number

/-- ECMA-262 §6.1.6.1.20: exact integral powers of ten. -/
def tenPow (e : Int) : Rat :=
  if e < 0 then mkRat 1 (10^e.natAbs) else ((10^e.toNat : Nat) : Rat)

/-- ECMA-262 §12.9.3: the Number value of a decimal significand times a power of ten. Bounds exclude values that necessarily overflow or underflow before constructing large powers. -/
def ofDecimal (significand : Nat) (exponent : Int) : Number :=
  if significand == 0 then posZero
  else
    let order := (significand.repr.length : Int) + exponent
    if order > 310 then posInf
    else if order < -324 then posZero
    else ofRat ((significand : Rat) * tenPow exponent)

/-- ECMA-262 §12.9.3: the Number value of a non-decimal integer literal's mathematical value. -/
def ofRadixInteger (value : Nat) : Number := ofNat value

/-- ECMA-262 §7.1.4.1.1: StrWhiteSpace consists of WhiteSpace and LineTerminator code units. -/
def isStrWhiteSpace (u : UInt16) : Bool :=
  let n := u.toNat
  n == 0x0009 || n == 0x000b || n == 0x000c || n == 0x0020 ||
  n == 0x00a0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) ||
  n == 0x202f || n == 0x205f || n == 0x3000 || n == 0xfeff ||
  n == 0x000a || n == 0x000d || n == 0x2028 || n == 0x2029

/-- ECMA-262 §7.1.4.1.1: digit value in a StringNumericLiteral. -/
def digitValue (u : UInt16) : Nat :=
  let n := u.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 55
  else if 97 ≤ n && n ≤ 102 then n - 87 else 16

/-- ECMA-262 §7.1.4.1.1: parse a nonempty sequence of radix digits. -/
def parseDigits (radix : Nat) (us : List UInt16) : Option Nat :=
  if us.isEmpty then none
  else us.foldlM (fun n u => if digitValue u < radix then some (n*radix + digitValue u)
                            else none) 0

/-- ECMA-262 §7.1.4.1.1: consume decimal digits. -/
def takeDecimal (us : List UInt16) : List UInt16 × List UInt16 :=
  us.span (fun u => digitValue u < 10)

/-- ECMA-262 §7.1.4.1.1: the signed exponent of a decimal StringNumericLiteral. -/
def parseExponent (us : List UInt16) : Option Int := do
  let (negative, digits) := match us with
    | 45 :: rest => (true, rest)
    | 43 :: rest => (false, rest)
    | _ => (false, us)
  let n ← parseDigits 10 digits
  return if negative then -(n : Int) else n

/-- ECMA-262 §7.1.4.1.1: parse the unsigned decimal portion, requiring the entire input to match. -/
def parseDecimal (us : List UInt16) : Option Number := do
  let (whole, rest) := takeDecimal us
  let (fraction, rest) := match rest with
    | 46 :: tail => takeDecimal tail
    | _ => ([], rest)
  let digits := whole ++ fraction
  let n ← parseDigits 10 digits
  let e ← match rest with
    | [] => some (0 : Int)
    | 101 :: tail | 69 :: tail => parseExponent tail
    | _ => none
  return ofDecimal n (e - (fraction.length : Int))

/-- ECMA-262 §7.1.4.1.1: StringToNumber over UTF-16 code units, including whitespace, Infinity, and non-decimal integer forms. -/
def stringToNumber (s : JSString) : Number := Id.run do
  let us := ((s.units.dropWhile isStrWhiteSpace).reverse.dropWhile isStrWhiteSpace).reverse
  if us.isEmpty then return posZero
  let (negative, signed, us) := match us with
    | 45 :: tail => (true, true, tail)
    | 43 :: tail => (false, true, tail)
    | _ => (false, false, us)
  if us == [73,110,102,105,110,105,116,121] then
    return if negative then negInf else posInf
  if !signed then
    let radix := match us with
      | 48 :: 120 :: _ | 48 :: 88 :: _ => 16
      | 48 :: 111 :: _ | 48 :: 79 :: _ => 8
      | 48 :: 98 :: _ | 48 :: 66 :: _ => 2
      | _ => 0
    if radix != 0 then
      return match parseDigits radix (us.drop 2) with
        | some n => ofNat n
        | none => nan
  let x := (parseDecimal us).getD nan
  return if negative then neg x else x

/-- ECMA-262 §12.9.3: parse the NumericLiteral spelling after removing grammar-checked numeric separators. The caller excludes BigInt suffixes and supplies the unsigned literal token. -/
def ofNumericLiteral (token : JSString) : Number :=
  stringToNumber ⟨token.units.filter (· != 95)⟩

/-- ECMA-262 §6.1.6.1.20: ASCII output as UTF-16 code units. -/
def asciiString (s : String) : JSString := ⟨s.toList.map (fun c => UInt16.ofNat c.toNat)⟩

/-- ECMA-262 §6.1.6.1.20: find the decimal order of a positive rational. -/
def decimalOrder (r : Rat) : Int :=
  let e := (r.num.natAbs.repr.length : Int) - (r.den.repr.length : Int)
  if r < tenPow e then e - 1 else e

/-- ECMA-262 §6.1.6.1.20: select the closest round-tripping decimal coefficient at a fixed scale. Even coefficients win distance ties. Both neighbours are tested because binary rounding intervals can be asymmetric. -/
def decimalCandidate (x : Number) (r : Rat) (e : Int) : Nat × Bool :=
  let scaled := r / tenPow e
  let lo := (scaled.num / scaled.den).toNat
  let hi := lo + 1
  let lowOK := (ofRat ((lo : Rat) * tenPow e)).bits == x.bits
  let highOK := (ofRat ((hi : Rat) * tenPow e)).bits == x.bits
  let nearest := roundQuotient scaled.num.natAbs scaled.den
  (if lowOK && highOK then nearest else if lowOK then lo else hi, lowOK || highOK)

/-- ECMA-262 §6.1.6.1.20: search up to the binary64 bound of 17 significant decimal digits. At the last scale the nearest coefficient necessarily round-trips. -/
def shortestDecimal (x : Number) (r : Rat) (e : Int) : Nat → Nat × Int
  | 0 => (roundQuotient (r / tenPow e).num.natAbs (r / tenPow e).den, e)
  | fuel + 1 =>
    let (n, ok) := decimalCandidate x r e
    if ok then (n, e) else shortestDecimal x r (e - 1) fuel

/-- ECMA-262 §6.1.6.1.20: remove trailing coefficient zeros. -/
def stripDecimalZeros (n : Nat) (e : Int) : Nat × Int :=
  if h : n > 0 && n % 10 == 0 then stripDecimalZeros (n / 10) (e + 1)
  else (n, e)
termination_by n
decreasing_by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.div_lt_self h.1 (by decide)

/-- ECMA-262 §6.1.6.1.20: render a coefficient and decimal scale using the specified fixed/scientific cutoffs. -/
def formatDecimal (coefficient : Nat) (scale : Int) : String :=
  let (n, e) := stripDecimalZeros coefficient scale
  let digits := n.repr
  let k := digits.length
  let point := (k : Int) + e
  if (k : Int) ≤ point && point ≤ 21 then
    digits ++ String.ofList (List.replicate (point.toNat - k) '0')
  else if 0 < point && point ≤ 21 then
    String.ofList (digits.toList.take point.toNat) ++ "." ++
      String.ofList (digits.toList.drop point.toNat)
  else if -6 < point && point ≤ 0 then
    "0." ++ String.ofList (List.replicate (-point).toNat '0') ++ digits
  else
    let mantissa := if k == 1 then digits
      else String.ofList (digits.toList.take 1) ++ "." ++ String.ofList (digits.toList.drop 1)
    let exponent := point - 1
    mantissa ++ "e" ++ (if exponent < 0 then "-" else "+") ++ exponent.natAbs.repr

/-- ECMA-262 §6.1.6.1.20: Number::toString(x, 10). Among shortest round-tripping digit strings, the closest exact decimal is chosen, with even last digit on ties, matching V8 and SpiderMonkey. -/
def toJSString (x : Number) : JSString :=
  if x.isNaN then asciiString "NaN"
  else if x.isZero then asciiString "0"
  else if !x.isFinite then asciiString (if x.isNegative then "-Infinity" else "Infinity")
  else
    let a := withSign false x.magnitude
    match a.toRat? with
    | some r =>
      let (n, e) := shortestDecimal a r (decimalOrder r) 16
      asciiString ((if x.isNegative then "-" else "") ++ formatDecimal n e)
    | none => asciiString "NaN"

end JS.Number
