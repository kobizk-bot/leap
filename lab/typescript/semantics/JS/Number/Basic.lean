import Std

namespace JS

/-- ECMA-262 §6.1.6.1: a Number represented by its IEEE 754 binary64 bits. -/
structure Number where
  bits : UInt64
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Number

/-- ECMA-262 §6.1.6.1: canonical quiet NaN. -/
def nan : Number := ⟨0x7ff8000000000000⟩
/-- ECMA-262 §6.1.6.1: positive infinity. -/
def posInf : Number := ⟨0x7ff0000000000000⟩
/-- ECMA-262 §6.1.6.1: negative infinity. -/
def negInf : Number := ⟨0xfff0000000000000⟩
/-- ECMA-262 §6.1.6.1: positive zero. -/
def posZero : Number := ⟨0⟩
/-- ECMA-262 §6.1.6.1: negative zero. -/
def negZero : Number := ⟨0x8000000000000000⟩

/-- ECMA-262 §6.1.6.1: the sign bit, including for zeros and NaNs. -/
def isNegative (x : Number) : Bool := decide (2^63 ≤ x.bits.toNat)
/-- ECMA-262 §6.1.6.1: unsigned magnitude bits. -/
def magnitude (x : Number) : Nat := x.bits.toNat % 2^63
/-- ECMA-262 §6.1.6.1: tests all NaN payloads. -/
def isNaN (x : Number) : Bool := decide (0x7ff0000000000000 < x.magnitude)
/-- ECMA-262 §6.1.6.1: tests finiteness. -/
def isFinite (x : Number) : Bool := decide (x.magnitude < 0x7ff0000000000000)
/-- ECMA-262 §6.1.6.1: tests either signed zero. -/
def isZero (x : Number) : Bool := x.magnitude == 0

/-- ECMA-262 §6.1.6.1: construct signed magnitude bits. -/
def withSign (negative : Bool) (m : Nat) : Number :=
  ⟨UInt64.ofNat (m + if negative then 2^63 else 0)⟩

/-- ECMA-262 §6.1.6.1: the exact rational value of a finite Number. -/
def toRat? (x : Number) : Option Rat :=
  if x.isFinite then
    let m := x.magnitude
    let e : Nat := m / 2^52
    let s : Nat := if e == 0 then m % 2^52 else m % 2^52 + 2^52
    let t : Int := ((if e == 0 then 1 else e : Nat) : Int) - 1075
    let n : Int := if x.isNegative then -(s : Int) else s
    some (if t < 0 then mkRat n (2^t.natAbs) else (n * (2^t.toNat : Nat) : Int))
  else none

/-- ECMA-262 §6.1.6.1: nearest integer to a nonnegative fraction, ties to even. -/
def roundQuotient (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2*r > d || (2*r == d && q % 2 == 1) then q + 1 else q

/-- ECMA-262 §6.1.6.1: scale a nonnegative rational by an integral power of two. -/
def scaleFraction (n d : Nat) (e : Int) : Nat × Nat :=
  if e < 0 then (n, d * 2^e.natAbs) else (n * 2^e.toNat, d)

/-- ECMA-262 §6.1.6.1: exact binary64 magnitude encoding for integers through 2^53. -/
def integerMagnitude (n : Nat) : Nat :=
  if n == 0 then 0
  else if n == 2^53 then 0x4340000000000000
  else
    let e := n.log2
    (e + 1022) * 2^52 + n * 2^(52 - e)

/-- ECMA-262 §6.1.6.1: round an exact rational to binary64, nearest with even ties. The exponent is clamped at the subnormal quantum; a carry into exponent 2047 produces infinity. Exact zero is positive. -/
def ofRat (r : Rat) : Number := Id.run do
  let n := r.num.natAbs
  if n == 0 then return posZero
  let d := r.den
  if d == 1 && n ≤ 2^53 then
    return withSign (r.num < 0) (integerMagnitude n)
  let e : Int := (n.log2 : Int) - (d.log2 : Int)
  let (a, b) := scaleFraction n d (-e)
  let e := if a < b then e - 1 else e
  let t := max (-1074) (e - 52)
  let (a, b) := scaleFraction n d (-t)
  let q := roundQuotient a b
  let m := (t + 1074).toNat * 2^52 + q
  return withSign (r.num < 0) (min m 0x7ff0000000000000)

/-- ECMA-262 §6.1.6.1: the Number value for an integer. -/
def ofInt (n : Int) : Number := ofRat (n : Rat)
/-- ECMA-262 §6.1.6.1: the Number value for a natural number. -/
def ofNat (n : Nat) : Number := ofInt n

/-- ECMA-262 §6.1.6.1.1: Number::unaryMinus. -/
def neg (x : Number) : Number :=
  if x.isNaN then nan else ⟨x.bits ^^^ 0x8000000000000000⟩

/-- ECMA-262 §6.1.6.1: round a rational while retaining an operation's zero sign. -/
def roundSigned (r : Rat) (negativeZero : Bool) : Number :=
  if r == 0 then if negativeZero then negZero else posZero else ofRat r

end Number
end JS
