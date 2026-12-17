import JS.Number.Basic

namespace JS.Number

/-- ECMA-262 §6.1.6.1.7: Number::add, with one rounding of the exact sum. -/
def add (x y : Number) : Number :=
  if x.isNaN || y.isNaN then nan
  else if !x.isFinite then
    if !y.isFinite && x.isNegative != y.isNegative then nan else x
  else if !y.isFinite then y
  else match x.toRat?, y.toRat? with
    | some a, some b => roundSigned (a + b) (x.isNegative && y.isNegative)
    | _, _ => nan

/-- ECMA-262 §6.1.6.1.8: Number::subtract. -/
def sub (x y : Number) : Number :=
  if x.isNaN || y.isNaN then nan
  else if !x.isFinite then
    if !y.isFinite && x.isNegative == y.isNegative then nan else x
  else if !y.isFinite then neg y
  else match x.toRat?, y.toRat? with
    | some a, some b => roundSigned (a - b) (x.isNegative && !y.isNegative)
    | _, _ => nan

/-- ECMA-262 §6.1.6.1.4: Number::multiply, with one rounding of the exact product. -/
def mul (x y : Number) : Number :=
  let s := x.isNegative != y.isNegative
  if x.isNaN || y.isNaN then nan
  else if !x.isFinite || !y.isFinite then
    if x.isZero || y.isZero then nan else withSign s 0x7ff0000000000000
  else match x.toRat?, y.toRat? with
    | some a, some b => roundSigned (a * b) s
    | _, _ => nan

/-- ECMA-262 §6.1.6.1.5: Number::divide, with one rounding of the exact quotient. -/
def div (x y : Number) : Number :=
  let s := x.isNegative != y.isNegative
  if x.isNaN || y.isNaN then nan
  else if !x.isFinite then
    if !y.isFinite then nan else withSign s 0x7ff0000000000000
  else if !y.isFinite then withSign s 0
  else if y.isZero then
    if x.isZero then nan else withSign s 0x7ff0000000000000
  else match x.toRat?, y.toRat? with
    | some a, some b => roundSigned (a / b) s
    | _, _ => nan

/-- ECMA-262 §7.1.5: truncate a rational towards zero. -/
def ratTrunc (r : Rat) : Int := r.num.tdiv r.den

/-- ECMA-262 §6.1.6.1.6: Number::remainder, using a quotient truncated towards zero. -/
def rem (x y : Number) : Number :=
  if x.isNaN || y.isNaN || !x.isFinite || y.isZero then nan
  else if !y.isFinite || x.isZero then x
  else match x.toRat?, y.toRat? with
    | some a, some b => roundSigned (a - (ratTrunc (a / b) : Rat) * b) x.isNegative
    | _, _ => nan

/-- ECMA-262 §6.1.6.1.9: Number::lessThan; `none` denotes undefined. Finite comparisons use exact rational values. -/
def lessThan (x y : Number) : Option Bool :=
  if x.isNaN || y.isNaN then none
  else match x.toRat?, y.toRat? with
    | some a, some b => some (decide (a < b))
    | _, _ =>
      if x.bits == y.bits then some false
      else if x == negInf || y == posInf then some true else some false

/-- ECMA-262 §6.1.6.1.10: Number::equal. -/
def equal (x y : Number) : Bool :=
  if x.isNaN || y.isNaN then false
  else match x.toRat?, y.toRat? with
    | some a, some b => a == b
    | _, _ => x.bits == y.bits

/-- ECMA-262 §6.1.6.1.11: Number::sameValue, distinguishing signed zeros. -/
def sameValue (x y : Number) : Bool :=
  (x.isNaN && y.isNaN) || x.bits == y.bits

/-- ECMA-262 §6.1.6.1.12: Number::sameValueZero. -/
def sameValueZero (x y : Number) : Bool :=
  (x.isNaN && y.isNaN) || equal x y

/-- ECMA-262 §6.1.6.1.3: Number::exponentiate. `none` denotes precisely the final implementation-approximated case, including finite integral powers. -/
def exponentiate (base exponent : Number) : Option Number := Id.run do
  if exponent.isNaN then return some nan
  if exponent.isZero then return some (ofNat 1)
  if base.isNaN then return some nan
  let odd := match exponent.toRat? with
    | some r => r.den == 1 && r.num % 2 != 0
    | none => false
  if base == posInf then
    return some (if exponent.isNegative then posZero else posInf)
  if base == negInf then
    return some (withSign odd (if exponent.isNegative then 0 else 0x7ff0000000000000))
  if base.isZero then
    return some (withSign (base.isNegative && odd)
      (if exponent.isNegative then 0x7ff0000000000000 else 0))
  let a := base.magnitude
  let one := (ofNat 1).magnitude
  if !exponent.isFinite then
    if a == one then return some nan
    return some (if (a > one) != exponent.isNegative then posInf else posZero)
  if base.isNegative then
    match exponent.toRat? with
    | some r => if r.den != 1 then return some nan
    | none => return some nan
  return none

/-- ECMA-262 §7.1.5: ToIntegerOrInfinity, mapping NaN and either zero to positive zero. -/
def toIntegerOrInfinity (x : Number) : Number :=
  if x.isNaN || x.isZero then posZero
  else match x.toRat? with
    | some r => ofInt (ratTrunc r)
    | none => x

/-- ECMA-262 §7.1.7: the unsigned integer view of ToUint32. -/
def toUint32Nat (x : Number) : Nat :=
  match x.toRat? with
  | some r => (ratTrunc r % 4294967296).toNat
  | none => 0

/-- ECMA-262 §7.1.6: the signed integer view of ToInt32. -/
def toInt32Int (x : Number) : Int :=
  let n := x.toUint32Nat
  if n ≥ 2147483648 then (n : Int) - 4294967296 else n

/-- ECMA-262 §7.1.6: ToInt32. -/
def toInt32 (x : Number) : Number := ofInt x.toInt32Int
/-- ECMA-262 §7.1.7: ToUint32. -/
def toUint32 (x : Number) : Number := ofNat x.toUint32Nat

/-- ECMA-262 §6.1.6.1.16: Number::bitwiseAND. -/
def bitwiseAND (x y : Number) : Number :=
  ofInt ((UInt32.ofNat x.toUint32Nat &&& UInt32.ofNat y.toUint32Nat).toInt32.toInt)
/-- ECMA-262 §6.1.6.1.18: Number::bitwiseOR. -/
def bitwiseOR (x y : Number) : Number :=
  ofInt ((UInt32.ofNat x.toUint32Nat ||| UInt32.ofNat y.toUint32Nat).toInt32.toInt)
/-- ECMA-262 §6.1.6.1.17: Number::bitwiseXOR. -/
def bitwiseXOR (x y : Number) : Number :=
  ofInt ((UInt32.ofNat x.toUint32Nat ^^^ UInt32.ofNat y.toUint32Nat).toInt32.toInt)
/-- ECMA-262 §6.1.6.1.2: Number::bitwiseNOT. -/
def bitwiseNOT (x : Number) : Number :=
  ofInt ((~~~UInt32.ofNat x.toUint32Nat).toInt32.toInt)
/-- ECMA-262 §6.1.6.1.13: Number::leftShift. -/
def leftShift (x y : Number) : Number :=
  ofInt ((UInt32.ofNat x.toUint32Nat <<< UInt32.ofNat (y.toUint32Nat % 32)).toInt32.toInt)
/-- ECMA-262 §6.1.6.1.14: Number::signedRightShift. -/
def signedRightShift (x y : Number) : Number :=
  ofInt (x.toInt32Int / (2^(y.toUint32Nat % 32) : Nat))
/-- ECMA-262 §6.1.6.1.15: Number::unsignedRightShift. -/
def unsignedRightShift (x y : Number) : Number :=
  ofNat (x.toUint32Nat / 2^(y.toUint32Nat % 32))

end JS.Number
