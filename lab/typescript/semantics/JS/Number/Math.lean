import JS.Number.Operations

namespace JS.Number

/-- ECMA-262 §21.3.2.16: Math.floor, preserving negative zero. -/
def floor (x : Number) : Number :=
  if x.isZero then x else match x.toRat? with
  | some r => ofInt r.floor
  | none => if x.isNaN then nan else x

/-- ECMA-262 §21.3.2.10: Math.ceil, preserving a negative zero result. -/
def ceil (x : Number) : Number :=
  match x.toRat? with
  | some r => roundSigned (r.ceil : Rat) x.isNegative
  | none => if x.isNaN then nan else x

/-- ECMA-262 §21.3.2.36: Math.trunc, preserving a negative zero result. -/
def trunc (x : Number) : Number :=
  match x.toRat? with
  | some r => roundSigned (ratTrunc r : Rat) x.isNegative
  | none => if x.isNaN then nan else x

/-- ECMA-262 §21.3.2.1: Math.abs. -/
def abs (x : Number) : Number :=
  if x.isNaN then nan else withSign false x.magnitude

/-- ECMA-262 §21.3.2.30: Math.sign, preserving either zero. -/
def sign (x : Number) : Number :=
  if x.isNaN then nan else if x.isZero then x
  else if x.isNegative then ofInt (-1) else ofNat 1

/-- ECMA-262 §21.3.2.29: Math.round, with ties towards positive infinity and negative zero for [-0.5, 0). -/
def round (x : Number) : Number :=
  match x.toRat? with
  | some r => roundSigned ((r + mkRat 1 2).floor : Rat) x.isNegative
  | none => if x.isNaN then nan else x

/-- ECMA-262 §21.3.2.25: Math.max on two arguments. -/
def max (x y : Number) : Number :=
  if x.isNaN || y.isNaN then nan
  else if x.isZero && y.isZero then if x.isNegative then y else x
  else if lessThan x y == some true then y else x

/-- ECMA-262 §21.3.2.26: Math.min on two arguments. -/
def min (x y : Number) : Number :=
  if x.isNaN || y.isNaN then nan
  else if x.isZero && y.isZero then if x.isNegative then x else y
  else if lessThan x y == some true then x else y

/-- The Number value for the square root of a positive finite Number (§21.3.2.33 step 4): the
binary64 values below and above it by bisection on bit patterns, which are ordered like the
values they denote, then the nearer one, ties to the even bit pattern. -/
def sqrtPositive (x : Number) : Number := Id.run do
  let q := (x.toRat?).getD 0
  let value (bits : Nat) : Rat := ((⟨UInt64.ofNat bits⟩ : Number).toRat?).getD 0
  let mut lo := 0
  let mut hi := 0x7fefffffffffffff
  for _ in [0:64] do
    if hi - lo ≤ 1 then break
    let mid := (lo + hi) / 2
    if value mid * value mid ≤ q then lo := mid else hi := mid
  let midpoint := (value lo + value hi) / 2
  let bits := if q < midpoint * midpoint then lo
    else if q > midpoint * midpoint then hi
    else if lo % 2 = 0 then lo else hi
  pure ⟨UInt64.ofNat bits⟩

/-- ECMA-262 §21.3.2.33: Math.sqrt, the Number value for the exact square root. -/
def sqrt (x : Number) : Number :=
  if x.isNaN || x.isZero then x
  else if x.isNegative then nan
  else if !x.isFinite then posInf
  else sqrtPositive x

end JS.Number
