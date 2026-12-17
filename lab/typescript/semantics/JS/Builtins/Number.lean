import JS.Builtins.String

namespace JS.Builtins.Number
open JSString (ofString)

/-- thisNumberValue (§21.1.3); Number wrappers are outside the subset. -/
def thisNumberValue (this : Value) : M JS.Number := do
  match this with
  | .number n => return n
  | .object l =>
    if l = (← intrinsics).numberPrototype then return .posZero
    throwError .type "Number method called on incompatible receiver"
  | _ => throwError .type "Number method called on incompatible receiver"

/-- Number (§21.1.1.1). ToNumeric is ToNumber in the subset without BigInt. -/
def numberCall (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let n ← if args.isEmpty then pure JS.Number.posZero else toNumber call (arg args 0)
  return .number n

/-- Number predicates (§21.1.2.2–5) do not coerce their arguments. -/
def predicate (name : _root_.String) (_call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let .number n := arg args 0 | return .bool false
  let integral := n.isFinite && JS.Number.equal n n.trunc
  return .bool (match name with
    | "isFinite" => n.isFinite
    | "isNaN" => n.isNaN
    | "isInteger" => integral
    | _ => integral && JS.Number.lessThan n (.ofInt (-9007199254740991)) != some true &&
        JS.Number.lessThan (.ofNat 9007199254740991) n != some true)

/-- Integer digits in radix 2 through 36. -/
def radixDigits (n radix : Nat) : _root_.String := Id.run do
  let mut n := n
  let mut out : List Char := []
  repeat
    let d := n % radix
    out := Char.ofNat (if d < 10 then 48 + d else 87 + d) :: out
    n := n / radix
    if n = 0 then break
  return _root_.String.ofList out

/-- Number::toString's shortest integral radix representation (§6.1.6.1.20), choosing the closest significand and even ties. -/
def integerRadixString (x : JS.Number) (radix : Nat) : _root_.String := Id.run do
  let n := (String.integer x).natAbs
  let magnitude := if x.isNegative then x.neg else x
  let mut power := 1
  let mut significand := n
  let mut exponent := 0
  for e in [0:1025] do
    let lower := n / power
    let lowerValid := JS.Number.equal (.ofNat (lower * power)) magnitude
    let upperValid := JS.Number.equal (.ofNat ((lower + 1) * power)) magnitude
    if !lowerValid && !upperValid then break
    let lowerDistance := n - lower * power
    let upperDistance := (lower + 1) * power - n
    significand := if lowerValid && (!upperValid || lowerDistance < upperDistance ||
        (lowerDistance = upperDistance && lower % 2 = 0)) then lower else lower + 1
    exponent := e
    power := power * radix
  return (if x.isNegative then "-" else "") ++ radixDigits significand radix ++
    _root_.String.ofList (List.replicate exponent '0')

/-- Number.prototype.toString (§21.1.3.6). Nonintegral nondecimal formatting is implementation-approximated. -/
def numberToString (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let n ← thisNumberValue this
  let radix ← if arg args 0 == .undefined then pure (JS.Number.ofNat 10)
    else pure (← toNumber call (arg args 0)).toIntegerOrInfinity
  if !radix.isFinite || String.integer radix < 2 || String.integer radix > 36 then
    throwError .range "Invalid radix"
  if String.integer radix = 10 || !n.isFinite || n.isZero then return .string n.toJSString
  unless JS.Number.equal n n.trunc do unsupported "nonintegral Number formatting in a nondecimal radix"
  return .string (ofString (integerRadixString n (String.integer radix).toNat))

/-- Number.prototype.toFixed (§21.1.3.3), using the exact rational binary64 value and ties toward the larger integer. -/
def toFixed (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let x ← thisNumberValue this
  let f := (← toNumber call (arg args 0)).toIntegerOrInfinity
  if !f.isFinite || String.integer f < 0 || String.integer f > 100 then
    throwError .range "Invalid fraction digits"
  if !x.isFinite then return .string x.toJSString
  let negative := x.isNegative && !x.isZero
  let a := if negative then x.neg else x
  if JS.Number.lessThan a (.ofNat (10^21)) != some true then return .string x.toJSString
  let some q := a.toRat? | unsupported "finite Number has no rational value"
  let digits := (String.integer f).toNat
  let numerator := q.num.natAbs * 10^digits
  let rounded := numerator / q.den + (if 2 * (numerator % q.den) ≥ q.den then 1 else 0)
  let mut text := toString rounded
  if digits > 0 then
    if text.length ≤ digits then text := _root_.String.ofList (List.replicate (digits + 1 - text.length) '0') ++ text
    let chars := text.toList
    text := _root_.String.ofList (chars.take (chars.length - digits)) ++ "." ++
      _root_.String.ofList (chars.drop (chars.length - digits))
  return .string (ofString ((if negative then "-" else "") ++ text))

def methods : List (_root_.String × Nat × (CallFn → Value → List Value → M Value)) :=
  [("toString",1,numberToString), ("toFixed",1,toFixed),
   ("toLocaleString",0,fun _ this _ => do
      let _ ← thisNumberValue this
      unsupported "locale-sensitive Number formatting"),
   ("valueOf",0,fun _ this _ => return .number (← thisNumberValue this))]

def builtins : List Builtin :=
  [{ name := "Number", call := fun _ => numberCall,
     construct := some (fun _ call args _ => do
       let _ ← numberCall call .undefined args
       unsupported "Number wrapper objects") }] ++
  ["isInteger", "isSafeInteger", "isFinite", "isNaN"].map (fun name =>
    { name := "Number." ++ name, call := fun _ => predicate name }) ++
  methods.map (fun (name, _, f) => { name := "Number.prototype." ++ name, call := fun _ => f })

/-- Number constructor and properties (§21.1). Constants use their exact binary64 encodings. -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).numberPrototype
  let ctor ← makeConstructor "Number" "Number" 1 proto
  Global.bindGlobal global "Number" (.object ctor)
  for name in ["isInteger", "isSafeInteger", "isFinite", "isNaN"] do
    defineMethod ctor name ("Number." ++ name) 1
  for (name, bits) in [("MAX_SAFE_INTEGER", 0x433fffffffffffff), ("MIN_SAFE_INTEGER", 0xc33fffffffffffff),
      ("EPSILON", 0x3cb0000000000000), ("MAX_VALUE", 0x7fefffffffffffff), ("MIN_VALUE", 1),
      ("POSITIVE_INFINITY", 0x7ff0000000000000), ("NEGATIVE_INFINITY", 0xfff0000000000000),
      ("NaN", 0x7ff8000000000000)] do
    defineConstant ctor name (.number ⟨bits⟩)
  for (name, length, _) in methods do defineMethod proto name ("Number.prototype." ++ name) length
  -- Number.parseInt/parseFloat are the same function objects as the global functions (§21.1.2.12–13).
  for (name, length) in [("parseInt", 2), ("parseFloat", 1)] do
    let f ← makeBuiltinFunction name name length
    defineBuiltinProperty ctor name (.object f)
    Global.bindGlobal global name (.object f)
end JS.Builtins.Number
