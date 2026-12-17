import JS.Object

/-!
# Abstract operations

Type conversion (§7.1), testing and comparison (§7.2), operations on objects (§7.3) and the
semantics of the operators (§13). Operations that may run JavaScript code, through `valueOf` and
`toString` methods, take the call operation as a parameter.
-/

namespace JS

open JSString (ofString)

/-- The `typeof` operator (§13.5.3). -/
def typeOf (v : Value) : M JSString := do
  let callable ← isCallable v
  pure <| ofString <| match v with
    | .undefined => "undefined"
    | .null => "object"
    | .bool _ => "boolean"
    | .number _ => "number"
    | .string _ => "string"
    | .symbol _ => "symbol"
    | .object _ => if callable then "function" else "object"

/-- ToBoolean (§7.1.2). -/
def toBoolean : Value → Bool
  | .undefined | .null => false
  | .bool b => b
  | .number n => !(n.isZero || n.isNaN)
  | .string s => s.length != 0
  | .symbol _ => true
  | .object _ => true

/-- The prototype a primitive's properties are looked up on (ToObject, §7.1.18, without
allocating the wrapper). -/
def primitivePrototype : Value → M (Option Loc)
  | .bool _ => do pure (some (← intrinsics).booleanPrototype)
  | .number _ => do pure (some (← intrinsics).numberPrototype)
  | .string _ => do pure (some (← intrinsics).stringPrototype)
  | .symbol _ => do pure (some (← intrinsics).symbolPrototype)
  | _ => pure none

def describe : Value → String
  | .undefined => "undefined"
  | .null => "null"
  | _ => "a value"

/-- ToObject (§7.1.18) of a primitive for a property lookup, without allocating the wrapper:
the wrapper's own property (a string's `length` and code units) and the prototype the lookup
continues on. -/
def primitiveOwnProperty? (v : Value) (k : PropertyKey) : Option Property :=
  match v with
  | .string s =>
    if k = lengthKey then some (.data (.number (.ofNat s.length)) false false false)
    else (k.isArrayIndex?.bind s.codeUnitAt?).map fun c =>
      .data (.string (.ofCodeUnit c)) (writable := false) (configurable := false)
  | _ => none

/-- The property a lookup of `k` on a primitive finds: an own property of its wrapper, or one
along the prototype chain of the wrapper. -/
def findPrimitiveProperty? (v : Value) (k : PropertyKey) : M (Option Property) := do
  if let some p := primitiveOwnProperty? v k then return some p
  match ← primitivePrototype v with
  | some proto => findProperty? proto k
  | none => pure none

/-- The property access of GetValue (§6.2.5.5, step 3): ToObject of the base, then [[Get]] with
the given receiver ([[ThisValue]] of the reference). -/
def getPropOf (call : CallFn) (base : Value) (k : PropertyKey) (receiver : Value) : M Value := do
  match base with
  | .object l => objGet call l k receiver
  | .undefined | .null => throwError .type s!"Cannot read properties of {describe base}"
  | _ => propertyValue call (← findPrimitiveProperty? base k) receiver

/-- GetV (§7.3.3): ToObject, then [[Get]] with the value itself as the receiver. -/
def getV (call : CallFn) (v : Value) (k : PropertyKey) : M Value :=
  getPropOf call v k v

/-- GetMethod (§7.3.10): `undefined` when the property is undefined or null. -/
def getMethod (call : CallFn) (v : Value) (k : PropertyKey) : M Value := do
  let func ← getV call v k
  if func matches .undefined | .null then return .undefined
  unless ← isCallable func do throwError .type s!"{k.describe} is not a function"
  pure func

/-- The property assignment of PutValue (§6.2.5.6, step 3), in strict mode: ToObject of the
base, then [[Set]] with the given receiver ([[ThisValue]] of the reference); a failed
assignment throws. -/
def putV (call : CallFn) (base : Value) (k : PropertyKey) (x : Value) (receiver : Value) : M Unit := do
  let ok ← match base with
    | .object l => objSet call l k x receiver
    | .undefined | .null => throwError .type s!"Cannot set properties of {describe base}"
    | _ => do setWithOwnDescriptor call k x receiver (← findPrimitiveProperty? base k)
  unless ok do throwError .type s!"Cannot assign to read only property '{k.describe}'"

/-- HasProperty (§7.3.11), with [[HasProperty]] of a module namespace object (§10.4.6.7). -/
def hasProperty (l : Loc) (k : PropertyKey) : M Bool := do
  if let .moduleNamespace _ exports := (← getObj l).kind then
    if let .string name := k then return (exports.lookup name).isSome
  pure (← findProperty? l k).isSome

/-- Call (§7.3.13): throws a TypeError if the callee is not callable. -/
def callValue (call : CallFn) (f this : Value) (args : List Value) : M Value := do
  unless ← isCallable f do throwError .type "Value is not a function"
  call f this args

/-- ToString (§7.1.17) of a value that is not an object, which ToString of an object converts
to with ToPrimitive. -/
def primitiveToString : Value → M JSString
  | .undefined => pure (ofString "undefined")
  | .null => pure (ofString "null")
  | .bool b => pure (ofString (if b then "true" else "false"))
  | .number n => pure n.toJSString
  | .string s => pure s
  | .symbol _ => throwError .type "Cannot convert a Symbol value to a string"
  | .object _ => throwError .type "Cannot convert object to primitive value"

/-- ToString (§7.1.17). -/
def toJSString (call : CallFn) (v : Value) : M JSString := do
  match v with
  | .object _ => primitiveToString (← toPrimitive call v .string)
  | _ => primitiveToString v

/-- ToPropertyKey (§7.1.19). -/
def toPropertyKey (call : CallFn) (v : Value) : M PropertyKey := do
  match ← toPrimitive call v .string with
  | .symbol s => pure (.symbol s)
  | p => pure (.string (← primitiveToString p))

/-- The name SetFunctionName (§10.2.9, steps 1 and 2) derives from a property key: a Symbol's
description in brackets, or the empty String for a Symbol without description. -/
def functionName : PropertyKey → M JSString
  | .string s => pure s
  | .symbol s => do
    match ← symbolDescription s with
    | some d => pure (ofString "[" ++ d ++ ofString "]")
    | none => pure (ofString "")

/-- SymbolDescriptiveString (§20.4.3.3.1). -/
def symbolDescriptiveString (sym : SymbolId) : M JSString := do
  pure (ofString "Symbol(" ++ ((← symbolDescription sym).getD (ofString "")) ++ ofString ")")

/-- IsStrictlyEqual (§7.2.16). -/
def isStrictlyEqual : Value → Value → Bool
  | .number x, .number y => Number.equal x y
  | x, y => x == y

/-- IsLooselyEqual (§7.2.15) on primitives. A Boolean operand compares as its Number (steps 7
and 8), which is how every case with a Boolean ends up. -/
def looselyEqualPrimitives (x y : Value) : Bool :=
  let num : Value → Value
    | .bool b => .number (if b then .ofNat 1 else .posZero)
    | v => v
  match num x, num y with
  | .undefined, .null | .null, .undefined => true
  | .number a, .string b => Number.equal a (Number.stringToNumber b)
  | .string a, .number b => Number.equal (Number.stringToNumber a) b
  | x', y' => isStrictlyEqual x' y'

/-- IsLooselyEqual (§7.2.15). An object compared with a primitive other than undefined and null
is converted with ToPrimitive (steps 9 and 10). -/
def isLooselyEqual (call : CallFn) (x y : Value) : M Bool := do
  match x, y with
  | .object _, .object _ => pure (x == y)
  | .object _, .undefined | .object _, .null | .undefined, .object _ | .null, .object _ =>
    pure false
  | .object _, _ => pure (looselyEqualPrimitives (← toPrimitive call x .default) y)
  | _, .object _ => pure (looselyEqualPrimitives x (← toPrimitive call y .default))
  | _, _ => pure (looselyEqualPrimitives x y)

/-- The Number operation of a numeric binary operator (§6.1.6.1). -/
def numberOp : BinaryOp → Option (Number → Number → Number)
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .rem => some .rem
  | .bitAnd => some .bitwiseAND
  | .bitOr => some .bitwiseOR
  | .bitXor => some .bitwiseXOR
  | .shl => some .leftShift
  | .sar => some .signedRightShift
  | .shr => some .unsignedRightShift
  | _ => none

/-- IsLessThan (§7.2.13), with the operands already converted to primitives: `none` stands for
the spec's undefined. -/
def isLessThan (call : CallFn) (px py : Value) : M (Option Bool) := do
  match px, py with
  | .string a, .string b => pure (some (a.lessThan b))
  | _, _ => pure (Number.lessThan (← toNumber call px) (← toNumber call py))

/-- ApplyStringOrNumericBinaryOperator (§13.15.3) and the relational and equality operators
(§13.10, §13.11), on evaluated operands. `instanceof` and `in` are in `instanceOf` and
`hasPropertyOp`. -/
def binaryOp (call : CallFn) (op : BinaryOp) (x y : Value) : M Value := do
  match op with
  | .add =>
    let px ← toPrimitive call x .default
    let py ← toPrimitive call y .default
    match px, py with
    | .string _, _ | _, .string _ =>
      pure (.string ((← primitiveToString px) ++ (← primitiveToString py)))
    | _, _ => pure (.number (Number.add (← toNumber call px) (← toNumber call py)))
  | .exp =>
    let a ← toNumber call x
    let b ← toNumber call y
    match Number.exponentiate a b with
    | some r => pure (.number r)
    | none => unsupported "an implementation-approximated exponentiation"
  | .lt | .gt | .le | .ge =>
    let px ← toPrimitive call x .number
    let py ← toPrimitive call y .number
    let (a, b, flip) := match op with
      | .lt => (px, py, false) | .gt => (py, px, false)
      | .le => (py, px, true) | _ => (px, py, true)
    -- The spec converts in source order (LeftFirst); ToNumber on primitives has no effects.
    let r ← isLessThan call a b
    pure (.bool (if flip then r == some false else r == some true))
  | .strictEq => pure (.bool (isStrictlyEqual x y))
  | .strictNe => pure (.bool !(isStrictlyEqual x y))
  | .looseEq => pure (.bool (← isLooselyEqual call x y))
  | .looseNe => pure (.bool !(← isLooselyEqual call x y))
  | .instanceof | .in => unsupported "instanceof and in are evaluated by the interpreter"
  | _ =>
    match numberOp op with
    | some f => pure (.number (f (← toNumber call x) (← toNumber call y)))
    | none => unsupported "operator"

/-- OrdinaryHasInstance (§7.3.21). Bound functions are not in the subset. -/
def ordinaryHasInstance (call : CallFn) (c v : Value) : M Bool := do
  unless ← isCallable c do return false
  let .object t := c | return false
  let .object o := v | return false
  let .object proto ← getProp call t (ofString "prototype")
    | throwError .type "Function has non-object prototype in instanceof check"
  let mut cur := (← getObj o).proto
  for _ in [0:(← get).objs.size + 1] do
    match cur with
    | none => return false
    | some p =>
      if p = proto then return true
      cur := (← getObj p).proto
  unsupported "a cyclic prototype chain"

/-- InstanceofOperator (§13.10.2). -/
def instanceOf (call : CallFn) (v target : Value) : M Bool := do
  unless target matches .object _ do throwError .type "Right-hand side of 'instanceof' is not an object"
  let handler ← getMethod call target (.ofWellKnown .hasInstance)
  unless handler matches .undefined do
    return toBoolean (← call handler target [v])
  unless ← isCallable target do throwError .type "Right-hand side of 'instanceof' is not callable"
  ordinaryHasInstance call target v

/-- The unary operators other than `typeof` and `delete` (§13.5). -/
def unaryOp (call : CallFn) (op : UnaryOp) (v : Value) : M Value := do
  match op with
  | .neg => pure (.number (← toNumber call v).neg)
  | .plus => pure (.number (← toNumber call v))
  | .not => pure (.bool !(toBoolean v))
  | .bitNot => pure (.number (← toNumber call v).bitwiseNOT)
  | .void => pure .undefined
  | .typeof => pure (.string (← typeOf v))

end JS
