import JS.ModuleRecord
import JS.Number
import JS.String

/-!
# Objects

The internal methods of the objects in the subset (§10.1 ordinary objects, §10.4.2 Array exotic
objects, §10.4.3 String exotic objects, §10.4.6 module namespace exotic objects). [[Get]] and [[Set]] call the getter or setter of an
accessor property, so they take the call operation as a parameter.
-/

namespace JS

open JSString (ofString)

def lengthKey : JSString := ofString "length"

/-- SameValue (§7.2.9). -/
def Value.sameValue : Value → Value → Bool
  | .number x, .number y => Number.sameValue x y
  | x, y => x == y

/-- A String value of one code unit. -/
def JSString.ofCodeUnit (c : UInt16) : JSString := ⟨[c]⟩

/-- [[GetOwnProperty]] (§10.1.5.1, §10.4.2, §10.4.3.1). The array-index properties of an array
are its elements; those of a string wrapper are its code units. -/
def Obj.ownProperty? (o : Obj) (k : PropertyKey) : Option Property :=
  match o.kind with
  | .array length writable =>
    if k = lengthKey then
      some (.data (.number (.ofNat length)) writable false false)
    else o.props.lookup k
  | .stringWrapper s =>
    match k.isArrayIndex?.bind s.codeUnitAt? with
    | some c => some (.data (.string (.ofCodeUnit c)) (writable := false) (configurable := false))
    | none =>
      if k = lengthKey then
        some (.data (.number (.ofNat s.length)) false false false)
      else o.props.lookup k
  | _ => o.props.lookup k

/-- The native error constructors' prototypes. -/
def errorPrototype (kind : ErrorKind) : M Loc := do
  let i ← intrinsics
  pure <| match kind with
    | .type => i.typeErrorPrototype
    | .range => i.rangeErrorPrototype
    | .reference => i.referenceErrorPrototype
    | .syntax => i.syntaxErrorPrototype

/-- A new native error of the given kind. The specification leaves the message
implementation-defined, so the error's own `message` is unmodelled, as is the own `stack`
property V8 gives error objects; `msg` describes the error for readers of the semantics. -/
def newError (kind : ErrorKind) (msg : String) : M Value := do
  let _ := msg
  let proto ← errorPrototype kind
  let l ← allocObj { kind := .error, proto := some proto,
                     unmodelled := [ofString "message", ofString "stack"] }
  pure (.object l)

/-- Throws a new native error of the given kind (`newError`). -/
def throwError (kind : ErrorKind) (msg : String) : M α := do
  throw (.throw (← newError kind msg))

/-- GetBindingValue (§9.1.1.1.6) of the target binding of an import binding or a namespace
object's export, which is a direct binding of a module environment record. -/
def targetBindingValue (env : EnvLoc) (x : String) : M Value := do
  match ((← getEnv env).vars.lookup x).bind (·.value) with
  | some v => pure v
  | none => throwError .reference s!"Cannot access '{x}' before initialization"

/-- The value of a namespace object's export ([[Get]], §10.4.6.8, steps 7 to 12), from the binding
it resolves to. -/
def namespaceValue : ResolvedBinding → M Value
  | .namespaceObject m => do pure (.object (← getModuleNamespace m))
  | .binding m x => do
    let some env := (← getModule m).environment
      | throwError .reference s!"Cannot access '{x}' before initialization"
    targetBindingValue env x

/-- The property of a namespace object's export ([[GetOwnProperty]], §10.4.6.5). -/
def namespaceProperty (b : ResolvedBinding) : M Property := do
  pure (.data (← namespaceValue b) true true false)

def getOwnProperty? (l : Loc) (k : PropertyKey) : M (Option Property) := do
  let o ← getObj l
  if o.unmodelled.contains k then
    match o.kind with
    | .moduleNamespace _ exports =>
      match k with
      | .string name => if let some b := exports.lookup name then return some (← namespaceProperty b)
      | .symbol _ => pure ()
    | _ => pure ()
    unsupported s!"the built-in property {k.describe}"
  pure (o.ownProperty? k)

/-- Finds a property along the prototype chain from `l`, as [[Get]], [[Set]] and [[HasProperty]]
of the objects in the subset do (§10.1.7.1, §10.1.8.1, §10.1.9.1). OrdinarySetPrototypeOf preserves acyclicity; a chain longer than the store is reported as
unsupported. -/
def findProperty? (l : Loc) (k : PropertyKey) : M (Option Property) := do
  let mut cur := l
  for _ in [0:(← get).objs.size + 1] do
    let o ← getObj cur
    match o.ownProperty? k with
    | some p => return some p
    | none =>
      if o.unmodelled.contains k then
        if let .moduleNamespace .. := o.kind then return ← getOwnProperty? cur k
        unsupported s!"the built-in property {k.describe}"
      match o.proto with
      | some p => cur := p
      | none => return none
  unsupported "a cyclic prototype chain"

/-- The value of a property found on a prototype chain (OrdinaryGet, §10.1.8.1, steps 3 to 7):
an accessor property's getter is called with the receiver. -/
def propertyValue (call : CallFn) (p : Option Property) (receiver : Value) : M Value :=
  match p with
  | none => pure .undefined
  | some (.data v ..) => pure v
  | some (.accessor getter ..) =>
    if getter matches .undefined then pure .undefined else call getter receiver []

/-- [[Get]] (OrdinaryGet, §10.1.8.1). -/
def objGet (call : CallFn) (l : Loc) (k : PropertyKey) (receiver : Value) : M Value := do
  propertyValue call (← findProperty? l k) receiver

/-- Get (§7.3.2). -/
def getProp (call : CallFn) (l : Loc) (k : PropertyKey) : M Value :=
  objGet call l k (.object l)

/-- A Property Descriptor (§6.2.6): the attributes it has fields for. -/
structure Descriptor where
  value : Option Value := none
  writable : Option Bool := none
  get : Option Value := none
  set : Option Value := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving Inhabited

/-- IsAccessorDescriptor (§6.2.6.1). -/
def Descriptor.isAccessor (d : Descriptor) : Bool := d.get.isSome || d.set.isSome

/-- IsDataDescriptor (§6.2.6.2). -/
def Descriptor.isData (d : Descriptor) : Bool := d.value.isSome || d.writable.isSome

/-- The fully populated descriptor of a property. -/
def Property.toDescriptor : Property → Descriptor
  | .data v w e c => { value := some v, writable := some w, enumerable := some e, configurable := some c }
  | .accessor g s e c => { get := some g, set := some s, enumerable := some e, configurable := some c }

/-- The descriptor CreateDataProperty passes (§7.3.5): a writable, enumerable, configurable data
property with the value. -/
def Descriptor.ofValue (v : Value) : Descriptor := (Property.data v).toDescriptor

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) for a property `current` of an object with
the given extensibility: the property after the definition, or `none` when the definition is
rejected. With `current = none` and a result, the property is created. -/
def validateAndApply (extensible : Bool) (d : Descriptor) : Option Property → Option Property
  | none =>
    -- Step 2.
    if !extensible then none
    else if d.isAccessor then
      some (.accessor (d.get.getD .undefined) (d.set.getD .undefined) (d.enumerable.getD false)
        (d.configurable.getD false))
    else
      some (.data (d.value.getD .undefined) (d.writable.getD false) (d.enumerable.getD false)
        (d.configurable.getD false))
  | some current => Id.run do
    -- Step 5.
    if !current.configurable then
      if d.configurable == some true then return none
      if let some e := d.enumerable then
        if e != current.enumerable then return none
      let generic := !d.isAccessor && !d.isData
      let currentIsAccessor := current matches .accessor ..
      if !generic && d.isAccessor != currentIsAccessor then return none
      match current with
      | .accessor g s _ _ =>
        if let some g' := d.get then
          if !Value.sameValue g' g then return none
        if let some s' := d.set then
          if !Value.sameValue s' s then return none
      | .data v w _ _ =>
        if !w then
          if d.writable == some true then return none
          if let some v' := d.value then
            if !Value.sameValue v' v then return none
    -- Step 6.
    match current with
    | .data v w e c =>
      if d.isAccessor then
        some (.accessor (d.get.getD .undefined) (d.set.getD .undefined) (d.enumerable.getD e)
          (d.configurable.getD c))
      else
        some (.data (d.value.getD v) (d.writable.getD w) (d.enumerable.getD e) (d.configurable.getD c))
    | .accessor g s e c =>
      if d.isData then
        some (.data (d.value.getD .undefined) (d.writable.getD false) (d.enumerable.getD e)
          (d.configurable.getD c))
      else
        some (.accessor (d.get.getD g) (d.set.getD s) (d.enumerable.getD e) (d.configurable.getD c))

/-- IsCallable (§7.2.3). -/
def isCallable : Value → M Bool
  | .object l => do
    match (← getObj l).kind with
    | .closure _ | .builtin _ | .builtinClosure _ => pure true
    | _ => pure false
  | _ => pure false

/-- The preferred type of ToPrimitive (§7.1.1); `default` stands for an absent preferred type. -/
inductive Hint where
  | string | number | default
  deriving DecidableEq

def isPrimitive : Value → Bool
  | .object _ => false
  | _ => true

/-- OrdinaryToPrimitive (§7.1.1.1), where `default` is not a hint. -/
def ordinaryToPrimitive (call : CallFn) (l : Loc) (hint : Hint) : M Value := do
  let names := if hint = .string then ["toString", "valueOf"] else ["valueOf", "toString"]
  for name in names do
    let method ← getProp call l (ofString name)
    if ← isCallable method then
      let result ← call method (.object l) []
      if isPrimitive result then return result
  throwError .type "Cannot convert object to primitive value"

/-- ToPrimitive (§7.1.1), with GetMethod (§7.3.10) of @@toPrimitive on the object. -/
def toPrimitive (call : CallFn) (v : Value) (hint : Hint) : M Value := do
  match v with
  | .object l =>
    let exoticToPrim ← getProp call l (.ofWellKnown .toPrimitive)
    unless exoticToPrim matches .undefined | .null do
      unless ← isCallable exoticToPrim do throwError .type "Symbol.toPrimitive is not a function"
      let hintName := match hint with
        | .default => "default" | .string => "string" | .number => "number"
      let result ← call exoticToPrim v [.string (ofString hintName)]
      if isPrimitive result then return result
      throwError .type "Cannot convert object to primitive value"
    ordinaryToPrimitive call l (if hint = .default then .number else hint)
  | _ => pure v

/-- ToNumber (§7.1.4). -/
def toNumber (call : CallFn) (v : Value) : M Number := do
  match v with
  | .undefined => pure .nan
  | .null => pure .posZero
  | .bool b => pure (if b then .ofNat 1 else .posZero)
  | .number n => pure n
  | .string s => pure (Number.stringToNumber s)
  | .symbol _ => throwError .type "Cannot convert a Symbol value to a number"
  | .object _ =>
    let p ← toPrimitive call v .number
    match p with
    | .object _ => throwError .type "Cannot convert object to primitive value"
    | .undefined => pure .nan
    | .null => pure .posZero
    | .bool b => pure (if b then .ofNat 1 else .posZero)
    | .number n => pure n
    | .string s => pure (Number.stringToNumber s)
    | .symbol _ => throwError .type "Cannot convert a Symbol value to a number"

/-- ArraySetLength (§10.4.2.4). Conversion precedes reading the old length; truncation
removes indices in descending order and restores length after a non-configurable element. -/
def arraySetLength (call : CallFn) (l : Loc) (d : Descriptor) : M Bool := do
  let mut d := d
  if let some v := d.value then
    let newLen := Number.toUint32Nat (← toNumber call v)
    let numberLen ← toNumber call v
    unless Number.equal (.ofNat newLen) numberLen do throwError .range "Invalid array length"
    d := { d with value := some (.number (.ofNat newLen)) }
  let o ← getObj l
  let .array oldLen writable := o.kind | unsupported "ArraySetLength on a non-array"
  let current : Property := .data (.number (.ofNat oldLen)) writable false false
  let some (.data value newWritable _ _) := validateAndApply o.extensible d (some current)
    | return false
  let .number n := value | unsupported "a non-numeric array length descriptor"
  let newLen := Number.toUint32Nat n
  if newLen ≥ oldLen then
    setObj l { o with kind := .array newLen newWritable }
    return true
  if !writable then return false
  -- Steps 12 to 19: defer making length non-writable until deletion finishes.
  setObj l { o with kind := .array newLen true }
  let keys := (o.props.filterMap fun (k, _) => k.isArrayIndex?).mergeSort (· ≥ ·)
  for index in keys do
    if index ≥ newLen then
      let obj ← getObj l
      let key := PropertyKey.ofNat index
      if (obj.props.lookup key).any (! ·.configurable) then
        setObj l { obj with kind := .array (index + 1) newWritable }
        return false
      setObj l { obj with props := obj.props.filter (·.1 != key) }
  modifyObj l fun obj => { obj with kind := .array newLen newWritable }
  pure true

/-- OrdinaryDefineOwnProperty (§10.1.6.1) on an object's own property list. -/
def defineInProps (l : Loc) (o : Obj) (k : PropertyKey) (d : Descriptor) : M Bool := do
  let current := o.props.lookup k
  match validateAndApply o.extensible d current with
  | none => pure false
  | some p =>
    let props := match current with
      | some _ => o.props.map fun (k', p') => if k' = k then (k', p) else (k', p')
      | none => o.props ++ [(k, p)]
    setObj l { o with props }
    pure true

/-- [[DefineOwnProperty]] (§10.1.6, §10.4.2.1, §10.4.3.2, §10.4.6.6). -/
def defineOwnProperty (call : CallFn) (l : Loc) (k : PropertyKey) (d : Descriptor) : M Bool := do
  let o ← getObj l
  if o.unmodelled.contains k then
    if let .moduleNamespace _ exports := o.kind then
      if let .string name := k then
        if let some b := exports.lookup name then
          -- §10.4.6.6, steps 2 to 9.
          let current ← namespaceValue b
          if d.configurable = some true || d.enumerable = some false || d.isAccessor ||
              d.writable = some false then
            return false
          return d.value.all (·.sameValue current)
    unsupported "defining an unmodelled own property"
  match o.kind with
  | .array length writable =>
    if k = lengthKey then return ← arraySetLength call l d
    match k.isArrayIndex? with
    | some index =>
      if index ≥ length && !writable then return false
      unless ← defineInProps l o k d do return false
      if index ≥ length then
        modifyObj l fun obj => { obj with kind := .array (index + 1) writable }
      pure true
    | none => defineInProps l o k d
  | .stringWrapper _ =>
    match o.ownProperty? k, o.props.lookup k with
    | some c, none => pure (validateAndApply o.extensible d (some c)).isSome
    | _, _ => defineInProps l o k d
  | _ => defineInProps l o k d

/-- DefinePropertyOrThrow (§7.3.8). -/
def definePropertyOrThrow (call : CallFn) (l : Loc) (k : PropertyKey) (d : Descriptor) : M Unit := do
  unless ← defineOwnProperty call l k d do throwError .type "Cannot redefine property"

/-- CreateDataProperty (§7.3.5). -/
def createDataProperty (call : CallFn) (l : Loc) (k : PropertyKey) (v : Value) : M Bool :=
  defineOwnProperty call l k (.ofValue v)

/-- CreateDataPropertyOrThrow (§7.3.6). -/
def createDataPropertyOrThrow (call : CallFn) (l : Loc) (k : PropertyKey) (v : Value) : M Unit := do
  unless ← createDataProperty call l k v do throwError .type "Cannot define property"

/-- OrdinarySetWithOwnDescriptor (§10.1.9.2), with the property that [[Set]] found along the
prototype chain (step 1: `none` when there is none). -/
def setWithOwnDescriptor (call : CallFn) (k : PropertyKey) (v : Value) (receiver : Value)
    (ownDesc : Option Property) : M Bool := do
  match ownDesc.getD (.data .undefined) with
  | .data _ writable _ _ =>
    -- Step 2.
    if !writable then return false
    let .object r := receiver | return false
    match ← getOwnProperty? r k with
    | some (.accessor ..) => pure false
    | some (.data _ false _ _) => pure false
    | some _ => defineOwnProperty call r k { value := some v }
    | none => createDataProperty call r k v
  | .accessor _ setter _ _ =>
    -- Steps 3 to 7.
    if setter matches .undefined then return false
    let _ ← call setter receiver [v]
    pure true

/-- [[Set]] (OrdinarySet, §10.1.9.1, and §10.4.6.9): whether the assignment succeeded. -/
def objSet (call : CallFn) (l : Loc) (k : PropertyKey) (v : Value) (receiver : Value) : M Bool := do
  if (← getObj l).kind matches .moduleNamespace .. then return false
  setWithOwnDescriptor call k v receiver (← findProperty? l k)

/-- [[OwnPropertyKeys]] (OrdinaryOwnPropertyKeys, §10.1.11.1, and §10.4.2, §10.4.3.3): array
indices in ascending order, then the other String keys and then the Symbol keys, each in
creation order; of a module namespace object, its exports and then its Symbol keys (§10.4.6.11).
Unmodelled own properties are left out; they are non-enumerable. -/
def enumerationKeys (l : Loc) : M (List PropertyKey) := do
  let o ← getObj l
  let keys := o.props.map (·.1)
  let indices := (keys.filterMap (·.isArrayIndex?)).mergeSort (· ≤ ·)
  let strings := keys.filter fun k => k matches .string _ && k.isArrayIndex?.isNone
  let symbols := keys.filter (· matches .symbol _)
  if let .moduleNamespace _ exports := o.kind then return exports.map (.string ·.1) ++ symbols
  let indexed := match o.kind with
    | .stringWrapper s => List.range s.length ++ indices
    | _ => indices
  let length : List PropertyKey := match o.kind with
    | .array .. | .stringWrapper _ => [lengthKey]
    | _ => []
  pure (indexed.map PropertyKey.ofNat ++ length ++ strings ++ symbols)

/-- [[OwnPropertyKeys]] (§10.1.11.1). Algorithms that inspect non-enumerable keys require all
own keys to be modelled. -/
def ownPropertyKeys (l : Loc) : M (List PropertyKey) := do
  let o ← getObj l
  unless o.unmodelled.isEmpty || o.kind matches .moduleNamespace .. do
    unsupported "unmodelled own property keys"
  enumerationKeys l

/-- The String keys among property keys, in order. -/
def stringKeys (keys : List PropertyKey) : List JSString :=
  keys.filterMap fun | .string s => some s | .symbol _ => none

/-- A module namespace object as the [[Prototype]] of another object is not modelled, as the
ordinary internal methods do not call the namespace object's along a prototype chain. -/
def checkPrototype (p : Loc) : M Unit := do
  if (← getObj p).kind matches .moduleNamespace .. then
    unsupported "a module namespace object as a prototype"

/-- GetPrototypeFromConstructor (§10.1.14): the constructor's `prototype` if it is an object,
else the intrinsic default prototype. -/
def getPrototypeFromConstructor (call : CallFn) (constructor : Loc) (intrinsicDefaultProto : Loc) :
    M Loc := do
  match ← getProp call constructor (ofString "prototype") with
  | .object p => checkPrototype p; pure p
  | _ => pure intrinsicDefaultProto

/-- OrdinaryObjectCreate (§10.1.12) with the given [[Prototype]]. -/
def ordinaryObjectCreate (proto : Option Loc) : M Loc :=
  allocObj { kind := .ordinary, proto }

def allocOrdinary : M Loc := do
  ordinaryObjectCreate (some (← intrinsics).objectPrototype)

/-- An array of more elements than array indices can address: the model's array representation
cannot hold it. -/
def arrayLimit : String := "an array of more than 2^32 - 1 elements"

/-- CreateArrayFromList (§7.3.17). -/
def allocArray (vals : List Value) : M Loc := do
  if vals.length > 4294967295 then throw (.limit arrayLimit)
  let props := vals.zipIdx |>.map fun (v, i) => (PropertyKey.ofNat i, Property.data v)
  allocObj { kind := .array vals.length true, props, proto := some (← intrinsics).arrayPrototype }

/-- OrdinarySetPrototypeOf (§10.1.2.1), including the cycle check. %Object.prototype% has
ImmutablePrototypeExoticObject.[[SetPrototypeOf]] (§10.4.7.1). -/
def setPrototypeOf (l : Loc) (proto : Option Loc) : M Bool := do
  let o ← getObj l
  if o.proto == proto then return true
  if l == (← intrinsics).objectPrototype || !o.extensible then return false
  if let some p := proto then checkPrototype p
  let mut current := proto
  for _ in [0:(← get).objs.size + 1] do
    match current with
    | none =>
      setObj l { o with proto }
      return true
    | some p =>
      if p == l then return false
      current := (← getObj p).proto
  unsupported "a cyclic prototype chain"

/-- CreateUnmappedArgumentsObject (§10.4.4.6). -/
def createUnmappedArgumentsObject (args : List Value) : M Loc := do
  let i ← intrinsics
  let indexed := args.zipIdx |>.map fun (v, n) => (PropertyKey.ofNat n, Property.data v)
  allocObj {
    kind := .arguments, proto := some i.objectPrototype, props :=
      [(.string lengthKey, .data (.number (.ofNat args.length)) true false true)] ++ indexed ++
      [(.ofWellKnown .iterator, .data (.object i.arrayValues) true false true),
       (.string (ofString "callee"), .accessor (.object i.throwTypeError) (.object i.throwTypeError) false false)] }

end JS
