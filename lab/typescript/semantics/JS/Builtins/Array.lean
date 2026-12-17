import JS.Builtins.Iterator

namespace JS.Builtins.Array

open JSString (ofString)
open JS.Builtins.Object (toObject lengthOfArrayLike toLength deletePropertyOrThrow)

abbrev Native := CallFn → Value → List Value → M Value

def getIndex (call : CallFn) (o i : Nat) : M Value := getProp call o (.ofNat i)
def hasIndex (o i : Nat) : M Bool := hasProperty o (.ofNat i)
def putIndex (call : CallFn) (o i : Nat) (v : Value) : M Unit := Object.set call o (.ofNat i) v
def createIndex (call : CallFn) (o i : Nat) (v : Value) : M Unit := createDataPropertyOrThrow call o (.ofNat i) v
def deleteIndex (o i : Nat) : M Unit := deletePropertyOrThrow o (.ofNat i)
def setLength (call : CallFn) (o len : Nat) : M Unit := Object.set call o lengthKey (.number (.ofNat len))
def num (n : Nat) : Value := .number (.ofNat n)

/-- IsArray (§7.2.2), for the object kinds in the subset. -/
def isArrayValue (v : Value) : M Bool := do
  let .object l := v | return false
  pure <| match (← getObj l).kind with | .array .. => true | _ => false

/-- ArrayCreate (§10.4.2.2) with the given prototype. -/
def arrayCreateWith (length : Nat) (proto : Loc) : M Loc := do
  if length > 4294967295 then throwError .range "Invalid array length"
  allocObj { kind := .array length true, proto := some proto }

/-- ArrayCreate (§10.4.2.2). -/
def arrayCreate (length : Nat) : M Loc := do
  arrayCreateWith length (← intrinsics).arrayPrototype

/-- The intrinsic Array constructor is identified by its builtin identity. -/
def isArrayConstructor (v : Value) : M Bool := do
  let .object l := v | return false
  pure <| match (← getObj l).kind with | .builtin "Array" => true | _ => false

/-- IsConstructor (§7.2.4) of the built-in and ECMAScript function objects Array built-ins
construct with. -/
def isConstructorValue (v : Value) : M Bool := do
  let .object l := v | return false
  match (← getObj l).kind with
  | .closure c => pure (c.kind matches .normal | .classConstructor ..)
  | .builtin name => pure (["Object", "Error", "TypeError", "RangeError", "ReferenceError",
      "SyntaxError", "String", "Number", "Boolean", "Function", "Array", "Map", "Set",
      "Symbol"].contains name)
  | _ => pure false

/-- ArraySpeciesCreate (§10.4.2.3). Construct of a species constructor other than %Array%, which
is ArrayCreate, is not in the subset. -/
def speciesCreate (call : CallFn) (o len : Nat) : M Loc := do
  unless ← isArrayValue (.object o) do return ← arrayCreate len
  let mut c ← getProp call o (ofString "constructor")
  if let .object cl := c then
    c ← getProp call cl (.ofWellKnown .species)
    if c matches .null then c := .undefined
  if c matches .undefined then return ← arrayCreate len
  unless ← isConstructorValue c do throwError .type "Species is not a constructor"
  unless ← isArrayConstructor c do unsupported "a non-intrinsic Array species constructor"
  arrayCreate len

/-- ToIntegerOrInfinity (§7.1.5), clamped to a finite interval. -/
def integer (call : CallFn) (v : Value) (bound : Nat) : M Int := do
  let n := (← toNumber call v).toIntegerOrInfinity
  if n.isZero then return 0
  if !n.isFinite then return if n.isNegative then -(Int.ofNat bound) else Int.ofNat bound
  let some r := n.toRat? | unsupported "a finite Number without a rational value"
  pure (max (-(Int.ofNat bound)) (min (Int.ofNat bound) r.floor))

/-- A relative index normalized to [0, length] (§23.1.3). -/
def relativeIndex (call : CallFn) (v : Value) (len : Nat) : M Nat := do
  let n ← integer call v len
  pure (if n < 0 then (Int.ofNat len + n).toNat else n.toNat)

/-- Array (§23.1.1.1), creating the array with the given prototype: that of NewTarget
(GetPrototypeFromConstructor), which is %Array.prototype% when called. -/
def create (proto : Loc) (call : CallFn) (args : List Value) : M Value := do
  match args with
  | [] => pure (.object (← arrayCreateWith 0 proto))
  | [value] =>
    let a ← arrayCreateWith 0 proto
    let len ← match value with
      | .number n => do
        let len := n.toUint32Nat
        unless Number.equal (.ofNat len) n do throwError .range "Invalid array length"
        pure len
      | _ => do
        createIndex call a 0 value
        pure 1
    setLength call a len
    pure (.object a)
  | _ =>
    let a ← arrayCreateWith args.length proto
    for k in [0:args.length] do createIndex call a k (arg args k)
    pure (.object a)

/-- Array.isArray (§23.1.2.2). -/
def isArray : Native := fun _ _ args => do pure (.bool (← isArrayValue (arg args 0)))

/-- IsConstructor (§7.2.4) for deciding whether Array.from/of construct with the `this` value:
Construct of %Array% is ArrayCreate, and other constructors are not in the subset. -/
def checkConstructor (this : Value) : M Unit := do
  if ← isArrayConstructor this then return
  if ← isConstructorValue this then unsupported "custom construction in Array.from or Array.of"

/-- Array.of (§23.1.2.3). -/
def of : Native := fun call this args => do
  checkConstructor this
  let a ← arrayCreate args.length
  for i in [0:args.length] do createIndex call a i (arg args i)
  setLength call a args.length
  pure (.object a)

/-- Array.from (§23.1.2.1). -/
def fromArray : BuiltinCall := fun fuel call this args => do
  let items := arg args 0
  let mapper := arg args 1
  let mapping := mapper != .undefined
  if mapping then
    unless ← isCallable mapper do throwError .type "Array.from mapper is not callable"
  let usingIterator ← getMethod call items (.ofWellKnown .iterator)
  if usingIterator != .undefined then
    checkConstructor this
    let a ← arrayCreate 0
    let r ← getIteratorFromMethod call items usingIterator
    for k in [0:fuel] do
      let some next ← iteratorStepValue call r | do
        setLength call a k
        return .object a
      closeIfAbrupt call r do
        let mapped ← if mapping then callValue call mapper (arg args 2) [next, num k] else pure next
        createIndex call a k mapped
    throw .outOfFuel
  let source ← toObject items
  let len ← lengthOfArrayLike call source
  checkConstructor this
  let a ← arrayCreate len
  for k in [0:len] do
    let value ← getIndex call source k
    let value ← if mapping then callValue call mapper (arg args 2) [value, num k] else pure value
    createIndex call a k value
  setLength call a len
  pure (.object a)

/-- Array.prototype.push (§23.1.3.23): Set each argument then Set length. -/
def push : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  if len + args.length > 9007199254740991 then throwError .type "Invalid array-like length"
  for i in [0:args.length] do putIndex call o (len + i) (arg args i)
  setLength call o (len + args.length)
  pure (num (len + args.length))

/-- Array.prototype.pop (§23.1.3.22). -/
def pop : Native := fun call this _ => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  if len == 0 then
    setLength call o 0
    return .undefined
  let value ← getIndex call o (len - 1)
  deleteIndex o (len - 1)
  setLength call o (len - 1)
  pure value

/-- Array.prototype.shift (§23.1.3.27). -/
def shift : Native := fun call this _ => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  if len == 0 then
    setLength call o 0
    return .undefined
  let first ← getIndex call o 0
  for k in [1:len] do
    if ← hasIndex o k then putIndex call o (k - 1) (← getIndex call o k)
    else deleteIndex o (k - 1)
  deleteIndex o (len - 1)
  setLength call o (len - 1)
  pure first

/-- Array.prototype.unshift (§23.1.3.37), moving existing indices in descending order. -/
def unshift : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let count := args.length
  if len + count > 9007199254740991 then throwError .type "Invalid array-like length"
  if count > 0 then
    for i in [0:len] do
      let k := len - 1 - i
      if ← hasIndex o k then putIndex call o (k + count) (← getIndex call o k)
      else deleteIndex o (k + count)
    for i in [0:count] do putIndex call o i (arg args i)
  setLength call o (len + count)
  pure (num (len + count))

/-- Array.prototype.slice (§23.1.3.28), preserving absent properties. -/
def slice : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let start ← relativeIndex call (arg args 0) len
  let stop ← if arg args 1 == .undefined then pure len else relativeIndex call (arg args 1) len
  let count := stop - start
  let a ← speciesCreate call o count
  for i in [0:count] do
    if ← hasIndex o (start + i) then createIndex call a i (← getIndex call o (start + i))
  setLength call a count
  pure (.object a)

/-- Computes splice's actualDeleteCount (§23.1.3). -/
def deleteCount (call : CallFn) (args : List Value) (len start : Nat) : M Nat := do
  if args.isEmpty then return 0
  if args.length == 1 then return len - start
  pure (min (len - start) (← integer call (arg args 1) len).toNat)

/-- Array.prototype.splice (§23.1.3.31). -/
def splice : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let start ← relativeIndex call (arg args 0) len
  let count ← deleteCount call args len start
  let items := args.drop 2
  let added := items.length
  if len + added - count > 9007199254740991 then throwError .type "Invalid array-like length"
  let a ← speciesCreate call o count
  for i in [0:count] do
    if ← hasIndex o (start + i) then createIndex call a i (← getIndex call o (start + i))
  setLength call a count
  if added < count then
    for k in [start:len - count] do
      if ← hasIndex o (k + count) then putIndex call o (k + added) (← getIndex call o (k + count))
      else deleteIndex o (k + added)
    for i in [0:count - added] do deleteIndex o (len - 1 - i)
  else if added > count then
    for i in [0:len - count - start] do
      let k := len - count - 1 - i
      if ← hasIndex o (k + count) then putIndex call o (k + added) (← getIndex call o (k + count))
      else deleteIndex o (k + added)
  for i in [0:added] do putIndex call o (start + i) (arg items i)
  setLength call o (len - count + added)
  pure (.object a)

/-- IsConcatSpreadable (§23.1.3.2.1). -/
def isConcatSpreadable (call : CallFn) (o : Value) : M Bool := do
  let .object l := o | return false
  let spreadable ← getProp call l (.ofWellKnown .isConcatSpreadable)
  if spreadable != .undefined then return toBoolean spreadable
  isArrayValue o

/-- Array.prototype.concat (§23.1.3.2). -/
def concat : Native := fun call this args => do
  let o ← toObject this
  let a ← speciesCreate call o 0
  let mut n := 0
  for item in .object o :: args do
    if ← isConcatSpreadable call item then
      let .object source := item | unsupported "a spreadable primitive"
      let len ← lengthOfArrayLike call source
      if n + len > 9007199254740991 then throwError .type "Invalid array-like length"
      for k in [0:len] do
        if ← hasIndex source k then createIndex call a n (← getIndex call source k)
        n := n + 1
    else
      if n ≥ 9007199254740991 then throwError .type "Invalid array-like length"
      createIndex call a n item
      n := n + 1
  setLength call a n
  pure (.object a)

/-- Array.prototype.join (§23.1.3.18). Recursive cycles have implementation-defined handling. -/
def join : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let sep ← if arg args 0 == .undefined then pure (ofString ",") else toJSString call (arg args 0)
  let mut result := ofString ""
  for k in [0:len] do
    if k > 0 then result := result ++ sep
    let value ← getIndex call o k
    unless value == .undefined || value == .null do result := result ++ (← toJSString call value)
  pure (.string result)

/-- Array.prototype.toString (§23.1.3.36), dynamically looking up join. -/
def toString : Native := fun call this _ => do
  let o ← toObject this
  let method ← getProp call o (ofString "join")
  if ← isCallable method then call method (.object o) []
  else Object.toString call (.object o) []

/-- Array.prototype.indexOf/lastIndexOf/includes (§23.1.3.17, §23.1.3.20, §23.1.3.16). Includes uses Get and SameValueZero. -/
def search (mode : String) : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let failure := if mode == "includes" then .bool false else .number (.ofInt (-1))
  if len == 0 then return failure
  let backwards := mode == "lastIndexOf"
  let n ← if backwards && args.length < 2 then pure (Int.ofNat (len - 1))
    else integer call (arg args 1) (len + 1)
  if backwards && n < -(Int.ofNat len) then return failure
  if !backwards && n ≥ Int.ofNat len then return failure
  let start := if n < 0 then (Int.ofNat len + n).toNat else min n.toNat (len - 1)
  let count := if backwards then start + 1 else len - start
  for i in [0:count] do
    let k := if backwards then start - i else start + i
    if mode == "includes" || (← hasIndex o k) then
      let value ← getIndex call o k
      let equal := if mode == "includes" then
        match value, arg args 0 with
        | .number a, .number b => Number.sameValueZero a b
        | a, b => a == b
        else isStrictlyEqual value (arg args 0)
      if equal then return if mode == "includes" then .bool true else num k
  pure failure

/-- Array.prototype.reverse (§23.1.3.26), preserving holes and the prescribed Get/Set order. -/
def reverse : Native := fun call this _ => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  for lower in [0:len / 2] do
    let upper := len - lower - 1
    let lowerExists ← hasIndex o lower
    let lowerValue ← if lowerExists then getIndex call o lower else pure .undefined
    let upperExists ← hasIndex o upper
    let upperValue ← if upperExists then getIndex call o upper else pure .undefined
    if lowerExists && upperExists then
      putIndex call o lower upperValue
      putIndex call o upper lowerValue
    else if !lowerExists && upperExists then
      putIndex call o lower upperValue
      deleteIndex o upper
    else if lowerExists && !upperExists then
      deleteIndex o lower
      putIndex call o upper lowerValue
  pure (.object o)

/-- Array.prototype.fill (§23.1.3.7). -/
def fill : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let start ← relativeIndex call (arg args 1) len
  let stop ← if arg args 2 == .undefined then pure len else relativeIndex call (arg args 2) len
  for k in [start:stop] do putIndex call o k (arg args 0)
  pure (.object o)

/-- Array.prototype.map/filter/forEach/some/every (§23.1.3.21, §23.1.3.8, §23.1.3.15, §23.1.3.29, §23.1.3.6) and FindViaPredicate (§23.1.3.12.1) for find/findIndex/findLast/findLastIndex. The initial length is fixed; HasProperty and Get observe callback mutations at each index. -/
def iterate (mode : String) : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let callback := arg args 0
  unless ← isCallable callback do throwError .type "Callback is not callable"
  let result ← if mode == "map" then speciesCreate call o len
    else if mode == "filter" then speciesCreate call o 0 else pure 0
  let finding := ["find", "findIndex", "findLast", "findLastIndex"].contains mode
  let backwards := mode == "findLast" || mode == "findLastIndex"
  let mut target := 0
  for i in [0:len] do
    let k := if backwards then len - 1 - i else i
    if finding || (← hasIndex o k) then
      let value ← getIndex call o k
      let mapped ← callValue call callback (arg args 1) [value, num k, .object o]
      let selected := toBoolean mapped
      if mode == "map" then createIndex call result k mapped
      else if mode == "filter" then
        if selected then
          createIndex call result target value
          target := target + 1
      else if mode == "some" && selected then return .bool true
      else if mode == "every" && !selected then return .bool false
      else if finding && selected then
        return if mode == "find" || mode == "findLast" then value else num k
  if mode == "map" || mode == "filter" then return .object result
  if mode == "some" then return .bool false
  if mode == "every" then return .bool true
  if mode == "findIndex" || mode == "findLastIndex" then return .number (.ofInt (-1))
  pure .undefined

/-- Array.prototype.reduce/reduceRight (§23.1.3.24, §23.1.3.25), including the absent initial accumulator. -/
def reduce (backwards : Bool) : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let callback := arg args 0
  unless ← isCallable callback do throwError .type "Callback is not callable"
  let mut initialized : Bool := args.length ≥ 2
  let mut accumulator := arg args 1
  for i in [0:len] do
    let k := if backwards then len - 1 - i else i
    if ← hasIndex o k then
      let value ← getIndex call o k
      if initialized then accumulator ← call callback .undefined [accumulator, value, num k, .object o]
      else
        accumulator := value
        initialized := true
  unless initialized do throwError .type "Reduce of empty array with no initial value"
  pure accumulator

/-- CompareArrayElements (§23.1.3.30.2), ordering undefined after defined values. -/
def compareElements (call : CallFn) (comparator x y : Value) : M Bool := do
  if x == .undefined then return y == .undefined
  if y == .undefined then return true
  if comparator != .undefined then
    let n ← toNumber call (← call comparator .undefined [x, y])
    pure (n.isNaN || n.isZero || n.isNegative)
  else
    let sx ← toJSString call x
    let sy ← toJSString call y
    pure (!sy.lessThan sx)

/-- Stable merge sort for SortIndexedProperties (§23.1.3.30.1). For consistent comparators its result matches conforming engines; comparator call order is implementation-defined. -/
def merge (compare : Value → Value → M Bool) : List Value → List Value → M (List Value)
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    if ← compare x y then pure (x :: (← merge compare xs (y :: ys)))
    else pure (y :: (← merge compare (x :: xs) ys))
termination_by xs ys => xs.length + ys.length

def mergeSort (compare : Value → Value → M Bool) (xs : List Value) : M (List Value) := do
  if h : xs.length ≤ 1 then return xs
  else
    let n := xs.length / 2
    let left ← mergeSort compare (xs.take n)
    let right ← mergeSort compare (xs.drop n)
    merge compare left right
termination_by xs.length

/-- Array.prototype.sort/toSorted (§23.1.3.30, §23.1.3.34), using skip-holes/read-through-holes respectively. -/
def sort (copy : Bool) : Native := fun call this args => do
  let comparator := arg args 0
  if comparator != .undefined then
    unless ← isCallable comparator do throwError .type "Comparator is not callable"
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let a ← if copy then arrayCreate len else pure o
  let mut items := []
  for k in [0:len] do
    if copy || (← hasIndex o k) then items := items ++ [← getIndex call o k]
  let sorted ← mergeSort (compareElements call comparator) items
  for k in [0:sorted.length] do
    if copy then createIndex call a k (arg sorted k) else putIndex call a k (arg sorted k)
  unless copy do
    for k in [sorted.length:len] do deleteIndex o k
  pure (.object a)

/-- Array.prototype.at (§23.1.3.1). -/
def atIndex : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let relative ← integer call (arg args 0) (len + 1)
  let k := if relative < 0 then Int.ofNat len + relative else relative
  if k < 0 || k ≥ Int.ofNat len then return .undefined
  getIndex call o k.toNat

/-- FlattenIntoArray (§23.1.3.13.1), with live HasProperty checks and a fixed source length. -/
partial def flatten (call : CallFn) (target source len start depth : Nat)
    (infinite : Bool) (ancestors : List Loc) (mapper thisArg : Value) : M Nat := do
  let mut n := start
  for k in [0:len] do
    if ← hasIndex source k then
      let value ← getIndex call source k
      let value ← if mapper == .undefined then pure value
        else callValue call mapper thisArg [value, num k, .object source]
      if (infinite || depth > 0) && (← isArrayValue value) then
        let .object inner := value | unsupported "array without object identity"
        let innerLen ← lengthOfArrayLike call inner
        if infinite && ancestors.contains inner then unsupported "an infinitely flattened cyclic array"
        n ← flatten call target inner innerLen n (depth - 1) infinite (inner :: ancestors) .undefined .undefined
      else
        if n ≥ 9007199254740991 then throwError .type "Flattened array exceeds maximum length"
        createIndex call target n value
        n := n + 1
  pure n

/-- Array.prototype.flat/flatMap (§23.1.3.13, §23.1.3.14). Infinite depth traverses acyclic arrays; cycles are reported as unsupported. -/
def flat (mapping : Bool) : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let mapper := if mapping then arg args 0 else .undefined
  let mut depth := 1
  let mut infinite := false
  unless mapping || arg args 0 == .undefined do
    let n := (← toNumber call (arg args 0)).toIntegerOrInfinity
    if !n.isFinite && !n.isNegative then infinite := true
    if n.isNegative then depth := 0
    else if let some r := n.toRat? then depth := r.floor.toNat
  if mapping then
    unless ← isCallable mapper do throwError .type "Callback is not callable"
  let a ← speciesCreate call o 0
  let _ ← flatten call a o len 0 depth infinite [o] mapper (arg args 1)
  pure (.object a)

/-- Array.prototype.toReversed (§23.1.3.33), materializing holes as undefined. -/
def toReversed : Native := fun call this _ => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let a ← arrayCreate len
  for k in [0:len] do createIndex call a k (← getIndex call o (len - 1 - k))
  pure (.object a)

/-- Array.prototype.toSpliced (§23.1.3.35), omitting reads of deleted indices. -/
def toSpliced : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let start ← relativeIndex call (arg args 0) len
  let count ← deleteCount call args len start
  let items := args.drop 2
  let newLen := len + items.length - count
  if newLen > 9007199254740991 then throwError .type "Invalid array-like length"
  let a ← arrayCreate newLen
  for k in [0:start] do createIndex call a k (← getIndex call o k)
  for k in [0:items.length] do createIndex call a (start + k) (arg items k)
  for k in [start + count:len] do
    createIndex call a (k - count + items.length) (← getIndex call o k)
  pure (.object a)

/-- Array.prototype.with (§23.1.3.39), checking range before any indexed Get. -/
def withValue : Native := fun call this args => do
  let o ← toObject this
  let len ← lengthOfArrayLike call o
  let relative ← integer call (arg args 0) (len + 1)
  let actual := if relative < 0 then Int.ofNat len + relative else relative
  if actual < 0 || actual ≥ Int.ofNat len then throwError .range "Invalid index"
  let a ← arrayCreate len
  for k in [0:len] do
    createIndex call a k (← if k == actual.toNat then pure (arg args 1) else getIndex call o k)
  pure (.object a)

/-- Array.prototype.keys/values/entries (§23.1.3.19, §23.1.3.38, §23.1.3.5) with
CreateArrayIterator (§23.1.5.1). -/
def iterator (kind : IterationKind) : Native := fun _ this _ => do
  let o ← toObject this
  Iterator.createIteratorFromClosure .arrayIterator (← intrinsics).arrayIteratorPrototype
    (.array o kind 0)

def methods : List (String × Nat × Native) :=
  [("push", 1, push), ("pop", 0, pop), ("shift", 0, shift), ("unshift", 1, unshift),
   ("slice", 2, slice), ("splice", 2, splice), ("concat", 1, concat), ("join", 1, join),
   ("toString", 0, toString), ("indexOf", 1, search "indexOf"),
   ("lastIndexOf", 1, search "lastIndexOf"), ("includes", 1, search "includes"),
   ("reverse", 0, reverse), ("fill", 1, fill), ("map", 1, iterate "map"),
   ("filter", 1, iterate "filter"), ("reduce", 1, reduce false), ("reduceRight", 1, reduce true),
   ("forEach", 1, iterate "forEach"), ("some", 1, iterate "some"), ("every", 1, iterate "every"),
   ("find", 1, iterate "find"), ("findIndex", 1, iterate "findIndex"),
   ("findLast", 1, iterate "findLast"), ("findLastIndex", 1, iterate "findLastIndex"),
   ("sort", 1, sort false), ("at", 1, atIndex), ("flat", 0, flat false), ("flatMap", 1, flat true),
   ("toReversed", 0, toReversed), ("toSorted", 1, sort true), ("toSpliced", 2, toSpliced),
   ("with", 2, withValue), ("keys", 0, iterator .key), ("entries", 0, iterator .keyValue)]

def statics : List (String × Nat × BuiltinCall) :=
  [("isArray", 1, fun _ => isArray), ("of", 0, fun _ => of), ("from", 1, fromArray)]

def builtins : List Builtin :=
  [{ name := "Array", call := fun _ call _ args => do create (← intrinsics).arrayPrototype call args,
     construct := some fun _ call args newTarget => do
       create (← getPrototypeFromConstructor call newTarget (← intrinsics).arrayPrototype) call args }] ++
  methods.map (fun (name, _, call) => { name := "Array.prototype." ++ name, call := fun _ => call }) ++
  statics.map (fun (name, _, call) => { name := "Array." ++ name, call }) ++
  [{ name := "Array.prototype.values", call := fun _ => iterator .value },
   { name := "get Array[@@species]", call := fun _ _ this _ => pure this }]

/-- The names in Array.prototype[@@unscopables] (§23.1.3.41), in order. -/
def unscopables : List String :=
  ["at", "copyWithin", "entries", "fill", "find", "findIndex", "findLast", "findLastIndex", "flat",
   "flatMap", "includes", "keys", "toReversed", "toSorted", "toSpliced", "values"]

/-- Installs Array (§23.1) and the specified lengths of its methods. -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).arrayPrototype
  let values := Value.object (← intrinsics).arrayValues
  let ctor ← makeConstructor "Array" "Array" 1 proto
  Object.declareGlobal global "Array" (.object ctor)
  for (name, len, _) in statics do defineMethod ctor name ("Array." ++ name) len
  defineGetter ctor (.ofWellKnown .species) "[Symbol.species]" "get Array[@@species]"
  for (name, len, _) in methods do defineMethod proto name ("Array.prototype." ++ name) len
  defineBuiltinProperty proto "values" values
  defineOwnBuiltin proto (.ofWellKnown .iterator) (.data values true false true)
  let list ← ordinaryObjectCreate none
  for name in unscopables do defineOwnBuiltin list (ofString name) (.data (.bool true))
  defineOwnBuiltin proto (.ofWellKnown .unscopables) (.data (.object list) false false true)

end JS.Builtins.Array
