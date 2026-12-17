import JS.Builtins.Iterator
import JS.Builtins.Global

namespace JS.Builtins.Set

open JSString (ofString)

abbrev SetData := Array (Option Value)

/-- RequireInternalSlot(S, [[SetData]]) (§7.3.1): the Set and its elements. -/
def thisSet (this : Value) : M (Loc × SetData) := do
  let .object l := this | throwError .type "Set method called on incompatible receiver"
  let .set data := (← getObj l).kind | throwError .type "Set method called on incompatible receiver"
  pure (l, data)

def setData (l : Loc) (data : SetData) : M Unit :=
  modifyObj l fun o => { o with kind := .set data }

/-- SetDataIndex (§24.2.1.4). -/
def setDataIndex (data : SetData) (value : Value) : Option Nat :=
  let value := canonicalizeKeyedCollectionKey value
  data.findIdx? fun | some e => Value.sameValue e value | none => false

/-- SetDataHas (§24.2.1.3). -/
def setDataHas (data : SetData) (value : Value) : Bool := (setDataIndex data value).isSome

/-- SetDataSize (§24.2.1.5). -/
def setDataSize (data : SetData) : Nat := (data.filter Option.isSome).size

/-- A Set Record (§24.2.1.1); a [[Size]] of +∞ is `none`. -/
structure SetRecord where
  setObject : Loc
  size : Option Nat
  has : Value
  keys : Value

/-- Whether a size is at most a Set Record's [[Size]]. -/
def SetRecord.atLeast (r : SetRecord) (n : Nat) : Bool := r.size.all (n ≤ ·)

/-- GetSetRecord (§24.2.1.2). -/
def getSetRecord (call : CallFn) (obj : Value) : M SetRecord := do
  let .object o := obj | throwError .type "Set operation requires an object"
  let numSize ← toNumber call (← getProp call o (ofString "size"))
  if numSize.isNaN then throwError .type "The size of the set-like is NaN"
  let intSize := numSize.toIntegerOrInfinity
  if intSize.isNegative && !intSize.isZero then throwError .range "The size of the set-like is negative"
  let size ← if !intSize.isFinite then pure none else
    match intSize.toRat? with
    | some r => pure (some r.floor.toNat)
    | none => unsupported "a finite Number without a rational value"
  let has ← getProp call o (ofString "has")
  unless ← isCallable has do throwError .type "The has property of the set-like is not callable"
  let keys ← getProp call o (ofString "keys")
  unless ← isCallable keys do throwError .type "The keys property of the set-like is not callable"
  pure { setObject := o, size, has, keys }

/-- Calls the Set Record's [[Has]] on a value. -/
def SetRecord.contains (call : CallFn) (r : SetRecord) (e : Value) : M Bool := do
  pure (toBoolean (← call r.has (.object r.setObject) [e]))

/-- The values of the iterator GetIteratorFromMethod(otherRec.[[SetObject]], otherRec.[[Keys]])
(§7.4.3) yields, folded with `f`. -/
def foldKeys (fuel : Nat) (call : CallFn) (r : SetRecord) (init : σ) (f : σ → Value → M σ) : M σ := do
  let keysIter ← getIteratorFromMethod call (.object r.setObject) r.keys
  let mut acc := init
  for _ in [0:fuel] do
    let some next ← iteratorStepValue call keysIter | return acc
    acc ← f acc next
  throw .outOfFuel

/-- Whether a value the keys iterator yields satisfies `p`; the iterator is closed with
IteratorClose (§7.4.11) at the first such value. -/
def anyKey (fuel : Nat) (call : CallFn) (r : SetRecord) (p : Value → M Bool) : M Bool := do
  let keysIter ← getIteratorFromMethod call (.object r.setObject) r.keys
  for _ in [0:fuel] do
    let some next ← iteratorStepValue call keysIter | return false
    if ← p next then
      iteratorClose call keysIter
      return true
  throw .outOfFuel

/-- Whether an element of the live [[SetData]] of `l` satisfies `p`, visiting the elements in
order and re-reading the number of elements after each call of `p`. -/
def anyElement (fuel : Nat) (l : Loc) (p : Value → M Bool) : M Bool := do
  let mut index := 0
  for _ in [0:fuel] do
    let (_, data) ← thisSet (.object l)
    if index ≥ data.size then return false
    let e := data[index]!
    index := index + 1
    if let some e := e then
      if ← p e then return true
  throw .outOfFuel

def newSet (data : SetData) : M Value := do
  pure (.object (← allocObj { kind := .set data, proto := some (← intrinsics).setPrototype }))

/-- Set (§24.2.2.1) as a constructor. -/
def construct (fuel : Nat) (call : CallFn) (args : List Value) (newTarget : Loc) : M Value := do
  let proto ← getPrototypeFromConstructor call newTarget (← intrinsics).setPrototype
  let set ← allocObj { kind := .set #[], proto := some proto }
  let iterable := arg args 0
  if iterable matches .undefined | .null then return .object set
  let adder ← getProp call set (ofString "add")
  unless ← isCallable adder do throwError .type "Set.prototype.add is not a function"
  let r ← getIterator call iterable
  for _ in [0:fuel] do
    let some next ← iteratorStepValue call r | return .object set
    closeIfAbrupt call r do
      let _ ← call adder (.object set) [next]
  throw .outOfFuel

/-- Set.prototype.add (§24.2.4.1). -/
def add (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, data) ← thisSet this
  let value := canonicalizeKeyedCollectionKey (arg args 0)
  unless setDataHas data value do setData l (data.push (some value))
  pure this

/-- Set.prototype.clear (§24.2.4.2). -/
def clear (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let (l, data) ← thisSet this
  setData l (data.map fun _ => none)
  pure .undefined

/-- Set.prototype.delete (§24.2.4.4). -/
def delete (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, data) ← thisSet this
  let some i := setDataIndex data (arg args 0) | return .bool false
  setData l (data.set! i none)
  pure (.bool true)

/-- Set.prototype.difference (§24.2.4.5). -/
def difference (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let (_, data) ← thisSet (.object l)
  let mut result := data
  if otherRec.atLeast (setDataSize data) then
    for index in [0:data.size] do
      if let some (some e) := result[index]? then
        if ← otherRec.contains call e then result := result.set! index none
  else
    result ← foldKeys fuel call otherRec result fun result next => do
      match setDataIndex result next with
      | some i => pure (result.set! i none)
      | none => pure result
  newSet result

/-- Set.prototype.intersection (§24.2.4.9). -/
def intersection (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let (_, data) ← thisSet (.object l)
  let mut result : SetData := #[]
  if otherRec.atLeast (setDataSize data) then
    let mut index := 0
    for _ in [0:fuel] do
      let (_, data) ← thisSet (.object l)
      if index ≥ data.size then return ← newSet result
      let e := data[index]!
      index := index + 1
      if let some e := e then
        if ← otherRec.contains call e then
          unless setDataHas result e do result := result.push (some e)
    throw .outOfFuel
  else
    result ← foldKeys fuel call otherRec result fun result next => do
      let next := canonicalizeKeyedCollectionKey next
      let (_, data) ← thisSet (.object l)
      pure (if setDataHas data next && !setDataHas result next then result.push (some next) else result)
    newSet result

/-- Set.prototype.isDisjointFrom (§24.2.4.10). -/
def isDisjointFrom (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let (_, data) ← thisSet (.object l)
  if otherRec.atLeast (setDataSize data) then
    pure (.bool !(← anyElement fuel l (otherRec.contains call)))
  else
    pure (.bool !(← anyKey fuel call otherRec fun next => do
      pure (setDataHas (← thisSet (.object l)).2 next)))

/-- Set.prototype.isSubsetOf (§24.2.4.11). -/
def isSubsetOf (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let (_, data) ← thisSet (.object l)
  if !otherRec.atLeast (setDataSize data) then return .bool false
  pure (.bool !(← anyElement fuel l fun e => do pure !(← otherRec.contains call e)))

/-- Set.prototype.isSupersetOf (§24.2.4.12). -/
def isSupersetOf (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let (_, data) ← thisSet (.object l)
  if otherRec.size.all (setDataSize data < ·) then return .bool false
  pure (.bool !(← anyKey fuel call otherRec fun next => do
    pure !(setDataHas (← thisSet (.object l)).2 next)))

/-- Set.prototype.symmetricDifference (§24.2.4.15). -/
def symmetricDifference (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let keysIter ← getIteratorFromMethod call (.object otherRec.setObject) otherRec.keys
  let mut result := (← thisSet (.object l)).2
  for _ in [0:fuel] do
    let some next ← iteratorStepValue call keysIter | return ← newSet result
    let next := canonicalizeKeyedCollectionKey next
    let resultIndex := setDataIndex result next
    if setDataHas (← thisSet (.object l)).2 next then
      if let some i := resultIndex then result := result.set! i none
    else if resultIndex.isNone then result := result.push (some next)
  throw .outOfFuel

/-- Set.prototype.union (§24.2.4.16). -/
def union (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let otherRec ← getSetRecord call (arg args 0)
  let keysIter ← getIteratorFromMethod call (.object otherRec.setObject) otherRec.keys
  let mut result := (← thisSet (.object l)).2
  for _ in [0:fuel] do
    let some next ← iteratorStepValue call keysIter | return ← newSet result
    let next := canonicalizeKeyedCollectionKey next
    unless setDataHas result next do result := result.push (some next)
  throw .outOfFuel

/-- Set.prototype.entries and values (§24.2.4.6, §24.2.4.17) with CreateSetIterator (§24.2.6.1). -/
def iterator (kind : IterationKind) (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let (l, _) ← thisSet this
  Iterator.createIteratorFromClosure .setIterator (← intrinsics).setIteratorPrototype (.set l kind 0)

/-- Set.prototype.forEach (§24.2.4.7). -/
def forEach (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisSet this
  let callback := arg args 0
  unless ← isCallable callback do throwError .type "Callback is not callable"
  let _ ← anyElement fuel l fun e => do
    let _ ← call callback (arg args 1) [e, e, .object l]
    pure false
  pure .undefined

/-- Set.prototype.has (§24.2.4.8). -/
def has (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (_, data) ← thisSet this
  pure (.bool (setDataHas data (arg args 0)))

/-- get Set.prototype.size (§24.2.4.14). -/
def size (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let (_, data) ← thisSet this
  pure (.number (.ofNat (setDataSize data)))

def methods : List (String × Nat × BuiltinCall) :=
  [("has", 1, fun _ => has), ("add", 1, fun _ => add), ("delete", 1, fun _ => delete),
   ("clear", 0, fun _ => clear), ("entries", 0, fun _ => iterator .keyValue), ("forEach", 1, forEach),
   ("values", 0, fun _ => iterator .value),
   ("union", 1, union), ("intersection", 1, intersection), ("difference", 1, difference),
   ("symmetricDifference", 1, symmetricDifference), ("isSubsetOf", 1, isSubsetOf),
   ("isSupersetOf", 1, isSupersetOf), ("isDisjointFrom", 1, isDisjointFrom)]

def builtins : List Builtin :=
  [{ name := "Set", call := fun _ _ _ _ => throwError .type "Constructor Set requires 'new'",
     construct := some construct },
   { name := "get Set[@@species]", call := fun _ _ this _ => pure this },
   { name := "get Set.prototype.size", call := fun _ => size }] ++
  methods.map fun (name, _, f) => { name := "Set.prototype." ++ name, call := f }

/-- The Set constructor and prototype (§24.2.3, §24.2.4); `keys` and @@iterator are the `values`
function object. -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).setPrototype
  let ctor ← makeConstructor "Set" "Set" 0 proto
  Global.bindGlobal global "Set" (.object ctor)
  defineGetter ctor (.ofWellKnown .species) "[Symbol.species]" "get Set[@@species]"
  for (name, length, _) in methods do defineMethod proto name ("Set.prototype." ++ name) length
  defineGetter proto (ofString "size") "size" "get Set.prototype.size"
  let some (.data values ..) := (← getObj proto).props.lookup (.ofString "values")
    | unsupported "Set.prototype.values is not installed"
  defineBuiltinProperty proto "keys" values
  defineOwnBuiltin proto (.ofWellKnown .iterator) (.data values true false true)
  defineToStringTag proto "Set"

end JS.Builtins.Set
