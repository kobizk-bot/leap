import JS.Builtins.Iterator
import JS.Builtins.Global

namespace JS.Builtins.Map

open JSString (ofString)

abbrev Entries := Array (Option (Value × Value))

/-- RequireInternalSlot(M, [[MapData]]) (§7.3.1): the Map and its entries. -/
def thisMap (this : Value) : M (Loc × Entries) := do
  let .object l := this | throwError .type "Map method called on incompatible receiver"
  let .map entries := (← getObj l).kind | throwError .type "Map method called on incompatible receiver"
  pure (l, entries)

def setEntries (l : Loc) (entries : Entries) : M Unit :=
  modifyObj l fun o => { o with kind := .map entries }

/-- The index of the entry with the key under SameValue, after CanonicalizeKeyedCollectionKey
(§24.5.1). -/
def findEntry (entries : Entries) (key : Value) : Option Nat :=
  let key := canonicalizeKeyedCollectionKey key
  entries.findIdx? fun | some (k, _) => Value.sameValue k key | none => false

/-- Map (§24.1.1.1) as a constructor, with AddEntriesFromIterable (§24.1.1.2). -/
def construct (fuel : Nat) (call : CallFn) (args : List Value) (newTarget : Loc) : M Value := do
  let proto ← getPrototypeFromConstructor call newTarget (← intrinsics).mapPrototype
  let map ← allocObj { kind := .map #[], proto := some proto }
  let iterable := arg args 0
  if iterable matches .undefined | .null then return .object map
  let adder ← getProp call map (ofString "set")
  unless ← isCallable adder do throwError .type "Map.prototype.set is not a function"
  addEntriesFromIterable fuel call iterable fun k v => do
    let _ ← call adder (.object map) [k, v]
  pure (.object map)

/-- Map.groupBy (§24.1.2.1). -/
def groupBy (fuel : Nat) (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let groups ← JS.groupBy fuel call (arg args 0) (arg args 1) .collection
  let mut entries : Entries := #[]
  for (key, elements) in groups do
    entries := entries.push (some (key, .object (← allocArray elements)))
  pure (.object (← allocObj { kind := .map entries, proto := some (← intrinsics).mapPrototype }))

/-- Map.prototype.clear (§24.1.3.1). -/
def clear (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let (l, entries) ← thisMap this
  setEntries l (entries.map fun _ => none)
  pure .undefined

/-- Map.prototype.delete (§24.1.3.3). -/
def delete (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, entries) ← thisMap this
  let some i := findEntry entries (arg args 0) | return .bool false
  setEntries l (entries.set! i none)
  pure (.bool true)

/-- Map.prototype.entries, keys and values (§24.1.3.4, §24.1.3.8, §24.1.3.11) with
CreateMapIterator (§24.1.5.1). -/
def iterator (kind : IterationKind) (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let (l, _) ← thisMap this
  Iterator.createIteratorFromClosure .mapIterator (← intrinsics).mapIteratorPrototype (.map l kind 0)

/-- Map.prototype.forEach (§24.1.3.5): the entries are re-read after each callback, which may
add entries. -/
def forEach (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, _) ← thisMap this
  let callback := arg args 0
  unless ← isCallable callback do throwError .type "Callback is not callable"
  let mut index := 0
  for _ in [0:fuel] do
    let (_, entries) ← thisMap (.object l)
    if index ≥ entries.size then return .undefined
    let e := entries[index]!
    index := index + 1
    if let some (k, v) := e then
      let _ ← call callback (arg args 1) [v, k, .object l]
  throw .outOfFuel

/-- Map.prototype.get (§24.1.3.6). -/
def getEntry (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (_, entries) ← thisMap this
  match (findEntry entries (arg args 0)).bind (entries[·]?) with
  | some (some (_, v)) => pure v
  | _ => pure .undefined

/-- Map.prototype.has (§24.1.3.7). -/
def has (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (_, entries) ← thisMap this
  pure (.bool (findEntry entries (arg args 0)).isSome)

/-- Map.prototype.set (§24.1.3.9). -/
def setEntry (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let (l, entries) ← thisMap this
  let key := canonicalizeKeyedCollectionKey (arg args 0)
  match findEntry entries key with
  | some i => setEntries l (entries.set! i (some (key, arg args 1)))
  | none => setEntries l (entries.push (some (key, arg args 1)))
  pure this

/-- get Map.prototype.size (§24.1.3.10). -/
def size (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let (_, entries) ← thisMap this
  pure (.number (.ofNat (entries.filter Option.isSome).size))

def methods : List (String × Nat × BuiltinCall) :=
  [("get", 1, fun _ => getEntry), ("set", 2, fun _ => setEntry), ("has", 1, fun _ => has),
   ("delete", 1, fun _ => delete), ("clear", 0, fun _ => clear), ("entries", 0, fun _ => iterator .keyValue),
   ("forEach", 1, forEach), ("keys", 0, fun _ => iterator .key), ("values", 0, fun _ => iterator .value)]

def builtins : List Builtin :=
  [{ name := "Map", call := fun _ _ _ _ => throwError .type "Constructor Map requires 'new'",
     construct := some construct },
   { name := "Map.groupBy", call := groupBy },
   { name := "get Map[@@species]", call := fun _ _ this _ => pure this },
   { name := "get Map.prototype.size", call := fun _ => size }] ++
  methods.map fun (name, _, f) => { name := "Map.prototype." ++ name, call := f }

/-- The Map constructor and prototype (§24.1.2, §24.1.3). -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).mapPrototype
  let ctor ← makeConstructor "Map" "Map" 0 proto
  Global.bindGlobal global "Map" (.object ctor)
  defineMethod ctor "groupBy" "Map.groupBy" 2
  defineGetter ctor (.ofWellKnown .species) "[Symbol.species]" "get Map[@@species]"
  for (name, length, _) in methods do defineMethod proto name ("Map.prototype." ++ name) length
  defineGetter proto (ofString "size") "size" "get Map.prototype.size"
  let some (.data entries ..) := (← getObj proto).props.lookup (.ofString "entries")
    | unsupported "Map.prototype.entries is not installed"
  defineOwnBuiltin proto (.ofWellKnown .iterator) (.data entries true false true)
  defineToStringTag proto "Map"

end JS.Builtins.Map
