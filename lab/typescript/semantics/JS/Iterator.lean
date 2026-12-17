import JS.Operations

/-!
# Operations on iterator objects

The iterator protocol (§7.4) and the abstract operations of the built-ins that consume
iterables (§7.3.35, §24.1.1.2). The interpreter's for-of statements, spread and destructuring
use the same operations.

An Iterator Record's [[Done]] field (§7.4.1) is tracked by the callers: it becomes true exactly
when `iteratorStepValue` returns `none` or throws.
-/

namespace JS

open JSString (ofString)

/-- GetIteratorDirect (§7.4.2). -/
def getIteratorDirect (call : CallFn) (obj : Loc) : M IteratorRecord := do
  pure { iterator := obj, nextMethod := ← getProp call obj (ofString "next") }

/-- GetIteratorFromMethod (§7.4.3). -/
def getIteratorFromMethod (call : CallFn) (obj method : Value) : M IteratorRecord := do
  let .object iterator ← callValue call method obj []
    | throwError .type "Result of the Symbol.iterator method is not an object"
  getIteratorDirect call iterator

/-- GetIterator (§7.4.4) of kind sync. -/
def getIterator (call : CallFn) (obj : Value) : M IteratorRecord := do
  let method ← getMethod call obj (.ofWellKnown .iterator)
  if method matches .undefined then throwError .type "Value is not iterable"
  getIteratorFromMethod call obj method

/-- IteratorStep (§7.4.9), with IteratorNext (§7.4.6) without a value and IteratorComplete
(§7.4.7): the result object, or `none` when the iterator is done. -/
def iteratorStep (call : CallFn) (r : IteratorRecord) : M (Option Loc) := do
  let .object result ← callValue call r.nextMethod (.object r.iterator) []
    | throwError .type "Iterator result is not an object"
  if toBoolean (← getProp call result (ofString "done")) then return none
  pure (some result)

/-- IteratorStepValue (§7.4.10), with IteratorValue (§7.4.8): the next value, or `none` when
the iterator is done. -/
def iteratorStepValue (call : CallFn) (r : IteratorRecord) : M (Option Value) := do
  match ← iteratorStep call r with
  | some result => some <$> getProp call result (ofString "value")
  | none => pure none

/-- IteratorClose (§7.4.11) with a completion that is not a throw completion. -/
def iteratorClose (call : CallFn) (r : IteratorRecord) : M Unit := do
  let ret ← getMethod call (.object r.iterator) (ofString "return")
  if ret matches .undefined then return
  let inner ← callValue call ret (.object r.iterator) []
  unless inner matches .object _ do throwError .type "Iterator result is not an object"

/-- IteratorClose (§7.4.11) with the throw completion of `v`: `return` is called, and its
result and exceptions are discarded. -/
def iteratorCloseThrow (call : CallFn) (r : IteratorRecord) (v : Value) : M α := do
  tryCatch
    (do
      let ret ← getMethod call (.object r.iterator) (ofString "return")
      unless ret matches .undefined do
        let _ ← callValue call ret (.object r.iterator) [])
    fun
      | .throw _ => pure ()
      | a => throw a
  throw (.throw v)

/-- IfAbruptCloseIterator (§7.4.12) around an operation: a throw completion closes the
iterator and propagates. Aborts that are not JavaScript completions propagate unchanged. -/
def closeIfAbrupt (call : CallFn) (r : IteratorRecord) (x : M α) : M α :=
  tryCatch x fun
    | .throw v => iteratorCloseThrow call r v
    | a => throw a

/-- Runs an operation of a destructuring or iteration that is not a step of the iterator: a
throw completion closes the iterator when its [[Done]] is false (§8.6.2, §13.15.5.2). -/
def closeUnlessDone (call : CallFn) (r : IteratorRecord) (done : Bool) (x : M α) : M α :=
  if done then x else closeIfAbrupt call r x

/-- The value an element of a destructuring pattern receives (IteratorBindingInitialization,
§8.6.3, and IteratorDestructuringAssignmentEvaluation, §13.15.5.5): `undefined` once the
iterator is done, else the next value with IteratorStepValue; and whether the iterator is done
afterwards. -/
def stepUnlessDone (call : CallFn) (r : IteratorRecord) (done : Bool) : M (Value × Bool) := do
  if done then return (.undefined, true)
  match ← iteratorStepValue call r with
  | some v => pure (v, false)
  | none => pure (.undefined, true)

/-- An elision of a destructuring pattern (IteratorDestructuringAssignmentEvaluation of
`Elision`, §13.15.5.5): IteratorStep unless the iterator is done, without reading the result's
`value`; whether the iterator is done afterwards. -/
def skipUnlessDone (call : CallFn) (r : IteratorRecord) (done : Bool) : M Bool := do
  if done then return true
  pure (← iteratorStep call r).isNone

/-- CreateIteratorResultObject (§7.4.14). -/
def createIteratorResultObject (value : Value) (done : Bool) : M Value := do
  let obj ← allocOrdinary
  let _ ← defineInProps obj (← getObj obj) (ofString "value") (.ofValue value)
  let _ ← defineInProps obj (← getObj obj) (ofString "done") (.ofValue (.bool done))
  pure (.object obj)

/-- IteratorToList (§7.4.16). Fuel bounds iterators that do not finish. -/
def iteratorToList : Nat → CallFn → IteratorRecord → M (List Value)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, call, r => do
    match ← iteratorStepValue call r with
    | some v => return v :: (← iteratorToList fuel call r)
    | none => pure []

/-- AddEntriesFromIterable (§24.1.1.2), with the adder as the operation it performs on a key
and a value. The fuel bounds the iterator's steps. -/
def addEntriesFromIterable (fuel : Nat) (call : CallFn) (iterable : Value) (adder : Value → Value → M Unit) :
    M Unit := do
  let r ← getIterator call iterable
  for _ in [0:fuel] do
    let some next ← iteratorStepValue call r | return
    let .object entry := next
      | iteratorCloseThrow call r (← newError .type "Iterator value is not an entry object")
    closeIfAbrupt call r do
      let k ← getProp call entry (ofString "0")
      let v ← getProp call entry (ofString "1")
      adder k v
  throw .outOfFuel

/-- How GroupBy coerces keys (§7.3.35): to property keys, or with CanonicalizeKeyedCollectionKey. -/
inductive KeyCoercion where
  | property | collection

/-- CanonicalizeKeyedCollectionKey (§24.5.1). -/
def canonicalizeKeyedCollectionKey : Value → Value
  | .number n => if n.isZero then .number .posZero else .number n
  | v => v

/-- GroupBy (§7.3.35) with AddValueToKeyedGroup (§7.3.34): the groups' keys and elements in
order of first occurrence. The fuel bounds the iterator's steps. -/
def groupBy (fuel : Nat) (call : CallFn) (items callback : Value) (coercion : KeyCoercion) :
    M (List (Value × List Value)) := do
  if items matches .undefined | .null then throwError .type "Cannot group undefined or null"
  unless ← isCallable callback do throwError .type "Callback is not callable"
  let r ← getIterator call items
  let mut groups : Array (Value × Array Value) := #[]
  for k in [0:fuel] do
    let some value ← iteratorStepValue call r | return groups.toList.map fun (k, es) => (k, es.toList)
    let key ← closeIfAbrupt call r do
      let key ← call callback .undefined [value, .number (.ofNat k)]
      match coercion with
      | .property => pure (← toPropertyKey call key).toValue
      | .collection => pure (canonicalizeKeyedCollectionKey key)
    match groups.findIdx? (fun g => Value.sameValue g.1 key) with
    | some i => groups := groups.modify i fun (k, es) => (k, es.push value)
    | none => groups := groups.push (key, #[value])
  throw .outOfFuel

end JS
