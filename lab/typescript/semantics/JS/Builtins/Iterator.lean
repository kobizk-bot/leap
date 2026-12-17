import JS.Builtins.RegExpExec

/-!
# Built-in iterators

%Iterator.prototype% (§27.1.4) and the iterators the built-ins create with
CreateIteratorFromClosure (§27.5.3.8): array, string, Map, Set and RegExp String iterators. Their abstract
closures are not ECMAScript code, so a suspended closure is represented by the variables it
captures (`IteratorClosure`), and resuming it runs to the next GeneratorYield.
-/

namespace JS.Builtins.Iterator

open JSString (ofString)
open JS.Builtins.Object (lengthOfArrayLike)

/-- CreateIteratorFromClosure (§27.5.3.8) for a built-in iterator: a generator object with the
brand, the prototype and the closure, suspended at its start. -/
def createIteratorFromClosure (brand : GeneratorBrand) (proto : Loc) (closure : IteratorClosure) :
    M Value := do
  pure (.object (← allocObj { kind := .generator brand (.suspended closure), proto := some proto }))

/-- The number of code units of the code point at a position (CodePointAt, §11.1.4). -/
def codeUnitCount (s : JSString) (position : Nat) : Nat :=
  let c := (s.codeUnitAt? position).getD 0
  let lead := 0xD800 ≤ c && c ≤ 0xDBFF
  let trail := match s.codeUnitAt? (position + 1) with
    | some d => 0xDC00 ≤ d && d ≤ 0xDFFF
    | none => false
  if lead && trail then 2 else 1

/-- Runs a suspended closure to its next GeneratorYield: the yielded value and the closure's
state when it is suspended again, or `none` when the closure returns. The closures are those of
CreateArrayIterator (§23.1.5.1), String.prototype[@@iterator] (§22.1.3.36), CreateMapIterator
(§24.1.5.1), CreateSetIterator (§24.2.6.1) and CreateRegExpStringIterator (§22.2.9.1); the
collections' entry lists are re-read at each resumption, as the closures re-read their
lengths. -/
def resumeClosure (call : CallFn) : IteratorClosure → M (Option (Value × IteratorClosure))
  | .array array kind index => do
    let len ← lengthOfArrayLike call array
    if index ≥ len then return none
    let indexNumber : Value := .number (.ofNat index)
    let result ← match kind with
      | .key => pure indexNumber
      | .value => getProp call array (.ofNat index)
      | .keyValue => do
        let elementValue ← getProp call array (.ofNat index)
        pure (.object (← allocArray [indexNumber, elementValue]))
    pure (some (result, .array array kind (index + 1)))
  | .string s position => do
    if position ≥ s.length then return none
    let nextIndex := position + codeUnitCount s position
    pure (some (.string (s.substring position nextIndex), .string s nextIndex))
  | .map map kind index => do
    let .map entries := (← getObj map).kind | unsupported "a Map iterator over a non-Map"
    for i in [index:entries.size] do
      if let some (some (k, v)) := entries[i]? then
        let result ← match kind with
          | .key => pure k
          | .value => pure v
          | .keyValue => do pure (.object (← allocArray [k, v]))
        return some (result, .map map kind (i + 1))
    pure none
  | .set set kind index => do
    let .set entries := (← getObj set).kind | unsupported "a Set iterator over a non-Set"
    for i in [index:entries.size] do
      if let some (some e) := entries[i]? then
        let result ← match kind with
          | .keyValue => do pure (.object (← allocArray [e, e]))
          | _ => pure e
        return some (result, .set set kind (i + 1))
    pure none
  | .regExpString r s global fullUnicode => do
    match ← RegExp.regExpExec call r s with
    | .object m =>
      if !global then return some (.object m, .returning)
      let matchStr ← toJSString call (← getProp call m (.ofNat 0))
      if matchStr.length = 0 then
        let thisIndex ← Object.toLength call (← getProp call r RegExp.lastIndexKey)
        Object.set call r RegExp.lastIndexKey
          (RegExp.num (RegExp.advanceStringIndex s thisIndex fullUnicode))
      pure (some (.object m, .regExpString r s global fullUnicode))
    | _ => pure none
  | .returning => pure none

def setGeneratorState (l : Loc) (brand : GeneratorBrand) (state : GeneratorState) : M Unit :=
  modifyObj l fun o => { o with kind := .generator brand state }

/-- GeneratorResume (§27.5.3.3) with GeneratorValidate (§27.5.3.2) and, when the closure
returns or throws, the completion steps of GeneratorStart (§27.5.3.1). -/
def generatorResume (call : CallFn) (this : Value) (brand : GeneratorBrand) : M Value := do
  let .object l := this | throwError .type "next method called on incompatible receiver"
  let .generator b state := (← getObj l).kind
    | throwError .type "next method called on incompatible receiver"
  unless b = brand do throwError .type "next method called on incompatible receiver"
  match state with
  | .executing => throwError .type "Generator is already running"
  | .completed => createIteratorResultObject .undefined true
  | .suspended closure =>
    setGeneratorState l brand .executing
    let result ← tryCatch (resumeClosure call closure) fun
      | .throw v => do
        setGeneratorState l brand .completed
        throw (.throw v)
      | a => throw a
    match result with
    | some (value, next) =>
      setGeneratorState l brand (.suspended next)
      createIteratorResultObject value false
    | none =>
      setGeneratorState l brand .completed
      createIteratorResultObject .undefined true

/-- %Iterator.prototype% [ @@iterator ] (§27.1.4.13). -/
def iteratorSelf (_ : CallFn) (this : Value) (_ : List Value) : M Value := pure this

/-- SetterThatIgnoresPrototypeProperties (§7.3.36). -/
def setterThatIgnoresPrototypeProperties (call : CallFn) (this : Value) (home : Loc)
    (p : PropertyKey) (v : Value) : M Unit := do
  let .object o := this | throwError .type "Setter called on a non-object"
  if o == home then throwError .type "Cannot assign to read only property"
  if (← getOwnProperty? o p).isNone then createDataPropertyOrThrow call o p v
  else Object.set call o p v

def builtins : List Builtin := [
  { name := "%Iterator.prototype%[@@iterator]", call := fun _ => iteratorSelf },
  { name := "get %Iterator.prototype%[@@toStringTag]",
    call := fun _ _ _ _ => pure (.string (ofString "Iterator")) },
  { name := "set %Iterator.prototype%[@@toStringTag]", call := fun _ call this args => do
      setterThatIgnoresPrototypeProperties call this (← intrinsics).iteratorPrototype
        (.ofWellKnown .toStringTag) (arg args 0)
      pure .undefined },
  { name := "%ArrayIteratorPrototype%.next",
    call := fun _ call this _ => generatorResume call this .arrayIterator },
  { name := "%StringIteratorPrototype%.next",
    call := fun _ call this _ => generatorResume call this .stringIterator },
  { name := "%MapIteratorPrototype%.next",
    call := fun _ call this _ => generatorResume call this .mapIterator },
  { name := "%SetIteratorPrototype%.next",
    call := fun _ call this _ => generatorResume call this .setIterator },
  { name := "%RegExpStringIteratorPrototype%.next",
    call := fun _ call this _ => generatorResume call this .regExpStringIterator }]

/-- Installs %Iterator.prototype% (§27.1.4) and the next methods and @@toStringTag properties of
the built-in iterator prototypes (§23.1.5.2, §22.1.5.1, §24.1.5.2, §24.2.6.2, §22.2.9.2). -/
def install (_ : EnvLoc) : M Unit := do
  let i ← intrinsics
  defineOwnBuiltin i.iteratorPrototype (.ofWellKnown .iterator)
    (.data (← makeSymbolMethod "%Iterator.prototype%[@@iterator]" .iterator 0) true false true)
  let getter ← makeBuiltinFunction "get %Iterator.prototype%[@@toStringTag]" "get [Symbol.toStringTag]" 0
  let setter ← makeBuiltinFunction "set %Iterator.prototype%[@@toStringTag]" "set [Symbol.toStringTag]" 1
  defineOwnBuiltin i.iteratorPrototype (.ofWellKnown .toStringTag)
    (.accessor (.object getter) (.object setter) false true)
  for (proto, owner, tag) in [(i.arrayIteratorPrototype, "%ArrayIteratorPrototype%", "Array Iterator"),
      (i.stringIteratorPrototype, "%StringIteratorPrototype%", "String Iterator"),
      (i.mapIteratorPrototype, "%MapIteratorPrototype%", "Map Iterator"),
      (i.setIteratorPrototype, "%SetIteratorPrototype%", "Set Iterator"),
      (i.regExpStringIteratorPrototype, "%RegExpStringIteratorPrototype%", "RegExp String Iterator")] do
    defineMethod proto "next" (owner ++ ".next") 0
    defineToStringTag proto tag

end JS.Builtins.Iterator
