import JS.Builtins.Object

namespace JS.Builtins.Error

open JSString (ofString)

/-- The intrinsic prototype of the error constructor of the given name. -/
def intrinsicPrototype (name : String) : M Loc := do
  let i ← intrinsics
  pure <| match name with
    | "TypeError" => i.typeErrorPrototype
    | "RangeError" => i.rangeErrorPrototype
    | "ReferenceError" => i.referenceErrorPrototype
    | "SyntaxError" => i.syntaxErrorPrototype
    | "AggregateError" => i.aggregateErrorPrototype
    | _ => i.errorPrototype

/-- Error (§20.5.1.1), NativeError (§20.5.6.1.1), and InstallErrorCause (§20.5.8.1), creating
the error with the given prototype: that of NewTarget (OrdinaryCreateFromConstructor), which is
the intrinsic one when called. -/
def create (proto : Loc) (call : CallFn) (args : List Value) : M Value := do
  let o ← allocObj { kind := .error, proto := some proto, unmodelled := [ofString "stack"] }
  unless arg args 0 == .undefined do
    defineBuiltinProperty o "message" (.string (← toJSString call (arg args 0)))
  if let .object options := arg args 1 then
    if ← hasProperty options (ofString "cause") then
      defineBuiltinProperty o "cause" (← getProp call options (ofString "cause"))
  pure (.object o)

/-- Error.prototype.toString (§20.5.3.4). -/
def toString (call : CallFn) (this : Value) (_ : List Value) : M Value := do
  let .object o := this | throwError .type "Error.prototype.toString requires an object"
  let name ← getProp call o (ofString "name")
  let name ← if name == .undefined then pure (ofString "Error") else toJSString call name
  let message ← getProp call o (ofString "message")
  let message ← if message == .undefined then pure (ofString "") else toJSString call message
  pure (.string (if name.length == 0 then message else if message.length == 0 then name
    else name ++ ofString ": " ++ message))

/-- The constructor of the given name, called (with the intrinsic prototype) or constructed. -/
def constructor (name : String) : Builtin where
  name := name
  call := fun _ call _ args => do create (← intrinsicPrototype name) call args
  construct := some fun _ call args newTarget => do
    create (← getPrototypeFromConstructor call newTarget (← intrinsicPrototype name)) call args

def names : List String := ["Error", "TypeError", "RangeError", "ReferenceError", "SyntaxError"]

/-- Defines the `errors` property of an AggregateError (§20.5.7.1, step 6). -/
def defineErrors (o : Loc) (errors : List Value) : M Unit := do
  let errorsArray ← allocArray errors
  defineBuiltinProperty o "errors" (.object errorsArray)

/-- AggregateError (§20.5.7.1), creating the error with the given prototype. -/
def createAggregate (fuel : Nat) (proto : Loc) (call : CallFn) (args : List Value) : M Value := do
  let .object o ← create proto call (args.drop 1) | unsupported "an error that is not an object"
  let errorsList ← iteratorToList fuel call (← getIterator call (arg args 0))
  defineErrors o errorsList
  pure (.object o)

/-- A newly created AggregateError object with the errors (Promise.any, §27.2.4.3.1 and
§27.2.4.3.2). -/
def newAggregateError (errors : List Value) : M Value := do
  let proto := (← intrinsics).aggregateErrorPrototype
  let o ← allocObj { kind := .error, proto := some proto, unmodelled := [ofString "stack"] }
  defineErrors o errors
  pure (.object o)

def builtins : List Builtin :=
  names.map constructor ++
  [{ name := "AggregateError",
     call := fun fuel call _ args => do createAggregate fuel (← intrinsicPrototype "AggregateError") call args,
     construct := some fun fuel call args newTarget => do
       createAggregate fuel (← getPrototypeFromConstructor call newTarget (← intrinsicPrototype "AggregateError")) call args }] ++
  [{ name := "Error.prototype.toString", call := fun _ => toString }]

/-- Installs Error and the NativeError constructors (§20.5). -/
def install (global : EnvLoc) : M Unit := do
  let i ← intrinsics
  let errorCtor ← makeConstructor "Error" "Error" 1 i.errorPrototype
  Object.declareGlobal global "Error" (.object errorCtor)
  for (name, proto) in [("TypeError", i.typeErrorPrototype),
      ("RangeError", i.rangeErrorPrototype), ("ReferenceError", i.referenceErrorPrototype),
      ("SyntaxError", i.syntaxErrorPrototype)] do
    let ctor ← makeConstructor name name 1 proto
    modifyObj ctor fun o => { o with proto := some errorCtor }
    Object.declareGlobal global name (.object ctor)
  let aggregate ← makeConstructor "AggregateError" "AggregateError" 2 i.aggregateErrorPrototype
  modifyObj aggregate fun o => { o with proto := some errorCtor }
  Object.declareGlobal global "AggregateError" (.object aggregate)
  defineMethod i.errorPrototype "toString" "Error.prototype.toString" 0

end JS.Builtins.Error
