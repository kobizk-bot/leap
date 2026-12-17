import JS.Builtins.Object

namespace JS.Builtins.Function

open JSString (ofString)
open JS.Builtins.Object (toObject lengthOfArrayLike)

/-- Function.prototype (§20.2.3) is callable and returns undefined. -/
def prototype (_ : CallFn) (_ : Value) (_ : List Value) : M Value := pure .undefined

/-- Function.prototype.call (§20.2.3.3). -/
def call (invoke : CallFn) (this : Value) (args : List Value) : M Value := do
  callValue invoke this (arg args 0) (args.drop 1)

/-- Function.prototype.apply (§20.2.3.1), using CreateListFromArrayLike (§7.3.19). -/
def apply (invoke : CallFn) (this : Value) (args : List Value) : M Value := do
  unless ← isCallable this do throwError .type "Value is not a function"
  let list := arg args 1
  if list == .undefined || list == .null then return ← invoke this (arg args 0) []
  let .object o := list | throwError .type "CreateListFromArrayLike called on non-object"
  let len ← lengthOfArrayLike invoke o
  let mut values := []
  for i in [0:len] do values := values ++ [← getProp invoke o (.ofNat i)]
  invoke this (arg args 0) values

/-- Function.prototype.bind (§20.2.3.2) requires bound function internal slots. -/
def bind (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  unless ← isCallable this do throwError .type "Value is not a function"
  unsupported "bound function internal slots"

/-- Function.prototype.toString (§20.2.3.5) requires retained source text or a native source representation. -/
def toString (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  unless ← isCallable this do throwError .type "Function.prototype.toString requires a function"
  unsupported "function source text representation"

/-- Function (§20.2.1.1) requires parsing dynamically supplied source text. -/
def constructor (_ : CallFn) (_ : Value) (_ : List Value) : M Value :=
  unsupported "dynamic Function source text"

/-- Function.prototype[@@hasInstance] (§20.2.3.6). -/
def hasInstance (call : CallFn) (this : Value) (args : List Value) : M Value := do
  pure (.bool (← ordinaryHasInstance call this (arg args 0)))

def builtins : List Builtin :=
  [{ name := "Function", call := fun _ => constructor,
     construct := some fun _ call args _ => constructor call .undefined args },{ name := "Function.prototype", call := fun _ => prototype },
   { name := "Function.prototype.call", call := fun _ => call },
   { name := "Function.prototype.apply", call := fun _ => apply },
   { name := "Function.prototype.bind", call := fun _ => bind },
   { name := "Function.prototype.toString", call := fun _ => toString },
   { name := "Function.prototype[@@hasInstance]", call := fun _ => hasInstance }]

/-- Installs Function.prototype methods (§20.2.3). -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).functionPrototype
  let ctor ← makeConstructor "Function" "Function" 1 proto
  Object.declareGlobal global "Function" (.object ctor)
  defineBuiltinProperty proto "length" (.number (.ofNat 0))
  defineBuiltinProperty proto "name" (.string (ofString ""))
  for key in ["length", "name"] do
    let _ ← defineInProps proto (← getObj proto) (ofString key) { writable := some false }
  defineMethod proto "call" "Function.prototype.call" 1
  defineMethod proto "apply" "Function.prototype.apply" 2
  defineMethod proto "bind" "Function.prototype.bind" 1
  defineMethod proto "toString" "Function.prototype.toString" 0
  defineOwnBuiltin proto (.ofWellKnown .hasInstance)
    (.data (← makeSymbolMethod "Function.prototype[@@hasInstance]" .hasInstance 1) false false false)

end JS.Builtins.Function
