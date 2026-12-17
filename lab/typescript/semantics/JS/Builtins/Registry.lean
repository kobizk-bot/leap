import JS.Iterator

/-!
# Built-in functions

A built-in function object (§10.3) is an object of kind `builtin name`; its behavior is the
`Builtin` of that name in `builtins`. A built-in receives the fuel of its call, which bounds its
loops that call ECMAScript code an unbounded number of times, such as the steps of an iterator;
the call operation, for callbacks and conversions; the `this` value and the arguments.
-/

namespace JS

/-- [[Call]] of a built-in: the fuel, the call operation, the `this` value and the arguments. -/
abbrev BuiltinCall := Nat → CallFn → Value → List Value → M Value

structure Builtin where
  name : String
  /-- [[Call]] -/
  call : BuiltinCall
  /-- [[Construct]], for built-in constructors: the fuel, the call operation, the arguments and
  the new.target (§10.3.2), which is the constructor itself for `new C(…)` and the derived class
  for `super(…)`. -/
  construct : Option (Nat → CallFn → List Value → Loc → M Value) := none

/-- The argument at an index, `undefined` when absent. -/
def arg (args : List Value) (i : Nat) : Value := args.getD i .undefined

end JS

namespace JS

open JSString (ofString)

/-- CreateBuiltinFunction (§10.3.4): a function object for the built-in of the given name, with
`length` and `name` properties. -/
def makeBuiltinFunction (builtin : String) (name : String) (length : Nat) : M Loc := do
  let lengthProp : Property := .data (.number (.ofNat length)) (writable := false) (enumerable := false)
  let nameProp : Property := .data (.string (ofString name)) (writable := false) (enumerable := false)
  let props : List (PropertyKey × Property) := [(.string lengthKey, lengthProp), (.string (ofString "name"), nameProp)]
  allocObj { kind := .builtin builtin, proto := some (← intrinsics).functionPrototype, props }

/-- Defines a non-enumerable, writable, configurable property, as the properties of the
standard built-in objects are (§18). -/
def defineBuiltinProperty (target : Loc) (key : String) (v : Value) : M Unit := do
  let p : Property := .data v (enumerable := false)
  modifyObj target fun o => { o with props := o.props ++ [(.string (ofString key), p)] }

/-- Defines a method on a built-in object: `target[key]` is the built-in of the given name. -/
def defineMethod (target : Loc) (key : String) (builtin : String) (length : Nat) : M Unit := do
  defineBuiltinProperty target key (.object (← makeBuiltinFunction builtin key length))

/-- Defines a constant property: not writable, enumerable or configurable (like `Math.PI`). -/
def defineConstant (target : Loc) (key : String) (v : Value) : M Unit := do
  let p : Property := .data v false false false
  modifyObj target fun o => { o with props := o.props ++ [(.string (ofString key), p)] }

/-- Defines an own property of a built-in object with the given attributes. -/
def defineOwnBuiltin (target : Loc) (key : PropertyKey) (p : Property) : M Unit := do
  modifyObj target fun o => { o with props := o.props ++ [(key, p)] }

/-- A built-in function for a method keyed by a well-known symbol, named `[Symbol.name]`
(§10.2.9). -/
def makeSymbolMethod (builtin : String) (sym : WellKnownSymbol) (length : Nat) : M Value := do
  pure (.object (← makeBuiltinFunction builtin s!"[Symbol.{sym.name}]" length))

/-- Defines an accessor property without a setter, non-enumerable and configurable, whose
getter is the built-in of the given name; the getter's `name` is `get ` and `name` (§10.2.9). -/
def defineGetter (target : Loc) (key : PropertyKey) (name : String) (builtin : String) : M Unit := do
  let getter ← makeBuiltinFunction builtin ("get " ++ name) 0
  defineOwnBuiltin target key (.accessor (.object getter) .undefined false true)

/-- Defines the @@toStringTag property of a built-in prototype or namespace object: not
writable or enumerable, configurable (as in §21.3.1.1, §24.1.3.13). -/
def defineToStringTag (target : Loc) (tag : String) : M Unit :=
  defineOwnBuiltin target (.ofWellKnown .toStringTag) (.data (.string (ofString tag)) false false true)

end JS

namespace JS

open JSString (ofString)

/-- A built-in constructor: a built-in function object with a `prototype` property that is not
writable, enumerable or configurable, and the prototype's `constructor` property pointing back
(§10.3.4, §20, §23). -/
def makeConstructor (builtin : String) (name : String) (length : Nat) (prototype : Loc) : M Loc := do
  let f ← makeBuiltinFunction builtin name length
  defineConstant f "prototype" (.object prototype)
  defineBuiltinProperty prototype "constructor" (.object f)
  pure f

end JS
