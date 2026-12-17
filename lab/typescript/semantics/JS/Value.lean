import JS.Syntax
import JS.RegExp.Pattern

/-!
# Values and the machine state

ECMAScript language values (§6.1), objects with their properties (§6.1.7, §10), environment
records (§9.1) and the state an evaluation runs in.

Objects and environment records live in two stores indexed by natural numbers, so that object
identity, aliasing and closures over mutable variables are faithful.
-/

namespace JS

/-- The address of an object in the object store. -/
abbrev Loc := Nat

/-- The address of an environment record. -/
abbrev EnvLoc := Nat

/-- The identity of a Symbol value (§6.1.5): its index in the state's symbol table. -/
abbrev SymbolId := Nat

/-- ECMAScript language values (§6.1). BigInts are not in the subset. -/
inductive Value where
  | undefined
  | null
  | bool (b : Bool)
  | number (n : Number)
  | string (s : JSString)
  | symbol (s : SymbolId)
  | object (l : Loc)
  deriving DecidableEq, Repr, Inhabited

/-- The well-known symbols (§6.1.5.1), in the order of their identities in the symbol table. -/
inductive WellKnownSymbol where
  | asyncIterator | hasInstance | isConcatSpreadable | iterator | «match» | matchAll | replace
  | search | species | split | toPrimitive | toStringTag | unscopables
  deriving DecidableEq, Repr

namespace WellKnownSymbol

def all : List WellKnownSymbol :=
  [asyncIterator, hasInstance, isConcatSpreadable, iterator, .match, matchAll, replace, search,
   species, split, toPrimitive, toStringTag, unscopables]

/-- The symbol's identity: its position in `all`. -/
def id (s : WellKnownSymbol) : SymbolId := (all.idxOf? s).getD 0

/-- The name of the `Symbol` property holding the symbol (§20.4.2). -/
def name : WellKnownSymbol → String
  | asyncIterator => "asyncIterator" | hasInstance => "hasInstance"
  | isConcatSpreadable => "isConcatSpreadable" | iterator => "iterator" | .match => "match"
  | matchAll => "matchAll" | replace => "replace" | search => "search" | species => "species"
  | split => "split" | toPrimitive => "toPrimitive" | toStringTag => "toStringTag"
  | unscopables => "unscopables"

end WellKnownSymbol

/-- A property key (§6.1.7): a String or a Symbol. -/
inductive PropertyKey where
  | string (s : JSString)
  | symbol (s : SymbolId)
  deriving DecidableEq, Repr, Inhabited

instance : Coe JSString PropertyKey := ⟨.string⟩

namespace PropertyKey

def ofNat (n : Nat) : PropertyKey := .string (JSString.ofNat n)

def ofString (s : String) : PropertyKey := .string (JSString.ofString s)

def ofWellKnown (s : WellKnownSymbol) : PropertyKey := .symbol s.id

/-- The array index a key denotes (§6.1.7). -/
def isArrayIndex? : PropertyKey → Option Nat
  | .string s => s.isArrayIndex?
  | .symbol _ => none

/-- The key as a language value. -/
def toValue : PropertyKey → Value
  | .string s => .string s
  | .symbol s => .symbol s

/-- A description of the key for messages. -/
def describe : PropertyKey → String
  | .string s => s.toString
  | .symbol _ => "a symbol"

end PropertyKey

/-- A property (§6.1.7.1): a data property with its value and [[Writable]], or an accessor
property with its [[Get]] and [[Set]], each a function object or `undefined`; both with
[[Enumerable]] and [[Configurable]]. -/
inductive Property where
  | data (value : Value) (writable : Bool := true) (enumerable : Bool := true)
      (configurable : Bool := true)
  | accessor (get set : Value) (enumerable : Bool) (configurable : Bool)
  deriving DecidableEq, Repr, Inhabited

def Property.enumerable : Property → Bool
  | .data _ _ e _ | .accessor _ _ e _ => e

def Property.configurable : Property → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

/-- [[ConstructorKind]] of a constructor (§10.2): whether it creates its `this` value (`base`)
or receives it from `super(…)` (`derived`). -/
inductive ConstructorKind where
  | base | derived
  deriving DecidableEq, Repr, Inhabited

/-- A ClassFieldDefinition Record (§6.2.11): a field's name and its initializer, a function
object (§15.7.10). -/
structure ClassField where
  name : PropertyKey
  initializer : Option Loc

/-- What kind of ECMAScript function object (§10.2) a closure is, with the internal slots that
depend on it:

- `arrow`: an arrow function: [[ThisMode]] lexical, no [[Construct]].
- `normal`: a function declaration or expression: [[Construct]] with [[ConstructorKind]] base.
- `method`: a method, getter, setter or class field initializer: no [[Construct]].
- `classConstructor kind fields`: a class constructor ([[IsClassConstructor]] true) with its
  [[ConstructorKind]] and [[Fields]].
- `generator`: a generator function or method, whose body is a GeneratorBody (§15.5): no
  [[Construct]].
- `async`: an async function or method, whose body is an AsyncFunctionBody (§15.8): no
  [[Construct]].
- `asyncArrow`: an async arrow function (§15.9): [[ThisMode]] lexical, no [[Construct]]. -/
inductive ClosureKind where
  | arrow
  | normal
  | method
  | classConstructor (kind : ConstructorKind) (fields : List ClassField)
  | generator
  | async
  | asyncArrow

/-- [[ECMAScriptCode]] and [[FormalParameters]] of a function object: a function, the
initializer of a class field with its [[ClassFieldInitializerName]] (§15.7.10), or the default
constructor of a class (the abstract closure of §15.7.14, step 14.a). -/
inductive Code where
  | function (f : Function)
  | fieldInitializer (init : Expr) (name : PropertyKey)
  | defaultConstructor

/-- An ECMAScript function object's code, [[Environment]], kind and [[HomeObject]] (§10.2). -/
structure Closure where
  code : Code
  env : EnvLoc
  kind : ClosureKind
  homeObject : Option Loc

/-- The kind of a built-in collection iterator: what each step yields (the spec's key, value
and key+value). -/
inductive IterationKind where
  | key | value | keyValue
  deriving DecidableEq

/-- The [[GeneratorBrand]] of the built-in iterators (§23.1.5, §22.1.5, §24.1.5, §24.2.6,
§22.2.9). -/
inductive GeneratorBrand where
  | arrayIterator | stringIterator | mapIterator | setIterator | regExpStringIterator
  deriving DecidableEq

/-- The variables the abstract closure of a built-in iterator captures, at the point where it is
suspended: CreateArrayIterator (§23.1.5.1), String.prototype[@@iterator] (§22.1.3.36),
CreateMapIterator (§24.1.5.1) and CreateSetIterator (§24.2.6.1), with the index of the next
element to visit, and CreateRegExpStringIterator (§22.2.9.1) with its regular expression, string
and flags. `returning` is a closure suspended at its last GeneratorYield, which returns when
resumed. -/
inductive IteratorClosure where
  | array (array : Loc) (kind : IterationKind) (index : Nat)
  | string (s : JSString) (position : Nat)
  | map (map : Loc) (kind : IterationKind) (index : Nat)
  | set (set : Loc) (kind : IterationKind) (index : Nat)
  | regExpString (r : Loc) (s : JSString) (global fullUnicode : Bool)
  | returning

/-- [[GeneratorState]] (§27.5.2) of a built-in iterator, with its suspended closure; the
suspended-start and suspended-yield states are not distinguished, as no operation on built-in
iterators observes the difference. -/
inductive GeneratorState where
  | suspended (closure : IteratorClosure)
  | executing
  | completed

/-- Completion records of statements (§6.2.4) other than throw completions, which are aborts.
The values of normal completions are not observable in modules and are not kept. -/
inductive Completion where
  | normal
  | ret (v : Value)
  | brk (label : Option String)
  | cont (label : Option String)
  deriving Inhabited

/-- A Reference Record (§6.2.5), or the value of an expression that is not a reference: a name,
or a property of a base value with a key, converted to a property key when the reference is
used, and [[ThisValue]] (the base itself, except for `super` references). -/
inductive Ref where
  | binding (x : String)
  | prop (base : Value) (key : Value) (thisValue : Value)
  | value (v : Value)

/-- The `this` value of a call through the reference (EvaluateCall, §13.3.6.2, step 1). -/
def Ref.thisValue : Ref → Value
  | .prop _ _ t => t
  | _ => .undefined

/-- An Iterator Record (§7.4.1) without its [[Done]] field. -/
structure IteratorRecord where
  iterator : Loc
  nextMethod : Value

/-! ## Suspended evaluations

A generator, an async function and a module with top-level `await` suspend their evaluation at
`yield` and `await` and resume it later (§27.5.3.3, §27.7.5.3). The interpreter's evaluation of
expressions and statements is a recursive function, whose own call stack cannot be stored, so
the evaluation of such a body is the small-step machine of `JS.Interp` (`runMachine`): its
state is what it does next (`Ctrl`) and a continuation, the list of the evaluation contexts
around it (`Frame`), innermost first. A suspended evaluation is its continuation, which is data
in the object store. -/

/-- The value of an argument list or array literal that a frame is evaluating: the elements of
an array literal (ArrayAccumulation, §13.2.4.1), or the arguments of a call of the function
with the `this` value (EvaluateCall, §13.3.6.2) or of a `new` expression (EvaluateNew,
§13.3.5.1.1). -/
inductive ElemsTarget where
  | array
  | call (f : Value) (thisValue : Value)
  | new (f : Value)

/-- A completion of a `try` statement to be restored after its `finally` block (§14.15.3): a
completion, or a throw completion with its value. -/
abbrev Pending := Except Value Completion

/-- An evaluation context of the machine: what is done with the value or completion of the
evaluation it surrounds. Each frame is the rest of a step of the algorithm the docstring of its
evaluation names in `JS.Interp`. -/
inductive Frame where
  | unary (op : UnaryOp)
  | binaryLeft (env : EnvLoc) (op : BinaryOp) (rhs : Expr)
  | binaryRight (op : BinaryOp) (lhs : Value)
  | logical (env : EnvLoc) (op : LogicalOp) (rhs : Expr)
  | cond (env : EnvLoc) (cons alt : Expr)
  /-- PutValue of a simple assignment, with the target's reference. -/
  | assign (env : EnvLoc) (r : Ref)
  /-- A compound assignment, with the target's reference and its old value. -/
  | compoundAssign (env : EnvLoc) (op : BinaryOp) (r : Ref) (old : Value)
  /-- A destructuring assignment of the value to the pattern. -/
  | destructure (env : EnvLoc) (pattern : Expr)
  | member (name : String)
  | indexObject (env : EnvLoc) (key : Expr)
  | indexKey (base : Value)
  /-- The base of a callee `base.name`, with the arguments. -/
  | callMember (env : EnvLoc) (name : String) (args : List ArrayElem)
  /-- The base of a callee `base[key]`, with the arguments. -/
  | callIndexObject (env : EnvLoc) (key : Expr) (args : List ArrayElem)
  /-- The key of a callee `base[key]`, with the base and the arguments. -/
  | callIndexKey (env : EnvLoc) (base : Value) (args : List ArrayElem)
  /-- A callee that is not a property reference, with the arguments. -/
  | callee (env : EnvLoc) (args : List ArrayElem)
  /-- The constructor of a `new` expression, with the arguments. -/
  | newCallee (env : EnvLoc) (args : List ArrayElem)
  /-- An element of an argument list or array literal, a spread element when `spread`, with the
  values of the elements before it and the elements after it. -/
  | elems (env : EnvLoc) (target : ElemsTarget) (done : List (Option Value)) (spread : Bool)
      (rest : List ArrayElem)
  /-- The value of a property definition of the object literal `obj`: of the property with the
  key, or of a spread when `none`; with the definitions after it. -/
  | objectProp (env : EnvLoc) (obj : Loc) (key : Option PropertyKey) (rest : List PropDef)
  /-- A substitution of a template, with the string so far, the cooked string after the
  substitution, and the substitutions and strings after it. -/
  | template (env : EnvLoc) (acc : JSString) (str : JSString) (rest : List (Expr × JSString))
  | seq (env : EnvLoc) (second : Expr)
  | yield
  | yieldStarArg
  /-- A `yield*` delegating to the iterator, suspended or receiving the first value. -/
  | yieldStar (r : IteratorRecord)
  | await
  | exprStmt
  /-- A declarator's initializer, with the declarators after it. -/
  | decl (env : EnvLoc) (kind : DeclKind) (p : Pattern) (rest : List (Pattern × Option Expr))
  /-- A statement of a list, with the statements after it. -/
  | stmts (env : EnvLoc) (rest : List Stmt)
  | ifTest (env : EnvLoc) (cons : Stmt) (alt : Option Stmt)
  | labeled (label : String)
  | whileTest (env : EnvLoc) (labels : List String) (test : Expr) (body : Stmt)
  | whileBody (env : EnvLoc) (labels : List String) (test : Expr) (body : Stmt)
  | doWhileBody (env : EnvLoc) (labels : List String) (body : Stmt) (test : Expr)
  | doWhileTest (env : EnvLoc) (labels : List String) (body : Stmt) (test : Expr)
  /-- The initializer of a `for` statement, whose loop starts when it completes. -/
  | forInit (env : EnvLoc) (labels : List String) (perIteration : List String)
      (test update : Option Expr) (body : Stmt)
  | forTest (env : EnvLoc) (labels : List String) (perIteration : List String)
      (test update : Option Expr) (body : Stmt)
  | forBody (env : EnvLoc) (labels : List String) (perIteration : List String)
      (test update : Option Expr) (body : Stmt)
  | forUpdate (env : EnvLoc) (labels : List String) (perIteration : List String)
      (test update : Option Expr) (body : Stmt)
  /-- The iterable of a `for-of` statement. -/
  | forOfHead (env : EnvLoc) (labels : List String) (kind : Option DeclKind) (target : Pattern)
      (body : Stmt)
  | forOfBody (env : EnvLoc) (labels : List String) (kind : Option DeclKind) (target : Pattern)
      (r : IteratorRecord) (body : Stmt)
  | returnStmt
  | throwStmt
  | tryBlock (env : EnvLoc) (handler : Option (Option Pattern × List Stmt))
      (finalizer : Option (List Stmt))
  | tryHandler (env : EnvLoc) (finalizer : Option (List Stmt))
  | tryFinalizer (pending : Pending)
  | switchDisc (env : EnvLoc) (cases : List (Option Expr × List Stmt))
  /-- A loop or switch body whose unlabeled `break` ends it. -/
  | breakable

/-- A PromiseCapability Record (§27.2.1.1). -/
structure PromiseCapability where
  promise : Value
  resolve : Value
  reject : Value

/-- [[Type]] of a PromiseReaction Record (§27.2.1.2). -/
inductive PromiseReactionType where
  | fulfill | reject
  deriving DecidableEq

/-- A PromiseReaction Record (§27.2.1.2): [[Capability]], [[Type]] and [[Handler]], `none` for
empty. A JobCallback Record (§9.5.1) is the callback itself, as the host defines no
[[HostDefined]] data. -/
structure PromiseReaction where
  capability : Option PromiseCapability
  type : PromiseReactionType
  handler : Option Value

/-- [[PromiseState]] and [[PromiseResult]] of a promise (§27.2.6). -/
inductive PromiseState where
  | pending
  | fulfilled (v : Value)
  | rejected (v : Value)

/-- A Job Abstract Closure (§9.5) by the values it captures: NewPromiseReactionJob (§27.2.2.1)
and NewPromiseResolveThenableJob (§27.2.2.2). -/
inductive Job where
  | promiseReaction (reaction : PromiseReaction) (argument : Value)
  | promiseResolveThenable (promise : Loc) (thenable : Value) (thenCallback : Value)

/-- [[GeneratorState]] and [[GeneratorContext]] of a generator object created by a generator
function (§27.5.2): suspended at the start of its body, with the environment the body runs in
after FunctionDeclarationInstantiation; suspended at a `yield`, with the continuation; executing;
or completed. -/
inductive GeneratorObjectState where
  | suspendedStart (env : EnvLoc) (body : List Stmt)
  | suspendedYield (k : List Frame)
  | executing
  | completed

/-- The completion a suspended evaluation is resumed with (GeneratorResume, §27.5.3.3, and
GeneratorResumeAbrupt, §27.5.3.4): a normal, return or throw completion of the value. -/
inductive ResumeType where
  | normal | ret | throw
  deriving DecidableEq

/-- A built-in function object (§10.3) that CreateBuiltinFunction creates from an abstract closure,
by the values the closure captures and its internal slots, or a built-in whose steps evaluate
ECMAScript code:

- `construct`: the operation Construct (§7.3.14) as a function of the constructor followed by the
  arguments, and `isConstructor` the operation IsConstructor (§7.2.4), for the built-ins, which
  receive only the call operation; they are never language values.
- `generatorResume type`: %GeneratorPrototype%.next, return or throw (§27.5.1).
- `awaitResume context type`: the closures fulfilledClosure and rejectedClosure of Await
  (§27.7.5.3), which resume the suspended async evaluation `context` (an `asyncContext` object).
- `promiseResolve`, `promiseReject`: the promise resolve and reject functions (§27.2.1.3) with
  [[Promise]] and [[AlreadyResolved]].
- `capabilitiesExecutor record`: the executor of NewPromiseCapability (§27.2.1.5) with the
  resolvingFunctions Record.
- `allResolveElement`: a Promise.all resolve element function (§27.2.4.1.3) with
  [[AlreadyCalled]], [[Index]], [[Values]], [[Capability]] and [[RemainingElements]].
- `allSettledElement fulfilled`: a Promise.allSettled resolve (`fulfilled`) or reject element
  function (§27.2.4.2.2, §27.2.4.2.3).
- `anyRejectElement`: a Promise.any reject element function (§27.2.4.3.2), with [[Errors]] as
  `values`.
- `thenFinally`, `catchFinally`: the closures of Promise.prototype.finally (§27.2.5.3) with
  onFinally and C, and `valueThunk`, `thrower` the closures they create.
- `asyncModuleFulfilled module`, `asyncModuleRejected module`: onFulfilled and onRejected of
  ExecuteAsyncModule (§16.2.1.6.1.3.2), for the module record of that index.

Records the closures share (§6.2.1) are `record` objects. -/
inductive BuiltinClosure where
  | construct
  | isConstructor
  | generatorResume (type : ResumeType)
  | awaitResume (context : Loc) (type : ResumeType)
  | promiseResolve (promise : Loc) (alreadyResolved : Loc)
  | promiseReject (promise : Loc) (alreadyResolved : Loc)
  | capabilitiesExecutor (record : Loc)
  | allResolveElement (alreadyCalled : Bool) (index : Nat) (values : Loc)
      (capability : PromiseCapability) (remaining : Loc)
  | allSettledElement (fulfilled : Bool) (alreadyCalled : Loc) (index : Nat) (values : Loc)
      (capability : PromiseCapability) (remaining : Loc)
  | anyRejectElement (alreadyCalled : Bool) (index : Nat) (errors : Loc)
      (capability : PromiseCapability) (remaining : Loc)
  | thenFinally (onFinally : Value) (c : Value)
  | catchFinally (onFinally : Value) (c : Value)
  | valueThunk (v : Value)
  | thrower (reason : Value)
  | asyncModuleFulfilled (module : Nat)
  | asyncModuleRejected (module : Nat)

/-- A ResolvedBinding Record (§16.2.1.7.2.2): the module, by its index in the state's module
records, and the name of the binding an export resolves to, or its namespace object. -/
inductive ResolvedBinding where
  | binding (module : Nat) (name : String)
  | namespaceObject (module : Nat)
  deriving DecidableEq, Inhabited

/-- What kind of object an object is: its internal slots and which internal methods it has.

- `ordinary`: an ordinary object (§10.1).
- `array length writable`: an Array exotic object (§10.4.2) with its length and length
  writability; indexed properties and their attributes are in `props`.
- `arguments`: an unmapped arguments object (§10.4.4.6) with [[ParameterMap]] undefined.
- `closure c`: an ECMAScript function object (§10.2).
- `builtin name`: a built-in function object (§10.3), implemented by the built-in of that name.
- `error`: an object with an [[ErrorData]] slot (§20.5).
- `stringWrapper s`: a String exotic object (§10.4.3) wrapping `s`.
- `symbolWrapper s`: a Symbol object (§20.4.4) with [[SymbolData]] `s`.
- `map data`: a Map (§24.1.4) with [[MapData]]: its entries in insertion order, deleted ones
  `none` (the spec's empty key and value).
- `set data`: a Set (§24.2.5) with [[SetData]], deleted elements `none`.
- `generator brand state`: an iterator created by CreateIteratorFromClosure (§27.5.3.8) with
  [[GeneratorBrand]] and [[GeneratorState]].
- `builtinClosure c`: a built-in function object created from an abstract closure (§10.3.4).
- `generatorObject state`: a generator object of a generator function (§27.5), whose
  [[GeneratorBrand]] is empty.
- `promise state fulfillReactions rejectReactions handled`: a promise (§27.2.6) with
  [[PromiseState]] and [[PromiseResult]], [[PromiseFulfillReactions]],
  [[PromiseRejectReactions]] and [[PromiseIsHandled]]; the reaction lists of a settled promise
  are empty.
- `asyncContext capability k`: the execution context of an async function or module body
  (§27.7.5.2), with the promise capability its completion settles and its continuation while it
  is suspended at an `await` (`none` while it runs). It is never a language value.
- `record fields`: a Record (§6.2.1) that abstract closures share, by its fields in order; never
  a language value.
- `timer id`: the handle the host's `setTimeout` returns for its timer of that identity.
- `regexp originalSource originalFlags pattern`: a RegExp (§22.2.6) with [[OriginalSource]] and
  [[OriginalFlags]]; its [[RegExpRecord]] and [[RegExpMatcher]] are those of the flags and of the
  parse of the source, `pattern`, which the matcher is compiled from.
- `moduleNamespace module exports`: a module namespace exotic object (§10.4.6) with [[Module]]
  and [[Exports]], each export with the binding it resolves to. Its exports are its `unmodelled`
  keys: their properties are not in `props`, and its internal methods read them from the
  bindings.
-/
inductive ObjKind where
  | ordinary
  | array (length : Nat) (writable : Bool)
  | arguments
  | closure (c : Closure)
  | builtin (name : String)
  | error
  | stringWrapper (s : JSString)
  | symbolWrapper (s : SymbolId)
  | map (data : Array (Option (Value × Value)))
  | set (data : Array (Option Value))
  | generator (brand : GeneratorBrand) (state : GeneratorState)
  | builtinClosure (c : BuiltinClosure)
  | generatorObject (state : GeneratorObjectState)
  | promise (state : PromiseState) (fulfillReactions rejectReactions : List PromiseReaction)
      (handled : Bool)
  | asyncContext (capability : PromiseCapability) (k : Option (List Frame))
  | record (fields : Array Value)
  | timer (id : Nat)
  | moduleNamespace (module : Nat) (exports : List (JSString × ResolvedBinding))
  | regexp (originalSource originalFlags : JSString) (pattern : RegExp.Pattern)

/-- An object: its kind, its own properties in creation order, [[Prototype]] and
[[Extensible]]. `unmodelled` lists the keys of properties the specification (or the host)
gives the object that the semantics does not model; they are non-enumerable, and looking one
of them up aborts. The unmodelled keys of a module namespace object are its exports, whose
properties its internal methods compute. -/
structure Obj where
  kind : ObjKind
  props : List (PropertyKey × Property) := []
  proto : Option Loc
  extensible : Bool := true
  unmodelled : List PropertyKey := []

/-- A binding of a declarative environment record (§9.1.1.1): uninitialized (`value = none`) in
the temporal dead zone, and immutable for `const`. -/
structure Binding where
  value : Option Value
  mutable : Bool
  deriving Inhabited

/-- The `this` binding of a function environment record (§9.1.1.3) or of the module environment
record (§9.1.1.5): [[ThisValue]], `none` while [[ThisBindingStatus]] is uninitialized (in a
derived constructor before `super(…)` returns), [[FunctionObject]] (`none` for the module) and
[[NewTarget]]. -/
structure ThisBinding where
  value : Option Value
  functionObject : Option Loc
  newTarget : Value
  deriving Inhabited

/-- A declarative environment record with its outer environment (§9.1). The environment records
with a `this` binding (HasThisBinding) are those of functions other than arrow functions and the
module's. `unmodelled` lists names the record binds in the specification that the semantics
does not model, resolving one of them aborts. `indirect` gives the import bindings of a module
environment record (§9.1.1.5): an initialized immutable binding in `vars` without a value of its
own whose value is that of the target binding, by the name it has in the environment record of
the target module (CreateImportBinding, §9.1.1.5.5). -/
structure EnvRec where
  vars : List (String × Binding) := []
  outer : Option EnvLoc
  thisBinding : Option ThisBinding := none
  unmodelled : List String := []
  indirect : List (String × (EnvLoc × String)) := []
  deriving Inhabited

/-- The intrinsic objects (§6.1.7.4) the semantics refers to directly. -/
structure Intrinsics where
  objectPrototype : Loc
  functionPrototype : Loc
  arrayPrototype : Loc
  stringPrototype : Loc
  numberPrototype : Loc
  booleanPrototype : Loc
  errorPrototype : Loc
  typeErrorPrototype : Loc
  rangeErrorPrototype : Loc
  referenceErrorPrototype : Loc
  syntaxErrorPrototype : Loc
  throwTypeError : Loc
  symbolPrototype : Loc
  iteratorPrototype : Loc
  arrayIteratorPrototype : Loc
  stringIteratorPrototype : Loc
  mapPrototype : Loc
  setPrototype : Loc
  mapIteratorPrototype : Loc
  setIteratorPrototype : Loc
  arrayValues : Loc
  generatorFunctionPrototype : Loc
  generatorPrototype : Loc
  asyncFunctionPrototype : Loc
  promise : Loc
  promisePrototype : Loc
  aggregateErrorPrototype : Loc
  construct : Loc
  isConstructor : Loc
  regExp : Loc
  regExpPrototype : Loc
  regExpStringIteratorPrototype : Loc
  deriving Inhabited

/-- A timer of the host's `setTimeout`: its identity, which orders timers due at the same time
by creation, its due time in milliseconds, its handle object, the callback and its arguments. -/
structure Timer where
  id : Nat
  due : Nat
  handle : Loc
  callback : Value
  args : List Value

/-- A host-provided `Math.random` result (§21.3.2.27): a Number with positive sign in the half-open
interval `[0, 1)`. -/
structure RandomSample where
  value : Number
  nonnegative : Number.lessThan value Number.posZero = some false
  belowOne : Number.lessThan value (Number.ofNat 1) = some true
  positiveSign : value.isNegative = false

/-- An infinite stream of host-provided random samples. Verification quantifies over the stream. -/
abbrev RandomOracle := Nat → RandomSample

/-- The state of the host (`JS.Host`): console output, pending timers, the clock, timer identities and the random oracle's consumption cursor. -/
structure HostState where
  output : Array JSString := #[]
  timers : List Timer := []
  now : Nat := 0
  nextTimer : Nat := 1
  randomOracle : RandomOracle := fun _ => ⟨Number.posZero, by decide +kernel, by decide +kernel, by decide +kernel⟩
  randomCursor : Nat := 0

/-- The [[Status]] of a Cyclic Module Record (§16.2.1.6, Table 47). The loading phase is the
frontend's, so records start `unlinked`. -/
inductive ModuleStatus where
  | unlinked | linking | linked | evaluating | evaluatingAsync | evaluated
  deriving DecidableEq, Inhabited

/-- [[AsyncEvaluationOrder]] of a Cyclic Module Record: unset, the order in which the module
became asynchronously evaluating, or done. -/
inductive AsyncEvaluationOrder where
  | unset
  | order (n : Nat)
  | done
  deriving DecidableEq, Inhabited

/-- A Source Text Module Record (§16.2.1.7, Table 48, with the fields of Cyclic Module Records,
Table 47): its syntax, the modules its requests resolve to by their indices ([[LoadedModules]]),
and the fields linking and evaluation change. [[HasTLA]] is whether its body suspends. -/
structure ModuleRecord where
  source : Module
  loaded : List (String × Nat)
  status : ModuleStatus := .unlinked
  environment : Option EnvLoc := none
  namespaceObject : Option Loc := none
  dfsIndex : Nat := 0
  dfsAncestorIndex : Nat := 0
  cycleRoot : Option Nat := none
  evaluationError : Option Value := none
  asyncEvaluationOrder : AsyncEvaluationOrder := .unset
  topLevelCapability : Option PromiseCapability := none
  asyncParentModules : List Nat := []
  pendingAsyncDependencies : Nat := 0
  deriving Inhabited

/-- The machine state: the object store, the environment store, the symbol table, and the
intrinsics. -/
structure State where
  objs : Array Obj
  envs : Array EnvRec
  /-- The [[Description]] of each Symbol value (§6.1.5), indexed by its identity. -/
  symbols : Array (Option JSString)
  /-- The GlobalSymbolRegistry List (§20.4.2.2): keys and the symbols registered for them. -/
  symbolRegistry : List (JSString × SymbolId)
  intrinsics : Intrinsics
  /-- The global environment: the outermost environment record. -/
  globalEnv : EnvLoc
  /-- The queue of the jobs HostEnqueuePromiseJob (§9.5.5) enqueues, oldest first. -/
  jobs : List Job := []
  host : HostState := {}
  /-- The module records of the program, by index. -/
  modules : Array ModuleRecord := #[]
  /-- [[ModuleAsyncEvaluationCount]] (§9.6.3). -/
  moduleAsyncEvaluationCount : Nat := 1

instance : Inhabited Obj := ⟨{ kind := .ordinary, proto := none }⟩
instance : Inhabited State :=
  ⟨{ objs := #[], envs := #[], symbols := #[], symbolRegistry := [], intrinsics := default,
     globalEnv := 0 }⟩

/-- Why an evaluation stopped without a normal result: a JavaScript exception, running out of
fuel, reaching a construct the semantics does not model, or reaching a resource limit of the
model's representation that conforming engines also run into, such as an array of more than
2^32 − 1 elements. `unsupported` and `limit` never stand for JavaScript behavior; a result that
depends on them is no result. -/
inductive Abort where
  | throw (v : Value)
  | outOfFuel
  | unsupported (what : String)
  | limit (what : String)
  deriving Inhabited

/-- Evaluation: a computation on the state that can abort. The state is kept when it aborts,
so that the effects before a `throw` persist when the exception is caught. -/
abbrev M := ExceptT Abort (StateM State)

/-- The native errors the semantics throws (§20.5.5). -/
inductive ErrorKind where
  | type | range | reference | syntax
  deriving DecidableEq, Repr

/-- How a function call is made: callee, `this` value, arguments. Operations that may call
JavaScript code take it as a parameter. -/
abbrev CallFn := Value → Value → List Value → M Value

namespace State

def obj? (s : State) (l : Loc) : Option Obj := s.objs[l]?

def env? (s : State) (l : EnvLoc) : Option EnvRec := s.envs[l]?

end State

/-- Fails with `unsupported`: the result depends on something the semantics does not model. -/
def unsupported (what : String) : M α := throw (.unsupported what)

def getObj (l : Loc) : M Obj := do
  match (← get).obj? l with
  | some o => pure o
  | none => unsupported s!"dangling object reference {l}"

def setObj (l : Loc) (o : Obj) : M Unit :=
  modify fun s => { s with objs := s.objs.set! l o }

def modifyObj (l : Loc) (f : Obj → Obj) : M Unit := do
  setObj l (f (← getObj l))

def allocObj (o : Obj) : M Loc := do
  let s ← get
  set { s with objs := s.objs.push o }
  pure s.objs.size

def getEnv (l : EnvLoc) : M EnvRec := do
  match (← get).env? l with
  | some e => pure e
  | none => unsupported s!"dangling environment reference {l}"

def setEnv (l : EnvLoc) (e : EnvRec) : M Unit :=
  modify fun s => { s with envs := s.envs.set! l e }

def allocEnv (e : EnvRec) : M EnvLoc := do
  let s ← get
  set { s with envs := s.envs.push e }
  pure s.envs.size

def intrinsics : M Intrinsics := do pure (← get).intrinsics

/-- HostEnqueuePromiseJob (§9.5.5): appends the job to the job queue. -/
def enqueueJob (job : Job) : M Unit :=
  modify fun s => { s with jobs := s.jobs ++ [job] }

/-- A new Symbol value with the given [[Description]]. -/
def allocSymbol (description : Option JSString) : M SymbolId := do
  let s ← get
  set { s with symbols := s.symbols.push description }
  pure s.symbols.size

/-- The [[Description]] of a Symbol value. -/
def symbolDescription (sym : SymbolId) : M (Option JSString) := do
  match (← get).symbols[sym]? with
  | some d => pure d
  | none => unsupported s!"dangling symbol {sym}"

end JS
