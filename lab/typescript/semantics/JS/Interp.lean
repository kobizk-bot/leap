import JS.Builtins

/-!
# Evaluation

The evaluation of expressions and statements (§13, §14), function objects and calls (§10.2),
classes (§15.7), and binding initialization (§8.6.2, §14.3.3), as a definitional interpreter. Every evaluation
step consumes one unit of fuel; an evaluation that runs out of fuel has no result, and one that
terminates has the same result with any larger amount of fuel.

The bodies of generators, async functions and modules with top-level `await` (§15.5, §15.8,
§16.2.1.5.3) suspend at `yield` and `await`, so they are evaluated by a small-step machine
(`runMachine`) whose state is first-order data: what it does next (`Ctrl`) and the continuation,
a list of `Frame`s (see `JS.Value`). A suspended body is its continuation, stored in the
generator object or in the async evaluation's context object, and resuming it runs the machine
from there. The machine takes one step per unit of fuel, so it is a total function like the rest
of the interpreter, and its runs between suspensions satisfy the same fuel monotonicity. It
evaluates only the parts of the body on the way to a `yield` or `await`: an expression or
statement that does not contain one (`Expr.suspends`, `Stmt.suspends`) is evaluated by the
recursive evaluator in one step, so the frames cover the constructs that can contain `yield` or
`await`. The constructs without frames, such as a `yield` in a computed key, a binding
pattern's default or an optional chain, are unsupported.

The interpreter assumes the early errors of §13 to §16 have been checked, as a TypeScript
compiler checks them: for example, `break` targets an enclosing statement, and bindings are not
declared twice in one scope.
-/

namespace JS

open JSString (ofString)

/-! ## Environments -/

/-- The environment record that binds a name, from `env` outwards (ResolveBinding, §9.4.2). A
name that no record binds is a property of the global object or of the host in ECMAScript,
which the semantics does not model, so resolving it aborts. -/
def resolve (env : EnvLoc) (x : String) : M EnvLoc := do
  let mut cur := env
  for _ in [0:(← get).envs.size + 1] do
    let e ← getEnv cur
    if (e.vars.lookup x).isSome then return cur
    if e.unmodelled.contains x then unsupported s!"the binding {x}"
    match e.outer with
    | some o => cur := o
    | none => unsupported s!"the global {x}"
  unsupported "a cyclic environment chain"

/-- GetBindingValue (§9.1.1.1.6, §9.1.1.5.1) of a resolved name: the value of an initialized
binding, or of the target binding of an import binding. -/
def getBinding (env : EnvLoc) (x : String) : M Value := do
  let l ← resolve env x
  let e ← getEnv l
  match (e.vars.lookup x).bind (·.value) with
  | some v => pure v
  | none =>
    match e.indirect.lookup x with
    | some (target, y) => targetBindingValue target y
    | none => throwError .reference s!"Cannot access '{x}' before initialization"

def updateBinding (l : EnvLoc) (x : String) (b : Binding) : M Unit := do
  let e ← getEnv l
  setEnv l { e with vars := e.vars.map fun (y, b') => if y = x then (y, b) else (y, b') }

/-- SetMutableBinding (§9.1.1.1.5), in strict mode. An import binding is initialized and
immutable. -/
def setBinding (env : EnvLoc) (x : String) (v : Value) : M Unit := do
  let l ← resolve env x
  let e ← getEnv l
  let some b := e.vars.lookup x | throwError .reference s!"{x} is not defined"
  if b.value.isNone then
    if (e.indirect.lookup x).isSome then throwError .type "Assignment to constant variable."
    throwError .reference s!"Cannot access '{x}' before initialization"
  unless b.mutable do throwError .type "Assignment to constant variable."
  updateBinding l x { b with value := some v }

/-- Creates a binding in an environment record, uninitialized unless a value is given
(CreateMutableBinding, CreateImmutableBinding, §9.1.1.1). An existing binding is kept. -/
def declare (env : EnvLoc) (x : String) (mutable : Bool) (value : Option Value) : M Unit := do
  let e ← getEnv env
  if (e.vars.lookup x).isSome then return
  setEnv env { e with vars := e.vars ++ [(x, { value, mutable })] }

/-- InitializeBinding (§9.1.1.1.4). -/
def initializeBinding (env : EnvLoc) (x : String) (v : Value) : M Unit := do
  let e ← getEnv env
  let some b := e.vars.lookup x | unsupported s!"initializing an undeclared binding {x}"
  updateBinding env x { b with value := some v }

/-- GetThisEnvironment (§9.4.3): the nearest environment record with a `this` binding, and the
binding. -/
def getThisEnvironment (env : EnvLoc) : M (EnvLoc × ThisBinding) := do
  let mut cur := env
  for _ in [0:(← get).envs.size + 1] do
    let e ← getEnv cur
    if let some b := e.thisBinding then return (cur, b)
    match e.outer with
    | some o => cur := o
    | none => unsupported "code outside a module"
  unsupported "a cyclic environment chain"

/-- GetThisBinding (§9.1.1.3.4). -/
def ThisBinding.get (b : ThisBinding) : M Value := do
  match b.value with
  | some v => pure v
  | none =>
    throwError .reference "Must call super constructor in derived class before accessing 'this' or returning from derived constructor"

/-- ResolveThisBinding (§9.4.4). -/
def resolveThis (env : EnvLoc) : M Value := do
  (← getThisEnvironment env).2.get

/-- BindThisValue (§9.1.1.3.1). -/
def bindThisValue (env : EnvLoc) (v : Value) : M Unit := do
  let e ← getEnv env
  let some b := e.thisBinding | unsupported "binding this in an environment without a this binding"
  if b.value.isSome then throwError .reference "Super constructor may only be called once"
  setEnv env { e with thisBinding := some { b with value := some v } }

/-- GetSuperBase (§9.1.1.3.5): the [[Prototype]] of the [[HomeObject]] of the function whose
`this` binding it is. A `super` property outside a method is an early error. -/
def getSuperBase (b : ThisBinding) : M Value := do
  let some f := b.functionObject | unsupported "super outside a method"
  let .closure c := (← getObj f).kind | unsupported "super outside a method"
  let some home := c.homeObject | unsupported "super outside a method"
  match (← getObj home).proto with
  | some p => pure (.object p)
  | none => pure .null

/-! ## Declarations -/

mutual

/-- The names a pattern binds (BoundNames, §8.2.1). -/
def Pattern.boundNames : Pattern → List String
  | .ident x => [x]
  | .array elems rest => Pattern.elemsBoundNames elems ++ Pattern.restBoundNames rest
  | .object props rest => Pattern.propsBoundNames props ++ rest.toList
  | .default p _ => p.boundNames

def Pattern.elemsBoundNames : List (Option Pattern) → List String
  | [] => []
  | none :: es => Pattern.elemsBoundNames es
  | some p :: es => p.boundNames ++ Pattern.elemsBoundNames es

def Pattern.restBoundNames : Option Pattern → List String
  | none => []
  | some p => p.boundNames

def Pattern.propsBoundNames : List (PropName × Pattern) → List String
  | [] => []
  | (_, p) :: ps => p.boundNames ++ Pattern.propsBoundNames ps

end

mutual

/-- VarDeclaredNames (§8.2.6) of a statement list, not looking into nested functions. -/
def varNames : List Stmt → List String
  | [] => []
  | s :: rest => varNames.stmt s ++ varNames rest

def varNames.stmt : Stmt → List String
  | .decl .var decls => decls.flatMap (·.1.boundNames)
  | .block body => varNames body
  | .if _ c a => varNames.stmt c ++ varNames.option a
  | .while _ b | .doWhile b _ | .labeled _ b => varNames.stmt b
  | .for init _ _ b => (match init with
      | some (.decl .var decls) => decls.flatMap (·.1.boundNames)
      | _ => []) ++ varNames.stmt b
  | .forOf (some .var) p _ b => p.boundNames ++ varNames.stmt b
  | .forOf _ _ _ b => varNames.stmt b
  | .try b h f => varNames b ++ varNames.handler h ++ varNames.finalizer f
  | .switch _ cases => varNames.cases cases
  | _ => []

def varNames.option : Option Stmt → List String
  | none => []
  | some s => varNames.stmt s

def varNames.handler : Option (Option Pattern × List Stmt) → List String
  | none => []
  | some (_, body) => varNames body

def varNames.finalizer : Option (List Stmt) → List String
  | none => []
  | some body => varNames body

def varNames.cases : List (Option Expr × List Stmt) → List String
  | [] => []
  | (_, body) :: rest => varNames body ++ varNames.cases rest

end

/-- The `let`, `const` and class declarations directly in a statement list, with whether each
name is mutable (LexicallyScopedDeclarations, §8.2.5, and IsConstantDeclaration, §8.2.3,
without functions). -/
def lexicalNames (body : List Stmt) : List (String × Bool) :=
  body.flatMap fun
    | .decl .let decls => (decls.flatMap (·.1.boundNames)).map (·, true)
    | .decl .const decls => (decls.flatMap (·.1.boundNames)).map (·, false)
    | .classDecl x _ => [(x, true)]
    | _ => []

/-- The function declarations directly in a statement list. -/
def functionDecls (body : List Stmt) : List (String × Function) :=
  body.filterMap fun
    | .funDecl x f => some (x, f)
    | _ => none

/-- ExpectedArgumentCount (§15.1.5): the parameters before the first default or rest. -/
def expectedArgumentCount (params : List Pattern) : Nat :=
  (params.takeWhile fun | .default _ _ => false | _ => true).length

/-- OrdinaryFunctionCreate (§10.2.3) and SetFunctionName (§10.2.9): a new function object
with the given [[Prototype]], `length` and `name`. -/
def ordinaryFunctionCreate (proto : Loc) (c : Closure) (length : Nat) (name : JSString) : M Loc := do
  let lengthProp : Property := .data (.number (.ofNat length)) (writable := false) (enumerable := false)
  let nameProp : Property := .data (.string name) (writable := false) (enumerable := false)
  allocObj { kind := .closure c, proto := some proto, props := [(lengthKey, lengthProp), (ofString "name", nameProp)] }

/-- MakeConstructor (§10.2.5) without a given prototype: a new `prototype` object whose
`constructor` is the function. -/
def makeOrdinaryConstructor (f : Loc) : M Unit := do
  let proto ← allocOrdinary
  let _ ← defineInProps proto (← getObj proto) (ofString "constructor")
    { value := some (.object f), writable := some true, enumerable := some false, configurable := some true }
  let _ ← defineInProps f (← getObj f) (ofString "prototype")
    { value := some (.object proto), writable := some true, enumerable := some false, configurable := some false }

/-- The [[Prototype]] of a function object of the kind: %Function.prototype%,
%GeneratorFunction.prototype% (§15.5.3) or %AsyncFunction.prototype% (§15.8.3, §15.9.3). -/
def functionPrototypeOf (kind : ClosureKind) : M Loc := do
  let i ← intrinsics
  pure <| match kind with
    | .generator => i.generatorFunctionPrototype
    | .async | .asyncArrow => i.asyncFunctionPrototype
    | _ => i.functionPrototype

/-- The `prototype` property of a generator function or method (§15.5.3, §15.5.4): a new object
inheriting from %GeneratorPrototype%, writable but not enumerable or configurable. -/
def makeGeneratorPrototype (f : Loc) : M Unit := do
  let proto ← ordinaryObjectCreate (some (← intrinsics).generatorPrototype)
  let _ ← defineInProps f (← getObj f) (ofString "prototype")
    { value := some (.object proto), writable := some true, enumerable := some false, configurable := some false }

/-- OrdinaryFunctionCreate with SetFunctionName and, for a function of kind `normal`,
MakeConstructor (§10.2.3, §10.2.9, §10.2.5), and for a generator its `prototype` object
(InstantiateGeneratorFunctionObject, §15.5.3): a new function object closing over `env`. Only a
function of kind `normal` is a constructor; a method created here has no [[HomeObject]]. Class
constructors are created by ClassDefinitionEvaluation only. -/
def makeClosure (f : Function) (env : EnvLoc) (name : JSString) : M Value := do
  let .mk _ params _ _ kind := f
  let closureKind : ClosureKind ← match kind with
    | .normal => pure .normal
    | .arrow => pure .arrow
    | .method => pure .method
    | .generator | .generatorMethod => pure .generator
    | .async | .asyncMethod => pure .async
    | .asyncArrow => pure .asyncArrow
    | .classConstructor => unsupported "a class constructor outside its class"
  let c : Closure := { code := .function f, env, kind := closureKind, homeObject := none }
  let l ← ordinaryFunctionCreate (← functionPrototypeOf closureKind) c (expectedArgumentCount params) name
  if kind = .normal then makeOrdinaryConstructor l
  if closureKind matches .generator then makeGeneratorPrototype l
  pure (.object l)

/-- The name a function created by `f` gets: its own, or the one NamedEvaluation gives it. -/
def Function.nameOr (f : Function) (dflt : JSString) : JSString :=
  let .mk name _ _ _ _ := f
  (name.map ofString).getD dflt

/-- IsConstructor (§7.2.4). -/
def isConstructor : Value → M Bool
  | .object l => do
    match (← getObj l).kind with
    | .closure c => pure (c.kind matches .normal | .classConstructor ..)
    | .builtin name => pure ((findBuiltin name).bind (·.construct)).isSome
    | _ => pure false
  | _ => pure false

/-- PrepareForOrdinaryCall and OrdinaryCallBindThis (§10.2.1.1, §10.2.1.2): the function
environment record of a call of the function object `l`, with the `this` value (`none` for a
derived constructor, whose `this` is bound by `super(…)`) and [[NewTarget]]. An arrow function's
environment has no `this` binding. -/
def newFunctionEnv (l : Loc) (c : Closure) (thisValue : Option Value) (newTarget : Value) : M EnvLoc :=
  let thisBinding : Option ThisBinding := if c.kind matches .arrow | .asyncArrow then none else
    some { value := thisValue, functionObject := some l, newTarget }
  allocEnv { outer := some c.env, thisBinding }

/-- OrdinaryCreateFromConstructor (§10.1.13) with the intrinsic default %Object.prototype%. -/
def ordinaryCreateFromConstructor (call : CallFn) (newTarget : Value) : M Loc := do
  let .object nt := newTarget | unsupported "a new.target that is not an object"
  ordinaryObjectCreate (some (← getPrototypeFromConstructor call nt (← intrinsics).objectPrototype))

/-- InstantiateOrdinaryFunctionExpression, InstantiateArrowFunctionExpression,
InstantiateGeneratorFunctionExpression, InstantiateAsyncFunctionExpression and
InstantiateAsyncArrowFunctionExpression (§15.2.5, §15.3.4, §15.5.4, §15.8.3, §15.9.4): a named
function expression binds its own name, immutably, in an environment of its own between the
closure and `env`. -/
def makeFunctionExpression (f : Function) (env : EnvLoc) (dflt : JSString) : M Value := do
  match f with
  | .mk (some name) _ _ _ .normal | .mk (some name) _ _ _ .generator
  | .mk (some name) _ _ _ .async =>
    let funcEnv ← allocEnv { outer := some env }
    declare funcEnv name false none
    let closure ← makeClosure f funcEnv (ofString name)
    initializeBinding funcEnv name closure
    pure closure
  | _ => makeClosure f env (f.nameOr dflt)

/-- Instantiates the declarations of a statement list in `env`: `let` and `const` bindings
uninitialized, and function declarations initialized (BlockDeclarationInstantiation, §14.2.3,
and the function steps of FunctionDeclarationInstantiation, §10.2.11, and
InitializeEnvironment for modules, §16.2.1.6.4). -/
def instantiateLexical (env : EnvLoc) (body : List Stmt) : M Unit := do
  for (x, mutable) in lexicalNames body do declare env x mutable none
  for (x, f) in functionDecls body do
    declare env x true none
    initializeBinding env x (← makeClosure f env (ofString x))

/-- CopyDataProperties (§7.3.25): copies the own enumerable properties of `source`, except the
excluded keys, to the object `target`. -/
def copyDataProperties (call : CallFn) (target : Loc) (source : Value) (excluded : List PropertyKey) :
    M Unit := do
  match source with
  | .undefined | .null | .bool _ | .number _ | .symbol _ => pure ()
  | .string s =>
    for i in List.range s.length do
      let k := PropertyKey.ofNat i
      unless excluded.contains k do
        createDataPropertyOrThrow call target k (.string (.ofCodeUnit ((s.codeUnitAt? i).getD 0)))
  | .object l =>
    for k in ← enumerationKeys l do
      unless excluded.contains k do
        if let some p ← getOwnProperty? l k then
          if p.enumerable then createDataPropertyOrThrow call target k (← getProp call l k)

/-- How a pattern's names are bound: by initializing declared bindings (`let`, `const`,
parameters, `catch`), or by assignment (`var`, assignment targets). -/
inductive BindMode where
  | init | assign

/-- The value of a property reference whose base is its [[ThisValue]] (GetValue, §6.2.5.5): the
base is checked before the key is converted. -/
def getMember (call : CallFn) (base key : Value) : M Value := do
  if base matches .undefined | .null then
    throwError .type s!"Cannot read properties of {describe base}"
  getV call base (← toPropertyKey call key)

/-- Whether a loop continues after its body completed so (LoopContinues, §14.7.1.2). -/
def loopContinues (c : Completion) (labels : List String) : Bool :=
  match c with
  | .normal | .cont none => true
  | .cont (some l) => labels.contains l
  | _ => false

/-- The completion of a loop or switch that its body ended: an unlabeled `break` ends it
normally (LabelledEvaluation of a BreakableStatement, §14.13.4). -/
def exitBreakable : Completion → Completion
  | .brk none => .normal
  | c => c

/-- The name NamedEvaluation gives an anonymous function bound to a pattern. -/
def Pattern.name : Pattern → JSString
  | .ident x => ofString x
  | _ => ofString ""

mutual

/-- Whether a parameter list contains expressions, defaults or computed keys
(ContainsExpression, §8.5.2). -/
def Pattern.containsExpression : Pattern → Bool
  | .ident _ => false
  | .default _ _ => true
  | .array elems rest => Pattern.elemsContainExpression elems || Pattern.restContainsExpression rest
  | .object props _ => Pattern.propsContainExpression props

def Pattern.elemsContainExpression : List (Option Pattern) → Bool
  | [] => false
  | none :: es => Pattern.elemsContainExpression es
  | some p :: es => p.containsExpression || Pattern.elemsContainExpression es

def Pattern.restContainsExpression : Option Pattern → Bool
  | none => false
  | some p => p.containsExpression

def Pattern.propsContainExpression : List (PropName × Pattern) → Bool
  | [] => false
  | (.computed _, _) :: _ => true
  | (.lit _, p) :: ps => p.containsExpression || Pattern.propsContainExpression ps

end

/-- Whether an assignment target is an assignment pattern (§13.15.5): an array or object
literal. -/
def Expr.isPattern : Expr → Bool
  | .array _ | .object _ => true
  | _ => false

/-- An element of an assignment pattern: its target and its default value. -/
def Expr.splitDefault : Expr → Expr × Option Expr
  | .assign none t d => (t, some d)
  | e => (e, none)

/-- CreatePerIterationEnvironment (§14.7.4.4): a copy of the loop's `let` bindings for the next
iteration, so that closures of one iteration keep its values. -/
def perIterationEnv (env : EnvLoc) (names : List String) : M EnvLoc := do
  if names.isEmpty then return env
  let last ← getEnv env
  let next ← allocEnv { outer := last.outer }
  for x in names do
    let v ← getBinding env x
    declare next x true (some v)
  pure next

/-! ## Suspension -/

mutual

/-- Whether evaluating an expression can suspend: it contains `yield` or `await` outside nested
functions, whose bodies are evaluated separately. -/
def Expr.suspends : Expr → Bool
  | .yield _ | .yieldStar _ | .await _ => true
  | .template _ subs => Expr.listSuspends subs
  | .array elems => ArrayElem.listSuspends elems
  | .object props => PropDef.listSuspends props
  | .unary _ a | .update _ _ a | .member a _ | .superIndex a => a.suspends
  | .binary _ l r | .logical _ l r | .seq l r | .index l r | .assign _ l r => l.suspends || r.suspends
  | .cond t c a => t.suspends || c.suspends || a.suspends
  | .call c args | .new c args => c.suspends || ArrayElem.listSuspends args
  | .superCall args => ArrayElem.listSuspends args
  | .class _ c => Class.suspends c
  | .optionalChain b links => b.suspends || ChainLink.listSuspends links
  | .num _ | .str _ | .regexp _ _ | .bool _ | .null | .undefined | .ident _ | .this | .function _
  | .superMember _ => false

def Expr.listSuspends : List Expr → Bool
  | [] => false
  | e :: es => e.suspends || Expr.listSuspends es

def ArrayElem.listSuspends : List ArrayElem → Bool
  | [] => false
  | .expr e :: es | .spread e :: es => e.suspends || ArrayElem.listSuspends es
  | .hole :: es => ArrayElem.listSuspends es

def PropName.suspends : PropName → Bool
  | .lit _ => false
  | .computed e => e.suspends

def PropDef.listSuspends : List PropDef → Bool
  | [] => false
  | .init k v :: ps => k.suspends || v.suspends || PropDef.listSuspends ps
  | .spread e :: ps => e.suspends || PropDef.listSuspends ps
  | .method _ k _ :: ps => k.suspends || PropDef.listSuspends ps

def ChainLink.listSuspends : List ChainLink → Bool
  | [] => false
  | .member _ :: ls => ChainLink.listSuspends ls
  | .index k :: ls => k.suspends || ChainLink.listSuspends ls
  | .call args :: ls => ArrayElem.listSuspends args || ChainLink.listSuspends ls

/-- Whether a class definition's heritage or computed keys suspend; its methods and field
initializers are functions. -/
def Class.suspends : Class → Bool
  | .mk none _ elems => ClassElem.listSuspends elems
  | .mk (some h) _ elems => h.suspends || ClassElem.listSuspends elems

def ClassElem.listSuspends : List ClassElem → Bool
  | [] => false
  | .method _ _ k _ :: es | .field _ k _ :: es => k.suspends || ClassElem.listSuspends es

end

mutual

/-- Whether a binding pattern's defaults or computed keys suspend. -/
def Pattern.suspends : Pattern → Bool
  | .ident _ => false
  | .array elems rest => Pattern.elemsSuspend elems || Pattern.restSuspends rest
  | .object props _ => Pattern.propsSuspend props
  | .default p d => p.suspends || d.suspends

def Pattern.elemsSuspend : List (Option Pattern) → Bool
  | [] => false
  | none :: es => Pattern.elemsSuspend es
  | some p :: es => p.suspends || Pattern.elemsSuspend es

def Pattern.restSuspends : Option Pattern → Bool
  | none => false
  | some p => p.suspends

def Pattern.propsSuspend : List (PropName × Pattern) → Bool
  | [] => false
  | (k, p) :: ps => k.suspends || p.suspends || Pattern.propsSuspend ps

end

/-- Whether the declarators of a declaration suspend. -/
def declsSuspend (decls : List (Pattern × Option Expr)) : Bool :=
  decls.any fun (p, init) => p.suspends || init.any Expr.suspends

mutual

/-- Whether evaluating a statement can suspend (`Expr.suspends`). -/
def Stmt.suspends : Stmt → Bool
  | .expr e | .throw e => e.suspends
  | .decl _ decls => declsSuspend decls
  | .classDecl _ c => c.suspends
  | .block body => Stmt.listSuspends body
  | .if t c a => t.suspends || c.suspends || Stmt.optionSuspends a
  | .while t b | .doWhile b t => t.suspends || b.suspends
  | .for init t u b => Stmt.initSuspends init || t.any Expr.suspends || u.any Expr.suspends || b.suspends
  | .forOf _ p it b => p.suspends || it.suspends || b.suspends
  | .return a => a.any Expr.suspends
  | .try b h f => Stmt.listSuspends b || Stmt.handlerSuspends h || Stmt.finalizerSuspends f
  | .labeled _ b => b.suspends
  | .switch d cases => d.suspends || Stmt.casesSuspend cases
  | .funDecl _ _ | .empty | .break _ | .continue _ => false

def Stmt.listSuspends : List Stmt → Bool
  | [] => false
  | s :: ss => s.suspends || Stmt.listSuspends ss

def Stmt.optionSuspends : Option Stmt → Bool
  | none => false
  | some s => s.suspends

def Stmt.initSuspends : Option ForInit → Bool
  | none => false
  | some (.decl _ decls) => declsSuspend decls
  | some (.expr e) => e.suspends

def Stmt.handlerSuspends : Option (Option Pattern × List Stmt) → Bool
  | none => false
  | some (p, body) => p.any Pattern.suspends || Stmt.listSuspends body

def Stmt.finalizerSuspends : Option (List Stmt) → Bool
  | none => false
  | some body => Stmt.listSuspends body

def Stmt.casesSuspend : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (t, body) :: cs => t.any Expr.suspends || Stmt.listSuspends body || Stmt.casesSuspend cs

end

/-- What the machine does next: evaluate an expression, a statement with the labels that directly
precede it, a statement list, the declarators of a declaration, the rest of an argument list,
array literal, object literal or template; or deliver a value, a completion or a throw
completion to the innermost frame. -/
inductive Ctrl where
  | expr (env : EnvLoc) (e : Expr)
  | stmt (env : EnvLoc) (labels : List String) (s : Stmt)
  | stmts (env : EnvLoc) (body : List Stmt)
  | decls (env : EnvLoc) (kind : DeclKind) (decls : List (Pattern × Option Expr))
  | elems (env : EnvLoc) (target : ElemsTarget) (done : List (Option Value)) (rest : List ArrayElem)
  | props (env : EnvLoc) (obj : Loc) (rest : List PropDef)
  | template (env : EnvLoc) (acc : JSString) (rest : List (Expr × JSString))
  | value (v : Value)
  | complete (c : Completion)
  | throw (v : Value)

/-- The completion a suspended evaluation resumes with, delivered to its continuation. -/
def Ctrl.resume : ResumeType → Value → Ctrl
  | .normal, v => .value v
  | .ret, v => .complete (.ret v)
  | .throw, v => .throw v

/-- What a body suspends for: a generator's GeneratorYield (§27.5.3.7), or an async evaluation's
Await (§27.7.5.3). -/
inductive Coroutine where
  | generator
  | async (context : Loc)

/-- How a run of the machine ends: GeneratorYield of the iterator result object with the
continuation, an Await whose reactions are registered (the continuation is in the context), or
the end of the body with a return completion (`undefined` for a normal one) or a throw
completion. -/
inductive Suspension where
  | yield (result : Value) (k : List Frame)
  | await
  | returned (v : Value)
  | threw (v : Value)

/-- One step of the machine: the next state, or the end of the run. -/
inductive Step where
  | next (c : Ctrl) (k : List Frame)
  | stop (s : Suspension)

/-- A step whose throw completion goes to the continuation `k`. -/
abbrev orThrow (k : List Frame) (x : M Step) : M Step :=
  tryCatch x fun
    | .throw v => pure (.next (.throw v) k)
    | a => throw a

/-- The value of an array literal from its elements, holes as `none` (§13.2.4.1). -/
def arrayOfElems (vals : List (Option Value)) : M Value := do
  if vals.length > 4294967295 then throw (.limit arrayLimit)
  let props := vals.zipIdx |>.filterMap fun (v, i) => v.map fun v => (JSString.ofNat i, Property.data v)
  let l ← allocObj { kind := .array vals.length true, props, proto := some (← intrinsics).arrayPrototype }
  pure (.object l)

/-- The machine's step to the test of a `for` loop's iteration, or to its body without a test
(ForBodyEvaluation, §14.7.4.3, steps 2 and 3). -/
def forTestStep (env : EnvLoc) (labels perIteration : List String) (test update : Option Expr)
    (body : Stmt) (k : List Frame) : Step :=
  match test with
  | some t => .next (.expr env t) (.forTest env labels perIteration test update body :: k)
  | none => .next (.stmt env [] body) (.forBody env labels perIteration test update body :: k)

/-- The `finally` block of a `try` statement with the completion of its block or catch clause
(§14.15.3), or that completion without one. -/
def tryFinally (env : EnvLoc) (finalizer : Option (List Stmt)) (pending : Pending) (k : List Frame) :
    M Step := do
  match finalizer with
  | none => pure <| match pending with
    | .ok c => .next (.complete c) k
    | .error v => .next (.throw v) k
  | some fbody =>
    let fenv ← allocEnv { outer := some env }
    instantiateLexical fenv fbody
    pure (.next (.stmts fenv fbody) (.tryFinalizer pending :: k))

/-- The steps of `yield*` (§15.5.5, step 7) after a call of the iterator's `next`, `throw` or
`return` method: the result must be an object; when it is done, its value ends the delegation
(as a normal completion, or a return completion after `return`), and otherwise the generator
yields the result itself (GeneratorYield). -/
def yieldStarResult (call : CallFn) (r : IteratorRecord) (innerResult : Value)
    (done : Value → Ctrl) (k : List Frame) : M Step := do
  let .object result := innerResult | throwError .type "Iterator result is not an object"
  if toBoolean (← getProp call result (ofString "done")) then
    return .next (done (← getProp call result (ofString "value"))) k
  pure (.stop (.yield innerResult (.yieldStar r :: k)))

/-- Await (§27.7.5.3), steps 2 to 10: the reactions of the promise of the value resume the async
evaluation `context`, which is suspended with the continuation. -/
def awaitValue (call : CallFn) (context : Loc) (v : Value) (k : List Frame) : M Step := do
  let promise ← Builtins.Promise.promiseResolve call (.object (← intrinsics).promise) v
  let .object p := promise | unsupported "a promise that is not an object"
  let onFulfilled ← Builtins.Promise.createClosure (.awaitResume context .normal) 1
  let onRejected ← Builtins.Promise.createClosure (.awaitResume context .throw) 1
  let _ ← Builtins.Promise.performPromiseThen p onFulfilled onRejected none
  modifyObj context fun o => match o.kind with
    | .asyncContext capability _ => { o with kind := .asyncContext capability (some k) }
    | _ => o
  pure (.stop .await)

def setGeneratorObjectState (g : Loc) (state : GeneratorObjectState) : M Unit :=
  modifyObj g fun o => { o with kind := .generatorObject state }

mutual

/-- The evaluation of an expression (§13). -/
def evalExpr : Nat → EnvLoc → Expr → M Value
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .num n => pure (.number n)
    | .str s => pure (.string s)
    | .regexp pattern flags =>
      Builtins.RegExp.regExpCreate (callFunction fuel) (.string pattern) (.string flags)
    | .bool b => pure (.bool b)
    | .null => pure .null
    | .undefined => pure .undefined
    | .template strs subs => do
      let mut acc := strs.headD default
      for (sub, str) in subs.zip strs.tail do
        let v ← evalExpr fuel env sub
        acc := acc ++ (← toJSString (callFunction fuel) v) ++ str
      pure (.string acc)
    | .ident x => getBinding env x
    | .this => resolveThis env
    | .array elems => do
      let vals ← evalElems fuel env elems
      if vals.length > 4294967295 then throw (.limit arrayLimit)
      let props := vals.zipIdx |>.filterMap fun (v, i) => v.map fun v => (JSString.ofNat i, Property.data v)
      let l ← allocObj { kind := .array vals.length true, props, proto := some (← intrinsics).arrayPrototype }
      pure (.object l)
    | .object props => do
      -- §13.2.5.4, PropertyDefinitionEvaluation (§13.2.5.5).
      let l ← allocOrdinary
      for p in props do
        match p with
        | .init (.lit k) _ =>
          if k = ofString "__proto__" then unsupported "__proto__ in an object literal"
        | _ => pure ()
        match p with
        | .init key value => do
          let k ← evalPropName fuel env key
          let v ← evalNamed fuel env value (← functionName k)
          createDataPropertyOrThrow (callFunction fuel) l k v
        | .spread src => copyDataProperties (callFunction fuel) l (← evalExpr fuel env src) []
        | .method kind key f => evalMethodDefinition fuel env l kind key f true
      pure (.object l)
    | .function f => makeFunctionExpression f env (ofString "")
    | .class name c => evalClass fuel env name (ofString (name.getD "")) c
    | .unary op arg => do unaryOp (callFunction fuel) op (← evalExpr fuel env arg)
    | .binary .instanceof lhs rhs => do
      let x ← evalExpr fuel env lhs
      let y ← evalExpr fuel env rhs
      pure (.bool (← instanceOf (callFunction fuel) x y))
    | .binary .in lhs rhs => do
      let x ← evalExpr fuel env lhs
      let y ← evalExpr fuel env rhs
      let .object l := y | throwError .type "Cannot use 'in' operator to search for a key in a primitive"
      pure (.bool (← hasProperty l (← toPropertyKey (callFunction fuel) x)))
    | .binary op lhs rhs => do
      let x ← evalExpr fuel env lhs
      let y ← evalExpr fuel env rhs
      binaryOp (callFunction fuel) op x y
    | .logical op lhs rhs => do
      let x ← evalExpr fuel env lhs
      match op with
      | .and => if toBoolean x then evalExpr fuel env rhs else pure x
      | .or => if toBoolean x then pure x else evalExpr fuel env rhs
      | .nullish => if x matches .undefined | .null then evalExpr fuel env rhs else pure x
    | .cond test cons alt => do
      if toBoolean (← evalExpr fuel env test) then evalExpr fuel env cons
      else evalExpr fuel env alt
    | .assign none target value => do
      if target.isPattern then
        -- Destructuring assignment (§13.15.2, steps 2 to 6).
        let v ← evalExpr fuel env value
        destructure fuel env target v
        pure v
      else
        -- Simple assignment (§13.15.2, step 1): the target's reference, then the value, then
        -- PutValue.
        let r ← evalRef fuel env target
        let v ← match target with
          | .ident x => evalNamed fuel env value (ofString x)
          | _ => evalExpr fuel env value
        putRef fuel env r v
        pure v
    | .assign (some op) target value => do
      let r ← evalRef fuel env target
      let (r, old) ← getRef fuel env r
      let v ← evalExpr fuel env value
      let result ← binaryOp (callFunction fuel) op old v
      putRef fuel env r result
      pure result
    | .update increment pre target => do
      let r ← evalRef fuel env target
      let (r, old) ← getRef fuel env r
      let oldN ← toNumber (callFunction fuel) old
      let newN := if increment then Number.add oldN (.ofNat 1) else Number.sub oldN (.ofNat 1)
      putRef fuel env r (.number newN)
      pure (.number (if pre then newN else oldN))
    | .member obj name => do
      let b ← evalExpr fuel env obj
      getMember (callFunction fuel) b (.string (ofString name))
    | .index obj key => do
      let b ← evalExpr fuel env obj
      let k ← evalExpr fuel env key
      getMember (callFunction fuel) b k
    | .superMember _ | .superIndex _ | .optionalChain _ _ => do
      let r ← evalRef fuel env e
      pure (← getRef fuel env r).2
    | .call callee args => do
      -- §13.3.6.1 and EvaluateCall (§13.3.6.2).
      let r ← evalRef fuel env callee
      let (r, f) ← getRef fuel env r
      let argv ← evalArgs fuel env args
      unless ← isCallable f do throwError .type "Value is not a function"
      callFunction fuel f r.thisValue argv
    | .new callee args => do
      -- EvaluateNew (§13.3.5.1.1).
      let f ← evalExpr fuel env callee
      let argv ← evalArgs fuel env args
      unless ← isConstructor f do throwError .type "Value is not a constructor"
      construct fuel f argv f
    | .superCall args => do
      -- §13.3.7.1, with GetNewTarget (§9.4.5) and GetSuperConstructor (§13.3.7.2).
      let (thisEnv, b) ← getThisEnvironment env
      let some active := b.functionObject | unsupported "super() outside a constructor"
      let func : Value := match (← getObj active).proto with
        | some p => .object p
        | none => .null
      let argv ← evalArgs fuel env args
      unless ← isConstructor func do throwError .type "Super constructor is not a constructor"
      let result ← construct fuel func argv b.newTarget
      bindThisValue thisEnv result
      let .object r := result | unsupported "a constructor that returned a non-object"
      initializeInstanceElements fuel r active
      pure result
    | .seq first second => do
      let _ ← evalExpr fuel env first
      evalExpr fuel env second
    | .yield _ | .yieldStar _ | .await _ =>
      unsupported "yield or await outside the body of a generator, async function or module"
termination_by structural fuel => fuel

/-- NamedEvaluation (§8.4.5): an anonymous function or class definition gets the given name
(IsAnonymousFunctionDefinition, §8.4.3). -/
def evalNamed : Nat → EnvLoc → Expr → JSString → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, e, name =>
    match e with
    | .function f@(.mk none _ _ _ _) => makeClosure f env name
    | .class none c => evalClass fuel env none name c
    | _ => evalExpr fuel env e
termination_by structural fuel => fuel

/-- The elements of an array literal, holes as `none` (ArrayAccumulation, §13.2.4.1). -/
def evalElems : Nat → EnvLoc → List ArrayElem → M (List (Option Value))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, _, [] => pure []
  | fuel + 1, env, el :: rest => do
    let first ← match el with
      | .expr e => do pure [some (← evalExpr fuel env e)]
      | .spread e => do
        let r ← getIterator (callFunction fuel) (← evalExpr fuel env e)
        pure ((← iteratorToList fuel (callFunction fuel) r).map some)
      | .hole => pure [none]
    pure (first ++ (← evalElems fuel env rest))
termination_by structural fuel => fuel

/-- The values of an argument list (ArgumentListEvaluation, §13.3.8.1). -/
def evalArgs : Nat → EnvLoc → List ArrayElem → M (List Value)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, args => do
    let vals ← evalElems fuel env args
    pure (vals.map (·.getD .undefined))
termination_by structural fuel => fuel

/-- A property name of an object literal, class or pattern (§13.2.5.4). -/
def evalPropName : Nat → EnvLoc → PropName → M PropertyKey
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, n =>
    match n with
    | .lit k => pure k
    | .computed e => do toPropertyKey (callFunction fuel) (← evalExpr fuel env e)
termination_by structural fuel => fuel

/-- The evaluation of an expression to a reference (§13.1.3, §13.3.2.1, §13.3.7.1, §13.3.9.1),
or to its value when it is not one. -/
def evalRef : Nat → EnvLoc → Expr → M Ref
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .ident x => pure (.binding x)
    | .member obj name => do
      let b ← evalExpr fuel env obj
      pure (.prop b (.string (ofString name)) b)
    | .index obj key => do
      let b ← evalExpr fuel env obj
      pure (.prop b (← evalExpr fuel env key) b)
    | .superMember name => do
      -- MakeSuperPropertyReference (§13.3.7.3).
      let (_, b) ← getThisEnvironment env
      let actualThis ← b.get
      pure (.prop (← getSuperBase b) (.string (ofString name)) actualThis)
    | .superIndex key => do
      let (_, b) ← getThisEnvironment env
      let actualThis ← b.get
      let k ← evalExpr fuel env key
      pure (.prop (← getSuperBase b) k actualThis)
    | .optionalChain base chain => do
      -- §13.3.9.1.
      let r ← evalRef fuel env base
      let (r, v) ← getRef fuel env r
      if v matches .undefined | .null then return .value .undefined
      evalChain fuel env v r chain
    | _ => do pure (.value (← evalExpr fuel env e))
termination_by structural fuel => fuel

/-- ChainEvaluation (§13.3.9.2) of the links of an optional chain, from the value and reference
of what precedes them. -/
def evalChain : Nat → EnvLoc → Value → Ref → List ChainLink → M Ref
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, r, [] => pure r
  | fuel + 1, env, v, r, link :: rest => do
    let r' ← match link with
      | .member name => pure (.prop v (.string (ofString name)) v)
      | .index key => do pure (.prop v (← evalExpr fuel env key) v)
      | .call args => do
        let argv ← evalArgs fuel env args
        unless ← isCallable v do throwError .type "Value is not a function"
        pure (.value (← callFunction fuel v r.thisValue argv))
    if rest.isEmpty then return r'
    let (r', v') ← getRef fuel env r'
    evalChain fuel env v' r' rest
termination_by structural fuel => fuel

/-- GetValue (§6.2.5.5), with the reference whose key is now converted, so that PutValue does
not convert it again. -/
def getRef : Nat → EnvLoc → Ref → M (Ref × Value)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, r =>
    match r with
    | .binding x => do pure (r, ← getBinding env x)
    | .prop base key thisValue => do
      if base matches .undefined | .null then
        throwError .type s!"Cannot read properties of {describe base}"
      let k ← toPropertyKey (callFunction fuel) key
      pure (.prop base k.toValue thisValue, ← getPropOf (callFunction fuel) base k thisValue)
    | .value v => pure (r, v)
termination_by structural fuel => fuel

/-- PutValue (§6.2.5.6), in strict mode. -/
def putRef : Nat → EnvLoc → Ref → Value → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, r, v =>
    match r with
    | .binding x => setBinding env x v
    | .prop base key thisValue => do
      if base matches .undefined | .null then
        throwError .type s!"Cannot set properties of {describe base}"
      putV (callFunction fuel) base (← toPropertyKey (callFunction fuel) key) v thisValue
    | .value _ => throwError .reference "Invalid assignment target"
termination_by structural fuel => fuel

/-- [[Call]] of a function object (§10.2.1, §10.3.1). -/
def callFunction : Nat → Value → Value → List Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, f, thisV, args => do
    let .object l := f | throwError .type "Value is not a function"
    match (← getObj l).kind with
    | .closure c =>
      if c.kind matches .classConstructor .. then
        throwError .type "Class constructor cannot be invoked without 'new'"
      let fenv ← newFunctionEnv l c (some thisV) .undefined
      evalBody fuel c fenv args
    | .builtin name =>
      match findBuiltin name with
      | some b => b.call fuel (callFunction fuel) thisV args
      | none => unsupported s!"the built-in {name}"
    | .builtinClosure bc =>
      match bc, args with
      | .construct, ctor :: rest => do
        unless ← isConstructor ctor do throwError .type "Value is not a constructor"
        construct fuel ctor rest ctor
      | .isConstructor, _ => do pure (.bool (← isConstructor (arg args 0)))
      | .generatorResume type, _ => generatorResume fuel thisV type (arg args 0)
      | .awaitResume context type, _ => do
        -- The closures of Await (§27.7.5.3, steps 3 and 5): resume the async evaluation with the
        -- normal or throw completion of the argument.
        let .asyncContext _ (some k) := (← getObj context).kind
          | unsupported "resuming an async evaluation that is not suspended"
        asyncRun fuel context (.resume type (arg args 0)) k
        pure .undefined
      | .asyncModuleFulfilled m, _ => do
        asyncModuleExecutionFulfilled fuel m
        pure .undefined
      | .asyncModuleRejected m, _ => do
        asyncModuleExecutionRejected fuel m (arg args 0)
        pure .undefined
      | _, _ => Builtins.Promise.callClosure (callFunction fuel) l bc args
    | _ => throwError .type "Value is not a function"
termination_by structural fuel => fuel

/-- OrdinaryCallEvaluateBody (§10.2.1.4) in the function's new environment: EvaluateBody of a
FunctionBody (§10.2.1.3) with FunctionDeclarationInstantiation, the value of the return
completion, `undefined` when the body completes normally; EvaluateGeneratorBody (§15.5.2), the
new generator object; EvaluateAsyncFunctionBody and EvaluateAsyncConciseBody (§15.8.4, §15.9.4),
the promise of the body's completion. -/
def evalBody : Nat → Closure → EnvLoc → List Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, c, fenv, args => do
    match c.kind, c.code with
    | .generator, .function (.mk _ _ _ body _) =>
      let venv ← instantiateFunction fuel c fenv args
      let some { functionObject := some f, .. } := (← getEnv fenv).thisBinding
        | unsupported "a generator without a function environment"
      let proto ← getPrototypeFromConstructor (callFunction fuel) f (← intrinsics).generatorPrototype
      -- GeneratorStart (§27.5.3.1): the generator is suspended at the start of its body.
      let g ← allocObj { kind := .generatorObject (.suspendedStart venv body), proto := some proto }
      pure (.object g)
    | .async, .function (.mk _ _ _ body _) | .asyncArrow, .function (.mk _ _ _ body _) =>
      let capability ← Builtins.Promise.newIntrinsicPromiseCapability
      match ← Builtins.Promise.catchThrow (instantiateFunction fuel c fenv args) with
      | .error v => let _ ← callValue (callFunction fuel) capability.reject .undefined [v]
      | .ok venv =>
        -- AsyncFunctionStart (§27.7.5.1) and AsyncBlockStart (§27.7.5.2).
        let context ← allocObj { kind := .asyncContext capability none, proto := none }
        asyncRun fuel context (.stmts venv body) []
      pure capability.promise
    | _, .function (.mk _ _ _ body _) =>
      let venv ← instantiateFunction fuel c fenv args
      match ← evalStmts fuel venv body with
      | .ret v => pure v
      | _ => pure .undefined
    | _, .fieldInitializer init name =>
      -- EvaluateBody of an Initializer (§10.2.1.3).
      evalNamed fuel fenv init (← functionName name)
    | _, .defaultConstructor => unsupported "the body of a default constructor"
termination_by structural fuel => fuel

/-- FunctionDeclarationInstantiation (§10.2.11), steps 15 to 36, strict mode: binds the
parameters and declares the body's variables, lexical declarations and functions; the result is
the environment the body runs in. -/
def instantiateFunction : Nat → Closure → EnvLoc → List Value → M EnvLoc
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, c, fenv, args => do
    let .function (.mk _ params rest body _) := c.code | unsupported "instantiating a function without a body"
    let paramNames := (params ++ rest.toList).flatMap (·.boundNames)
    let hasParameterExpressions := (params ++ rest.toList).any (·.containsExpression)
    let bodyNames := (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)
    let argumentsNeeded := !(c.kind matches .arrow | .asyncArrow) && !paramNames.contains "arguments" &&
      (hasParameterExpressions || !bodyNames.contains "arguments")
    if argumentsNeeded then
      let arguments ← createUnmappedArgumentsObject args
      declare fenv "arguments" false (some (.object arguments))
    for x in paramNames do declare fenv x true none
    bindParams fuel fenv params rest args
    -- With parameter expressions, the body's declarations get their own environment, a `var`
    -- named like a parameter starting with the parameter's value (steps 27 and 28).
    let venv ← if hasParameterExpressions then allocEnv { outer := some fenv } else pure fenv
    for x in varNames body do
      let initial ← if hasParameterExpressions && (paramNames.contains x || (x == "arguments" && argumentsNeeded)) then getBinding fenv x
        else pure .undefined
      declare venv x true (some initial)
    instantiateLexical venv body
    pure venv
termination_by structural fuel => fuel

/-- Binds the parameters to the arguments (IteratorBindingInitialization of the formal
parameters, §15.1.4, with the argument list as the iterated list). -/
def bindParams : Nat → EnvLoc → List Pattern → Option Pattern → List Value → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, params, rest, args => do
    match params, args with
    | [], _ =>
      if let some r := rest then
        bindPattern fuel env .init r (.object (← allocArray args))
    | p :: ps, a :: as => do
      bindPattern fuel env .init p a
      bindParams fuel env ps rest as
    | p :: ps, [] => do
      bindPattern fuel env .init p .undefined
      bindParams fuel env ps rest []
termination_by structural fuel => fuel

/-- [[Construct]] (§10.2.2, §10.3.2) with the arguments and the new.target, for function
objects that are constructors; the default constructors of classes follow §15.7.14, step 14.a. -/
def construct : Nat → Value → List Value → Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, f, args, newTarget => do
    let .object l := f | throwError .type "Value is not a constructor"
    match (← getObj l).kind with
    | .closure c =>
      match c.kind, c.code with
      | .arrow, _ | .method, _ | .generator, _ | .async, _ | .asyncArrow, _ =>
        throwError .type "Value is not a constructor"
      | .classConstructor .derived _, .defaultConstructor =>
        -- Step 14.a.iv: construct the parent with the same new.target.
        let func : Value := match (← getObj l).proto with
          | some p => .object p
          | none => .null
        unless ← isConstructor func do throwError .type "Super constructor is not a constructor"
        let result ← construct fuel func args newTarget
        let .object r := result | unsupported "a constructor that returned a non-object"
        initializeInstanceElements fuel r l
        pure result
      | .classConstructor .derived _, _ =>
        let fenv ← newFunctionEnv l c none newTarget
        let result ← evalBody fuel c fenv args
        -- Steps 12 to 17.
        if result matches .object _ then return result
        unless result matches .undefined do
          throwError .type "Derived constructors may only return object or undefined"
        let some b := (← getEnv fenv).thisBinding | unsupported "a constructor without a this binding"
        b.get
      | _, code =>
        -- A base constructor (step 3); for a default constructor, step 14.a.v.
        let thisArgument ← ordinaryCreateFromConstructor (callFunction fuel) newTarget
        if code matches .defaultConstructor then
          initializeInstanceElements fuel thisArgument l
          return .object thisArgument
        let fenv ← newFunctionEnv l c (some (.object thisArgument)) newTarget
        initializeInstanceElements fuel thisArgument l
        let result ← evalBody fuel c fenv args
        pure (if result matches .object _ then result else .object thisArgument)
    | .builtin name =>
      match (findBuiltin name).bind (·.construct), newTarget with
      | some c, .object nt => c fuel (callFunction fuel) args nt
      | _, _ => throwError .type "Value is not a constructor"
    | _ => throwError .type "Value is not a constructor"
termination_by structural fuel => fuel

/-- InitializeInstanceElements (§7.3.33): defines the fields of the constructor `ctor` on `o`,
in order. -/
def initializeInstanceElements : Nat → Loc → Loc → M Unit
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, o, ctor => do
    let .closure c := (← getObj ctor).kind | pure ()
    let .classConstructor _ fields := c.kind | pure ()
    for field in fields do defineField fuel o field
termination_by structural fuel => fuel

/-- DefineField (§7.3.32). -/
def defineField : Nat → Loc → ClassField → M Unit
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, receiver, field => do
    let initValue ← match field.initializer with
      | some i => callFunction fuel (.object i) (.object receiver) []
      | none => pure .undefined
    createDataPropertyOrThrow (callFunction fuel) receiver field.name initValue
termination_by structural fuel => fuel

/-- MethodDefinitionEvaluation (§15.4.5) with DefineMethod (§15.4.4) and DefineMethodProperty
(§10.2.8): defines a method, getter or setter on `object`, its home object. -/
def evalMethodDefinition : Nat → EnvLoc → Loc → MethodKind → PropName → Function → Bool → M Unit
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, object, kind, key, f, enumerable => do
    let propKey ← evalPropName fuel env key
    let name ← functionName propKey
    let .mk _ params _ _ fkind := f
    -- Generator and async methods (§15.5.5, §15.8.5) are methods, not getters or setters.
    let closureKind : ClosureKind ← match kind, fkind with
      | _, .method => pure .method
      | .method, .generatorMethod => pure .generator
      | .method, .asyncMethod => pure .async
      | _, _ => unsupported "a method definition whose function is not a method"
    let c : Closure := { code := .function f, env, kind := closureKind, homeObject := some object }
    let proto ← functionPrototypeOf closureKind
    match kind with
    | .method =>
      let closure ← ordinaryFunctionCreate proto c (expectedArgumentCount params) name
      if closureKind matches .generator then makeGeneratorPrototype closure
      definePropertyOrThrow (callFunction fuel) object propKey
        { value := some (.object closure), writable := some true,
          enumerable := some enumerable, configurable := some true }
    | .get =>
      let closure ← ordinaryFunctionCreate proto c 0 (ofString "get " ++ name)
      definePropertyOrThrow (callFunction fuel) object propKey
        { get := some (.object closure), enumerable := some enumerable, configurable := some true }
    | .set =>
      let closure ← ordinaryFunctionCreate proto c (expectedArgumentCount params) (ofString "set " ++ name)
      definePropertyOrThrow (callFunction fuel) object propKey
        { set := some (.object closure), enumerable := some enumerable, configurable := some true }
termination_by structural fuel => fuel

/-- ClassDefinitionEvaluation (§15.7.14) with the class binding and the class name. -/
def evalClass : Nat → EnvLoc → Option String → JSString → Class → M Value
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, binding, className, .mk heritage ctor elems => do
    let i ← intrinsics
    -- Steps 1 to 3.
    let classEnv ← allocEnv { outer := some env }
    if let some x := binding then declare classEnv x false none
    -- Steps 7 and 8.
    let (protoParent, constructorParent) ← match heritage with
      | none => pure (some i.objectPrototype, i.functionPrototype)
      | some h => do
        let superclass ← evalExpr fuel classEnv h
        match superclass with
        | .null => pure (none, i.functionPrototype)
        | .object sc =>
          unless ← isConstructor superclass do
            throwError .type "Class extends value is not a constructor or null"
          match ← getProp (callFunction fuel) sc (ofString "prototype") with
          | .object p => do checkPrototype p; pure (some p, sc)
          | .null => pure (none, sc)
          | _ => throwError .type "Class extends value does not have valid prototype property"
        | _ => throwError .type "Class extends value is not a constructor or null"
    -- Step 9.
    let proto ← ordinaryObjectCreate protoParent
    -- Steps 14, 15 and 17.
    let ctorKind : ConstructorKind := if heritage.isSome then .derived else .base
    let (code, length, homeObject) := match ctor with
      | some f@(.mk _ params _ _ _) => (Code.function f, expectedArgumentCount params, some proto)
      | none => (Code.defaultConstructor, 0, none)
    if let some (.mk _ _ _ _ fkind) := ctor then
      unless fkind = .classConstructor do unsupported "a class whose constructor is not a class constructor"
    let F ← ordinaryFunctionCreate constructorParent
      { code, env := classEnv, kind := .classConstructor ctorKind [], homeObject } length className
    -- Steps 16 and 18.
    definePropertyOrThrow (callFunction fuel) F (ofString "prototype")
      { value := some (.object proto), writable := some false,
        enumerable := some false, configurable := some false }
    definePropertyOrThrow (callFunction fuel) proto (ofString "constructor")
      { value := some (.object F), writable := some true,
        enumerable := some false, configurable := some true }
    -- Step 25.
    let (instanceFields, staticFields) ← evalClassElems fuel classEnv proto F elems
    -- Steps 27 and 29.
    if let some x := binding then initializeBinding classEnv x (.object F)
    modifyObj F fun o => match o.kind with
      | .closure c => { o with kind := .closure { c with kind := .classConstructor ctorKind instanceFields } }
      | _ => o
    -- Step 31.
    for field in staticFields do defineField fuel F field
    pure (.object F)
termination_by structural fuel => fuel

/-- ClassElementEvaluation (§15.7.13) of the elements of a class body in order, with
ClassFieldDefinitionEvaluation (§15.7.10): the instance fields and the static fields. -/
def evalClassElems : Nat → EnvLoc → Loc → Loc → List ClassElem →
    M (List ClassField × List ClassField)
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, _, [] => pure ([], [])
  | fuel + 1, env, proto, F, el :: rest => do
    let first : List ClassField × List ClassField ← match el with
      | .method static kind key f => do
        evalMethodDefinition fuel env (if static then F else proto) kind key f false
        pure ([], [])
      | .field static key init => do
        let name ← evalPropName fuel env key
        let initializer ← match init with
          | some e => do
            let c : Closure :=
              { code := .fieldInitializer e name, env, kind := .method,
                homeObject := some (if static then F else proto) }
            pure (some (← ordinaryFunctionCreate (← intrinsics).functionPrototype c 0 (ofString "")))
          | none => pure none
        let field : ClassField := { name, initializer }
        pure (if static then ([], [field]) else ([field], []))
    let (inst, stat) ← evalClassElems fuel env proto F rest
    pure (first.1 ++ inst, first.2 ++ stat)
termination_by structural fuel => fuel

/-- DestructuringAssignmentEvaluation (§13.15.5.2) of the assignment pattern that an array or
object literal covers. -/
def destructure : Nat → EnvLoc → Expr → Value → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, pattern, v => do
    match pattern with
    | .object props =>
      if v matches .undefined | .null then
        throwError .type s!"Cannot destructure {describe v}"
      assignProps fuel env props v []
    | .array elems =>
      let r ← getIterator (callFunction fuel) v
      let done ← assignElems fuel env elems r false
      unless done do iteratorClose (callFunction fuel) r
    | _ => unsupported "an assignment pattern other than an array or object literal"
termination_by structural fuel => fuel

/-- IteratorDestructuringAssignmentEvaluation (§13.15.5.5) of the elements of an array
assignment pattern, with the iterator and its [[Done]]; the result is [[Done]] at the end. A
throw completion of an element closes the iterator unless it is done. -/
def assignElems : Nat → EnvLoc → List ArrayElem → IteratorRecord → Bool → M Bool
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _, done => pure done
  | fuel + 1, env, el :: rest, r, done => do
    let call := callFunction fuel
    match el with
    | .hole =>
      let done ← skipUnlessDone call r done
      assignElems fuel env rest r done
    | .expr e =>
      let (target, dflt) := e.splitDefault
      let lRef ← closeUnlessDone call r done do
        if target.isPattern then pure none else some <$> evalRef fuel env target
      let (x, done) ← stepUnlessDone call r done
      closeUnlessDone call r done (assignTarget fuel env target dflt lRef x)
      assignElems fuel env rest r done
    | .spread target =>
      let lRef ← closeUnlessDone call r done do
        if target.isPattern then pure none else some <$> evalRef fuel env target
      let vals ← if done then pure [] else iteratorToList fuel call r
      assignTarget fuel env target none lRef (.object (← allocArray vals))
      pure true
termination_by structural fuel => fuel

/-- PropertyDestructuringAssignmentEvaluation (§13.15.5.3), KeyedDestructuringAssignmentEvaluation
(§13.15.5.6) and RestDestructuringAssignmentEvaluation (§13.15.5.4) of the properties of an
object assignment pattern, with the keys destructured so far. -/
def assignProps : Nat → EnvLoc → List PropDef → Value → List PropertyKey → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _, _ => pure ()
  | fuel + 1, env, p :: rest, v, excluded => do
    match p with
    | .init key e =>
      let name ← evalPropName fuel env key
      let (target, dflt) := e.splitDefault
      let lRef ← if target.isPattern then pure none else some <$> evalRef fuel env target
      let x ← getV (callFunction fuel) v name
      assignTarget fuel env target dflt lRef x
      assignProps fuel env rest v (excluded ++ [name])
    | .spread target =>
      let lRef ← evalRef fuel env target
      let restObj ← allocOrdinary
      copyDataProperties (callFunction fuel) restObj v excluded
      putRef fuel env lRef (.object restObj)
    | .method .. => unsupported "a method in an assignment pattern"
termination_by structural fuel => fuel

/-- The end of AssignmentElement and KeyedDestructuringAssignmentEvaluation (§13.15.5.5,
§13.15.5.6, steps 3 to 6): the default value when the value is undefined, then PutValue on the
target's reference evaluated before, or the nested pattern's destructuring. -/
def assignTarget : Nat → EnvLoc → Expr → Option Expr → Option Ref → Value → M Unit
  | 0, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, target, dflt, lRef, x => do
    let v ← match dflt, x with
      | some d, .undefined =>
        match target with
        | .ident name => evalNamed fuel env d (ofString name)
        | _ => evalExpr fuel env d
      | _, _ => pure x
    match lRef with
    | some r => putRef fuel env r v
    | none => destructure fuel env target v
termination_by structural fuel => fuel

/-- BindingInitialization and IteratorBindingInitialization (§8.6.2, §8.6.3), and destructuring
assignment for patterns of names (§13.15.5). -/
def bindPattern : Nat → EnvLoc → BindMode → Pattern → Value → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, mode, p, v =>
    match p with
    | .ident x =>
      match mode with
      | .init => initializeBinding env x v
      | .assign => setBinding env x v
    | .default p dflt => do
      let v ← if v matches .undefined then evalNamed fuel env dflt p.name else pure v
      bindPattern fuel env mode p v
    | .array elems rest => do
      -- BindingInitialization (§8.6.2) of an array pattern: the iterator is closed at the end,
      -- or at a throw completion of an element, unless it is done.
      let call := callFunction fuel
      let r ← getIterator call v
      let mut done := false
      for el in elems do
        match el with
        | none => done ← skipUnlessDone call r done
        | some q =>
          let (x, done') ← stepUnlessDone call r done
          done := done'
          closeUnlessDone call r done (bindPattern fuel env mode q x)
      if let some p := rest then
        let vals ← if done then pure [] else iteratorToList fuel call r
        done := true
        bindPattern fuel env mode p (.object (← allocArray vals))
      unless done do iteratorClose call r
    | .object props rest => do
      if v matches .undefined | .null then
        throwError .type s!"Cannot destructure {describe v}"
      let mut used : List PropertyKey := []
      for (key, q) in props do
        let k ← evalPropName fuel env key
        used := used ++ [k]
        bindPattern fuel env mode q (← getV (callFunction fuel) v k)
      if let some r := rest then
        let target ← allocOrdinary
        copyDataProperties (callFunction fuel) target v used
        bindPattern fuel env mode (.ident r) (.object target)
termination_by structural fuel => fuel

/-- The evaluation of a statement (§14). -/
def evalStmt : Nat → EnvLoc → Stmt → M Completion
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, s => evalLabeled fuel env [] s
termination_by structural fuel => fuel

/-- LabelledEvaluation (§14.13.4): a statement with the labels that directly precede it, which
`continue` may target if it is a loop. -/
def evalLabeled : Nat → EnvLoc → List String → Stmt → M Completion
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, s =>
    match s with
    | .labeled l body => do
      match ← evalLabeled fuel env (labels ++ [l]) body with
      | .brk (some l') => pure (if l' = l then .normal else .brk (some l'))
      | c => pure c
    | .expr e => do let _ ← evalExpr fuel env e; pure .normal
    | .decl kind decls => do evalDecls fuel env kind decls; pure .normal
    | .funDecl _ _ | .empty => pure .normal
    | .classDecl x c => do
      -- BindingClassDeclarationEvaluation (§15.7.15).
      initializeBinding env x (← evalClass fuel env (some x) (ofString x) c)
      pure .normal
    | .block body => do
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv body
      evalStmts fuel benv body
    | .if test cons alt => do
      if toBoolean (← evalExpr fuel env test) then evalStmt fuel env cons
      else match alt with
        | some a => evalStmt fuel env a
        | none => pure .normal
    | .while test body => evalWhile fuel env labels test body
    | .doWhile body test => evalDoWhile fuel env labels body test
    | .for init test update body => do
      match init with
      | some (.decl .var decls) =>
        evalDecls fuel env .var decls
        evalFor fuel env labels [] test update body
      | some (.decl kind decls) =>
        -- ForLoopEvaluation (§14.7.4.2): the declarations get their own environment, copied
        -- for each iteration when they are `let`.
        let loopEnv ← allocEnv { outer := some env }
        let names := decls.flatMap (·.1.boundNames)
        for x in names do declare loopEnv x (kind = .let) none
        evalDecls fuel loopEnv kind decls
        evalFor fuel loopEnv labels (if kind = .let then names else []) test update body
      | some (.expr e) => do
        let _ ← evalExpr fuel env e
        evalFor fuel env labels [] test update body
      | none => evalFor fuel env labels [] test update body
    | .forOf kind target iterable body => do
      -- ForIn/OfHeadEvaluation (§14.7.5.6): the iterable is evaluated with the loop's names in
      -- their temporal dead zone.
      let names := target.boundNames
      let headEnv ← if kind matches some .let | some .const then do
          let tdz ← allocEnv { outer := some env }
          for x in names do declare tdz x true none
          pure tdz
        else pure env
      let r ← getIterator (callFunction fuel) (← evalExpr fuel headEnv iterable)
      evalForOf fuel env labels kind target r body
    | .return arg => do
      match arg with
      | some e => pure (.ret (← evalExpr fuel env e))
      | none => pure (.ret .undefined)
    | .break label => pure (.brk label)
    | .continue label => pure (.cont label)
    | .throw arg => do throw (.throw (← evalExpr fuel env arg))
    | .try block handler finalizer => do
      let r ← tryCatch (do pure (Except.ok (← evalBlock fuel env block))) fun
        | .throw v => pure (Except.error v)
        | a => throw a
      let r ← match r, handler with
        | .error v, some (param, hbody) =>
          tryCatch (do pure (Except.ok (← evalCatch fuel env param hbody v))) fun
            | .throw v => pure (Except.error v)
            | a => throw a
        | r, _ => pure r
      match finalizer with
      | none => match r with
        | .ok c => pure c
        | .error v => throw (.throw v)
      | some fbody =>
        match ← evalBlock fuel env fbody with
        | .normal => match r with
          | .ok c => pure c
          | .error v => throw (.throw v)
        | c => pure c
    | .switch disc cases => do
      let v ← evalExpr fuel env disc
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv (cases.flatMap fun (c : Option Expr × List Stmt) => c.2)
      exitBreakable <$> evalSwitch fuel benv v cases
termination_by structural fuel => fuel

/-- A block's statements in a new declarative environment (§14.2.2). -/
def evalBlock : Nat → EnvLoc → List Stmt → M Completion
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, body => do
    let benv ← allocEnv { outer := some env }
    instantiateLexical benv body
    evalStmts fuel benv body
termination_by structural fuel => fuel

/-- A `catch` clause with the thrown value (CatchClauseEvaluation, §14.15.2). -/
def evalCatch : Nat → EnvLoc → Option Pattern → List Stmt → Value → M Completion
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, param, body, v => do
    let cenv ← allocEnv { outer := some env }
    if let some p := param then
      for x in p.boundNames do declare cenv x true none
      bindPattern fuel cenv .init p v
    evalBlock fuel cenv body
termination_by structural fuel => fuel

/-- The declarations of a `var`, `let` or `const` statement (§14.3.1.2, §14.3.2.1). -/
def evalDecls : Nat → EnvLoc → DeclKind → List (Pattern × Option Expr) → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, [] => pure ()
  | fuel + 1, env, kind, (p, init) :: rest => do
    let mode := if kind = .var then BindMode.assign else .init
    match init with
    | some e => bindPattern fuel env mode p (← evalNamed fuel env e p.name)
    | none => if kind ≠ .var then bindPattern fuel env mode p .undefined
    evalDecls fuel env kind rest
termination_by structural fuel => fuel

/-- A statement list (§14.2.2): the first completion other than normal ends it. -/
def evalStmts : Nat → EnvLoc → List Stmt → M Completion
  | 0, _, _ => throw .outOfFuel
  | _ + 1, _, [] => pure .normal
  | fuel + 1, env, s :: rest => do
    match ← evalStmt fuel env s with
    | .normal => evalStmts fuel env rest
    | c => pure c
termination_by structural fuel => fuel

/-- `while` (§14.7.3.2). -/
def evalWhile : Nat → EnvLoc → List String → Expr → Stmt → M Completion
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, test, body => do
    if !toBoolean (← evalExpr fuel env test) then return .normal
    let c ← evalStmt fuel env body
    if !loopContinues c labels then return exitBreakable c
    evalWhile fuel env labels test body
termination_by structural fuel => fuel

/-- `do … while` (§14.7.2.2). -/
def evalDoWhile : Nat → EnvLoc → List String → Stmt → Expr → M Completion
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, body, test => do
    let c ← evalStmt fuel env body
    if !loopContinues c labels then return exitBreakable c
    if !toBoolean (← evalExpr fuel env test) then return .normal
    evalDoWhile fuel env labels body test
termination_by structural fuel => fuel

/-- CreatePerIterationEnvironment (§14.7.4.4) followed by ForBodyEvaluation (§14.7.4.3). -/
def evalFor : Nat → EnvLoc → List String → List String → Option Expr → Option Expr → Stmt →
    M Completion
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, perIteration, test, update, body => do
    let env ← perIterationEnv env perIteration
    forBody fuel env labels perIteration test update body
termination_by structural fuel => fuel

/-- One iteration of ForBodyEvaluation (§14.7.4.3), in the iteration's environment. -/
def forBody : Nat → EnvLoc → List String → List String → Option Expr → Option Expr → Stmt →
    M Completion
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, perIteration, test, update, body => do
    if let some t := test then
      if !toBoolean (← evalExpr fuel env t) then return .normal
    let c ← evalStmt fuel env body
    if !loopContinues c labels then return exitBreakable c
    let env ← perIterationEnv env perIteration
    if let some u := update then
      let _ ← evalExpr fuel env u
    forBody fuel env labels perIteration test update body
termination_by structural fuel => fuel

/-- ForIn/OfBodyEvaluation (§14.7.5.7) with iterationKind iterate: an abrupt completion of the
binding or the body other than `continue` of this loop closes the iterator. -/
def evalForOf : Nat → EnvLoc → List String → Option DeclKind → Pattern → IteratorRecord → Stmt →
    M Completion
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, kind, target, r, body => do
    let call := callFunction fuel
    let some v ← iteratorStepValue call r | return .normal
    let ienv ← closeIfAbrupt call r do
      match kind with
      | some .let | some .const =>
        let ienv ← allocEnv { outer := some env }
        for x in target.boundNames do declare ienv x (kind = some .let) none
        bindPattern fuel ienv .init target v
        pure ienv
      | _ =>
        bindPattern fuel env .assign target v
        pure env
    let c ← closeIfAbrupt call r (evalStmt fuel ienv body)
    if !loopContinues c labels then
      iteratorClose call r
      return exitBreakable c
    evalForOf fuel env labels kind target r body
termination_by structural fuel => fuel

/-- CaseBlockEvaluation (§14.12.2): the clauses before the default clause are tried first, then
those after it, then the default clause, falling through from the selected clause. -/
def evalSwitch : Nat → EnvLoc → Value → List (Option Expr × List Stmt) → M Completion
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, v, cases => do
    let i? ← selectCase fuel env v cases
    let start := match i? with
      | some i => some i
      | none => cases.findIdx? fun (c : Option Expr × List Stmt) => c.1.isNone
    match start with
    | none => pure .normal
    | some i => evalStmts fuel env ((cases.drop i).flatMap fun (c : Option Expr × List Stmt) => c.2)
termination_by structural fuel => fuel

/-- The index of the first case clause whose test strictly equals `v`, evaluating the tests in
order and skipping the default clause (CaseClauseIsSelected, §14.12.3). -/
def selectCase : Nat → EnvLoc → Value → List (Option Expr × List Stmt) → M (Option Nat)
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, [] => pure none
  | fuel + 1, env, v, (test, _) :: rest => do
    match test with
    | some t =>
      if isStrictlyEqual v (← evalExpr fuel env t) then return some 0
      pure ((· + 1) <$> (← selectCase fuel env v rest))
    | none => pure ((· + 1) <$> (← selectCase fuel env v rest))
termination_by structural fuel => fuel


/-- Runs the machine until the body suspends or ends. -/
def runMachine : Nat → Coroutine → Ctrl → List Frame → M Suspension
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, co, ctrl, k => do
    match ← machineStep fuel co ctrl k with
    | .next ctrl k => runMachine fuel co ctrl k
    | .stop s => pure s
termination_by structural fuel => fuel

/-- One step of the machine: a throw completion of the step goes to the continuation in which
the step's evaluation happens. -/
def machineStep : Nat → Coroutine → Ctrl → List Frame → M Step
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, co, ctrl, k =>
    match ctrl, k with
    | .expr env e, k => orThrow k (stepExpr fuel env e k)
    | .stmt env labels s, k => orThrow k (stepStmt fuel env labels s k)
    | .value v, f :: rest => orThrow rest (frameValue fuel co f v rest)
    | .complete c, f :: rest => orThrow rest (frameComplete fuel f c rest)
    | .throw v, f :: rest => orThrow rest (frameThrow fuel f v rest)
    | .complete .normal, [] => pure (.stop (.returned .undefined))
    | .complete (.ret v), [] => pure (.stop (.returned v))
    | .throw v, [] => pure (.stop (.threw v))
    | .complete _, [] => unsupported "a break or continue completion of a body"
    | .value _, [] => unsupported "a value at the end of a body"
    | ctrl, k => orThrow k (stepList fuel ctrl k)
termination_by structural fuel => fuel

/-- The evaluation of an expression that may suspend: one that does not is evaluated at once;
otherwise its first subexpression to evaluate, with a frame for the rest. -/
def stepExpr : Nat → EnvLoc → Expr → List Frame → M Step
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, e, k => do
    if !e.suspends then return .next (.value (← evalExpr fuel env e)) k
    match e with
    | .yield none => pure (.next (.value .undefined) (.yield :: k))
    | .yield (some a) => pure (.next (.expr env a) (.yield :: k))
    | .yieldStar a => pure (.next (.expr env a) (.yieldStarArg :: k))
    | .await a => pure (.next (.expr env a) (.await :: k))
    | .unary op a => pure (.next (.expr env a) (.unary op :: k))
    | .binary op l r => pure (.next (.expr env l) (.binaryLeft env op r :: k))
    | .logical op l r => pure (.next (.expr env l) (.logical env op r :: k))
    | .cond t c a => pure (.next (.expr env t) (.cond env c a :: k))
    | .seq a b => pure (.next (.expr env a) (.seq env b :: k))
    | .assign none target value =>
      if target.suspends then unsupported "yield or await in an assignment target"
      else if target.isPattern then pure (.next (.expr env value) (.destructure env target :: k))
      else do
        let r ← evalRef fuel env target
        pure (.next (.expr env value) (.assign env r :: k))
    | .assign (some op) target value => do
      if target.suspends then unsupported "yield or await in an assignment target"
      let r ← evalRef fuel env target
      let (r, old) ← getRef fuel env r
      pure (.next (.expr env value) (.compoundAssign env op r old :: k))
    | .member obj name => pure (.next (.expr env obj) (.member name :: k))
    | .index obj key => pure (.next (.expr env obj) (.indexObject env key :: k))
    | .call callee args =>
      if callee.suspends then
        match callee with
        | .member obj name => pure (.next (.expr env obj) (.callMember env name args :: k))
        | .index obj key => pure (.next (.expr env obj) (.callIndexObject env key args :: k))
        | .superIndex _ | .optionalChain _ _ => unsupported "yield or await in a super or optional callee"
        | _ => pure (.next (.expr env callee) (.callee env args :: k))
      else do
        let r ← evalRef fuel env callee
        let (r, f) ← getRef fuel env r
        pure (.next (.elems env (.call f r.thisValue) [] args) k)
    | .new callee args =>
      if callee.suspends then pure (.next (.expr env callee) (.newCallee env args :: k))
      else do pure (.next (.elems env (.new (← evalExpr fuel env callee)) [] args) k)
    | .array elems => pure (.next (.elems env .array [] elems) k)
    | .object props => do pure (.next (.props env (← allocOrdinary) props) k)
    | .template strs subs => pure (.next (.template env (strs.headD default) (subs.zip strs.tail)) k)
    | _ => unsupported "yield or await in an update, class, super call, super property or optional chain"
termination_by structural fuel => fuel

/-- LabelledEvaluation (§14.13.4) of a statement that may suspend: one that does not is evaluated
at once; otherwise as `evalLabeled`, with frames for the rest. -/
def stepStmt : Nat → EnvLoc → List String → Stmt → List Frame → M Step
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, s, k => do
    if !s.suspends then return .next (.complete (← evalLabeled fuel env labels s)) k
    match s with
    | .labeled l body => pure (.next (.stmt env (labels ++ [l]) body) (.labeled l :: k))
    | .expr e => pure (.next (.expr env e) (.exprStmt :: k))
    | .decl kind decls => pure (.next (.decls env kind decls) k)
    | .block body => do
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv body
      pure (.next (.stmts benv body) k)
    | .if test cons alt => pure (.next (.expr env test) (.ifTest env cons alt :: k))
    | .while test body => pure (.next (.expr env test) (.whileTest env labels test body :: k))
    | .doWhile body test => pure (.next (.stmt env [] body) (.doWhileBody env labels body test :: k))
    | .for init test update body =>
      match init with
      | some (.decl .var decls) =>
        pure (.next (.decls env .var decls) (.forInit env labels [] test update body :: k))
      | some (.decl kind decls) => do
        -- ForLoopEvaluation (§14.7.4.2).
        let loopEnv ← allocEnv { outer := some env }
        let names := decls.flatMap (·.1.boundNames)
        for x in names do declare loopEnv x (kind = .let) none
        let perIteration := if kind = .let then names else []
        pure (.next (.decls loopEnv kind decls) (.forInit loopEnv labels perIteration test update body :: k))
      | some (.expr e) =>
        pure (.next (.expr env e) (.exprStmt :: .forInit env labels [] test update body :: k))
      | none => pure (.next (.complete .normal) (.forInit env labels [] test update body :: k))
    | .forOf kind target iterable body => do
      if target.suspends then unsupported "yield or await in a for-of binding"
      -- ForIn/OfHeadEvaluation (§14.7.5.6).
      let names := target.boundNames
      let headEnv ← if kind matches some .let | some .const then do
          let tdz ← allocEnv { outer := some env }
          for x in names do declare tdz x true none
          pure tdz
        else pure env
      pure (.next (.expr headEnv iterable) (.forOfHead env labels kind target body :: k))
    | .return (some e) => pure (.next (.expr env e) (.returnStmt :: k))
    | .throw e => pure (.next (.expr env e) (.throwStmt :: k))
    | .try block handler finalizer => do
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv block
      pure (.next (.stmts benv block) (.tryBlock env handler finalizer :: k))
    | .switch disc cases => pure (.next (.expr env disc) (.switchDisc env cases :: k))
    | _ => unsupported "yield or await in a class declaration"
termination_by structural fuel => fuel

/-- A step of a statement list, declaration list, argument list, array literal, object literal
or template: the next element that does not suspend is evaluated at once; one that suspends is
evaluated with a frame for the rest. -/
def stepList : Nat → Ctrl → List Frame → M Step
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, ctrl, k => do
    let call := callFunction fuel
    match ctrl with
    | .stmts env body =>
      -- §14.2.2.
      match body with
      | [] => pure (.next (.complete .normal) k)
      | s :: rest =>
        if s.suspends then pure (.next (.stmt env [] s) (.stmts env rest :: k))
        else do
          match ← evalStmt fuel env s with
          | .normal => pure (.next (.stmts env rest) k)
          | c => pure (.next (.complete c) k)
    | .decls env kind decls =>
      -- §14.3.1.2, §14.3.2.1.
      match decls with
      | [] => pure (.next (.complete .normal) k)
      | (p, init) :: rest => do
        if p.suspends then unsupported "yield or await in a binding pattern"
        if init.any Expr.suspends then
          return .next (.expr env (init.getD .undefined)) (.decl env kind p rest :: k)
        evalDecls fuel env kind [(p, init)]
        pure (.next (.decls env kind rest) k)
    | .elems env target done rest =>
      -- ArrayAccumulation (§13.2.4.1) and ArgumentListEvaluation (§13.3.8.1), then the rest of
      -- EvaluateCall (§13.3.6.2) or EvaluateNew (§13.3.5.1.1).
      match rest with
      | [] => do
        let argv := done.map (·.getD .undefined)
        match target with
        | .array => pure (.next (.value (← arrayOfElems done)) k)
        | .call f thisValue =>
          unless ← isCallable f do throwError .type "Value is not a function"
          pure (.next (.value (← callFunction fuel f thisValue argv)) k)
        | .new f =>
          unless ← isConstructor f do throwError .type "Value is not a constructor"
          pure (.next (.value (← construct fuel f argv f)) k)
      | .hole :: rest => pure (.next (.elems env target (done ++ [none]) rest) k)
      | .expr e :: rest =>
        if e.suspends then pure (.next (.expr env e) (.elems env target done false rest :: k))
        else do pure (.next (.elems env target (done ++ [some (← evalExpr fuel env e)]) rest) k)
      | .spread e :: rest =>
        if e.suspends then pure (.next (.expr env e) (.elems env target done true rest :: k))
        else do
          let r ← getIterator call (← evalExpr fuel env e)
          let vals ← iteratorToList fuel call r
          pure (.next (.elems env target (done ++ vals.map some) rest) k)
    | .props env obj rest =>
      -- PropertyDefinitionEvaluation (§13.2.5.5).
      match rest with
      | [] => pure (.next (.value (.object obj)) k)
      | p :: rest => do
        if let .init (.lit key) _ := p then
          if key = ofString "__proto__" then unsupported "__proto__ in an object literal"
        match p with
        | .init key value =>
          if key.suspends then unsupported "yield or await in a computed key"
          let pk ← evalPropName fuel env key
          if value.suspends then return .next (.expr env value) (.objectProp env obj (some pk) rest :: k)
          createDataPropertyOrThrow call obj pk (← evalNamed fuel env value (← functionName pk))
          pure (.next (.props env obj rest) k)
        | .spread e =>
          if e.suspends then return .next (.expr env e) (.objectProp env obj none rest :: k)
          copyDataProperties call obj (← evalExpr fuel env e) []
          pure (.next (.props env obj rest) k)
        | .method kind key f =>
          if key.suspends then unsupported "yield or await in a computed key"
          evalMethodDefinition fuel env obj kind key f true
          pure (.next (.props env obj rest) k)
    | .template env acc rest =>
      -- §13.2.8.6.
      match rest with
      | [] => pure (.next (.value (.string acc)) k)
      | (sub, str) :: rest =>
        if sub.suspends then pure (.next (.expr env sub) (.template env acc str rest :: k))
        else do
          let s ← toJSString call (← evalExpr fuel env sub)
          pure (.next (.template env (acc ++ s ++ str) rest) k)
    | _ => unsupported "a list step of a state that is not a list"
termination_by structural fuel => fuel

/-- Delivers the value of an evaluation to its innermost frame, whose continuation is `k`. -/
def frameValue : Nat → Coroutine → Frame → Value → List Frame → M Step
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, co, f, v, k => do
    let call := callFunction fuel
    match f with
    | .unary op => pure (.next (.value (← unaryOp call op v)) k)
    | .binaryLeft env op rhs => pure (.next (.expr env rhs) (.binaryRight op v :: k))
    | .binaryRight .instanceof x => pure (.next (.value (.bool (← instanceOf call x v))) k)
    | .binaryRight .in x =>
      let .object l := v | throwError .type "Cannot use 'in' operator to search for a key in a primitive"
      pure (.next (.value (.bool (← hasProperty l (← toPropertyKey call x)))) k)
    | .binaryRight op x => pure (.next (.value (← binaryOp call op x v)) k)
    | .logical env op rhs =>
      -- §13.13.1.
      let short := match op with
        | .and => !toBoolean v
        | .or => toBoolean v
        | .nullish => !(v matches .undefined | .null)
      pure (if short then .next (.value v) k else .next (.expr env rhs) k)
    | .cond env cons alt => pure (.next (.expr env (if toBoolean v then cons else alt)) k)
    | .assign env r =>
      putRef fuel env r v
      pure (.next (.value v) k)
    | .compoundAssign env op r old =>
      let result ← binaryOp call op old v
      putRef fuel env r result
      pure (.next (.value result) k)
    | .destructure env pattern =>
      destructure fuel env pattern v
      pure (.next (.value v) k)
    | .member name => pure (.next (.value (← getMember call v (.string (ofString name)))) k)
    | .indexObject env key => pure (.next (.expr env key) (.indexKey v :: k))
    | .indexKey base => pure (.next (.value (← getMember call base v)) k)
    | .callMember env name args =>
      let (r, func) ← getRef fuel env (.prop v (.string (ofString name)) v)
      pure (.next (.elems env (.call func r.thisValue) [] args) k)
    | .callIndexObject env key args => pure (.next (.expr env key) (.callIndexKey env v args :: k))
    | .callIndexKey env base args =>
      let (r, func) ← getRef fuel env (.prop base v base)
      pure (.next (.elems env (.call func r.thisValue) [] args) k)
    | .callee env args => pure (.next (.elems env (.call v .undefined) [] args) k)
    | .newCallee env args => pure (.next (.elems env (.new v) [] args) k)
    | .elems env target done spread rest =>
      let vals ← if spread then do
          let r ← getIterator call v
          pure ((← iteratorToList fuel call r).map some)
        else pure [some v]
      pure (.next (.elems env target (done ++ vals) rest) k)
    | .objectProp env obj key rest =>
      match key with
      | some pk => createDataPropertyOrThrow call obj pk v
      | none => copyDataProperties call obj v []
      pure (.next (.props env obj rest) k)
    | .template env acc str rest =>
      pure (.next (.template env (acc ++ (← toJSString call v) ++ str) rest) k)
    | .seq env second => pure (.next (.expr env second) k)
    | .yield =>
      -- Yield (§27.5.3.7) with GeneratorYield (§27.5.3.6).
      match co with
      | .generator => pure (.stop (.yield (← createIteratorResultObject v false) k))
      | .async _ => unsupported "yield in an async function"
    | .yieldStarArg =>
      -- §15.5.5, steps 3 to 5: received is a normal completion of undefined.
      let r ← getIterator call v
      pure (.next (.value .undefined) (.yieldStar r :: k))
    | .yieldStar r =>
      -- §15.5.5, step 7.a.
      let innerResult ← callValue call r.nextMethod (.object r.iterator) [v]
      yieldStarResult call r innerResult .value k
    | .await =>
      match co with
      | .async context => awaitValue call context v k
      | .generator => unsupported "await in a generator"
    | .exprStmt => pure (.next (.complete .normal) k)
    | .decl env kind p rest =>
      bindPattern fuel env (if kind = .var then .assign else .init) p v
      pure (.next (.decls env kind rest) k)
    | .ifTest env cons alt =>
      if toBoolean v then pure (.next (.stmt env [] cons) k)
      else match alt with
        | some a => pure (.next (.stmt env [] a) k)
        | none => pure (.next (.complete .normal) k)
    | .whileTest env labels test body =>
      if toBoolean v then pure (.next (.stmt env [] body) (.whileBody env labels test body :: k))
      else pure (.next (.complete .normal) k)
    | .doWhileTest env labels body test =>
      if toBoolean v then pure (.next (.stmt env [] body) (.doWhileBody env labels body test :: k))
      else pure (.next (.complete .normal) k)
    | .forTest env labels per test update body =>
      if toBoolean v then pure (.next (.stmt env [] body) (.forBody env labels per test update body :: k))
      else pure (.next (.complete .normal) k)
    | .forUpdate env labels per test update body => pure (forTestStep env labels per test update body k)
    | .forOfHead env labels kind target body =>
      let r ← getIterator call v
      forOfNext fuel env labels kind target r body k
    | .returnStmt => pure (.next (.complete (.ret v)) k)
    | .throwStmt => pure (.next (.throw v) k)
    | .switchDisc env cases =>
      -- §14.12.4 with CaseBlockEvaluation (§14.12.2).
      if cases.any (fun (c : Option Expr × List Stmt) => c.1.any Expr.suspends) then
        unsupported "yield or await in a case test"
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv (cases.flatMap fun (c : Option Expr × List Stmt) => c.2)
      let start := match ← selectCase fuel benv v cases with
        | some i => some i
        | none => cases.findIdx? fun (c : Option Expr × List Stmt) => c.1.isNone
      match start with
      | none => pure (.next (.complete .normal) k)
      | some i =>
        pure (.next (.stmts benv ((cases.drop i).flatMap fun (c : Option Expr × List Stmt) => c.2)) (.breakable :: k))
    | _ => unsupported "a value delivered to a statement frame"
termination_by structural fuel => fuel

/-- Delivers a completion other than a throw completion to the innermost frame. The frames of
expressions pass on the return completions that resuming a generator with `return` produces. -/
def frameComplete : Nat → Frame → Completion → List Frame → M Step
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, f, c, k => do
    match f, c with
    | .stmts env rest, .normal => pure (.next (.stmts env rest) k)
    | .labeled l, .brk (some l') => pure (.next (.complete (if l' = l then .normal else c)) k)
    | .whileBody env labels test body, c =>
      if loopContinues c labels then pure (.next (.expr env test) (.whileTest env labels test body :: k))
      else pure (.next (.complete (exitBreakable c)) k)
    | .doWhileBody env labels body test, c =>
      if loopContinues c labels then pure (.next (.expr env test) (.doWhileTest env labels body test :: k))
      else pure (.next (.complete (exitBreakable c)) k)
    | .forInit env labels per test update body, .normal =>
      let env ← perIterationEnv env per
      pure (forTestStep env labels per test update body k)
    | .forBody env labels per test update body, c =>
      if !loopContinues c labels then return .next (.complete (exitBreakable c)) k
      let env ← perIterationEnv env per
      match update with
      | some u => pure (.next (.expr env u) (.forUpdate env labels per test update body :: k))
      | none => pure (forTestStep env labels per test update body k)
    | .forOfBody env labels kind target r body, c =>
      if !loopContinues c labels then
        iteratorClose (callFunction fuel) r
        return .next (.complete (exitBreakable c)) k
      forOfNext fuel env labels kind target r body k
    | .tryBlock env _ finalizer, c | .tryHandler env finalizer, c => tryFinally env finalizer (.ok c) k
    | .tryFinalizer pending, .normal => pure <| match pending with
      | .ok c => .next (.complete c) k
      | .error v => .next (.throw v) k
    | .breakable, c => pure (.next (.complete (exitBreakable c)) k)
    | .yieldStar r, .ret v =>
      -- §15.5.5, step 7.c.
      let call := callFunction fuel
      let ret ← getMethod call (.object r.iterator) (ofString "return")
      if ret matches .undefined then return .next (.complete (.ret v)) k
      let innerReturnResult ← callValue call ret (.object r.iterator) [v]
      yieldStarResult call r innerReturnResult (.complete ∘ .ret) k
    | _, c => pure (.next (.complete c) k)
termination_by structural fuel => fuel

/-- Delivers a throw completion to the innermost frame: a `for-of` loop closes its iterator, a
`try` statement runs its catch clause or `finally` block, and `yield*` passes it to the
iterator's `throw` method; other frames pass it on. -/
def frameThrow : Nat → Frame → Value → List Frame → M Step
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, f, v, k => do
    let call := callFunction fuel
    match f with
    | .forOfBody _ _ _ _ r _ => iteratorCloseThrow call r v
    | .tryBlock env (some (param, hbody)) finalizer =>
      -- CatchClauseEvaluation (§14.15.2): an abrupt completion of the binding is the clause's.
      let cenv ← allocEnv { outer := some env }
      let bound ← Builtins.Promise.catchThrow do
        if let some p := param then
          if p.suspends then unsupported "yield or await in a catch parameter"
          for x in p.boundNames do declare cenv x true none
          bindPattern fuel cenv .init p v
      match bound with
      | .error v => tryFinally env finalizer (.error v) k
      | .ok () =>
        let benv ← allocEnv { outer := some cenv }
        instantiateLexical benv hbody
        pure (.next (.stmts benv hbody) (.tryHandler env finalizer :: k))
    | .tryBlock env none finalizer | .tryHandler env finalizer => tryFinally env finalizer (.error v) k
    | .yieldStar r =>
      -- §15.5.5, step 7.b.
      let thr ← getMethod call (.object r.iterator) (ofString "throw")
      if thr matches .undefined then
        iteratorClose call r
        throwError .type "The iterator does not provide a 'throw' method"
      let innerResult ← callValue call thr (.object r.iterator) [v]
      yieldStarResult call r innerResult .value k
    | _ => pure (.next (.throw v) k)
termination_by structural fuel => fuel

/-- The start of an iteration of ForIn/OfBodyEvaluation (§14.7.5.7): the next value bound to the
target, then the body. -/
def forOfNext : Nat → EnvLoc → List String → Option DeclKind → Pattern → IteratorRecord → Stmt →
    List Frame → M Step
  | 0, _, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, kind, target, r, body, k => do
    let call := callFunction fuel
    let some v ← iteratorStepValue call r | return .next (.complete .normal) k
    let ienv ← closeIfAbrupt call r do
      match kind with
      | some .let | some .const =>
        let ienv ← allocEnv { outer := some env }
        for x in target.boundNames do declare ienv x (kind = some .let) none
        bindPattern fuel ienv .init target v
        pure ienv
      | _ =>
        bindPattern fuel env .assign target v
        pure env
    pure (.next (.stmt ienv [] body) (.forOfBody env labels kind target r body :: k))
termination_by structural fuel => fuel

/-- %GeneratorPrototype%.next, return and throw (§27.5.1.2 to §27.5.1.4): GeneratorResume
(§27.5.3.3) or GeneratorResumeAbrupt (§27.5.3.4) with GeneratorValidate (§27.5.3.2) for an empty
[[GeneratorBrand]]; when the body ends, the steps of GeneratorStart (§27.5.3.1, steps 4.f to
4.l). -/
def generatorResume : Nat → Value → ResumeType → Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, this, type, value => do
    let .object g := this | throwError .type "Generator method called on incompatible receiver"
    let .generatorObject state := (← getObj g).kind
      | throwError .type "Generator method called on incompatible receiver"
    let resumed : Option (Ctrl × List Frame) ← match state, type with
      | .executing, _ => throwError .type "Generator is already running"
      | .completed, _ | .suspendedStart _ _, .ret | .suspendedStart _ _, .throw => pure none
      | .suspendedStart env body, .normal => pure (some (.stmts env body, []))
      | .suspendedYield k, type => pure (some (.resume type value, k))
    match resumed with
    | none =>
      setGeneratorObjectState g .completed
      match type with
      | .normal => createIteratorResultObject .undefined true
      | .ret => createIteratorResultObject value true
      | .throw => throw (.throw value)
    | some (ctrl, k) =>
      setGeneratorObjectState g .executing
      match ← runMachine fuel .generator ctrl k with
      | .yield result k =>
        setGeneratorObjectState g (.suspendedYield k)
        pure result
      | .returned v =>
        setGeneratorObjectState g .completed
        createIteratorResultObject v true
      | .threw v =>
        setGeneratorObjectState g .completed
        throw (.throw v)
      | .await => unsupported "await in a generator"
termination_by structural fuel => fuel

/-- Runs an async evaluation until it awaits or ends (AsyncBlockStart, §27.7.5.2, from step 2.b,
and its resumption by the closures of Await, §27.7.5.3); at its end the promise capability is
resolved with the return value or rejected with the thrown value (steps 2.f to 2.h). -/
def asyncRun : Nat → Loc → Ctrl → List Frame → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, context, ctrl, k => do
    let .asyncContext capability _ := (← getObj context).kind
      | unsupported "an async evaluation without its context"
    modifyObj context fun o => { o with kind := .asyncContext capability none }
    match ← runMachine fuel (.async context) ctrl k with
    | .await => pure ()
    | .returned v => let _ ← callValue (callFunction fuel) capability.resolve .undefined [v]
    | .threw v => let _ ← callValue (callFunction fuel) capability.reject .undefined [v]
    | .yield .. => unsupported "yield in an async function"
termination_by structural fuel => fuel

/-- ExecuteModule (§16.2.1.7.3.2) of a module without top-level `await`: its body in its
environment. -/
def executeModule : Nat → Nat → M Unit
  | 0, _ => throw .outOfFuel
  | fuel + 1, m => do
    let r ← getModule m
    let some env := r.environment | unsupported "executing a module that is not linked"
    match ← evalStmts fuel env r.source.body with
    | .normal => pure ()
    | _ => unsupported "a module body that completes abruptly"
termination_by structural fuel => fuel

/-- ExecuteAsyncModule (§16.2.1.6.1.3.2): runs the body of a module with top-level `await` as an
async evaluation (ExecuteModule with a capability, §16.2.1.7.3.2, and AsyncBlockStart) whose
settlement continues the evaluation of the modules waiting for it. -/
def executeAsyncModule : Nat → Nat → M Unit
  | 0, _ => throw .outOfFuel
  | fuel + 1, m => do
    let capability ← Builtins.Promise.newIntrinsicPromiseCapability
    let onFulfilled ← Builtins.Promise.createClosure (.asyncModuleFulfilled m) 0
    let onRejected ← Builtins.Promise.createClosure (.asyncModuleRejected m) 0
    let .object promise := capability.promise | unsupported "a capability without a promise"
    let _ ← Builtins.Promise.performPromiseThen promise onFulfilled onRejected none
    let r ← getModule m
    let some env := r.environment | unsupported "executing a module that is not linked"
    let context ← allocObj { kind := .asyncContext capability none, proto := none }
    asyncRun fuel context (.stmts env r.source.body) []
termination_by structural fuel => fuel

/-- GatherAvailableAncestors (§16.2.1.6.1.3.3): `execList` extended by the modules waiting for
the module `m` that can now run. -/
def gatherAvailableAncestors : Nat → Nat → List Nat → M (List Nat)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, m, execList => do
    let mut execList := execList
    for p in (← getModule m).asyncParentModules do
      let some root := (← getModule p).cycleRoot | unsupported "an evaluating module without a cycle root"
      if !execList.contains p && (← getModule root).evaluationError.isNone then
        modifyModule p fun r => { r with pendingAsyncDependencies := r.pendingAsyncDependencies - 1 }
        let pr ← getModule p
        if pr.pendingAsyncDependencies = 0 then
          execList := execList ++ [p]
          if !Stmt.listSuspends pr.source.body then
            execList ← gatherAvailableAncestors fuel p execList
    pure execList
termination_by structural fuel => fuel

/-- AsyncModuleExecutionFulfilled (§16.2.1.6.1.3.4). -/
def asyncModuleExecutionFulfilled : Nat → Nat → M Unit
  | 0, _ => throw .outOfFuel
  | fuel + 1, m => do
    let r ← getModule m
    if r.status matches .evaluated then return
    modifyModule m fun r => { r with asyncEvaluationOrder := .done, status := .evaluated }
    if let some c := r.topLevelCapability then
      let _ ← callValue (callFunction fuel) c.resolve .undefined [.undefined]
    let execList ← gatherAvailableAncestors fuel m []
    let mut ordered := []
    for x in execList do
      let .order n := (← getModule x).asyncEvaluationOrder
        | unsupported "an available ancestor without an asynchronous evaluation order"
      ordered := ordered ++ [(n, x)]
    for (_, x) in ordered.mergeSort (fun a b => a.1 ≤ b.1) do
      let xr ← getModule x
      if xr.status matches .evaluated then continue
      if Stmt.listSuspends xr.source.body then
        executeAsyncModule fuel x
      else
        match ← Builtins.Promise.catchThrow (executeModule fuel x) with
        | .error v => asyncModuleExecutionRejected fuel x v
        | .ok () =>
          modifyModule x fun r => { r with asyncEvaluationOrder := .done, status := .evaluated }
          if let some c := (← getModule x).topLevelCapability then
            let _ ← callValue (callFunction fuel) c.resolve .undefined [.undefined]
termination_by structural fuel => fuel

/-- AsyncModuleExecutionRejected (§16.2.1.6.1.3.5). -/
def asyncModuleExecutionRejected : Nat → Nat → Value → M Unit
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, m, error => do
    let r ← getModule m
    if r.status matches .evaluated then return
    modifyModule m fun r =>
      { r with evaluationError := some error, status := .evaluated, asyncEvaluationOrder := .done }
    for p in r.asyncParentModules do asyncModuleExecutionRejected fuel p error
    if let some c := r.topLevelCapability then
      let _ ← callValue (callFunction fuel) c.reject .undefined [error]
termination_by structural fuel => fuel

end

/-! ## Modules -/

/-- The environment record of the module `m` (NewModuleEnvironment, §9.1.2.6), whose outer
environment is the global one: created by InitializeEnvironment, or earlier by an import binding
into the module from a module of its cycle that InitializeEnvironment reaches first. -/
def moduleEnvironment (m : Nat) : M EnvLoc := do
  if let some env := (← getModule m).environment then return env
  let thisBinding : ThisBinding := { value := some .undefined, functionObject := none, newTarget := .undefined }
  let env ← allocEnv { outer := some (← get).globalEnv, thisBinding := some thisBinding }
  modifyModule m fun r => { r with environment := some env }
  pure env

/-- CreateImportBinding (§9.1.1.5.5). -/
def createImportBinding (env : EnvLoc) (x : String) (target : Nat) (y : String) : M Unit := do
  let targetEnv ← moduleEnvironment target
  let e ← getEnv env
  setEnv env { e with vars := e.vars ++ [(x, { value := none, mutable := false })],
                      indirect := e.indirect ++ [(x, (targetEnv, y))] }

/-- GetImportedModule (§16.2.1.9). -/
def importedModule (r : ModuleRecord) (request : String) : M Nat :=
  match r.importedModule? request with
  | some m => pure m
  | none => unsupported s!"the module request {request} without a module"

/-- InitializeEnvironment (§16.2.1.7.3.1): checks that the indirect exports resolve, and creates
the module environment with the import bindings, the `var` bindings, the uninitialized lexical
bindings and the function objects of the declarations. -/
def initializeEnvironment (m : Nat) : M Unit := do
  let r ← getModule m
  for e in r.source.indirectExports do
    unless (← resolveExport m e.exportName) matches .resolved _ do
      throwError .syntax s!"The requested module does not provide an export named '{e.exportName}'"
  let env ← moduleEnvironment m
  for i in r.source.imports do
    let imported ← importedModule r i.moduleRequest
    match i.importName with
    | .namespaceObject => declare env i.localName false (some (.object (← getModuleNamespace imported)))
    | .name n =>
      match ← resolveExport imported n with
      | .resolved (.namespaceObject target) =>
        declare env i.localName false (some (.object (← getModuleNamespace target)))
      | .resolved (.binding target y) => createImportBinding env i.localName target y
      | _ => throwError .syntax s!"The requested module does not provide an export named '{n}'"
  for x in varNames r.source.body do declare env x true (some .undefined)
  instantiateLexical env r.source.body

/-- InnerModuleLinking (§16.2.1.6.1.2.1) with the DFS stack and index. -/
def innerModuleLinking : Nat → Nat → List Nat → Nat → M (List Nat × Nat)
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, m, stack, index => do
    let r ← getModule m
    if r.status matches .linking | .linked | .evaluatingAsync | .evaluated then return (stack, index)
    unless r.status matches .unlinked do unsupported "linking a module in an unexpected state"
    modifyModule m fun r => { r with status := .linking, dfsIndex := index, dfsAncestorIndex := index }
    let mut index := index + 1
    let mut stack := stack ++ [m]
    for request in r.source.requests do
      let required ← importedModule r request
      let (stack', index') ← innerModuleLinking fuel required stack index
      stack := stack'
      index := index'
      let rr ← getModule required
      if rr.status matches .linking then
        modifyModule m fun r => { r with dfsAncestorIndex := min r.dfsAncestorIndex rr.dfsAncestorIndex }
    initializeEnvironment m
    let r ← getModule m
    if r.dfsAncestorIndex = r.dfsIndex then
      let i := stack.idxOf m
      for x in stack.drop i do modifyModule x fun r => { r with status := .linked }
      stack := stack.take i
    pure (stack, index)
termination_by structural fuel => fuel

/-- Link (§16.2.1.6.1.2): on an abrupt completion, the modules on the stack, which are those
linking, are unlinked again. -/
def link (fuel : Nat) (m : Nat) : M Unit := do
  match ← Builtins.Promise.catchThrow (innerModuleLinking fuel m [] 0) with
  | .ok _ => pure ()
  | .error v =>
    for i in List.range (← get).modules.size do
      if (← getModule i).status matches .linking then
        modifyModule i fun r => { r with status := .unlinked }
    throw (.throw v)

/-- InnerModuleEvaluation (§16.2.1.6.1.3.1) with the DFS stack and index. -/
def innerModuleEvaluation : Nat → Nat → List Nat → Nat → M (List Nat × Nat)
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, m, stack, index => do
    let r ← getModule m
    if r.status matches .evaluatingAsync | .evaluated then
      match r.evaluationError with
      | none => return (stack, index)
      | some v => throw (.throw v)
    if r.status matches .evaluating then return (stack, index)
    unless r.status matches .linked do unsupported "evaluating a module that is not linked"
    modifyModule m fun r =>
      { r with status := .evaluating, dfsIndex := index, dfsAncestorIndex := index, pendingAsyncDependencies := 0 }
    let mut index := index + 1
    let mut stack := stack ++ [m]
    for request in r.source.requests do
      let required ← importedModule r request
      let (stack', index') ← innerModuleEvaluation fuel required stack index
      stack := stack'
      index := index'
      let rr ← getModule required
      let mut requiredModule := required
      if rr.status matches .evaluating then
        modifyModule m fun r => { r with dfsAncestorIndex := min r.dfsAncestorIndex rr.dfsAncestorIndex }
      else
        let some root := rr.cycleRoot | unsupported "an evaluated module without a cycle root"
        requiredModule := root
        if let some v := (← getModule root).evaluationError then throw (.throw v)
      if (← getModule requiredModule).asyncEvaluationOrder matches .order _ then
        modifyModule m fun r => { r with pendingAsyncDependencies := r.pendingAsyncDependencies + 1 }
        modifyModule requiredModule fun r => { r with asyncParentModules := r.asyncParentModules ++ [m] }
    let r ← getModule m
    if r.pendingAsyncDependencies > 0 || Stmt.listSuspends r.source.body then
      let count := (← get).moduleAsyncEvaluationCount
      modify fun s => { s with moduleAsyncEvaluationCount := count + 1 }
      modifyModule m fun r => { r with asyncEvaluationOrder := .order count }
      if r.pendingAsyncDependencies = 0 then executeAsyncModule fuel m
    else
      executeModule fuel m
    let r ← getModule m
    if r.dfsAncestorIndex = r.dfsIndex then
      let i := stack.idxOf m
      for x in stack.drop i do
        modifyModule x fun r => { r with
          status := if r.asyncEvaluationOrder matches .unset then .evaluated else .evaluatingAsync,
          cycleRoot := some m }
      stack := stack.take i
    pure (stack, index)
termination_by structural fuel => fuel

/-- Evaluate (§16.2.1.6.1.3): the promise of the evaluation of the module `m` and the modules it
depends on. On an abrupt completion, the modules on the stack, which are those evaluating, are
evaluated with the error. -/
def evaluate (fuel : Nat) (m : Nat) : M Value := do
  let r ← getModule m
  let module ← if r.status matches .evaluatingAsync | .evaluated then
      match r.cycleRoot with
      | some root => pure root
      | none => unsupported "an evaluated module without a cycle root"
    else pure m
  if let some c := (← getModule module).topLevelCapability then return c.promise
  let capability ← Builtins.Promise.newIntrinsicPromiseCapability
  modifyModule module fun r => { r with topLevelCapability := some capability }
  match ← Builtins.Promise.catchThrow (innerModuleEvaluation fuel module [] 0) with
  | .error v =>
    for i in List.range (← get).modules.size do
      if (← getModule i).status matches .evaluating then
        modifyModule i fun r => { r with status := .evaluated, evaluationError := some v }
    let _ ← callValue (callFunction fuel) capability.reject .undefined [v]
  | .ok _ =>
    if (← getModule module).status matches .evaluated then
      let _ ← callValue (callFunction fuel) capability.resolve .undefined [.undefined]
  pure capability.promise

/-- Loads a program's modules into the state as unlinked Source Text Module Records (ParseModule,
§16.2.1.7.1, and the loading of LoadRequestedModules, §16.2.1.6.1.1, which the frontend did). -/
def loadProgram (p : Program) : M Unit :=
  modify fun s => { s with modules := (p.modules.map fun pm => { source := pm.module, loaded := pm.resolved }).toArray }

/-- Loads, links and evaluates a program from its entry module, the first: the promise of its
evaluation. -/
def evalProgram (fuel : Nat) (p : Program) : M Value := do
  loadProgram p
  link fuel 0
  evaluate fuel 0

end JS
