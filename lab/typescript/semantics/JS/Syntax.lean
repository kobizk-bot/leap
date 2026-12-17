import JS.Number
import JS.String

/-!
# Abstract syntax

The abstract syntax of the supported subset of JavaScript: an ECMAScript module body in strict
mode, which is what a TypeScript module is once its types are erased. A frontend produces this
syntax from source text; literals arrive already evaluated (a numeric literal as its Number, a
string literal as its code units), except regular expression literals, whose pattern the
semantics parses (`JS.RegExp.parsePattern`).

Names in the syntax are the spec's productions where one corresponds (ECMA-262, §13 to §16).
-/

namespace JS

/-- Unary operators (§13.5). `delete` is not in the subset. -/
inductive UnaryOp where
  | neg      -- `-`
  | plus     -- `+`
  | not      -- `!`
  | bitNot   -- `~`
  | typeof   -- `typeof`
  | void     -- `void`
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators other than the short-circuiting ones (§13.6 to §13.12). -/
inductive BinaryOp where
  | add | sub | mul | div | rem | exp
  | lt | gt | le | ge
  | strictEq | strictNe | looseEq | looseNe
  | bitAnd | bitOr | bitXor | shl | sar | shr
  | instanceof | «in»
  deriving DecidableEq, Repr, Inhabited

/-- Short-circuiting operators (§13.13). -/
inductive LogicalOp where
  | and      -- `&&`
  | or       -- `||`
  | nullish  -- `??`
  deriving DecidableEq, Repr, Inhabited

/-- How a declaration binds (§14.3). -/
inductive DeclKind where
  | «var» | «let» | «const»
  deriving DecidableEq, Repr, Inhabited

/-- What kind of function a function definition creates: a function declaration or expression
(§15.2), an arrow function (§15.3), a method, getter or setter of an object literal or class
(§15.4), a class constructor (§15.7), a generator declaration or expression (§15.5), a generator
method (§15.5), an async function declaration or expression (§15.8), an async arrow function
(§15.9) or an async method (§15.8). Only `normal` functions and class constructors are
constructors; the other kinds have no [[Construct]], and only `normal` functions and generators
have a `prototype` property. Async generators are not in the subset. -/
inductive FunctionKind where
  | normal | arrow | method | classConstructor
  | generator | generatorMethod | async | asyncArrow | asyncMethod
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a method definition (§15.4): a method, a getter (`get k() {…}`) or a setter
(`set k(v) {…}`). -/
inductive MethodKind where
  | method | get | set
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Expressions (§13). -/
inductive Expr where
  | num (n : Number)
  | str (s : JSString)
  | bool (b : Bool)
  | null
  | undefined
  /-- `` `a${x}b` ``: the cooked strings, one more than the substitutions (§13.2.8). -/
  | template (strings : List JSString) (subs : List Expr)
  /-- A RegularExpressionLiteral `/pattern/flags` (§13.2.7), by its BodyText and FlagText. -/
  | regexp (pattern flags : JSString)
  | ident (name : String)
  | this
  | array (elems : List ArrayElem)
  | object (props : List PropDef)
  /-- A function or arrow function expression, of kind `normal` or `arrow`; a function of kind
  `method` here is a method without [[HomeObject]], so `super` in it aborts. -/
  | function (f : Function)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (lhs rhs : Expr)
  | logical (op : LogicalOp) (lhs rhs : Expr)
  | cond (test cons alt : Expr)
  /-- `target = value`, or `target op= value` when `op` is given (§13.15). Logical assignment
  operators are not in the subset.

  A simple target is `ident`, `member`, `index`, `superMember` or `superIndex`. With `op = none`,
  the target may also be an `array` or `object` literal, which is read as the assignment pattern
  it covers (destructuring assignment, §13.15.5), recursively:
  - in an `array` pattern, `.expr t` is an element with target `t`, `.expr (.assign none t d)` an
    element with target `t` and default `d`, `.hole` an elision, and a final `.spread t` the rest
    element;
  - in an `object` pattern, `.init k t` is a property `k: t`, `.init k (.assign none t d)` a
    property `k: t = d`, and a final `.spread t` the rest property, whose target is simple. A
    shorthand property `{x}` is `.init (.lit "x") (.ident "x")`, and `{x = d}` is
    `.init (.lit "x") (.assign none (.ident "x") d)`.
  Nested patterns are again `array` or `object` literals. -/
  | assign (op : Option BinaryOp) (target : Expr) (value : Expr)
  /-- `++x`, `x++`, `--x`, `x--` (§13.4). -/
  | update (increment : Bool) (pre : Bool) (target : Expr)
  /-- `obj.name` -/
  | member (obj : Expr) (name : String)
  /-- `obj[key]` -/
  | index (obj : Expr) (key : Expr)
  | call (callee : Expr) (args : List ArrayElem)
  | new (callee : Expr) (args : List ArrayElem)
  /-- The comma operator. -/
  | seq (first second : Expr)
  /-- A class expression (§15.7), with its optional binding name: `class name? … { … }`. -/
  | «class» (name : Option String) (c : Class)
  /-- `super.name` in a method, getter, setter, constructor or field initializer, or in an arrow
  function nested in one (§13.3.7). -/
  | superMember (name : String)
  /-- `super[key]` (§13.3.7). -/
  | superIndex (key : Expr)
  /-- `super(args)` in the constructor of a class with `extends`, or in an arrow function nested
  in one (§13.3.7). -/
  | superCall (args : List ArrayElem)
  /-- An optional chain (§13.3.9): `base?.l₁ l₂ … lₙ`, where the first link `l₁` follows `?.` and
  the others are ordinary property accesses and calls. If `base` is undefined or null, the whole
  chain is undefined and none of the links is evaluated. `a?.b.c` is
  `optionalChain a [.member "b", .member "c"]`, `a?.[k]` is `optionalChain a [.index k]`,
  `a?.(x)` is `optionalChain a [.call [x]]`, and `a.b?.()` is `optionalChain (member a "b") [.call []]`.
  A chain with a second `?.`, as in `a?.b?.c`, nests: `optionalChain (optionalChain a [.member "b"]) [.member "c"]`.
  Parentheses end a chain: `(a?.b).c` is `member (optionalChain a [.member "b"]) "c"`. -/
  | optionalChain (base : Expr) (chain : List ChainLink)
  /-- `yield` or `yield arg` in the body of a generator (§15.5). -/
  | yield (arg : Option Expr)
  /-- `yield* arg` in the body of a generator (§15.5). -/
  | yieldStar (arg : Expr)
  /-- `await arg` in the body of an async function or at the top level of a module (§15.8). -/
  | await (arg : Expr)

/-- A link of an optional chain: a property access by name or by key, or a call. -/
inductive ChainLink where
  | member (name : String)
  | index (key : Expr)
  | call (args : List ArrayElem)

/-- An element of an array literal or an argument list: an expression, a spread, or a hole
(holes only in array literals). -/
inductive ArrayElem where
  | expr (e : Expr)
  | spread (e : Expr)
  | hole

/-- A property definition in an object literal (§13.2.5). -/
inductive PropDef where
  /-- `key: value`; a shorthand property `x` is `init (.lit "x") (.ident "x")`. -/
  | init (key : PropName) (value : Expr)
  | spread (e : Expr)
  /-- A method `key(params) {body}`, getter `get key() {body}` or setter `set key(v) {body}`
  (§15.4). The function's own name is `none` and its kind `method`; a getter has no parameters
  and a setter exactly one, without rest parameter. -/
  | method (kind : MethodKind) (key : PropName) (f : Function)

/-- A class (§15.7): its heritage (`extends heritage`), its constructor (the function of the
`constructor(params) {body}` method, with name `none` and kind `classConstructor`), and its other
elements in source order. Private names, static blocks, accessor fields and decorators are not
in the subset. -/
inductive Class where
  | mk (heritage : Option Expr) (ctor : Option Function) (elems : List ClassElem)

/-- An element of a class body other than the constructor (§15.7). -/
inductive ClassElem where
  /-- A method, getter or setter, on the prototype, or on the class itself when `static`. The
  function is as in `PropDef.method`. -/
  | method (static : Bool) (kind : MethodKind) (key : PropName) (f : Function)
  /-- A public field `key = init;` or `key;`, defined on each instance, or on the class itself
  when `static`. -/
  | field (static : Bool) (key : PropName) (init : Option Expr)

/-- A property name in an object literal or a class: a literal name or a computed one. -/
inductive PropName where
  | lit (name : JSString)
  | computed (e : Expr)

/-- Binding patterns (§14.3.3), with default values. -/
inductive Pattern where
  | ident (name : String)
  | array (elems : List (Option Pattern)) (rest : Option Pattern)
  | object (props : List (PropName × Pattern)) (rest : Option String)
  /-- `pattern = default` -/
  | default (p : Pattern) (dflt : Expr)

/-- A function: its name, its parameters, an optional rest parameter, its body and its kind. An
arrow function with an expression body has the body `[.return (some e)]`. -/
inductive Function where
  | mk (name : Option String) (params : List Pattern) (rest : Option Pattern)
      (body : List Stmt) (kind : FunctionKind)

/-- Statements and declarations (§14). -/
inductive Stmt where
  | expr (e : Expr)
  | decl (kind : DeclKind) (decls : List (Pattern × Option Expr))
  | funDecl (name : String) (f : Function)
  /-- A class declaration `class name … { … }` (§15.7). -/
  | classDecl (name : String) (c : Class)
  | block (body : List Stmt)
  | empty
  | «if» (test : Expr) (cons : Stmt) (alt : Option Stmt)
  | «while» (test : Expr) (body : Stmt)
  | doWhile (body : Stmt) (test : Expr)
  /-- `for (init; test; update) body`; a `let` or `const` initializer is a declaration. -/
  | «for» (init : Option ForInit) (test : Option Expr) (update : Option Expr) (body : Stmt)
  /-- `for (kind pattern of iterable) body`, or with an assignment target when `kind` is
  `none`. -/
  | forOf (kind : Option DeclKind) (target : Pattern) (iterable : Expr) (body : Stmt)
  | «return» (arg : Option Expr)
  | «break» (label : Option String)
  | «continue» (label : Option String)
  | throw (arg : Expr)
  /-- `try block catch (param) handler finally finalizer` -/
  | «try» (block : List Stmt) (handler : Option (Option Pattern × List Stmt))
      (finalizer : Option (List Stmt))
  | labeled (label : String) (body : Stmt)
  /-- `switch (disc) { case e: ... default: ... }`; the default clause has no test. -/
  | switch (disc : Expr) (cases : List (Option Expr × List Stmt))

/-- The initializer of a `for` statement. -/
inductive ForInit where
  | decl (kind : DeclKind) (decls : List (Pattern × Option Expr))
  | expr (e : Expr)

end

/-- What an import binds (an ImportEntry's [[ImportName]], §16.2.1.6), or what an indirect export
re-exports (an ExportEntry's [[ImportName]]): an export of the requested module by name, or its
namespace object (namespace-object, and `all` for `export * as ns from`). -/
inductive ImportName where
  | name (n : String)
  | namespaceObject
  deriving DecidableEq, Repr, Inhabited

/-- An ImportEntry (§16.2.1.6, Table 59): `import { importName as localName } from moduleRequest`,
`import localName from moduleRequest` (the import name `default`) or
`import * as localName from moduleRequest`. -/
structure ImportEntry where
  moduleRequest : String
  importName : ImportName
  localName : String
  deriving DecidableEq, Repr, Inhabited

/-- An ExportEntry (§16.2.1.6, Table 60) with a module request and an export name:
`export { importName as exportName } from moduleRequest`, `export * as exportName from
moduleRequest`, or an export of an imported binding, which ParseModule turns into a re-export. -/
structure IndirectExport where
  exportName : String
  moduleRequest : String
  importName : ImportName
  deriving DecidableEq, Repr, Inhabited

/-- A Source Text Module Record's static fields, as ParseModule (§16.2.1.6.1) computes them: its
body; [[RequestedModules]], the specifiers of its import and export declarations in source order
without duplicates; [[ImportEntries]]; [[LocalExportEntries]] as export names with the local names
they denote; [[IndirectExportEntries]]; and [[StarExportEntries]], the requests of its
`export * from` declarations.

The local name of a default export (`export default …`) is `default`, the spec's `*default*`:
`export default function () {…}` is a function declaration and `export default class {…}` a class
declaration of that name, and `export default e` is `let default = e;`, whose NamedEvaluation gives
an anonymous function the name `default` (§16.2.3.7). No identifier can refer to the binding, as
`default` is a reserved word. -/
structure Module where
  body : List Stmt
  requests : List String
  imports : List ImportEntry
  exports : List (String × String)
  indirectExports : List IndirectExport
  starExports : List String
  deriving Inhabited

/-- A module of a program: its file, its syntax, and for each of its requests the index in the
program of the module it resolves to (HostLoadImportedModule, §16.2.1.10). -/
structure ProgramModule where
  file : String
  module : Module
  resolved : List (String × Nat)
  deriving Inhabited

/-- A program: a module graph whose modules are all loaded, the entry module first. -/
structure Program where
  modules : List ProgramModule

instance : Inhabited Expr := ⟨.undefined⟩
instance : Inhabited Stmt := ⟨.empty⟩
instance : Inhabited Pattern := ⟨.ident ""⟩
instance : Inhabited Function := ⟨.mk none [] none [] .normal⟩

end JS
