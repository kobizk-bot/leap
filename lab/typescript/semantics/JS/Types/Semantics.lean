import JS.Types.Judgment
import JS.Logic.State

/-!
# Value and store typing

The meaning of the types relative to the machine state. A store typing assigns each object
typed code can reach a stable storage type, and each environment record the types of its
bindings. Aliases share the storage type, so a narrow view and a wide view of one object agree on
what may be written: a value has an object type when the object's storage type is a subtype.

A closure is typed syntactically: its code has a typing derivation in a context that its
captured environment matches. A built-in function is typed by its contract (`LibraryOK`), stated
with the interpreter's own call.
-/

namespace JS.Types

open JSString (ofString)

/-- The realm's prototype of the errors the error constructor of the given name creates. -/
def errorPrototypeOf (i : Intrinsics) : String → Loc
  | "TypeError" => i.typeErrorPrototype
  | "RangeError" => i.rangeErrorPrototype
  | _ => i.errorPrototype

/-- The storage type of an object: an ordinary object with these properties, a dense array, a
dense array of fixed length, a closure, the built-in function of the given name, or the intrinsic
object of the given name. -/
inductive ObjTy where
  | record (fields : List Field)
  | array (elem : Ty)
  | tuple (elems : List Ty)
  | function (F : Ty)
  | builtin (name : String) (F : Ty)
  | intrinsic (name : String)

/-- The type of an object with a storage type, as a view. -/
def ObjTy.view : ObjTy → Ty
  | .record fs => .object fs
  | .array t => .array t false
  | .tuple ts => .tuple ts false
  | .function F => F
  | .builtin _ F => F
  | .intrinsic name => intrinsicTy name

/-- Whether typed code may write the object: records, arrays and tuples. -/
def ObjTy.storage : ObjTy → Bool
  | .function _ | .builtin _ _ | .intrinsic _ => false
  | _ => true

structure StoreTy where
  objs : Loc → Option ObjTy
  /-- The declared types of the bindings of an environment record. -/
  envs : EnvLoc → Option (List (String × Ty))
  /-- The bindings of an environment record that closures may assign: the mutable ones that
  functions created in their scope assign. Calls leave the others unchanged. -/
  shared : EnvLoc → List String

/-- Allocation and declaration extend a store typing; existing storage types never change. -/
def WorldExtends (W W' : StoreTy) : Prop :=
  (∀ l d, W.objs l = some d → W'.objs l = some d) ∧
  (∀ l bs, W.envs l = some bs → W'.envs l = some bs ∧ W'.shared l = W.shared l)

infix:50 " ≼ " => WorldExtends

mutual

/-- A value has a closed type. -/
def ValueHasType (W : StoreTy) (v : Value) : Ty → Prop
  | .never | .var _ => False
  | .unknown => True
  | .undefined => v = .undefined
  | .null => v = .null
  | .boolean => ∃ b, v = .bool b
  | .number => ∃ n, v = .number n
  | .nat => ∃ n, v = .number n ∧ Number.isNatValued n = true
  | .string => ∃ s, v = .string s
  | .lit (.bool b) => v = .bool b
  | .lit (.num n) => ∃ m, v = .number m ∧ Number.equal m n = true
  | .lit (.str s) => v = .string s
  | .union ms => AnyHasType W v ms
  | t@(.array ..) | t@(.tuple ..) | t@(.object _) | t@(.fn ..) | t@(.intrinsic ..) =>
    ∃ l d, v = .object l ∧ W.objs l = some d ∧ sub d.view t = true

def AnyHasType (W : StoreTy) (v : Value) : List Ty → Prop
  | [] => False
  | t :: ts => ValueHasType W v t ∨ AnyHasType W v ts

end

/-- Arguments for parameter types and a rest element type, missing ones being `undefined`. -/
def ArgsHaveTypes (W : StoreTy) : List Value → List Ty → Option Ty → Prop
  | [], ps, _ => ∀ p ∈ ps, ValueHasType W .undefined p
  | v :: vs, p :: ps, rest => ValueHasType W v p ∧ ArgsHaveTypes W vs ps rest
  | v :: vs, [], some r => ValueHasType W v r ∧ ArgsHaveTypes W vs [] (some r)
  | _ :: vs, [], none => ArgsHaveTypes W vs [] none

/-- `env` resolves `x` to the record `l` (ResolveBinding), without reaching an unmodelled name. -/
inductive Resolves (s : State) : EnvLoc → String → EnvLoc → Prop
  | here : s.env? env = some e → (e.vars.lookup x).isSome = true → Resolves s env x env
  | outer : s.env? env = some e → (e.vars.lookup x).isNone = true → e.unmodelled.contains x = false →
      e.outer = some o → Resolves s o x l → Resolves s env x l

/-- The binding of `x` that `env` resolves to. -/
def BindingAt (s : State) (env : EnvLoc) (x : String) (l : EnvLoc) (b : Binding) : Prop :=
  Resolves s env x l ∧ ∃ e, s.env? l = some e ∧ e.vars.lookup x = some b

/-- The value reading the binding `b` of `x` in the record `l` gives (GetBindingValue, §9.1.1.1.6,
§9.1.1.5.1): its own once initialized; an import binding, which stays uninitialized, reads the
binding it imports. Typed reads go through it, never `b.value`. -/
def bindingValue (s : State) (l : EnvLoc) (x : String) (b : Binding) : Option Value :=
  b.value.or (((s.env? l).bind (·.indirect.lookup x)).bind fun (t, y) =>
    ((s.env? t).bind (·.vars.lookup y)).bind (·.value))

/-- The `this` value `env` resolves to (ResolveThisBinding). -/
inductive ThisIs (s : State) : EnvLoc → Value → Prop
  | here : s.env? env = some e → e.thisBinding = some tb → tb.value = some v → ThisIs s env v
  | outer : s.env? env = some e → e.thisBinding = none → e.outer = some o → ThisIs s o v →
      ThisIs s env v

/-- The natural number an index denotes. -/
def IdxValue (s : State) (env : EnvLoc) : Idx → Nat → Prop
  | .lit n, m => n = m
  | .var x, m => ∃ l b v, BindingAt s env x l b ∧ bindingValue s l x b = some (.number v) ∧
      v.toRat? = some (m : Rat)

/-- The semantic content of a bounds fact: the index is below the length of the array the
variable holds. -/
def BoundHolds (s : State) (env : EnvLoc) (i : Idx) (a : String) : Prop :=
  ∃ la ba loc len w n, BindingAt s env a la ba ∧ bindingValue s la a ba = some (.object loc) ∧
    (s.obj? loc).map (·.kind) = some (.array len w) ∧ IdxValue s env i n ∧ n < len

/-- Flow facts hold in an environment, for a typing context under a substitution `σ` for its
type parameters. Each variable resolves to a binding of its declared storage type, which holds
a value of its current type once initialized; a binding calls preserve is not shared, and one
that closures created in the current function assign is. The typed bindings the environment
reaches are the context's, and the facts are about its variables. Bounds facts hold, and `this`
has its type. -/
structure FlowOK (W : StoreTy) (s : State) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty))
    (Φ : Flow) : Prop where
  vars : ∀ x vt, Γ.lookup x = some vt → ∃ l b bs, BindingAt s env x l b ∧ W.envs l = some bs ∧
    (x, vt.ty.subst σ) ∈ bs ∧ (vt.mutable = true → b.mutable = true) ∧
    (∀ v, bindingValue s l x b = some v → ∀ t, Φ.typeOf Γ x = some t → ValueHasType W v (t.subst σ)) ∧
    (Γ.stable x = true → x ∉ W.shared l) ∧
    (vt.mutable = true → x ∈ Γ.closureWritten → x ∈ W.shared l)
  scope : ∀ y l bs t, Resolves s env y l → W.envs l = some bs → (y, t) ∈ bs →
    (Γ.lookup y).isSome = true
  types : ∀ x t, (x, t) ∈ Φ.types → (Γ.lookup x).isSome = true
  bounds : ∀ i a, (i, a) ∈ Φ.bounds → (Γ.lookup a).isSome = true ∧
    (∀ y, i = .var y → (Γ.lookup y).isSome = true) ∧ BoundHolds s env i a
  this : ∃ v, ThisIs s env v ∧ ValueHasType W v (Γ.this.subst σ)

/-- An environment matches a typing context with flow facts (`FlowOK`); an unreachable program
point matches none. A binding in its temporal dead zone holds no value, and reading it throws; an
import binding reads the binding it imports. -/
def EnvMatches (W : StoreTy) (s : State) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) : Fl → Prop
  | none => False
  | some Φ => FlowOK W s env Γ σ Φ

/-- The closure kind of a function of the typed subset. -/
def closureKindOf : FunctionKind → ClosureKind
  | .arrow => .arrow
  | .method => .method
  | _ => .normal

/-- A substitution of closed types. -/
def Closed (σ : List (String × Ty)) : Prop := ∀ p ∈ σ, p.2.freeVars = []

/-- A context's variable and receiver types mention only its type parameters, and it does not
bind `arguments`, which a function's own environment binds. -/
def Ctx.WF (Γ : Ctx) : Prop :=
  (∀ x vt, Γ.lookup x = some vt → Γ.wf vt.ty = true) ∧ Γ.wf Γ.this = true ∧ Γ.lookup "arguments" = none

/-- A closure has a function type: its code is typed in a well-formed context its captured
environment matches, under a substitution of closed types for the context's type parameters, and
the bindings it may assign are shared. -/
def ClosureHasType (W : StoreTy) (s : State) (c : Closure) (F : Ty) : Prop :=
  ∃ f Γc F₀ σ, c.code = .function f ∧ c.kind = closureKindOf f.kind ∧ HasFunction Γc f F₀ ∧
    Γc.WF ∧ Γc.wf F₀ = true ∧ F₀.subst σ = F ∧ σ.map (·.1) = Γc.tvars ∧ Closed σ ∧
    EnvMatches W s c.env Γc σ (some (entryFlow [])) ∧
    ∀ y ∈ f.summary.closure.innerAssigned, ∀ l bs t, Resolves s c.env y l → W.envs l = some bs →
      (y, t) ∈ bs → y ∈ W.shared l

/-- The parts of an array's representation its storage type fixes beyond its elements: own
properties are canonical numeric keys below the length or beyond the array-index range, writable,
enumerable and configurable data properties holding values of the element type. -/
def ArrayRest (W : StoreTy) (s : State) (o : Obj) (t : Ty) : Prop :=
  o.proto = some s.intrinsics.arrayPrototype ∧ o.extensible = true ∧ o.unmodelled = [] ∧
  ∀ k p, (k, p) ∈ o.props → (∃ i, k = .ofNat i ∧ ∀ len w, o.kind = .array len w → i < len ∨ 2^32 - 1 ≤ i) ∧
    ∃ v, p = .data v true true true ∧ ValueHasType W v t

/-- A named property is absent throughout a prototype chain. -/
inductive PrototypeLacks (s : State) (name : PropertyKey) : Option Loc → Prop
  | root : PrototypeLacks s name none
  | step {loc : Loc} {o : Obj} : s.obj? loc = some o → o.ownProperty? name = none →
      o.unmodelled.contains name = false → PrototypeLacks s name o.proto →
      PrototypeLacks s name (some loc)

/-- The value of a named data property, following prototypes when an own property is absent. -/
inductive FieldRead (s : State) (name : PropertyKey) : Obj → Value → Prop
  | own {o : Obj} {v : Value} {w e c : Bool} :
      o.ownProperty? name = some (.data v w e c) → FieldRead s name o v
  | root {o : Obj} : o.ownProperty? name = none → o.unmodelled.contains name = false →
      o.proto = none → FieldRead s name o .undefined
  | inherited {o p : Obj} {loc : Loc} {v : Value} : o.ownProperty? name = none →
      o.unmodelled.contains name = false → o.proto = some loc → s.obj? loc = some p →
      FieldRead s name p v → FieldRead s name o v

/-- An object agrees with its storage type. A record is an ordinary extensible object inheriting
from `Object.prototype`; properties its type does not mention are unconstrained, a mutable
property is writable and not unmodelled, and an absent optional property is not unmodelled and
is absent throughout the prototype chain. Arrays have length below 2^32 and are dense and
extensible, with a writable length; their elements are writable, enumerable and configurable
data properties, and their other own properties are canonical numeric keys. An intrinsic object
is the built-in function of its name, whose static members are own data properties: a method
holds its built-in function, typed with the member's type, and a constant a value of its type; an
error constructor's `prototype` is the realm's prototype of its errors. -/
def ObjOK (W : StoreTy) (s : State) (o : Obj) : ObjTy → Prop
  | .record fs =>
    o.kind = .ordinary ∧ o.extensible = true ∧ o.proto = some s.intrinsics.objectPrototype ∧
    ∀ n m t, fs.lookup n = some (m, t) →
      match o.props.lookup (.ofString n) with
      | some (.data v w _ _) => ValueHasType W v t ∧
        (m.readonly = false → w = true ∧ o.unmodelled.contains (.ofString n) = false)
      | some (.accessor ..) => False
      | none => m.optional = true ∧ o.unmodelled.contains (.ofString n) = false ∧
        PrototypeLacks s (.ofString n) o.proto
  | .array t =>
    (∃ len, o.kind = .array len true ∧ len < 2^32 ∧ ∀ i < len, ∃ v,
      o.props.lookup (.ofNat i) = some (.data v true true true) ∧ ValueHasType W v t) ∧
    ArrayRest W s o t
  | .tuple ts =>
    (o.kind = .array ts.length true ∧ ts.length < 2^32 ∧ ∀ i (h : i < ts.length), ∃ v,
      o.props.lookup (.ofNat i) = some (.data v true true true) ∧ ValueHasType W v ts[i]) ∧
    ArrayRest W s o (Ty.ofMembers ts)
  | .function F =>
    (∃ a r ps rest res, F = .fn a r ps rest res) ∧
    match o.kind with
    | .closure c => ClosureHasType W s c F
    | _ => False
  | .builtin name F => (∃ a r ps rest res, F = .fn a r ps rest res) ∧ o.kind = .builtin name
  | .intrinsic name => o.kind = .builtin name ∧ (∀ m b t, (m, b, t) ∈ intrinsicMembers name →
    ∃ v w e c, o.ownProperty? (.ofString m) = some (.data v w e c) ∧
      o.unmodelled.contains (.ofString m) = false ∧
      match b with
      | some bn => ∃ f, v = .object f ∧ W.objs f = some (.builtin bn t)
      | none => ValueHasType W v t) ∧
    (name ∈ errorNames → ∃ w e c,
      o.ownProperty? (.ofString "prototype") = some (.data (.object (errorPrototypeOf s.intrinsics name)) w e c) ∧
      o.unmodelled.contains (.ofString "prototype") = false)

/-- An import binding `x` of the typed record `l`, declared `bs`, imports the binding `y` of the typed
record `t` of another module (CreateImportBinding, §9.1.1.5.5), an older one: the import binding is
immutable; both records' outer record is the global one, the outermost; and the imported binding
is declared with the import binding's type and not shared, so only its declaration initializes it.
The importing record, a module's, has a `this` binding. -/
structure ImportOK (W : StoreTy) (s : State) (l : EnvLoc) (e : EnvRec) (bs : List (String × Ty))
    (x : String) (t : EnvLoc) (y : String) : Prop where
  immutable : (e.vars.lookup x).map (·.mutable) = some false
  outer : e.outer = some s.globalEnv
  this : e.thisBinding.isSome = true
  global : ∃ g, s.env? s.globalEnv = some g ∧ g.outer = none
  lt : t < l
  target : ∃ ty bs' et, (x, ty) ∈ bs ∧ W.envs t = some bs' ∧ (y, ty) ∈ bs' ∧ y ∉ W.shared t ∧
    s.env? t = some et ∧ et.outer = some s.globalEnv ∧ (et.vars.lookup y).isSome = true

/-- The import bindings of the records a store typing types (`ImportOK`). -/
def ImportsOK (W : StoreTy) (s : State) : Prop :=
  ∀ l bs, W.envs l = some bs → ∃ e, s.env? l = some e ∧
    ∀ x t y, e.indirect.lookup x = some (t, y) → ImportOK W s l e bs x t y

/-- A state agrees with a store typing: every typed object and environment record exists and
agrees with its type, a typed record declares each name once, and initialized bindings hold
values of their declared types. Its cells
are well-formed (`JS.Logic.CellsWF`): values refer to existing objects, and prototype and
environment chains point backwards in the stores, so they are acyclic. The import bindings of
typed records import initialized bindings of typed records (`ImportOK`). -/
structure StoreOK (W : StoreTy) (s : State) : Prop where
  objs : ∀ l d, W.objs l = some d → ∃ o, s.obj? l = some o ∧ ObjOK W s o d
  envs : ∀ l bs, W.envs l = some bs → (bs.map (·.1)).Nodup ∧ ∃ e, s.env? l = some e ∧
    ∀ x t, (x, t) ∈ bs → ∃ b, e.vars.lookup x = some b ∧ ∀ v, b.value = some v → ValueHasType W v t
  cells : Logic.CellsWF s
  imports : ImportsOK W s

/-- What evaluation may change: the stores only grow; existing environment records keep their
outer records, `this` bindings and the names and mutability of their bindings, and initialized
bindings stay initialized; objects typed code may not write are unchanged; arrays do not shrink;
the intrinsics, the global environment, the import bindings of existing records and the module
records stay. With `StoreOK`, a typed step therefore cannot add bindings to an existing record:
a record that gets more bindings is built in one step (`fnState`), or they go into a new record. -/
structure Preserves (W : StoreTy) (s s' : State) : Prop where
  objs_size : s.objs.size ≤ s'.objs.size
  envs_size : s.envs.size ≤ s'.envs.size
  envs : ∀ l e, s.env? l = some e → ∃ e', s'.env? l = some e' ∧ e'.outer = e.outer ∧
    e'.thisBinding = e.thisBinding ∧ e'.unmodelled = e.unmodelled ∧
    (∀ x, (e'.vars.lookup x).map (·.mutable) = (e.vars.lookup x).map (·.mutable)) ∧
    ∀ x b, e.vars.lookup x = some b → b.value.isSome = true →
      ∃ b', e'.vars.lookup x = some b' ∧ b'.value.isSome = true
  objs : ∀ l o, s.obj? l = some o →
    (∃ d, W.objs l = some d ∧ d.storage = true) ∨ s'.obj? l = some o
  lengths : ∀ l len w, (s.obj? l).map (·.kind) = some (.array len w) →
    ∃ len' w', (s'.obj? l).map (·.kind) = some (.array len' w') ∧ len ≤ len'
  intrinsics : s'.intrinsics = s.intrinsics
  globalEnv : s'.globalEnv = s.globalEnv
  indirect : ∀ l e e', s.env? l = some e → s'.env? l = some e' → e'.indirect = e.indirect
  modules : s'.modules = s.modules

/-- The typed bindings evaluation changes: those it assigns through `env` by name, shared ones
when it calls functions, and those of `env` itself among `inits` when it initializes
declarations. -/
def Assigns (W : StoreTy) (s s' : State) (env : EnvLoc) (sm : Summary) (inits : List String) :
    Prop :=
  ∀ l bs x t e e', W.envs l = some bs → (x, t) ∈ bs → s.env? l = some e → s'.env? l = some e' →
    e'.vars.lookup x = e.vars.lookup x ∨ (x ∈ sm.assigned ∧ Resolves s env x l) ∨
    (sm.calls = true ∧ x ∈ W.shared l) ∨ (x ∈ inits ∧ l = env)

/-- A call changes only shared typed bindings. -/
def Unshared (W : StoreTy) (s s' : State) : Prop :=
  ∀ l bs x t e e', W.envs l = some bs → (x, t) ∈ bs → x ∉ W.shared l → s.env? l = some e →
    s'.env? l = some e' → e'.vars.lookup x = e.vars.lookup x

/-- The store typing grows by new cells only, none of them a built-in function. -/
def NewCells (W : StoreTy) (s : State) (W' : StoreTy) : Prop :=
  (∀ l d, W'.objs l = some d → W.objs l = none → s.objs.size ≤ l ∧ ∀ name F, d ≠ .builtin name F) ∧
  (∀ l bs, W'.envs l = some bs → W.envs l = none → s.envs.size ≤ l)

/-- The outcome of a call of a function of type `fn [] recv ps rest res` (instantiated), from a
state typed by `W`. -/
def CallOutcome (W : StoreTy) (s : State) (res : Ty) : Except Abort Value × State → Prop
  | (.ok v, s') => ∃ W', W ≼ W' ∧ NewCells W s W' ∧ StoreOK W' s' ∧ Preserves W s s' ∧
      Unshared W s s' ∧ ValueHasType W' v res ∧ v.Valid s'
  | (.error (.throw v), s') => ∃ W', W ≼ W' ∧ NewCells W s W' ∧ StoreOK W' s' ∧ Preserves W s s' ∧
      Unshared W s s' ∧ v.Valid s'
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

/-- A call creates no closures: each closure object afterwards was one before. -/
def KeepsClosures (s : State) : Except Abort Value × State → Prop :=
  fun (_, s') => ∀ l o c, s'.obj? l = some o → o.kind = .closure c →
    ∃ o', s.obj? l = some o' ∧ o'.kind = .closure c

/-- The library objects of a realm: prototypes whose built-in methods typed code calls, and the
functions typed code reaches through the global bindings. -/
def libraryObjects (s : State) : List Loc :=
  [s.intrinsics.objectPrototype, s.intrinsics.arrayPrototype, s.intrinsics.stringPrototype,
    s.intrinsics.arrayIteratorPrototype, s.intrinsics.iteratorPrototype, s.intrinsics.stringIteratorPrototype]

/-- A prototype holds the built-in function `builtin` under a key, which is not unmodelled; the
store typing does not make it storage. -/
def MethodAtKey (W : StoreTy) (s : State) (proto : Loc) (key : PropertyKey) (builtin : String) : Prop :=
  ∃ o w e c f fo, s.obj? proto = some o ∧
    o.ownProperty? key = some (.data (.object f) w e c) ∧
    o.unmodelled.contains key = false ∧ s.obj? f = some fo ∧ fo.kind = .builtin builtin ∧
    ∀ d, W.objs f = some d → d.storage = false

/-- A prototype holds the built-in function `builtin` under a name. -/
abbrev MethodAt (W : StoreTy) (s : State) (proto : Loc) (name builtin : String) : Prop :=
  MethodAtKey W s proto (.ofString name) builtin

/-- No key of a natural number is a property of an object, own or unmodelled. -/
def NoNatKeys (o : Obj) : Prop := ∀ i, Logic.Lacks o (.ofNat i)

/-- No canonical numeric key is a property of an object, own or unmodelled. -/
def NoNumericKeys (o : Obj) : Prop :=
  ∀ n : Number, o.ownProperty? (.string n.toJSString) = none ∧
    o.unmodelled.contains (.string n.toJSString) = false

/-- The realm as the library types assume it: the global environment is typed with the globals
typed code may name, which are initialized; the prototypes of objects, arrays and strings end in
`Object.prototype`, have no numeric keys, and are not storage typed code may write; the
prototypes of functions and of the errors the interpreter throws, and the functions `arguments`
objects hold, exist; `Object.prototype` has no property, modelled or not, outside the reserved
names; arrays and strings iterate with the built-in array and string iterators, whose prototypes
have no `return` method; `Array.prototype.constructor` is the built-in `Array`, whose
`@@species` getter is built in, neither of them storage; neither `Object.prototype` nor
`Array.prototype` has a key of a natural number; neither `Object.prototype` nor
`String.prototype` has a `@@replace` or `@@split` method, so that strings replace strings and split at
strings; and the prototypes of
the errors typed code constructs are ordinary objects it may not write. -/
structure RealmOK (W : StoreTy) (s : State) : Prop where
  globalTy : W.envs s.globalEnv = some (globals.map fun xv => (xv.1, xv.2.ty))
  globalShared : W.shared s.globalEnv = []
  globalInit : ∀ x vt, globals.lookup x = some vt → ∃ b, BindingAt s s.globalEnv x s.globalEnv b ∧
    b.value.isSome = true
  objectProto : ∃ o, s.obj? s.intrinsics.objectPrototype = some o ∧ o.proto = none ∧ NoNumericKeys o
  arrayProto : ∃ o, s.obj? s.intrinsics.arrayPrototype = some o ∧
    o.proto = some s.intrinsics.objectPrototype ∧ NoNumericKeys o
  stringProto : ∃ o, s.obj? s.intrinsics.stringPrototype = some o ∧
    o.proto = some s.intrinsics.objectPrototype ∧ NoNumericKeys o
  storage : ∀ l ∈ libraryObjects s, ∀ d, W.objs l = some d → d.storage = false
  exist : ∀ l ∈ [s.intrinsics.functionPrototype, s.intrinsics.typeErrorPrototype,
    s.intrinsics.rangeErrorPrototype, s.intrinsics.referenceErrorPrototype,
    s.intrinsics.syntaxErrorPrototype, s.intrinsics.arrayValues, s.intrinsics.throwTypeError],
    l < s.objs.size
  reserved : ∃ o, s.obj? s.intrinsics.objectPrototype = some o ∧ ∀ n, n ∉ reservedNames →
    o.ownProperty? (.ofString n) = none ∧ o.unmodelled.contains (.ofString n) = false
  arrayValues : MethodAtKey W s s.intrinsics.arrayPrototype (.ofWellKnown .iterator) "Array.prototype.values"
  arrayNext : MethodAt W s s.intrinsics.arrayIteratorPrototype "next" "%ArrayIteratorPrototype%.next"
  arrayIterProto : ∃ o, s.obj? s.intrinsics.arrayIteratorPrototype = some o ∧
    o.proto = some s.intrinsics.iteratorPrototype ∧ Logic.Lacks o (.ofString "return")
  iterProto : ∃ o, s.obj? s.intrinsics.iteratorPrototype = some o ∧
    o.proto = some s.intrinsics.objectPrototype ∧ Logic.Lacks o (.ofString "return")
  stringIter : MethodAtKey W s s.intrinsics.stringPrototype (.ofWellKnown .iterator) "String.prototype[@@iterator]"
  stringNext : MethodAt W s s.intrinsics.stringIteratorPrototype "next" "%StringIteratorPrototype%.next"
  stringIterProto : ∃ o, s.obj? s.intrinsics.stringIteratorPrototype = some o ∧
    o.proto = some s.intrinsics.iteratorPrototype ∧ Logic.Lacks o (.ofString "return")
  arrayCtor : ∃ ao f w e c fo g ge gc go, s.obj? s.intrinsics.arrayPrototype = some ao ∧
    ao.ownProperty? (.ofString "constructor") = some (.data (.object f) w e c) ∧
    s.obj? f = some fo ∧ fo.kind = .builtin "Array" ∧ (∀ d, W.objs f = some d → d.storage = false) ∧
    fo.ownProperty? (.ofWellKnown .species) = some (.accessor (.object g) .undefined ge gc) ∧
    s.obj? g = some go ∧ go.kind = .builtin "get Array[@@species]" ∧
    ∀ d, W.objs g = some d → d.storage = false
  natKeys : ∀ l ∈ [s.intrinsics.objectPrototype, s.intrinsics.arrayPrototype], ∀ o, s.obj? l = some o →
    NoNatKeys o
  stringSymbols : ∀ l ∈ [s.intrinsics.objectPrototype, s.intrinsics.stringPrototype], ∀ o,
    s.obj? l = some o → Logic.Lacks o (.ofWellKnown .replace) ∧ Logic.Lacks o (.ofWellKnown .split)
  errorProtos : ∀ n ∈ errorNames, ∃ o, s.obj? (errorPrototypeOf s.intrinsics n) = some o ∧
    o.kind = .ordinary ∧ ∀ d, W.objs (errorPrototypeOf s.intrinsics n) = some d → d.storage = false

/-- The built-in function of the given name behaves as `F` says when called through the
interpreter in a typed realm, wherever an object holds it, for every valid argument and receiver
of the parameter types, and creates no closures. -/
def BuiltinOK (name : String) (F : Ty) : Prop :=
  ∀ tps recv ps rest res σ, F = .fn tps recv ps rest res → σ.map (·.1) = tps →
  ∀ W s k l o thisV args, StoreOK W s → RealmOK W s → s.obj? l = some o → o.kind = .builtin name →
    ValueHasType W thisV (recv.subst σ) → thisV.Valid s →
    ArgsHaveTypes W args (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ a ∈ args, a.Valid s) →
    CallOutcome W s (res.subst σ) ((callFunction k (.object l) thisV args).run s) ∧
      KeepsClosures s ((callFunction k (.object l) thisV args).run s)

/-- The library as its types say: a typed realm whose built-in functions typed code can reach
satisfy their contracts, the array and string methods the library admits for every element
type, the intrinsic objects their call signatures, and `Array.prototype` holds the callback
methods, whose contracts depend on the safety of the calls they make. -/
structure LibraryOK (W : StoreTy) (s : State) : Prop extends RealmOK W s where
  builtins : ∀ l name F, W.objs l = some (.builtin name F) → BuiltinOK name F
  arrayMethods : ∀ t ro m F, arrayMethod t ro m = some F →
    ∃ b, MethodAt W s s.intrinsics.arrayPrototype m b ∧ BuiltinOK b F
  stringMethods : ∀ m F, stringMethod m = some F →
    ∃ b, MethodAt W s s.intrinsics.stringPrototype m b ∧ BuiltinOK b F
  intrinsicCalls : ∀ name F, intrinsicTy name = .intrinsic name (some F) → BuiltinOK name F
  callbackMethods : ∀ m ∈ callbackMethodNames,
    MethodAt W s s.intrinsics.arrayPrototype m ("Array.prototype." ++ m)

/-- A function object behaves as its type says when called through the interpreter, for every
valid argument and receiver of the parameter types and closed type arguments, in every later
world whose realm is typed. -/
def CallOK (W : StoreTy) (f : Value) (F : Ty) : Prop :=
  ∀ tps recv ps rest res σ, F = .fn tps recv ps rest res → σ.map (·.1) = tps → Closed σ →
  ∀ W' s k thisV args, W ≼ W' → StoreOK W' s → LibraryOK W' s →
    ValueHasType W' thisV (recv.subst σ) → thisV.Valid s →
    ArgsHaveTypes W' args (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ a ∈ args, a.Valid s) →
    CallOutcome W' s (res.subst σ) ((callFunction k f thisV args).run s)

end JS.Types
