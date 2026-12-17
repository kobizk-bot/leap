import JS.Types.Ty
import JS.Types.Summary

/-!
# Typing contexts and flow facts

A typing context gives each variable in scope its declared type, which is the stable type of its
storage, and records the enclosing function's receiver and result types and jump targets. Flow
facts are what is known at a program point: narrower current types of variables, bindings still
in their temporal dead zone, bounds on array indices, and the bindings closures may read.

Facts about a variable are dropped when it is assigned. A call may run any closure, so it drops
the facts about variables a closure may assign: mutable variables of enclosing functions, and
those of the current function that a function created in it assigns. Arrays never shrink in
typed code, so bounds facts survive calls.
-/

namespace JS.Types

/-- A variable's declared type and whether it may be assigned. -/
structure VarTy where
  ty : Ty
  mutable : Bool
  deriving BEq, Repr

/-- An array index known to be a natural number: a variable or a literal. -/
inductive Idx where
  | var (x : String)
  | lit (n : Nat)
  deriving DecidableEq, Repr

def Idx.mentions : Idx → String → Bool
  | .var x, y => x == y
  | .lit _, _ => false

/-- Flow facts at a reachable program point. -/
structure Flow where
  /-- Current types of variables, narrower than their declared types. -/
  types : List (String × Ty) := []
  /-- Bindings in their temporal dead zone. -/
  uninit : List String := []
  /-- `(i, a)`: the index `i` is below the length of the array in variable `a`. -/
  bounds : List (Idx × String) := []
  /-- Bindings that closures created so far may read when called. -/
  captured : List String := []
  deriving Repr

/-- Flow facts at a program point, `none` when it is unreachable. -/
abbrev Fl := Option Flow

/-- A jump target: a loop with its labels, a switch, or a labeled statement. -/
inductive Jump where
  | loop (labels : List String)
  | switch
  | label (l : String)
  deriving DecidableEq, Repr

structure Ctx where
  vars : List (String × VarTy)
  /-- Type parameters in scope. -/
  tvars : List String
  /-- The type of `this`. -/
  this : Ty
  /-- The result type of the enclosing function. -/
  ret : Ty
  /-- The variables of the enclosing function (or module). -/
  locals : List String
  /-- The variables of the enclosing function that functions created in it assign. -/
  closureWritten : List String
  jumps : List Jump

namespace Ctx

def lookup (Γ : Ctx) (x : String) : Option VarTy := Γ.vars.lookup x

/-- Whether calls preserve facts about a variable. -/
def stable (Γ : Ctx) (x : String) : Bool :=
  match Γ.lookup x with
  | some vt => !vt.mutable || (Γ.locals.contains x && !Γ.closureWritten.contains x)
  | none => false

/-- Whether a type mentions only type parameters in scope. -/
def wf (Γ : Ctx) (t : Ty) : Bool := t.freeVars.all Γ.tvars.contains

def extend (Γ : Ctx) (decls : List (String × VarTy)) : Ctx :=
  { Γ with vars := decls ++ Γ.vars, locals := decls.map (·.1) ++ Γ.locals }

/-- Whether the names are new: distinct, and not bound in the context, since the subset does not
shadow bindings; and not `arguments`, which a function's own environment binds. -/
def fresh (Γ : Ctx) (names : List String) : Bool :=
  names.eraseDups.length == names.length &&
    names.all fun x => (Γ.lookup x).isNone && x != "arguments"

def pushJump (Γ : Ctx) (j : Jump) : Ctx := { Γ with jumps := j :: Γ.jumps }

def canBreak (Γ : Ctx) : Option String → Bool
  | none => Γ.jumps.any fun | .loop _ | .switch => true | _ => false
  | some l => Γ.jumps.any fun | .loop ls => ls.contains l | .label l' => l == l' | _ => false

def canContinue (Γ : Ctx) : Option String → Bool
  | none => Γ.jumps.any fun | .loop _ => true | _ => false
  | some l => Γ.jumps.any fun | .loop ls => ls.contains l | _ => false

end Ctx

namespace Flow

def typeOf (Γ : Ctx) (Φ : Flow) (x : String) : Option Ty :=
  match Φ.types.lookup x with
  | some t => some t
  | none => (Γ.lookup x).map (·.ty)

/-- Narrows the current type of a variable whose value is unchanged; unreachable if `never`. -/
def refine (Φ : Flow) (x : String) (t : Ty) : Fl :=
  if t.members.isEmpty then none
  else some { Φ with types := (x, t) :: Φ.types.filter (·.1 != x) }

/-- Drops the facts about variables. -/
def forget (Φ : Flow) (xs : List String) : Flow :=
  { Φ with types := Φ.types.filter (!xs.contains ·.1),
           bounds := Φ.bounds.filter fun (i, a) => !xs.contains a && !xs.any i.mentions }

/-- After assigning a value of type `t` to `x`. -/
def assign (Φ : Flow) (x : String) (t : Ty) : Flow :=
  let Φ := Φ.forget [x]
  { Φ with types := (x, t) :: Φ.types }

/-- After a call: only facts about stable variables remain. -/
def afterCall (Γ : Ctx) (Φ : Flow) : Flow :=
  { Φ with types := Φ.types.filter (Γ.stable ·.1),
           bounds := Φ.bounds.filter fun (i, a) =>
             Γ.stable a && match i with | .var x => Γ.stable x | .lit _ => true }

def capture (Φ : Flow) (xs : List String) : Flow := { Φ with captured := (Φ.captured ++ xs).eraseDups }

/-- Whether a call, or an exit from the current scope, cannot let a closure read a binding in its
temporal dead zone. -/
def callable (Φ : Flow) : Bool := Φ.captured.all (!Φ.uninit.contains ·)

def declare (Φ : Flow) (xs : List String) : Flow := { Φ with uninit := xs ++ Φ.uninit }

/-- After initializing `x` with a value of type `t`. -/
def init (Φ : Flow) (x : String) (t : Ty) : Flow :=
  let Φ := Φ.assign x t
  { Φ with uninit := Φ.uninit.filter (· != x) }

/-- Leaving the scope of the names. -/
def drop (Φ : Flow) (xs : List String) : Flow :=
  let Φ := Φ.forget xs
  { Φ with uninit := Φ.uninit.filter (!xs.contains ·), captured := Φ.captured.filter (!xs.contains ·) }

/-- The facts that hold anywhere within code with the given summary, if they hold before it. -/
def weaken (Γ : Ctx) (sm : Summary) (Φ : Flow) : Flow :=
  let Φ := Φ.forget sm.assigned
  let Φ := if sm.calls then Φ.afterCall Γ else Φ
  Φ.capture sm.inner

def addBound (Φ : Flow) (i : Idx) (a : String) : Flow := { Φ with bounds := (i, a) :: Φ.bounds }

def hasBound (Φ : Flow) (i : Idx) (a : String) : Bool :=
  match i with
  | .var _ => Φ.bounds.contains (i, a)
  | .lit n => Φ.bounds.any fun | (.lit m, b) => b == a && n ≤ m | _ => false

/-- The facts of both flows. -/
def join (Φ Ψ : Flow) : Flow where
  types := Φ.types.filterMap fun (x, t) =>
    (Ψ.types.lookup x).map fun u => (x, if sub u t then t else if sub t u then u else Ty.join t u)
  uninit := (Φ.uninit ++ Ψ.uninit).eraseDups
  bounds := Φ.bounds.filter (Ψ.bounds.contains ·)
  captured := (Φ.captured ++ Ψ.captured).eraseDups

/-- Whether facts `Φ` imply facts `Ψ`. -/
def le (Γ : Ctx) (Φ Ψ : Flow) : Bool :=
  Ψ.types.all (fun (x, u) => match Φ.typeOf Γ x with | some t => sub t u | none => false) &&
  Φ.uninit.all Ψ.uninit.contains &&
  Ψ.bounds.all Φ.bounds.contains &&
  Φ.captured.all Ψ.captured.contains

end Flow

namespace Fl

def join : Fl → Fl → Fl
  | none, Ψ => Ψ
  | Φ, none => Φ
  | some Φ, some Ψ => some (Φ.join Ψ)

def le (Γ : Ctx) : Fl → Fl → Bool
  | none, _ => true
  | some _, none => false
  | some Φ, some Ψ => Φ.le Γ Ψ

def callable : Fl → Bool
  | none => true
  | some Φ => Φ.callable

end Fl

/-! ## Operations on types -/

/-- The primitive types: values on which conversions run no code. -/
def primitive : Ty := .union [.undefined, .null, .boolean, .number, .string]

def Ty.isPrimitive (t : Ty) : Bool := sub t primitive

/-- The type of `undefined` removed. -/
def Ty.defined (t : Ty) : Ty := Ty.ofMembers (t.members.filter (· != .undefined))

/-- `null` and `undefined` removed. -/
def Ty.nonNullish (t : Ty) : Ty := Ty.ofMembers (t.members.filter fun m => m != .undefined && m != .null)

/-- The element type of an iterable in the subset: an array, a tuple or a string. -/
def Ty.iterElem : Ty → Option Ty
  | .array t _ => some t
  | .tuple ts _ => some (Ty.ofMembers ts)
  | .string | .lit (.str _) => some .string
  | _ => none

/-- The type of the element at index `i` an array pattern binds, when the source has at least
`n` elements. -/
def Ty.elemAt (src : Ty) (n i : Nat) : Option Ty :=
  match src with
  | .array t _ => some (if i < n then t else Ty.join t .undefined)
  | .tuple ts _ => some (ts[i]?.getD .undefined)
  | .string | .lit (.str _) => some (Ty.join .string .undefined)
  | _ => none

/-- The element type of the rest array of an array pattern after `i` elements. -/
def Ty.restElem (src : Ty) (i : Nat) : Option Ty :=
  match src with
  | .array t _ => some t
  | .tuple ts _ => some (Ty.ofMembers (ts.drop i))
  | .string | .lit (.str _) => some .string
  | _ => none

/-- A property of an object type. -/
def Ty.field? (t : Ty) (n : String) : Option (FieldMode × Ty) :=
  match t with
  | .object fs => fs.lookup n
  | _ => none

/-- The type of reading a property of every member of a union of object types. -/
def Ty.readField (t : Ty) (n : String) : Option Ty :=
  let ms := t.members
  if ms.isEmpty then none else
  (ms.mapM fun (m : Ty) => (m.field? n).map fun (mode, ft) => if mode.optional then Ty.join ft .undefined else ft).map Ty.ofMembers

/-- The type of a property that may be written. -/
def Ty.writeField (t : Ty) (n : String) : Option Ty :=
  match t.field? n with
  | some (mode, ft) => if mode.readonly then none else some ft
  | none => none

/-- The `typeof` result of the values of a type, when it is the same for all of them. -/
def Ty.typeofTag : Ty → Option String
  | .undefined => some "undefined"
  | .null | .array .. | .tuple .. | .object _ => some "object"
  | .boolean | .lit (.bool _) => some "boolean"
  | .number | .nat | .lit (.num _) => some "number"
  | .string | .lit (.str _) => some "string"
  | .fn .. => some "function"
  | _ => none

def typeofTy : String → Option Ty
  | "undefined" => some .undefined
  | "boolean" => some .boolean
  | "number" => some .number
  | "string" => some .string
  | _ => none

/-- The members of a type that pass, or fail, a `typeof` test. -/
def Ty.narrowTypeof (t : Ty) (tag : String) (pass : Bool) : Ty :=
  Ty.ofMembers <| t.members.filterMap fun m =>
    match m.typeofTag with
    | some tag' => if (tag' == tag) == pass then some m else none
    | none => if pass && m == .unknown then (typeofTy tag).orElse fun _ => some m else some m

/-- The members of a type whose values may be truthy, or falsy. -/
def Ty.narrowTruthy (t : Ty) (truthy : Bool) : Ty :=
  Ty.ofMembers <| t.members.filterMap fun m =>
    match m, truthy with
    | .boolean, b => some (.lit (.bool b))
    | .undefined, true | .null, true => none
    | .lit (.bool b), _ => if b == truthy then some m else none
    | .lit (.num n), _ => if n.isZero != truthy then some m else none
    | .lit (.str s), _ => if (s.length != 0) == truthy then some m else none
    | .array .., false | .tuple .., false | .object _, false | .fn .., false => none
    | _, _ => some m

/-- Whether the values of a member type are arrays, as `Array.isArray` tests: those of arrays and
tuples are, those of the other types of objects and the primitives are not, and those of
`unknown` and type variables may be either. -/
def Ty.arrayKind : Ty → Option Bool
  | .array .. | .tuple .. => some true
  | .unknown | .var _ => none
  | _ => some false

/-- The members of a type whose values may pass, or fail, `Array.isArray`. -/
def Ty.narrowArray (t : Ty) (pass : Bool) : Ty :=
  Ty.ofMembers <| t.members.filter fun m => (m.arrayKind.map (· == pass)).getD true

/-- A type with a single value: a literal type, `null` or `undefined`. -/
def Ty.isSingleton : Ty → Bool
  | .lit _ | .null | .undefined => true
  | _ => false

/-- The members of a type whose values may strictly equal, or not equal, the value of the
singleton type `v`. -/
def Ty.narrowEq (t : Ty) (v : Ty) (eq : Bool) : Ty :=
  Ty.ofMembers <| t.members.filterMap fun m =>
    if eq then
      if m matches .var _ then some m else if sub v m then some v else none
    else
      if m == v then none
      else match m, v with
        | .boolean, .lit (.bool b) => some (.lit (.bool !b))
        | _, _ => some m

/-- The members of a union of object types whose property `f` may strictly equal, or not equal,
the value of the singleton type `v`. -/
def Ty.narrowField (t : Ty) (f : String) (v : Ty) (eq : Bool) : Ty :=
  Ty.ofMembers <| t.members.filter fun m =>
    match m.field? f with
    | some (mode, ft) =>
      if eq then (Ty.narrowEq (if mode.optional then Ty.join ft .undefined else ft) v true).members != []
      else mode.optional || !sub ft v
    | none => true

/-- The members of a type whose values may loosely equal `null`, which `null` and `undefined`
do, or not equal it: the strict equality narrowings by both. -/
def Ty.narrowNullish (t : Ty) (pass : Bool) : Ty :=
  if pass then Ty.join (t.narrowEq .null true) (t.narrowEq .undefined true)
  else (t.narrowEq .null false).narrowEq .undefined false

/-- `null` or `undefined`. -/
def nullishTy : Ty := .union [.undefined, .null]

/-- The singleton type of a literal expression. -/
def litExprTy : Expr → Option Ty
  | .num n => (Lit.ofNumber? n).map .lit
  | .str s => some (.lit (.str s))
  | .bool b => some (.lit (.bool b))
  | .null => some .null
  | .undefined => some .undefined
  | _ => none

/-- An index expression that is a variable or a natural literal. -/
def idxOf? : Expr → Option Idx
  | .ident x => some (.var x)
  | .num n => (Lit.ofNumber? n).bind Lit.toNat? |>.map .lit
  | _ => none

/-- The number `1`. -/
def oneLit : Lit := .num (Number.ofNat 1)

/-- The result type of a binary operator other than `instanceof`, `in` and `**`, on operands of
the given types. A loose equality has an operand that is `null` or `undefined`, so that it compares
without converting. -/
def binopTy (op : BinaryOp) (s t : Ty) : Option Ty :=
  match op with
  | .add =>
    if sub s .nat && sub t (.lit oneLit) then some .nat
    else if sub s .number && sub t .number then some .number
    else if s.isPrimitive && t.isPrimitive && (sub s .string || sub t .string) then some .string
    else none
  | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor | .shl | .sar | .shr =>
    if sub s .number && sub t .number then some .number else none
  | .lt | .gt | .le | .ge =>
    if (sub s .number && sub t .number) || (sub s .string && sub t .string) then some .boolean
    else none
  | .strictEq | .strictNe => some .boolean
  | .looseEq | .looseNe => if sub s nullishTy || sub t nullishTy then some .boolean else none
  | _ => none

/-- `true` for `===` and `false` for `!==`. -/
def eqSense : BinaryOp → Option Bool
  | .strictEq => some true
  | .strictNe => some false
  | _ => none

/-- `true` for `==` and `false` for `!=`. -/
def looseSense : BinaryOp → Option Bool
  | .looseEq => some true
  | .looseNe => some false
  | _ => none

/-- Whether an expression is the literal `null` or `undefined`. -/
def isNullishLit : Expr → Bool
  | .null | .undefined => true
  | _ => false

end JS.Types
