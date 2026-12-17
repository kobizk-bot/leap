import JS.Syntax

/-!
# Types

The types of the typing layer: a stricter, flow-sensitive variant of TypeScript's types for the
subset. `number` is binary64, including `-0` and NaN; strings are UTF-16. Unions are explicit,
`null` and `undefined` are not in other types, and there is no `any`: the frontend reads it as
`unknown`.

Arrays, tuples and object types with mutable properties are invariant in what can be written;
readonly views are covariant. Object types have width subtyping. Function types have an explicit
receiver, contravariant parameters and a covariant result; type parameters make a function type
a rank-1 scheme. The type of an intrinsic object of the realm, such as `Number`, is nominal: its
values are that object, which has its call signature when it is callable.

`nat` is not written in TypeScript: it is the type of finite, non-negative, integral Numbers,
which array lengths have and counters keep, so that bounds facts can make indexed reads exact.
-/

namespace JS.Types

/-- A literal type's value. Numeric literals use strict equality: either zero contains both signed zeros, and NaN has empty denotation. -/
inductive Lit where
  | bool (b : Bool)
  | num (n : Number)
  | str (s : JSString)
  deriving DecidableEq, Repr, Inhabited

/-- How a property of an object type may be used. An optional property may be absent; when
present, it has the property's type. -/
structure FieldMode where
  readonly : Bool
  optional : Bool
  deriving DecidableEq, Repr, Inhabited

inductive Ty where
  | never
  | unknown
  | undefined
  | null
  | boolean
  | number
  | string
  /-- Finite, non-negative, integral Numbers (including `-0`). -/
  | nat
  | lit (l : Lit)
  | union (members : List Ty)
  | array (elem : Ty) (readonly : Bool)
  | tuple (elems : List Ty) (readonly : Bool)
  /-- An object type: property names, modes and types, without duplicate names. -/
  | object (fields : List (String × FieldMode × Ty))
  /-- `<tparams>(this: recv, params..., ...rest: restElem[]) => result`. A missing argument is
  `undefined`, so a parameter is optional when its type contains `undefined`. -/
  | fn (tparams : List String) (recv : Ty) (params : List Ty) (rest : Option Ty) (result : Ty)
  | var (name : String)
  /-- `typeof N`: the realm's intrinsic object `N`, such as the `Number` and `Array` constructors,
  a nominal type whose values are that built-in object; the library fixes its static members, and
  `call` is the function type it has when called. -/
  | intrinsic (name : String) (call : Option Ty)
  deriving Repr, Inhabited

abbrev Field := String × FieldMode × Ty

theorem sizeOf_lt_of_mem_triple {α β γ} [SizeOf α] [SizeOf β] [SizeOf γ] {a : α} {b : β} {c : γ}
    {l : List (α × β × γ)} (h : (a, b, c) ∈ l) : sizeOf c < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; simp at this; omega

theorem sizeOf_lt_of_mem_option {α} [SizeOf α] {x : α} {o : Option α} (h : x ∈ o) :
    sizeOf x < sizeOf o := by
  cases o <;> simp_all

/-- Termination of recursion through the lists and options in `Ty`. -/
macro "ty_decreasing" : tactic => `(tactic| (simp_wf; first
  | omega
  | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
  | (have := sizeOf_lt_of_mem_triple ‹_ ∈ _›; omega)
  | (have := sizeOf_lt_of_mem_option ‹_ ∈ _›; omega)))

/-! ## Equality -/

mutual

def Ty.beq : Ty → Ty → Bool
  | .never, .never | .unknown, .unknown | .undefined, .undefined | .null, .null
  | .boolean, .boolean | .number, .number | .string, .string | .nat, .nat => true
  | .lit l, .lit k => l == k
  | .var a, .var b => a == b
  | .union ss, .union ts => typesBeq ss ts
  | .array s ro, .array t ro' => s.beq t && ro == ro'
  | .tuple ss ro, .tuple ts ro' => typesBeq ss ts && ro == ro'
  | .object fs, .object gs => fieldsBeq fs gs
  | .fn a r ps rest res, .fn a' r' ps' rest' res' =>
    a == a' && r.beq r' && typesBeq ps ps' && restBeq rest rest' && res.beq res'
  | .intrinsic n c, .intrinsic n' c' => n == n' && restBeq c c'
  | _, _ => false
termination_by s t => sizeOf s + sizeOf t

def typesBeq : List Ty → List Ty → Bool
  | [], [] => true
  | s :: ss, t :: ts => s.beq t && typesBeq ss ts
  | _, _ => false
termination_by ss ts => sizeOf ss + sizeOf ts

def fieldsBeq : List Field → List Field → Bool
  | [], [] => true
  | (n, m, t) :: fs, (n', m', t') :: gs =>
    n == n' && m == m' && t.beq t' && fieldsBeq fs gs
  | _, _ => false
termination_by fs gs => sizeOf fs + sizeOf gs

def restBeq : Option Ty → Option Ty → Bool
  | none, none => true
  | some s, some t => s.beq t
  | _, _ => false
termination_by s t => sizeOf s + sizeOf t

end

mutual

theorem Ty.beq_iff (s t : Ty) : s.beq t = true ↔ s = t := by
  cases s <;> cases t <;>
    simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq, Ty.lit.injEq,
      Ty.union.injEq, Ty.array.injEq, Ty.tuple.injEq, Ty.object.injEq, Ty.fn.injEq,
      Ty.var.injEq, Ty.intrinsic.injEq, reduceCtorEq, Bool.false_eq_true, iff_self]
  case union.union ss ts => exact typesBeq_iff ss ts
  case array.array s ro t ro' => rw [Ty.beq_iff s t]
  case tuple.tuple ss ro ts ro' => rw [typesBeq_iff ss ts]
  case object.object fs gs => exact fieldsBeq_iff fs gs
  case fn.fn a r ps rest res a' r' ps' rest' res' =>
    rw [Ty.beq_iff r r', typesBeq_iff ps ps', restBeq_iff rest rest', Ty.beq_iff res res']
    simp only [and_assoc]
  case intrinsic.intrinsic n c n' c' => rw [restBeq_iff c c']
termination_by sizeOf s + sizeOf t

theorem typesBeq_iff (ss ts : List Ty) : typesBeq ss ts = true ↔ ss = ts := by
  cases ss with
  | nil => cases ts <;> simp [typesBeq]
  | cons s ss =>
    cases ts with
    | nil => simp [typesBeq]
    | cons t ts =>
      simp only [typesBeq, Bool.and_eq_true, List.cons.injEq]
      rw [Ty.beq_iff s t, typesBeq_iff ss ts]
termination_by sizeOf ss + sizeOf ts

theorem fieldsBeq_iff (fs gs : List Field) : fieldsBeq fs gs = true ↔ fs = gs := by
  cases fs with
  | nil => cases gs <;> simp [fieldsBeq]
  | cons f fs =>
    rcases f with ⟨n, m, t⟩
    cases gs with
    | nil => simp [fieldsBeq]
    | cons g gs =>
      rcases g with ⟨n', m', t'⟩
      simp only [fieldsBeq, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
      rw [Ty.beq_iff t t', fieldsBeq_iff fs gs]
      simp only [and_assoc]
termination_by sizeOf fs + sizeOf gs

theorem restBeq_iff (s t : Option Ty) : restBeq s t = true ↔ s = t := by
  cases s with
  | none => cases t <;> simp [restBeq]
  | some s =>
    cases t with
    | none => simp [restBeq]
    | some t => simpa only [restBeq, Option.some.injEq] using Ty.beq_iff s t
termination_by sizeOf s + sizeOf t

end

instance : BEq Ty := ⟨Ty.beq⟩

instance : LawfulBEq Ty where
  eq_of_beq := Ty.beq_iff _ _ |>.mp
  rfl := (Ty.beq_iff _ _).mpr rfl

instance : DecidableEq Ty := fun s t => decidable_of_iff ((s == t) = true) (Ty.beq_iff s t)

/-! ## Numbers in types -/

/-- Whether a Number is a non-negative (or `-0`) integer up to `2^53`, where adding one stays in
range: `2^53 + 1` rounds to `2^53`. -/
def Number.isNatValued (x : Number) : Bool :=
  match x.toRat? with
  | some r => r.den == 1 && decide (0 ≤ r) && decide (r ≤ 2^53)
  | none => false

/-- The literal type of a Number, normalizing `-0`; NaN has none. -/
def Lit.ofNumber? (x : Number) : Option Lit :=
  if x.isNaN then none
  else if x.isZero then some (.num .posZero)
  else some (.num x)

/-- Whether a literal is a natural Number. -/
def Lit.isNat : Lit → Bool
  | .num n => Number.isNatValued n
  | _ => false

/-- The natural number a literal denotes, if it is one. -/
def Lit.toNat? : Lit → Option Nat
  | .num n => if Number.isNatValued n then (n.toRat?.map fun r => r.num.toNat) else none
  | _ => none

/-! ## Display in TypeScript syntax -/

def showString (s : JSString) : String := "\"" ++ s.toString ++ "\""

def Lit.show : Lit → String
  | .bool b => if b then "true" else "false"
  | .num n => n.toJSString.toString
  | .str s => showString s

/-- A type in TypeScript syntax, parenthesized when `atom` and it is a union or function. -/
def Ty.showPrec (atom : Bool) : Ty → String
  | .never => "never"
  | .unknown => "unknown"
  | .undefined => "undefined"
  | .null => "null"
  | .boolean => "boolean"
  | .number => "number"
  | .string => "string"
  | .nat => "nat"
  | .lit l => l.show
  | .union [] => "never"
  | .union [t] => t.showPrec atom
  | .union ms =>
    let s := " | ".intercalate (ms.attach.map fun ⟨m, _⟩ => m.showPrec true)
    if atom then "(" ++ s ++ ")" else s
  | .array t ro => (if ro then "readonly " else "") ++ t.showPrec true ++ "[]"
  | .tuple ts ro =>
    (if ro then "readonly " else "") ++ "[" ++ ", ".intercalate (ts.attach.map fun ⟨t, _⟩ => t.showPrec false) ++ "]"
  | .object [] => "{}"
  | .object fs =>
    "{ " ++ "; ".intercalate (fs.attach.map fun ⟨(n, m, t), _⟩ =>
      (if m.readonly then "readonly " else "") ++ n ++ (if m.optional then "?" else "") ++ ": " ++
        t.showPrec false) ++ " }"
  | .fn tps recv ps rest res =>
    let tparams := if tps.isEmpty then "" else "<" ++ ", ".intercalate tps ++ ">"
    let rest := match rest.attach with
      | some ⟨r, _⟩ => ["...rest: " ++ r.showPrec true ++ "[]"]
      | none => []
    let s := tparams ++ "(" ++ ", ".intercalate (("this: " ++ recv.showPrec false) ::
      ps.attach.map (fun ⟨p, _⟩ => p.showPrec false) ++ rest) ++ ") => " ++ res.showPrec false
    if atom then "(" ++ s ++ ")" else s
  | .var a => a
  | .intrinsic n _ => "typeof " ++ n
termination_by t => sizeOf t
decreasing_by all_goals ty_decreasing

def Ty.show (t : Ty) : String := t.showPrec false

instance : ToString Ty := ⟨Ty.show⟩

/-! ## Unions -/

/-- The members of a type read as a union. -/
def Ty.members : Ty → List Ty
  | .union ms => ms.attach.flatMap fun ⟨m, _⟩ => m.members
  | .never => []
  | t => [t]
termination_by t => sizeOf t
decreasing_by all_goals ty_decreasing

/-- A union of types, flattened, without `never` and duplicates; a single member is itself. -/
def Ty.ofMembers (ts : List Ty) : Ty :=
  match (ts.flatMap Ty.members).eraseDups with
  | [] => .never
  | [t] => t
  | ms => .union ms

def Ty.join (s t : Ty) : Ty := Ty.ofMembers [s, t]

/-! ## Substitution -/

/-- Substitutes types for type variables; bound type parameters shadow the substitution. -/
def Ty.subst (σ : List (String × Ty)) : Ty → Ty
  | .var a => (σ.lookup a).getD (.var a)
  | .union ms => .union (ms.attach.map fun ⟨m, _⟩ => m.subst σ)
  | .array t ro => .array (t.subst σ) ro
  | .tuple ts ro => .tuple (ts.attach.map fun ⟨t, _⟩ => t.subst σ) ro
  | .object fs => .object (fs.attach.map fun ⟨(n, m, t), _⟩ => (n, m, t.subst σ))
  | .fn tps recv ps rest res =>
    let σ' := σ.filter fun (a, _) => !tps.contains a
    .fn tps (recv.subst σ') (ps.attach.map fun ⟨p, _⟩ => p.subst σ')
      (rest.attach.map fun ⟨r, _⟩ => r.subst σ') (res.subst σ')
  | .intrinsic n c => .intrinsic n (c.attach.map fun ⟨g, _⟩ => g.subst σ)
  | t => t
termination_by t => sizeOf t
decreasing_by all_goals ty_decreasing

/-- The type variables a type mentions free. -/
def Ty.freeVars : Ty → List String
  | .var a => [a]
  | .union ms => ms.attach.flatMap fun ⟨m, _⟩ => m.freeVars
  | .array t _ => t.freeVars
  | .tuple ts _ => ts.attach.flatMap fun ⟨t, _⟩ => t.freeVars
  | .object fs => fs.attach.flatMap fun ⟨(_, _, t), _⟩ => t.freeVars
  | .fn tps recv ps rest res =>
    (recv.freeVars ++ res.freeVars ++ ps.attach.flatMap (fun ⟨p, _⟩ => p.freeVars) ++
      (rest.attach.map fun ⟨r, _⟩ => r.freeVars).getD []).filter (!tps.contains ·)
  | .intrinsic _ c => (c.attach.map fun ⟨g, _⟩ => g.freeVars).getD []
  | _ => []
termination_by t => sizeOf t
decreasing_by all_goals ty_decreasing

/-- The type parameters a type binds inside it. -/
def Ty.binders : Ty → List String
  | .union ms => ms.attach.flatMap fun ⟨m, _⟩ => m.binders
  | .array t _ => t.binders
  | .tuple ts _ => ts.attach.flatMap fun ⟨t, _⟩ => t.binders
  | .object fs => fs.attach.flatMap fun ⟨(_, _, t), _⟩ => t.binders
  | .fn tps recv ps rest res =>
    tps ++ recv.binders ++ res.binders ++ ps.attach.flatMap (fun ⟨p, _⟩ => p.binders) ++
      (rest.attach.map fun ⟨r, _⟩ => r.binders).getD []
  | .intrinsic _ c => (c.attach.map fun ⟨g, _⟩ => g.binders).getD []
  | _ => []
termination_by t => sizeOf t
decreasing_by all_goals ty_decreasing

/-- Whether type arguments substitute into the parts of a function type without a binder inside
the parts capturing their type variables. -/
def Ty.argsAvoid (recv : Ty) (ps : List Ty) (rest : Option Ty) (res : Ty) (targs : List Ty) : Bool :=
  targs.all fun u => u.freeVars.all fun a => (recv :: res :: ps ++ rest.toList).all fun t => !t.binders.contains a

/-! ## Subtyping -/

/-- Whether the value of a literal is in a type. -/
def litBelow (l : Lit) : Ty → Bool
  | .unknown => true
  | .union ms => ms.attach.any fun ⟨m, _⟩ => litBelow l m
  | .lit l' => l == l' || match l, l' with
      | .num n, .num n' => Number.equal n n'
      | _, _ => false
  | .boolean => (l matches .bool _)
  | .number => (l matches .num _)
  | .nat => l.isNat
  | .string => (l matches .str _)
  | _ => false
termination_by t => sizeOf t

mutual

/-- Subtyping. Mutable array elements, mutable tuple positions and mutable properties are
invariant; readonly ones are covariant. A mutable tuple is not an array. An object type may forget
properties, but not make up an optional one it does not have, since a hidden property of that
name could have any type. -/
def sub (s t : Ty) : Bool :=
  match s, t with
  | _, .unknown => true
  | .never, _ => true
  | .union ss, t => allSub ss t
  | .boolean, t => litBelow (.bool true) t && litBelow (.bool false) t
  | s, .union ts => subAny s ts
  | .lit l, t => litBelow l t
  | .nat, .nat | .nat, .number => true
  | .undefined, .undefined | .null, .null | .number, .number | .string, .string => true
  | .var a, .var b => a == b
  | .array s ro, .array t ro' => if ro' then sub s t else !ro && sub s t && sub t s
  | .tuple ss ro, .tuple ts ro' => !(ro && !ro') && tupleSub ss ts ro'
  | .tuple ss _, .array t true => allSub ss t
  | .object fs, .object gs => fs == gs || fieldsSub fs gs
  | .fn tps r ps rest res, .fn tps' r' ps' rest' res' =>
    tps == tps' && sub r' r && sub res res' && paramsSub ps rest ps' rest'
  | .intrinsic n c, .intrinsic n' c' => n == n' && c == c'
  | .intrinsic _ (some g), t@(.fn ..) => sub g t
  | _, _ => false
termination_by sizeOf s + sizeOf t

def allSub (ss : List Ty) (t : Ty) : Bool :=
  match ss with
  | [] => true
  | s :: ss => sub s t && allSub ss t
termination_by sizeOf ss + sizeOf t

def subAny (s : Ty) (ts : List Ty) : Bool :=
  match ts with
  | [] => false
  | t :: ts => sub s t || subAny s ts
termination_by sizeOf s + sizeOf ts

/-- Positions of tuples of the same length; mutable positions of the supertype are invariant. -/
def tupleSub (ss ts : List Ty) (ro : Bool) : Bool :=
  match ss, ts with
  | [], [] => true
  | s :: ss, t :: ts => sub s t && (ro || sub t s) && tupleSub ss ts ro
  | _, _ => false
termination_by sizeOf ss + sizeOf ts

/-- Every property of the supertype `gs` is a property of `fs` with a compatible mode and type. -/
def fieldsSub (fs gs : List Field) : Bool :=
  match gs with
  | [] => true
  | (n, m, t) :: gs => fieldSub fs n m t && fieldsSub fs gs
termination_by sizeOf fs + sizeOf gs

def fieldSub (fs : List Field) (gn : String) (gm : FieldMode) (gt : Ty) : Bool :=
  match fs with
  | [] => false
  | (n, m, ft) :: fs =>
    if n == gn then
      (!m.optional || gm.optional) &&
        (if gm.readonly then sub ft gt else !m.readonly && sub ft gt && sub gt ft)
    else fieldSub fs gn gm gt
termination_by sizeOf fs + sizeOf gt

/-- Parameter lists of a function type `S` against those of `T`, where calls through `T` pass
the arguments: contravariantly, an argument a `T` caller may pass, or the `undefined` a missing
argument becomes, must be accepted by `S`. -/
def paramsSub (ps : List Ty) (rest : Option Ty) (ps' : List Ty) (rest' : Option Ty) : Bool :=
  match ps, ps' with
  | [], [] =>
    match rest', rest with
    | some u, some r => sub u r
    | none, some r => sub .unknown r
    | _, _ => true
  | p :: ps, [] =>
    (match rest' with
      | some u => sub u p
      | none => sub .unknown p) && sub .undefined p && paramsSub ps rest [] rest'
  | [], p' :: ps' =>
    (match rest with
      | some r => sub p' r
      | none => true) && paramsSub [] rest ps' rest'
  | p :: ps, p' :: ps' => sub p' p && paramsSub ps rest ps' rest'
termination_by sizeOf ps + sizeOf rest + sizeOf ps' + sizeOf rest'

end

/-- Equivalence: subtyping both ways, which mutable storage requires. -/
def equiv (s t : Ty) : Bool := sub s t && sub t s

end JS.Types
