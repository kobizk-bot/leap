import JS.Types.Library
import JS.Types.Syntax

/-!
# Typing judgments

The declarative typing judgments over the untyped syntax. Types at binders, function types,
the storage types of literals, type arguments and loop invariants are chosen by the rules, not
read from annotations: annotations only guide the checker (`JS.Types.Check`) to a derivation.

`HasType Γ Φ e τ Φt Φf`: in context `Γ` with flow facts `Φ`, evaluating `e` gives a value of
type `τ`; afterwards the facts `Φt` hold if the value is truthy and `Φf` if it is falsy. An
unreachable point (`none`) types everything. Statement judgments give the facts after normal
completion. A `break`, `continue`, `return` or `throw` leaves the facts behind, and the
statement it ends recovers them by weakening its entry facts with its summary
(`Flow.weaken`).

The rules follow the interpreter's evaluation order, so the facts a premise uses hold when the
corresponding evaluation step runs.
-/

namespace JS.Types

open JSString (ofString)

def _root_.JS.Function.kind : Function → FunctionKind
  | .mk _ _ _ _ k => k

def _root_.JS.Function.name : Function → Option String
  | .mk n _ _ _ _ => n

/-- The facts after an expression whose value is not tested. -/
abbrev Fl.val (t f : Fl) : Fl := Fl.join t f

/-- A named function expression binds its own name in its body. -/
def Ctx.withSelf (Γ : Ctx) (f : Function) (F : Ty) : Ctx :=
  match f with
  | .mk (some x) _ _ _ .normal => { Γ with vars := (x, ⟨F, false⟩) :: Γ.vars }
  | _ => Γ

/-- The context of a function body: its parameters, type parameters, receiver and result
types, and the variables closures created in it assign. -/
def Ctx.enter (Γ : Ctx) (pdecls : List (String × VarTy)) (tps : List String) (recv res : Ty)
    (closureWritten : List String) : Ctx where
  vars := pdecls ++ Γ.vars
  tvars := tps ++ Γ.tvars
  this := recv
  ret := res
  locals := pdecls.map (·.1)
  closureWritten := closureWritten
  jumps := []

def selfName : Function → List String
  | .mk (some x) _ _ _ .normal => [x]
  | _ => []

/-- The facts that enter a function body from outside: none, all bindings in scope being
initialized when the function can be called. -/
def entryFlow (names : List String) : Flow := { uninit := names }

/-- The minimum length of an array an initializer evaluates to, from bounds facts on a variable. -/
def minLength (Φ : Flow) : Expr → Nat
  | .ident a => Φ.bounds.foldl (fun n => fun | (.lit m, b) => if b == a then max n (m + 1) else n | _ => n) 0
  | _ => 0

/-- The facts a test of the discriminant `d` against the literal type `v` gives. -/
def caseFlow (Γ : Ctx) (Φ : Flow) (d : Expr) (v : Ty) (eq : Bool) : Fl :=
  match d with
  | .ident x => match Φ.typeOf Γ x with
    | some t => Φ.refine x (t.narrowEq v eq)
    | none => some Φ
  | .member (.ident x) f => match Φ.typeOf Γ x with
    | some t => Φ.refine x (t.narrowField f v eq)
    | none => some Φ
  | _ => some Φ

/-- The facts on entering the clause with the given test, before falling through from the
previous clause. -/
def clauseFlow (Γ : Ctx) (Φ : Flow) (d : Expr) : Option Expr → Fl
  | none => some Φ
  | some t => match litExprTy t with
    | some v => caseFlow Γ Φ d v true
    | none => some Φ

/-- The facts when no case test matched. -/
def noMatchFlow (Γ : Ctx) (Φ : Flow) (d : Expr) : List (Option Expr) → Fl
  | [] => some Φ
  | some t :: ts => match litExprTy t with
    | some v => (caseFlow Γ Φ d v false).bind fun Φ => noMatchFlow Γ Φ d ts
    | none => noMatchFlow Γ Φ d ts
  | none :: ts => noMatchFlow Γ Φ d ts

/-- Whether an assignment target is a property or element place, whose reference is evaluated
before the value. -/
def _root_.JS.Expr.isPlace : Expr → Bool
  | .member .. | .index .. => true
  | _ => false

/-- A JavaScript property key that is a Lean name. -/
def keyName (k : JSString) : Option String :=
  if ofString k.toString = k then some k.toString else none

/-- How an assignment target is written: a variable, a property, or an array element whose index
must still be in bounds when the value is written. -/
inductive Place where
  | var (x : String)
  | prop
  | elem (a : String) (i : Idx)

def Place.valid (Φ : Flow) : Place → Bool
  | .elem a i => Φ.hasBound i a
  | _ => true

def Place.after (Φ : Flow) (t : Ty) : Place → Flow
  | .var x => Φ.assign x t
  | _ => Φ

def Fl.placeValid : Fl → Place → Bool
  | none, _ => true
  | some Φ, p => p.valid Φ

def Fl.placeAfter : Fl → Ty → Place → Fl
  | none, _, _ => none
  | some Φ, t, p => some (p.after Φ t)

/-- The facts at the `break` and `continue` statements that leave a statement. -/
abbrev Jumps := List (JumpRef × Flow)

/-- The facts at the jumps that satisfy `p`, joined. -/
def Jumps.flow (J : Jumps) (p : JumpRef → Bool) : Fl :=
  J.foldl (fun acc (j, Φ) => if p j then Fl.join acc (some Φ) else acc) none

def Jumps.rest (J : Jumps) (p : JumpRef → Bool) : Jumps := J.filter (!p ·.1)

def Jumps.mapFlows (J : Jumps) (g : Flow → Flow) : Jumps := J.map fun (j, Φ) => (j, g Φ)

def isBreak : JumpRef → Bool := fun (b, l) => b && l.isNone

/-- A `continue` of the loop with labels `L`. -/
def isContinue (L : List String) : JumpRef → Bool := fun (b, l) => !b && (l.isNone || l.any L.contains)

def isLoopJump (L : List String) (j : JumpRef) : Bool := isBreak j || isContinue L j

def isBreakOf (l : String) : JumpRef → Bool := fun (b, l') => b && l' == some l

/-- Whether a callee is a property reference, which passes its base as the receiver. -/
def isPropRef : Expr → Bool
  | .member .. | .index .. => true
  | _ => false

mutual

inductive HasType : Ctx → Fl → Expr → Ty → Fl → Fl → Prop
  | dead : e.inFragment = true → HasType Γ none e .never none none
  | subsume : HasType Γ Φ e s t f → sub s τ = true → HasType Γ Φ e τ t f
  | num : Lit.ofNumber? n = some l → HasType Γ (some Φ) (.num n) (.lit l) (some Φ) (some Φ)
  /-- A negated literal, such as `-1`, has a literal type. -/
  | negLit : Lit.ofNumber? n.neg = some l →
      HasType Γ (some Φ) (.unary .neg (.num n)) (.lit l) (some Φ) (some Φ)
  | nan : n.isNaN = true → HasType Γ (some Φ) (.num n) .number (some Φ) (some Φ)
  | str : HasType Γ (some Φ) (.str s) (.lit (.str s)) (some Φ) (some Φ)
  | bool : HasType Γ (some Φ) (.bool b) (.lit (.bool b)) (some Φ) (some Φ)
  | null : HasType Γ (some Φ) .null .null (some Φ) (some Φ)
  | undefined : HasType Γ (some Φ) .undefined .undefined (some Φ) (some Φ)
  | template : strs.length = subs.length + 1 → HasSubs Γ (some Φ) subs Φ' →
      HasType Γ (some Φ) (.template strs subs) .string Φ' Φ'
  | ident : Γ.lookup x = some vt → Φ.uninit.contains x = false → Φ.typeOf Γ x = some τ →
      HasType Γ (some Φ) (.ident x) τ (Φ.refine x (τ.narrowTruthy true)) (Φ.refine x (τ.narrowTruthy false))
  | this : HasType Γ (some Φ) .this Γ.this (some Φ) (some Φ)
  | array : HasElems Γ (some Φ) elems τ Φ' → Γ.wf τ = true →
      HasType Γ (some Φ) (.array elems) (.array τ false) Φ' Φ'
  | tuple : HasTupleElems Γ (some Φ) elems ts Φ' → Γ.wf (.tuple ts false) = true →
      HasType Γ (some Φ) (.array elems) (.tuple ts false) Φ' Φ'
  | object : HasProps Γ (some Φ) props present Φ' → storageOK present fs = true →
      Γ.wf (.object fs) = true → HasType Γ (some Φ) (.object props) (.object fs) Φ' Φ'
  | function : f.kind = .normal ∨ (f.kind = .arrow ∧ f.name = none) → Γ.fresh (selfName f) = true → Γ.wf F = true → HasFunction (Γ.withSelf f F) f F →
      HasType Γ (some Φ) (.function f) F (some (Φ.capture f.summary.closure.inner))
        (some (Φ.capture f.summary.closure.inner))
  | numeric : op = .neg ∨ op = .plus ∨ op = .bitNot → HasType Γ (some Φ) e τ t f →
      sub τ .number = true → HasType Γ (some Φ) (.unary op e) .number (Fl.val t f) (Fl.val t f)
  | not : HasType Γ (some Φ) e τ t f → HasType Γ (some Φ) (.unary .not e) .boolean f t
  | typeof : HasType Γ (some Φ) e τ t f → HasType Γ (some Φ) (.unary .typeof e) .string (Fl.val t f) (Fl.val t f)
  | void : HasType Γ (some Φ) e τ t f → HasType Γ (some Φ) (.unary .void e) .undefined (Fl.val t f) (Fl.val t f)
  | binary : HasType Γ (some Φ) a s at' af → HasType Γ (Fl.val at' af) b t bt bf → binopTy op s t = some τ →
      HasType Γ (some Φ) (.binary op a b) τ (Fl.val bt bf) (Fl.val bt bf)
  /-- `i < a.length` bounds the index `i`. -/
  | boundLt : idxOf? i = some I → HasType Γ (some Φ) i s t f → sub s .nat = true →
      Φ.uninit.contains a = false → Φ.typeOf Γ a = some (.array e ro) →
      HasType Γ (some Φ) (.binary .lt i (.member (.ident a) "length")) .boolean (some (Φ.addBound I a)) (some Φ)
  /-- `a.length > i` bounds the index `i`. -/
  | boundGt : idxOf? i = some I → HasType Γ (some Φ) i s t f → sub s .nat = true →
      Φ.uninit.contains a = false → Φ.typeOf Γ a = some (.array e ro) →
      HasType Γ (some Φ) (.binary .gt (.member (.ident a) "length") i) .boolean (some (Φ.addBound I a)) (some Φ)
  /-- `a.length === 0` and `a.length !== 0` bound the index `0` when false and true. -/
  | lengthZero : eqSense op = some eq → Number.isZero z = true → Φ.uninit.contains a = false → Φ.typeOf Γ a = some (.array e ro) →
      HasType Γ (some Φ) (.binary op (.member (.ident a) "length") (.num z)) .boolean
        (if eq then some Φ else some (Φ.addBound (.lit 0) a))
        (if eq then some (Φ.addBound (.lit 0) a) else some Φ)
  | eqTypeof : eqSense op = some eq → Γ.lookup x = some vt → Φ.uninit.contains x = false →
      Φ.typeOf Γ x = some τ →
      HasType Γ (some Φ) (.binary op (.unary .typeof (.ident x)) (.str tag)) .boolean
        (Φ.refine x (τ.narrowTypeof tag.toString eq)) (Φ.refine x (τ.narrowTypeof tag.toString !eq))
  | eqLit : eqSense op = some eq → Γ.lookup x = some vt → Φ.uninit.contains x = false →
      Φ.typeOf Γ x = some τ → litExprTy l = some v →
      HasType Γ (some Φ) (.binary op (.ident x) l) .boolean
        (Φ.refine x (τ.narrowEq v eq)) (Φ.refine x (τ.narrowEq v !eq))
  /-- `x == null` and `x != null`, which test for `null` and `undefined` alike. -/
  | eqNullish : looseSense op = some eq → Γ.lookup x = some vt → Φ.uninit.contains x = false →
      Φ.typeOf Γ x = some τ → isNullishLit l = true →
      HasType Γ (some Φ) (.binary op (.ident x) l) .boolean
        (Φ.refine x (τ.narrowNullish eq)) (Φ.refine x (τ.narrowNullish !eq))
  | eqField : eqSense op = some eq → Γ.lookup x = some vt → Φ.uninit.contains x = false →
      Φ.typeOf Γ x = some τ → τ.readField fname = some ft → litExprTy l = some v →
      HasType Γ (some Φ) (.binary op (.member (.ident x) fname) l) .boolean
        (Φ.refine x (τ.narrowField fname v eq)) (Φ.refine x (τ.narrowField fname v !eq))
  | and : HasType Γ (some Φ) a s at' af → HasType Γ at' b t bt bf →
      HasType Γ (some Φ) (.logical .and a b) (Ty.join (s.narrowTruthy false) t) bt (Fl.join af bf)
  | or : HasType Γ (some Φ) a s at' af → HasType Γ af b t bt bf →
      HasType Γ (some Φ) (.logical .or a b) (Ty.join (s.narrowTruthy true) t) (Fl.join at' bt) bf
  | nullish : HasType Γ (some Φ) a s at' af → HasType Γ (Fl.val at' af) b t bt bf →
      HasType Γ (some Φ) (.logical .nullish a b) (Ty.join s.nonNullish t)
        (Fl.join (Fl.val at' af) (Fl.val bt bf)) (Fl.join (Fl.val at' af) (Fl.val bt bf))
  | cond : HasType Γ (some Φ) c s ct cf → HasType Γ ct a t at' af → HasType Γ cf b u bt bf →
      HasType Γ (some Φ) (.cond c a b) (Ty.join t u) (Fl.join at' bt) (Fl.join af bf)
  | assign : HasPlace Γ (some Φ) target pl r w Φ₁ → HasType Γ Φ₁ v s t f → sub s w = true →
      Fl.placeValid (Fl.val t f) pl = true →
      HasType Γ (some Φ) (.assign none target v) s (Fl.placeAfter (Fl.val t f) s pl)
        (Fl.placeAfter (Fl.val t f) s pl)
  | destructure : target.isPattern = true → HasType Γ (some Φ) v s t f → AssignsTarget Γ (Fl.val t f) target s Φ' →
      HasType Γ (some Φ) (.assign none target v) s Φ' Φ'
  | assignOp : HasPlace Γ (some Φ) target pl r w Φ₁ → HasType Γ Φ₁ v s t f → binopTy op r s = some τ →
      sub τ w = true → Fl.placeValid (Fl.val t f) pl = true →
      HasType Γ (some Φ) (.assign (some op) target v) τ (Fl.placeAfter (Fl.val t f) τ pl)
        (Fl.placeAfter (Fl.val t f) τ pl)
  | update : HasPlace Γ (some Φ) target pl r w Φ₁ → sub r .number = true →
      n = (if incr && sub r .nat then Ty.nat else .number) → sub n w = true →
      Fl.placeValid Φ₁ pl = true →
      HasType Γ (some Φ) (.update incr pre target) (if pre then n else r) (Fl.placeAfter Φ₁ n pl)
        (Fl.placeAfter Φ₁ n pl)
  | member : HasType Γ (some Φ) o s t f → memberTy s name = some τ →
      HasType Γ (some Φ) (.member o name) τ (Fl.val t f) (Fl.val t f)
  /-- An element read within bounds. -/
  | elem : idxOf? k = some I → Φ.uninit.contains a = false → Φ.typeOf Γ a = some (.array τ ro) → HasType Γ (some Φ) k s t f →
      Φ.hasBound I a = true → HasType Γ (some Φ) (.index (.ident a) k) τ (some Φ) (some Φ)
  | index : HasType Γ (some Φ) o s ot of → HasType Γ (Fl.val ot of) k u kt kf → indexTy s u = some τ →
      HasType Γ (some Φ) (.index o k) τ (Fl.val kt kf) (Fl.val kt kf)
  /-- A method call: the receiver is the base. -/
  | callMethod : HasType Γ (some Φ) o s ot of → methodTy s m = some (.fn tps recv ps rest res) →
      targs.length = tps.length → targs.all Γ.wf = true → Ty.argsAvoid recv ps rest res targs = true →
      sub s (recv.subst (tps.zip targs)) = true →
      HasArgs Γ (Fl.val ot of) args (ps.map (·.subst (tps.zip targs))) (rest.map (·.subst (tps.zip targs))) Φa →
      Fl.callable Φa = true →
      HasType Γ (some Φ) (.call (.member o m) args) (res.subst (tps.zip targs))
        (Φa.map (·.afterCall Γ)) (Φa.map (·.afterCall Γ))
  /-- `Array.isArray(x)`, with `A` holding the intrinsic `Array`, narrows the current type of `x`;
  the built-in changes nothing. -/
  | isArray : Γ.lookup a = some va → Φ.uninit.contains a = false → Φ.typeOf Γ a = some (.intrinsic "Array" c) →
      Γ.lookup x = some vt → Φ.uninit.contains x = false → Φ.typeOf Γ x = some τ →
      HasType Γ (some Φ) (.call (.member (.ident a) "isArray") [.expr (.ident x)]) .boolean
        (Φ.refine x (τ.narrowArray true)) (Φ.refine x (τ.narrowArray false))
  /-- Constructing with an intrinsic object, which runs no code of the program, without arguments
  beyond its parameters: an error with a message. -/
  | construct : HasType Γ (some Φ) callee (.intrinsic n c) t f → intrinsicConstruct n = some ps →
      args.length ≤ ps.length → HasArgs Γ (Fl.val t f) args ps none Φa →
      HasType Γ (some Φ) (.new callee args) .unknown Φa Φa
  /-- A call of a function value: the receiver is `undefined`. -/
  | call : isPropRef callee = false → HasType Γ (some Φ) callee (.fn tps recv ps rest res) ct cf →
      targs.length = tps.length → targs.all Γ.wf = true → Ty.argsAvoid recv ps rest res targs = true →
      sub .undefined (recv.subst (tps.zip targs)) = true →
      HasArgs Γ (Fl.val ct cf) args (ps.map (·.subst (tps.zip targs))) (rest.map (·.subst (tps.zip targs))) Φa →
      Fl.callable Φa = true →
      HasType Γ (some Φ) (.call callee args) (res.subst (tps.zip targs))
        (Φa.map (·.afterCall Γ)) (Φa.map (·.afterCall Γ))
  | seq : HasType Γ (some Φ) a s at' af → HasType Γ (Fl.val at' af) b t bt bf →
      HasType Γ (some Φ) (.seq a b) t bt bf

/-- The substitutions of a template literal: primitive values, converted without running code. -/
inductive HasSubs : Ctx → Fl → List Expr → Fl → Prop
  | nil : HasSubs Γ Φ [] Φ
  | cons : HasType Γ Φ e τ t f → τ.isPrimitive = true → HasSubs Γ (Fl.val t f) es Φ' →
      HasSubs Γ Φ (e :: es) Φ'

/-- The elements of an array literal with elements of type `τ`: expressions and spread iterables,
without holes. -/
inductive HasElems : Ctx → Fl → List ArrayElem → Ty → Fl → Prop
  | nil : HasElems Γ Φ [] τ Φ
  | expr : HasType Γ Φ e s t f → sub s τ = true → HasElems Γ (Fl.val t f) es τ Φ' →
      HasElems Γ Φ (.expr e :: es) τ Φ'
  | spread : HasType Γ Φ e s t f → s.iterElem = some u → sub u τ = true →
      HasElems Γ (Fl.val t f) es τ Φ' → HasElems Γ Φ (.spread e :: es) τ Φ'

/-- The elements of an array literal stored as a tuple. -/
inductive HasTupleElems : Ctx → Fl → List ArrayElem → List Ty → Fl → Prop
  | nil : HasTupleElems Γ Φ [] [] Φ
  | expr : HasType Γ Φ e s t f → sub s τ = true → HasTupleElems Γ (Fl.val t f) es ts Φ' →
      HasTupleElems Γ Φ (.expr e :: es) (τ :: ts) Φ'

/-- The properties of an object literal, with their keys and value types. -/
inductive HasProps : Ctx → Fl → List PropDef → List (String × Ty) → Fl → Prop
  | nil : HasProps Γ Φ [] [] Φ
  | init : keyName k = some n → k ≠ ofString "__proto__" → HasType Γ Φ v s t f →
      HasProps Γ (Fl.val t f) ps present Φ' → HasProps Γ Φ (.init (.lit k) v :: ps) ((n, s) :: present) Φ'
  /-- A method: a function value of kind `method`, whose receiver type is declared. -/
  | method : keyName k = some n → k ≠ ofString "__proto__" → g.kind = .method → Γ.wf F = true →
      HasFunction Γ g F →
      HasProps Γ (Φ.map (·.capture g.summary.closure.inner)) ps present Φ' →
      HasProps Γ Φ (.method .method (.lit k) g :: ps) ((n, F) :: present) Φ'

/-- Arguments for parameters `ps` and an optional rest element type. A missing argument is
`undefined`; arguments beyond the parameters go to the rest parameter, or are evaluated and
ignored without one; a spread argument fills only the rest parameter. -/
inductive HasArgs : Ctx → Fl → List ArrayElem → List Ty → Option Ty → Fl → Prop
  | nil : (∀ p ∈ ps, sub .undefined p = true) → HasArgs Γ Φ [] ps rest Φ
  | expr : HasType Γ Φ e s t f → sub s p = true → HasArgs Γ (Fl.val t f) es ps rest Φ' →
      HasArgs Γ Φ (.expr e :: es) (p :: ps) rest Φ'
  | extra : HasType Γ Φ e s t f → (∀ r, rest = some r → sub s r = true) →
      HasArgs Γ (Fl.val t f) es [] rest Φ' → HasArgs Γ Φ (.expr e :: es) [] rest Φ'
  | spread : HasType Γ Φ e s t f → s.iterElem = some u → sub u r = true →
      HasArgs Γ (Fl.val t f) es [] (some r) Φ' → HasArgs Γ Φ (.spread e :: es) [] (some r) Φ'

/-- An assignment target: its place, the type reading it gives, and the type it accepts. -/
inductive HasPlace : Ctx → Fl → Expr → Place → Ty → Ty → Fl → Prop
  | var : Γ.lookup x = some vt → vt.mutable = true → Φ.uninit.contains x = false →
      Φ.typeOf Γ x = some r → HasPlace Γ (some Φ) (.ident x) (.var x) r vt.ty (some Φ)
  | prop : HasType Γ (some Φ) o s t f → s.writeField name = some w → s.readField name = some r →
      HasPlace Γ (some Φ) (.member o name) .prop r w (Fl.val t f)
  | elem : idxOf? k = some I → Φ.uninit.contains a = false → Φ.typeOf Γ a = some (.array τ false) → HasType Γ (some Φ) k s t f →
      Φ.hasBound I a = true → HasPlace Γ (some Φ) (.index (.ident a) k) (.elem a I) τ τ (some Φ)
  | tupleElem : HasType Γ (some Φ) o (.tuple ts false) t f → Lit.ofNumber? n = some l →
      l.toNat? = some i → ts[i]? = some τ →
      HasPlace Γ (some Φ) (.index o (.num n)) .prop τ τ (Fl.val t f)

/-- Binding a pattern to a value of type `τ`, which has at least `n` elements if it is an array,
initializing the names it binds. -/
inductive BindsPattern : Ctx → Fl → Pattern → Ty → Nat → Fl → Prop
  | dead : p.inFragment = true → BindsPattern Γ none p τ n none
  | ident : Γ.lookup x = some vt → sub τ vt.ty = true → Φ.uninit.contains x = true →
      BindsPattern Γ (some Φ) (.ident x) τ n (some (Φ.init x τ))
  | default : HasType Γ (some Φ) d δ t f →
      BindsPattern Γ (Fl.join (some Φ) (Fl.val t f)) p (Ty.join τ.defined δ) 0 Φ' →
      BindsPattern Γ (some Φ) (.default p d) τ n Φ'
  | array : τ.restElem 0 ≠ none → BindsElems Γ (some Φ) τ n 0 elems rest Φ' →
      BindsPattern Γ (some Φ) (.array elems rest) τ n Φ'
  | object : BindsProps Γ (some Φ) τ props Φ' → BindsPattern Γ (some Φ) (.object props none) τ n Φ'

inductive BindsElems : Ctx → Fl → Ty → Nat → Nat → List (Option Pattern) → Option Pattern → Fl → Prop
  | nil : BindsElems Γ Φ src n i [] none Φ
  | rest : src.restElem i = some u → BindsPattern Γ Φ r (.array u false) 0 Φ' →
      BindsElems Γ Φ src n i [] (some r) Φ'
  | hole : BindsElems Γ Φ src n (i + 1) es rest Φ' → BindsElems Γ Φ src n i (none :: es) rest Φ'
  | elem : src.elemAt n i = some τ → BindsPattern Γ Φ q τ 0 Φ₁ →
      BindsElems Γ Φ₁ src n (i + 1) es rest Φ' → BindsElems Γ Φ src n i (some q :: es) rest Φ'

inductive BindsProps : Ctx → Fl → Ty → List (PropName × Pattern) → Fl → Prop
  | nil : BindsProps Γ Φ τ [] Φ
  | cons : keyName k = some n → τ.readField n = some ρ → BindsPattern Γ Φ q ρ 0 Φ₁ →
      BindsProps Γ Φ₁ τ ps Φ' → BindsProps Γ Φ τ ((.lit k, q) :: ps) Φ'

/-- Binding the parameters to arguments of the parameter types. -/
inductive BindsParams : Ctx → Fl → List Pattern → List Ty → Fl → Prop
  | nil : BindsParams Γ Φ [] [] Φ
  | cons : BindsPattern Γ Φ p τ 0 Φ₁ → BindsParams Γ Φ₁ ps ts Φ' →
      BindsParams Γ Φ (p :: ps) (τ :: ts) Φ'

inductive BindsRest : Ctx → Fl → Option Pattern → Option Ty → Fl → Prop
  | none : BindsRest Γ Φ none none Φ
  | some : BindsPattern Γ Φ r (.array u false) 0 Φ' → BindsRest Γ Φ (some r) (some u) Φ'

/-- The declarators of a `let` or `const` declaration. -/
inductive HasDecls : Ctx → Fl → DeclKind → List (Pattern × Option Expr) → Fl → Prop
  | nil : HasDecls Γ Φ k [] Φ
  | init : HasType Γ (some Φ) e s t f → BindsPattern Γ (Fl.val t f) p s (minLength Φ e) Φ₁ →
      HasDecls Γ Φ₁ k ds Φ' → HasDecls Γ (some Φ) k ((p, some e) :: ds) Φ'
  | uninit : BindsPattern Γ (some Φ) (.ident x) .undefined 0 Φ₁ → HasDecls Γ Φ₁ .let ds Φ' →
      HasDecls Γ (some Φ) .let ((.ident x, none) :: ds) Φ'
  | dead : Stmt.declsInFragment ds = true → HasDecls Γ none k ds none

/-- A function value of type `F`: its parameters bound to arguments of the parameter types and
its body typed in a context where every binding in scope is initialized; a body that completes
normally returns `undefined`. -/
inductive HasFunction : Ctx → Function → Ty → Prop
  | mk : params.length = ps.length → restPat.isSome = rest.isSome →
      (kind = .normal ∨ kind = .arrow ∨ kind = .method) → tps.all (!Γ.tvars.contains ·) = true →
      pdecls.map (·.1) = Pattern.listNames params ++ Pattern.restNames restPat →
      pdecls.all (·.2.mutable) = true → Γ.fresh (pdecls.map (·.1)) = true →
      pdecls.all (Γ'.wf ·.2.ty) = true →
      Γ' = Γ.enter pdecls tps (if kind = .arrow then Γ.this else recv) res
        (Function.mk name params restPat body kind).summary.innerAssigned →
      BindsParams Γ' (some (entryFlow (pdecls.map (·.1)))) params ps Φp →
      BindsRest Γ' Φp restPat rest Φr →
      HasScope Γ' Φr body Φend [] →
      (Φend.isSome → sub .undefined res = true) →
      (Function.mk name params restPat body kind).summary.closure.innerAssigned.all
        (fun y => (Γ.lookup y).all (·.mutable)) = true →
      HasFunction Γ (.mk name params restPat body kind) (.fn tps recv ps rest res)

/-- A statement list in a new scope: its `let`, `const` and function declarations get types,
the functions are typed, and the declarations are in their temporal dead zone until reached. -/
inductive HasScope : Ctx → Fl → List Stmt → Fl → Jumps → Prop
  | dead : Stmt.listInFragment body = true → HasScope Γ none body none []
  | mk : decls.map (·.1) = (scopeNames body).map (·.1) →
      (decls.map (·.2.mutable)) = (scopeNames body).map (·.2) →
      Γ.fresh (decls.map (·.1)) = true → decls.all (Γ.wf ·.2.ty) = true →
      (∀ x g vt, Stmt.funDecl x g ∈ body → (Γ.extend decls).lookup x = some vt →
        HasFunction (Γ.extend decls) g vt.ty) →
      HasStmts (Γ.extend decls)
        (some ((Φ.declare ((lexicalNames body).map (·.1))).capture
          (Stmt.summaries (body.filter (· matches .funDecl ..))).inner)) body Φend J →
      HasScope Γ (some Φ) body (Φend.map (·.drop (decls.map (·.1))))
        (J.mapFlows (·.drop (decls.map (·.1))))

/-- A statement list. Its `let` and `const` declarations are directly in it, where the scope
declares their names: a lexical declaration is not a statement of its own. -/
inductive HasStmts : Ctx → Fl → List Stmt → Fl → Jumps → Prop
  | nil : HasStmts Γ Φ [] Φ []
  | cons : HasStmt Γ Φ [] s Φ₁ J₁ → HasStmts Γ Φ₁ ss Φ' J₂ → HasStmts Γ Φ (s :: ss) Φ' (J₁ ++ J₂)
  | decl : k = .let ∨ k = .const → HasDecls Γ (some Φ) k decls Φ₁ → HasStmts Γ Φ₁ ss Φ' J →
      HasStmts Γ (some Φ) (.decl k decls :: ss) Φ' J

/-- A statement with the labels directly preceding it: the facts after it completes normally,
and those at the `break` and `continue` statements that leave it. -/
inductive HasStmt : Ctx → Fl → List String → Stmt → Fl → Jumps → Prop
  | dead : s.inFragment = true → HasStmt Γ none L s none []
  | expr : HasType Γ (some Φ) e τ t f → HasStmt Γ (some Φ) L (.expr e) (Fl.val t f) []
  | funDecl : (Stmt.funDecl x f).inFragment = true → HasStmt Γ (some Φ) L (.funDecl x f) (some Φ) []
  | empty : HasStmt Γ (some Φ) L .empty (some Φ) []
  | block : HasScope Γ (some Φ) body Φ' J → HasStmt Γ (some Φ) L (.block body) Φ' J
  | ite : HasType Γ (some Φ) c τ t f → HasStmt Γ t [] s₁ Φ₁ J₁ → HasStmt Γ f [] s₂ Φ₂ J₂ →
      HasStmt Γ (some Φ) L (.if c s₁ (some s₂)) (Fl.join Φ₁ Φ₂) (J₁ ++ J₂)
  | ifThen : HasType Γ (some Φ) c τ t f → HasStmt Γ t [] s₁ Φ₁ J₁ →
      HasStmt Γ (some Φ) L (.if c s₁ none) (Fl.join Φ₁ f) J₁
  /-- A loop with invariant facts `Φh` at the test, which the facts at the end of the body and
  at its `continue` statements imply. -/
  | whileLoop : Flow.le Γ Φ Φh = true → HasType Γ (some Φh) c τ t f →
      HasStmt (Γ.pushJump (.loop L)) t [] body Φe J → Fl.le Γ Φe (some Φh) = true →
      Fl.le Γ (J.flow (isContinue L)) (some Φh) = true →
      HasStmt Γ (some Φ) L (.while c body) (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L))
  | doWhileLoop : Flow.le Γ Φ Φh = true → HasStmt (Γ.pushJump (.loop L)) (some Φh) [] body Φe J →
      HasType Γ (Fl.join Φe (J.flow (isContinue L))) c τ t f → Fl.le Γ t (some Φh) = true →
      HasStmt Γ (some Φ) L (.doWhile body c) (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L))
  | forLoop : HasFor Γ Φ L (.for none test update body) Φ' J →
      HasStmt Γ (some Φ) L (.for none test update body) Φ' J
  | forExpr : HasType Γ (some Φ) e τ t f → Fl.val t f = some Φ₀ →
      HasFor Γ Φ₀ L (.for (some (.expr e)) test update body) Φ' J →
      HasStmt Γ (some Φ) L (.for (some (.expr e)) test update body) Φ' J
  | forDecl : k = .let ∨ k = .const → decls.map (·.1) = declNames ds →
      decls.all (fun d => d.2.mutable == (k == .let)) = true → Γ.fresh (decls.map (·.1)) = true →
      decls.all (Γ.wf ·.2.ty) = true →
      HasDecls (Γ.extend decls) (some (Φ.declare (declNames ds))) k ds (some Φ₀) →
      HasFor (Γ.extend decls) Φ₀ L (.for (some (.decl k ds)) test update body) Φ' J →
      HasStmt Γ (some Φ) L (.for (some (.decl k ds)) test update body)
        (Φ'.map (·.drop (declNames ds))) (J.mapFlows (·.drop (declNames ds)))
  | forOf : k = .let ∨ k = .const → decls.map (·.1) = target.names →
      decls.all (fun d => d.2.mutable == (k == .let)) = true → Γ.fresh (decls.map (·.1)) = true →
      decls.all (Γ.wf ·.2.ty) = true →
      HasType Γ (some Φ) iter s t f → s.iterElem = some u → Fl.le Γ (Fl.val t f) (some Φh) = true →
      BindsPattern (Γ.extend decls) (some (Φh.declare target.names)) target u 0 Φb →
      HasStmt ((Γ.extend decls).pushJump (.loop L)) Φb [] body Φe J →
      Fl.le Γ (Φe.map (·.drop target.names)) (some Φh) = true →
      Fl.le Γ ((J.flow (isContinue L)).map (·.drop target.names)) (some Φh) = true →
      HasStmt Γ (some Φ) L (.forOf (some k) target iter body)
        (Fl.join (some Φh) ((J.flow isBreak).map (·.drop target.names)))
        ((J.rest (isLoopJump L)).mapFlows (·.drop target.names))
  | ret : HasType Γ (some Φ) e s t f → sub s Γ.ret = true → Fl.callable (Fl.val t f) = true →
      HasStmt Γ (some Φ) L (.return (some e)) none []
  | retUndefined : sub .undefined Γ.ret = true → Φ.callable = true →
      HasStmt Γ (some Φ) L (.return none) none []
  | brk : Γ.canBreak l = true → Φ.callable = true → HasStmt Γ (some Φ) L (.break l) none [((true, l), Φ)]
  | cont : Γ.canContinue l = true → Φ.callable = true →
      HasStmt Γ (some Φ) L (.continue l) none [((false, l), Φ)]
  | throw : HasType Γ (some Φ) e s t f → Fl.callable (Fl.val t f) = true →
      HasStmt Γ (some Φ) L (.throw e) none []
  /-- `try`: a handler starts from the facts that hold anywhere in the block, and a finalizer
  from those that hold anywhere in the block and handler; leaving through the finalizer weakens
  facts by it. -/
  | tryCatch : HasScope Γ (some Φ) block Φb Jb →
      HasHandler Γ (Φ.weaken Γ (Stmt.summaries block)) handler Φh Jh →
      HasStmt Γ (some Φ) L (.try block handler none) (Fl.join Φb Φh) (Jb ++ Jh)
  | tryFinally : HasScope Γ (some Φ) block Φb Jb →
      HasHandler Γ (Φ.weaken Γ (Stmt.summaries block)) handler Φh Jh →
      HasScope Γ (some (Φ.weaken Γ (Stmt.summaries block ++ Stmt.handlerSummary handler))) fin Φf Jf →
      HasStmt Γ (some Φ) L (.try block handler (some fin))
        (bif Φf.isSome then (Fl.join Φb Φh).map (·.weaken Γ (Stmt.summaries fin)) else none)
        ((bif Φf.isSome then (Jb ++ Jh).mapFlows (·.weaken Γ (Stmt.summaries fin)) else []) ++ Jf)
  | labeled : HasStmt (Γ.pushJump (.label l)) (some Φ) (L ++ [l]) s Φs J →
      HasStmt Γ (some Φ) L (.labeled l s) (Fl.join Φs (J.flow (isBreakOf l))) (J.rest (isBreakOf l))
  /-- `switch` with literal case tests and no declarations in its clauses. -/
  | switch : HasType Γ (some Φ) d δ t f → Fl.val t f = some Φd →
      cases.all (fun c => c.1.all (litExprTy · |>.isSome)) = true →
      scopeNames (cases.flatMap (·.2)) = [] → (cases.flatMap (·.2)).all (!· matches .decl ..) = true →
      (cases.filter (·.1.isNone)).length ≤ 1 →
      HasCases (Γ.pushJump .switch) Φd d none cases Φend J →
      HasStmt Γ (some Φ) L (.switch d cases)
        (Fl.join Φend (Fl.join
          (bif cases.any (·.1.isNone) then none else noMatchFlow Γ Φd d (cases.map (·.1)))
          (J.flow isBreak)))
        (J.rest isBreak)

/-- The clauses of a switch, each entered by its test or by falling through from the previous
clause. -/
inductive HasCases : Ctx → Flow → Expr → Fl → List (Option Expr × List Stmt) → Fl → Jumps → Prop
  | nil : HasCases Γ Φd d fall [] fall []
  | cons : HasStmts Γ (Fl.join (clauseFlow Γ Φd d test) fall) body Φs J₁ →
      HasCases Γ Φd d Φs cs Φ' J₂ → HasCases Γ Φd d fall ((test, body) :: cs) Φ' (J₁ ++ J₂)

/-- The part of a `for` statement after its initialization, with invariant facts `Φh` at the
test. -/
inductive HasFor : Ctx → Flow → List String → Stmt → Fl → Jumps → Prop
  | mk : Flow.le Γ Φ Φh = true → HasTest Γ Φh test t f →
      HasStmt (Γ.pushJump (.loop L)) t [] body Φe J →
      HasUpdate Γ (Fl.join Φe (J.flow (isContinue L))) update Φu →
      Fl.le Γ Φu (some Φh) = true →
      HasFor Γ Φ L (.for init test update body) (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L))

/-- The test of a `for` statement; a missing test is true. -/
inductive HasTest : Ctx → Flow → Option Expr → Fl → Fl → Prop
  | none : HasTest Γ Φ none (some Φ) none
  | some : HasType Γ (some Φ) c τ t f → HasTest Γ Φ (some c) t f

/-- The update of a `for` statement. -/
inductive HasUpdate : Ctx → Fl → Option Expr → Fl → Prop
  | none : HasUpdate Γ Φ none Φ
  | some : HasType Γ Φ u τ t f → HasUpdate Γ Φ (some u) (Fl.val t f)

/-- A `catch` clause: its parameter binds the thrown value, of type `unknown`. -/
inductive HasHandler : Ctx → Flow → Option (Option Pattern × List Stmt) → Fl → Jumps → Prop
  | none : HasHandler Γ Φ none none []
  | noParam : HasScope Γ (some Φ) body Φ' J → HasHandler Γ Φ (some (none, body)) Φ' J
  | param : decls.map (·.1) = p.names → decls.all (fun d => d.2.mutable && d.2.ty == .unknown) = true →
      Γ.fresh (decls.map (·.1)) = true →
      BindsPattern (Γ.extend decls) (some (Φ.declare p.names)) p .unknown 0 Φ₁ →
      HasScope (Γ.extend decls) Φ₁ body Φ' J →
      HasHandler Γ Φ (some (some p, body)) (Φ'.map (·.drop p.names)) (J.mapFlows (·.drop p.names))

/-- Assigning a value of type `τ` to a target of an assignment pattern: a variable, an array or
object pattern of targets, or a property or element place, whose reference is evaluated first. -/
inductive AssignsTarget : Ctx → Fl → Expr → Ty → Fl → Prop
  | dead : e.targetInFragment = true → AssignsTarget Γ none e τ none
  | var : Γ.lookup x = some vt → vt.mutable = true → Φ.uninit.contains x = false → sub τ vt.ty = true →
      AssignsTarget Γ (some Φ) (.ident x) τ (some (Φ.assign x τ))
  | array : τ.restElem 0 ≠ none → AssignsElems Γ (some Φ) τ 0 elems Φ' →
      AssignsTarget Γ (some Φ) (.array elems) τ Φ'
  | object : AssignsProps Γ (some Φ) τ props Φ' → AssignsTarget Γ (some Φ) (.object props) τ Φ'
  | place : HasPlace Γ (some Φ) e pl r w Φ' → (∀ x, pl ≠ .var x) → sub τ w = true →
      AssignsTarget Γ (some Φ) e τ Φ'

/-- Assigning a value of type `τ` to an element of an assignment pattern: a target, with a default
when the value is `undefined`, evaluated after a place's reference. -/
inductive AssignsElem : Ctx → Fl → Expr → Ty → Fl → Prop
  | target : AssignsTarget Γ Φ e τ Φ' → AssignsElem Γ Φ e τ Φ'
  | default : e.isPlace = false → HasType Γ (some Φ) d δ t f →
      AssignsTarget Γ (Fl.join (some Φ) (Fl.val t f)) e (Ty.join τ.defined δ) Φ' →
      AssignsElem Γ (some Φ) (.assign none e d) τ Φ'
  | defaultPlace : HasPlace Γ (some Φ) e pl r w Φ₁ → (∀ x, pl ≠ .var x) → HasType Γ Φ₁ d δ t f →
      sub (Ty.join τ.defined δ) w = true → AssignsElem Γ (some Φ) (.assign none e d) τ (Fl.join Φ₁ (Fl.val t f))

/-- The elements of an array assignment pattern from position `i`, assigned from a source of type
`src`: elements, holes, and a last rest element. -/
inductive AssignsElems : Ctx → Fl → Ty → Nat → List ArrayElem → Fl → Prop
  | nil : AssignsElems Γ Φ src i [] Φ
  | hole : AssignsElems Γ Φ src (i + 1) es Φ' → AssignsElems Γ Φ src i (.hole :: es) Φ'
  | elem : src.elemAt 0 i = some ρ → AssignsElem Γ Φ e ρ Φ₁ → AssignsElems Γ Φ₁ src (i + 1) es Φ' →
      AssignsElems Γ Φ src i (.expr e :: es) Φ'
  | rest : src.restElem i = some u → AssignsTarget Γ Φ e (.array u false) Φ' →
      AssignsElems Γ Φ src i [.spread e] Φ'

/-- The properties of an object assignment pattern, assigned from a value of type `τ`. -/
inductive AssignsProps : Ctx → Fl → Ty → List PropDef → Fl → Prop
  | nil : AssignsProps Γ Φ τ [] Φ
  | cons : keyName k = some n → τ.readField n = some ρ → AssignsElem Γ Φ e ρ Φ₁ → AssignsProps Γ Φ₁ τ ps Φ' →
      AssignsProps Γ Φ τ (.init (.lit k) e :: ps) Φ'

end

/-- The module records of a program as loading creates them (`loadProgram`), on which ResolveExport
depends. -/
def _root_.JS.Program.records (p : Program) : Array ModuleRecord :=
  (p.modules.map fun pm => ({ source := pm.module, loaded := pm.resolved } : ModuleRecord)).toArray

/-- ResolveExport of an export name from the module `j` of a program. -/
def _root_.JS.Program.resolveExport (p : Program) (j : Nat) (n : String) : Option Resolution :=
  (resolveExportFrom p.records (resolveBound p.records) j n []).map (·.1)

/-- The type of an import binding of the module `pm` of a program whose modules declare `D` at top
level: a named import of an export that resolves (ResolveExport) to a declaration of a module of
the program that typed code cannot assign, a `const` or a function declaration, typed as
declared. -/
def _root_.JS.Program.importTy (p : Program) (D : List (List (String × VarTy))) (pm : ProgramModule)
    (i : ImportEntry) : Option VarTy :=
  match i.importName with
  | .namespaceObject => none
  | .name n =>
    match pm.resolved.lookup i.moduleRequest with
    | none => none
    | some j =>
      match p.resolveExport j n with
      | some (.resolved (.binding k y)) =>
        match (D[k]?).bind (·.lookup y) with
        | some vt => if vt.mutable then none else some vt
        | none => none
      | _ => none

/-- The module `i` of a program whose modules declare `D` at top level, declaring `decls`, with the
types of its local exports: its requests, those of its import and export declarations, resolve to
modules of the program, its imports are typed
from the declarations they resolve to (`Program.importTy`), its re-exports resolve, it has no
top-level `await`, and its top level is a scope in the library context with its imports, which
completes normally. -/
inductive HasModule (p : Program) (D : List (List (String × VarTy))) (i : Nat) :
    List (String × VarTy) → List (String × Ty) → Prop
  | mk : p.modules[i]? = some pm → m = pm.module →
      (∀ r ∈ m.requests, ∃ j, pm.resolved.lookup r = some j ∧ j < p.modules.length) →
      (∀ ie ∈ m.imports, ie.moduleRequest ∈ m.requests) →
      (∀ e ∈ m.indirectExports, e.moduleRequest ∈ m.requests) → (∀ r ∈ m.starExports, r ∈ m.requests) →
      m.imports.mapM (fun ie => (p.importTy D pm ie).map (ie.localName, ·)) = some imps →
      m.indirectExports.all (fun e => p.resolveExport i e.exportName matches some (.resolved _)) = true →
      Stmt.listSuspends m.body = false →
      decls.map (·.1) = (scopeNames m.body).map (·.1) →
      (decls.map (·.2.mutable)) = (scopeNames m.body).map (·.2) →
      moduleCtx.fresh ((imps ++ decls).map (·.1)) = true → (imps ++ decls).all (moduleCtx.wf ·.2.ty) = true →
      Γ = { moduleCtx.extend (imps ++ decls) with closureWritten := (Stmt.summaries m.body).innerAssigned } →
      (∀ x g vt, Stmt.funDecl x g ∈ m.body → Γ.lookup x = some vt → HasFunction Γ g vt.ty) →
      HasStmts Γ (some ((Flow.declare {} ((lexicalNames m.body).map (·.1))).capture
          (Stmt.summaries (m.body.filter (· matches .funDecl ..))).inner)) m.body Φend [] →
      sig = m.exports.map (fun (e, l) => (e, ((decls.lookup l).map (·.ty)).getD .never)) →
      m.exports.all (fun (_, l) => (decls.lookup l).isSome) = true → (m.exports.map (·.1)).Nodup →
      HasModule p D i decls sig

/-- A program whose modules declare `D` at top level and have local exports of the types `sigs`:
it has an entry module, every module is typed (`HasModule`), and its import graph is acyclic,
each module requesting modules of lower rank. -/
structure HasProgram (p : Program) (D : List (List (String × VarTy))) (sigs : List (List (String × Ty))) :
    Prop where
  entry : p.modules ≠ []
  modules : ∀ i pm, p.modules[i]? = some pm → ∃ decls sig, D[i]? = some decls ∧ sigs[i]? = some sig ∧
    HasModule p D i decls sig
  acyclic : ∃ rank : Nat → Nat, ∀ i pm, p.modules[i]? = some pm → ∀ r j, (r, j) ∈ pm.resolved → rank j < rank i

end JS.Types
