import JS.Types.Judgment
import JS.Types.Annot

/-!
# The type checker

A bidirectional checker that, guided by the annotations, builds derivations of the typing
judgments: each function returns, with its result, a proof of the judgment it decides, so the
checker is sound by construction (`typecheck_sound`). Annotations supply what the rules choose: the
declared types of bindings and functions, the storage types of literals checked without an
expected type, and type arguments. Loop invariants are found by joining the facts at the end of
the body into the facts at the test, then by weakening.

Programs are checked by kernel evaluation (`decide +kernel`), so the code `typecheck` runs uses
well-founded recursion only with an explicit Nat `termination_by` (compiled to
`WellFounded.Nat.fix`, which the kernel reduces) and no `Std.HashMap` (its hash is an opaque extern).
-/

namespace JS.Types

open JSString (ofString)

abbrev CheckM := ReaderT Annotations (Except TypeError)

def fail (p : Path) (msg : String) : CheckM α := throw ⟨p, msg⟩

def need (P : Prop) [Decidable P] (p : Path) (msg : String) : CheckM (PLift P) :=
  if h : P then pure ⟨h⟩ else fail p msg

def needSome (o : Option α) (p : Path) (msg : String) : CheckM {a // o = some a} :=
  match o with
  | some a => pure ⟨a, rfl⟩
  | none => fail p msg

def annotation (p : Path) (what : String) : CheckM Ty := do
  match (← read).types.lookup p with
  | some t => pure t
  | none => fail p s!"missing type annotation for {what}"

def typeArgsAt (p : Path) : CheckM (List Ty) := do
  pure (((← read).typeArgs.lookup p).getD [])

/-- Why a type is not a subtype of another, for messages. -/
def explain (s t : Ty) : String :=
  let base := s!"type '{s}' is not assignable to type '{t}'"
  let fieldReason (fs : List Field) : Field → Option String
    | (n, m, gt) => match fs.lookup n with
      | none =>
        if m.optional then some s!"property '{n}' is missing; an object type may forget properties but not add optional ones"
        else some s!"property '{n}' is missing"
      | some (fm, ft) =>
        if fm.optional && !m.optional then some s!"property '{n}' is optional"
        else if m.readonly then
          if sub ft gt then none else some s!"property '{n}': {explain0 ft gt}"
        else if fm.readonly then some s!"property '{n}' is readonly"
        else if equiv ft gt then none
        else some s!"property '{n}' is mutable, so its type '{ft}' must be the same as '{gt}'"
  match s, t with
  | .array a false, .array b false =>
    if sub a b then base ++ ": mutable arrays are invariant; a readonly array type is covariant" else base
  | .array _ true, .array _ false => base ++ ": a readonly array cannot be written"
  | .tuple _ false, .array _ false => base ++ ": a mutable tuple is not a mutable array"
  | .object fs, .object gs =>
    match gs.findSome? (fieldReason fs) with
    | some r => base ++ ": " ++ r
    | none => base
  | .fn _ r ps _ res, .fn _ r' ps' _ res' =>
    let params := (List.zip ps ps').zipIdx.findSome? fun ((p, p'), i) =>
      if sub p' p then none
      else some s!"parameter {i + 1}: type '{p'}' is not assignable to type '{p}'; parameters are contravariant"
    match params with
    | some r => base ++ ": " ++ r
    | none =>
      if !sub r' r then base ++ s!": receiver type '{r'}' is not assignable to '{r}'"
      else if !sub res res' then base ++ s!": result type '{res}' is not assignable to '{res'}'"
      else base
  | _, _ => base
where
  explain0 (s t : Ty) : String := s!"type '{s}' is not assignable to type '{t}'"

def needSub (s t : Ty) (p : Path) : CheckM (PLift (sub s t = true)) :=
  need (sub s t = true) p (explain s t)

mutual

/-- The names a pattern binds, in the order of `Pattern.names`, with the paths of their
`Pattern.ident` nodes. -/
def patternPaths : Pattern → Path → List (String × Path)
  | .ident x, p => [(x, p)]
  | .array elems rest, p => elemPaths elems (p ++ [0]) 0 ++ restPaths rest (p ++ [1])
  | .object props _, p => propPaths props (p ++ [0]) 0
  | .default q _, p => patternPaths q (p ++ [0])

def restPaths : Option Pattern → Path → List (String × Path)
  | none, _ => []
  | some q, p => patternPaths q p

def elemPaths : List (Option Pattern) → Path → Nat → List (String × Path)
  | [], _, _ => []
  | q :: qs, p, i => restPaths q (p ++ [i]) ++ elemPaths qs p (i + 1)

def propPaths : List (PropName × Pattern) → Path → Nat → List (String × Path)
  | [], _, _ => []
  | (_, q) :: qs, p, i => patternPaths q (p ++ [i, 1]) ++ propPaths qs p (i + 1)

end

/-- The declared types of names a pattern binds, from their annotations. -/
def patternDecls (q : Pattern) (p : Path) (mutable : Bool) : CheckM (List (String × VarTy)) :=
  (patternPaths q p).mapM fun (x, px) => do pure (x, ⟨← annotation px s!"'{x}'", mutable⟩)

/-- The declared types of a scope's `let`, `const` and function declarations. -/
def scopeDecls (body : List Stmt) (p : Path) : CheckM (List (String × VarTy)) := do
  let mut out := #[]
  for (s, j) in body.zipIdx do
    match s with
    | .decl k decls =>
      for ((q, _), i) in decls.zipIdx do
        out := out ++ (← patternDecls q (p ++ [j, 1, i, 0]) (k == .let)).toArray
    | .funDecl x _ => out := out.push (x, ⟨← annotation (p ++ [j, 1]) s!"function '{x}'", false⟩)
    | _ => pure ()
  pure out.toList

/-- The facts at a loop test: first the entry facts, then joins with the facts the body leaves,
then the entry facts weakened by the loop. -/
def loopCandidates (Γ : Ctx) (Φ : Flow) (sm : Summary) (ends : List Fl) : Flow :=
  match ends with
  | [] => Φ
  | _ => if ends.length > 2 then Φ.weaken Γ sm
    else ends.foldl (fun acc e => match e with | some e => acc.join e | none => acc) Φ

theorem sizeOf_fst_lt {α β} [SizeOf α] [SizeOf β] (a : α) (b : β) : sizeOf a < sizeOf (a, b) := by
  simp; omega

/-- Why an object literal cannot be stored with an object type. -/
def storageError (present : List (String × Ty)) (fs : List Field) : String :=
  let missing := fs.find? fun (n, m, _) => (present.lookup n).isNone && !m.optional
  let reserved := fs.find? fun (n, m, _) => (present.lookup n).isNone && m.optional && reservedNames.contains n
  let extra := present.find? fun (k, _) => (fs.lookup k).isNone
  let bad := present.findSome? fun (k, t) => match fs.lookup k with
    | some (_, ft) => if sub t ft then none else some s!"property '{k}': {explain t ft}"
    | none => none
  match extra, missing, bad, reserved with
  | some (k, _), _, _, _ => s!"property '{k}' does not exist in type '{Ty.object fs}'"
  | _, some (n, _), _, _ => s!"property '{n}' is missing in the object literal"
  | _, _, some r, _ => r
  | _, _, _, some (n, _) => s!"optional property '{n}' would be found on Object.prototype when absent"
  | _, _, _, _ => "duplicate property names"

/-- The error for type arguments a binder inside the function type would capture. -/
def captureError : String :=
  "a type argument mentions a type parameter that the function type binds in its parameters or result"

def shadowError (Γ : Ctx) (names : List String) : String :=
  match names.find? (fun x => (Γ.lookup x).isSome) with
  | some x => s!"the declaration of '{x}' shadows a binding in scope; typed code does not shadow bindings"
  | none => if names.contains "arguments" then "typed code does not declare 'arguments'"
    else "duplicate declarations"

def callableError : Fl → String
  | some Φ => match Φ.captured.find? Φ.uninit.contains with
    | some x => s!"a function created before '{x}' is initialized may read it here"
    | none => ""
  | none => ""

/-- A place other than a variable. -/
def Place.notVar : (pl : Place) → Option (PLift (∀ x, pl ≠ .var x))
  | .var _ => none
  | .prop => some ⟨fun _ h => by cases h⟩
  | .elem _ _ => some ⟨fun _ h => by cases h⟩

/-- The first alternative that succeeds, or the first error. -/
def firstOk (ms : List α) (f : α → CheckM β) (p : Path) (msg : String) : CheckM β :=
  match ms with
  | [] => fail p msg
  | [m] => f m
  | m :: ms => tryCatch (f m) fun e => tryCatch (firstOk ms f p msg) fun _ => throw e

def ok {Γ Φ e τ t f} (h : HasType Γ Φ e τ t f) : {r : Ty × Fl × Fl // HasType Γ Φ e r.1 r.2.1 r.2.2} :=
  ⟨(τ, t, f), h⟩

def okC {Γ Φ e τ t f} (h : HasType Γ Φ e τ t f) : {r : Fl × Fl // HasType Γ Φ e τ r.1 r.2} :=
  ⟨(t, f), h⟩

def _root_.JS.Stmt.funDecl? : Stmt → Option (String × Function)
  | .funDecl x g => some (x, g)
  | _ => none

theorem _root_.JS.Stmt.funDecl?_eq {s : Stmt} (h : s.funDecl? = some (x, g)) : s = .funDecl x g := by
  cases s <;> simp_all [Stmt.funDecl?]

set_option maxHeartbeats 4000000

macro "check_decreasing" : tactic => `(tactic| ((try simp_wf); all_goals first
  | omega
  | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at this; omega)))

/-- The derivation of `A.isArray(x)` when `A` holds the intrinsic `Array`, which narrows `x`. -/
def isArrayCall (Γ : Ctx) (Φ : Flow) (o : Expr) (m : String) (args : List ArrayElem) :
    Option {r : Ty × Fl × Fl // HasType Γ (some Φ) (.call (.member o m) args) r.1 r.2.1 r.2.2} :=
  match o, args with
  | .ident a, [.expr (.ident x)] =>
    if hm : m = "isArray" then
      match ha : Γ.lookup a, hta : Φ.typeOf Γ a, hx : Γ.lookup x, htx : Φ.typeOf Γ x with
      | some _, some (.intrinsic n _), some _, some τ =>
        if hn : n = "Array" then
          if hua : Φ.uninit.contains a = false then
            if hux : Φ.uninit.contains x = false then
              some ⟨(.boolean, Φ.refine x (τ.narrowArray true), Φ.refine x (τ.narrowArray false)), by
                subst hm hn
                exact HasType.isArray ha hua hta hx hux htx⟩
            else none
          else none
        else none
      | _, _, _, _ => none
    else none
  | _, _ => none

/-- The type assertions on an expression, innermost first, applied to its synthesized type: each
is an up-cast, possibly of a type narrowed by the flow facts. -/
def applyCasts {Γ Φ e} : List Ty → {r : Ty × Fl × Fl // HasType Γ Φ e r.1 r.2.1 r.2.2} → Path →
    CheckM {r : Ty × Fl × Fl // HasType Γ Φ e r.1 r.2.1 r.2.2}
  | [], r, _ => pure r
  | τ :: τs, ⟨(s, t, f), h⟩, p => do
    let ⟨hs⟩ ← need (sub s τ = true) p s!"the type assertion to '{τ}' is not justified: {explain s τ}"
    applyCasts τs ⟨(τ, t, f), .subsume h hs⟩ p

mutual

/-- An expression's type, after its type assertions. -/
def synth (Γ : Ctx) (Φ : Fl) (e : Expr) (p : Path) :
    CheckM {r : Ty × Fl × Fl // HasType Γ Φ e r.1 r.2.1 r.2.2} := do
  let r ← synthExpr Γ Φ e p
  applyCasts (((← read).casts.lookup p).getD []) r p
termination_by 16 * sizeOf e + 1
decreasing_by all_goals check_decreasing

def synthExpr (Γ : Ctx) : (Φ : Fl) → (e : Expr) → Path →
    CheckM {r : Ty × Fl × Fl // HasType Γ Φ e r.1 r.2.1 r.2.2}
  | none, e, p => do
    let ⟨h⟩ ← need (e.inFragment = true) p "unreachable code must lie in the typed language"
    pure ⟨(.never, none, none), .dead h⟩
  | some Φ, .num n, p =>
    match h : Lit.ofNumber? n with
    | some l => pure ⟨(.lit l, some Φ, some Φ), .num h⟩
    | none =>
      if hn : n.isNaN = true then pure ⟨(.number, some Φ, some Φ), .nan hn⟩
      else fail p "a Number literal without a literal type"
  | some Φ, .str s, _ => pure ⟨(.lit (.str s), some Φ, some Φ), .str⟩
  | some Φ, .bool b, _ => pure ⟨(.lit (.bool b), some Φ, some Φ), .bool⟩
  | some Φ, .null, _ => pure ⟨(.null, some Φ, some Φ), .null⟩
  | some Φ, .undefined, _ => pure ⟨(.undefined, some Φ, some Φ), .undefined⟩
  | some Φ, .template strs subs, p => do
    let ⟨hl⟩ ← need (strs.length = subs.length + 1) p "internal: a template literal's strings"
    let ⟨Φ', h⟩ ← synthSubs Γ (some Φ) subs (p ++ [1]) 0
    pure (ok (.template hl h))
  | some Φ, .ident x, p => do
    let ⟨vt, hvt⟩ ← needSome (Γ.lookup x) p s!"cannot find name '{x}'"
    let ⟨hu⟩ ← need (Φ.uninit.contains x = false) p s!"'{x}' is used before its initialization"
    let ⟨τ, hτ⟩ ← needSome (Φ.typeOf Γ x) p s!"cannot find name '{x}'"
    pure (ok (.ident hvt hu hτ))
  | some Φ, .this, _ => pure ⟨(Γ.this, some Φ, some Φ), .this⟩
  | some Φ, .array elems, p => do
    match ← annotation p "an array literal" with
    | .array t _ =>
      let ⟨Φ', h⟩ ← checkElems Γ (some Φ) elems t (p ++ [0]) 0
      let ⟨hwf⟩ ← need (Γ.wf t = true) p s!"type '{t}' mentions type parameters not in scope"
      pure (ok (.array h hwf))
    | .tuple ts _ =>
      let ⟨Φ', h⟩ ← checkTupleElems Γ (some Φ) elems ts (p ++ [0]) 0
      let ⟨hwf⟩ ← need (Γ.wf (.tuple ts false) = true) p s!"type '{Ty.tuple ts false}' mentions type parameters not in scope"
      pure (ok (.tuple h hwf))
    | t => fail p s!"an array literal annotated with '{t}'"
  | some Φ, .object props, p => do
    match ← annotation p "an object literal" with
    | .object fs =>
      let ⟨⟨present, Φ'⟩, h⟩ ← synthProps Γ (some Φ) props fs (p ++ [0]) 0
      let ⟨hs⟩ ← need (storageOK present fs = true) p (storageError present fs)
      let ⟨hwf⟩ ← need (Γ.wf (.object fs) = true) p s!"type '{Ty.object fs}' mentions type parameters not in scope"
      pure (ok (.object h hs hwf))
    | t => fail p s!"an object literal annotated with '{t}'"
  | some Φ, .function f, p => do
    let F ← annotation (p ++ [0]) "a function"
    let ⟨hk⟩ ← need (f.kind = .normal ∨ (f.kind = .arrow ∧ f.name = none)) p
      "generators, async functions and named arrow functions are unsupported in typed code"
    let ⟨hf⟩ ← need (Γ.fresh (selfName f) = true) p "a function name may not shadow a binding in scope"
    let ⟨hwf⟩ ← need (Γ.wf F = true) p s!"type '{F}' mentions type parameters not in scope"
    let ⟨h⟩ ← checkFunction (Γ.withSelf f F) f F (p ++ [0])
    pure (ok (.function hk hf hwf h))
  | some Φ, .unary .not e, p => do
    let ⟨⟨_, t, f⟩, h⟩ ← synth Γ (some Φ) e (p ++ [1])
    pure (ok (.not h))
  | some Φ, .unary .typeof e, p => do
    let ⟨⟨_, _, _⟩, h⟩ ← synth Γ (some Φ) e (p ++ [1])
    pure (ok (.typeof h))
  | some Φ, .unary .void e, p => do
    let ⟨⟨_, _, _⟩, h⟩ ← synth Γ (some Φ) e (p ++ [1])
    pure (ok (.void h))
  | some Φ, .unary .neg (.num n), p =>
    match h : Lit.ofNumber? n.neg with
    | some l => pure (ok (.negLit h))
    | none => synthNumeric Γ Φ .neg (.num n) (Or.inl rfl) p
  | some Φ, .unary .neg e, p => synthNumeric Γ Φ .neg e (Or.inl rfl) p
  | some Φ, .unary .plus e, p => synthNumeric Γ Φ .plus e (Or.inr (Or.inl rfl)) p
  | some Φ, .unary .bitNot e, p => synthNumeric Γ Φ .bitNot e (Or.inr (Or.inr rfl)) p
  | some Φ, .binary op a b, p => synthBinary Γ Φ op a b p
  | some Φ, .logical .and a b, p => do
    let ⟨⟨_, at', _⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
    let ⟨⟨_, _, _⟩, hb⟩ ← synth Γ at' b (p ++ [2])
    pure (ok (.and ha hb))
  | some Φ, .logical .or a b, p => do
    let ⟨⟨_, _, af⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
    let ⟨⟨_, _, _⟩, hb⟩ ← synth Γ af b (p ++ [2])
    pure (ok (.or ha hb))
  | some Φ, .logical .nullish a b, p => do
    let ⟨⟨_, at', af⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
    let ⟨⟨_, _, _⟩, hb⟩ ← synth Γ (Fl.val at' af) b (p ++ [2])
    pure (ok (.nullish ha hb))
  | some Φ, .cond c a b, p => do
    let ⟨⟨_, ct, cf⟩, hc⟩ ← synth Γ (some Φ) c (p ++ [0])
    let ⟨⟨_, _, _⟩, ha⟩ ← synth Γ ct a (p ++ [1])
    let ⟨⟨_, _, _⟩, hb⟩ ← synth Γ cf b (p ++ [2])
    pure (ok (.cond hc ha hb))
  | some Φ, .assign none target v, p => do
    if hpat : target.isPattern = true then
      let ⟨⟨s, t, f⟩, hv⟩ ← synth Γ (some Φ) v (p ++ [2])
      let ⟨Φ', ha⟩ ← assignTarget Γ (Fl.val t f) target s (p ++ [1])
      pure (ok (.destructure hpat hv ha))
    else
      let ⟨⟨pl, r, w, Φ₁⟩, hp⟩ ← place Γ (some Φ) target (p ++ [1])
      let ⟨⟨s, t, f⟩, hv⟩ ← synthOrCheck Γ Φ₁ v w (p ++ [2])
      let ⟨hs⟩ ← needSub s w (p ++ [2])
      let ⟨hv'⟩ ← need (Fl.placeValid (Fl.val t f) pl = true) p "the array index may be out of bounds after evaluating the assigned value"
      pure (ok (.assign hp hv hs hv'))
  | some Φ, .assign (some op) target v, p => do
    let ⟨⟨pl, r, w, Φ₁⟩, hp⟩ ← place Γ (some Φ) target (p ++ [1])
    let ⟨⟨s, t, f⟩, hv⟩ ← synth Γ Φ₁ v (p ++ [2])
    let ⟨τ, hτ⟩ ← needSome (binopTy op r s) p s!"operator cannot be applied to types '{r}' and '{s}'"
    let ⟨hs⟩ ← needSub τ w p
    let ⟨hv'⟩ ← need (Fl.placeValid (Fl.val t f) pl = true) p "the array index may be out of bounds after evaluating the assigned value"
    pure (ok (.assignOp hp hv hτ hs hv'))
  | some Φ, .update incr pre target, p => do
    let ⟨⟨pl, r, w, Φ₁⟩, hp⟩ ← place Γ (some Φ) target (p ++ [2])
    let ⟨hr⟩ ← need (sub r .number = true) p s!"an increment operand must be a number, not '{r}'"
    let n := if incr && sub r .nat then Ty.nat else .number
    let ⟨hn⟩ ← needSub n w p
    let ⟨hv⟩ ← need (Fl.placeValid Φ₁ pl = true) p "the array index may be out of bounds"
    pure (ok (.update (n := n) hp hr rfl hn hv))
  | some Φ, .member o name, p => do
    let ⟨⟨s, t, f⟩, h⟩ ← synth Γ (some Φ) o (p ++ [0])
    let ⟨τ, hτ⟩ ← needSome (memberTy s name) p s!"property '{name}' does not exist on type '{s}'"
    pure (ok (.member h hτ))
  | some Φ, .index o k, p => synthIndex Γ Φ o k p
  | some Φ, .call callee args, p => synthCall Γ Φ callee args p
  | some Φ, .seq a b, p => do
    let ⟨⟨_, at', af⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [0])
    let ⟨⟨_, _, _⟩, hb⟩ ← synth Γ (Fl.val at' af) b (p ++ [1])
    pure (ok (.seq ha hb))
  | some Φ, .new callee args, p => do
    let ⟨⟨s, t, f⟩, h⟩ ← synth Γ (some Φ) callee (p ++ [0])
    match s, h with
    | .intrinsic n c, h =>
      let ⟨ps, hps⟩ ← needSome (intrinsicConstruct n) (p ++ [0]) s!"'new' of '{n}' is unsupported in typed code"
      let ⟨hl⟩ ← need (args.length ≤ ps.length) p s!"'new {n}' takes only a message in typed code"
      let ⟨Φa, ha⟩ ← checkArgs Γ (Fl.val t f) args ps none (p ++ [1]) 0 p
      pure (ok (.construct h hps hl ha))
    | s, _ => fail (p ++ [0]) s!"'new' of a value of type '{s}' is unsupported in typed code"
  | some _, .class .., p => fail p "classes are unsupported in typed code"
  | some _, .superMember _, p | some _, .superIndex _, p | some _, .superCall _, p =>
    fail p "'super' is unsupported in typed code"
  | some _, .optionalChain .., p => fail p "optional chaining is unsupported in typed code"
  | some _, .regexp .., p => fail p "regular expressions are unsupported in typed code"
  | some _, .yield _, p | some _, .yieldStar _, p | some _, .await _, p =>
    fail p "generators and async functions are unsupported in typed code"
termination_by _ e => 16 * sizeOf e
decreasing_by all_goals check_decreasing

def synthNumeric (Γ : Ctx) (Φ : Flow) (op : UnaryOp) (e : Expr)
    (hop : op = .neg ∨ op = .plus ∨ op = .bitNot) (p : Path) :
    CheckM {r : Ty × Fl × Fl // HasType Γ (some Φ) (.unary op e) r.1 r.2.1 r.2.2} := do
  let ⟨⟨τ, _, _⟩, h⟩ ← synth Γ (some Φ) e (p ++ [1])
  let ⟨hs⟩ ← need (sub τ .number = true) (p ++ [1]) s!"an arithmetic operand must be a number, not '{τ}'"
  pure (ok (.numeric hop h hs))
termination_by 16 * sizeOf e + 9
decreasing_by all_goals check_decreasing

def synthBinaryGeneral (Γ : Ctx) (Φ : Flow) (op : BinaryOp) (a b : Expr) (p : Path) :
    CheckM {r : Ty × Fl × Fl // HasType Γ (some Φ) (.binary op a b) r.1 r.2.1 r.2.2} := do
  let ⟨⟨s, at', af⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
  let ⟨⟨t, _, _⟩, hb⟩ ← synth Γ (Fl.val at' af) b (p ++ [2])
  match hτ : binopTy op s t with
  | some τ => pure (ok (.binary ha hb hτ))
  | none =>
    match op with
    | .looseEq | .looseNe => fail p "loose equality is supported only with an operand of type null or undefined; use === or !=="
    | .exp => fail p "'**' is unsupported: the semantics does not model exponentiation exactly"
    | .instanceof | .in => fail p "'instanceof' and 'in' are unsupported in typed code"
    | _ => fail p s!"operator cannot be applied to types '{s}' and '{t}'"
termination_by 16 * (sizeOf a + sizeOf b) + 9
decreasing_by all_goals check_decreasing

/-- A binary expression, with the rules that establish facts tried first. -/
def synthBinary (Γ : Ctx) (Φ : Flow) : (op : BinaryOp) → (a b : Expr) → Path →
    CheckM {r : Ty × Fl × Fl // HasType Γ (some Φ) (.binary op a b) r.1 r.2.1 r.2.2}
  | .lt, i, .member (.ident x) "length", p =>
    match hI : idxOf? i, hu : Φ.uninit.contains x, hx : Φ.typeOf Γ x with
    | some I, false, some (.array e ro) => do
      let ⟨⟨s, _, _⟩, hi⟩ ← synth Γ (some Φ) i (p ++ [1])
      if hs : sub s .nat = true then pure (ok (.boundLt hI hi hs hu hx))
      else synthBinaryGeneral Γ Φ .lt i (.member (.ident x) "length") p
    | _, _, _ => synthBinaryGeneral Γ Φ .lt i (.member (.ident x) "length") p
  | .gt, .member (.ident x) "length", i, p =>
    match hI : idxOf? i, hu : Φ.uninit.contains x, hx : Φ.typeOf Γ x with
    | some I, false, some (.array e ro) => do
      let ⟨⟨s, _, _⟩, hi⟩ ← synth Γ (some Φ) i (p ++ [2])
      if hs : sub s .nat = true then pure (ok (.boundGt hI hi hs hu hx))
      else synthBinaryGeneral Γ Φ .gt (.member (.ident x) "length") i p
    | _, _, _ => synthBinaryGeneral Γ Φ .gt (.member (.ident x) "length") i p
  | op, .member (.ident x) "length", .num z, p =>
    match he : eqSense op, hz : Number.isZero z, hu : Φ.uninit.contains x, hx : Φ.typeOf Γ x with
    | some eq, true, false, some (.array e ro) => pure (ok (.lengthZero he hz hu hx))
    | _, _, _, _ => synthBinaryGeneral Γ Φ op (.member (.ident x) "length") (.num z) p
  | op, .unary .typeof (.ident x), .str tag, p =>
    match he : eqSense op, hvt : Γ.lookup x, hu : Φ.uninit.contains x, hτ : Φ.typeOf Γ x with
    | some eq, some vt, false, some τ => pure (ok (.eqTypeof he hvt hu hτ))
    | _, _, _, _ => synthBinaryGeneral Γ Φ op (.unary .typeof (.ident x)) (.str tag) p
  | op, .ident x, l, p =>
    match he : eqSense op, hvt : Γ.lookup x, hu : Φ.uninit.contains x, hτ : Φ.typeOf Γ x, hl : litExprTy l with
    | some eq, some vt, false, some τ, some v => pure (ok (.eqLit he hvt hu hτ hl))
    | _, _, _, _, _ =>
      match he : looseSense op, hvt : Γ.lookup x, hu : Φ.uninit.contains x, hτ : Φ.typeOf Γ x,
        hl : isNullishLit l with
      | some eq, some vt, false, some τ, true => pure (ok (.eqNullish he hvt hu hτ hl))
      | _, _, _, _, _ => synthBinaryGeneral Γ Φ op (.ident x) l p
  | op, .member (.ident x) fname, l, p =>
    match he : eqSense op, hvt : Γ.lookup x, hu : Φ.uninit.contains x, hτ : Φ.typeOf Γ x, hl : litExprTy l with
    | some eq, some vt, false, some τ, some v =>
      match hf : τ.readField fname with
      | some ft => pure (ok (.eqField he hvt hu hτ hf hl))
      | none => synthBinaryGeneral Γ Φ op (.member (.ident x) fname) l p
    | _, _, _, _, _ => synthBinaryGeneral Γ Φ op (.member (.ident x) fname) l p
  | op, a, b, p => synthBinaryGeneral Γ Φ op a b p
termination_by _ a b => 16 * (sizeOf a + sizeOf b) + 10
decreasing_by all_goals check_decreasing

def synthIndexGeneral (Γ : Ctx) (Φ : Flow) (o k : Expr) (p : Path) :
    CheckM {r : Ty × Fl × Fl // HasType Γ (some Φ) (.index o k) r.1 r.2.1 r.2.2} := do
  let ⟨⟨s, ot, of⟩, ho⟩ ← synth Γ (some Φ) o (p ++ [0])
  let ⟨⟨u, _, _⟩, hk⟩ ← synth Γ (Fl.val ot of) k (p ++ [1])
  let ⟨τ, hτ⟩ ← needSome (indexTy s u) p s!"type '{s}' cannot be indexed by type '{u}'"
  pure (ok (.index ho hk hτ))
termination_by 16 * (sizeOf o + sizeOf k) + 9
decreasing_by all_goals check_decreasing

def synthIndex (Γ : Ctx) (Φ : Flow) : (o k : Expr) → Path →
    CheckM {r : Ty × Fl × Fl // HasType Γ (some Φ) (.index o k) r.1 r.2.1 r.2.2}
  | .ident a, k, p =>
    match hI : idxOf? k, hu : Φ.uninit.contains a, ha : Φ.typeOf Γ a with
    | some I, false, some (.array τ ro) =>
      if hb : Φ.hasBound I a = true then do
        let ⟨⟨_, _, _⟩, hk⟩ ← synth Γ (some Φ) k (p ++ [1])
        pure (ok (.elem hI hu ha hk hb))
      else synthIndexGeneral Γ Φ (.ident a) k p
    | _, _, _ => synthIndexGeneral Γ Φ (.ident a) k p
  | o, k, p => synthIndexGeneral Γ Φ o k p
termination_by o k => 16 * (sizeOf o + sizeOf k) + 10
decreasing_by all_goals check_decreasing

def synthCall (Γ : Ctx) (Φ : Flow) : (callee : Expr) → (args : List ArrayElem) → Path →
    CheckM {r : Ty × Fl × Fl // HasType Γ (some Φ) (.call callee args) r.1 r.2.1 r.2.2}
  | .member o m, args, p => do
    if let some r := isArrayCall Γ Φ o m args then return r
    let ⟨⟨s, ot, of⟩, ho⟩ ← synth Γ (some Φ) o (p ++ [0, 0])
    match hm : methodTy s m with
    | some (.fn tps recv ps rest res) =>
      let targs ← typeArgsAt p
      let ⟨hl⟩ ← need (targs.length = tps.length) p s!"expected {tps.length} type arguments"
      let ⟨hw⟩ ← need (targs.all Γ.wf = true) p "type arguments mention type parameters not in scope"
      let ⟨hav⟩ ← need (Ty.argsAvoid recv ps rest res targs = true) p captureError
      let σ := tps.zip targs
      let ⟨hr⟩ ← need (sub s (recv.subst σ) = true) (p ++ [0, 0])
        s!"the receiver: {explain s (recv.subst σ)}"
      let ⟨Φa, ha⟩ ← checkArgs Γ (Fl.val ot of) args (ps.map (·.subst σ)) (rest.map (·.subst σ)) (p ++ [1]) 0 p
      let ⟨hc⟩ ← need (Fl.callable Φa = true) p (callableError Φa)
      pure (ok (.callMethod ho hm hl hw hav hr ha hc))
    | _ => fail p s!"type '{s}' has no method '{m}'"
  | callee, args, p => do
    if hp : isPropRef callee = false then
      let ⟨⟨τc, ct, cf⟩, hc⟩ ← synth Γ (some Φ) callee (p ++ [0])
      -- An intrinsic object is called through its call signature.
      let ⟨τf, hf⟩ : {τf : Ty // HasType Γ (some Φ) callee τf ct cf} ← match τc with
        | .intrinsic _ (some g) => do
          let ⟨hs⟩ ← needSub τc g (p ++ [0])
          pure ⟨g, .subsume hc hs⟩
        | _ => pure ⟨τc, hc⟩
      match τf, hf with
      | .fn tps recv ps rest res, hf =>
        let targs ← typeArgsAt p
        let ⟨hl⟩ ← need (targs.length = tps.length) p s!"expected {tps.length} type arguments"
        let ⟨hw⟩ ← need (targs.all Γ.wf = true) p "type arguments mention type parameters not in scope"
        let ⟨hav⟩ ← need (Ty.argsAvoid recv ps rest res targs = true) p captureError
        let σ := tps.zip targs
        let ⟨hr⟩ ← need (sub .undefined (recv.subst σ) = true) p
          s!"a function with receiver type '{recv.subst σ}' called without a receiver"
        let ⟨Φa, ha⟩ ← checkArgs Γ (Fl.val ct cf) args (ps.map (·.subst σ)) (rest.map (·.subst σ)) (p ++ [1]) 0 p
        let ⟨hc⟩ ← need (Fl.callable Φa = true) p (callableError Φa)
        pure (ok (.call hp hf hl hw hav hr ha hc))
      | τf, _ => fail (p ++ [0]) s!"type '{τf}' is not a function type"
    else fail p "calling a computed property is unsupported in typed code"
termination_by callee args => 16 * (sizeOf callee + sizeOf args) + 11
decreasing_by all_goals check_decreasing

/-- An expression checked against an expected type when it is a literal that the expected type
can give storage to, and synthesized otherwise. -/
def synthOrCheck (Γ : Ctx) (Φ : Fl) (e : Expr) (τ : Ty) (p : Path) :
    CheckM {r : Ty × Fl × Fl // HasType Γ Φ e r.1 r.2.1 r.2.2} := do
  if e matches .array _ | .object _ | .cond .. | .logical .. then
    let ⟨⟨t, f⟩, h⟩ ← check Γ Φ e τ p
    pure ⟨(τ, t, f), h⟩
  else synth Γ Φ e p
termination_by 16 * sizeOf e + 12
decreasing_by all_goals check_decreasing

/-- An expression against an expected type. -/
def checkBySynth (Γ : Ctx) (Φ : Fl) (e : Expr) (τ : Ty) (p : Path) :
    CheckM {r : Fl × Fl // HasType Γ Φ e τ r.1 r.2} := do
  let ⟨⟨s, t, f⟩, h⟩ ← synth Γ Φ e p
  let ⟨hs⟩ ← needSub s τ p
  pure (okC (.subsume h hs))
termination_by 16 * sizeOf e + 10
decreasing_by all_goals check_decreasing

def check (Γ : Ctx) : (Φ : Fl) → (e : Expr) → (τ : Ty) → (p : Path) →
    CheckM {r : Fl × Fl // HasType Γ Φ e τ r.1 r.2}
  | some Φ, .array elems, τ, p =>
    match τ.members.find? (fun m => m matches .array .. | .tuple ..) with
    | some (.array t _) => do
      let ⟨Φ', h⟩ ← checkElems Γ (some Φ) elems t (p ++ [0]) 0
      let ⟨hwf⟩ ← need (Γ.wf t = true) p s!"type '{t}' mentions type parameters not in scope"
      let ⟨hs⟩ ← needSub (.array t false) τ p
      pure (okC (.subsume (.array h hwf) hs))
    | some (.tuple ts _) => do
      let ⟨Φ', h⟩ ← checkTupleElems Γ (some Φ) elems ts (p ++ [0]) 0
      let ⟨hwf⟩ ← need (Γ.wf (.tuple ts false) = true) p s!"type '{Ty.tuple ts false}' mentions type parameters not in scope"
      let ⟨hs⟩ ← needSub (.tuple ts false) τ p
      pure (okC (.subsume (.tuple h hwf) hs))
    | _ => checkBySynth Γ (some Φ) (.array elems) τ p
  | some Φ, .object props, τ, p =>
    match τ.members.filter (· matches .object _) with
    | [] => checkBySynth Γ (some Φ) (.object props) τ p
    | ms => firstOk ms (fun m => do
        match m with
        | .object fs =>
          let ⟨⟨present, Φ'⟩, h⟩ ← synthProps Γ (some Φ) props fs (p ++ [0]) 0
          let ⟨hs⟩ ← need (storageOK present fs = true) p (storageError present fs)
          let ⟨hwf⟩ ← need (Γ.wf (.object fs) = true) p s!"type '{m}' mentions type parameters not in scope"
          let ⟨hsub⟩ ← needSub (.object fs) τ p
          pure (okC (.subsume (.object h hs hwf) hsub))
        | _ => fail p "not an object type") p s!"the object literal does not match type '{τ}'"
  | some Φ, .cond c a b, τ, p => do
    let ⟨⟨_, ct, cf⟩, hc⟩ ← synth Γ (some Φ) c (p ++ [0])
    let ⟨⟨_, _⟩, ha⟩ ← check Γ ct a τ (p ++ [1])
    let ⟨⟨_, _⟩, hb⟩ ← check Γ cf b τ (p ++ [2])
    let ⟨hs⟩ ← needSub (Ty.join τ τ) τ p
    pure (okC (.subsume (.cond hc ha hb) hs))
  | some Φ, .logical .and a b, τ, p => do
    let ⟨⟨s, at', _⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
    let ⟨⟨_, _⟩, hb⟩ ← check Γ at' b τ (p ++ [2])
    let ⟨hs⟩ ← needSub (Ty.join (s.narrowTruthy false) τ) τ p
    pure (okC (.subsume (.and ha hb) hs))
  | some Φ, .logical .or a b, τ, p => do
    let ⟨⟨s, _, af⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
    let ⟨⟨_, _⟩, hb⟩ ← check Γ af b τ (p ++ [2])
    let ⟨hs⟩ ← needSub (Ty.join (s.narrowTruthy true) τ) τ p
    pure (okC (.subsume (.or ha hb) hs))
  | some Φ, .logical .nullish a b, τ, p => do
    let ⟨⟨s, at', af⟩, ha⟩ ← synth Γ (some Φ) a (p ++ [1])
    let ⟨⟨_, _⟩, hb⟩ ← check Γ (Fl.val at' af) b τ (p ++ [2])
    let ⟨hs⟩ ← needSub (Ty.join s.nonNullish τ) τ p
    pure (okC (.subsume (.nullish ha hb) hs))
  | Φ, e, τ, p => checkBySynth Γ Φ e τ p
termination_by _ e => 16 * sizeOf e + 11
decreasing_by all_goals check_decreasing

def synthSubs (Γ : Ctx) (Φ : Fl) : (es : List Expr) → Path → Nat → CheckM {Φ' // HasSubs Γ Φ es Φ'}
  | [], _, _ => pure ⟨Φ, .nil⟩
  | e :: es, p, i => do
    let ⟨⟨τ, t, f⟩, h⟩ ← synth Γ Φ e (p ++ [i])
    let ⟨hp⟩ ← need (τ.isPrimitive = true) (p ++ [i]) s!"a template substitution must be primitive, not '{τ}'"
    let ⟨Φ', hs⟩ ← synthSubs Γ (Fl.val t f) es p (i + 1)
    pure ⟨Φ', .cons h hp hs⟩
termination_by es => 16 * sizeOf es + 10
decreasing_by all_goals check_decreasing

def checkElems (Γ : Ctx) (Φ : Fl) : (es : List ArrayElem) → (τ : Ty) → Path → Nat →
    CheckM {Φ' // HasElems Γ Φ es τ Φ'}
  | [], _, _, _ => pure ⟨Φ, .nil⟩
  | .expr e :: es, τ, p, i => do
    let ⟨⟨t, f⟩, h⟩ ← check Γ Φ e τ (p ++ [i, 0])
    let ⟨hs⟩ ← need (sub τ τ = true) (p ++ [i, 0]) s!"internal: subtyping is not reflexive at '{τ}'"
    let ⟨Φ', hes⟩ ← checkElems Γ (Fl.val t f) es τ p (i + 1)
    pure ⟨Φ', .expr h hs hes⟩
  | .spread e :: es, τ, p, i => do
    let ⟨⟨s, t, f⟩, h⟩ ← synth Γ Φ e (p ++ [i, 0])
    let ⟨u, hu⟩ ← needSome s.iterElem (p ++ [i, 0]) s!"type '{s}' is not an array or string"
    let ⟨hs⟩ ← needSub u τ (p ++ [i, 0])
    let ⟨Φ', hes⟩ ← checkElems Γ (Fl.val t f) es τ p (i + 1)
    pure ⟨Φ', .spread h hu hs hes⟩
  | .hole :: _, _, p, i => fail (p ++ [i]) "array holes are unsupported in typed code"
termination_by es => 16 * sizeOf es + 10
decreasing_by all_goals check_decreasing

def checkTupleElems (Γ : Ctx) (Φ : Fl) : (es : List ArrayElem) → (ts : List Ty) → Path → Nat →
    CheckM {Φ' // HasTupleElems Γ Φ es ts Φ'}
  | [], [], _, _ => pure ⟨Φ, .nil⟩
  | .expr e :: es, τ :: ts, p, i => do
    let ⟨⟨t, f⟩, h⟩ ← check Γ Φ e τ (p ++ [i, 0])
    let ⟨hs⟩ ← need (sub τ τ = true) (p ++ [i, 0]) s!"internal: subtyping is not reflexive at '{τ}'"
    let ⟨Φ', hes⟩ ← checkTupleElems Γ (Fl.val t f) es ts p (i + 1)
    pure ⟨Φ', .expr h hs hes⟩
  | _, _, p, i => fail (p ++ [i]) "the array literal does not match the tuple type"
termination_by es => 16 * sizeOf es + 10
decreasing_by all_goals check_decreasing

/-- Object literal properties, checked against the property types of `fs` where it has them. -/
def synthProps (Γ : Ctx) (Φ : Fl) : (ps : List PropDef) → List Field → Path → Nat →
    CheckM {r : List (String × Ty) × Fl // HasProps Γ Φ ps r.1 r.2}
  | [], _, _, _ => pure ⟨([], Φ), .nil⟩
  | .init (.lit k) v :: ps, fs, p, i => do
    let ⟨n, hn⟩ ← needSome (keyName k) (p ++ [i, 0]) "a property name that is not a valid identifier string"
    let ⟨hp⟩ ← need (k ≠ ofString "__proto__") (p ++ [i, 0]) "'__proto__' in an object literal is unsupported"
    let ⟨⟨s, t, f⟩, h⟩ ← match fs.lookup n with
      | some (_, ft) => synthOrCheck Γ Φ v ft (p ++ [i, 1])
      | none => synth Γ Φ v (p ++ [i, 1])
    let ⟨⟨present, Φ'⟩, hs⟩ ← synthProps Γ (Fl.val t f) ps fs p (i + 1)
    pure ⟨((n, s) :: present, Φ'), .init hn hp h hs⟩
  | .method .method (.lit k) g :: ps, fs, p, i => do
    let ⟨n, hn⟩ ← needSome (keyName k) (p ++ [i, 1]) "a property name that is not a valid identifier string"
    let ⟨hp⟩ ← need (k ≠ ofString "__proto__") (p ++ [i, 1]) "'__proto__' in an object literal is unsupported"
    let ⟨hgk⟩ ← need (g.kind = .method) (p ++ [i, 2]) "internal: a method whose function is not a method"
    let F ← annotation (p ++ [i, 2]) "a method"
    let ⟨hw⟩ ← need (Γ.wf F = true) (p ++ [i, 2]) s!"type '{F}' mentions type parameters not in scope"
    let ⟨hg⟩ ← checkFunction Γ g F (p ++ [i, 2])
    let ⟨⟨present, Φ'⟩, hs⟩ ← synthProps Γ (Φ.map (·.capture g.summary.closure.inner)) ps fs p (i + 1)
    pure ⟨((n, F) :: present, Φ'), .method hn hp hgk hw hg hs⟩
  | .method _ _ _ :: _, _, p, i => fail (p ++ [i]) "getters, setters and computed method names are unsupported in typed code"
  | .init (.computed _) _ :: _, _, p, i => fail (p ++ [i]) "computed property names are unsupported in typed code"
  | .spread _ :: _, _, p, i => fail (p ++ [i]) "object spread is unsupported in typed code: it copies properties the type does not mention"
termination_by ps => 16 * sizeOf ps + 10
decreasing_by all_goals check_decreasing

def checkArgs (Γ : Ctx) (Φ : Fl) : (args : List ArrayElem) → (ps : List Ty) → (rest : Option Ty) →
    Path → Nat → Path → CheckM {Φ' // HasArgs Γ Φ args ps rest Φ'}
  | [], ps, _, _, _, pc => do
    let ⟨h⟩ ← need (∀ q ∈ ps, sub .undefined q = true) pc
      s!"expected {ps.length} more arguments"
    pure ⟨Φ, .nil h⟩
  | .expr e :: es, q :: ps, rest, p, i, pc => do
    let ⟨⟨s, t, f⟩, h⟩ ← synthOrCheck Γ Φ e q (p ++ [i, 0])
    let ⟨hs⟩ ← need (sub s q = true) (p ++ [i, 0]) s!"argument {i + 1}: {explain s q}"
    let ⟨Φ', ha⟩ ← checkArgs Γ (Fl.val t f) es ps rest p (i + 1) pc
    pure ⟨Φ', .expr h hs ha⟩
  | .expr e :: es, [], rest, p, i, pc => do
    let ⟨⟨s, t, f⟩, h⟩ ← match rest with
      | some r => synthOrCheck Γ Φ e r (p ++ [i, 0])
      | none => synth Γ Φ e (p ++ [i, 0])
    let ⟨hs⟩ ← need (∀ r, rest = some r → sub s r = true) (p ++ [i, 0]) s!"argument {i + 1} has type '{s}'"
    let ⟨Φ', ha⟩ ← checkArgs Γ (Fl.val t f) es [] rest p (i + 1) pc
    pure ⟨Φ', .extra h hs ha⟩
  | .spread e :: es, [], some r, p, i, pc => do
    let ⟨⟨s, t, f⟩, h⟩ ← synth Γ Φ e (p ++ [i, 0])
    let ⟨u, hu⟩ ← needSome s.iterElem (p ++ [i, 0]) s!"type '{s}' is not an array or string"
    let ⟨hs⟩ ← needSub u r (p ++ [i, 0])
    let ⟨Φ', ha⟩ ← checkArgs Γ (Fl.val t f) es [] (some r) p (i + 1) pc
    pure ⟨Φ', .spread h hu hs ha⟩
  | _ :: _, _, _, p, i, _ => fail (p ++ [i]) "a spread argument must fill a rest parameter"
termination_by args => 16 * sizeOf args + 10
decreasing_by all_goals check_decreasing

/-- An assignment target. -/
def place (Γ : Ctx) : (Φ : Fl) → (target : Expr) → Path →
    CheckM {r : Place × Ty × Ty × Fl // HasPlace Γ Φ target r.1 r.2.1 r.2.2.1 r.2.2.2}
  | none, _, p => fail p "internal: an assignment in unreachable code"
  | some Φ, .ident x, p => do
    let ⟨vt, hvt⟩ ← needSome (Γ.lookup x) p s!"cannot find name '{x}'"
    let ⟨hm⟩ ← need (vt.mutable = true) p s!"cannot assign to '{x}' because it is a constant"
    let ⟨hu⟩ ← need (Φ.uninit.contains x = false) p s!"'{x}' is used before its initialization"
    let ⟨r, hr⟩ ← needSome (Φ.typeOf Γ x) p s!"cannot find name '{x}'"
    pure ⟨(.var x, r, vt.ty, some Φ), .var hvt hm hu hr⟩
  | some Φ, .member o name, p => do
    let ⟨⟨s, t, f⟩, h⟩ ← synth Γ (some Φ) o (p ++ [0])
    let ⟨w, hw⟩ ← needSome (s.writeField name) p s!"cannot assign to property '{name}' of type '{s}'"
    let ⟨r, hr⟩ ← needSome (s.readField name) p s!"cannot assign to property '{name}' of type '{s}'"
    pure ⟨(.prop, r, w, _), .prop h hw hr⟩
  | some Φ, .index (.ident a) k, p => do
    let ⟨I, hI⟩ ← needSome (idxOf? k) (p ++ [1]) "an array element written by a variable or literal index"
    let ⟨hu⟩ ← need (Φ.uninit.contains a = false) p s!"'{a}' is used before its initialization"
    match ha : Φ.typeOf Γ a with
    | some (.array τ false) =>
      let ⟨⟨_, _, _⟩, hk⟩ ← synth Γ (some Φ) k (p ++ [1])
      let ⟨hb⟩ ← need (Φ.hasBound I a = true) p
        s!"the index may be out of bounds; write elements within '{a}.length' or use push"
      pure ⟨(.elem a I, τ, τ, some Φ), .elem hI hu ha hk hb⟩
    | _ => placeTuple Γ Φ (.ident a) k p
  | some Φ, .index o k, p => placeTuple Γ Φ o k p
  | some _, _, p => fail p "an assignment target must be a variable, a property or an array element"
termination_by _ e => 16 * sizeOf e + 10
decreasing_by all_goals check_decreasing

/-- A target of an assignment pattern. -/
def assignTarget (Γ : Ctx) : (Φ : Fl) → (e : Expr) → (τ : Ty) → Path →
    CheckM {Φ' // AssignsTarget Γ Φ e τ Φ'}
  | none, e, _, p => do
    let ⟨h⟩ ← need (e.targetInFragment = true) p "unreachable code must lie in the typed language"
    pure ⟨none, .dead h⟩
  | some Φ, .ident x, τ, p => do
    let ⟨vt, hvt⟩ ← needSome (Γ.lookup x) p s!"cannot find name '{x}'"
    let ⟨hm⟩ ← need (vt.mutable = true) p s!"cannot assign to '{x}' because it is a constant"
    let ⟨hu⟩ ← need (Φ.uninit.contains x = false) p s!"'{x}' is used before its initialization"
    let ⟨hs⟩ ← need (sub τ vt.ty = true) p s!"'{x}': {explain τ vt.ty}"
    pure ⟨_, .var hvt hm hu hs⟩
  | some Φ, .array elems, τ, p => do
    let ⟨hr⟩ ← need (τ.restElem 0 ≠ none) p s!"type '{τ}' is not an array, tuple or string"
    let ⟨Φ', h⟩ ← assignElems Γ (some Φ) τ 0 elems (p ++ [0])
    pure ⟨Φ', .array hr h⟩
  | some Φ, .object props, τ, p => do
    let ⟨Φ', h⟩ ← assignProps Γ (some Φ) τ props (p ++ [0]) 0
    pure ⟨Φ', .object h⟩
  | some Φ, .member o name, τ, p => do
    let ⟨⟨pl, _, w, Φ'⟩, hp⟩ ← place Γ (some Φ) (.member o name) p
    let ⟨⟨hnv⟩, _⟩ ← needSome pl.notVar p "internal: a variable place"
    let ⟨hs⟩ ← needSub τ w p
    pure ⟨Φ', .place hp hnv hs⟩
  | some Φ, .index o k, τ, p => do
    let ⟨⟨pl, _, w, Φ'⟩, hp⟩ ← place Γ (some Φ) (.index o k) p
    let ⟨⟨hnv⟩, _⟩ ← needSome pl.notVar p "internal: a variable place"
    let ⟨hs⟩ ← needSub τ w p
    pure ⟨Φ', .place hp hnv hs⟩
  | some _, _, _, p => fail p "a destructuring target must be a variable, a property, an element or a nested pattern"
termination_by _ e => 16 * sizeOf e + 11
decreasing_by all_goals check_decreasing

/-- An element of an assignment pattern: a target with an optional default. -/
def assignElem (Γ : Ctx) : (Φ : Fl) → (e : Expr) → (τ : Ty) → Path →
    CheckM {Φ' // AssignsElem Γ Φ e τ Φ'}
  | some Φ, .assign none e d, τ, p => do
    if hpl : e.isPlace = true then
      let ⟨⟨pl, _, w, Φ₁⟩, hp⟩ ← place Γ (some Φ) e (p ++ [1])
      let ⟨⟨hnv⟩, _⟩ ← needSome pl.notVar (p ++ [1]) "internal: a variable place"
      let ⟨⟨δ, t, f⟩, hd⟩ ← synthOrCheck Γ Φ₁ d w (p ++ [2])
      let ⟨hs⟩ ← needSub (Ty.join τ.defined δ) w (p ++ [2])
      pure ⟨_, .defaultPlace hp hnv hd hs⟩
    else
      let ⟨⟨δ, t, f⟩, hd⟩ ← synthOrCheck Γ (some Φ) d τ.defined (p ++ [2])
      let ⟨Φ', h⟩ ← assignTarget Γ (Fl.join (some Φ) (Fl.val t f)) e (Ty.join τ.defined δ) (p ++ [1])
      pure ⟨Φ', .default (by simpa using hpl) hd h⟩
  | Φ, e, τ, p => do
    let ⟨Φ', h⟩ ← assignTarget Γ Φ e τ p
    pure ⟨Φ', .target h⟩
termination_by _ e => 16 * sizeOf e + 14
decreasing_by all_goals check_decreasing

def assignElems (Γ : Ctx) (Φ : Fl) (src : Ty) : (i : Nat) → (es : List ArrayElem) → Path →
    CheckM {Φ' // AssignsElems Γ Φ src i es Φ'}
  | _, [], _ => pure ⟨Φ, .nil⟩
  | i, .hole :: es, p => do
    let ⟨Φ', h⟩ ← assignElems Γ Φ src (i + 1) es p
    pure ⟨Φ', .hole h⟩
  | i, .expr e :: es, p => do
    let ⟨ρ, hρ⟩ ← needSome (src.elemAt 0 i) (p ++ [i]) s!"type '{src}' is not an array, tuple or string"
    let ⟨Φ₁, he⟩ ← assignElem Γ Φ e ρ (p ++ [i, 0])
    let ⟨Φ', hes⟩ ← assignElems Γ Φ₁ src (i + 1) es p
    pure ⟨Φ', .elem hρ he hes⟩
  | i, [.spread e], p => do
    let ⟨u, hu⟩ ← needSome (src.restElem i) (p ++ [i]) s!"type '{src}' is not an array, tuple or string"
    let ⟨Φ', h⟩ ← assignTarget Γ Φ e (.array u false) (p ++ [i, 0])
    pure ⟨Φ', .rest hu h⟩
  | i, .spread _ :: _, p => fail (p ++ [i]) "a rest element must be last"
termination_by _ es => 16 * sizeOf es + 10
decreasing_by all_goals check_decreasing

def assignProps (Γ : Ctx) (Φ : Fl) (τ : Ty) : (ps : List PropDef) → Path → Nat →
    CheckM {Φ' // AssignsProps Γ Φ τ ps Φ'}
  | [], _, _ => pure ⟨Φ, .nil⟩
  | .init (.lit k) e :: ps, p, i => do
    let ⟨n, hn⟩ ← needSome (keyName k) (p ++ [i, 0]) "a property name that is not a valid identifier string"
    let ⟨ρ, hρ⟩ ← needSome (τ.readField n) (p ++ [i, 0]) s!"property '{n}' does not exist on type '{τ}'"
    let ⟨Φ₁, he⟩ ← assignElem Γ Φ e ρ (p ++ [i, 1])
    let ⟨Φ', hps⟩ ← assignProps Γ Φ₁ τ ps p (i + 1)
    pure ⟨Φ', .cons hn hρ he hps⟩
  | _ :: _, p, i => fail (p ++ [i]) "a destructuring property must have a literal key and a target"
termination_by ps => 16 * sizeOf ps + 10
decreasing_by all_goals check_decreasing

def placeTuple (Γ : Ctx) (Φ : Flow) : (o k : Expr) → Path →
    CheckM {r : Place × Ty × Ty × Fl // HasPlace Γ (some Φ) (.index o k) r.1 r.2.1 r.2.2.1 r.2.2.2}
  | o, .num n, p => do
    let ⟨⟨s, t, f⟩, h⟩ ← synth Γ (some Φ) o (p ++ [0])
    match s, h with
    | .tuple ts false, h =>
      let ⟨l, hl⟩ ← needSome (Lit.ofNumber? n) (p ++ [1]) "a tuple element needs a natural literal index"
      let ⟨i, hi⟩ ← needSome l.toNat? (p ++ [1]) "a tuple element needs a natural literal index"
      let ⟨τ, hτ⟩ ← needSome ts[i]? (p ++ [1]) s!"index {i} is out of the bounds of the tuple"
      pure ⟨(.prop, τ, τ, _), .tupleElem h hl hi hτ⟩
    | s, _ => fail p s!"cannot assign to an element of type '{s}'"
  | _, _, p => fail p "an array element must be written through a variable, with a variable or literal index within bounds"
termination_by o k => 16 * (sizeOf o + sizeOf k) + 9
decreasing_by all_goals check_decreasing


def bindPattern (Γ : Ctx) : (Φ : Fl) → (q : Pattern) → (τ : Ty) → (n : Nat) → Path →
    CheckM {Φ' // BindsPattern Γ Φ q τ n Φ'}
  | none, q, _, _, p => do
    let ⟨h⟩ ← need (q.inFragment = true) p "unreachable code must lie in the typed language"
    pure ⟨none, .dead h⟩
  | some Φ, .ident x, τ, _, p => do
    let ⟨vt, hvt⟩ ← needSome (Γ.lookup x) p s!"cannot find name '{x}'"
    let ⟨hs⟩ ← need (sub τ vt.ty = true) p s!"'{x}': {explain τ vt.ty}"
    let ⟨hu⟩ ← need (Φ.uninit.contains x = true) p s!"internal: '{x}' is not being declared"
    pure ⟨_, .ident hvt hs hu⟩
  | some Φ, .default q d, τ, _, p => do
    let ⟨⟨δ, t, f⟩, hd⟩ ← synthOrCheck Γ (some Φ) d τ.defined (p ++ [1])
    let ⟨Φ', hq⟩ ← bindPattern Γ (Fl.join (some Φ) (Fl.val t f)) q (Ty.join τ.defined δ) 0 (p ++ [0])
    pure ⟨Φ', .default hd hq⟩
  | some Φ, .array elems rest, τ, n, p => do
    let ⟨hr⟩ ← need (τ.restElem 0 ≠ none) p s!"type '{τ}' is not an array, tuple or string"
    let ⟨Φ', h⟩ ← bindElems Γ (some Φ) τ n 0 elems rest p
    pure ⟨Φ', .array hr h⟩
  | some Φ, .object props none, τ, _, p => do
    let ⟨Φ', h⟩ ← bindProps Γ (some Φ) τ props (p ++ [0]) 0
    pure ⟨Φ', .object h⟩
  | some _, .object _ (some _), _, _, p => fail p "object rest patterns are unsupported in typed code"
termination_by _ q => 16 * sizeOf q + 10
decreasing_by all_goals check_decreasing

def bindElems (Γ : Ctx) (Φ : Fl) (src : Ty) (n : Nat) : (i : Nat) → (es : List (Option Pattern)) →
    (rest : Option Pattern) → Path → CheckM {Φ' // BindsElems Γ Φ src n i es rest Φ'}
  | _, [], none, _ => pure ⟨Φ, .nil⟩
  | i, [], some r, p => do
    let ⟨u, hu⟩ ← needSome (src.restElem i) p s!"type '{src}' is not an array, tuple or string"
    let ⟨Φ', h⟩ ← bindPattern Γ Φ r (.array u false) 0 (p ++ [1])
    pure ⟨Φ', .rest hu h⟩
  | i, none :: es, rest, p => do
    let ⟨Φ', h⟩ ← bindElems Γ Φ src n (i + 1) es rest p
    pure ⟨Φ', .hole h⟩
  | i, some q :: es, rest, p => do
    let ⟨τ, hτ⟩ ← needSome (src.elemAt n i) p s!"type '{src}' is not an array, tuple or string"
    let ⟨Φ₁, hq⟩ ← bindPattern Γ Φ q τ 0 (p ++ [0, i])
    let ⟨Φ', hes⟩ ← bindElems Γ Φ₁ src n (i + 1) es rest p
    pure ⟨Φ', .elem hτ hq hes⟩
termination_by _ es rest => 16 * (sizeOf es + sizeOf rest) + 10
decreasing_by all_goals check_decreasing

def bindProps (Γ : Ctx) (Φ : Fl) (τ : Ty) : (ps : List (PropName × Pattern)) → Path → Nat →
    CheckM {Φ' // BindsProps Γ Φ τ ps Φ'}
  | [], _, _ => pure ⟨Φ, .nil⟩
  | (.lit k, q) :: ps, p, i => do
    let ⟨n, hn⟩ ← needSome (keyName k) (p ++ [i, 0]) "a property name that is not a valid identifier string"
    let ⟨ρ, hρ⟩ ← needSome (τ.readField n) (p ++ [i, 0]) s!"property '{n}' does not exist on type '{τ}'"
    let ⟨Φ₁, hq⟩ ← bindPattern Γ Φ q ρ 0 (p ++ [i, 1])
    let ⟨Φ', hps⟩ ← bindProps Γ Φ₁ τ ps p (i + 1)
    pure ⟨Φ', .cons hn hρ hq hps⟩
  | (.computed _, _) :: _, p, i => fail (p ++ [i]) "computed property names are unsupported in typed code"
termination_by ps => 16 * sizeOf ps + 10
decreasing_by all_goals check_decreasing

def bindParams (Γ : Ctx) (Φ : Fl) : (ps : List Pattern) → (ts : List Ty) → Path → Nat →
    CheckM {Φ' // BindsParams Γ Φ ps ts Φ'}
  | [], [], _, _ => pure ⟨Φ, .nil⟩
  | q :: ps, τ :: ts, p, i => do
    let ⟨Φ₁, hq⟩ ← bindPattern Γ Φ q τ 0 (p ++ [i])
    let ⟨Φ', hps⟩ ← bindParams Γ Φ₁ ps ts p (i + 1)
    pure ⟨Φ', .cons hq hps⟩
  | _, _, p, _ => fail p "the parameters do not match the function type"
termination_by ps => 16 * sizeOf ps + 10
decreasing_by all_goals check_decreasing

def bindRest (Γ : Ctx) (Φ : Fl) : (r : Option Pattern) → (u : Option Ty) → Path →
    CheckM {Φ' // BindsRest Γ Φ r u Φ'}
  | none, none, _ => pure ⟨Φ, .none⟩
  | some r, some u, p => do
    let ⟨Φ', h⟩ ← bindPattern Γ Φ r (.array u false) 0 p
    pure ⟨Φ', .some h⟩
  | _, _, p => fail p "the rest parameter does not match the function type"
termination_by r => 16 * sizeOf r + 11
decreasing_by all_goals check_decreasing

def checkDecls (Γ : Ctx) : (Φ : Fl) → (k : DeclKind) → (ds : List (Pattern × Option Expr)) → Path → Nat →
    CheckM {Φ' // HasDecls Γ Φ k ds Φ'}
  | none, _, ds, p, _ => do
    let ⟨h⟩ ← need (Stmt.declsInFragment ds = true) p "unreachable code must lie in the typed language"
    pure ⟨none, .dead h⟩
  | some Φ, _, [], _, _ => pure ⟨some Φ, .nil⟩
  | some Φ, k, (q, some e) :: ds, p, i => do
    let ⟨⟨s, t, f⟩, he⟩ ← match q with
      | .ident x => match Γ.lookup x with
        | some vt => synthOrCheck Γ (some Φ) e vt.ty (p ++ [i, 1])
        | none => synth Γ (some Φ) e (p ++ [i, 1])
      | _ => synth Γ (some Φ) e (p ++ [i, 1])
    let ⟨Φ₁, hb⟩ ← bindPattern Γ (Fl.val t f) q s (minLength Φ e) (p ++ [i, 0])
    let ⟨Φ', hds⟩ ← checkDecls Γ Φ₁ k ds p (i + 1)
    pure ⟨Φ', .init he hb hds⟩
  | some Φ, .let, (.ident x, none) :: ds, p, i => do
    let ⟨Φ₁, hb⟩ ← bindPattern Γ (some Φ) (.ident x) .undefined 0 (p ++ [i, 0])
    let ⟨Φ', hds⟩ ← checkDecls Γ Φ₁ .let ds p (i + 1)
    pure ⟨Φ', .uninit hb hds⟩
  | some _, _, _ :: _, p, i => fail (p ++ [i]) "a declaration without an initializer must be a 'let' of a single name"
termination_by _ _ ds => 16 * sizeOf ds + 10
decreasing_by all_goals check_decreasing

def checkFunction (Γ : Ctx) (f : Function) (F : Ty) (p : Path) : CheckM (PLift (HasFunction Γ f F)) :=
  match f, F with
  | .mk name params restPat body kind, .fn tps recv ps rest res => do
    let ⟨hk⟩ ← need (kind = .normal ∨ kind = .arrow ∨ kind = .method) p
      "classes, generators and async functions are unsupported in typed code"
    let ⟨hl⟩ ← need (params.length = ps.length) p s!"the function has {params.length} parameters but its type '{F}' has {ps.length}"
    let ⟨hr⟩ ← need (restPat.isSome = rest.isSome) p s!"the rest parameter does not match the function type '{F}'"
    let ⟨htps⟩ ← need (tps.all (!Γ.tvars.contains ·) = true) p "a type parameter shadows one in scope"
    let mut acc := #[]
    for (q, i) in params.zipIdx do
      acc := acc ++ (← patternDecls q (p ++ [1, i]) true).toArray
    if let some r := restPat then
      acc := acc ++ (← patternDecls r (p ++ [2]) true).toArray
    let pdecls := acc.toList
    let ⟨hn⟩ ← need (pdecls.map (·.1) = Pattern.listNames params ++ Pattern.restNames restPat) p "internal: parameter names"
    let ⟨hm⟩ ← need (pdecls.all (·.2.mutable) = true) p "internal: parameter mutability"
    let ⟨hf⟩ ← need (Γ.fresh (pdecls.map (·.1)) = true) p (shadowError Γ (pdecls.map (·.1)))
    let Γ' := Γ.enter pdecls tps (if kind = .arrow then Γ.this else recv) res
      (Function.mk name params restPat body kind).summary.innerAssigned
    let ⟨hw⟩ ← need (pdecls.all (Γ'.wf ·.2.ty) = true) p "a parameter type mentions type parameters not in scope"
    let ⟨Φp, hp⟩ ← bindParams Γ' (some (entryFlow (pdecls.map (·.1)))) params ps (p ++ [1]) 0
    let ⟨Φr, hrest⟩ ← bindRest Γ' Φp restPat rest (p ++ [2])
    let ⟨⟨Φend, J⟩, hb⟩ ← checkScope Γ' Φr body (p ++ [3])
    let ⟨hJ⟩ ← need (J = []) p "a break or continue leaves the function"
    have hb : HasScope Γ' Φr body Φend [] := hJ ▸ hb
    let ⟨he⟩ ← need (Φend.isSome → sub .undefined res = true) p
      s!"the end of the function body is reachable, and the result type '{res}' does not accept undefined"
    let ⟨ha⟩ ← need ((Function.mk name params restPat body kind).summary.closure.innerAssigned.all
      (fun y => (Γ.lookup y).all (·.mutable)) = true) p "the function assigns a constant"
    pure ⟨.mk hl hr hk htps hn hm hf hw rfl hp hrest hb he ha⟩
  | _, F => fail p s!"a function annotated with '{F}'"
termination_by 16 * sizeOf f + 15
decreasing_by all_goals check_decreasing

def checkScope (Γ : Ctx) : (Φ : Fl) → (body : List Stmt) → Path → CheckM {r : Fl × Jumps // HasScope Γ Φ body r.1 r.2}
  | none, body, p => do
    let ⟨h⟩ ← need (Stmt.listInFragment body = true) p "unreachable code must lie in the typed language"
    pure ⟨(none, []), .dead h⟩
  | some Φ, body, p => do
    let decls ← scopeDecls body p
    let ⟨h1⟩ ← need (decls.map (·.1) = (scopeNames body).map (·.1)) p "internal: scope names"
    let ⟨h2⟩ ← need ((decls.map (·.2.mutable)) = (scopeNames body).map (·.2)) p "internal: scope mutability"
    let ⟨h3⟩ ← need (Γ.fresh (decls.map (·.1)) = true) p (shadowError Γ (decls.map (·.1)))
    let ⟨h4⟩ ← need (decls.all (Γ.wf ·.2.ty) = true) p "a declared type mentions type parameters not in scope"
    let ⟨hf⟩ ← checkFunDecls (Γ.extend decls) body p 0
    let ⟨_, hs⟩ ← checkStmts (Γ.extend decls)
      (some ((Φ.declare ((lexicalNames body).map (·.1))).capture
        (Stmt.summaries (body.filter (· matches .funDecl ..))).inner)) body p 0
    pure ⟨(_, _), .mk h1 h2 h3 h4 hf hs⟩
termination_by _ body => 16 * sizeOf body + 14
decreasing_by all_goals check_decreasing

def checkFunDecls (Γ : Ctx) : (ss : List Stmt) → Path → Nat →
    CheckM (PLift (∀ x g vt, Stmt.funDecl x g ∈ ss → Γ.lookup x = some vt → HasFunction Γ g vt.ty))
  | [], _, _ => pure ⟨fun _ _ _ h => nomatch h⟩
  | s :: ss, p, i => do
    let ⟨h₁⟩ ← checkFunDecl Γ s (p ++ [i])
    let ⟨h₂⟩ ← checkFunDecls Γ ss p (i + 1)
    pure ⟨fun x g vt hm hl => by
      cases hm with
      | head => exact h₁ x g vt rfl hl
      | tail _ hm => exact h₂ x g vt hm hl⟩
termination_by ss => 16 * sizeOf ss + 13
decreasing_by all_goals check_decreasing

def checkFunDecl (Γ : Ctx) (s : Stmt) (p : Path) :
    CheckM (PLift (∀ x g vt, s = Stmt.funDecl x g → Γ.lookup x = some vt → HasFunction Γ g vt.ty)) :=
  match hs : s.funDecl? with
  | some (x, g) => do
    let ⟨vt, hvt⟩ ← needSome (Γ.lookup x) p s!"cannot find name '{x}'"
    let ⟨hg⟩ ← checkFunction Γ g vt.ty (p ++ [1])
    pure ⟨fun y g' vt' heq hl => by
      have := Stmt.funDecl?_eq hs
      rw [this] at heq; cases heq; rw [hvt] at hl; cases hl; exact hg⟩
  | none => pure ⟨fun y g' vt' heq _ => by subst heq; simp [Stmt.funDecl?] at hs⟩
termination_by 16 * sizeOf s + 12
decreasing_by all_goals (have := Stmt.funDecl?_eq hs; subst this; check_decreasing)

def checkStmts (Γ : Ctx) : (Φ : Fl) → (ss : List Stmt) → Path → Nat →
    CheckM {r : Fl × Jumps // HasStmts Γ Φ ss r.1 r.2}
  | Φ, [], _, _ => pure ⟨(Φ, []), .nil⟩
  | some Φ₀, .decl .let ds :: ss, p, i => do
    let ⟨Φ₁, hd⟩ ← checkDecls Γ (some Φ₀) .let ds (p ++ [i, 1]) 0
    let ⟨_, hs⟩ ← checkStmts Γ Φ₁ ss p (i + 1)
    pure ⟨(_, _), .decl (Or.inl rfl) hd hs⟩
  | some Φ₀, .decl .const ds :: ss, p, i => do
    let ⟨Φ₁, hd⟩ ← checkDecls Γ (some Φ₀) .const ds (p ++ [i, 1]) 0
    let ⟨_, hs⟩ ← checkStmts Γ Φ₁ ss p (i + 1)
    pure ⟨(_, _), .decl (Or.inr rfl) hd hs⟩
  | Φ, s :: ss, p, i => do
    let ⟨⟨Φ₁, _⟩, h⟩ ← checkStmt Γ Φ [] s (p ++ [i])
    let ⟨_, hs⟩ ← checkStmts Γ Φ₁ ss p (i + 1)
    pure ⟨(_, _), .cons h hs⟩
termination_by _ ss => 16 * sizeOf ss + 13
decreasing_by all_goals check_decreasing

def checkStmt (Γ : Ctx) : (Φ : Fl) → (L : List String) → (s : Stmt) → Path →
    CheckM {r : Fl × Jumps // HasStmt Γ Φ L s r.1 r.2}
  | none, _, s, p => do
    let ⟨h⟩ ← need (s.inFragment = true) p "unreachable code must lie in the typed language"
    pure ⟨(none, []), .dead h⟩
  | some Φ, _, .expr e, p => do
    let ⟨⟨_, _, _⟩, h⟩ ← synth Γ (some Φ) e (p ++ [0])
    pure ⟨(_, _), .expr h⟩
  | some _, _, .decl .var _, p => fail p "'var' declarations are unsupported in typed code; use 'let' or 'const'"
  | some _, _, .decl _ _, p => fail p "a lexical declaration must be directly in a block"
  | some Φ, _, .funDecl x g, p => do
    let ⟨h⟩ ← need ((Stmt.funDecl x g).inFragment = true) p
      "a function declaration must be an ordinary function of the typed language"
    pure ⟨(_, _), .funDecl h⟩
  | some Φ, _, .empty, _ => pure ⟨(_, _), .empty⟩
  | some Φ, _, .block body, p => do
    let ⟨_, h⟩ ← checkScope Γ (some Φ) body (p ++ [0])
    pure ⟨(_, _), .block h⟩
  | some Φ, _, .if c s₁ (some s₂), p => do
    let ⟨⟨_, t, f⟩, hc⟩ ← synth Γ (some Φ) c (p ++ [0])
    let ⟨_, h₁⟩ ← checkStmt Γ t [] s₁ (p ++ [1])
    let ⟨_, h₂⟩ ← checkStmt Γ f [] s₂ (p ++ [2])
    pure ⟨(_, _), .ite hc h₁ h₂⟩
  | some Φ, _, .if c s₁ none, p => do
    let ⟨⟨_, t, _⟩, hc⟩ ← synth Γ (some Φ) c (p ++ [0])
    let ⟨_, h₁⟩ ← checkStmt Γ t [] s₁ (p ++ [1])
    pure ⟨(_, _), .ifThen hc h₁⟩
  | some Φ, L, .while c body, p => checkWhile Γ Φ L c body p
  | some Φ, L, .doWhile body c, p => checkDoWhile Γ Φ L body c p
  | some Φ, L, .for none test update body, p => do
    let ⟨_, h⟩ ← checkFor Γ Φ L none test update body p
    pure ⟨(_, _), .forLoop h⟩
  | some Φ, L, .for (some (.expr e)) test update body, p => do
    let ⟨⟨_, t, f⟩, he⟩ ← synth Γ (some Φ) e (p ++ [0, 0])
    let ⟨Φ₀, h₀⟩ ← needSome (Fl.val t f) p "unreachable loop"
    let ⟨_, h⟩ ← checkFor Γ Φ₀ L (some (.expr e)) test update body p
    pure ⟨(_, _), .forExpr he h₀ h⟩
  | some Φ, L, .for (some (.decl k ds)) test update body, p => do
    let ⟨hk⟩ ← need (k = .let ∨ k = .const) p "'var' declarations are unsupported in typed code; use 'let' or 'const'"
    let mut acc := #[]
    for ((q, _), i) in ds.zipIdx do
      acc := acc ++ (← patternDecls q (p ++ [0, 1, i, 0]) (k == .let)).toArray
    let decls := acc.toList
    let ⟨h1⟩ ← need (decls.map (·.1) = declNames ds) p "internal: loop declaration names"
    let ⟨h2⟩ ← need (decls.all (fun d => d.2.mutable == (k == .let)) = true) p "internal: loop declaration mutability"
    let ⟨h3⟩ ← need (Γ.fresh (decls.map (·.1)) = true) p (shadowError Γ (decls.map (·.1)))
    let ⟨h4⟩ ← need (decls.all (Γ.wf ·.2.ty) = true) p "a declared type mentions type parameters not in scope"
    let ⟨Φ₀?, hd⟩ ← checkDecls (Γ.extend decls) (some (Φ.declare (declNames ds))) k ds (p ++ [0, 1]) 0
    match Φ₀?, hd with
    | some Φ₀, hd =>
      let ⟨_, h⟩ ← checkFor (Γ.extend decls) Φ₀ L (some (.decl k ds)) test update body p
      pure ⟨(_, _), .forDecl hk h1 h2 h3 h4 hd h⟩
    | none, _ => fail p "unreachable loop"
  | some Φ, L, .forOf (some k) target iter body, p => checkForOf Γ Φ L k target iter body p
  | some _, _, .classDecl _ _, p => fail p "classes are unsupported in typed code"
  | some _, _, .forOf none _ _ _, p => fail p "'for-of' must declare its binding with 'let' or 'const'"
  | some Φ, _, .return (some e), p => do
    let ⟨⟨s, t, f⟩, h⟩ ← synthOrCheck Γ (some Φ) e Γ.ret (p ++ [0])
    let ⟨hs⟩ ← need (sub s Γ.ret = true) (p ++ [0]) (explain s Γ.ret)
    let ⟨hc⟩ ← need (Fl.callable (Fl.val t f) = true) p (callableError (Fl.val t f))
    pure ⟨(_, _), .ret h hs hc⟩
  | some Φ, _, .return none, p => do
    let ⟨hs⟩ ← need (sub .undefined Γ.ret = true) p (explain .undefined Γ.ret)
    let ⟨hc⟩ ← need (Φ.callable = true) p (callableError (some Φ))
    pure ⟨(_, _), .retUndefined hs hc⟩
  | some Φ, _, .break l, p => do
    let ⟨hb⟩ ← need (Γ.canBreak l = true) p "a 'break' without a target"
    let ⟨hc⟩ ← need (Φ.callable = true) p (callableError (some Φ))
    pure ⟨(_, _), .brk hb hc⟩
  | some Φ, _, .continue l, p => do
    let ⟨hb⟩ ← need (Γ.canContinue l = true) p "a 'continue' without a target loop"
    let ⟨hc⟩ ← need (Φ.callable = true) p (callableError (some Φ))
    pure ⟨(_, _), .cont hb hc⟩
  | some Φ, _, .throw e, p => do
    let ⟨⟨_, t, f⟩, h⟩ ← synth Γ (some Φ) e (p ++ [0])
    let ⟨hc⟩ ← need (Fl.callable (Fl.val t f) = true) p (callableError (Fl.val t f))
    pure ⟨(_, _), .throw h hc⟩
  | some Φ, _, .try block handler none, p => do
    let ⟨_, hb⟩ ← checkScope Γ (some Φ) block (p ++ [0])
    let ⟨_, hh⟩ ← checkHandler Γ (Φ.weaken Γ (Stmt.summaries block)) handler (p ++ [1])
    pure ⟨(_, _), .tryCatch hb hh⟩
  | some Φ, _, .try block handler (some fin), p => do
    let ⟨_, hb⟩ ← checkScope Γ (some Φ) block (p ++ [0])
    let ⟨_, hh⟩ ← checkHandler Γ (Φ.weaken Γ (Stmt.summaries block)) handler (p ++ [1])
    let ⟨_, hf⟩ ← checkScope Γ (some (Φ.weaken Γ (Stmt.summaries block ++ Stmt.handlerSummary handler))) fin (p ++ [2])
    pure ⟨(_, _), .tryFinally hb hh hf⟩
  | some Φ, L, .labeled l s, p => do
    let ⟨_, h⟩ ← checkStmt (Γ.pushJump (.label l)) (some Φ) (L ++ [l]) s (p ++ [1])
    pure ⟨(_, _), .labeled h⟩
  | some Φ, _, .switch d cases, p => do
    let ⟨⟨_, t, f⟩, hd⟩ ← synth Γ (some Φ) d (p ++ [0])
    let ⟨Φd, hΦ⟩ ← needSome (Fl.val t f) p "unreachable switch"
    let ⟨h1⟩ ← need (cases.all (fun c => c.1.all (litExprTy · |>.isSome)) = true) p
      "case tests must be literals in typed code"
    let ⟨h2⟩ ← need (scopeNames (cases.flatMap (·.2)) = []) p
      "declarations directly in case clauses are unsupported in typed code; use a block"
    let ⟨h2'⟩ ← need ((cases.flatMap (·.2)).all (!· matches .decl ..) = true) p
      "declarations directly in case clauses are unsupported in typed code; use a block"
    let ⟨h3⟩ ← need ((cases.filter (·.1.isNone)).length ≤ 1) p "duplicate default clauses"
    let ⟨_, hc⟩ ← checkCases (Γ.pushJump .switch) Φd d none cases (p ++ [1]) 0
    pure ⟨(_, _), .switch hd hΦ h1 h2 h2' h3 hc⟩
termination_by _ _ s => 16 * sizeOf s + 12
decreasing_by all_goals check_decreasing

def checkWhile (Γ : Ctx) (Φ : Flow) (L : List String) (c : Expr) (body : Stmt) (p : Path) :
    CheckM {r : Fl × Jumps // HasStmt Γ (some Φ) L (.while c body) r.1 r.2} := do
  let sm := (Stmt.while c body).summary
  let attempt (Φh : Flow) : CheckM (Except Fl {r : Fl × Jumps // HasStmt Γ (some Φ) L (.while c body) r.1 r.2}) := do
    let ⟨⟨_, t, f⟩, hc⟩ ← synth Γ (some Φh) c (p ++ [0])
    let ⟨⟨Φe, J⟩, hb⟩ ← checkStmt (Γ.pushJump (.loop L)) t [] body (p ++ [1])
    if hle : Flow.le Γ Φ Φh = true then
      if hinv : Fl.le Γ Φe (some Φh) = true then
        if hcont : Fl.le Γ (J.flow (isContinue L)) (some Φh) = true then
          return .ok ⟨(_, _), .whileLoop hle hc hb hinv hcont⟩
    return .error (Fl.join Φe (J.flow (isContinue L)))
  let rec go (Φh : Flow) (ends : List Fl) : Nat → CheckM {r : Fl × Jumps // HasStmt Γ (some Φ) L (.while c body) r.1 r.2}
    | 0 => fail p "the loop's flow facts do not stabilize"
    | n + 1 => do
      match ← attempt Φh with
      | .ok r => pure r
      | .error Φe => go (loopCandidates Γ Φ sm (ends ++ [Φe])) (ends ++ [Φe]) n
  go Φ [] 4
termination_by 16 * (sizeOf c + sizeOf body) + 13
decreasing_by all_goals check_decreasing

def checkDoWhile (Γ : Ctx) (Φ : Flow) (L : List String) (body : Stmt) (c : Expr) (p : Path) :
    CheckM {r : Fl × Jumps // HasStmt Γ (some Φ) L (.doWhile body c) r.1 r.2} := do
  let sm := (Stmt.doWhile body c).summary
  let attempt (Φh : Flow) : CheckM (Except Fl {r : Fl × Jumps // HasStmt Γ (some Φ) L (.doWhile body c) r.1 r.2}) := do
    let ⟨⟨Φe, J⟩, hb⟩ ← checkStmt (Γ.pushJump (.loop L)) (some Φh) [] body (p ++ [0])
    let ⟨⟨_, t, f⟩, hc⟩ ← synth Γ (Fl.join Φe (J.flow (isContinue L))) c (p ++ [1])
    if hle : Flow.le Γ Φ Φh = true then
      if hinv : Fl.le Γ t (some Φh) = true then
        return .ok ⟨(_, _), .doWhileLoop hle hb hc hinv⟩
    return .error t
  let rec go (Φh : Flow) (ends : List Fl) : Nat → CheckM {r : Fl × Jumps // HasStmt Γ (some Φ) L (.doWhile body c) r.1 r.2}
    | 0 => fail p "the loop's flow facts do not stabilize"
    | n + 1 => do
      match ← attempt Φh with
      | .ok r => pure r
      | .error Φe => go (loopCandidates Γ Φ sm (ends ++ [Φe])) (ends ++ [Φe]) n
  go Φ [] 4
termination_by 16 * (sizeOf c + sizeOf body) + 13
decreasing_by all_goals check_decreasing

def checkFor (Γ : Ctx) (Φ : Flow) (L : List String) (init : Option ForInit) (test update : Option Expr)
    (body : Stmt) (p : Path) : CheckM {r : Fl × Jumps // HasFor Γ Φ L (.for init test update body) r.1 r.2} := do
  let sm := (Stmt.for init test update body).summary
  let attempt (Φh : Flow) : CheckM (Except Fl {r : Fl × Jumps // HasFor Γ Φ L (.for init test update body) r.1 r.2}) := do
    let ⟨⟨t, f⟩, ht⟩ ← checkTest Γ Φh test (p ++ [1])
    let ⟨⟨Φe, J⟩, hb⟩ ← checkStmt (Γ.pushJump (.loop L)) t [] body (p ++ [3])
    let ⟨Φu, hu⟩ ← checkUpdate Γ (Fl.join Φe (J.flow (isContinue L))) update (p ++ [2])
    if hle : Flow.le Γ Φ Φh = true then
      if hinv : Fl.le Γ Φu (some Φh) = true then
        return .ok ⟨(_, _), .mk hle ht hb hu hinv⟩
    return .error Φu
  let rec go (Φh : Flow) (ends : List Fl) : Nat → CheckM {r : Fl × Jumps // HasFor Γ Φ L (.for init test update body) r.1 r.2}
    | 0 => fail p "the loop's flow facts do not stabilize"
    | n + 1 => do
      match ← attempt Φh with
      | .ok r => pure r
      | .error Φe => go (loopCandidates Γ Φ sm (ends ++ [Φe])) (ends ++ [Φe]) n
  go Φ [] 4
termination_by 16 * (sizeOf test + sizeOf update + sizeOf body) + 13
decreasing_by all_goals check_decreasing

def checkTest (Γ : Ctx) (Φ : Flow) : (test : Option Expr) → Path → CheckM {r : Fl × Fl // HasTest Γ Φ test r.1 r.2}
  | none, _ => pure ⟨(some Φ, none), .none⟩
  | some c, p => do
    let ⟨⟨_, t, f⟩, h⟩ ← synth Γ (some Φ) c p
    pure ⟨(t, f), .some h⟩
termination_by test => 16 * sizeOf test + 9
decreasing_by all_goals check_decreasing

def checkUpdate (Γ : Ctx) (Φ : Fl) : (update : Option Expr) → Path → CheckM {Φ' // HasUpdate Γ Φ update Φ'}
  | none, _ => pure ⟨Φ, .none⟩
  | some u, p => do
    let ⟨⟨_, t, f⟩, h⟩ ← synth Γ Φ u p
    pure ⟨_, .some h⟩
termination_by update => 16 * sizeOf update + 9
decreasing_by all_goals check_decreasing

def checkForOf (Γ : Ctx) (Φ : Flow) (L : List String) (k : DeclKind) (target : Pattern) (iter : Expr)
    (body : Stmt) (p : Path) : CheckM {r : Fl × Jumps // HasStmt Γ (some Φ) L (.forOf (some k) target iter body) r.1 r.2} := do
  let ⟨hk⟩ ← need (k = .let ∨ k = .const) p "'var' declarations are unsupported in typed code; use 'let' or 'const'"
  let decls ← patternDecls target (p ++ [1]) (k == .let)
  let ⟨h1⟩ ← need (decls.map (·.1) = target.names) p "internal: loop declaration names"
  let ⟨h2⟩ ← need (decls.all (fun d => d.2.mutable == (k == .let)) = true) p "internal: loop declaration mutability"
  let ⟨h3⟩ ← need (Γ.fresh (decls.map (·.1)) = true) p (shadowError Γ (decls.map (·.1)))
  let ⟨h4⟩ ← need (decls.all (Γ.wf ·.2.ty) = true) p "a declared type mentions type parameters not in scope"
  let ⟨⟨s, t, f⟩, hi⟩ ← synth Γ (some Φ) iter (p ++ [2])
  let ⟨u, hu⟩ ← needSome s.iterElem (p ++ [2]) s!"type '{s}' is not an array or string"
  let ⟨Φ₀, _⟩ ← needSome (Fl.val t f) p "unreachable loop"
  let sm := (Stmt.forOf (some k) target iter body).summary
  let attempt (Φh : Flow) : CheckM (Except Fl {r : Fl × Jumps // HasStmt Γ (some Φ) L (.forOf (some k) target iter body) r.1 r.2}) := do
    let ⟨Φb, hb⟩ ← bindPattern (Γ.extend decls) (some (Φh.declare target.names)) target u 0 (p ++ [1])
    let ⟨⟨Φe, J⟩, he⟩ ← checkStmt ((Γ.extend decls).pushJump (.loop L)) Φb [] body (p ++ [3])
    if hle : Fl.le Γ (Fl.val t f) (some Φh) = true then
      if hinv : Fl.le Γ (Φe.map (·.drop target.names)) (some Φh) = true then
        if hcont : Fl.le Γ ((J.flow (isContinue L)).map (·.drop target.names)) (some Φh) = true then
          return .ok ⟨(_, _), .forOf hk h1 h2 h3 h4 hi hu hle hb he hinv hcont⟩
    return .error ((Fl.join Φe (J.flow (isContinue L))).map (·.drop target.names))
  let rec go (Φh : Flow) (ends : List Fl) : Nat →
      CheckM {r : Fl × Jumps // HasStmt Γ (some Φ) L (.forOf (some k) target iter body) r.1 r.2}
    | 0 => fail p "the loop's flow facts do not stabilize"
    | n + 1 => do
      match ← attempt Φh with
      | .ok r => pure r
      | .error Φe => go (loopCandidates Γ Φ₀ sm (ends ++ [Φe])) (ends ++ [Φe]) n
  go Φ₀ [] 4
termination_by 16 * (sizeOf target + sizeOf iter + sizeOf body) + 13
decreasing_by all_goals check_decreasing

def checkCases (Γ : Ctx) (Φd : Flow) (d : Expr) (fall : Fl) : (cases : List (Option Expr × List Stmt)) →
    Path → Nat → CheckM {r : Fl × Jumps // HasCases Γ Φd d fall cases r.1 r.2}
  | [], _, _ => pure ⟨(fall, []), .nil⟩
  | (test, body) :: cs, p, i => do
    let ⟨⟨Φs, _⟩, hs⟩ ← checkStmts Γ (Fl.join (clauseFlow Γ Φd d test) fall) body (p ++ [i, 1]) 0
    let ⟨_, hc⟩ ← checkCases Γ Φd d Φs cs p (i + 1)
    pure ⟨(_, _), .cons hs hc⟩
termination_by cases => 16 * sizeOf cases + 11
decreasing_by all_goals check_decreasing

def checkHandler (Γ : Ctx) (Φ : Flow) : (h : Option (Option Pattern × List Stmt)) → Path →
    CheckM {r : Fl × Jumps // HasHandler Γ Φ h r.1 r.2}
  | none, _ => pure ⟨(none, []), .none⟩
  | some (none, body), p => do
    let ⟨_, h⟩ ← checkScope Γ (some Φ) body (p ++ [1])
    pure ⟨(_, _), .noParam h⟩
  | some (some q, body), p => do
    let decls := q.names.map fun x => (x, (⟨.unknown, true⟩ : VarTy))
    let ⟨h1⟩ ← need (decls.map (·.1) = q.names) p "internal: catch names"
    let ⟨h2⟩ ← need (decls.all (fun d => d.2.mutable && d.2.ty == .unknown) = true) p "internal: catch types"
    let ⟨h3⟩ ← need (Γ.fresh (decls.map (·.1)) = true) p (shadowError Γ (decls.map (·.1)))
    let ⟨Φ₁, hb⟩ ← bindPattern (Γ.extend decls) (some (Φ.declare q.names)) q .unknown 0 (p ++ [0])
    let ⟨_, hs⟩ ← checkScope (Γ.extend decls) Φ₁ body (p ++ [1])
    pure ⟨(_, _), .param h1 h2 h3 hb hs⟩
termination_by h => 16 * sizeOf h + 11
decreasing_by all_goals check_decreasing

end

/-! ## Programs -/

/-- Why an import has no type (`Program.importTy`). -/
def importError (p : Program) (D : List (List (String × VarTy))) (pm : ProgramModule) (i : ImportEntry) : String :=
  match i.importName with
  | .namespaceObject => "namespace imports are unsupported in typed code"
  | .name n =>
    match pm.resolved.lookup i.moduleRequest with
    | none => s!"internal: the module request '{i.moduleRequest}' is not resolved"
    | some j =>
      match p.resolveExport j n with
      | some (.resolved (.binding k y)) =>
        match (D[k]?).bind (·.lookup y) with
        | some _ => s!"'{n}' is imported from a 'let' binding, which its module may assign; typed code imports 'const' bindings and functions"
        | none => s!"internal: '{n}' resolves to an undeclared binding"
      | some (.resolved (.namespaceObject _)) => s!"'{n}' is a namespace re-export, unsupported in typed code"
      | some .ambiguous => s!"the export '{n}' is ambiguous: several 'export *' declarations provide it"
      | some .null => s!"the module does not provide an export named '{n}'"
      | none => s!"internal: the export '{n}' cannot be resolved"

/-- The typed module `i` of a program whose modules declare `D`, declaring `decls`: the types of
its local exports. -/
def checkModule (p : Program) (D : List (List (String × VarTy))) (i : Nat) (pm : ProgramModule)
    (hpm : p.modules[i]? = some pm) (decls : List (String × VarTy)) (ann : Annotations) :
    Except ProgramError {sig // HasModule p D i decls sig} := do
  let m := pm.module
  let atRequest (r : String) (msg : String) : ProgramError := ⟨i, .request (m.requests.idxOf r), msg⟩
  let body {α : Type} (x : CheckM α) : Except ProgramError α :=
    (x.run ann).mapError fun e => ⟨i, .node e.path, e.message⟩
  let hr ← if h : m.requests.all (fun r => (pm.resolved.lookup r).any (· < p.modules.length)) = true then
      pure (PLift.up h)
    else throw ⟨i, .node [], "internal: a module request is not resolved"⟩
  have hreq : ∀ r ∈ m.requests, ∃ j, pm.resolved.lookup r = some j ∧ j < p.modules.length := by
    intro r hm
    have := List.all_eq_true.mp hr.down r hm
    cases hj : pm.resolved.lookup r with
    | none => rw [hj] at this; cases this
    | some j => rw [hj] at this; exact ⟨j, rfl, by simpa using this⟩
  let ⟨hci⟩ ← body (need (∀ ie ∈ m.imports, ie.moduleRequest ∈ m.requests) [] "internal: an import's request is missing")
  let ⟨hce⟩ ← body (need (∀ e ∈ m.indirectExports, e.moduleRequest ∈ m.requests) []
    "internal: a re-export's request is missing")
  let ⟨hcs⟩ ← body (need (∀ r ∈ m.starExports, r ∈ m.requests) [] "internal: a re-export's request is missing")
  match himps : m.imports.mapM (fun ie => (p.importTy D pm ie).map (ie.localName, ·)) with
  | none =>
    let ie := (m.imports.find? fun ie => (p.importTy D pm ie).isNone).getD default
    throw (atRequest ie.moduleRequest (importError p D pm ie))
  | some imps =>
  let ⟨hx⟩ ← if h : m.indirectExports.all (fun e => p.resolveExport i e.exportName matches some (.resolved _)) = true
    then pure (PLift.up h)
    else
      let e := (m.indirectExports.find? fun e => !(p.resolveExport i e.exportName matches some (.resolved _))).getD default
      throw (atRequest e.moduleRequest s!"the re-export of '{e.exportName}' does not resolve to a binding")
  let ⟨hw⟩ ← body (need (Stmt.listSuspends m.body = false) [] "top-level await")
  let ⟨h1⟩ ← body (need (decls.map (·.1) = (scopeNames m.body).map (·.1)) [] "internal: module names")
  let ⟨h2⟩ ← body (need ((decls.map (·.2.mutable)) = (scopeNames m.body).map (·.2)) [] "internal: module mutability")
  let ⟨h3⟩ ← body (need (moduleCtx.fresh ((imps ++ decls).map (·.1)) = true) []
    (shadowError moduleCtx ((imps ++ decls).map (·.1))))
  let ⟨h4⟩ ← body (need ((imps ++ decls).all (moduleCtx.wf ·.2.ty) = true) [] "a declared type mentions type parameters")
  let Γ : Ctx := { moduleCtx.extend (imps ++ decls) with closureWritten := (Stmt.summaries m.body).innerAssigned }
  let ⟨hf⟩ ← body (checkFunDecls Γ m.body [] 0)
  let ⟨⟨_, J⟩, hb⟩ ← body (checkStmts Γ
    (some ((Flow.declare {} ((lexicalNames m.body).map (·.1))).capture
      (Stmt.summaries (m.body.filter (· matches .funDecl ..))).inner)) m.body [] 0)
  let ⟨hJ⟩ ← body (need (J.isEmpty = true) [] "a jump out of the module body")
  let ⟨he⟩ ← body (need (m.exports.all (fun (_, l) => (decls.lookup l).isSome) = true) [] "an export of an undeclared name")
  let ⟨hn⟩ ← body (need (m.exports.map (·.1)).Nodup [] "an export name used twice")
  pure ⟨_, .mk hpm rfl hreq hci hce hcs himps hx hw h1 h2 h3 h4 rfl hf (List.isEmpty_iff.mp hJ ▸ hb) rfl he hn⟩

/-- The rank of each module of a program: one more than the highest rank of the modules it
requests, after as many rounds as there are modules, which is exact when the import graph is
acyclic. -/
def _root_.JS.Program.ranks (p : Program) : List Nat :=
  (List.range p.modules.length).foldl
    (fun r _ => p.modules.map fun pm => (pm.resolved.map fun (_, j) => r.getD j 0 + 1).foldl max 0)
    (p.modules.map fun _ => 0)

/-- The typed modules from the `i`-th on, which follow `rest`: the types of their local exports. -/
def checkModules (tp : TypedProgram) (D : List (List (String × VarTy))) :
    (i : Nat) → (rest : List TypedModule) → tp.modules.drop i = rest →
    Except ProgramError {sigs : List (List (String × Ty)) // ∀ k pm, tp.program.modules[i + k]? = some pm →
      ∃ decls sig, D[i + k]? = some decls ∧ sigs[k]? = some sig ∧ HasModule tp.program D (i + k) decls sig}
  | i, [], h => pure ⟨[], fun k pm hk => by
      have : tp.modules.length ≤ i := List.drop_eq_nil_iff.mp h
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      simp only [TypedProgram.program, List.length_map] at hlt
      omega⟩
  | i, tm :: rest, h => do
    have hi : tp.modules[i]? = some tm := by
      rw [← List.head?_drop, h]; rfl
    have hpm : tp.program.modules[i]? = some ⟨tm.file, tm.module, tm.resolved⟩ := by
      simp [TypedProgram.program, hi]
    match hD : D[i]? with
    | none => throw ⟨i, .node [], "internal: a module without declarations"⟩
    | some decls =>
    let ⟨sig, hm⟩ ← checkModule tp.program D i _ hpm decls tm.annotations
    let ⟨sigs, hs⟩ ← checkModules tp D (i + 1) rest (by rw [← List.drop_drop, h]; rfl)
    pure ⟨sig :: sigs, fun k pm hk => by
      cases k with
      | zero =>
        rw [Nat.add_zero, hpm] at hk
        cases hk
        exact ⟨decls, sig, by rw [Nat.add_zero]; exact hD, rfl, hm⟩
      | succ k =>
        obtain ⟨decls', sig', hd', hs', hm'⟩ := hs k pm (by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hk)
        refine ⟨decls', sig', ?_, hs', ?_⟩
        · rw [Nat.add_assoc, Nat.add_comm 1 k] at hd'; exact hd'
        · rw [Nat.add_assoc, Nat.add_comm 1 k] at hm'; exact hm'⟩

/-- Type checks a typed program: its modules' top-level declarations and the types of their local
exports. -/
def checkProgram (tp : TypedProgram) :
    Except ProgramError {r : List (List (String × VarTy)) × List (List (String × Ty)) // HasProgram tp.program r.1 r.2} := do
  let p := tp.program
  let hne ← if h : p.modules ≠ [] then pure (PLift.up h) else throw ⟨0, .node [], "internal: an empty program"⟩
  let D ← tp.modules.zipIdx.mapM fun (tm, i) =>
    ((scopeDecls tm.module.body []).run tm.annotations).mapError fun e => ⟨i, .node e.path, e.message⟩
  let rank := fun j => p.ranks.getD j 0
  let hacyc ← if h : p.modules.zipIdx.all (fun (pm, i) => pm.resolved.all fun (_, j) => rank j < rank i) = true
    then pure (PLift.up h)
    else
      let (pm, i) := (p.modules.zipIdx.find? fun (pm, i) => !pm.resolved.all fun (_, j) => rank j < rank i).getD default
      let r := ((pm.resolved.find? fun (_, j) => !(rank j < rank i)).map (·.1)).getD ""
      throw ⟨i, .request (pm.module.requests.idxOf r), "an import cycle; typed modules import acyclically"⟩
  let ⟨sigs, hs⟩ ← checkModules tp D 0 tp.modules rfl
  pure ⟨(D, sigs), ⟨hne.down, fun i pm h => by simpa using hs i pm (by simpa using h), ⟨rank, fun i pm h r j hm => by
    have hz : (pm, i) ∈ p.modules.zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
    have := List.all_eq_true.mp (List.all_eq_true.mp hacyc.down _ hz) (r, j) hm
    simpa using this⟩⟩⟩

/-- Type checks a typed program: its modules' top-level declarations and local export types. -/
def typecheck (tp : TypedProgram) :
    Except ProgramError (List (List (String × VarTy)) × List (List (String × Ty))) :=
  (checkProgram tp).map (·.1)

/-- The checker is sound: a program it accepts is typed as it reports. -/
theorem typecheck_sound {tp : TypedProgram} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (h : typecheck tp = .ok (D, sigs)) : HasProgram tp.program D sigs := by
  unfold typecheck at h
  cases hr : checkProgram tp with
  | error e => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    have : r.1 = (D, sigs) := by simpa [Except.map] using h
    have h2 := r.2
    rw [this] at h2
    exact h2

/-- The types of a typed program's entry exports, re-exports among them: each export name that
resolves to a binding, typed as its module declares it. -/
def TypedProgram.entryExports (tp : TypedProgram) (D : List (List (String × VarTy))) : List (String × Ty) :=
  let p := tp.program
  let names := ((exportedNamesFrom p.records (p.records.size + 1) 0 []).map (·.1)).getD []
  names.filterMap fun n =>
    match p.resolveExport 0 n with
    | some (.resolved (.binding k y)) => ((D[k]?).bind (·.lookup y)).map fun vt => (n, vt.ty)
    | _ => none

end JS.Types
