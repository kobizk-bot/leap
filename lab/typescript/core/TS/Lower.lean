import TS.Syntax
import JS.Syntax

/-!
# Lowering to JavaScript

Lowering takes the syntax of an imported function (`Cm`) to the JavaScript a person would write.
It runs in three stages:

1. `lowerFn` translates node by node into `St`, a small imperative language over numbered
   variables whose statements are JavaScript statements. Values are flattened by type: a pair is
   the values of its components, an `Option` and a `ForInStep` a flag followed by the payload.
   A computation writes its result to a destination: `return`, an assignment, or the state of the
   enclosing loop followed by `if (done) break`.
2. Clean-up passes (`passes`), each a rewrite of the statement lists of a block, run to a fixed
   point. Variables are numbered and declared once, so passes never capture or shadow.
3. `emit` names the variables from the hints and builds `JS.Syntax`. Names are the hinted ones
   where they are identifiers, not reserved and not yet taken, so every choice of hints gives
   correct JavaScript.

Expressions of `St` are pure and total in JavaScript: passes may drop, move and duplicate them.
-/

namespace TS.Lower

/-- Expressions over numbered variables. -/
inductive Ex where
  | var (v : Nat)
  | int (n : Int)
  | bool (b : Bool)
  | undef
  | bin (op : JS.BinaryOp) (a b : Ex)
  /-- `Math.floor(a / n)` for a positive `n`, which is Lean's `a / n` on safe integers. -/
  | floorDiv (a : Ex) (n : Nat)
  | length (a : Ex)
  | index (a i : Ex)
  deriving BEq, Repr, Inhabited

/-- Statements over numbered variables. A variable is declared once; `loop` is `while`. -/
inductive St where
  | decl (v : Nat) (init : Option Ex)
  | assign (v : Nat) (e : Ex)
  | ite (c : Ex) (t f : List St)
  | loop (c : Ex) (body : List St)
  | brk
  | ret (e : Ex)
  deriving BEq, Repr, Inhabited

namespace Ex

def vars : Ex → List Nat
  | .var v => [v]
  | .bin _ a b | .index a b => a.vars ++ b.vars
  | .floorDiv a _ | .length a => a.vars
  | _ => []

/-- `a` with `e` for the variable `x`. -/
def subst (a : Ex) (x : Nat) (e : Ex) : Ex :=
  match a with
  | .var v => if v == x then e else .var v
  | .bin op a b => .bin op (a.subst x e) (b.subst x e)
  | .floorDiv a n => .floorDiv (a.subst x e) n
  | .length a => .length (a.subst x e)
  | .index a i => .index (a.subst x e) (i.subst x e)
  | a => a

def reads (x : Nat) (e : Ex) : Nat := (e.vars.filter (· == x)).length

/-- Variables and literals, which copy propagation substitutes at every use. -/
def trivial : Ex → Bool
  | .var _ | .int _ | .bool _ | .undef => true
  | _ => false

end Ex

namespace St

mutual
/-- The expressions of a statement, at any depth. -/
def exprs : St → List Ex
  | .decl _ i => i.toList
  | .assign _ e | .ret e => [e]
  | .ite c t f => c :: exprsL t ++ exprsL f
  | .loop c b => c :: exprsL b
  | .brk => []
def exprsL : List St → List Ex
  | [] => []
  | s :: ss => s.exprs ++ exprsL ss
end

mutual
/-- The expressions of a statement inside loops, conditions included. -/
def loopExprs : St → List Ex
  | .ite _ t f => loopExprsL t ++ loopExprsL f
  | .loop c b => c :: exprsL b
  | _ => []
def loopExprsL : List St → List Ex
  | [] => []
  | s :: ss => s.loopExprs ++ loopExprsL ss
end

mutual
/-- The variables a statement assigns, at any depth. -/
def assigned : St → List Nat
  | .assign v _ => [v]
  | .ite _ t f => assignedL t ++ assignedL f
  | .loop _ b => assignedL b
  | _ => []
def assignedL : List St → List Nat
  | [] => []
  | s :: ss => s.assigned ++ assignedL ss
end

mutual
/-- The variables a statement declares, in order. -/
def declared : St → List Nat
  | .decl v _ => [v]
  | .ite _ t f => declaredL t ++ declaredL f
  | .loop _ b => declaredL b
  | _ => []
def declaredL : List St → List Nat
  | [] => []
  | s :: ss => s.declared ++ declaredL ss
end

def readsL (x : Nat) (ss : List St) : Nat := (exprsL ss).foldl (· + ·.reads x) 0

def mentions (x : Nat) (s : St) : Bool :=
  s.exprs.any (·.vars.contains x) || s.assigned.contains x

mutual
/-- Applies `f` to every block inside a statement, innermost first. -/
def mapBlocks (f : List St → List St) : St → St
  | .ite c t e => .ite c (f (mapBlocksL f t)) (f (mapBlocksL f e))
  | .loop c b => .loop c (f (mapBlocksL f b))
  | s => s
def mapBlocksL (f : List St → List St) : List St → List St
  | [] => []
  | s :: ss => s.mapBlocks f :: mapBlocksL f ss
end

mutual
/-- Substitutes `e` for `x` in a statement up to the first assignment of a variable of `e`;
`true` when it stopped there. -/
def substUntil (x : Nat) (e : Ex) : St → St × Bool
  | .decl v i => (.decl v (i.map (·.subst x e)), false)
  | .assign v r => (.assign v (r.subst x e), e.vars.contains v)
  | .ite c t f =>
    let (t', s₁) := substUntilL x e t
    let (f', s₂) := substUntilL x e f
    (.ite (c.subst x e) t' f', s₁ || s₂)
  | .loop c b =>
    if (assignedL b).any e.vars.contains then (.loop c b, true)
    else (.loop (c.subst x e) (substUntilL x e b).1, false)
  | .brk => (.brk, false)
  | .ret r => (.ret (r.subst x e), false)
def substUntilL (x : Nat) (e : Ex) : List St → List St × Bool
  | [] => ([], false)
  | s :: ss =>
    let (s', stop) := s.substUntil x e
    if stop then (s' :: ss, true)
    else let (ss', stop') := substUntilL x e ss; (s' :: ss', stop')
end

mutual
def dropAssigns (x : Nat) : St → List St
  | .assign v e => if v == x then [] else [.assign v e]
  | .ite c t f => [.ite c (dropAssignsL x t) (dropAssignsL x f)]
  | .loop c b => [.loop c (dropAssignsL x b)]
  | s => [s]
def dropAssignsL (x : Nat) : List St → List St
  | [] => []
  | s :: ss => s.dropAssigns x ++ dropAssignsL x ss
end

end St

/-! ## Translation -/

/-- The number of JavaScript values that represent a value of a type. -/
def width : Ty → Nat
  | .unit => 0
  | .prod a b => width a + width b
  | .option t | .step t => 1 + width t
  | _ => 1

def _root_.TS.Member.idx : Member a l → Nat
  | .here => 0
  | .there m => m.idx + 1

/-- The JavaScript values of a value; `ρ` holds those of the variables in context. -/
def lowerTm (ρ : List (List Ex)) : Tm Γ t → Except String (List Ex)
  | .var x => match ρ[x.idx]? with
    | some es => pure es
    | none => throw "unbound variable"
  | .int n => pure [.int n]
  | .add a b => do
    let [a] ← lowerTm ρ a | throw "add"
    let [b] ← lowerTm ρ b | throw "add"
    pure [.bin .add a b]
  | .sub a b => do
    let [a] ← lowerTm ρ a | throw "sub"
    let [b] ← lowerTm ρ b | throw "sub"
    pure [.bin .sub a b]
  | .div a (.int n) => do
    let [a] ← lowerTm ρ a | throw "div"
    if n > 0 then pure [.floorDiv a n.toNat] else throw "division by a non-positive literal"
  | .div _ _ => throw "division by a non-literal"
  | .length a => do
    let [a] ← lowerTm ρ a | throw "length"
    pure [.length a]
  | .pair a b => return (← lowerTm ρ a) ++ (← lowerTm ρ b)
  | .fst (a := a) p => return (← lowerTm ρ p).take (width a)
  | .snd (a := a) p => return (← lowerTm ρ p).drop (width a)
  | .none (t := t) => pure (.bool false :: List.replicate (width t) .undef)
  | .some a => return .bool true :: (← lowerTm ρ a)
  | .yield a => return .bool false :: (← lowerTm ρ a)
  | .done a => return .bool true :: (← lowerTm ρ a)

def lowerCond (ρ : List (List Ex)) : Cond Γ → Except String Ex
  | .le a b => op .le a b
  | .lt a b => op .lt a b
  | .eq a b => op .strictEq a b
where
  op (o : JS.BinaryOp) (a b : Tm Γ .int) : Except String Ex := do
    let [a] ← lowerTm ρ a | throw "cond"
    let [b] ← lowerTm ρ b | throw "cond"
    pure (.bin o a b)

/-- Where a computation puts its result: `return`, assignments to variables, or the state
variables of the enclosing loop, followed by `if (done) break`. -/
inductive Dest where
  | ret
  | assign (vs : List Nat)
  | step (vs : List Nat)

abbrev LM := StateT Nat (Except String)

def fresh (n : Nat) : LM (List Nat) := modifyGet fun k => (List.range' k n, k + n)

def decls (xs : List Nat) (es : List Ex) : List St :=
  List.zipWith (fun x e => .decl x (some e)) xs es

/-- Assigns `es` to `vs` as one parallel assignment. -/
def assignAll (vs : List Nat) (es : List Ex) : LM (List St) := do
  if es.any (·.vars.any vs.contains) then
    let ts ← fresh es.length
    return decls ts es ++ List.zipWith (fun v t => .assign v (.var t)) vs ts
  else return List.zipWith .assign vs es

def emit : Dest → List Ex → LM (List St)
  | .ret, [e] => pure [.ret e]
  | .ret, _ => throw "a result that is not one JavaScript value"
  | .assign vs, es => assignAll vs es
  | .step vs, done :: es => return (← assignAll vs es) ++ [.ite done [.brk] []]
  | .step _, [] => throw "a loop step without a flag"

def lowerCm (ρ : List (List Ex)) (d : Dest) : Cm Δ Γ t → LM (List St)
  | .pure a => do emit d (← lowerTm ρ a)
  | .bind (a := a) c k => do
    let xs ← fresh (width a)
    let s₁ ← lowerCm ρ (.assign xs) c
    let s₂ ← lowerCm (xs.map .var :: ρ) d k
    return xs.map (.decl · none) ++ s₁ ++ s₂
  | .lett a k => do
    let es ← lowerTm ρ a
    let xs ← fresh es.length
    return decls xs es ++ (← lowerCm (xs.map .var :: ρ) d k)
  | .ite c a b => return [.ite (← lowerCond ρ c) (← lowerCm ρ d a) (← lowerCm ρ d b)]
  | .chk a => do emit d (← lowerTm ρ a)
  | .read (t := t) a i => do
    let [a] ← lowerTm ρ a | throw "read"
    let [i] ← lowerTm ρ i | throw "read"
    if width t != 1 then throw "an array of values that are not one JavaScript value"
    emit d [.index a i]
  | .loop init body => do
    let es ← lowerTm ρ init
    let ss ← fresh es.length
    let b ← lowerCm (ss.map .var :: ρ) (.step ss) body
    return decls ss es ++ [.loop (.bool true) b] ++ (← emit d (ss.map .var))
  | .optCase o onSome onNone => do
    let flag :: payload ← lowerTm ρ o | throw "optCase"
    let xs ← fresh payload.length
    let s₁ ← lowerCm (xs.map .var :: ρ) d onSome
    let s₂ ← lowerCm ρ d onNone
    return [.ite flag (decls xs payload ++ s₁) s₂]
  | .write .. | .push .. => throw "array updates are not supported"
  | .call .. => throw "calls are not supported"

/-- A function: its parameters in JavaScript order and its body. -/
structure Fn where
  params : List Nat
  body : List St
  deriving BEq, Repr

/-- The node-by-node translation of a function whose parameters are `Γ`, last first. -/
def lowerFn (Γ : List Ty) (c : Cm Δ Γ t) : Except String Fn := do
  unless Γ.all (width · == 1) do throw "a parameter that is not one JavaScript value"
  let go : LM Fn := do
    let ps ← fresh Γ.length
    let body ← lowerCm (ps.map fun p => [.var p]) .ret c
    return { params := ps.reverse, body }
  go.run' 0

/-! ## Clean-up passes

Each pass rewrites one block, given its statements; `onBlocks` applies it to every block. -/

/-- `if (true) A else B` is `A`, `if (false) A else B` is `B`, `if (c) {} else {}` is nothing.
The branch's declarations move to the enclosing block; names are unique. -/
def constFold : List St → List St
  | [] => []
  | .ite (.bool true) t _ :: ss => t ++ constFold ss
  | .ite (.bool false) _ f :: ss => f ++ constFold ss
  | .ite _ [] [] :: ss => constFold ss
  | s :: ss => s :: constFold ss

/-- `x = x` is nothing. -/
def selfAssign : List St → List St :=
  List.filter fun | .assign v (.var w) => v != w | _ => true

/-- `let x; …; x = e` is `…; let x = e` when `…` does not mention `x` and nothing later
assigns `x`. One declaration per block per run. -/
def fuseDecl : List St → List St
  | [] => []
  | .decl x none :: ss => match into x ss with
    | some ss' => ss'
    | none => .decl x none :: fuseDecl ss
  | s :: ss => s :: fuseDecl ss
where
  into (x : Nat) : List St → Option (List St)
    | [] => none
    | s :: ss =>
      if s.mentions x then match s with
        | .assign y e =>
          if y == x && !e.vars.contains x && !(St.assignedL ss).contains x then
            some (.decl x (some e) :: ss)
          else none
        | _ => none
      else (s :: ·) <$> into x ss

/-- `const x = e` with `x` never assigned: substitutes `e` for `x` and drops the declaration, when
`e` is a variable or a literal, or `x` is read once and not inside a loop; and the substitution
reaches every read, as no variable of `e` is assigned before it. One declaration per block per
run. -/
def copyProp : List St → List St
  | [] => []
  | .decl x (some e) :: ss =>
    let ok := !(St.assignedL ss).contains x && !e.vars.contains x &&
      (e.trivial || (St.readsL x ss == 1 && St.readsL x (St.loopExprsL ss |>.map .ret) == 0))
    let (ss', _) := St.substUntilL x e ss
    if ok && St.readsL x ss' == 0 then ss'
    else .decl x (some e) :: copyProp ss
  | s :: ss => s :: copyProp ss

/-- Drops statements after `break` and `return`, and variables never read with their
assignments. One variable per block per run. -/
def deadCode : List St → List St
  | [] => []
  | .brk :: _ => [.brk]
  | .ret e :: _ => [.ret e]
  | .decl x i :: ss => if St.readsL x ss == 0 then St.dropAssignsL x ss else .decl x i :: deadCode ss
  | s :: ss => s :: deadCode ss

/-- `x = e; return r` is `return r[e/x]`: locals are not observable after `return`. -/
def returnForward : List St → List St
  | [] => []
  | .assign x e :: .ret r :: _ => [.ret (r.subst x e)]
  | s :: ss => s :: returnForward ss

mutual
/-- Replaces each `break` of the loop body with `A` where the flag `f` is known `true` there;
`k` is what is known of `f`. Fails at a `break` where `f` is unknown. -/
def threadSt (f : Nat) (A : List St) (k : Option Bool) : St → Option (List St × Option Bool)
  | .assign v e =>
    some ([.assign v e], if v == f then (match e with | .bool b => some b | _ => none) else k)
  | .ite c t e => do
    let (t', k₁) ← threadL f A k t
    let (e', k₂) ← threadL f A k e
    some ([.ite c t' e'], if k₁ == k₂ then k₁ else none)
  | .loop c b => some ([.loop c b], if (St.assignedL b).contains f then none else k)
  | .brk => match k with
    | some true => some (A, k)
    | some false => some ([.brk], k)
    | none => none
  | s => some ([s], k)
def threadL (f : Nat) (A : List St) (k : Option Bool) : List St → Option (List St × Option Bool)
  | [] => some ([], k)
  | s :: ss => do
    let (s', k') ← threadSt f A k s
    let (ss', k'') ← threadL f A k' ss
    some (s' ++ ss', k'')
end

/-- `while (true) {…}; if (f) A else B` with `A` ending in `return`, where `f` is known at each
`break`: the `break`s where `f` is `true` become `A`, and the test after the loop becomes `B`. -/
def earlyReturn : List St → List St
  | [] => []
  | .loop (.bool true) b :: .ite (.var f) A B :: ss =>
    match A.getLast?, threadL f A none b with
    | some (.ret _), some (b', _) => .loop (.bool true) b' :: B ++ ss
    | _, _ => .loop (.bool true) b :: earlyReturn (.ite (.var f) A B :: ss)
  | s :: ss => s :: earlyReturn ss

/-- `while (true) { if (c) {…} else break }` is `while (c) {…}`. -/
def loopCond : List St → List St
  | [] => []
  | .loop (.bool true) [.ite c t [.brk]] :: ss => .loop c t :: loopCond ss
  | s :: ss => s :: loopCond ss

/-- `if (c) {… return} else {B}` is `if (c) {… return}; B`. -/
def flattenElse : List St → List St
  | [] => []
  | .ite c t f :: ss =>
    if (t.getLast? matches some (.ret _) | some .brk) && !f.isEmpty then .ite c t [] :: f ++ flattenElse ss
    else .ite c t f :: flattenElse ss
  | s :: ss => s :: flattenElse ss

def onBlocks (p : List St → List St) (ss : List St) : List St := p (St.mapBlocksL p ss)

/-- The clean-up passes, in the order of a run. -/
def passes : List (String × (List St → List St)) :=
  [("constFold", constFold), ("selfAssign", selfAssign), ("fuseDecl", fuseDecl),
   ("copyProp", copyProp), ("deadCode", deadCode), ("returnForward", returnForward),
   ("earlyReturn", earlyReturn), ("loopCond", loopCond), ("flattenElse", flattenElse)]

/-- Runs the passes named `use` to a fixed point. -/
def cleanUp (use : List String) (f : Fn) : Fn :=
  let run (ss : List St) := passes.foldl (fun ss (n, p) => if use.contains n then onBlocks p ss else ss) ss
  let rec go : Nat → List St → List St
    | 0, ss => ss
    | n + 1, ss => let ss' := run ss; if ss' == ss then ss else go n ss'
  { f with body := go 100 f.body }

/-! ## Emission -/

/-- Names for a function: its export name, and for its parameters and then its local variables
in order of declaration, the names to use where they are free. -/
structure Hints where
  name : String
  vars : List String

def reserved : List String :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
   "else", "enum", "export", "extends", "false", "finally", "for", "function", "if", "import", "in",
   "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try",
   "typeof", "var", "void", "while", "with", "yield", "let", "static", "implements", "interface",
   "package", "private", "protected", "public", "await", "arguments", "eval", "undefined", "NaN",
   "Infinity", "Math"]

def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_' || c == '$') && cs.all (fun c => c.isAlphanum || c == '_' || c == '$')
  | [] => false

/-- Names for the variables `vs`: the hint where it is an identifier, not reserved and not taken,
otherwise the first of `v1`, `v2`, … that is free. -/
def names (h : Hints) (vs : List Nat) : List (Nat × String) :=
  (vs.zipIdx.foldl (fun (taken, acc) (v, i) =>
    let hint := h.vars[i]?.getD ""
    let n := if isIdent hint && !reserved.contains hint && !taken.contains hint then hint
      else pick taken 1 (taken.length + 1)
    (n :: taken, (v, n) :: acc)) ([h.name], [])).2.reverse
where
  pick (taken : List String) (k : Nat) : Nat → String
    | 0 => s!"v{k}"
    | fuel + 1 => if taken.contains s!"v{k}" then pick taken (k + 1) fuel else s!"v{k}"

def Ex.toJS (nm : Nat → String) : Ex → JS.Expr
  | .var v => .ident (nm v)
  | .int n => if n < 0 then .unary .neg (.num (JS.Number.ofInt (-n))) else .num (JS.Number.ofInt n)
  | .bool b => .bool b
  | .undef => .undefined
  | .bin op a b => .binary op (a.toJS nm) (b.toJS nm)
  | .floorDiv a n =>
    .call (.member (.ident "Math") "floor") [.expr (.binary .div (a.toJS nm) (.num (JS.Number.ofNat n)))]
  | .length a => .member (a.toJS nm) "length"
  | .index a i => .index (a.toJS nm) (i.toJS nm)

mutual
/-- A statement; `isLet` tells the variables declared with `let`. -/
def St.toJS (nm : Nat → String) (isLet : Nat → Bool) : St → JS.Stmt
  | .decl v i => .decl (if isLet v || i.isNone then .let else .const) [(.ident (nm v), i.map (·.toJS nm))]
  | .assign v e => .expr (.assign none (.ident (nm v)) (e.toJS nm))
  | .ite c t f => .if (c.toJS nm) (St.blockToJS nm isLet t)
      (if f.isEmpty then none else some (St.blockToJS nm isLet f))
  | .loop c b => .while (c.toJS nm) (St.blockToJS nm isLet b)
  | .brk => .break none
  | .ret e => .return (some (e.toJS nm))
/-- A block; one statement other than a declaration stands without braces. -/
def St.blockToJS (nm : Nat → String) (isLet : Nat → Bool) : List St → JS.Stmt
  | [.decl v i] => .block [St.toJS nm isLet (.decl v i)]
  | [s] => St.toJS nm isLet s
  | ss => .block (St.listToJS nm isLet ss)
def St.listToJS (nm : Nat → String) (isLet : Nat → Bool) : List St → List JS.Stmt
  | [] => []
  | s :: ss => St.toJS nm isLet s :: St.listToJS nm isLet ss
end

/-- The function as an exported `const` holding an arrow function. Variables assigned after their
declaration, or declared without a value, are `let`, the others `const`. -/
def Fn.toJS (h : Hints) (f : Fn) : JS.Module :=
  let ns := names h (f.params ++ St.declaredL f.body)
  let nm v := (ns.lookup v).getD "_"
  let assigned := St.assignedL f.body
  let body := St.listToJS nm assigned.contains f.body
  let fn := JS.Function.mk none (f.params.map (.ident ∘ nm)) none body .arrow
  { body := [.decl .const [(.ident h.name, some (.function fn))]], requests := [], imports := [],
    exports := [(h.name, h.name)], indirectExports := [], starExports := [] }

/-- Lowering with the passes named `use`. -/
def lower (h : Hints) (use : List String) (Γ : List Ty) (c : Cm Δ Γ t) : Except String JS.Module :=
  return (cleanUp use (← lowerFn Γ c)).toJS h

end TS.Lower
