import Lean
open Lean

/-! Nested blocks whose constructor types contain the block's own constructors or recursors, an ill-typed parameter, or an identity function inside a phantom nested parameter. Each case is submitted to Lean's kernel, and the dependencies and block are written as lean4export NDJSON (format 3.1.0) for leap-kernel. -/

inductive Phantom (α : Type) : Type
inductive U : Type
  | star
inductive C (α : Type) (f : α → α) : Type
  | nil

structure Out where
  lines : Array String := #[]
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Expr Nat := {}

abbrev W := StateM Out
def emit (s : String) : W Unit := modify fun o => { o with lines := o.lines.push s }
def q (s : String) : String := Json.compress (Json.str s)

partial def nm (n : Name) : W Nat := do
  if n.isAnonymous then return 0
  if let some i := (← get).names[n]? then return i
  let line ← match n with
    | .str p s => do let p ← nm p; pure s!"\"str\":\{\"pre\":{p},\"str\":{q s}}"
    | .num p k => do let p ← nm p; pure s!"\"num\":\{\"pre\":{p},\"i\":{k}}"
    | .anonymous => unreachable!
  let i := (← get).names.size + 1
  modify fun o => { o with names := o.names.insert n i }
  emit s!"\{\"in\":{i},{line}}"
  return i

partial def lv (l : Level) : W Nat := do
  if l == .zero then return 0
  if let some i := (← get).levels[l]? then return i
  let line ← match l with
    | .succ a => do pure s!"\"succ\":{← lv a}"
    | .max a b => do pure s!"\"max\":[{← lv a},{← lv b}]"
    | .imax a b => do pure s!"\"imax\":[{← lv a},{← lv b}]"
    | .param n => do pure s!"\"param\":{← nm n}"
    | _ => unreachable!
  let i := (← get).levels.size + 1
  modify fun o => { o with levels := o.levels.insert l i }
  emit s!"\{\"il\":{i},{line}}"
  return i

def bi : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

partial def ex (e : Expr) : W Nat := do
  if let some i := (← get).exprs[e]? then return i
  let line ← match e with
    | .bvar k => pure s!"\"bvar\":{k}"
    | .sort l => do pure s!"\"sort\":{← lv l}"
    | .const n us => do
      let n ← nm n; let us ← us.mapM lv
      pure s!"\"const\":\{\"name\":{n},\"us\":{us}}"
    | .app f a => do pure s!"\"app\":\{\"fn\":{← ex f},\"arg\":{← ex a}}"
    | .lam n t b i => do
      pure s!"\"lam\":\{\"name\":{← nm n},\"type\":{← ex t},\"body\":{← ex b},\"binderInfo\":\"{bi i}\"}"
    | .forallE n t b i => do
      pure s!"\"forallE\":\{\"name\":{← nm n},\"type\":{← ex t},\"body\":{← ex b},\"binderInfo\":\"{bi i}\"}"
    | _ => unreachable!
  let i := (← get).exprs.size
  modify fun o => { o with exprs := o.exprs.insert e i }
  emit s!"\{\"ie\":{i},{line}}"
  return i

def ids (ns : List Name) : W String := do return toString (← ns.mapM nm)

/-- An inductive block record with no recursor records. -/
def block (lps : List Name) (np : Nat) (types : List (Name × Expr × List (Name × Expr × Nat)))
    (nested : Nat) (isRec : Bool) : W Unit := do
  let all ← ids (types.map (·.1))
  let lpsS ← ids lps
  let mut ts := #[]
  let mut cs := #[]
  for (n, ty, ctors) in types do
    let tyI ← ex ty
    ts := ts.push s!"\{\"name\":{← nm n},\"levelParams\":{lpsS},\"type\":{tyI},\"numParams\":{np},\"numIndices\":0,\"all\":{all},\"ctors\":{← ids (ctors.map (·.1))},\"numNested\":{nested},\"isRec\":{isRec},\"isUnsafe\":false,\"isReflexive\":false}"
    let mut idx := 0
    for (c, cty, nf) in ctors do
      let ctyI ← ex cty
      cs := cs.push s!"\{\"name\":{← nm c},\"levelParams\":{lpsS},\"type\":{ctyI},\"induct\":{← nm n},\"cidx\":{idx},\"numParams\":{np},\"numFields\":{nf},\"isUnsafe\":false}"
      idx := idx + 1
  emit s!"\{\"inductive\":\{\"types\":[{",".intercalate ts.toList}],\"ctors\":[{",".intercalate cs.toList}],\"recs\":[]}}"

def ty1 := mkSort Level.one
def tT := mkConst `T
def phantom (a : Expr) := mkApp (mkConst ``Phantom) a
def tmk (a : Expr) := mkApp (mkConst `T.mk) a

/-- `T.rec.{1}`'s type with its nested argument replaced by `T` (definitionally equal to it). -/
def recType1 : Expr :=
  .forallE `m1 (.forallE `t tT (mkSort Level.one) .default)
   (.forallE `m2 (.forallE `a (phantom tT) (mkSort Level.one) .default)
    (.forallE `mk (.forallE `a (phantom tT) (.forallE `ih (mkApp (.bvar 1) (.bvar 0)) (mkApp (.bvar 3) (tmk (.bvar 1))) .default) .default)
     (.forallE `t tT (mkApp (.bvar 3) (.bvar 0)) .default) .default) .implicit) .implicit

/-- `(a : Phantom tT) → T.rec.{2} (fun _ => Type) (fun _ => Type) (fun _ _ => res) (T.mk a)`. -/
def iotaType (res : Expr) : Expr :=
  .forallE `a (phantom tT)
    (mkAppN (mkConst `T.rec [mkLevelSucc Level.one])
      #[.lam `t tT ty1 .default, .lam `a (phantom tT) ty1 .default,
        .lam `a (phantom tT) (.lam `ih ty1 res .default) .default, tmk (.bvar 0)]) .default

def erase (domain value : Expr) : Expr := mkApp (.lam `x domain tT .default) value

def cases : List (String × Expr) := [
  -- the brief's case: an ill-typed parameter `T T`
  ("nested-phantom-illtyped-parameter", mkApp tT tT),
  -- `T.rec` itself, typed through `T.rec`'s declared type
  ("nested-phantom-mentions-recursor", erase recType1 (mkConst `T.rec [Level.one])),
  -- a parameter whose typing needs `T.rec`'s computation rule
  ("nested-phantom-recursor-iota", erase (iotaType (mkConst ``U)) (.lam `a (phantom tT) (mkConst ``U.star) .default)),
  -- the same with a rule result that does not fit
  ("nested-phantom-recursor-iota-mismatch", erase (iotaType (phantom (mkConst ``U))) (.lam `a (phantom tT) (mkConst ``U.star) .default))
]

def prelude : W Unit := do
  block [] 1 [(``Phantom, .forallE `α ty1 ty1 .default, [])] 0 false
  block [] 0 [(``U, ty1, [(``U.star, mkConst ``U, 0)])] 0 false

def caseFile (arg : Expr) : String :=
  let ctorTy := Expr.forallE `a (phantom arg) tT .default
  let w : W Unit := do prelude; block [] 0 [(`T, ty1, [(`T.mk, ctorTy, 1)])] 1 true
  let (_, o) := w.run {}
  "\n".intercalate (#["{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"] ++ o.lines).toList ++ "\n"

/-- `T` has a nested field `C T f`, whose second parameter is phantom. -/
def constructorCase (f : Expr) : InductiveType :=
  { name := `T, type := ty1, ctors := [
    { name := `T.z, type := tT },
    { name := `T.s, type := .forallE `t tT tT .default },
    { name := `T.mk, type := .forallE `a (mkAppN (mkConst ``C) #[tT, f]) tT .default }] }

def arrowBinder : Name :=
  .num (.str (.str (.str (.str .anonymous "a") "_@") "_internal") "_hyg") 0

def cType : Expr :=
  .forallE `α ty1 (.forallE `f (.forallE arrowBinder (.bvar 0) (.bvar 1) .default) ty1 .default) .default

def cNilType : Expr :=
  .forallE `α ty1 (.forallE `f (.forallE arrowBinder (.bvar 0) (.bvar 1) .default)
    (mkAppN (mkConst ``C) #[.bvar 1, .bvar 0]) .implicit) .implicit

def main : IO Unit := do
  for (name, arg) in cases do
    IO.FS.writeFile s!"{name}.ndjson" (caseFile arg)
  for (name, f) in [
      ("nested-phantom-mentions-constructor", mkConst `T.s),
      ("nested-phantom-identity", Expr.lam `t tT (.bvar 0) .default)] do
    let t := constructorCase f
    let w : W Unit := do
      block [] 2 [(``C, cType, [(``C.nil, cNilType, 0)])] 0 false
      block [] 0 [(t.name, t.type, t.ctors.map fun c => (c.name, c.type, if c.name == `T.z then 0 else 1))] 1 true
    let (_, o) := w.run {}
    IO.FS.writeFile s!"{name}.ndjson"
      ("\n".intercalate (#["{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"] ++ o.lines).toList ++ "\n")
