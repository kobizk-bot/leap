module

public import LeapRefinement.Export.Json

/-!
# The trusted export format

The `decode` specification for the trusted export format: the NDJSON export format of
lean4export, written against its format document for version 3.1.0 (`format_ndjson.md` and the writer
`Export.lean` of `leanprover/lean4export@5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe`).

**Lines.** The bytes are valid UTF-8 and are split at line feeds; the last line may or may not end with one. Every
line is one JSON value (`Export/Json.lean`); there are no empty lines, and a byte-order mark is not whitespace.

**Header.** The first line is an object with the single member `meta`, an object with a member `format`, an
object with a member `version`, a string `3.1.` followed by one or more decimal digits. Other members of `meta`
and `format` are unconstrained.

**Records.** Every later line is one record of the format document, an object with exactly the members the
document lists for it: a name (`in`), a level (`il`), an expression (`ie`), or an axiom, definition, theorem,
opaque, quotient or inductive group. An integer member is a JSON number with no sign, fraction or exponent;
`natVal` is a string of one or more decimal digits. Each name, level and expression index is defined at most once,
and a record refers only to indices defined on earlier lines, or to name `0` (the anonymous name) or level `0`
(zero). Indices need not be dense or in order. A binder or `let` name must be a defined name. An `mdata`
expression denotes its `expr`, and its `data` is any value.

**Deliberately narrower than the kernel's reader.** Files outside these are outside the premise: every member the
document lists must be present and of its documented type, whether or not it is kept (so an axiom needs
`isUnsafe`, a binder its `binderInfo` string, a `let` its `nondep` boolean, a constructor its `cidx`, a recursor
its counts, `k` and rules); no record has members beyond those listed; the header object has `meta` as its only
member; every index a record mentions is defined on an earlier line, kept or not (the reader does not read the
`all` of a theorem, an opaque or a safe definition, nor an unsafe group's recursor `all` and rules); the file has
a header line (the reader accepts an empty file); and an inductive group's rows agree on `isUnsafe` and it has a
type. A safe group's constructor lists and constructor records are matched by the names they denote, not by
index.

**Left to the reader.** The limits of the reading target: an array or object nested 128 deep or more, a line of
`2^32 - 1` bytes or more, and a value above `2^32 - 1` in `bvar`, `proj.idx`, `hints.regular` or a count member,
which the reader refuses and the grammar accepts. A level parameter list with a repeated name, which the reader
refuses. A name or level record that defines index `0` is rejected here as the reader rejects it (its tables
start with index `0`). Two declarations of one name, a `bvar` with no binder above it, and any other
condition the kernel checks while installing are accepted by the grammar; a returning run has them settled by the
reader, and the comparison with the source covers the rest.

**What `decode` returns.** The declarations in file order, with names, levels and expressions as trees, carrying
exactly what the trusted reader installs (`ExportDecl`). Index numbering and sharing, binder names, binder
information, `nondep`, `mdata`, a definition's `all`, the `all` of theorems and opaques, and the quotient type
are not part of it; nor is any member of a safe inductive group that the reader recomputes and compares. A safe
group may omit recursors; the result lists the recursors present.

This file is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Export

/-! ### Trees -/

inductive EName where
  | anonymous
  | str (pre : EName) (s : String)
  | num (pre : EName) (i : Nat)
  deriving DecidableEq

inductive ELevel where
  | zero
  | succ (l : ELevel)
  | max (a b : ELevel)
  | imax (a b : ELevel)
  | param (n : EName)
  deriving DecidableEq

inductive EExpr where
  | bvar (i : Nat)
  | sort (l : ELevel)
  | const (n : EName) (us : List ELevel)
  | app (f a : EExpr)
  | lam (type body : EExpr)
  | forallE (type body : EExpr)
  | letE (type value body : EExpr)
  | proj (typeName : EName) (idx : Nat) (struct : EExpr)
  | natLit (n : Nat)
  | strLit (s : String)
  deriving DecidableEq

/-! ### What the trusted reader installs -/

inductive EHints where
  | opaque
  | abbrev
  | regular (height : Nat)
  deriving DecidableEq

inductive ESafety where
  | safe
  | «unsafe»
  | «partial»
  deriving DecidableEq

inductive EQuotKind where
  | type
  | ctor
  | lift
  | ind
  deriving DecidableEq

/-- A declaration's name, universe parameters and type. -/
structure ESig where
  name : EName
  levelParams : List EName
  type : EExpr
  deriving DecidableEq

structure SafeType where
  sig : ESig
  numParams : Nat
  ctors : List EName
  deriving DecidableEq

structure UnsafeType where
  sig : ESig
  numParams : Nat
  numIndices : Nat
  all : List EName
  ctors : List EName
  numNested : Nat
  isRec : Bool
  isReflexive : Bool
  deriving DecidableEq

structure UnsafeCtor where
  sig : ESig
  induct : EName
  numParams : Nat
  numFields : Nat
  deriving DecidableEq

/-- A declaration of the export as the trusted reader installs it. A safe group's types carry their recorded
parameter count, which the reader installs (it compares the counts of the types and constructors with the first
type's and refuses a mismatch); its constructors are in the order of its types' constructor lists; its recursors
are those present, by name and universe parameters. -/
inductive ExportDecl where
  | axiom (sig : ESig) (isUnsafe : Bool)
  | defn (sig : ESig) (value : EExpr) (hints : EHints) (safety : ESafety)
  | thm (sig : ESig) (value : EExpr)
  | opaque (sig : ESig) (value : EExpr) (isUnsafe : Bool)
  | quot (name : EName) (levelParams : List EName) (kind : EQuotKind)
  | safeGroup (types : List SafeType) (ctors : List ESig) (recs : List (EName × List EName))
  | unsafeGroup (types : List UnsafeType) (ctors : List UnsafeCtor) (recs : List ESig)
  deriving DecidableEq

/-! ### Members of a record -/

/-- The members of an object whose member names are exactly `keys`. -/
def members (v : JValue) (keys : List String) : Option (List (String × JValue)) :=
  match v with
  | .object ms => if ms.length = keys.length ∧ keys.all (fun k => ms.any (·.1 = k)) then some ms else none
  | _ => none

def member (ms : List (String × JValue)) (k : String) : Option JValue := (ms.find? (·.1 = k)).map (·.2)

/-- A natural number: a JSON number with no sign, fraction or exponent. -/
def JValue.nat : JValue → Option Nat
  | .number lex =>
    if lex.toList ≠ [] ∧ lex.toList.all Char.isDigit then
      some (lex.toList.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
    else none
  | _ => none

def JValue.boolean : JValue → Option Bool
  | .bool b => some b
  | _ => none

def JValue.str : JValue → Option String
  | .string s => some s
  | _ => none

def JValue.nats : JValue → Option (List Nat)
  | .array xs => xs.mapM JValue.nat
  | _ => none

def natAt (ms : List (String × JValue)) (k : String) : Option Nat := (member ms k).bind JValue.nat
def boolAt (ms : List (String × JValue)) (k : String) : Option Bool := (member ms k).bind JValue.boolean
def strAt (ms : List (String × JValue)) (k : String) : Option String := (member ms k).bind JValue.str
def natsAt (ms : List (String × JValue)) (k : String) : Option (List Nat) := (member ms k).bind JValue.nats

/-- The only member of a one-member object together with the index member `idx`. -/
def tagged (v : JValue) (idx : String) (tags : List String) : Option (String × JValue × Nat) := do
  let .object ms := v | none
  if ms.length ≠ 2 then none
  let i ← natAt ms idx
  let (tag, body) ← ms.find? fun m => m.1 ≠ idx
  if tag ∉ tags then none
  pure (tag, body, i)

/-! ### Records -/

inductive NameRec where
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (i : Nat)

inductive LevelRec where
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (n : Nat)

inductive ExprRec where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (n : Nat) (us : List Nat)
  | app (f a : Nat)
  | lam (name type body : Nat)
  | forallE (name type body : Nat)
  | letE (name type value body : Nat)
  | proj (typeName idx struct : Nat)
  | natLit (n : Nat)
  | strLit (s : String)
  | mdata (e : Nat)

/-- A declaration's name, universe parameters and type, as indices. -/
structure SigRec where
  name : Nat
  levelParams : List Nat
  type : Nat

structure TypeRec where
  sig : SigRec
  numParams : Nat
  numIndices : Nat
  all : List Nat
  ctors : List Nat
  numNested : Nat
  isRec : Bool
  isUnsafe : Bool
  isReflexive : Bool

structure CtorRec where
  sig : SigRec
  induct : Nat
  numParams : Nat
  numFields : Nat
  isUnsafe : Bool

structure RecRec where
  sig : SigRec
  all : List Nat
  rules : List (Nat × Nat)
  isUnsafe : Bool

inductive DeclRec where
  | axiom (sig : SigRec) (isUnsafe : Bool)
  | defn (sig : SigRec) (value : Nat) (hints : EHints) (safety : ESafety)
  | thm (sig : SigRec) (value : Nat)
  | opaque (sig : SigRec) (value : Nat) (isUnsafe : Bool)
  | quot (name : Nat) (levelParams : List Nat) (kind : EQuotKind)
  | group (types : List TypeRec) (ctors : List CtorRec) (recs : List RecRec)

inductive Line where
  | name (idx : Nat) (r : NameRec)
  | level (idx : Nat) (r : LevelRec)
  | expr (idx : Nat) (r : ExprRec)
  | decl (d : DeclRec) (nameRefs exprRefs : List Nat)

def sigOf (ms : List (String × JValue)) : Option SigRec := do
  pure ⟨← natAt ms "name", ← natsAt ms "levelParams", ← natAt ms "type"⟩

def nameRec (v : JValue) : Option (Nat × NameRec) := do
  let (tag, body, i) ← tagged v "in" ["str", "num"]
  if tag = "str" then
    let ms ← members body ["pre", "str"]
    pure (i, .str (← natAt ms "pre") (← strAt ms "str"))
  else
    let ms ← members body ["pre", "i"]
    pure (i, .num (← natAt ms "pre") (← natAt ms "i"))

def levelRec (v : JValue) : Option (Nat × LevelRec) := do
  let (tag, body, i) ← tagged v "il" ["succ", "max", "imax", "param"]
  match tag with
  | "succ" => pure (i, .succ (← body.nat))
  | "param" => pure (i, .param (← body.nat))
  | _ =>
    let [a, b] ← body.nats | none
    pure (i, if tag = "max" then .max a b else .imax a b)

def binderInfoOK (v : JValue) : Bool :=
  match v with
  | .string s => s ∈ ["default", "implicit", "strictImplicit", "instImplicit"]
  | _ => false

def exprRec (v : JValue) : Option (Nat × ExprRec) := do
  let (tag, body, i) ← tagged v "ie"
    ["bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata"]
  match tag with
  | "bvar" => pure (i, .bvar (← body.nat))
  | "sort" => pure (i, .sort (← body.nat))
  | "const" =>
    let ms ← members body ["name", "us"]
    pure (i, .const (← natAt ms "name") (← natsAt ms "us"))
  | "app" =>
    let ms ← members body ["fn", "arg"]
    pure (i, .app (← natAt ms "fn") (← natAt ms "arg"))
  | "lam" | "forallE" =>
    let ms ← members body ["name", "type", "body", "binderInfo"]
    if ¬ binderInfoOK (← member ms "binderInfo") then none
    let n ← natAt ms "name"
    let t ← natAt ms "type"
    let b ← natAt ms "body"
    pure (i, if tag = "lam" then .lam n t b else .forallE n t b)
  | "letE" =>
    let ms ← members body ["name", "type", "value", "body", "nondep"]
    let _ ← boolAt ms "nondep"
    pure (i, .letE (← natAt ms "name") (← natAt ms "type") (← natAt ms "value") (← natAt ms "body"))
  | "proj" =>
    let ms ← members body ["typeName", "idx", "struct"]
    pure (i, .proj (← natAt ms "typeName") (← natAt ms "idx") (← natAt ms "struct"))
  | "natVal" =>
    let s ← body.str
    if s.toList = [] ∨ ¬ s.toList.all Char.isDigit then none
    pure (i, .natLit (s.toList.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0))
  | "strVal" => pure (i, .strLit (← body.str))
  | _ =>
    let ms ← members body ["expr", "data"]
    pure (i, .mdata (← natAt ms "expr"))

def hintsOf : JValue → Option EHints
  | .string "opaque" => some .opaque
  | .string "abbrev" => some .abbrev
  | v => do
    let ms ← members v ["regular"]
    pure (.regular (← natAt ms "regular"))

def safetyOf : JValue → Option ESafety
  | .string "safe" => some .safe
  | .string "unsafe" => some .«unsafe»
  | .string "partial" => some .«partial»
  | _ => none

def quotKindOf : JValue → Option EQuotKind
  | .string "type" => some .type
  | .string "ctor" => some .ctor
  | .string "lift" => some .lift
  | .string "ind" => some .ind
  | _ => none

def typeRec (v : JValue) : Option TypeRec := do
  let ms ← members v ["name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested",
    "isRec", "isUnsafe", "isReflexive"]
  pure ⟨← sigOf ms, ← natAt ms "numParams", ← natAt ms "numIndices", ← natsAt ms "all", ← natsAt ms "ctors",
    ← natAt ms "numNested", ← boolAt ms "isRec", ← boolAt ms "isUnsafe", ← boolAt ms "isReflexive"⟩

def ctorRec (v : JValue) : Option CtorRec := do
  let ms ← members v ["name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe"]
  let _ ← natAt ms "cidx"
  pure ⟨← sigOf ms, ← natAt ms "induct", ← natAt ms "numParams", ← natAt ms "numFields", ← boolAt ms "isUnsafe"⟩

def ruleRec (v : JValue) : Option (Nat × Nat) := do
  let ms ← members v ["ctor", "nfields", "rhs"]
  let _ ← natAt ms "nfields"
  pure (← natAt ms "ctor", ← natAt ms "rhs")

def recRec (v : JValue) : Option RecRec := do
  let ms ← members v ["name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors",
    "rules", "k", "isUnsafe"]
  let _ ← natAt ms "numParams"
  let _ ← natAt ms "numIndices"
  let _ ← natAt ms "numMotives"
  let _ ← natAt ms "numMinors"
  let _ ← boolAt ms "k"
  let .array rules ← member ms "rules" | none
  pure ⟨← sigOf ms, ← natsAt ms "all", ← rules.mapM ruleRec, ← boolAt ms "isUnsafe"⟩

/-- A declaration record, with the name and expression indices it refers to beyond those it keeps. -/
def declRec (v : JValue) : Option (DeclRec × List Nat × List Nat) := do
  let .object [(tag, body)] := v | none
  match tag with
  | "axiom" =>
    let ms ← members body ["name", "levelParams", "type", "isUnsafe"]
    pure (.axiom (← sigOf ms) (← boolAt ms "isUnsafe"), [], [])
  | "def" =>
    let ms ← members body ["name", "levelParams", "type", "value", "hints", "safety", "all"]
    pure (.defn (← sigOf ms) (← natAt ms "value") (← (member ms "hints").bind hintsOf)
      (← (member ms "safety").bind safetyOf), ← natsAt ms "all", [])
  | "thm" =>
    let ms ← members body ["name", "levelParams", "type", "value", "all"]
    pure (.thm (← sigOf ms) (← natAt ms "value"), ← natsAt ms "all", [])
  | "opaque" =>
    let ms ← members body ["name", "levelParams", "type", "value", "isUnsafe", "all"]
    pure (.opaque (← sigOf ms) (← natAt ms "value") (← boolAt ms "isUnsafe"), ← natsAt ms "all", [])
  | "quot" =>
    let ms ← members body ["name", "levelParams", "type", "kind"]
    pure (.quot (← natAt ms "name") (← natsAt ms "levelParams") (← (member ms "kind").bind quotKindOf), [],
      [← natAt ms "type"])
  | "inductive" =>
    let ms ← members body ["types", "ctors", "recs"]
    let .array ts ← member ms "types" | none
    let .array cs ← member ms "ctors" | none
    let .array rs ← member ms "recs" | none
    let ts ← ts.mapM typeRec
    let cs ← cs.mapM ctorRec
    let rs ← rs.mapM recRec
    let nameRefs := ts.flatMap (·.all) ++ cs.map (·.induct) ++ rs.flatMap (·.all) ++
      rs.flatMap (·.rules.map (·.1))
    pure (.group ts cs rs, nameRefs, rs.flatMap (·.rules.map (·.2)))
  | _ => none

/-- One record line. -/
def lineOf (v : JValue) : Option Line :=
  match v with
  | .object ms =>
    if ms.any (·.1 = "in") then (nameRec v).map fun (i, r) => .name i r
    else if ms.any (·.1 = "il") then (levelRec v).map fun (i, r) => .level i r
    else if ms.any (·.1 = "ie") then (exprRec v).map fun (i, r) => .expr i r
    else (declRec v).map fun (d, ns, es) => .decl d ns es
  | _ => none

/-- The header line. -/
def headerOK (v : JValue) : Bool :=
  match v with
  | .object [("meta", .object m)] =>
    match member m "format" with
    | some (.object format) =>
      match member format "version" with
      | some (.string s) =>
        let cs := s.toList
        "3.1.".toList.isPrefixOf cs && cs.length > 4 && (cs.drop 4).all Char.isDigit
      | _ => false
    | _ => false
  | _ => false

/-! ### Resolution -/

/-- The trees defined so far, by index. -/
structure Tables where
  names : List (Nat × EName) := [(0, .anonymous)]
  levels : List (Nat × ELevel) := [(0, .zero)]
  exprs : List (Nat × EExpr) := []

def find {α : Type} (t : List (Nat × α)) (i : Nat) : Option α := (t.find? (·.1 = i)).map (·.2)

def define {α : Type} (t : List (Nat × α)) (i : Nat) (a : α) : Option (List (Nat × α)) :=
  if (find t i).isSome then none else some ((i, a) :: t)

def resolveName (T : Tables) : NameRec → Option EName
  | .str p s => do pure (.str (← find T.names p) s)
  | .num p i => do pure (.num (← find T.names p) i)

def resolveLevel (T : Tables) : LevelRec → Option ELevel
  | .succ a => do pure (.succ (← find T.levels a))
  | .max a b => do pure (.max (← find T.levels a) (← find T.levels b))
  | .imax a b => do pure (.imax (← find T.levels a) (← find T.levels b))
  | .param n => do pure (.param (← find T.names n))

def resolveExpr (T : Tables) : ExprRec → Option EExpr
  | .bvar i => some (.bvar i)
  | .sort l => do pure (.sort (← find T.levels l))
  | .const n us => do pure (.const (← find T.names n) (← us.mapM (find T.levels)))
  | .app f a => do pure (.app (← find T.exprs f) (← find T.exprs a))
  | .lam n t b => do
    let _ ← find T.names n
    pure (.lam (← find T.exprs t) (← find T.exprs b))
  | .forallE n t b => do
    let _ ← find T.names n
    pure (.forallE (← find T.exprs t) (← find T.exprs b))
  | .letE n t v b => do
    let _ ← find T.names n
    pure (.letE (← find T.exprs t) (← find T.exprs v) (← find T.exprs b))
  | .proj n i e => do pure (.proj (← find T.names n) i (← find T.exprs e))
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)
  | .mdata e => find T.exprs e

def resolveSig (T : Tables) (s : SigRec) : Option ESig := do
  pure ⟨← find T.names s.name, ← s.levelParams.mapM (find T.names), ← find T.exprs s.type⟩

/-- An inductive group: unsafe when every row is unsafe, safe when none is. A safe group's constructors are put
in the order of its types' constructor lists, each listed once. -/
def resolveGroup (T : Tables) (ts : List TypeRec) (cs : List CtorRec) (rs : List RecRec) : Option ExportDecl := do
  if ts = [] then none
  let flags := ts.map (·.isUnsafe) ++ cs.map (·.isUnsafe) ++ rs.map (·.isUnsafe)
  if flags.all id then
    let types ← ts.mapM fun t => do
      pure ⟨← resolveSig T t.sig, t.numParams, t.numIndices, ← t.all.mapM (find T.names),
        ← t.ctors.mapM (find T.names), t.numNested, t.isRec, t.isReflexive⟩
    let ctors ← cs.mapM fun c => do
      pure ⟨← resolveSig T c.sig, ← find T.names c.induct, c.numParams, c.numFields⟩
    let recs ← rs.mapM fun r => resolveSig T r.sig
    pure (.unsafeGroup types ctors recs)
  else if flags.all (!·) then
    let types : List SafeType ← ts.mapM fun t => do
      pure ⟨← resolveSig T t.sig, t.numParams, ← t.ctors.mapM (find T.names)⟩
    let sigs ← cs.mapM fun c => resolveSig T c.sig
    let order : List EName := types.flatMap (·.ctors)
    if ¬ order.Nodup ∨ order.length ≠ sigs.length then none
    let ctors ← order.mapM fun n => sigs.find? (·.name = n)
    let recs ← rs.mapM fun r => do pure (← find T.names r.sig.name, ← r.sig.levelParams.mapM (find T.names))
    let _ ← rs.mapM fun r => find T.exprs r.sig.type
    pure (.safeGroup types ctors recs)
  else none

def resolveDecl (T : Tables) : DeclRec → Option ExportDecl
  | .axiom s u => do pure (.axiom (← resolveSig T s) u)
  | .defn s v h sf => do pure (.defn (← resolveSig T s) (← find T.exprs v) h sf)
  | .thm s v => do pure (.thm (← resolveSig T s) (← find T.exprs v))
  | .opaque s v u => do pure (.opaque (← resolveSig T s) (← find T.exprs v) u)
  | .quot n ps k => do pure (.quot (← find T.names n) (← ps.mapM (find T.names)) k)
  | .group ts cs rs => resolveGroup T ts cs rs

/-- The declarations of the record lines, in order. -/
def resolve : Tables → List Line → Option (List ExportDecl)
  | _, [] => some []
  | T, .name i r :: rest => do resolve { T with names := ← define T.names i (← resolveName T r) } rest
  | T, .level i r :: rest => do resolve { T with levels := ← define T.levels i (← resolveLevel T r) } rest
  | T, .expr i r :: rest => do resolve { T with exprs := ← define T.exprs i (← resolveExpr T r) } rest
  | T, .decl d ns es :: rest => do
    let _ ← ns.mapM (find T.names)
    let _ ← es.mapM (find T.exprs)
    pure ((← resolveDecl T d) :: (← resolve T rest))

/-! ### The decoder -/

/-- The lines of a file: split at line feeds, the last line's feed optional, no line empty. -/
def lines (text : String) : Option (List (List Char)) :=
  let parts := text.toList.splitOn '\n'
  let parts := if parts.getLast? = some [] then parts.dropLast else parts
  if parts.any (· = []) then none else some parts

/-- The trusted export decoder. -/
def decode (bytes : ByteArray) : Option (List ExportDecl) := do
  let text ← String.fromUTF8? bytes
  let header :: records ← lines text | none
  if ¬ headerOK (← parseLine header) then none
  resolve {} (← records.mapM fun l => (parseLine l).bind lineOf)

end Leap.Export
