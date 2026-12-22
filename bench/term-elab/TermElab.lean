/-
Harness for the elaboration benchmarks (see ../term-elab.md and ../verif-elab.md), run with stock
Lean 4.35 and the LEAN_PATH of the project whose files it reads:

  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS extract MODULE FILE OUT
  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS replay CORPUS OUT MODULE...
  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS replay-module CORPUS OUT MODULE
  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS survey MODULE FILE OUT
  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS census MODULE FILE OUT
  lean --run TermElab.lean meta OUT_DIR MODULE... [-- MODULE...]

OPTIONS are the project's Lean options from its lakefile, as `-Dname=value` arguments.

`extract` elaborates FILE with stock Lean, command by command, and writes one JSON line per
declaration (`theorem`, `def`, `abbrev` or `instance`, or a `mutual` block of them) that elaborated
without errors: its module and whether that is a `module` file, its constant name (a `mutual` block's first), kind, tier (1 without the syntax of
`excludedKinds` — `match`, `do`, `where`, `let rec`, termination hints — 2 with it or for a `mutual`
block), its features (that syntax, `mutual`, and how its constants recurse), the syntax kinds inside
its `by` blocks (empty for a term-mode declaration), the declaration's syntax with term macros
expanded (inside `by` blocks too, where tactic syntax stays as written), the preamble of scope
commands in effect (`namespace`, `section`, `open`, `variable`, `universe`, `set_option`, `include`,
`omit`, local `attribute`s), the other constants the command added, each after those of them it
mentions: its own (`aux`: the other declarations of a `mutual` block and what the elaboration of its
declarations made, such as matchers, `where` and `let rec` helpers, `_unary`, abstracted proofs, their
equation lemmas) and those realized for older constants (`realized`: those under the name of a
constant from before the command, such as its equation, congruence and simp lemmas and its matchers'
splitters), and the matchers and sparse
`casesOn`s the module's earlier commands added (`matchers`, in command order) and the auxiliary lemmas
(`mkAuxLemma`'s, such as abstracted proofs) they added (`auxLemmas`, in command order), which Lean
reuses from the module's caches.

`replay` imports MODULE... once and, for each corpus line, elaborates the preamble and then the
declaration from its recorded syntax, renamed so that it does not clash with the original (its
identifier renamed throughout when the original recurses, so that recursive references follow, field
names aside; else only where it is declared), stripped of attributes and
with definitions other than `partial` ones made `noncomputable` so that code generation does not
run. It counts the user instructions of the declaration's elaboration on the calling thread (kernel
checking skipped, `Elab.async` off), checks that the result's type, and value for definitions, is
the original declaration's (with the constants the replay added in place of the original's of the
same names) or definitionally equal to it, and then, untimed, checks every constant the replay
added but unsafe and partial ones with the kernel (`kernelError`, null when the kernel accepts
them). It writes the other constants the replay added as lean4export records (`replayAux`, numbered
from 1, under the original's names: the suffix dropped), the reference a gate compares a stack's
auxiliary constants with, and where their names under the declaration's differ from the original
build's, reserved names aside, both sides' (`auxDivergence`, null when none do). `replay-module`
replays against what a build of MODULE sees: `import all MODULE` at the exported level.

`meta` imports MODULE... and writes the environment data that term elaboration, unification,
whnf and instance synthesis consult beyond kernel terms, one JSON object per line whose first key
names the record kind: non-semireducible reducibility statuses, instances (global and scoped, in
the order of the instance extension, with their discrimination tree keys), default instances,
classes, structures with fields, defaults and resolution order, projections, matchers, sparse
`casesOn`s, `elab_as_elim`, `elab_without_expected_type`, coercions and `coe_decl`, unification hints,
auxiliary recursors, `noConfusion` shapes, structural recursion argument positions, deprecated
argument names, term elaborators and macros, `export` aliases, protected names and namespaces. It
writes one file per module of the import closure (see `exportMeta`), so that after a change only the
changed modules' files are written again (`-- MODULE...`).
-/
import Lean
open Lean Elab Command

@[extern "l_Leap_instructions"] opaque Leap.instructions : BaseIO Nat

namespace TermElab

/-! ## Syntax as JSON

A name is an array of components from the root; positions are dropped. -/

def nameToJson (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def nameFromJson (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun n c =>
    match c with
    | .str s => pure (n.str s)
    | _ => return n.num (← c.getNat?)

partial def stxToJson : Syntax → Json
  | .missing => Json.null
  | .atom _ v => Json.mkObj [("a", v)]
  | .ident _ _ v pre => Json.mkObj [("i", nameToJson v), ("p", Json.arr (pre.map preToJson).toArray)]
  | .node _ k args => Json.mkObj [("k", nameToJson k), ("c", Json.arr (args.map stxToJson))]
where
  preToJson : Syntax.Preresolved → Json
    | .namespace ns => Json.mkObj [("ns", nameToJson ns)]
    | .decl n fs => Json.mkObj [("decl", nameToJson n), ("fields", Json.arr (fs.map Json.str).toArray)]

partial def stxFromJson (j : Json) : Except String Syntax := do
  if j.isNull then return .missing
  if let .ok v := j.getObjValAs? String "a" then return .atom .none v
  if let .ok i := j.getObjVal? "i" then
    let v ← nameFromJson i
    let pre ← (← (← j.getObjVal? "p").getArr?).mapM fun p => do
      if let .ok ns := p.getObjVal? "ns" then return Syntax.Preresolved.namespace (← nameFromJson ns)
      let fs ← (← (← p.getObjVal? "fields").getArr?).mapM (·.getStr?)
      return .decl (← nameFromJson (← p.getObjVal? "decl")) fs.toList
    return .ident .none v.toString.toRawSubstring v pre.toList
  let k ← nameFromJson (← j.getObjVal? "k")
  return .node .none k (← (← (← j.getObjVal? "c").getArr?).mapM stxFromJson)

/-! ## Classifying commands -/

def declKinds : List Name :=
  [`Lean.Parser.Command.theorem, `Lean.Parser.Command.definition,
   `Lean.Parser.Command.abbrev, `Lean.Parser.Command.instance]

/-- Syntax that takes a declaration out of the benchmarks. -/
def excludedKinds : List Name :=
  [`Lean.Parser.Term.match,
   `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.do, `Lean.Parser.Term.letrec,
   `Lean.Parser.Term.whereDecls, `Lean.Parser.Termination.terminationBy,
   `Lean.Parser.Termination.decreasingBy, `Lean.Parser.Term.nomatch, `Lean.Parser.Term.nofun,
   `Lean.Parser.Command.declValEqns, `Lean.Parser.Command.whereStructInst]

partial def hasKind (ks : List Name) : Syntax → Bool
  | .node _ k args => ks.contains k || args.any (hasKind ks)
  | _ => false

partial def hasAtom (a : String) : Syntax → Bool
  | .atom _ v => v == a
  | .node _ _ args => args.any (hasAtom a)
  | _ => false

def candidateDecl? (stx : Syntax) : Option Name :=
  if stx.getKind == `Lean.Parser.Command.declaration && declKinds.contains stx[1].getKind
    && !hasKind excludedKinds stx then some stx[1].getKind else none

/-- A declaration command of tier 2: a theorem, definition, abbrev or instance written with
`excludedKinds`, or a `mutual` block of them; its kind (`mutual` for a block). -/
def tier2Decl? (stx : Syntax) : Option Name :=
  if stx.getKind == `Lean.Parser.Command.mutual then
    if stx[1].getArgs.all fun d =>
        d.getKind == `Lean.Parser.Command.declaration && declKinds.contains d[1].getKind then
      some `mutual
    else none
  else if stx.getKind == `Lean.Parser.Command.declaration && declKinds.contains stx[1].getKind
    && hasKind excludedKinds stx then some stx[1].getKind else none

/-- The features of `excludedKinds`, by the syntax kinds that write them. -/
def syntaxFeatures : List (String × List Name) :=
  [("match", [`Lean.Parser.Term.match, `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.nomatch,
     `Lean.Parser.Term.nofun, `Lean.Parser.Command.declValEqns]),
   ("do", [`Lean.Parser.Term.do]),
   ("let rec", [`Lean.Parser.Term.letrec]),
   ("where", [`Lean.Parser.Term.whereDecls]),
   ("instance where", [`Lean.Parser.Command.whereStructInst]),
   ("termination hint", [`Lean.Parser.Termination.terminationBy, `Lean.Parser.Termination.decreasingBy])]

/-- How the constants a command added recurse: structurally, by well-founded recursion, as a partial
fixpoint, or as a `partial` definition (an opaque constant implemented by its `_unsafe_rec`). -/
def recursionKinds (env : Environment) (new : List Name) : Array String := Id.run do
  let mut out := #[]
  for n in new do
    let k? := if (Elab.Structural.eqnInfoExt.find? env n).isSome then some "structural"
      else if (Elab.WF.eqnInfoExt.find? env n).isSome then some "wf"
      else if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then some "partial fixpoint"
      else if let .str f "_unsafe_rec" := n then
        if env.find? f matches some (.opaqueInfo _) then some "partial" else none
      else none
    if let some k := k? then
      unless out.contains k do out := out.push k
  return out

/-- A declaration command's features: the syntax it is written with (`syntaxFeatures`), `mutual`, and
how the constants it added recurse. -/
def features (env : Environment) (decl : Syntax) (new : List Name) : Array String :=
  let fs := syntaxFeatures.filterMap fun (f, ks) => if hasKind ks decl then some f else none
  let fs := if decl.getKind == `Lean.Parser.Command.mutual then "mutual" :: fs else fs
  fs.toArray ++ recursionKinds env new

/-- The syntax kinds inside the declaration's `by` blocks, which name the tactics it uses; empty
for a term-mode declaration. -/
def tacticKinds (stx : Syntax) : Array Name :=
  (go false stx {}).toArray.qsort Name.lt
where
  go (inTactic : Bool) : Syntax → NameSet → NameSet
    | .node _ k args, acc =>
      let isBy := k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic'
      let acc := if inTactic && k != nullKind then acc.insert k else acc
      args.foldl (fun acc a => go (inTactic || isBy) a acc) acc
    | _, acc => acc

/-- The number of scopes a `namespace`, `section` or `end` with identifier `A.B.C` opens or closes:
one per component, as Lean pushes and pops them. -/
def scopeComponents (stx : Syntax) : List Name :=
  match stx.find? (·.isIdent) with
  | some id => id.getId.eraseMacroScopes.components
  | none => [.anonymous]

partial def setIdent (id : Name) (new : Syntax) : Syntax → Syntax
  | s@(.ident ..) => if s.getId == id then new else s
  | .node info k args => .node info k (args.map (setIdent id new))
  | s => s

/-- One preamble frame per scope a `namespace` or `section` command opens, each headed by the same
command for that one component, so that `end` of the inner components leaves the outer ones open. -/
def scopeFrames (stx : Syntax) : List (Array Syntax) :=
  match stx.find? (·.isIdent) with
  | none => [#[stx]]
  | some id => id.getId.eraseMacroScopes.components.map fun c =>
    #[setIdent id.getId (mkIdent c) stx]

def opensScope (stx : Syntax) : Bool :=
  [`Lean.Parser.Command.namespace, `Lean.Parser.Command.section,
   `Lean.Parser.Command.noncomputableSection].contains stx.getKind

/-- A syntax extension the file makes for itself (`local macro_rules`, `local notation`, …): importing the module
does not bring it, so the declarations after it see it only through their preamble. -/
def localSyntaxCommand (stx : Syntax) : Bool :=
  [`Lean.Parser.Command.macro_rules, `Lean.Parser.Command.macro, `Lean.Parser.Command.notation,
   `Lean.Parser.Command.mixfix, `Lean.Parser.Command.syntax, `Lean.Parser.Command.elab_rules,
   `Lean.Parser.Command.elab].contains stx.getKind
  && stx.getArgs.any fun a => a.getKind == `Lean.Parser.Term.attrKind && hasAtom "local" a

/-- Commands whose effect on the scope a declaration's preamble must reproduce. -/
def scopeCommand (stx : Syntax) : Bool :=
  [`Lean.Parser.Command.open, `Lean.Parser.Command.variable, `Lean.Parser.Command.universe,
   `Lean.Parser.Command.set_option, `Lean.Parser.Command.include, `Lean.Parser.Command.omit].contains stx.getKind
  || (stx.getKind == `Lean.Parser.Command.attribute
      && (hasAtom "local" stx || hasKind [`Lean.Parser.Command.eraseAttr] stx))
  || localSyntaxCommand stx

def errorCount (msgs : MessageLog) : Nat :=
  msgs.toList.filter (·.severity == .error) |>.length

def localConstants (env : Environment) : NameSet :=
  env.constants.map₂.foldl (init := {}) fun s n _ => s.insert n

/-- The auxiliary lemmas in `mkAuxLemma`'s cache. -/
def auxLemmaNames (env : Environment) : NameSet :=
  (Meta.auxLemmasExt.getState env).lemmas.foldl (init := {}) fun s _ (n, _) => s.insert n

partial def depVisit (env : Environment) (set : NameSet) (n : Name) (s : NameSet × Array Name) :
    NameSet × Array Name :=
  if s.1.contains n then s else
  let deps := match env.find? n with
    | some ci => ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    | none => #[]
  let s := (deps.qsort Name.lt).foldl (init := (s.1.insert n, s.2)) fun s d =>
    if set.contains d then depVisit env set d s else s
  (s.1, s.2.push n)

partial def nearestConstant? (env : Environment) (c : Name) : Name → Option Name
  | .anonymous => none
  | p =>
    let forms := p :: ((privatePrefix? c).map (· ++ p)).toList
    match forms.find? env.contains with
    | some q => some q
    | none => nearestConstant? env c p.getPrefix

/-- Whether `c`, a constant a command added (`new`), was realized for a constant it did not add: the
nearest prefix of its name that names a constant (publicly or privately) is older. -/
def realizedForOlder (env : Environment) (new : NameSet) (c : Name) : Bool :=
  match nearestConstant? env c (privateToUserName c).getPrefix with
  | some q => !new.contains q
  | none => false

/-- `ns`, each after those of them its type or value mentions, else in name order. -/
def depOrder (env : Environment) (ns : List Name) : Array Name :=
  let set := ns.foldl (·.insert ·) ({} : NameSet)
  ((ns.toArray.qsort Name.lt).foldl (init := ({}, #[])) fun s n => depVisit env set n s).2

/-! ## Extraction -/

structure ExtractState where
  /-- Preamble frames: each `namespace` or `section` opens one, `end` closes it. -/
  frames : List (Array Syntax) := [#[]]
  /-- The matchers and sparse `casesOn`s the module's commands added so far. -/
  matchers : Array Name := #[]
  /-- The auxiliary lemmas (`mkAuxLemma`'s) the module's commands added so far. -/
  auxLemmas : Array Name := #[]
  out : Array Json := #[]

def preamble (frames : List (Array Syntax)) : Array Json :=
  frames.reverse.foldl (init := #[]) fun acc f => acc ++ f.map stxToJson

/-- Expand macros as `expandMacros` does, and inside `by` blocks expand only term-category macros:
tactic syntax stays as written, since `evalTactic` tries a tactic's macro alternatives in turn. Syntax
quotations and a binder's `:= by` tactic, which the declaration quotes, stay as written. -/
partial def expandX (termKinds : NameSet) (inTactic : Bool) (stx : Syntax) : MacroM Syntax :=
  withRef stx do
    match stx with
    | .node info k args =>
      if k matches .str _ "quot" | .str _ "quotSeq" | .str _ "dynamicQuot" ||
          k == `Lean.Parser.Term.binderTactic then
        return stx
      let isBy := k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic'
      if !isBy && (!inTactic || termKinds.contains k) then
        if let some s ← expandMacro? stx then
          return ← expandX termKinds inTactic s
      let args ← Macro.withIncRecDepth stx <| args.mapM (expandX termKinds (inTactic || isBy))
      return .node info k args
    | _ => return stx

def expand (stx : Syntax) : CommandElabM Syntax := do
  let cats := (Parser.parserExtension.getState (← getEnv)).categories
  let termKinds : NameSet := match cats.find? `term with
    | some c => c.kinds.foldl (fun s k _ => s.insert k) {}
    | none => {}
  liftMacroM (expandX termKinds false stx)

/-- The constant a declaration (`decl`, the command's second argument) added: a new non-internal
constant whose name ends in the declaration's identifier, or the only new instance of an anonymous
`instance`. -/
def mainConstant? (decl : Syntax) (new : List Name) : CommandElabM (Option Name) := do
  let user := new.filter fun n => !(privateToUserName n).isInternal
  let declId := if decl.getKind == `Lean.Parser.Command.instance then decl[3][0] else decl[1]
  if declId.isMissing then
    let insts ← user.filterM fun n => return Meta.isInstanceCore (← getEnv) n
    return if let [n] := insts then some n else none
  let id := declId[0].getId.eraseMacroScopes
  return match user.filter fun n => id.isSuffixOf (privateToUserName n) with
    | [n] => some n
    | _ => none

partial def extractLoop (module : Name) (file : System.FilePath) (inputCtx : Parser.InputContext)
    (ps : Parser.ModuleParserState) (cs : Command.State) (st : ExtractState) : IO ExtractState := do
  let scope := cs.scopes.head!
  let pmctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx ps cs.messages
  let cs := { cs with messages := msgs }
  if Parser.isTerminalCommand cmd then return st
  let ctx : Command.Context := { fileName := file.toString, fileMap := inputCtx.fileMap,
                                 snap? := none, cancelTk? := none }
  -- A declaration under `open … in` or `set_option … in` carries the prefix in its preamble.
  let (extra, decl) :=
    if cmd.getKind == `Lean.Parser.Command.in then (#[cmd[0]], cmd[2]) else (#[], cmd)
  let before := localConstants cs.env
  let lemmasBefore := auxLemmaNames cs.env
  let errs := errorCount cs.messages
  let act : CommandElabM (Option Json × List (Array Syntax) × Array Name × Array Name) := do
    let pre ← try extra.mapM expand catch _ => pure #[]
    -- Term macros only: the declaration command's own macro (moving `def A.b` into
    -- `namespace A`) is the elaborator's job.
    let kind? := (candidateDecl? decl).map ((1 : Nat), ·) <|> (tier2Decl? decl).map ((2 : Nat), ·)
    let candidate ← if kind?.isSome then
        try
          if decl.getKind == `Lean.Parser.Command.mutual then
            let ds ← decl[1].getArgs.mapM fun d => d.setArg 1 <$> expand d[1]
            pure (some (decl.setArg 1 (mkNullNode ds)))
          else some <$> (decl.setArg 1 <$> expand decl[1])
        catch _ => pure none
      else pure none
    elabCommandTopLevel cmd
    let mut frames := st.frames
    if opensScope cmd then frames := (scopeFrames cmd).foldl (fun fs f => f :: fs) frames
    else if cmd.getKind == `Lean.Parser.Command.end then
      frames := frames.drop (scopeComponents cmd).length
    else if scopeCommand cmd then
      frames := (frames.head!.push (← expand cmd)) :: frames.tail
    let env ← getEnv
    let new := (localConstants env).toList.filter (!before.contains ·)
    let newMatchers := (depOrder env new).filter fun n =>
      Meta.isMatcherCore env n || (Meta.getSparseCasesOnInfoCore env n).isSome
    let newLemmas := depOrder env ((auxLemmaNames env).toList.filter (!lemmasBefore.contains ·))
    let ok := errorCount (← get).messages == errs
    -- A `local instance` declaration becomes an `attribute [local instance]` for later
    -- declarations; anonymous or private ones cannot be written as an identifier.
    if ok && decl.getKind == `Lean.Parser.Command.declaration
        && decl[1].getKind == `Lean.Parser.Command.instance && hasAtom "local" decl[1][0] then
      if let some n ← mainConstant? decl[1] new then
        if !isPrivateName n then
          frames := (frames.head!.push (← `(attribute [local instance] $(mkIdent n)))) :: frames.tail
    let some d := candidate | return (none, frames, newMatchers, newLemmas)
    let some (tier, kind) := kind? | return (none, frames, newMatchers, newLemmas)
    let members := if decl.getKind == `Lean.Parser.Command.mutual then decl[1].getArgs else #[decl]
    let owners ← members.filterMapM fun m => mainConstant? m[1] new
    let some name := owners[0]? | return (none, frames, newMatchers, newLemmas)
    if !ok then return (none, frames, newMatchers, newLemmas)
    -- The command's own constants: its declarations and what their elaboration made, as opposed to
    -- realizations for older constants.
    let newSet := new.foldl (·.insert ·) ({} : NameSet)
    let own (c : Name) := owners.contains c || !realizedForOlder env newSet c
    let (aux, realized) := ((depOrder env new).filter (· != name)).partition own
    return (some <| Json.mkObj [
      ("module", toJson module.toString), ("moduleFile", toJson env.header.isModule),
      ("name", nameToJson name), ("kind", toJson kind.getString!), ("tier", toJson tier),
      ("features", toJson (features env decl new)),
      ("tactics", Json.arr (tacticKinds d |>.map nameToJson)),
      ("preamble", Json.arr (preamble frames ++ pre.map stxToJson)),
      ("decl", stxToJson d),
      ("aux", Json.arr (aux.map nameToJson)), ("realized", Json.arr (realized.map nameToJson)),
      ("matchers", Json.arr (st.matchers.map nameToJson)),
      ("auxLemmas", Json.arr (st.auxLemmas.map nameToJson))], frames, newMatchers, newLemmas)
  match ← (act ctx |>.run cs).toBaseIO with
  | .error e => throw <| IO.userError s!"{file}: {← e.toMessageData.toString}"
  | .ok ((json?, frames, newMatchers, newLemmas), cs) =>
    extractLoop module file inputCtx ps cs
      { st with frames, matchers := st.matchers ++ newMatchers, auxLemmas := st.auxLemmas ++ newLemmas,
                out := match json? with | some j => st.out.push j | none => st.out }

def extract (projectOpts : Options) (module : Name) (file : System.FilePath) (out : System.FilePath) :
    IO Unit := do
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := projectOpts.setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := module)
  if errorCount messages > 0 then
    throw <| IO.userError s!"{file}: header failed"
  let st ← extractLoop module file inputCtx parserState (Command.mkState env messages opts) {}
  IO.FS.writeFile out (String.intercalate "\n" (st.out.map (·.compress)).toList ++
    (if st.out.isEmpty then "" else "\n"))

/-! ## Survey -/

partial def surveyLoop (module : Name) (file : System.FilePath) (inputCtx : Parser.InputContext)
    (ps : Parser.ModuleParserState) (cs : Command.State) (out : Array Json) : IO (Array Json) := do
  let scope := cs.scopes.head!
  let pmctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx ps cs.messages
  let cs := { cs with messages := msgs }
  if Parser.isTerminalCommand cmd then return out
  let ctx : Command.Context := { fileName := file.toString, fileMap := inputCtx.fileMap,
                                 snap? := none, cancelTk? := none }
  let decl := if cmd.getKind == `Lean.Parser.Command.in then cmd[2] else cmd
  let before := localConstants cs.env
  let errs := errorCount cs.messages
  let act : CommandElabM (Option Json) := do
    let i₀ ← Leap.instructions
    elabCommandTopLevel cmd
    let i₁ ← Leap.instructions
    let isMutual := decl.getKind == `Lean.Parser.Command.mutual
    unless isMutual || (decl.getKind == `Lean.Parser.Command.declaration && declKinds.contains decl[1].getKind) do
      return none
    let env ← getEnv
    let new := (localConstants env).toList.filter (!before.contains ·)
    let features := syntaxFeatures.filterMap fun (f, ks) => if hasKind ks decl then some f else none
    let features := if isMutual then "mutual" :: features else features
    let matchers := new.filter fun n => match n with | .str _ s => s.startsWith "match_" | _ => false
    return some <| Json.mkObj [
      ("module", toJson module.toString),
      ("kind", toJson (if isMutual then "mutual" else decl[1].getKind.getString!)),
      ("name", match ← mainConstant? decl[1] new with | some n => nameToJson n | none => Json.null),
      ("features", toJson features), ("recursion", toJson (recursionKinds env new)),
      ("matchers", toJson matchers.length), ("tactic", toJson (hasKind [`Lean.Parser.Term.byTactic] decl)),
      ("candidate", toJson (candidateDecl? decl).isSome),
      ("ok", toJson (errorCount (← get).messages == errs)), ("instructions", toJson (i₁ - i₀))]
  match ← (act ctx |>.run cs).toBaseIO with
  | .error e => throw <| IO.userError s!"{file}: {← e.toMessageData.toString}"
  | .ok (json?, cs) =>
    surveyLoop module file inputCtx ps cs (match json? with | some j => out.push j | none => out)

/-- `survey`: elaborates FILE command by command as a build does (kernel checking skipped, `Elab.async` off)
and writes a JSON line per declaration command, `mutual` blocks included: the features it is written with
(`syntaxFeatures`), how its constants recurse, the matchers it made, whether `extract` takes it, and the user
instructions of its elaboration. -/
def survey (projectOpts : Options) (module : Name) (file : System.FilePath) (out : System.FilePath) : IO Unit := do
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := projectOpts.setBool `Elab.async false |>.setBool `debug.skipKernelTC true
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := module)
  if errorCount messages > 0 then
    throw <| IO.userError s!"{file}: header failed"
  let js ← surveyLoop module file inputCtx parserState (Command.mkState env messages opts) #[]
  IO.FS.writeFile out (String.intercalate "\n" (js.map (·.compress)).toList ++ (if js.isEmpty then "" else "\n"))

/-! ## Census -/

partial def firstAtom? : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? firstAtom?
  | _ => none

/-- The attributes a command's syntax applies: an `Attr.simple` one by its name, the others by the
last component of their syntax kind. -/
partial def attributeNames : Syntax → Array String
  | .node _ k args =>
    let here := if k == `Lean.Parser.Term.attrInstance then
        let a := args[1]!
        #[if a.getKind == `Lean.Parser.Attr.simple then a[0].getId.toString
          else a.getKind.components.getLast!.toString]
      else #[]
    here ++ args.flatMap attributeNames
  | _ => #[]

partial def censusLoop (file : System.FilePath) (inputCtx : Parser.InputContext)
    (ps : Parser.ModuleParserState) (cs : Command.State) (out : Array Json) : IO (Array Json) := do
  let scope := cs.scopes.head!
  let pmctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx ps cs.messages
  let cs := { cs with messages := msgs }
  if Parser.isTerminalCommand cmd then return out
  let ctx : Command.Context := { fileName := file.toString, fileMap := inputCtx.fileMap,
                                 snap? := none, cancelTk? := none }
  let inner := if cmd.getKind == `Lean.Parser.Command.in then cmd[2] else cmd
  let before := localConstants cs.env
  let errs := errorCount cs.messages
  let act : CommandElabM Json := do
    let i₀ ← Leap.instructions
    elabCommandTopLevel cmd
    let i₁ ← Leap.instructions
    let env ← getEnv
    let new := (localConstants env).toList.filter (!before.contains ·)
    let isDecl := inner.getKind == `Lean.Parser.Command.declaration
    let mods := if isDecl then inner[0] else .missing
    return Json.mkObj [
      ("kind", nameToJson cmd.getKind), ("inner", nameToJson inner.getKind),
      ("declKind", if isDecl then nameToJson inner[1].getKind else Json.null),
      ("modifiers", toJson (["meta", "partial", "unsafe", "private", "protected", "noncomputable"].filter (hasAtom · mods))),
      ("features", toJson (features env inner new)),
      ("attributes", toJson (attributeNames cmd)),
      ("firstAtom", toJson (firstAtom? cmd)),
      ("constants", toJson new.length),
      ("ok", toJson (errorCount (← get).messages == errs)), ("instructions", toJson (i₁ - i₀))]
  match ← (act ctx |>.run cs).toBaseIO with
  | .error e => throw <| IO.userError s!"{file}: {← e.toMessageData.toString}"
  | .ok (j, cs) => censusLoop file inputCtx ps cs (out.push j)

/-- `census`: elaborates FILE command by command as a build does (kernel checking skipped,
`Elab.async` off) and writes a JSON line per command: its syntax kind (and that of the command
under `… in`), its declaration kind, modifiers, features (`features`), the attributes it applies, its
first token, how many constants it added, whether it elaborated without errors, and the user
instructions of its elaboration. -/
def census (projectOpts : Options) (module : Name) (file : System.FilePath) (out : System.FilePath) : IO Unit := do
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := projectOpts.setBool `Elab.async false |>.setBool `debug.skipKernelTC true
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := module)
  if errorCount messages > 0 then
    throw <| IO.userError s!"{file}: header failed"
  let js ← censusLoop file inputCtx parserState (Command.mkState env messages opts) #[]
  IO.FS.writeFile out (String.intercalate "\n" (js.map (·.compress)).toList ++ (if js.isEmpty then "" else "\n"))

/-! ## Replay -/

/-- A declaration (`stx`, a `declaration` command) without attributes, for definitions other than
`partial` ones (Lean has no `noncomputable partial`) `noncomputable`, and an anonymous instance
named `instName` (the name the build's `mkInstanceName` gave it) with `suffix`, so that its auxiliary
constants are named as the build names them. -/
def stripForReplay (stx : Syntax) (suffix : String) (instName : String) : Syntax := Id.run do
  let mods := stx[0]
  let decl := stx[1]
  let kind := decl.getKind
  let mods := mods.setArg 1 mkNullNode
  let mods := if kind == `Lean.Parser.Command.theorem || hasAtom "partial" mods then mods else
    mods.setArg 4 (mkNullNode #[mkNode `Lean.Parser.Command.noncomputable #[mkAtom "noncomputable"]])
  let decl :=
    if kind == `Lean.Parser.Command.instance && decl[3][0].isMissing then
      decl.setArg 3 (mkNullNode #[mkNode `Lean.Parser.Command.declId
        #[mkIdent (Name.mkSimple s!"{instName}{suffix}"), mkNullNode]])
    else decl
  return (stx.setArg 0 mods).setArg 1 decl

/-- The identifier a declaration (`declaration` command) declares, if it names one. -/
def declIdOf? (stx : Syntax) : Option Name :=
  let decl := stx[1]
  let id := if decl.getKind == `Lean.Parser.Command.instance then decl[3][0] else decl[1]
  if id.isMissing then none else some id[0].getId.eraseMacroScopes

/-- `stx` with the identifiers `id` renamed to `new`, but for field names (`.x`, `e.x`), which name
other constants. -/
partial def renameIdent (id new : Name) : Syntax → Syntax
  | s@(.ident ..) => if s.getId.eraseMacroScopes == id then mkIdent new else s
  | s@(.node info k args) =>
    if k == ``Lean.Parser.Term.dotIdent then s
    else if k == ``Lean.Parser.Term.proj then .node info k (args.modify 0 (renameIdent id new))
    else .node info k (args.map (renameIdent id new))
  | s => s

/-- A declaration (`declaration` command) with the identifier it declares renamed to `new`. -/
def renameDeclId (new : Name) (stx : Syntax) : Syntax :=
  let decl := stx[1]
  let pos := if decl.getKind == `Lean.Parser.Command.instance then 3 else 1
  if decl[pos][0].isMissing then stx else
  stx.setArg 1 (decl.setArg pos (decl[pos].setArg 0 (mkIdent new)))

/-- The declaration command (a `declaration` or a `mutual` block of them) prepared by
`stripForReplay`, with each identifier it declares renamed with `suffix` so that it does not clash
with the original: throughout when the original recurses (`recursive`), so that its recursive
references follow, else where it is declared, the same name in its body naming another constant. -/
def forReplay (stx : Syntax) (suffix : String) (recursive : Bool) (instName : String) : Syntax :=
  let (decls, stx) := if stx.getKind == `Lean.Parser.Command.mutual then
      let ds := stx[1].getArgs.map (stripForReplay · suffix instName)
      (ds, stx.setArg 1 (mkNullNode ds))
    else let d := stripForReplay stx suffix instName; (#[d], d)
  if recursive then
    (decls.filterMap declIdOf?).foldl (init := stx) fun stx id => renameIdent id (id.appendAfter suffix) stx
  else if stx.getKind == `Lean.Parser.Command.mutual then
    stx.setArg 1 (mkNullNode (decls.map fun d => match declIdOf? d with
      | some id => renameDeclId (id.appendAfter suffix) d
      | none => d))
  else match declIdOf? stx with
    | some id => renameDeclId (id.appendAfter suffix) stx
    | none => stx

/-- `n` with `suffix` removed from each of its components. -/
def dropSuffix (suffix : String) : Name → Name
  | .str p s => .str (dropSuffix suffix p) (s.replace suffix "")
  | .num p k => .num (dropSuffix suffix p) k
  | .anonymous => .anonymous

/-- The kernel's verdict on the constants `cs` (in dependency order), each checked again under a
fresh name (the replay adds them unchecked), except unsafe and partial ones (code, whose bodies the
kernel takes on trust): `none` if it accepts them, else its error. -/
def kernelCheck (env : Environment) (cs : Array Name) : IO (Option String) := do
  let fresh := `leap_kcheck
  let decl (i : Nat) : ConstantInfo → Option Declaration
    | .thmInfo v => some (.thmDecl { v with name := fresh.num i })
    | .defnInfo v => if v.safety == .safe then some (.defnDecl { v with name := fresh.num i }) else none
    | .opaqueInfo v => if v.isUnsafe then none else some (.opaqueDecl { v with name := fresh.num i })
    | _ => none
  for (c, i) in cs.zipIdx do
    let some ci := env.find? c | continue
    let some d := decl i ci | continue
    if let .error e := env.addDeclCore 0 defaultMaxRecDepth.toUSize d none then
      return some (← (e.toMessageData {}).toString)
  return none

/-! ### The replay's auxiliary constants as lean4export records -/

structure ExportState where
  names : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert .anonymous 0
  levels : Std.HashMap Level Nat := ({} : Std.HashMap Level Nat).insert .zero 0
  exprs : Std.HashMap Expr Nat := {}
  next : Nat := 0
  out : Array Json := #[]

abbrev ExportM := ReaderT (Name → Name) (StateM ExportState)

def exFresh (record : Nat → Json) : ExportM Nat :=
  modifyGet fun s => (s.next + 1, { s with next := s.next + 1, out := s.out.push (record (s.next + 1)) })

partial def exName (n : Name) : ExportM Nat := do
  if let some i := (← get).names[n]? then return i
  let i ← match n with
    | .str p str => do let p ← exName p; exFresh fun i => Json.mkObj [("in", i), ("str", Json.mkObj [("pre", p), ("str", str)])]
    | .num p k => do let p ← exName p; exFresh fun i => Json.mkObj [("in", i), ("num", Json.mkObj [("i", k), ("pre", p)])]
    | .anonymous => pure 0
  modify fun s => { s with names := s.names.insert n i }
  return i

partial def exLevel (l : Level) : ExportM Nat := do
  if let some i := (← get).levels[l]? then return i
  let body ← match l with
    | .succ a => do pure [("succ", toJson (← exLevel a))]
    | .max a b => do pure [("max", toJson [← exLevel a, ← exLevel b])]
    | .imax a b => do pure [("imax", toJson [← exLevel a, ← exLevel b])]
    | .param n => do pure [("param", toJson (← exName n))]
    | .zero | .mvar _ => pure []
  let i ← exFresh fun i => Json.mkObj (("il", toJson i) :: body)
  modify fun s => { s with levels := s.levels.insert l i }
  return i

def binderInfoName : BinderInfo → String
  | .default => "default" | .implicit => "implicit" | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

/-- `e` as lean4export writes it: metadata dropped, constants named as the reader's map says. -/
partial def exExpr (e : Expr) : ExportM Nat := do
  if let .mdata _ b := e then return ← exExpr b
  if let some i := (← get).exprs[e]? then return i
  let body : String × Json ← match e with
    | .bvar k => pure ("bvar", toJson k)
    | .sort l => do pure ("sort", toJson (← exLevel l))
    | .const n us => do
      let n ← exName ((← read) n)
      pure ("const", Json.mkObj [("name", n), ("us", toJson (← us.mapM exLevel))])
    | .app f a => do pure ("app", Json.mkObj [("arg", ← exExpr a), ("fn", ← exExpr f)])
    | .lam n t b bi => do
      pure ("lam", Json.mkObj [("binderInfo", binderInfoName bi), ("body", ← exExpr b), ("name", ← exName n), ("type", ← exExpr t)])
    | .forallE n t b bi => do
      pure ("forallE", Json.mkObj [("binderInfo", binderInfoName bi), ("body", ← exExpr b), ("name", ← exName n), ("type", ← exExpr t)])
    | .letE n t v b nd => do
      pure ("letE", Json.mkObj [("body", ← exExpr b), ("name", ← exName n), ("nondep", nd), ("type", ← exExpr t), ("value", ← exExpr v)])
    | .proj s k b => do pure ("proj", Json.mkObj [("idx", k), ("struct", ← exExpr b), ("typeName", ← exName s)])
    | .lit (.natVal k) => pure ("natVal", toJson (toString k))
    | .lit (.strVal str) => pure ("strVal", toJson str)
    | _ => pure ("unexported", toJson (toString e))
  let i ← exFresh fun i => Json.mkObj [("ie", toJson i), body]
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

/-- The record of constant `ci`, named as the reader's map says. Constants of other kinds than a definition,
theorem, opaque or axiom are named, not written. -/
def exConstant (ci : ConstantInfo) : ExportM Unit := do
  let ren ← read
  let n ← exName (ren ci.name)
  let ps := toJson (← ci.levelParams.mapM exName)
  let ty ← exExpr ci.type
  let all := fun (ns : List Name) => do return toJson (← ns.mapM (exName ∘ ren))
  let record ← match ci with
    | .defnInfo v => do
      let hints : Json := match v.hints with
        | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => Json.mkObj [("regular", toJson h.toNat)]
      let safety := match v.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
      pure (Json.mkObj [("def", Json.mkObj [("name", n), ("levelParams", ps), ("type", ty), ("value", ← exExpr v.value),
        ("hints", hints), ("safety", safety), ("all", ← all v.all)])])
    | .thmInfo v => do
      pure (Json.mkObj [("thm", Json.mkObj [("name", n), ("levelParams", ps), ("type", ty), ("value", ← exExpr v.value), ("all", ← all v.all)])])
    | .opaqueInfo v => do
      pure (Json.mkObj [("opaque", Json.mkObj [("name", n), ("levelParams", ps), ("type", ty), ("value", ← exExpr v.value),
        ("isUnsafe", v.isUnsafe), ("all", ← all v.all)])])
    | .axiomInfo v => pure (Json.mkObj [("axiom", Json.mkObj [("name", n), ("levelParams", ps), ("type", ty), ("isUnsafe", v.isUnsafe)])])
    | _ => pure (Json.mkObj [("unexported", toString ci.name)])
  modify fun s => { s with out := s.out.push record }

/-- The lean4export records of the constants `cs` of `env` (in dependency order), numbered from 1 and each
defining the names, levels and terms it uses first, the constants named as `ren` says. -/
def exportConstants (env : Environment) (ren : Name → Name) (cs : Array Name) : Array Json :=
  let act : ExportM Unit := cs.forM fun c => do if let some ci := env.find? c then exConstant ci
  ((act.run ren).run {}).2.out

def replayOne (env : Environment) (opts : Options) (line : Json) : IO Json := do
  let ofJ {α} (r : Except String α) : IO α := IO.ofExcept (r.mapError IO.userError)
  let name ← ofJ <| nameFromJson (← ofJ <| line.getObjVal? "name")
  let module := (← ofJ <| line.getObjValAs? String "module").toName
  let preamble ← ofJ <| (← ofJ <| (← ofJ <| line.getObjVal? "preamble").getArr?).mapM stxFromJson
  let decl ← ofJ <| stxFromJson (← ofJ <| line.getObjVal? "decl")
  let features ← ofJ <| (← ofJ <| line.getObjVal? "features").getArr?
  let recursive := features.any fun f => match f.getStr? with
    | .ok k => ["structural", "wf", "partial fixpoint", "partial"].contains k
    | .error _ => false
  let suffix := "_leapReplay"
  let env := env.setMainModule module
  let ctx : Command.Context := { fileName := "<replay>", fileMap := default, snap? := none, cancelTk? := none }
  let act : CommandElabM Json := do
    for cmd in preamble do
      try elabCommand cmd catch _ => pure ()
    let before := localConstants (← getEnv)
    let errs := errorCount (← get).messages
    let i₀ ← Leap.instructions
    let instName := match privateToUserName name with
      | .str _ s => s
      | _ => "inst"
    -- The build elaborates a declaration before it and the module's later declarations exist: the original and the
    -- instances the module declares from its position on are no instances the replay finds.
    let env₀ ← getEnv
    let later ← match env₀.getModuleIdx? module, ← findDeclarationRanges? name with
      | some mod, some r =>
        env₀.header.moduleData[mod.toNat]!.constNames.filterM fun n => do
          if !(Meta.instanceExtension.getState env₀).instanceNames.contains n then return false
          return match ← findDeclarationRanges? n with
            | some r' => r'.range.pos.line > r.range.pos.line ||
                (r'.range.pos.line == r.range.pos.line && r'.range.pos.column >= r.range.pos.column)
            | none => false
      | _, _ => pure #[]
    modifyEnv fun env => Meta.instanceExtension.modifyState env fun s => (later.push name).foldl (·.eraseCore ·) s
    elabCommand (forReplay decl suffix recursive instName)
    let i₁ ← Leap.instructions
    let result (ok : Bool) (reason : String) (kernel : Json := Json.null) (more : List (String × Json) := []) : Json :=
      Json.mkObj ([("name", nameToJson name), ("ok", ok), ("reason", reason), ("instructions", i₁ - i₀),
        ("kernelError", kernel), ("laterInstances", toJson (later.map nameToJson))] ++ more)
    if errorCount (← get).messages != errs then
      let msg := (← get).messages.toList.find? (·.severity == .error)
      return result false s!"error: {← match msg with | some m => m.toString | none => pure ""}"
    let env ← getEnv
    let added := (localConstants env).toList.filter (!before.contains ·)
    -- The replayed target: the original's name with the suffix, or the anonymous instance.
    let renamed := added.filter fun n => match privateToUserName n with
      | .str _ s => s.endsWith suffix && !(privateToUserName n).isInternal
      | _ => false
    let r? := match renamed with
      | [r] => some r
      | rs => rs.find? fun r => dropSuffix suffix (privateToUserName r) == privateToUserName name
    let some r := r? | return result false "no replayed constant"
    let some orig := env.find? name | return result false "original not found"
    let some rep := env.find? r | return result false "replayed constant not found"
    if orig.levelParams != rep.levelParams then return result false "universe parameters differ"
    -- The replayed constants under the original's names, where the original has them.
    let ren (n : Name) : Option Name :=
      if n == r then some name
      else if added.contains n then
        let m := dropSuffix suffix n
        if env.contains m then some m else none
      else none
    let rn (e : Expr) : Expr := e.replace fun
      | .const n us => (ren n).map (.const · us)
      | _ => none
    let same ← liftTermElabM do
      let eq (a b : Expr) : MetaM Bool := do return a == b || (← Meta.isDefEq a b)
      let typeEq ← eq orig.type (rn rep.type)
      match orig.value?, rep.value?, orig matches .thmInfo _ with
      | some v, some w, false => return typeEq && (← eq v (rn w))
      | _, _, _ => return typeEq
    -- The kernel check of the constants the replay added, untimed (`debug.skipKernelTC` skips it
    -- while elaborating).
    let kernel ← kernelCheck env (depOrder env added)
    -- The replay's auxiliary constants under the original's names (the suffix dropped, the target as the
    -- original), the reference the gate compares a stack's with.
    let back (n : Name) : Name := if n == r then name else if added.contains n then dropSuffix suffix n else n
    let aux := (depOrder env added).filter (· != r)
    let replayAux := exportConstants env back aux
    -- The auxiliary names of the replay and of the original build: the constants under the names the command
    -- declares, but reserved ones (equation lemmas and the like, which other commands realize on demand).
    let declared := renamed.map back
    let under (n : Name) := declared.any fun d => (privateToUserName d).isPrefixOf (privateToUserName n) && n != d
    let mine := (aux.map back).toList.filter fun n => under n && !isReservedName env n
    let some mod := env.getModuleIdx? module | return result false "module not found"
    let original := (env.header.moduleData[mod.toNat]!.constNames.toList).filter fun n => under n && !isReservedName env n
    let replayOnly := mine.filter (!original.contains ·)
    let originalOnly := original.filter (!mine.contains ·)
    let divergence : Json := if replayOnly.isEmpty && originalOnly.isEmpty then Json.null else
      Json.mkObj [("replayOnly", toJson (replayOnly.map nameToJson)), ("originalOnly", toJson (originalOnly.map nameToJson))]
    return result same (if same then "" else "not definitionally equal") (toJson kernel)
      [("replayAux", toJson replayAux), ("auxDivergence", divergence)]
  match ← (act ctx |>.run (Command.mkState env {} opts)).toBaseIO with
  | .ok (j, _) => return j
  | .error e => return Json.mkObj [("name", nameToJson name), ("ok", false),
      ("reason", s!"exception: {← e.toMessageData.toString}"), ("instructions", (0 : Nat))]

/-- Elaborates, untimed, a small theorem whose proof synthesizes instances and runs `simp`: the
first command a process elaborates also pays for what Lean sets up on first use, which the
declarations replayed after it should not carry. -/
def warmUp (env : Environment) (opts : Options) : IO Unit := do
  let ctx : Command.Context := { fileName := "<warm-up>", fileMap := default, snap? := none, cancelTk? := none }
  let act : CommandElabM Unit := do
    let some stx := (Parser.runParserCategory (← getEnv) `command
      "example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]").toOption | return
    elabCommand stx
  discard <| (act ctx |>.run (Command.mkState env {} opts)).toBaseIO

def replay (projectOpts : Options) (corpus out : System.FilePath) (imports : Array Import)
    (level := OLeanLevel.private) : IO Unit := do
  let opts := projectOpts.setBool `Elab.async false |>.setBool `debug.skipKernelTC true
  -- The declarations are of `module` files, whose elaboration names a theorem's auxiliary definitions privately:
  -- the environment is a module's at every level, importing every module of MODULE...'s closure publicly, so that
  -- each declaration sees all of them as a build of its own file sees its imports.
  let imports := imports.map ({ · with isExported := true })
  let env ← withImporting do
    let (_, s) ← importModulesCore imports (globalLevel := level) |>.run
    finalizeImport s.markAllExported imports opts (leakEnv := false) (loadExts := true) (level := level) (isModule := true)
  warmUp env opts
  let h ← IO.FS.Handle.mk out .write
  for line in (← IO.FS.lines corpus) do
    if line.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line |>.mapError IO.userError)
    h.putStrLn (← replayOne env opts j).compress
    h.flush

/-! ## Elaboration metadata -/

def keyToString : Meta.DiscrTree.Key → String
  | .const n a => s!"const:{n.toStringWithSep "." true}:{a}"
  | .fvar .. => "fvar"
  | .lit (.natVal v) => s!"lit:{v}"
  | .lit (.strVal v) => s!"lit:{v.quote}"
  | .star => "*"
  | .other => "other"
  | .arrow => "arrow"
  | .proj s i n => s!"proj:{s.toStringWithSep "." true}:{i}:{n}"

def optName : Option Name → Json
  | some n => nameToJson n
  | none => Json.null

def scopeOf {α} : ScopedEnvExtension.Entry α → Json × α
  | .global a => (Json.null, a)
  | .scoped ns a => (nameToJson ns, a)

def reducibilityToString : ReducibilityStatus → String
  | .reducible => "reducible"
  | .semireducible => "semireducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible"
  | .instanceReducible => "instanceReducible"

def binderInfoToString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def sortedNames (ns : Array Name) : Array Name :=
  ns.qsort Name.lt

/-- Writes one JSON object per line, keys in the given order, the first naming the record kind,
and counts records per kind. -/
structure MetaOut where
  h : IO.FS.Handle
  counts : IO.Ref (Std.HashMap String Nat)

def MetaOut.emit (o : MetaOut) (fields : List (String × Json)) : IO Unit := do
  let kind := fields.head!.1
  let body := ",".intercalate (fields.map fun (k, v) => s!"{(Json.str k).compress}:{v.compress}")
  o.h.putStrLn s!"\{{body}}"
  o.counts.modify (·.alter kind (some <| ·.getD 0 + 1))

/-- The reducibility status `n`'s own module gives it (`getReducibilityStatusCore` without the overrides of
later modules, which `emitModuleEntries` writes where they are made). -/
def declaredReducibilityStatus (env : Environment) (n : Name) : ReducibilityStatus :=
  match env.getModuleIdxFor? n with
  | some i =>
    match (reducibilityCoreExt.getModuleEntries env i).binSearch (n, .semireducible) (fun a b => Name.quickLt a.1 b.1) with
    | some (_, status) => status
    | none => .semireducible
  | none => (reducibilityCoreExt.getState (asyncDecl := n) env).find? n |>.getD .semireducible

def emitConstant (o : MetaOut) (n : Name) : CoreM Unit := do
  let env ← getEnv
  let j := nameToJson n
  let status := declaredReducibilityStatus env n
  if status != .semireducible then
    o.emit [("reducibility", j), ("status", reducibilityToString status), ("scope", Json.null)]
  if let some info := getStructureInfo? env n then
    let fields := info.fieldNames.filterMap fun f => getFieldInfo? env n f |>.map fun fi =>
      Json.mkObj [("name", nameToJson f), ("projFn", nameToJson fi.projFn),
        ("subobject", optName fi.subobject?), ("binderInfo", binderInfoToString fi.binderInfo),
        ("default", optName (getDefaultFnForField? env n f)),
        ("inheritedDefault", optName ((getEffectiveDefaultFnForField? env n f).filter
          (some · != getDefaultFnForField? env n f))),
        ("autoParam", optName (getAutoParamFnForField? env n f))]
    let parents := info.parentInfo.map fun p => Json.mkObj [("structName", nameToJson p.structName),
      ("subobject", p.subobject), ("projFn", nameToJson p.projFn)]
    let order ← getStructureResolutionOrder n
    o.emit [("structure", j), ("fieldNames", Json.arr (info.fieldNames.map nameToJson)),
      ("fields", Json.arr fields), ("parents", Json.arr parents),
      ("resolutionOrder", Json.arr (order.map nameToJson))]
  if let some p := env.getAuxParentProjectionInfo? n then
    o.emit [("auxParentProjection", j), ("nparams", p.numParams), ("fromClass", p.fromClass)]
  if let some p := env.getProjectionFnInfo? n then
    o.emit [("projection", j), ("ctor", nameToJson p.ctorName), ("nparams", p.numParams),
      ("i", p.i), ("fromClass", p.fromClass)]
  if let some m := Meta.getMatcherInfoCore? env n then
    let overlaps := (m.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (i, s) =>
      Json.arr #[i, Json.arr ((s.toArray.qsort (· < ·)).map toJson)]
    o.emit [("matcher", j), ("numParams", m.numParams), ("numDiscrs", m.numDiscrs),
      ("altNumParams", toJson m.altNumParams),
      ("altInfos", Json.arr (m.altInfos.map fun a => Json.mkObj [("numFields", a.numFields),
        ("numOverlaps", a.numOverlaps), ("hasUnitThunk", a.hasUnitThunk)])),
      ("uElimPos", toJson m.uElimPos?),
      ("discrInfos", Json.arr (m.discrInfos.map fun d => Json.mkObj [("hName", optName d.hName?)])),
      ("overlaps", Json.arr overlaps)]
  if let some s := Meta.getSparseCasesOnInfoCore env n then
    o.emit [("sparseCasesOn", j), ("indName", nameToJson s.indName), ("majorPos", s.majorPos),
      ("arity", s.arity), ("ctors", Json.arr (s.insterestingCtors.map nameToJson))]
  else if isSparseCasesOn env n then o.emit [("ctorElim", j)]
  if Elab.Term.elabAsElim.hasTag env n then o.emit [("elabAsElim", j)]
  if Elab.Term.elabWithoutExpectedTypeAttr.hasTag env n then o.emit [("elabWithoutExpectedType", j)]
  if Meta.coeDeclAttr.hasTag env n then o.emit [("coeDecl", j)]
  if isProtected env n then o.emit [("protected", j)]
  if defeqAttr.hasTag env n then o.emit [("defeq", j)]
  if backwardDefeqAttr.hasTag env n then o.emit [("backwardDefeq", j)]
  if isAuxRecursor env n then o.emit [("auxRecursor", j)]
  if Meta.isMatcherLikeCore env n then o.emit [("matcherLike", j)]
  if Meta.completionBlackListExt.isTagged env n then o.emit [("completionBlackList", j)]
  if isMarkedMeta env n then o.emit [("meta", j)]
  if isNoncomputable env n then o.emit [("noncomputable", j)]
  if hasMatchPatternAttribute env n then o.emit [("matchPattern", j)]
  if let some info := noConfusionExt.find? env n then
    o.emit <| ("noConfusion", j) :: match info with
      | .regular arity lhs rhs => [("arity", toJson arity), ("lhs", toJson lhs), ("rhs", toJson rhs)]
      | .perCtor arity fields => [("arity", toJson arity), ("fields", toJson fields)]
  if let some info := Elab.Structural.eqnInfoExt.find? env n then
    o.emit [("structuralRec", j), ("recArgPos", info.recArgPos)]
  if (Elab.WF.eqnInfoExt.find? env n).isSome then o.emit [("wfRec", j)]
  if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then o.emit [("partialFixpoint", j)]
  -- A theorem whose statement has `no_index` annotations, which the kernel export drops: the keys
  -- of the simp theorems `simp [n]` and `simp [← n]` make of it.
  if let some (.thmInfo t) := env.find? n then
    if (t.type.find? Meta.DiscrTree.hasNoindexAnnotation).isSome then
      for inv in [false, true] do
        let thms? ← try some <$> (Meta.mkSimpTheoremFromConst n (inv := inv)).run' catch _ => pure none
        if let some thms := thms? then
          o.emit [("noIndex", j), ("inv", toJson inv),
            ("keys", Json.arr (thms.map fun t => toJson (t.keys.map keyToString)))]

/-- The `@[method_specs]` entries of module `i`, from the private `methodSpecsAttr` found by name. -/
unsafe def methodSpecsEntriesImpl (env : Environment) (i : ModuleIdx) : IO (Array (Name × MethodSpecsAttrData)) := do
  let name := Name.mkNum `_private.Lean.Meta.MethodSpecs 0 ++ `Lean.methodSpecsAttr
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == name)
    | throw <| IO.userError s!"no extension {name}"
  return (ext.getModuleEntries env i).map fun e => unsafeCast e

@[implemented_by methodSpecsEntriesImpl]
opaque methodSpecsEntries (env : Environment) (i : ModuleIdx) : IO (Array (Name × MethodSpecsAttrData))

/-- Entries that a module adds to extensions, in the order the module adds them. -/
def emitModuleEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  -- The module's additional import dependencies (`extraModUses`), which its private data level holds.
  for e in getExtraModUses env i do
    o.emit [("extraModUse", nameToJson e.module), ("exported", toJson e.isExported), ("meta", toJson e.isMeta)]
  -- The attributes the module gave other modules' declarations (`indirectModUseExt`).
  for e in getIndirectModUses env i do
    o.emit [("indirectModUse", nameToJson e.declName), ("kind", Json.str e.kind)]
  -- A declaration's source ranges (`addDeclarationRanges`): line, column and UTF-16 column of the start and the end.
  let rangeJson (r : DeclarationRange) : Json :=
    toJson [r.pos.line, r.pos.column, r.charUtf16, r.endPos.line, r.endPos.column, r.endCharUtf16]
  for (decl, r) in declRangeExt.toPersistentEnvExtension.getModuleEntries env i (level := .server) do
    o.emit [("declRanges", nameToJson decl), ("range", rangeJson r.range), ("selection", rangeJson r.selectionRange)]
  for e in Meta.instanceExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    let some n := e.globalName? | continue
    -- The class is the head of the instance's type after `forallMetaTelescopeReducing` and
    -- `whnfR`, which is the first discrimination tree key.
    let cls := match (e.keys[0]? : Option Meta.DiscrTree.Key) with | some (.const c _) => nameToJson c | _ => Json.null
    o.emit [("instance", nameToJson n), ("class", cls), ("priority", e.priority),
      ("synthOrder", toJson e.synthOrder), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in PersistentEnvExtension.getModuleEntries Meta.defaultInstanceExtension env i do
    o.emit [("defaultInstance", nameToJson e.instanceName), ("class", nameToJson e.className),
      ("priority", e.priority)]
  for e in PersistentEnvExtension.getModuleEntries classExtension env i do
    o.emit [("class", nameToJson e.name), ("outParams", toJson e.outParams),
      ("outLevelParams", toJson e.outLevelParams)]
  for e in reducibilityExtraExt.ext.getModuleEntries env i do
    let (scope, (n, status)) := scopeOf e
    o.emit [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", scope)]
  for e in Meta.coeExt.ext.getModuleEntries env i do
    let (scope, (n, info)) := scopeOf e
    let type := match info.type with | .coe => "coe" | .coeFun => "coeFun" | .coeSort => "coeSort"
    o.emit [("coe", nameToJson n), ("type", type), ("numArgs", info.numArgs),
      ("coercee", info.coercee), ("scope", scope)]
  for e in Meta.unificationHintExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("unificationHint", nameToJson e.val), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in PersistentEnvExtension.getModuleEntries Elab.deprecatedArgExt env i do
    o.emit [("deprecatedArg", nameToJson e.declName), ("oldArg", nameToJson e.oldArg),
      ("newArg", optName e.newArg?)]
  for e in Meta.customEliminatorExt.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("customEliminator", nameToJson e.elimName), ("induction", toJson e.induction),
      ("typeNames", Json.arr (e.typeNames.map nameToJson)), ("scope", scope)]
  for e in Meta.Ext.extExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("ext", nameToJson e.declName), ("priority", e.priority),
      ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]
  for e in Meta.congrExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("congr", nameToJson e.theoremName), ("fun", nameToJson e.funName),
      ("hyps", toJson e.hypothesesPos), ("priority", e.priority), ("scope", scope)]
  for (n, kinds) in Meta.congrKindsExt.getModuleEntries env i do
    let kinds := kinds.map fun k => match k with
      | .fixed => "fixed"
      | .fixedNoParam => "fixedNoParam"
      | .eq => "eq"
      | .cast => "cast"
      | .heq => "heq"
      | .subsingletonInst => "subsingletonInst"
    o.emit [("congrKinds", nameToJson n), ("kinds", toJson kinds)]
  for n in Meta.recExt.getModuleEntries env i do
    o.emit [("recursive", nameToJson n)]
  for (n, info) in Meta.funIndInfoExt.getModuleEntries env i do
    let params := info.params.map fun k => match k with
      | .dropped => "dropped"
      | .param => "param"
      | .target => "target"
    o.emit [("funIndInfo", nameToJson n), ("funName", nameToJson info.funName),
      ("levelMask", toJson info.levelMask), ("params", toJson params)]
  for (n, info) in ← methodSpecsEntries env i do
    o.emit [("methodSpecs", nameToJson n), ("class", nameToJson info.clsName),
      ("privateSpecs", toJson info.privateSpecs)]
  for e in Meta.Rfl.reflExt.ext.getModuleEntries env i do
    let (scope, (decl, keys)) := scopeOf e
    o.emit [("refl", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  for e in Meta.Monotonicity.monotoneExt.ext.getModuleEntries env i do
    let (scope, (decl, keys)) := scopeOf e
    o.emit [("partialFixpointMonotone", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  let keyed := Elab.Term.termElabAttribute.ext.ext.getModuleEntries env i |>.map (("termElab", ·))
    |>.append (Elab.macroAttribute.ext.ext.getModuleEntries env i |>.map (("macro", ·)))
  for (kind, e) in keyed do
    let (scope, e) := scopeOf e
    o.emit [(kind, nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)]

/-- A module's entries of every simp set and simproc set, sets in name order. -/
def emitSimpEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let sets := (← Meta.simpExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  -- `norm_cast`'s three simp sets, which are not simp attributes.
  let normCast := #[(`Lean.Meta.NormCast.normCastExt.up, Meta.NormCast.normCastExt.up),
    (`Lean.Meta.NormCast.normCastExt.down, Meta.NormCast.normCastExt.down),
    (`Lean.Meta.NormCast.normCastExt.squash, Meta.NormCast.normCastExt.squash)]
  -- `grind`'s normalizer (`@[grind norm]`, `@[grind unfold]`), which is not a simp attribute either.
  let grindNorm := #[(`Lean.Meta.Grind.normExt, Meta.Grind.normExt)]
  for (attr, ext) in sets ++ normCast ++ grindNorm do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      match e with
      | .thm t =>
        let (n, inv) := match t.origin with
          | .decl n _ inv => (nameToJson n, inv)
          | _ => (Json.null, false)
        -- The proof is the declaration itself, or the auxiliary lemma its preprocessing produced
        -- (an equation from a non-equation, `←`, a conjunct).
        let proof := match t.proof with
          | .const p _ => nameToJson p
          | _ => Json.null
        o.emit [("simp", nameToJson attr), ("thm", n), ("proof", proof),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("inv", toJson inv),
          ("keys", toJson (t.keys.map keyToString)), ("priority", t.priority), ("post", toJson t.post),
          ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope)]
      | .toUnfold n => o.emit [("simp", nameToJson attr), ("unfold", nameToJson n), ("scope", scope)]
      | .toUnfoldThms n thms =>
        o.emit [("simp", nameToJson attr), ("unfoldThms", nameToJson n),
          ("thms", Json.arr (thms.map nameToJson)), ("scope", scope)]
  let procs := (← Meta.Simp.simprocExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (attr, ext) in procs do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      o.emit [("simproc", nameToJson e.declName), ("set", nameToJson attr), ("post", toJson e.post),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]

/-- A universe level of a `grind` record. -/
partial def levelJson : Level → Json
  | .zero => "zero"
  | .succ l => Json.mkObj [("succ", levelJson l)]
  | .max a b => Json.mkObj [("max", Json.arr #[levelJson a, levelJson b])]
  | .imax a b => Json.mkObj [("imax", Json.arr #[levelJson a, levelJson b])]
  | .param n => Json.mkObj [("param", nameToJson n)]
  | .mvar _ => Json.mkObj [("mvar", Json.null)]

/-- A term of a `grind` record: bound variables as indices, no binder names, metadata keys and primitive value types retained. -/
partial def exprJson : Expr → Json
  | .bvar i => Json.mkObj [("bvar", i)]
  | .sort u => Json.mkObj [("sort", levelJson u)]
  | .const n us => Json.mkObj [("const", nameToJson n), ("us", Json.arr (us.toArray.map levelJson))]
  | .app f a => Json.mkObj [("app", Json.arr #[exprJson f, exprJson a])]
  | .lam _ t b bi => Json.mkObj [("lam", Json.arr #[exprJson t, exprJson b, binderInfoToString bi])]
  | .forallE _ t b bi => Json.mkObj [("forallE", Json.arr #[exprJson t, exprJson b, binderInfoToString bi])]
  | .letE _ t v b _ => Json.mkObj [("letE", Json.arr #[exprJson t, exprJson v, exprJson b])]
  | .lit (.natVal k) => Json.mkObj [("natVal", toString k)]
  | .lit (.strVal s) => Json.mkObj [("strVal", s)]
  | .mdata d e =>
    let data := d.entries.toArray.map fun (k, v) =>
      let v := match v with
        | .ofString s => Json.mkObj [("string", toJson s)]
        | .ofBool b => Json.mkObj [("bool", toJson b)]
        | .ofName n => Json.mkObj [("name", nameToJson n)]
        | .ofNat n => Json.mkObj [("nat", toJson (toString n))]
        | .ofInt n => Json.mkObj [("int", toJson (toString n))]
        | .ofSyntax _ => Json.mkObj [("syntax", Json.null)]
      Json.arr #[nameToJson k, v]
    Json.mkObj [("mdata", exprJson e), ("data", Json.arr data)]
  | .proj s i e => Json.mkObj [("proj", Json.arr #[nameToJson s, i, exprJson e])]
  | .fvar _ => Json.mkObj [("fvar", Json.null)]
  | .mvar _ => Json.mkObj [("mvar", Json.null)]

def headJson : HeadIndex → Json
  | .const n => Json.mkObj [("const", nameToJson n)]
  | .proj s i => Json.mkObj [("proj", Json.arr #[nameToJson s, i])]
  | .lit (.natVal k) => Json.mkObj [("lit", toString k)]
  | .lit (.strVal s) => Json.mkObj [("lit", s)]
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort => "sort"
  | .lam => "lam"
  | .forallE => "forallE"

/-- The constant a theorem's proof is, as the simp records write it. -/
def proofConst : Expr → Json
  | .const p _ => nameToJson p
  | _ => Json.null

def originDecl : Meta.Grind.Origin → Json
  | .decl n => nameToJson n
  | _ => Json.null

def cnstrJson : Meta.Grind.EMatchTheoremConstraint → Json
  | .notDefEq lhs rhs => Json.mkObj [("notDefEq", Json.arr #[lhs, Json.mkObj [("levelNames", Json.arr (rhs.levelNames.map nameToJson)),
      ("numMVars", rhs.numMVars), ("expr", exprJson rhs.expr)]])]
  | .defEq lhs rhs => Json.mkObj [("defEq", Json.arr #[lhs, Json.mkObj [("levelNames", Json.arr (rhs.levelNames.map nameToJson)),
      ("numMVars", rhs.numMVars), ("expr", exprJson rhs.expr)]])]
  | .sizeLt lhs n => Json.mkObj [("sizeLt", Json.arr #[lhs, n])]
  | .depthLt lhs n => Json.mkObj [("depthLt", Json.arr #[lhs, n])]
  | .genLt n => Json.mkObj [("genLt", n)]
  | .isGround i => Json.mkObj [("isGround", i)]
  | .isValue i strict => Json.mkObj [("isValue", Json.arr #[i, toJson strict])]
  | .notValue i strict => Json.mkObj [("notValue", Json.arr #[i, toJson strict])]
  | .maxInsts n => Json.mkObj [("maxInsts", n)]
  | .guard e => Json.mkObj [("guard", exprJson e)]
  | .check e => Json.mkObj [("check", exprJson e)]

/-- The symbol priority entries of module `i` (`@[grind symbol]`), from the private `symbolPrioExt` found by name. -/
unsafe def grindSymbolPriosImpl (env : Environment) (i : ModuleIdx) : IO (Array (Json × Name × Nat)) := do
  let exts ← persistentEnvExtensionsRef.get
  -- `symbolPrioExt` is private to `Lean.Meta.Tactic.Grind.EMatchTheorem`.
  let name := Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
    (Name.mkStr (Name.mkStr .anonymous "_private") "Lean") "Meta") "Tactic") "Grind") "EMatchTheorem") 0) "Lean") "Meta")
    "Grind") "symbolPrioExt"
  let some ext := exts.find? (·.name == name) | return #[]
  return (ext.getModuleEntries env i).map fun e =>
    let e : ScopedEnvExtension.Entry Meta.Grind.SymbolPriorityEntry := unsafeCast e
    let (scope, e) := scopeOf e
    (scope, e.declName, e.prio)

@[implemented_by grindSymbolPriosImpl]
opaque grindSymbolPrios (env : Environment) (i : ModuleIdx) : IO (Array (Json × Name × Nat))

/-- A module's entries of every `grind` attribute's extension (`grind`, `lia`, and those registered with
`register_grind_attr`), attributes in name order, and its `grind` symbol priorities. -/
def emitGrindEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let exts := (← Meta.Grind.extensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (attr, ext) in exts do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      let a := nameToJson attr
      match e with
      | .cases n eager => o.emit [("grind", a), ("cases", nameToJson n), ("eager", toJson eager), ("scope", scope)]
      | .ext n => o.emit [("grind", a), ("ext", nameToJson n), ("scope", scope)]
      | .funCC n => o.emit [("grind", a), ("funCC", nameToJson n), ("scope", scope)]
      | .inj t => o.emit [("grind", a), ("inj", originDecl t.origin), ("proof", proofConst t.proof),
          ("symbols", Json.arr (t.symbols.toArray.map headJson)), ("levelParams", Json.arr (t.levelParams.map nameToJson)),
          ("scope", scope)]
      | .ematch t => o.emit [("grind", a), ("ematch", originDecl t.origin), ("proof", proofConst t.proof), ("kind", t.kind.toAttributeCore),
          ("minIndexable", toJson t.minIndexable), ("numParams", t.numParams),
          ("patterns", Json.arr (t.patterns.toArray.map exprJson)), ("symbols", Json.arr (t.symbols.toArray.map headJson)),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("cnstrs", Json.arr (t.cnstrs.toArray.map cnstrJson)),
          ("scope", scope)]
  for (scope, n, prio) in ← grindSymbolPrios env i do
    o.emit [("grindSymbolPrio", nameToJson n), ("prio", prio), ("scope", scope)]

/-- The simprocs built into Lean's default simp set. -/
def emitBuiltinSimprocs (o : MetaOut) : IO Unit := do
  let s ← Meta.Simp.builtinSimprocsRef.get
  for e in s.pre.values ++ s.post.values do
    o.emit [("simproc", nameToJson e.declName), ("set", nameToJson `simp), ("builtin", toJson true),
      ("post", toJson e.post), ("keys", toJson (e.keys.map keyToString)), ("scope", Json.null)]

/-- The name Lean's private `namespacesExt` registers its module entries under. -/
def namespacesExtName : Name := Name.mkStr (Name.mkStr (Name.mkNum `_private.Lean.Namespace 0) "Lean") "namespacesExt"

/-- The namespaces module `i` registers: its module entries of Lean's private `namespacesExt`, read by name. -/
unsafe def namespaceEntriesImpl (env : Environment) (i : Nat) : Array Name :=
  match env.header.moduleData[i]!.entries.find? (·.1 == namespacesExtName) with
  | some (_, es) => es.map unsafeCast
  | none => #[]

@[implemented_by namespaceEntriesImpl]
opaque namespaceEntries (env : Environment) (i : Nat) : Array Name

/--
Writes the elaboration data of `modules`' import closure to `dir`: `head.jsonl` (Lean's builtin simprocs),
`i.jsonl` for the `i`-th module in import order (whose names `modules.txt` lists) with its entries,
constants, aliases and namespaces; of the modules `only?` names if given. Read in that order, the files are the
data of the environment, and the data a module sees is that of the modules it imports.
-/
def exportMeta (dir : System.FilePath) (modules : List Name) (only? : Option (List Name)) : IO Unit := do
  let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true)
  -- A module records entries only for extensions it has entries of; Init.Prelude has namespaces.
  unless env.header.moduleData.any (·.entries.any (·.1 == namespacesExtName)) do
    throw <| IO.userError s!"no module has entries of {namespacesExtName}: the extension was renamed"
  IO.FS.createDirAll dir
  let names := env.header.moduleNames
  IO.FS.writeFile (dir / "modules.txt") (String.join (names.toList.map (s!"{·}\n")))
  let counts ← IO.mkRef {}
  let file (f : String) : IO MetaOut := return { h := ← IO.FS.Handle.mk (dir / f) .write, counts }
  let o ← file "head.jsonl"
  emitBuiltinSimprocs o
  o.h.flush
  let act : CoreM Unit := do
    for i in [0:names.size] do
      if only?.any (!·.contains names[i]!) then continue
      let o ← file s!"{i}.jsonl"
      emitModuleEntries o env i
      emitSimpEntries o env i
      emitGrindEntries o env i
      for n in env.header.moduleData[i]!.constNames do
        emitConstant o n
      for (a, t) in aliasExtension.getModuleEntries env i do
        o.emit [("alias", nameToJson a), ("target", nameToJson t)]
      for n in namespaceEntries env i do
        -- The anonymous namespace is needed by `open _root_ renaming …`.
        o.emit [("namespace", nameToJson n)]
      o.h.flush
  discard <| act.toIO { fileName := "<meta>", fileMap := default, options := {}, maxHeartbeats := 0 }
    { env }
  for (k, c) in (← counts.get).toArray.qsort (·.1 < ·.1) do
    IO.eprintln s!"{k}: {c}"

end TermElab

/-- The project's Lean options, given as leading `-Dname=value` arguments as to `lean`. -/
def parseOptions : List String → Options × List String
  | arg :: rest =>
    if arg.startsWith "-D" then
      let (opts, rest) := parseOptions rest
      match (arg.drop 2).toString.splitOn "=" with
      | [k, "true"] => (opts.setBool k.toName true, rest)
      | [k, "false"] => (opts.setBool k.toName false, rest)
      | [k, v] => match v.toNat? with
        | some n => (opts.set k.toName n, rest)
        | none => (opts.set k.toName v, rest)
      | _ => (opts, rest)
    else ({}, arg :: rest)
  | [] => ({}, [])

unsafe def main (args : List String) : IO UInt32 := do
  let (opts, args) := parseOptions args
  match args with
  | ["extract", module, file, out] => do
    enableInitializersExecution
    TermElab.extract opts module.toName file out
    return 0
  | ["survey", module, file, out] => do
    enableInitializersExecution
    TermElab.survey opts module.toName file out
    return 0
  | ["census", module, file, out] => do
    enableInitializersExecution
    TermElab.census opts module.toName file out
    return 0
  | "replay" :: corpus :: out :: modules => do
    enableInitializersExecution
    TermElab.replay opts corpus out (modules.toArray.map ({ module := ·.toName }))
    return 0
  | ["replay-module", corpus, out, module] => do
    enableInitializersExecution
    -- What a build of `module` sees: its own declarations in full, its imports as its header gives them.
    TermElab.replay opts corpus out #[{ module := module.toName, importAll := true }] (level := .exported)
    return 0
  | "meta" :: out :: args => do
    enableInitializersExecution
    let (modules, only) := args.span (· != "--")
    TermElab.exportMeta out (modules.map String.toName) (only.tail?.map (·.map String.toName))
    return 0
  | _ => do
    IO.eprintln "usage: TermElab.lean [-Dname=value...] (extract MODULE FILE OUT | survey MODULE FILE OUT | census MODULE FILE OUT | replay CORPUS OUT MODULE... | replay-module CORPUS OUT MODULE | meta OUT_DIR MODULE... [-- MODULE...])"
    return 2
