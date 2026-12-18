/-
`lean --run ParseExport.lean OUT MODULE...`: the parser state leap's parser loads (../file-build.md). OUT gets
one JSON line with the builtin state (the tokens, categories and parsers Lean's own initialization registers,
which leap's parser rebuilds from the initializers that register them and checks against), then one line per module of the import closure of
MODULE... with its direct imports (whether each is exported, `import all`, `meta`) and its parser-extension entries: tokens, node kinds, categories with their declaration and
leading-identifier behavior, and parsers by declaration name with category and priority, each global or scoped
to a namespace. The parsers themselves are the declarations' values, read from the environment export.
-/
import Lean
open Lean Parser

def nameJ (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def behaviorStr : LeadingIdentBehavior → String
  | .default => "default" | .symbol => "symbol" | .both => "both"

def oleanJ : ParserExtension.OLeanEntry → List (String × Json)
  | .token t => [("token", t)]
  | .kind k => [("kind", nameJ k)]
  | .category c d b => [("category", nameJ c), ("decl", nameJ d), ("behavior", behaviorStr b)]
  | .parser c d _ _ p => [("parser", nameJ d), ("cat", nameJ c), ("prio", p)]

def entryJ : ScopedEnvExtension.Entry ParserExtension.OLeanEntry → Json
  | .global e => Json.mkObj (oleanJ e)
  | .scoped ns e => Json.mkObj (oleanJ e ++ [("scoped", nameJ ns)])

/-- A table entry: the declaration (the category kind among the parser's kinds) and its priority. -/
def entryJ' (cat : ParserCategory) (pp : Parser × Nat) : Json :=
  let ks := (pp.1.info.collectKinds {}).toList.filterMap fun (k, _) => if cat.kinds.contains k then some (nameJ k) else none
  Json.arr #[Json.arr ks.toArray, pp.2]

/-- A category's parsing tables in their order: the leading and trailing tables by token, then the
parsers without a first token. The order decides ties in `longestMatch`. -/
def tablesJ (cat : ParserCategory) : Json :=
  let t := cat.tables
  let tbl (m : TokenMap (Parser × Nat)) : Json :=
    Json.arr <| (m.toList.toArray.map fun (tk, ps) => Json.arr #[nameJ tk, Json.arr (ps.toArray.map (entryJ' cat))])
  Json.mkObj [("leadingTable", tbl t.leadingTable), ("leadingParsers", Json.arr (t.leadingParsers.toArray.map (entryJ' cat))),
    ("trailingTable", tbl t.trailingTable), ("trailingParsers", Json.arr (t.trailingParsers.toArray.map (entryJ' cat)))]

/-- The parser-registering calls Lean's initialization makes. -/
def registrations : List Name :=
  [``addBuiltinLeadingParser, ``addBuiltinTrailingParser, ``registerAlias, ``registerBuiltinParserAttribute,
    ``registerBuiltinNodeKind, ``registerBuiltinDynamicParserAttribute]

/-- The builtin initializers of `env`'s modules that register parsers, in initialization order: the modules
in import order, each module's initializers in declaration order. -/
def initsJ (env : Environment) : Json := Id.run do
  let mut out : Array Json := #[]
  for i in [0:env.header.moduleNames.size] do
    for (decl, initFn) in builtinInitAttr.ext.getModuleEntries env i do
      let d := if initFn.isAnonymous then decl else initFn
      if let some v := (env.find? d).bind (·.value?) then
        let used := v.getUsedConstants
        if registrations.any used.contains then
          out := out.push (nameJ d)
  return Json.arr out

/-- The builtin state: the tokens, node kinds and categories (with their parsing tables) Lean's own
initialization registers, which leap rebuilds from `inits` (the initializers of `lean`, an environment
importing `Lean`) and checks against. -/
def builtinJ (env lean : Environment) : Json := Id.run do
  let s := parserExtension.getState env
  let mut cats : Array Json := #[]
  for (c, cat) in s.categories.toList do
    cats := cats.push <| Json.mkObj [("cat", nameJ c), ("decl", nameJ cat.declName), ("behavior", behaviorStr cat.behavior), ("tables", tablesJ cat)]
  return Json.mkObj [("tokens", Json.arr (s.tokens.values.map Json.str)),
    ("kinds", Json.arr (s.kinds.toList.toArray.map (nameJ ·.1))), ("categories", Json.arr cats), ("inits", initsJ lean)]

def main (args : List String) : IO Unit := do
  let out :: mods := args | throw <| IO.userError "usage: ParseExport.lean OUT MODULE..."
  initSearchPath (← findSysroot)
  let h ← IO.FS.Handle.mk out .write
  let lean ← importModules #[{ module := `Lean }] {} (trustLevel := 1024)
  h.putStrLn <| Json.compress <| Json.mkObj [("builtin", builtinJ (← mkEmptyEnvironment) lean)]
  let env ← importModules (mods.toArray.map fun m => { module := m.toName : Import }) {} (trustLevel := 1024)
  for i in [0:env.header.moduleNames.size] do
    let es := parserExtension.ext.getModuleEntries env i
    let imports := env.header.moduleData[i]!.imports.map fun imp =>
      Json.mkObj [("module", nameJ imp.module), ("exported", imp.isExported), ("all", imp.importAll), ("meta", imp.isMeta)]
    h.putStrLn <| Json.compress <| Json.mkObj [("module", nameJ env.header.moduleNames[i]!), ("imports", Json.arr imports), ("entries", Json.arr (es.map entryJ))]
  h.flush
