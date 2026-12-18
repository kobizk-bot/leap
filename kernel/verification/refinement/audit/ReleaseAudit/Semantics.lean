import ReleaseAudit.Dependencies

open Lean Meta Elab Command

namespace ReleaseAudit

private local instance : Repr QuotKind := ⟨fun k _ => match k with
  | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"⟩

initialize claimRoots : EnvExtension (Array Name) ← registerEnvExtension (pure #[])
initialize conditionalRoots : EnvExtension NameSet ← registerEnvExtension (pure {})
initialize reachedRoots : EnvExtension (Option (Array Name)) ← registerEnvExtension (pure none)

/-- Postorder node numbers preserve sharing without depending on Lean's in-memory sharing.
A fresh numbering per declaration lets reviewers identify exactly which declarations changed. -/
private structure Terms where
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]

private partial def encode (e : Expr) : StateM Terms Nat := do
  if let .mdata _ body := e then return ← encode body
  if let some i := (← get).ids.get? e then return i
  let node ← match e with
    | .app f x => pure (toJson ("app", ← encode f, ← encode x))
    | .forallE n t b bi | .lam n t b bi =>
      pure (toJson (if e.isForall then "pi" else "lam", toString n.eraseMacroScopes,
        reprStr bi, ← encode t, ← encode b))
    | .letE n ty val body _ =>
      pure (toJson ("let", toString n.eraseMacroScopes, ← encode ty, ← encode val, ← encode body))
    | .proj n i x => pure (toJson ("proj", n, i, ← encode x))
    | .const n ls => pure (toJson ("const", n, ls.map reprStr))
    | .sort u => pure (toJson ("sort", reprStr u))
    | .bvar i => pure (toJson ("var", i))
    | .lit l => pure (toJson ("literal", reprStr l))
    | _ => panic! "expected a closed declaration"
  let i := (← get).nodes.size
  modify fun s => { ids := s.ids.insert e i, nodes := s.nodes.push node }
  return i

/-- Terms belonging to `ci`'s semantic contract (type, value for defs/opaques, recursor rules — never proof bodies). -/
def contractInfoTerms (ci : ConstantInfo) : List Expr :=
  ci.type :: match ci with
  | .defnInfo d => [d.value]
  | .opaqueInfo d => [d.value]
  | .recInfo r => r.rules.map (·.rhs)
  | _ => []

/-- Direct constant dependencies of `ci`'s semantic contract (terms plus inductive/recursor family members). -/
def contractDirectDeps (ci : ConstantInfo) : NameSet := Id.run do
  let mut deps := (contractInfoTerms ci).foldl (fun ds e => e.foldConsts ds fun n s => s.insert n) ({} : NameSet)
  match ci with
  | .inductInfo v => deps := deps ++ NameSet.ofList (v.all ++ v.ctors)
  | .recInfo v => deps := deps ++ NameSet.ofList (v.all ++ v.rules.map (·.ctor))
  | _ => pure ()
  return deps

private def shape (ci : ConstantInfo) : Json := match ci with
  | .inductInfo v => toJson ("inductive", v.all, v.ctors, v.numParams, v.numIndices)
  | .recInfo v => toJson ("recursor", v.all, v.numParams, v.numIndices, v.k,
      v.rules.map fun r => (r.ctor, r.nfields))
  | .ctorInfo v => toJson ("constructor", v.induct, v.cidx, v.numParams, v.numFields)
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo v => toJson ("quotient", reprStr v.kind)

/-- BFS over the semantic contract dependency graph starting from `roots` (following types,
definition/opaque bodies, recursor rules, inductive families and constructors — never proof bodies).
Returns `(visitedInOrder, missingNames)` so both `#audit_contracts` and `#audit_reached_declarations`
share the exact same traversal and fail closed on missing constants. -/
def contractReachable (env : Environment) (roots : Array Name) : Array Name × Array Name := Id.run do
  let mut queue := roots
  let mut seen := NameSet.ofList roots.toList
  let mut visited : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut i := 0
  while h : i < queue.size do
    let name := queue[i]
    i := i + 1
    let some ci := env.find? name
      | missing := missing.push name; continue
    visited := visited.push name
    for d in contractDirectDeps ci do
      unless seen.contains d do
        seen := seen.insert d
        queue := queue.push d
  return (visited, missing)

/-- Match numeric-suffixed internal auxiliary theorem leaves (`_proof_N`, `_simp_N`, `_simp_N_M`). -/
private def isDigitSegments (s : String) : Bool :=
  !s.isEmpty && (s.splitOn "_").all fun seg => !seg.isEmpty && seg.all Char.isDigit

private def isAuxTheoremLeaf (s : String) : Bool :=
  if let some rest := s.dropPrefix? "_proof_" then isDigitSegments rest.toString
  else if let some rest := s.dropPrefix? "_simp_" then isDigitSegments rest.toString
  else false

/-- Whether `name` is a compiler-generated auxiliary declaration whose name/numbering may vary
between elaborators without changing the semantic contract:
- definitions registered as matchers (`Meta.isMatcherCore`) or sparse cases-on helpers
  (`Meta.getSparseCasesOnInfoCore`), never ordinary user definitions;
- internal `_proof_*` / `_simp_*` theorems that carry no distinct user source range of their own. -/
def isGeneratedAux (roots : NameSet) (name : Name) (ci : ConstantInfo) : CoreM Bool := do
  if roots.contains name then return false
  let env ← getEnv
  match ci with
  | .defnInfo _ =>
    return Meta.isMatcherCore env name || (Meta.getSparseCasesOnInfoCore env name).isSome
  | .thmInfo _ =>
    let user := (privateToUserName? name).getD name
    let leaf := match user with | .str _ s => s | _ => ""
    unless user.isInternalDetail && isAuxTheoremLeaf leaf do return false
    match ← findDeclarationRanges? name with
    | none => return true
    | some r =>
      match ← findDeclarationRanges? name.getPrefix with
      | some pr => return r.range == pr.range
      | none => return false
  | _ => return false

/-- Start from claim types, following definitions, nested type arguments and each constructor.
Proof bodies have a separate transitive axiom check. -/
def writeContracts (env : Environment) (roots : Array Name) (out : IO.FS.Handle) : IO Unit := do
  let conditional := conditionalRoots.getState env
  out.putStrLn (toJson (roots.map fun n => (toString n, conditional.contains n))).compress
  let (visited, missing) := contractReachable env roots
  if let some name := missing[0]? then
    throw (IO.userError s!"missing contract dependency {name}")
  for name in visited do
    let some ci := env.find? name | throw (IO.userError s!"missing contract dependency {name}")
    let terms := contractInfoTerms ci
    let (indices, dag) := (terms.mapM encode).run {}
    let row := toJson (toString (modNameOf env name), toString name, ci.levelParams.map toString,
      shape ci, indices, dag.nodes)
    out.putStrLn row.compress
  out.flush

/-- Write the JSON list of compiler-generated auxiliary declarations reached from `roots`. -/
def writeGeneratedAux (roots : Array Name) (out : IO.FS.Handle) : CoreM Unit := do
  let env ← getEnv
  let rootSet := NameSet.ofList roots.toList
  let (visited, missing) := contractReachable env roots
  if let some name := missing[0]? then
    throwError "missing contract dependency {name}"
  let mut aux : Array String := #[]
  for name in visited do
    let some ci := env.find? name | throwError "missing contract dependency {name}"
    if ← isGeneratedAux rootSet name ci then
      aux := aux.push (toString name)
  out.putStrLn (toJson aux).compress
  out.flush

/-- The expected manifest is an input to Lake. A mismatch leaves the candidate beside
the build artifacts so a reviewer can see the exact changes before updating the baseline. -/
elab "#audit_contracts " path:str : command => do
  let env ← getEnv
  let roots := claimRoots.getState env
  if let some audited := reachedRoots.getState env then
    let auditedSet := NameSet.ofList audited.toList
    let missed := roots.filter (!auditedSet.contains ·)
    unless missed.isEmpty do
      throwError "exports registered after #audit_reached_declarations: {missed.qsort Name.lt}"
  let expected : System.FilePath := path.getString
  let output := System.FilePath.mk ".lake/build/release-audit" / expected.fileName.get!
  IO.FS.createDirAll output.parent.get!
  IO.FS.withTempFile fun handle tmp => do
    IO.FS.withTempFile fun auxHandle auxTmp => do
      writeContracts env roots handle
      liftCoreM (writeGeneratedAux roots auxHandle)
      let result ← IO.Process.output { cmd := "python3", args := #[
        "audit/contracts/manifest.py", tmp.toString, auxTmp.toString, output.toString] }
      unless result.exitCode == 0 do throwError "could not encode contract manifest: {result.stderr}"
  unless (← IO.FS.readFile expected) == (← IO.FS.readFile output) do
    throwError "contract manifest changed; compare {expected} and {output}"
  logInfo m!"Checked the semantic contracts of {roots.size} registered exports."

end ReleaseAudit
