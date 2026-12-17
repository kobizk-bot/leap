import JS.Value

/-!
# Module records

The module records of a program in the state (§16.2.1.7), and the operations on them that do not
evaluate code: GetImportedModule, GetExportedNames, ResolveExport and GetModuleNamespace, which
creates a module's namespace object.

GetExportedNames and ResolveExport depend only on the modules' syntax, so they are functions of
the module records. Each recursive call of ResolveExport adds a new pair of a module and a name to
its resolve set, and each one of GetExportedNames a new module to its export star set, so their
recursion is bounded by the number of such pairs and modules; the bounds cannot run out.
-/

namespace JS

open JSString (ofString)

/-- The module record of index `m`. -/
def getModule (m : Nat) : M ModuleRecord := do
  match (← get).modules[m]? with
  | some r => pure r
  | none => unsupported "a dangling module"

def setModule (m : Nat) (r : ModuleRecord) : M Unit :=
  modify fun s => { s with modules := s.modules.set! m r }

def modifyModule (m : Nat) (f : ModuleRecord → ModuleRecord) : M Unit := do
  setModule m (f (← getModule m))

/-- The result of ResolveExport (§16.2.1.7.2.2): a ResolvedBinding Record, null or ambiguous. -/
inductive Resolution where
  | resolved (b : ResolvedBinding)
  | null
  | ambiguous
  deriving DecidableEq, Inhabited

/-- GetImportedModule (§16.2.1.9): the module a request of the module record resolves to. -/
def ModuleRecord.importedModule? (r : ModuleRecord) (request : String) : Option Nat :=
  r.loaded.lookup request

/-- ResolveExport (§16.2.1.7.2.2) of `exportName` from the module `m` with the resolve set, and
the resolve set it leaves, which the calls for the star exports share. `none` when a module is
missing or the bound runs out. -/
def resolveExportFrom (mods : Array ModuleRecord) :
    Nat → Nat → String → List (Nat × String) → Option (Resolution × List (Nat × String))
  | 0, _, _, _ => none
  | bound + 1, m, exportName, resolveSet => do
    if resolveSet.contains (m, exportName) then return (.null, resolveSet)
    let resolveSet := resolveSet ++ [(m, exportName)]
    let r ← mods[m]?
    if let some (_, localName) := r.source.exports.find? (·.1 = exportName) then
      return (.resolved (.binding m localName), resolveSet)
    if let some e := r.source.indirectExports.find? (·.exportName = exportName) then
      let imported ← r.importedModule? e.moduleRequest
      match e.importName with
      | .namespaceObject => return (.resolved (.namespaceObject imported), resolveSet)
      | .name n => return ← resolveExportFrom mods bound imported n resolveSet
    if exportName = "default" then return (.null, resolveSet)
    let mut starResolution : Option ResolvedBinding := none
    let mut set := resolveSet
    for request in r.source.starExports do
      let imported ← r.importedModule? request
      let (resolution, set') ← resolveExportFrom mods bound imported exportName set
      set := set'
      match resolution with
      | .ambiguous => return (.ambiguous, set)
      | .null => pure ()
      | .resolved b =>
        match starResolution with
        | none => starResolution := some b
        | some b' => if b ≠ b' then return (.ambiguous, set)
    return (starResolution.elim .null .resolved, set)
termination_by structural bound => bound

/-- A bound on the depth of ResolveExport's recursion: the number of pairs of a module and a name
it can look up, the names being the one it starts with and the import names of indirect
exports. -/
def resolveBound (mods : Array ModuleRecord) : Nat :=
  mods.size * (1 + (mods.toList.map (·.source.indirectExports.length)).sum) + 1

/-- ResolveExport (§16.2.1.7.2.2) of `exportName` from the module `m`. -/
def resolveExport (m : Nat) (exportName : String) : M Resolution := do
  let mods := (← get).modules
  match resolveExportFrom mods (resolveBound mods) m exportName [] with
  | some (r, _) => pure r
  | none => unsupported "resolving an export of a missing module"

/-- GetExportedNames (§16.2.1.7.2.1) of the module `m` with the export star set, and the export
star set it leaves, which the calls for the star exports share. -/
def exportedNamesFrom (mods : Array ModuleRecord) :
    Nat → Nat → List Nat → Option (List String × List Nat)
  | 0, _, _ => none
  | bound + 1, m, exportStarSet => do
    if exportStarSet.contains m then return ([], exportStarSet)
    let mut set := exportStarSet ++ [m]
    let r ← mods[m]?
    let mut exportedNames := r.source.exports.map (·.1) ++ r.source.indirectExports.map (·.exportName)
    for request in r.source.starExports do
      let requested ← r.importedModule? request
      let (starNames, set') ← exportedNamesFrom mods bound requested set
      set := set'
      for n in starNames do
        if n ≠ "default" && !exportedNames.contains n then exportedNames := exportedNames ++ [n]
    return (exportedNames, set)
termination_by structural bound => bound

/-- GetExportedNames (§16.2.1.7.2.1) of the module `m`. -/
def exportedNames (m : Nat) : M (List String) := do
  let mods := (← get).modules
  match exportedNamesFrom mods (mods.size + 1) m [] with
  | some (names, _) => pure names
  | none => unsupported "the exported names of a missing module"

/-- Lexicographic code unit order. -/
def JSString.le (s t : JSString) : Bool := decide (s.units ≤ t.units)

/-- ModuleNamespaceCreate (§10.4.6.12): the namespace object of the module `m` with the exports
and the bindings they resolve to, sorted in code unit order, and its @@toStringTag property
(§28.3.1). -/
def moduleNamespaceCreate (m : Nat) (exports : List (JSString × ResolvedBinding)) : M Loc := do
  let sorted := exports.mergeSort fun a b => JSString.le a.1 b.1
  let ns ← allocObj {
    kind := .moduleNamespace m sorted, proto := none, extensible := false,
    props := [(.ofWellKnown .toStringTag, .data (.string (ofString "Module")) false false false)],
    unmodelled := sorted.map (.string ·.1) }
  modifyModule m fun r => { r with namespaceObject := some ns }
  pure ns

/-- GetModuleNamespace (§16.2.1.13): the namespace object of the module `m`, created the first
time with the exports that resolve unambiguously. -/
def getModuleNamespace (m : Nat) : M Loc := do
  if let some ns := (← getModule m).namespaceObject then return ns
  let mut exports := []
  for name in ← exportedNames m do
    if let .resolved b ← resolveExport m name then exports := exports ++ [(ofString name, b)]
  moduleNamespaceCreate m exports

end JS
