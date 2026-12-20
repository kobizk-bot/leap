import ReleaseAudit.Dependencies
import ReleaseAudit.Semantics
import ReleaseAudit.Boundary
import ReleaseAudit.ModuleAxioms
import Lean.Elab.Command

open Lean Meta Elab Command

namespace ReleaseAudit

def checkAxiomKind (ax : Name) : MetaM Unit := do
  let ci ← getConstInfo ax
  unless ci.isAxiom do throwError "expected an axiom in the refinement boundary: {ax}"
  unless [`propext, `Quot.sound, `Cardinal.exists_inaccessibles].contains ax do
    if ← isProp ci.type then throwError "propositional axiom in the foreign boundary: {ax}"

def checkTheoremAxioms (name : Name) : CoreM Unit := do
  for ax in ← collectAxioms name do
    unless libraryAxioms.contains ax do
      throwError "{name} uses an unlisted axiom: {ax}"

-- A generated equation theorem can appear in several modules. Lean indexes a
-- name by its first owner, even when it keeps a later declaration's proof.
private def sharedNames (env : Environment) : NameSet := Id.run do
  let mut shared : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    for name in data.constNames do
      if modNameOf env name != mod then shared := shared.insert name
  return shared

private def theoremAxioms (env : Environment) (mod : Name) (shared : NameSet)
    (ci : ConstantInfo) : CoreM (Array Name) := do
  unless shared.contains ci.name do return ← collectAxioms ci.name
  -- Keep the merged environment's check once, at the name's first owner.
  let mut result : NameSet := {}
  if modNameOf env ci.name == mod then
    for ax in ← collectAxioms ci.name do result := result.insert ax
  -- Another import can supply the first copy of a dependency as well as of
  -- the theorem itself. Use the closure computed when this copy was built.
  if let some idx := env.getModuleIdx? mod then
    if let some axs := moduleAxioms env idx ci.name then
      for ax in axs do result := result.insert ax
      return result.toArray.qsort Name.lt
  -- A private entry may have no exported summary. Use its own type and proof.
  for dep in ci.getUsedConstantsAsSet do
    for ax in ← collectAxioms dep do result := result.insert ax
  return result.toArray.qsort Name.lt

/-- Report axiom dependencies throughout the refinement libraries, including private helpers. -/
elab "#audit_library_axioms" : command => do
  let env ← getEnv
  let proofRoots := #[`SessionTheory, `Model, `ModuleTheory, `LeapRefinement, `TransferProofs,
    `Layered, `ReleaseAudit]
  let auditedRoots := proofRoots ++ #[`Kernel, `KernelModel]
  let shared := sharedNames env
  let mut modules : Array (Name × Array ConstantInfo) := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if auditedRoots.contains mod.getRoot then modules := modules.push (mod, data.constants)
  if auditedRoots.contains env.mainModule.getRoot then
    let current := env.constants.foldStage2 (fun cs _ ci => cs.push ci) #[]
    modules := modules.push (env.mainModule, current)
  -- Lake replays this inventory together with the verdict on a cache hit.
  let names := modules.map fun (mod, _) => mod.toString (escape := false)
  logInfo m!"Library axiom audit modules: {(toJson names).compress}"
  let allowed := libraryAxioms.foldl (fun (names : NameSet) ax => names.insert ax) {}
  let mut violations : Array MessageData := #[]
  for ax in libraryAxioms do
    try
      liftTermElabM do checkAxiomKind ax
    catch ex =>
      violations := violations.push ex.toMessageData
  let mut count : Nat := 0
  let mut openTheorems : Array (Name × Name) := #[]
  let mut introduced : Array (Name × Name) := #[]
  let mut unlisted : Array (Name × Name × Array Name) := #[]
  for (mod, constants) in modules do
    for ci in constants do
      if ci.isAxiom && proofRoots.contains mod.getRoot then
        introduced := introduced.push (ci.name, mod)
      if ci.isTheorem then
        count := count + 1
        let axioms ← liftCoreM (theoremAxioms env mod shared ci)
        if axioms.contains ``sorryAx then
          openTheorems := openTheorems.push (ci.name, mod)
        let unexpected := axioms.filter fun ax => ax != ``sorryAx && !allowed.contains ax
        unless unexpected.isEmpty do
          unlisted := unlisted.push (ci.name, mod, unexpected)
  if count == 0 then throwError "no theorems imported from the refinement libraries"
  for (name, mod) in introduced.qsort (fun a b => Name.lt a.1 b.1) do
    violations := violations.push m!"axiom introduced in proof module {mod}: {name}"
  for (name, mod, axioms) in unlisted.qsort (fun a b => Name.lt a.1 b.1) do
    for ax in axioms do
      violations := violations.push m!"{name} uses an unlisted axiom: {ax} (module {mod})"
  -- Report the violations together so the frontend's error limit cannot truncate the audit.
  unless violations.isEmpty do
    logError m!"Library axiom violations:\n{MessageData.joinSep violations.toList (m!"\n")}"
  logInfo m!"Checked {count} refinement theorems against the library axiom boundary."
  for (name, mod) in openTheorems.qsort (fun a b => Name.lt a.1 b.1) do
    logInfo m!"{name} reaches sorryAx (module {mod})"
  unless openTheorems.isEmpty do
    throwError "{openTheorems.size} refinement theorems reach sorryAx."
  logInfo "0 refinement theorems reach sorryAx."

/-- Report telescope binders and track proof-library packages supplied as inputs. Follow
conjuncts and existential results because a conditional result may take further premises. -/
private partial def reportInputs (label : Name) (ty : Expr) (path : String) : MetaM NameSet := do
  forallTelescopeReducing ty fun xs result => do
    let mut packages : NameSet := {}
    for x in xs do
      let d ← x.fvarId!.getDecl
      let kind := if ← isProp d.type then "premise" else "input"
      logInfo m!"{path} {kind} {label}.{d.userName} : {d.type}"
      for head in d.type.getUsedConstants do
        if [`Layered, `LeapRefinement].contains (modNameOf (← getEnv) head).getRoot then
          packages := packages.insert head
    if result.isAppOfArity ``And 2 then
      packages := packages.union (← reportInputs label result.appFn!.appArg! (path ++ ".left"))
      packages := packages.union (← reportInputs label result.appArg! (path ++ ".right"))
    if result.isAppOfArity ``Exists 2 then
      let predicate := result.appArg!
      let more ← lambdaTelescope predicate fun xs body => do
        if xs.isEmpty then return {}
        reportInputs label body (path ++ ".witness")
      packages := packages.union more
    return packages

/-- A trace can carry semantic evidence in an ordinary Type-valued argument. Report the
constructors reachable through such inputs, keeping each premise with its constructor. -/
private def reportPackages (env : Environment) (inputs : NameSet) : MetaM Unit := do
  let mut queue := inputs.toArray.qsort Name.lt
  let mut seen := inputs
  let mut i := 0
  while h : i < queue.size do
    let name := queue[i]
    i := i + 1
    let some (.inductInfo info) := env.find? name | continue
    for ctor in info.ctors do
      for nested in (← reportInputs ctor (← getConstInfo ctor).type "constructor").toArray.qsort Name.lt do
        unless seen.contains nested do
          seen := seen.insert nested
          queue := queue.push nested

/-- Report the elaborated opaque dependencies and the call sites at the extracted interface.
Callback implementations are followed at the closure type passed to a higher-order primitive. -/
private def reportHostUses (env : Environment) (root : Name) : MetaM Unit := do
  let (reachable, edges) := walkEnv env (buildClosureMethodIndex env) [root] true
  if let .error message := checkNativeReferenceExclusion root.toString reachable then
    throwError "{message}"
  let mut opaqueNames : NameSet := {}
  let mut sites : NameMap NameSet := {}
  for (name, _) in reachable.toList do
    if let some (.opaqueInfo _) := env.find? name then
      opaqueNames := opaqueNames.insert name
  for (caller, callee) in edges do
    let callerModule := modNameOf env caller
    let calleeModule := modNameOf env callee
    let linkedUse := callerModule == `Kernel.Funs && calleeModule.getRoot == `KernelModel
    let foreignUse := [`Kernel, `KernelModel, `Layered, `LeapRefinement].contains callerModule.getRoot &&
      [`Kernel.FunsExternal, `Kernel.TypesExternal].contains calleeModule
    if linkedUse || foreignUse then
      sites := sites.insert callee ((sites.find? callee).getD {} |>.insert caller)
  logInfo m!"opaque dependencies of {root}: {opaqueNames.toArray.qsort Name.lt}"
  for callee in (sites.toList.map Prod.fst).mergeSort Name.lt do
    logInfo m!"{root} uses {callee} at {(sites.find? callee).get!.toArray.qsort Name.lt}"

/-- Source locations and the compiler's cache of whether a let binder is dependent do
not belong to a declaration's interface. Preserve the unreduced constants and domains. -/
private def contractExpr (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => return .done (match t with
    | .mdata _ body => body
    | .letE n ty val body _ => .letE n ty val body false
    | other => other))

/-- `auditArg% x A → B` is the nondependent arrow `A → B` whose binder is named `x`: a premise of a release result that
its conclusion does not mention. The label is written in the contract and compared with the result's binder name. -/
scoped syntax:25 (name := auditArg) "auditArg% " ident term:max " → " term:25 : term

@[scoped term_elab auditArg] def elabAuditArg : Term.TermElab := fun stx _ => do
  let `(auditArg% $x $a → $b) := stx | throwUnsupportedSyntax
  let domain ← Term.elabType a
  let codomain ← Term.elabType b
  return .forallE x.getId domain codomain .default

/-- Each named release result is checked against an independently elaborated contract. -/
elab "#audit_export " n:ident " : " t:term : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let ci ← getConstInfo name
  unless ci.isTheorem do throwErrorAt n "expected a theorem"
  let expected ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  let actual := ci.type
  unless ← isDefEq actual expected do
    throwErrorAt t "release type changed for {name}\nactual: {actual}\ncontract: {expected}"
  let expected ← instantiateMVars expected
  -- A named proposition at the head must also match its independently written body.
  let actual ← if actual.isConst && expected.isForall then
    unfoldDefinition actual
  else pure actual
  unless (← contractExpr actual) == (← contractExpr expected) do
    throwErrorAt t "elaborated types differ for {name}"
  let binderShape (e : Expr) := Id.run do
    let mut body := e
    let mut shape : Array (Name × BinderInfo) := #[]
    while body.isForall do
      shape := shape.push (body.bindingName!.eraseMacroScopes, body.binderInfo)
      body := body.bindingBody!
    return shape
  unless binderShape actual == binderShape expected do
    throwErrorAt t "binder names or calling convention changed for {name}"
  logInfo m!"export {name} : {actual}"
  reportPackages (← getEnv) (← reportInputs name actual "export")
  logInfo m!"axioms {name}: {← collectAxioms name}"
  reportHostUses (← getEnv) name
  modifyEnv (claimRoots.modifyState · (·.push name))

/-- Pin an integration theorem whose producer obligations remain inputs to the theorem. -/
elab "#audit_conditional " n:ident " : " t:term : command => do
  elabCommand (← `(#audit_export $n : $t))
  let name ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo n)
  modifyEnv (conditionalRoots.modifyState · (·.insert name))

end ReleaseAudit
