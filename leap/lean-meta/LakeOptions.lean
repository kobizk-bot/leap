import Init
import Std
import Lean
import Lake.Load.Workspace
-- `Lake`, which a `lakefile.lean` imports: the program's images are the ones the lakefile's environment finds its
-- imports' entries in, and Lake's DSL elaborators are builtin (`builtin_command_elab`), linked and initialized here.
import Lake

open Lean Lake

namespace Leap.LakeOptions

/-- The configuration Lake loads the workspace in the current directory with, with the toolchain installed at
`installPath`. -/
unsafe def loadConfigHere (installPath : String) : IO LoadConfig := do
  let sysroot := System.FilePath.mk installPath
  initSearchPath (System.FilePath.mk ((← IO.getEnv "LEAN_SYSROOT").getD installPath))
  enableInitializersExecution
  let elan? ← findElanInstall?
  let install ← LeanInstall.get sysroot (collocated := true)
  let lean? ← if (← IO.getEnv "LAKE_OVERRIDE_LEAN").bind envToBool? |>.getD false then
    findLeanInstall?
  else
    pure (some install)
  let some lean := lean? | throw <| IO.userError "Lean installation not found"
  let lakeEnv ← (Lake.Env.compute (.ofLean install) lean elan?).toIO IO.userError
  if !lakeEnv.githashOverride.startsWith "leap-" then
    throw <| IO.userError s!"LakeOptions requires a Leap LEAN_GITHASH override (got '{lakeEnv.githashOverride}')"
  return { lakeEnv, wsDir := ← IO.currentDir }

/-- `x` with the workspace directory `wsDir` locked: Lake writes the manifest while it loads or updates the workspace,
which concurrent resolvers must not read half written. -/
def withWorkspaceLock (wsDir : System.FilePath) (x : IO α) : IO α := do
  let dir ← IO.FS.Handle.mk wsDir .read
  dir.lock
  try x finally dir.unlock

/-- A configuration olean omits the diagnostics of its elaboration. Keep configurations that
produced messages local to this workspace, including on later loads when Lake reuses them silently. -/
private def markConfigDiagnostics (config : LoadConfig) : IO Unit := do
  let dir := config.wsDir / defaultLakeDir / "leap" / "config"
  if ← dir.isDir then
    IO.FS.writeFile (dir / "has-messages") ""

/-- Stream the command's output as Lake does. Both loading and updating can elaborate lakefiles. -/
private def runConfigCLI (config : LoadConfig) (act : LoggerIO α) : IO α := do
  let logger ← ({} : LogConfig).getLogger (m := BaseIO)
  let result ← withWorkspaceLock config.wsDir do
    let reported ← IO.mkRef false
    let result ← act.run?' fun e => do
      if e.level ≥ .info then reported.set true
      @MonadLog.logEntry _ logger e
    if ← reported.get then markConfigDiagnostics config
    return result
  let some a := result | IO.Process.exit 1
  return a

/-- The workspace in the current directory as Lake loads it, with the toolchain installed at `installPath`. -/
unsafe def loadWorkspaceHere (installPath : String) : IO Workspace := do
  let config ← loadConfigHere installPath
  let (ws?, log) ← withWorkspaceLock config.wsDir do
    let (ws?, log) ← (Lake.loadWorkspace config).run?
    if log.maxLv ≥ .info then markConfigDiagnostics config
    return (ws?, log)
  let some ws := ws? | throw <| IO.userError s!"could not load Lake workspace {config.wsDir}: {log}"
  return ws

/-- Load a single leaf package (zero Lake dependencies) as a standalone 1-package workspace without
elaborating unrelated packages in the enclosing workspace. Its `.lake/config/0` cache stays isolated
under `wsDir/.lake/config` (redirected by `LEAP_LAKE_CONFIG_TO`). -/
unsafe def loadStandaloneWorkspace (installPath pkgDir relCfg optsJson : String) : IO Workspace := do
  let baseCfg ← loadConfigHere installPath
  let pairs : Array (String × String) ← match Json.parse optsJson >>= fromJson? with
    | .ok a => pure a
    | .error e => throw <| IO.userError s!"pkg-natives: invalid opts JSON: {e}"
  let lakeOpts : NameMap String := pairs.foldl (init := {}) fun m (k, v) => m.insert (stringToLegalOrSimpleName k) v
  let pkgPath := System.FilePath.mk pkgDir
  let relPath := System.FilePath.mk relCfg
  let cfg : LoadConfig := {
    baseCfg with
    pkgIdx := 0
    pkgName := .anonymous
    pkgDir := pkgPath
    relConfigFile := relPath
    configFile := pkgPath / relPath
    lakeOpts
    reconfigure := false
  }
  let (ws?, log) ← withWorkspaceLock cfg.wsDir do
    let (ws?, log) ← (Lake.loadWorkspaceRoot cfg).run?
    if log.maxLv ≥ .info then
      let dir := cfg.wsDir / defaultLakeDir / "config"
      if ← dir.isDir then
        IO.FS.writeFile (dir / "has-messages") ""
    return (ws?, log)
  let some ws := ws? | throw <| IO.userError s!"could not load standalone Lake package {pkgDir}: {log}"
  -- Match the enclosing non-bootstrap workspace root's `computeLakeCache` (`wsDir/.lake/cache` when `lakeCache?` is none).
  let lakeCache : Cache := ws.lakeEnv.lakeCache?.getD ⟨cfg.wsDir / defaultLakeDir / "cache"⟩
  return { ws with lakeCache }

/-- Load the workspace for a user-facing command, printing Lake's configuration diagnostics.
Internal queries such as `options` return only their machine-readable output. -/
unsafe def loadWorkspaceForCLI (installPath : String) : IO Workspace := do
  let config ← loadConfigHere installPath
  runConfigCLI config (Lake.loadWorkspace config)

/-- `lake update PACKAGE…` in the current directory, with the toolchain installed at `installPath`: Lake's
`updateManifest`, which resolves the root's dependencies (all, or `packages` and what they require), materializes them,
writes the manifest and runs the packages' post-update hooks, its log printed as Lake prints it. Exits 1 when it fails. -/
unsafe def update (installPath : String) (packages : List String) : IO Unit := do
  let config ← loadConfigHere installPath
  let toUpdate := packages.foldl (·.insert <| stringToLegalOrSimpleName ·) {}
  runConfigCLI config (updateManifest config toUpdate)

/-- Sorted JSON array of every Lean frontend option name registered in `getOptionDecls`. -/
def frontendOptionsJson (frontend : OptionDecls) : String :=
  let names := (frontend.toArray.map (·.1.toString)).qsort (· < ·)
  (toJson names).compress

/-- Write `frontendOptionsJson` atomically to `LEAP_FRONTEND_OPTIONS_OUT` when set by the driver. -/
def maybeWriteFrontendOptions (frontend : OptionDecls) : IO Unit := do
  if let some out ← IO.getEnv "LEAP_FRONTEND_OPTIONS_OUT" then
    if !out.isEmpty then
      let outPath := System.FilePath.mk out
      if let some parent := outPath.parent then
        IO.FS.createDirAll parent
      let pid ← IO.Process.getPID
      let nanos ← IO.monoNanosNow
      let tmp := System.FilePath.mk s!"{out}.tmp.{pid}.{nanos}"
      try
        IO.FS.writeFile tmp (frontendOptionsJson frontend)
        IO.FS.rename tmp outPath
      catch e =>
        try IO.FS.removeFile tmp catch _ => pure ()
        if !(← outPath.pathExists) then
          throw e

/-- Print all Lean frontend option names as a sorted JSON array (`bundle-programs`). -/
def frontendOptions : IO Unit := do
  IO.println (frontendOptionsJson (← getOptionDecls))

/-- Serialize a `LeanOptions` map, tagging each entry with whether the Lean frontend declares it. -/
def leanOptionsJ (frontend : OptionDecls) (opts : LeanOptions) : Json :=
  Json.arr <| opts.values.toArray.map fun (key, value) => Json.mkObj [
    ("name", key.toString), ("value", toJson value),
    ("frontend", frontend.contains (key.replacePrefix `weak .anonymous))]

/-- A module's effective options in the workspace Lake builds it in, each with whether the frontend declares it. -/
def settingsJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  leanOptionsJ frontend mod.leanOptions

/-- A module's effective language-server options (`leanOptions ++ moreServerOptions`). -/
def serverSettingsJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  leanOptionsJ frontend mod.serverOptions

/-- Each build target's effective options in the same workspace Lake uses to build it, and whether Lake precompiles
it: the modules listed in the file `targets`. -/
unsafe def options (ws : Workspace) (targets : String) : IO Unit := do
  let frontend ← getOptionDecls
  maybeWriteFrontendOptions frontend
  let mut rows := #[]
  for name in ← IO.FS.lines targets do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
    let mut fields : List (String × Json) := [
      ("settings", settingsJ frontend mod),
      ("package", toJson mod.pkg.id?),
      -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
      ("precompile", toJson mod.shouldPrecompile)
    ]
    if !mod.leanArgs.isEmpty then
      fields := fields ++ [("leanArgs", toJson mod.leanArgs)]
    if !mod.weakLeanArgs.isEmpty then
      fields := fields ++ [("weakLeanArgs", toJson mod.weakLeanArgs)]
    rows := rows.push (name, Json.mkObj fields)
  IO.println (Json.mkObj rows.toList).compress

/-- Validate a module target and optional `:facet` against Lake's facet configs and Leap's module artifacts. -/
def resolveModuleFacet (ws : Workspace) (mod : Lake.Module) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if !facet.isAnonymous then
    let some cfg := ws.findModuleFacetConfig? (Module.facetKind ++ facet) |
      throw <| IO.userError s!"unknown module facet `{facet.toString false}`"
    unless cfg.buildable do
      throw <| IO.userError s!"'{mod.pkg.baseName}/{mod.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
    unless facet == `olean || facet == `leanArts || facet == `elabArts || facet == `irArts do
      throw <| IO.userError s!"unsupported module facet `{facet.toString false}` in leap (leap builds Lean module artifacts: olean, leanArts, elabArts, irArts)"
  -- `olean` and `elabArts` build the module's elaboration artifacts alone, without its IR (`irArts`).
  let elabOnly := facet == `olean || facet == `elabArts
  let row := (Json.mkObj [("target", mod.name.toString), ("modules", toJson #[mod.name]), ("exe", Json.null),
    ("elabOnly", toJson elabOnly)], #[mod])
  return (#[row], #[])

/-- Validate a library target and optional `:facet` against Lake's facet configs and Leap's library artifacts. -/
def resolveLibFacet (ws : Workspace) (lib : LeanLib) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if !facet.isAnonymous then
    let some cfg := ws.findFacetConfig? (LeanLib.facetKind ++ facet) |
      throw <| IO.userError s!"unknown {LeanLib.facetKind} facet `{facet.toString false}`"
    unless cfg.buildable do
      throw <| IO.userError s!"'{lib.pkg.baseName}/{lib.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
    unless facet == `default || facet == `leanArts || facet == `elabArts || facet == `irArts do
      throw <| IO.userError s!"unsupported {LeanLib.facetKind} facet `{facet.toString false}` in leap (leap builds Lean library artifacts: default, leanArts, elabArts, irArts)"
  let mods ← lib.getModuleArray
  -- `elabArts` builds the modules' elaboration artifacts alone, without their IR (`irArts`); so does `default` when
  -- the library's default facets are `elabArts` alone.
  let facets := if facet.isAnonymous || facet == `default then lib.defaultFacets else #[LeanLib.facetKind ++ facet]
  let elabOnly := facets.all (· == LeanLib.elabArtsFacet)
  let row := (Json.mkObj [("target", lib.name.toString), ("modules", toJson (mods.map (·.name))), ("exe", Json.null),
    ("elabOnly", toJson elabOnly)], mods)
  return (#[row], #[])

/-- Validate an executable target and optional `:facet` against Lake's facet configs. -/
def resolveExeFacet (ws : Workspace) (exe : LeanExe) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if !facet.isAnonymous then
    let some cfg := ws.findFacetConfig? (LeanExe.facetKind ++ facet) |
      throw <| IO.userError s!"unknown {LeanExe.facetKind} facet `{facet.toString false}`"
    unless cfg.buildable do
      throw <| IO.userError s!"'{exe.pkg.baseName}/{exe.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
    unless facet == `default || facet == `exe do
      throw <| IO.userError s!"unsupported {LeanExe.facetKind} facet `{facet.toString false}` in leap (supported: default, exe)"
  let row := (Json.mkObj [("target", exe.name.toString), ("modules", toJson #[exe.root.name]),
    ("exe", Json.mkObj [("root", toJson exe.root.name), ("file", toJson exe.file.toString)])], #[exe.root])
  return (#[row], #[])

/-- Resolve one target name and optional `:facet` within package `pkg` (executable, library, custom target, or module). -/
def resolveTargetInPkg (ws : Workspace) (pkg : Package) (spec : String) (name facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if let some exe := pkg.findLeanExe? name then
    return (← resolveExeFacet ws exe facet)
  if let some lib := pkg.findLeanLib? name then
    return (← resolveLibFacet ws lib facet)
  if let some decl := pkg.findTargetDecl? name then
    if decl.kind.isAnonymous then
      if !facet.isAnonymous then
        throw <| IO.userError s!"invalid facet `{facet.toString false}`; target {decl.name.toString false} has no facets"
      let row := (Json.mkObj [("target", name.toString), ("modules", toJson (#[] : Array Name)), ("exe", Json.null)], #[])
      return (#[row], #[(pkg.baseName, decl.name)])
    if !facet.isAnonymous then
      let some cfg := ws.findFacetConfig? (decl.kind ++ facet) |
        throw <| IO.userError s!"unknown {decl.kind} facet `{facet.toString false}`"
      unless cfg.buildable do
        throw <| IO.userError s!"'{pkg.baseName}/{decl.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
      throw <| IO.userError s!"unsupported {decl.kind} facet `{facet.toString false}` in leap"
  if let some mod := pkg.findTargetModule? name then
    return (← resolveModuleFacet ws mod facet)
  throw <| IO.userError s!"unknown target `{spec}` in {pkg.dir}"

/-- Resolve a package's default targets. -/
def resolvePkgDefaults (ws : Workspace) (pkg : Package) : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  let mut rows := #[]
  let mut custom := #[]
  for name in pkg.defaultTargets do
    let (r, c) ← resolveTargetInPkg ws pkg name.toString name .anonymous
    rows := rows ++ r
    custom := custom ++ c
  return (rows, custom)

/-- Resolve a package target with an optional `:facet`. -/
def resolvePkgTarget (ws : Workspace) (pkg : Package) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if facet.isAnonymous then
    return (← resolvePkgDefaults ws pkg)
  let some cfg := ws.findPackageFacetConfig? (Package.facetKind ++ facet) |
    throw <| IO.userError s!"unknown package facet `{facet.toString false}`"
  unless cfg.buildable do
    throw <| IO.userError s!"'{pkg.baseName}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
  throw <| IO.userError s!"unsupported package facet `{facet.toString false}` in leap"

/-- Resolve a package specifier (`""` means root package). -/
def resolvePkgSpec (ws : Workspace) (pkgSpec : String) : IO Package := do
  if pkgSpec.isEmpty then
    return ws.root
  let name := stringToLegalOrSimpleName pkgSpec
  if let some pkg := ws.findPackageByName? name then
    return pkg
  throw <| IO.userError s!"unknown package `{pkgSpec}` in {ws.dir}"

/-- Resolve a target name and optional `:facet` across the workspace (exe, lib, custom target, package, or module). -/
def resolveTargetInWs (ws : Workspace) (spec : String) (name facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if let some exe := ws.findLeanExe? name then
    return (← resolveExeFacet ws exe facet)
  if let some lib := ws.findLeanLib? name then
    return (← resolveLibFacet ws lib facet)
  if let some ⟨pkg, decl⟩ := ws.findTargetDecl? name then
    if decl.kind.isAnonymous then
      if !facet.isAnonymous then
        throw <| IO.userError s!"invalid facet `{facet.toString false}`; target {decl.name.toString false} has no facets"
      let row := (Json.mkObj [("target", name.toString), ("modules", toJson (#[] : Array Name)), ("exe", Json.null)], #[])
      return (#[row], #[(pkg.baseName, decl.name)])
    if !facet.isAnonymous then
      let some cfg := ws.findFacetConfig? (decl.kind ++ facet) |
        throw <| IO.userError s!"unknown {decl.kind} facet `{facet.toString false}`"
      unless cfg.buildable do
        throw <| IO.userError s!"'{pkg.baseName}/{decl.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
      throw <| IO.userError s!"unsupported {decl.kind} facet `{facet.toString false}` in leap"
  if let some pkg := ws.findPackageByName? name then
    return (← resolvePkgTarget ws pkg facet)
  if let some mod := ws.findTargetModule? name then
    return (← resolveModuleFacet ws mod facet)
  throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"

/-- Try resolving `pathSpec` as an existing `.lean` source file belonging to a workspace module.
Tries the lexical path under `ws.dir` first so individual symlinked `.lean` files and symlinked
subdirectories resolve to their own library/module rather than being canonicalized away by `resolvePath?`. -/
def resolveFileModule? (ws : Workspace) (pathSpec : String) : IO (Option Lake.Module) := do
  if pathSpec.isEmpty then
    return none
  let rawPath := System.FilePath.mk pathSpec
  let lexPath := (if rawPath.isAbsolute then rawPath else ws.dir / rawPath).normalize
  if (← lexPath.pathExists) && !(← lexPath.isDir) then
    if let some mod := ws.findModuleBySrc? lexPath then
      return some mod
  -- Only fall back to canonical `resolvePath?` when the lexical path is outside `ws.dir` (e.g. via a symlinked
  -- workspace root), so a symlinked file inside `ws.dir` that belongs to no library is not hijacked to another module.
  if !lexPath.toString.startsWith (ws.dir.toString ++ "/") then
    if let some path ← resolvePath? pathSpec then
      if !(← path.isDir) then
        if let some mod := ws.findModuleBySrc? path then
          return some mod
  return none

/-- Whether `pathSpec` names an existing non-directory file (relative to `ws.dir` or absolute). -/
def isExistingFile (ws : Workspace) (pathSpec : String) : IO Bool := do
  if pathSpec.isEmpty then
    return false
  let rawPath := System.FilePath.mk pathSpec
  let lexPath := (if rawPath.isAbsolute then rawPath else ws.dir / rawPath).normalize
  if (← lexPath.pathExists) && !(← lexPath.isDir) then
    return true
  if !lexPath.toString.startsWith (ws.dir.toString ++ "/") then
    if let some path ← resolvePath? pathSpec then
      if !(← path.isDir) then
        return true
  return false

/-- Resolve the base target specifier `base` (after stripping any `:facet`) with `facet`. -/
def resolveTargetBaseSpec (ws : Workspace) (spec base : String) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if base.startsWith "+" then
    let modName := (base.drop 1).toString.toName
    if let some mod := ws.findTargetModule? modName then
      return (← resolveModuleFacet ws mod facet)
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  if base.startsWith "@" then
    let rest := (base.drop 1).toString
    match rest.splitOn "/" with
    | [pkgSpec] =>
      let pkg ← resolvePkgSpec ws pkgSpec
      return (← resolvePkgTarget ws pkg facet)
    | [pkgSpec, targetSpec] =>
      let pkg ← resolvePkgSpec ws pkgSpec
      if targetSpec.isEmpty then
        return (← resolvePkgTarget ws pkg facet)
      if targetSpec.startsWith "+" then
        let modName := (targetSpec.drop 1).toString.toName
        if let some mod := pkg.findTargetModule? modName then
          return (← resolveModuleFacet ws mod facet)
        throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
      return (← resolveTargetInPkg ws pkg spec (stringToLegalOrSimpleName targetSpec) facet)
    | _ =>
      throw <| IO.userError s!"invalid target spec `{spec}`"
  if let some mod ← resolveFileModule? ws base then
    return (← resolveModuleFacet ws mod facet)
  -- `pkg/target` form when not a file path.
  match base.splitOn "/" with
  | [pkgSpec, targetSpec] =>
    if let some pkg := (if pkgSpec.isEmpty then some ws.root else ws.findPackageByName? (stringToLegalOrSimpleName pkgSpec)) then
      if targetSpec.isEmpty then
        return (← resolvePkgTarget ws pkg facet)
      if targetSpec.startsWith "+" then
        let modName := (targetSpec.drop 1).toString.toName
        if let some mod := pkg.findTargetModule? modName then
          return (← resolveModuleFacet ws mod facet)
        throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
      return (← resolveTargetInPkg ws pkg spec (stringToLegalOrSimpleName targetSpec) facet)
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  | [single] =>
    if single.isEmpty then
      return (← resolvePkgTarget ws ws.root facet)
    return (← resolveTargetInWs ws spec (stringToLegalOrSimpleName single) facet)
  | _ =>
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"

/-- Resolve one CLI target spec following `Lake/CLI/Build.lean` (`+Mod`, `.lean` file paths including paths containing
`:`, `@pkg[/target]`, `pkg/target`, executables, libraries, custom targets, packages, or modules, each with optional
`:facet`). -/
def resolveSpec (ws : Workspace) (spec : String)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  -- Check whole-spec file paths first so filenames/directories containing `:` resolve without splitting on `:`.
  if !spec.startsWith "+" && !spec.startsWith "@" then
    if let some mod ← resolveFileModule? ws spec then
      return (← resolveModuleFacet ws mod .anonymous)
    if spec.contains ':' && (← isExistingFile ws spec) then
      throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  match spec.splitOn ":" with
  | [base] =>
    return (← resolveTargetBaseSpec ws spec base .anonymous)
  | [base, facetStr] =>
    return (← resolveTargetBaseSpec ws spec base facetStr.toName)
  | parts =>
    -- Support `<path-with-colon>:<facet>` when the prefix before the last `:` names a workspace module file.
    let pathPrefix := String.intercalate ":" parts.dropLast
    let facetStr := parts.getLast!
    if !pathPrefix.startsWith "+" && !pathPrefix.startsWith "@" then
      if let some mod ← resolveFileModule? ws pathPrefix then
        return (← resolveModuleFacet ws mod facetStr.toName)
    throw <| IO.userError s!"invalid target specifier '{spec}' (too many ':')"

/-- The Lake targets `specs` (the root package's default targets when there are none), as `lake build` resolves a
target spec: an executable (its root module, and its file), a library (its modules: roots and globs), a custom Lake
`target`, a `.lean` source file path, or a module. -/
def resolveTargets (ws : Workspace) (specs : List String)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if specs.isEmpty then
    return (← resolvePkgDefaults ws ws.root)
  let mut rows := #[]
  let mut custom := #[]
  for spec in specs do
    let (r, c) ← resolveSpec ws spec
    rows := rows ++ r
    custom := custom ++ c
  return (rows, custom)

/-- Whether building library `lib` takes more than its modules: targets it needs first (`needs`, `extraDepTargets`,
its package's) or what its modules' native code links (`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s). -/
def hasNatives (lib : LeanLib) : Bool :=
  !lib.config.needs.isEmpty || !lib.extraDepTargets.isEmpty || !lib.pkg.extraDepTargets.isEmpty ||
    !lib.moreLinkObjs.isEmpty || !lib.moreLinkLibs.isEmpty || !lib.pkg.externLibs.isEmpty

/-- The modules of the root package's libraries and its executables' roots: every module a target of it can take. -/
def rootModules (ws : Workspace) : IO (Array Lake.Module) := do
  let mut mods := ws.root.leanExes.map (·.root)
  for lib in ws.root.leanLibs do
    mods := mods ++ (← try lib.getModuleArray catch _ => pure #[])
  return mods

/-- A library's effective Lean options, matching `Module.leanOptions`. -/
def libSettingsJ (frontend : OptionDecls) (lib : LeanLib) : Json :=
  leanOptionsJ frontend lib.leanOptions

/-- A library's effective language-server options, matching `Module.serverOptions`. -/
def libServerSettingsJ (frontend : OptionDecls) (lib : LeanLib) : Json :=
  leanOptionsJ frontend lib.serverOptions

def nameMapStrJ (m : NameMap String) : Json :=
  let pairs := (m.toArray.map fun (k, v) => (k.toString, v)).qsort (fun a b => a.1 < b.1)
  Json.arr <| pairs.map fun (k, v) => Json.arr #[toJson k, toJson v]

def leanCfgJ (c : LeanConfig) : Json :=
  Json.mkObj [
    ("buildType", toJson c.buildType.toString),
    ("leanOptions", Json.arr <| c.leanOptions.map fun o => Json.arr #[toJson o.name.toString, toJson o.value]),
    ("moreServerOptions", Json.arr <| c.moreServerOptions.map fun o => Json.arr #[toJson o.name.toString, toJson o.value]),
    ("moreLeanArgs", toJson c.moreLeanArgs),
    ("weakLeanArgs", toJson c.weakLeanArgs),
    ("hasLinkObjsOrLibs", toJson (!c.moreLinkObjs.isEmpty || !c.moreLinkLibs.isEmpty)),
    ("allowNonModules", toJson c.allowNonModules),
    ("requiresModuleSystem", toJson c.requiresModuleSystem)
  ]

def depSrcJ : Option DependencySrc → Json
  | none => Json.null
  | some (.path dir copy) => Json.mkObj [("kind", "path"), ("dir", toJson dir.toString), ("copy", toJson copy)]
  | some (.git url rev? subDir?) => Json.mkObj [
      ("kind", "git"), ("url", toJson url), ("rev", toJson rev?), ("subDir", toJson (subDir?.map (·.toString)))
    ]

def globJ : Lake.Glob → Json
  | .one n => Json.mkObj [("kind", "one"), ("name", n.toString)]
  | .submodules n => Json.mkObj [("kind", "submodules"), ("name", n.toString)]
  | .andSubmodules n => Json.mkObj [("kind", "andSubmodules"), ("name", n.toString)]

def pkgConfigJ (pkg : Package) (lakeOpts : NameMap String) : Json :=
  let customDecls := pkg.targetDecls.filterMap fun d =>
    if d.kind.isAnonymous then some d.name.toString else none
  let libs := pkg.leanLibs.map fun lib => Json.mkObj [
    ("name", toJson lib.name.toString),
    ("srcDir", toJson lib.config.srcDir.toString),
    ("roots", toJson (lib.config.roots.map (·.toString))),
    ("globs", Json.arr (lib.config.globs.map globJ)),
    ("precompileModules", toJson lib.config.precompileModules),
    ("hasExtraDeps", toJson (!lib.config.needs.isEmpty || !lib.extraDepTargets.isEmpty)),
    ("elabOnlyDefault", toJson (lib.defaultFacets.all (· == LeanLib.elabArtsFacet))),
    ("lean", leanCfgJ lib.config.toLeanConfig)
  ]
  let exes := pkg.leanExes.map fun exe => Json.mkObj [
    ("name", toJson exe.name.toString),
    ("srcDir", toJson exe.config.srcDir.toString),
    ("root", toJson exe.config.root.toString),
    ("exeName", toJson exe.config.exeName),
    ("hasExtraDeps", toJson (!exe.config.needs.isEmpty || !exe.config.extraDepTargets.isEmpty)),
    ("lean", leanCfgJ exe.config.toLeanConfig)
  ]
  let deps := pkg.depConfigs.map fun d => Json.mkObj [
    ("name", toJson d.name.toString),
    ("src", depSrcJ d.src?),
    ("opts", nameMapStrJ d.opts)
  ]
  Json.mkObj [
    ("pkgDir", toJson pkg.dir.toString),
    ("relConfigFile", toJson pkg.relConfigFile.toString),
    ("lakeOpts", nameMapStrJ lakeOpts),
    ("pkg", Json.mkObj [
      ("origName", toJson pkg.origName.toString),
      ("bootstrap", toJson pkg.bootstrap),
      ("srcDir", toJson pkg.config.srcDir.toString),
      ("buildDir", toJson pkg.config.buildDir.toString),
      ("leanLibDir", toJson pkg.config.leanLibDir.toString),
      ("nativeLibDir", toJson pkg.config.nativeLibDir.toString),
      ("binDir", toJson pkg.config.binDir.toString),
      ("packagesDir", toJson pkg.config.packagesDir.toString),
      ("precompileModules", toJson pkg.precompileModules),
      ("moreGlobalServerArgs", toJson pkg.moreGlobalServerArgs),
      ("hasExtraDepTargets", toJson (!pkg.extraDepTargets.isEmpty)),
      ("hasExternLibs", toJson (!pkg.externLibs.isEmpty)),
      ("enableArtifactCache", toJson pkg.enableArtifactCache?),
      ("restoreAllArtifacts", toJson pkg.restoreAllArtifacts?),
      ("lean", leanCfgJ pkg.config.toLeanConfig),
      ("defaultTargets", toJson (pkg.defaultTargets.map (·.toString))),
      ("customTargets", toJson customDecls),
      ("libs", Json.arr libs),
      ("exes", Json.arr exes),
      ("deps", Json.arr deps)
    ])
  ]

/-- Evaluate a single standalone `lakefile.lean` package with `lakeOpts` and write `pkgConfigJ` to `out`. -/
unsafe def pkgConfig (installPath out lakefile optsJson : String) : IO Unit := do
  let baseCfg ← loadConfigHere installPath
  let lakefilePath := System.FilePath.mk lakefile
  let some pkgDir := lakefilePath.parent | throw <| IO.userError s!"pkg-config: {lakefile} has no parent"
  let some relCfg := lakefilePath.fileName | throw <| IO.userError s!"pkg-config: {lakefile} has no filename"
  let pairs : Array (String × String) ← match Json.parse optsJson >>= fromJson? with
    | .ok a => pure a
    | .error e => throw <| IO.userError s!"pkg-config: invalid opts JSON: {e}"
  let lakeOpts : NameMap String := pairs.foldl (init := {}) fun m (k, v) => m.insert (stringToLegalOrSimpleName k) v
  let cfg : LoadConfig := {
    baseCfg with
    wsDir := pkgDir
    pkgDir := pkgDir
    relConfigFile := System.FilePath.mk relCfg
    configFile := lakefilePath
    lakeOpts
    reconfigure := true
  }
  let (pkg?, log) ← (Lake.loadPackage cfg).run?
  let some pkg := pkg? | throw <| IO.userError s!"pkg-config failed for {lakefile}: {log}"
  let pid ← IO.Process.getPID
  let nanos ← IO.monoNanosNow
  let tmp := System.FilePath.mk s!"{out}.tmp.{pid}.{nanos}"
  IO.FS.writeFile tmp (pkgConfigJ pkg lakeOpts).compress
  IO.FS.rename tmp (System.FilePath.mk out)

def seedModJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  Json.mkObj [
    ("name", toJson mod.name),
    ("file", toJson mod.leanFile.toString),
    ("relFile", toJson mod.relLeanFile.toString),
    ("pkgId", toJson mod.pkg.id?),
    ("pkgBaseName", toJson mod.pkg.baseName),
    ("pkgKeyName", toJson mod.pkg.keyName),
    ("pkgPrettyName", toJson mod.pkg.prettyName),
    ("libName", toJson mod.lib.name),
    ("settings", settingsJ frontend mod),
    ("leanArgs", toJson mod.leanArgs),
    ("weakLeanArgs", toJson mod.weakLeanArgs),
    ("serverOptions", serverSettingsJ frontend mod),
    ("precompile", toJson mod.shouldPrecompile),
    ("allowNonModules", toJson mod.allowNonModules),
    ("requiresModuleSystem", toJson mod.requiresModuleSystem),
    ("hasNatives", toJson (hasNatives mod.lib))
  ]

/-- Switch `ws`'s Lean/Lake install to Leap's prepared sysroot `nativesSysroot` and disable Lake's cloud
cache so `workspaceMeta`, `natives`, and `natives-check` all execute native builds and freshness checks
with the same workspace configuration while loading the workspace under the shared toolchain prefix and
ambient process environment. -/
unsafe def withNativesSysroot (ws : Workspace) (nativesSysroot : System.FilePath) : IO Workspace := do
  let install ← LeanInstall.get nativesSysroot (collocated := true)
  return { ws with lakeEnv := { ws.lakeEnv with lean := install, lake := .ofLean install, noCache := true } }

/-- Build native inputs for the `PACKAGE LIBRARY` specs in `lines`, writing the result JSON to `out`. -/
unsafe def buildNativesLines (ws : Workspace) (lines : Array String) (out : System.FilePath) : IO Unit := do
  let libs ← lines.mapM fun line => do
    let [pkg, lib] := line.splitOn " " | throw <| IO.userError s!"natives: a line is a package and a library: `{line}`"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some l := p.leanLibs.find? (·.name.toString == lib) | throw <| IO.userError s!"no library {lib} in package {pkg}"
    return l
  -- Signal the runtime to activate native-build child env overrides (`PATH`, `LAKE_NO_CACHE`, `LEAP_TOOLCHAIN`)
  -- strictly for the duration of `ws.runBuild` (deactivated when `out` is atomically renamed below).
  let envStartTmp := System.FilePath.mk (out.toString ++ ".env-start.tmp")
  let envStart := System.FilePath.mk (out.toString ++ ".env-start")
  IO.FS.writeFile envStartTmp ""
  IO.FS.rename envStartTmp envStart
  let rows ← ws.runBuild do
    let jobs ← libs.mapM fun lib => withCurrPackage lib.pkg do
      let dep ← lib.extraDep.fetch
      let objs ← lib.moreLinkObjs.mapM (·.fetchIn lib.pkg)
      let externs ← lib.pkg.externLibs.mapM (·.static.fetch)
      let dynlibs ← lib.moreLinkLibs.mapM (·.fetchIn lib.pkg)
      let objs := Job.collectArray (objs ++ externs) "natives:objects"
      let dynlibs := Job.collectArray dynlibs "natives:libraries"
      let job ← dep.bindM (sync := true) fun _ => objs.bindM (sync := true) fun (os : Array System.FilePath) =>
        dynlibs.mapM (sync := true) fun (ls : Array Lake.Dynlib) =>
          pure <| Json.mkObj [("package", toJson lib.pkg.baseName), ("library", toJson lib.name),
            ("objects", toJson (os.map (·.toString))), ("libraries", toJson (ls.map (·.path.toString)))]
      return job
    return Job.collectArray jobs "natives"
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp (Json.arr rows).compress
  IO.FS.rename tmp out

/-- `x` with the jobs it starts kept from the build's monitor, which would count an out-of-date module's job as the
build's failure. -/
def unmonitored (x : FetchM α) : FetchM α := .ofFn fun fetch pkg? stack store ctx log => do
  x.toFn fetch pkg? stack store { ctx with registeredJobs := ← mkJobQueue } log

/-- Build a `noBuild` `BuildContext` for direct per-library freshness checks without Lake's 100 ms monitor polling
loop, matching `Lake.mkBuildContext` for `macosxDeploymentTarget?` and bootstrap `leanIncludeDirs`. -/
def mkNoBuildContext (ws : Workspace) (jobs : JobQueue) : BaseIO BuildContext := return {
  opaqueWs := ws
  toBuildConfig := {
    noBuild := true
    verbosity := .quiet
    macosxDeploymentTarget? := ← id do
      if System.Platform.isOSX then
        return some <| (← IO.getEnv "MACOSX_DEPLOYMENT_TARGET").getD "99.0"
      else
        return none
  }
  registeredJobs := jobs
  leanTrace := .ofHash (pureHash ws.lakeEnv.leanGithash)
    s!"Lean {Lean.versionStringCore}, commit {ws.lakeEnv.leanGithash}"
  leanIncludeDirs := ← ws.packages.mapM fun pkg => do
    unless pkg.bootstrap do
      return none
    let dir := pkg.bootstrapIncludeDir
    let mut trace := BuildTrace.nil "Lean includes"
    for header in #["lean.h", "config.h", "version.h", "mimalloc.h"] do
      let leanH := TextFilePath.mk <| dir / "lean" / header
      match ← (computeTrace (n := IO) leanH).toBaseIO with
      | .ok fileTrace => trace := trace.mix fileTrace
      | .error (.noFileOrDirectory ..) => continue
      | _ => return none
    return some (dir, trace)
}

/-- Check whether each `PACKAGE LIBRARY` spec in `lines` has all native inputs up to date under Lake's
`noBuild := true` without running any compiler or build action, writing `[{"package", "library", "upToDate", "objects",
"libraries"}]` atomically to `out`. Runs each library directly via `FetchT.run` in a fresh `BuildStore` and drains
all registered child jobs before emitting the per-library observation separator, avoiding `Monitor.main`'s 100 ms
poll sleep and preventing cross-library observation bleed. -/
unsafe def nativesCheckLines (ws : Workspace) (nativesSysroot : System.FilePath) (lines : Array String) (out : System.FilePath) : IO Unit := do
  let libs ← lines.mapM fun line => do
    let [pkg, lib] := line.splitOn " " | throw <| IO.userError s!"natives-check: a line is a package and a library: `{line}`"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some l := p.leanLibs.find? (·.name.toString == lib) | throw <| IO.userError s!"no library {lib} in package {pkg}"
    return l
  let sepTmp := System.FilePath.mk (out.toString ++ ".sep.tmp")
  let sep := System.FilePath.mk (out.toString ++ ".sep")
  let mut rows : Array Json := Array.mkEmpty libs.size
  for lib in libs do
    -- Resolve `nativesSysroot` inside each library's observation segment so `LEAN_CC`/`CC`/`LEAN_AR`/`AR`
    -- and bundled tool probes invalidate per-library `natives-check` rows without polluting workspace plans.
    let wsNat ← withNativesSysroot ws nativesSysroot
    let jobs ← mkJobQueue
    let bctx ← mkNoBuildContext wsNat jobs
    let fetch : FetchM (Job (Array String × Array String)) := withCurrPackage lib.pkg do
      let dep ← lib.extraDep.fetch
      let objs ← lib.moreLinkObjs.mapM (·.fetchIn lib.pkg)
      let externs ← lib.pkg.externLibs.mapM (·.static.fetch)
      let dynlibs ← lib.moreLinkLibs.mapM (·.fetchIn lib.pkg)
      let objs := Job.collectArray (objs ++ externs) "natives-check:objects"
      let dynlibs := Job.collectArray dynlibs "natives-check:libraries"
      dep.bindM (sync := true) fun _ => objs.bindM (sync := true) fun (os : Array System.FilePath) =>
        dynlibs.mapM (sync := true) fun (ls : Array Lake.Dynlib) =>
          pure (os.map (·.toString), ls.map (·.path.toString))
    let fetchRes ← (fetch.run.run'.run bctx).run Log.empty
    let mainRes ← match fetchRes with
      | .ok job _ => pure (some job.task.get)
      | .error _ _ => pure none
    -- Drain every job registered during this library's check before switching segments so no
    -- background task reads files after the separator, and detect any required failure/rebuild.
    let mut regIdx := 0
    let mut regOk := true
    repeat
      let reg ← jobs.get
      if regIdx >= reg.size then break
      let j := reg[regIdx]!
      regIdx := regIdx + 1
      let r := j.task.get
      let st := r.state
      let logFailed := st.log.hasEntries && st.log.maxLv ≥ .error
      let errRes := match r with | .error _ _ => true | .ok _ _ => false
      if st.wantsRebuild || (!j.optional && (errRes || logFailed)) then
        regOk := false
    let row := match mainRes with
      | some (.ok (os, ls) st) =>
        let logFailed := st.log.hasEntries && st.log.maxLv ≥ .error
        if regOk && !st.wantsRebuild && !logFailed then
          Json.mkObj [
            ("package", toJson lib.pkg.baseName),
            ("library", toJson lib.name),
            ("upToDate", toJson true),
            ("objects", toJson os),
            ("libraries", toJson ls)]
        else
          Json.mkObj [
            ("package", toJson lib.pkg.baseName),
            ("library", toJson lib.name),
            ("upToDate", toJson false),
            ("objects", Json.arr #[]),
            ("libraries", Json.arr #[])]
      | _ =>
        Json.mkObj [
          ("package", toJson lib.pkg.baseName),
          ("library", toJson lib.name),
          ("upToDate", toJson false),
          ("objects", Json.arr #[]),
          ("libraries", Json.arr #[])]
    rows := rows.push row
    IO.FS.writeFile sepTmp ""
    IO.FS.rename sepTmp sep
  try IO.FS.removeFile sep catch _ => pure ()
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp (Json.arr rows).compress
  IO.FS.rename tmp out

/-- The modules the file `modules` lists whose `.olean` files Lake's build would take as they are: its no-build check of
each module's artifacts against its source, its imports' artifacts, its options and the toolchain, whose githash is
`githash` (stock Lean's, which the traces of stock's builds hold; the workspace is loaded under this program's, so that
its configuration caches are its own). Written to the file `out`: a JSON object, by module, of its `.olean`'s path. -/
unsafe def stock (ws : Workspace) (modules out : System.FilePath) (githash : String) : IO Unit := do
  let ws := { ws with lakeEnv := { ws.lakeEnv with githashOverride := githash } }
  let mods := (← IO.FS.lines modules).filterMap (ws.findModule? ·.toName)
  let rows ← ws.runBuild (cfg := { noBuild := true, verbosity := .quiet }) do
    let jobs ← mods.mapM fun mod => unmonitored do return (← mod.elabArts.fetch).mapResult (sync := true) fun
      | .ok _ s => .ok (some (mod.name.toString, mod.oleanFile.toString)) { s with log := {} }
      -- Out of date, or an import is: Lake would build it.
      | .error _ s => .ok none { s with log := {}, wantsRebuild := false }
    return Job.collectArray jobs "stock"
  IO.FS.writeFile out (Json.mkObj (rows.toList.filterMap id |>.map fun (m, f) => (m, toJson f))).compress

/-- The jobs registered in `jobs` (those registered while they run included) that would build something or, being
required, failed, each with its log. -/
def wouldBuild (jobs : JobQueue) : BaseIO (Array String) := do
  let mut found := #[]
  let mut i := 0
  repeat
    let registered ← jobs.get
    if i >= registered.size then break
    let j := registered[i]!
    i := i + 1
    let r := j.task.get
    -- A failure as Lake's monitor counts one: an error, or an error-level entry in the job's log.
    let errored := match r with | .error .. => true | .ok .. => false
    let logFailed := r.state.log.hasEntries && r.state.log.maxLv ≥ .error
    if r.state.wantsRebuild || (!j.optional && (errored || logFailed)) then
      found := found.push s!"{j.caption}: {r.state.log.toString}"
  return found

/-- How Lake's build of the modules the file `modules` lists (`lake --old --no-cache build +M…`, as stock's measured
builds run it, each module's default facet) runs, for
stock Lean of `githash` (as `stock`), from Lake's own build graph, checked without building. Written to the file `out`:
a JSON object with the toolchain's C compiler `cc`, Lake's `LEAN_PATH` (`leanPath`), by module (`modules`) and by
library (`libraries`).

A module's `lean`: `lean ARGS FILE -o OLEAN -i ILEAN -c C --setup SETUP --json`, ARGS its `leanArgs`, SETUP the
JSON `setup` (Lake's `setup` facet: its options, import artifacts and the libraries loaded into it); `depHash`, the
hash of Lake's inputs of the module's build (its source, its imports' artifacts, the libraries it loads, its options and
the toolchain). A module that postpones its compilation (`compiler.postponeCompile`), whose C file Lake's `leanir`
writes in a run of its own, is refused. Every job of Lake's graph this reads must be up to date: Lake's build would
build nothing.

Its native work, from the jobs Lake's build registers: `object`, when Lake compiles its C file (`M:c.o`): the
arguments ARGS of `cc -c -o OBJECT C ARGS`; `dynlib`, when Lake links its shared library (`M:dynlib`): the library's
file name `file` and the arguments `link` of `cc -shared -o FILE @RSP`, the response file listing OBJECT and then
`link`; and `libraries`, the libraries of the root package whose link (`L:shared`) is charged to the module. A
library's link (`libraries`: its file name `file`, the modules whose objects it links in order, `objects`, and the
arguments `link` after them) is charged to the one module that imports a module of the library from another library
with the fewest transitive imports (ties by name), the earliest of its importers Lake can build. The native work of
dependency packages' modules and libraries is their build's, not the listed modules'. -/
unsafe def stockNative (ws : Workspace) (modules out : System.FilePath) (githash : String) : IO Unit := do
  let ws := { ws with lakeEnv := { ws.lakeEnv with githashOverride := githash } }
  let lean := ws.lakeEnv.lean
  if Lean.Internal.hasLLVMBackend () then
    throw <| IO.userError "stock-native: a toolchain with the LLVM backend writes bitcode, which this does not run"
  let mods ← (← IO.FS.lines modules).mapM fun name => do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
    return mod
  let jobs ← mkJobQueue
  -- Stock's measured builds run `lake --old --no-cache build` (bench/stock-wall.py): their freshness is Lake's
  -- modification-time check.
  let bctx ← mkNoBuildContext ws jobs
  let bctx := { bctx with toBuildConfig := { bctx.toBuildConfig with oldMode := true } }
  let fetch : FetchM (Job (Array ((ModuleSetup × String) × Array Lake.Module × Nat))) := do
    let js ← mods.mapM fun mod => withCurrPackage mod.pkg do
      let build ← mod.irArts.fetch
      let presetup ← mod.presetup.fetch
      let imports ← (← mod.imports.fetch).await
      let closure ← (← mod.transImports.fetch).await
      let setup := ((← mod.setup.fetch).zipWith (fun setup pre => (setup, toString pre.trace.hash)) presetup).add build
      return setup.map (sync := true) fun setup => (setup, imports, closure.size)
    return Job.collectArray js "stock-native"
  let refuseStale : IO Unit := do
    let stale ← wouldBuild jobs
    unless stale.isEmpty do
      throw <| IO.userError s!"stock-native: Lake's build would build {stale.size} jobs:\n{"\n".intercalate (stale.toList.take 20)}"
  let setups ← match ← (fetch.run.run'.run bctx).run Log.empty with
    | .ok job _ => match job.task.get with
      | .ok setups _ => pure setups
      | .error _ s => do refuseStale; throw <| IO.userError s!"stock-native: Lake's setups failed:\n{s.log.toString}"
    | .error _ log => throw <| IO.userError s!"stock-native: Lake's build graph failed:\n{log.toString}"
  let mut objects : NameSet := {}
  let mut dynlibs : NameSet := {}
  let mut libraries : Array LeanLib := #[]
  for job in ← jobs.get do
    let (target, kind) := match job.caption.splitOn ":" with
      | [t, k] => (t.toName, k)
      | _ => (.anonymous, "")
    if kind == "shared" then
      if let some lib := ws.root.leanLibs.find? (·.name == target) then
        libraries := libraries.push lib
    else if kind == "c.o" || kind == "dynlib" then
      let some mod := ws.findModule? target | throw <| IO.userError s!"stock-native: no module {target} for {job.caption}"
      if mod.pkg.baseName == ws.root.baseName then
        unless mods.any (·.name == target) do
          throw <| IO.userError s!"stock-native: Lake builds {job.caption} of a module not listed"
        if kind == "c.o" then objects := objects.insert target else dynlibs := dynlibs.insert target
  let linkFlags := #["-L", lean.leanLibDir.toString] ++ lean.ccLinkFlags true
  let refuseLinked (lib : LeanLib) := do
    unless lib.moreLinkObjs.isEmpty && lib.moreLinkLibs.isEmpty && lib.pkg.externLibs.isEmpty do
      throw <| IO.userError s!"stock-native: library {lib.name} links objects or libraries of its own"
  let mut libRows : Array (String × Json) := #[]
  let mut charged : NameMap (Array String) := {}
  for lib in libraries do
    refuseLinked lib
    let libModules : FetchM (Array Lake.Module) := do (← lib.modules.fetch).await
    let libMods ← match ← (libModules.run.run'.run bctx).run Log.empty with
      | .ok ms _ => pure ms
      | .error _ log => throw <| IO.userError s!"stock-native: modules of {lib.name}:\n{log.toString}"
    for m in libMods do
      unless objects.contains m.name do
        throw <| IO.userError s!"stock-native: {lib.name}'s link has no object of {m.name}"
    let importers := (mods.zip setups).filter fun (mod, _, imports, _) =>
      mod.lib.name != lib.name && imports.any fun i => i.lib.name == lib.name && i.pkg.baseName == lib.pkg.baseName
    let some (importer, _) := importers.foldl (init := none) fun best (mod, _, _, size) =>
        match best with
        | some (b, bsize) => if size < bsize || (size == bsize && mod.name.toString < b.name.toString) then some (mod, size) else best
        | none => some (mod, size)
      | throw <| IO.userError s!"stock-native: no listed module imports library {lib.name}"
    charged := charged.insert importer.name ((charged.getD importer.name #[]).push lib.name.toString)
    libRows := libRows.push (lib.name.toString, Json.mkObj [
      ("file", toJson lib.sharedLibFileName.toString),
      ("objects", toJson (libMods.map (·.name.toString))),
      ("link", toJson (lib.weakLinkArgs ++ lib.linkArgs ++ linkFlags))])
  refuseStale
  let rows ← (mods.zip setups).mapM fun (mod, (setup, depHash), _, _) => do
    if setup.isModule && Lean.Compiler.compiler.postponeCompile.get setup.options.toOptions then
      throw <| IO.userError s!"module {mod.name}: its C file is written by `leanir` (`compiler.postponeCompile`)"
    let native := objects.contains mod.name || dynlibs.contains mod.name
    if native then
      -- Lake's object of a module on Linux: `Module.coExport` (the default `nativeFacets`, the C backend), compiled
      -- with the toolchain's own include directory from the C file its `lean -c` wrote.
      unless mod.backend matches .default | .c do
        throw <| IO.userError s!"module {mod.name}: compiled with the LLVM backend"
      unless (mod.nativeFacets true).map (·.name) == #[Module.oExportFacet] do
        throw <| IO.userError s!"module {mod.name}: compiled with its library's own `nativeFacets`"
      if mod.pkg.bootstrap then
        throw <| IO.userError s!"module {mod.name}: compiled in a bootstrap package"
    if dynlibs.contains mod.name then refuseLinked mod.lib
    let object := if objects.contains mod.name then
      toJson (#["-I", lean.includeDir.toString] ++ lean.ccFlags ++ mod.weakLeancArgs ++ mod.leancArgs ++ #["-DLEAN_EXPORTING"])
    else Json.null
    let dynlib := if dynlibs.contains mod.name then
      Json.mkObj [("file", toJson s!"{mod.dynlibName}.{sharedLibExt}"), ("link", toJson (mod.weakLinkArgs ++ mod.linkArgs ++ linkFlags))]
    else Json.null
    return (mod.name.toString, Json.mkObj [
      ("setup", toJson setup), ("depHash", toJson depHash), ("leanArgs", toJson (mod.weakLeanArgs ++ mod.leanArgs)),
      ("object", object), ("dynlib", dynlib), ("libraries", toJson (charged.getD mod.name #[]))])
  IO.FS.writeFile out (Json.mkObj [
    ("cc", toJson lean.cc.toString), ("leanPath", toJson ws.leanPath.toString),
    ("modules", Json.mkObj rows.toList), ("libraries", Json.mkObj libRows.toList)]).compress

/-- Emit slim workspace metadata (packages, libraries, globs, target roots) to `out` so the Rust driver scans all
module headers in parallel; when `nativesOut` is non-empty, read reached `PACKAGE LIBRARY` lines from stdin, build
their native inputs inside the already-loaded workspace without a second resolver invocation, and immediately run a
`noBuild` freshness check (`nativesOut ++ ".check"`) so subsequent cached-plan builds skip spawning `natives-check`. -/
unsafe def workspaceMeta (ws : Workspace) (out keep nativesSysroot nativesOut : System.FilePath) (specs : List String) : IO Unit := do
  let frontend ← getOptionDecls
  maybeWriteFrontendOptions frontend
  let noTargets := specs == ["--no-targets"]
  let (targets, custom) ← if noTargets then pure (#[], #[]) else resolveTargets ws specs
  let keptText? ←
    if noTargets then pure none
    else if (← keep.pathExists) then
      try some <$> IO.FS.readFile keep catch _ => pure none
    else pure none
  let rootMods ← if (keptText?.getD "").isEmpty then pure #[] else rootModules ws
  let mut seeds : Array Json := #[]
  let mut seenSeeds : NameSet := {}
  for (_, mods) in targets do
    for mod in mods do
      unless seenSeeds.contains mod.name do
        seenSeeds := seenSeeds.insert mod.name
        seeds := seeds.push (seedModJ frontend mod)
  for mod in rootMods do
    unless seenSeeds.contains mod.name do
      seenSeeds := seenSeeds.insert mod.name
      seeds := seeds.push (seedModJ frontend mod)
  -- Emit libraries and executables in exact `Workspace.findModule?`/`findTargetModule?` search order:
  -- packages forward, each package's libs/exes reversed.
  let mut optsByPkg : NameMap (NameMap String) := NameMap.empty.insert ws.root.baseName {}
  for pkg in ws.packages do
    for dep in pkg.depConfigs.reverse do
      unless optsByPkg.contains dep.name do
        optsByPkg := optsByPkg.insert dep.name dep.opts
  let mut libs : Array Json := #[]
  let mut exes : Array Json := #[]
  let mut packages : Array Json := #[]
  let mut pkgConfigs : Array Json := #[]
  for pkg in ws.packages do
    if pkg.relConfigFile.extension == some "lean" then
      pkgConfigs := pkgConfigs.push (pkgConfigJ pkg (optsByPkg.getD pkg.baseName {}))
    let customDecls := pkg.targetDecls.filterMap fun d =>
      if d.kind.isAnonymous then some d.name.toString else none
    packages := packages.push <| Json.mkObj [
      ("baseName", toJson pkg.baseName),
      ("keyName", toJson pkg.keyName),
      ("defaultTargets", toJson (pkg.defaultTargets.map (·.toString))),
      ("customTargets", toJson customDecls)
    ]
    for lib in pkg.leanLibs.reverse do
      libs := libs.push <| Json.mkObj [
        ("pkgId", toJson pkg.id?),
        ("pkgBaseName", toJson pkg.baseName),
        ("pkgKeyName", toJson pkg.keyName),
        ("pkgPrettyName", toJson pkg.prettyName),
        ("pkgDir", toJson pkg.dir.toString),
        ("name", toJson lib.name),
        ("srcDir", toJson lib.srcDir.toString),
        ("roots", toJson (lib.config.roots.map (·.toString))),
        ("globs", Json.arr (lib.config.globs.map globJ)),
        ("settings", libSettingsJ frontend lib),
        ("leanArgs", toJson lib.leanArgs),
        ("weakLeanArgs", toJson lib.weakLeanArgs),
        ("serverOptions", libServerSettingsJ frontend lib),
        ("precompile", toJson lib.precompileModules),
        ("allowNonModules", toJson lib.allowNonModules),
        ("requiresModuleSystem", toJson lib.requiresModuleSystem),
        ("hasNatives", toJson (hasNatives lib)),
        ("elabOnlyDefault", toJson (lib.defaultFacets.all (· == LeanLib.elabArtsFacet)))
      ]
    for exe in pkg.leanExes.reverse do
      exes := exes.push <| Json.mkObj [
        ("pkgBaseName", toJson pkg.baseName),
        ("pkgKeyName", toJson pkg.keyName),
        ("name", toJson exe.name),
        ("file", toJson exe.file.toString),
        ("rootSrcStem", toJson (exe.root.srcPath "").toString),
        ("root", seedModJ frontend exe.root)
      ]
  let env := ws.augmentedEnvVars.map fun (name, value) => Json.arr #[toJson name, toJson value]
  let customTargets := custom.map fun (pkg, target) => Json.mkObj [("package", toJson pkg), ("target", toJson target)]
  -- The modules the targets build without their IR: requested only through `elabOnly` targets.
  let isElabOnly (row : Json) := (row.getObjValAs? Bool "elabOnly").toOption == some true
  let irMods : NameSet := targets.foldl (init := {}) fun acc (row, mods) =>
    if isElabOnly row then acc else mods.foldl (·.insert ·.name) acc
  let elabOnlyMods := (targets.filter (isElabOnly ·.1)).flatMap (·.2.map (·.name)) |>.filter (!irMods.contains ·)
  let payload := (Json.mkObj [
    ("root", toJson ws.root.id?),
    ("rootBaseName", toJson ws.root.baseName),
    ("targets", Json.arr (targets.map (·.1))),
    ("seedModules", Json.arr seeds),
    ("rootModules", toJson (rootMods.map (·.name.toString))),
    ("keptChecked", toJson (!noTargets)),
    ("keptText", match keptText? with | none => Json.null | some s => toJson s),
    ("libs", Json.arr libs),
    ("exes", Json.arr exes),
    ("packages", Json.arr packages),
    ("env", Json.arr env),
    ("customTargets", Json.arr customTargets),
    ("elabOnlyTargets", toJson elabOnlyMods),
    ("rootLeanOptions", leanOptionsJ frontend ws.leanOptions),
    ("rootLeanArgs", toJson ws.leanArgs),
    ("moreGlobalServerArgs", toJson ws.root.moreGlobalServerArgs),
    ("rootServerOptions", leanOptionsJ frontend ws.serverOptions),
    ("pkgConfigs", Json.arr pkgConfigs)
  ]).compress
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp payload
  IO.FS.rename tmp out
  if !nativesOut.toString.isEmpty then
    let stdin ← IO.getStdin
    let input ← stdin.readToEnd
    let rawLines := input.splitOn "\n" |>.map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray
    let mut nativeLines : Array String := #[]
    let mut checkOnlyLines : Array String := #[]
    let mut stockReq : Option (String × String × String) := none
    for line in rawLines do
      if line.startsWith "@STOCK\t" then
        let parts := line.splitOn "\t"
        if parts.length == 4 then
          stockReq := some (parts[1]!, parts[2]!, parts[3]!)
      else if line.startsWith "@NATIVES_CHECK\t" then
        let parts := line.splitOn "\t"
        if parts.length == 2 && !parts[1]!.isEmpty then
          checkOnlyLines := checkOnlyLines.push parts[1]!
      else
        nativeLines := nativeLines.push line
    if !nativeLines.isEmpty && nativesOut.toString != "@stdin" then
      let wsNat ← withNativesSysroot ws nativesSysroot
      buildNativesLines wsNat nativeLines nativesOut
      let checkLines := (nativeLines ++ checkOnlyLines).qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
        if acc.back? == some s then acc else acc.push s
      nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (nativesOut.toString ++ ".check"))
    else if !checkOnlyLines.isEmpty && nativesOut.toString != "@stdin" then
      -- Trigger `LEAP_OBSERVED_AFTER_RENAME` without touching `.env-start` so per-library `noBuild`
      -- verification runs under the ambient environment and never executes build actions twice on retry.
      let tmp := System.FilePath.mk (nativesOut.toString ++ ".tmp")
      IO.FS.writeFile tmp "[]"
      IO.FS.rename tmp nativesOut
      let checkLines := checkOnlyLines.qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
        if acc.back? == some s then acc else acc.push s
      nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (nativesOut.toString ++ ".check"))
    if let some (stockModules, stockOut, stockGithash) := stockReq then
      let wsStock := { ws with lakeEnv := { ws.lakeEnv with noCache := true } }
      stock wsStock stockModules stockOut stockGithash

/-- Build custom Lake `target` declarations listed in `targetsFile` (one `PACKAGE TARGET` line each). -/
unsafe def customTargets (ws : Workspace) (targetsFile : System.FilePath) : IO Unit := do
  let specs ← (← IO.FS.lines targetsFile).mapM fun line => do
    let [pkg, target] := line.splitOn " " | throw <| IO.userError s!"{targetsFile}: a line is a package and a target"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some decl := p.findTargetDecl? target.toName | throw <| IO.userError s!"no target {target} in package {pkg}"
    unless decl.kind.isAnonymous do
      throw <| IO.userError s!"{target} in package {pkg} is not a custom target"
    return (p, decl.name)
  let _ ← ws.runBuild do
    let jobs ← specs.mapM fun (pkg, name) => withCurrPackage pkg do
      return (← (pkg.target name).fetch).toOpaque
    return Job.mixArray jobs

/-- The libraries the file `libraries` lists, a line `PACKAGE LIBRARY` each: each one's extra dependency targets built
(its `extraDep` facet: `needs`, `extraDepTargets`, its package's), and what its precompiled modules' native code links
(`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s as static libraries) built, by Lake's build of the
workspace; written to the file `out`, a row per library: its package and name, `objects` and `libraries`. -/
unsafe def natives (ws : Workspace) (nativesSysroot libraries out : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines libraries).map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  let readyTmp := System.FilePath.mk (out.toString ++ ".ready.tmp")
  let ready := System.FilePath.mk (out.toString ++ ".ready")
  IO.FS.writeFile readyTmp ""
  IO.FS.rename readyTmp ready
  let wsNat ← withNativesSysroot ws nativesSysroot
  buildNativesLines wsNat lines out
  let checkLines := lines.qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
    if acc.back? == some s then acc else acc.push s
  nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (out.toString ++ ".check"))

/-- Check whether each library in `libraries` (`PACKAGE LIBRARY` lines) has all native inputs up to date under Lake's
`noBuild := true` without running any compiler or build action, writing `[{"package", "library", "upToDate", "objects",
"libraries"}]` atomically to `out`. -/
unsafe def nativesCheck (ws : Workspace) (nativesSysroot libraries out : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines libraries).map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  let readyTmp := System.FilePath.mk (out.toString ++ ".ready.tmp")
  let ready := System.FilePath.mk (out.toString ++ ".ready")
  IO.FS.writeFile readyTmp ""
  IO.FS.rename readyTmp ready
  nativesCheckLines ws nativesSysroot lines out

/-- The root package's test or lint driver (`kind`, `test` or `lint`) as `lake test` and `lake lint` resolve it
(`Package.resolveDriver`), in the file `out`: `kind` `script`, `exe` or `lib` with the driver's `package`, `name`, its
target spec `target` and its configured `args`; `error` for a driver Lake cannot resolve or `none` when none is
configured, with Lake's `message`; and `builtinLint`, whether `lake lint` runs builtin lints (the package's
`builtinLint`). -/
unsafe def driver (ws : Workspace) (kind : String) (out : System.FilePath) : IO Unit := do
  let root := ws.root
  let (configured, args) := if kind == "test" then (root.testDriver, root.testDriverArgs) else (root.lintDriver, root.lintDriverArgs)
  let builtinLint := ("builtinLint", toJson (kind == "lint" && root.config.builtinLint? == some true))
  let failed (k message : String) := Json.mkObj [("kind", k), ("message", message), builtinLint]
  let row ← try
      let (pkg, name) ← (root.resolveDriver kind configured).run (mkLakeContext ws)
      let target := if pkg.baseName == root.baseName then name else s!"{pkg.prettyName}/{name}"
      let found (k : String) := Json.mkObj [("kind", k), ("package", pkg.prettyName), ("name", name),
        ("target", target), ("args", toJson args), builtinLint]
      if (pkg.scripts.find? name.toName).isSome then pure (found "script")
      else if (pkg.findLeanExe? name.toName).isSome then pure (found "exe")
      else if kind == "test" && (pkg.findLeanLib? name.toName).isSome then pure (found "lib")
      else
        let what := if kind == "test" then "script, executable, or library" else "script or executable"
        pure (failed "error" s!"{root.prettyName}: invalid {kind} driver: unknown {what} '{name}'")
    catch e => pure (failed (if configured.isEmpty then "none" else "error") (toString e))
  IO.FS.writeFile out row.compress

/-- Run the script `name` of package `pkg` with the arguments `args`, as `lake test` and `lake lint` run a script
driver (`Script.run`): the process exits with its exit code. -/
unsafe def script (ws : Workspace) (pkg name : String) (args : List String) : IO Unit := do
  let some p := ws.findPackageByName? pkg.toName | throw <| IO.userError s!"unknown package '{pkg}'"
  let some s := p.scripts.find? name.toName | throw <| IO.userError s!"{p.prettyName}: unknown script '{name}'"
  let code ← (s.run args).run (mkLakeContext ws)
  IO.Process.exit code.toUInt8

/-- `leap-lake-options options TARGETS PREFIX`: the options of the modules the file TARGETS lists (`options`);
`leap-lake-options plan OUT PREFIX KEEP TARGET…`: the build plan of the Lake targets in the file OUT, with the other
packages' modules the file KEEP lists (`plan`);
`leap-lake-options natives LIBRARIES OUT PREFIX NATIVES-SYSROOT`: the native inputs of the libraries the file LIBRARIES
lists, built, in the file OUT (`natives`);
`leap-lake-options natives-check LIBRARIES OUT PREFIX NATIVES-SYSROOT`: read-only freshness check of LIBRARIES (`nativesCheck`);
`leap-lake-options custom-targets TARGETS PREFIX`: run custom Lake targets listed in TARGETS (`customTargets`);
`leap-lake-options stock MODULES OUT PREFIX GITHASH`: the modules the file MODULES lists whose `.olean` files are up to
date for stock Lean of GITHASH, with their paths, in the file OUT (`stock`);
`leap-lake-options stock-native MODULES OUT PREFIX GITHASH`: how Lake's build of the modules the file MODULES lists runs
their `lean` and their native work, for stock Lean of GITHASH, in the file OUT (`stockNative`);
`leap-lake-options driver KIND OUT PREFIX`: the root package's test or lint driver, in the file OUT (`driver`);
`leap-lake-options script PACKAGE NAME PREFIX ARG…`: package PACKAGE's script NAME run with the ARGs (`script`);
`leap-lake-options update PREFIX PACKAGE…`: `lake update` of the PACKAGEs, or of all (`update`). PREFIX is the
toolchain's installation. -/
unsafe def runMain : List String → IO Unit
  | ["frontend-options"] => frontendOptions
  | ["pkg-config", out, installPath, lakefile, optsJson] => pkgConfig installPath out lakefile optsJson
  | ["options", targetList, installPath] => do options (← loadWorkspaceHere installPath) targetList
  | "meta" :: out :: installPath :: keep :: nativesSysroot :: nativesOut :: specs => do
      workspaceMeta (← loadWorkspaceForCLI installPath) out keep nativesSysroot nativesOut specs
  | ["natives", libraries, out, installPath, nativesSysroot] => do
      natives (← loadWorkspaceHere installPath) nativesSysroot libraries out
  | ["natives-check", libraries, out, installPath, nativesSysroot] => do
      nativesCheck (← loadWorkspaceHere installPath) nativesSysroot libraries out
  | ["pkg-natives", pkgDir, relCfg, optsJson, libraries, out, installPath, nativesSysroot] => do
      natives (← loadStandaloneWorkspace installPath pkgDir relCfg optsJson) nativesSysroot libraries out
  | ["pkg-natives-check", pkgDir, relCfg, optsJson, libraries, out, installPath, nativesSysroot] => do
      nativesCheck (← loadStandaloneWorkspace installPath pkgDir relCfg optsJson) nativesSysroot libraries out
  | ["custom-targets", targetsFile, installPath] => do customTargets (← loadWorkspaceHere installPath) targetsFile
  | ["stock", modules, out, installPath, githash] => do stock (← loadWorkspaceHere installPath) modules out githash
  | ["stock-native", modules, out, installPath, githash] => do
      stockNative (← loadWorkspaceHere installPath) modules out githash
  | ["driver", kind, out, installPath] => do driver (← loadWorkspaceHere installPath) kind out
  | "script" :: pkg :: name :: installPath :: args => do script (← loadWorkspaceForCLI installPath) pkg name args
  | "update" :: installPath :: packages => do update installPath packages
  | _ => throw <| IO.userError <|
      "expected `options TARGETS PREFIX`, `plan OUT PREFIX KEEP TARGET…`, `natives LIBRARIES OUT PREFIX`, " ++
      "`custom-targets TARGETS PREFIX`, `stock MODULES OUT PREFIX GITHASH`, " ++
      "`stock-native MODULES OUT PREFIX GITHASH`, `driver KIND OUT PREFIX`, " ++
      "`script PACKAGE NAME PREFIX ARG…` or `update PREFIX PACKAGE…`"

end Leap.LakeOptions

unsafe def main (args : List String) : IO Unit :=
  Leap.LakeOptions.runMain args
