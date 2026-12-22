module

public import Lean
import LeapMeta.CompilerWorklists
import all Lean.Elab.MutualInductive
import all Lean.Elab.App
import all Lean.Meta.Tactic.Apply
import all Lean.Environment
import all Lean.CoreM
import all Lean.ExtraModUses
import all Lean.Namespace
import all Lean.Elab.StructInst
import Lean.Meta.Native
import Lean.Meta.PPBinder
import Lean.Elab.DeprecatedSyntax
import Lean.Util.ProfilerServer
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.Options
public import Lean.Elab.PreDefinition.Structural.Eqns
public import Lean.Meta.Tactic.Cbv.CbvSimproc
import all Lean.Meta.Tactic.Cbv.Main
import all Lean.Meta.Eqns
import all Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Meta.Match.DiteTree
public import Lean.Meta.Tactic.Cbv.Opaque
public import Lean.Meta.Tactic.Cbv.CbvEvalExt

/-!
Entry points of leap-elab's meta layer (`elab/META.md`), compiled by stock Lean to IR and run by its
interpreter. The environment, metavariable context and local context they receive are the engine's handles;
these functions only set up Lean's monad stack around a tactic elaborator.

An extern that reads changing engine state is `BaseIO`: Lean's compiler turns a call `f ()` of a pure `Unit → T`
extern into a closed term evaluated once per process. An `opaque` the meta host overrides reads each of its
parameters: otherwise its compiled `_redArg` variant drops them and the interpreter traps.
-/

public section

namespace Leap
open Lean Elab Meta

private def privateModule? : Name → Option Name
  | .num p 0 => if p.getRoot == `_private then some (p.replacePrefix `_private .anonymous) else privateModule? p
  | .num p _ | .str p _ => privateModule? p
  | .anonymous => none

structure LakeSetting where
  name : String
  value : LeanOptionValue
  frontend : Bool
  deriving FromJson

structure LakeModuleSettings where
  settings : Array LakeSetting
  package : Option PkgId
  deriving FromJson

structure LakeSetup where
  settings : Array LakeSetting
  options : Options
  package : Option PkgId

/-- The raw, typed setup options supplied to Lean's header import, including weak prefixes: Lake's settings over
the frontend's own default (`runFrontend`'s `Elab.async.setIfNotSet opts true`). -/
def importOptions (json : String) : IO LakeSetup := do
  let setup : LakeModuleSettings ← IO.ofExcept <| Json.parse json >>= fromJson?
  let async : LakeSetting := { name := Elab.async.name.toString, value := .ofBool true, frontend := true }
  let settings := if setup.settings.any (·.name == async.name) then setup.settings else #[async] ++ setup.settings
  let opts := settings.foldl (init := {}) fun opts s => opts.insert s.name.toName s.value.toDataValue
  return ⟨settings, opts, setup.package⟩

def installModulePackage (env : Environment) (setup : LakeSetup) : Environment :=
  env.setModulePackage setup.package

/-- Reparse Lake's settings after the header has run the imported initializers. An initializer
from an unrelated module in the same build can also have registered an option in the process. -/
def moduleOptions (env : Environment) (setup : LakeSetup) : IO (Array (String × String)) := do
  let ⟨settings, opts, _⟩ := setup
  let decls ← getOptionDecls
  let mut raw : Options := {}
  for entry in settings do
    let key := entry.name.toName
    let name := key.replacePrefix `weak .anonymous
    let imported := (decls.find? name).any fun decl =>
      let owner := env.getModuleIdxFor? decl.declName <|> (privateModule? decl.declName).bind env.getModuleIdx?
      owner.any fun i =>
        Elab.inServer.get opts || env.header.modules[i.toNat]!.irPhases != .runtime || getIRPhases env decl.declName != .runtime
    unless entry.frontend || imported do
      if key.getRoot == `weak then continue
      throw <| IO.userError s!"invalid -D parameter, unknown configuration option '{name}'\n\nIf the option is defined in a library, use '-D{`weak ++ name}' to set it conditionally"
    raw := raw.insert key entry.value.toDataValue
  let mut entries := #[]
  for (key, value) in ← Language.Lean.reparseOptions raw do
    let literal := match value with
      | .ofString s => reprStr s
      | _ => toString value
    entries := entries.push (key.toString, literal)
  return entries

/-- Source option literals applied to the caller's option snapshot, in scope order. Lean's internal options
(`withInPattern`'s `_inPattern`), which have no declaration, are Boolean. -/
def scopeOptions (base : Options) (entries : Array (String × String)) : IO Options := do
  let mut opts := base
  for (key, literal) in entries do
    let name := key.toName
    if name.isInternal then
      match literal with
      | "true" => opts := opts.insert name (.ofBool true)
      | "false" => opts := opts.insert name (.ofBool false)
      | _ => throw <| IO.userError s!"internal option `{name}` expects a Boolean literal, got {literal}"
      continue
    let decl ← getOptionDecl name
    let value ← match decl.defValue with
      | .ofBool _ =>
        if literal == "true" then pure (.ofBool true)
        else if literal == "false" then pure (.ofBool false)
        else throw <| IO.userError s!"option `{name}` expects a Boolean literal, got {literal}"
      | .ofNat _ =>
        match Syntax.decodeNatLitVal? literal with
        | some n => pure (.ofNat n)
        | none => throw <| IO.userError s!"option `{name}` expects a natural number literal, got {literal}"
      | .ofString _ =>
        match Syntax.decodeStrLit literal with
        | some s => pure (.ofString s)
        | none => throw <| IO.userError s!"option `{name}` expects a string literal, got {literal}"
      | _ => throw <| IO.userError s!"option `{name}` cannot be configured with a source literal"
    opts := opts.insert name value
  return opts

/-- Boolean and natural options the Lean caller changed since entering its frame, including resets. -/
def changedNativeOptions (base next : Options) : IO (Array (String × String)) := do
  let decls ← getOptionDecls
  let add (changes : Array (String × String)) (key : Name) := Id.run do
    let some decl := decls.find? key | return changes
    match decl.defValue with
    | .ofBool value => return changes.push (key.toString, toString (next.getBool key value))
    | .ofNat value => return changes.push (key.toString, toString (next.get key value))
    | _ => return changes
  let mut changes := #[]
  for (key, value) in next do
    if base.find? key != some value then changes := add changes key
  for (key, _) in base do
    unless next.contains key do changes := add changes key
  return changes

/-- The options inherited by native elaboration re-entered from Lean. -/
def coreOptions (ctx : Core.Context) : Options := ctx.options

def commandOptions (s : Command.State) : Options := s.scopes.head!.opts

/-- The heartbeat count the running command's budget starts from (`Core.Context.initHeartbeats`), the engine's. -/
@[extern "leap_init_heartbeats"] opaque initHeartbeats : BaseIO Nat

/-- Whether the running command's elaboration errors are discarded (`suppressElabErrors`: it has a parse error and
`showPartialSyntaxErrors` is unset), the engine's. -/
@[extern "leap_suppress_elab_errors"] opaque suppressElabErrors : BaseIO Bool

/-- `Command.Context.suppressElabErrors`. -/
def commandSuppressElabErrors (ctx : @& Command.Context) : Bool := ctx.suppressElabErrors

/-- The reference, macro scope and recursion depth a declaration elaborator inherits from its caller. -/
def commandDeclarationContext (ctx : @& Command.Context) : Syntax × Nat × Nat :=
  (ctx.ref, ctx.currMacroScope, ctx.currRecDepth)

/-- The native elaborator's declaration name generator (`Core.State.auxDeclNGen`), which Lean code run on its behalf
continues. -/
@[extern "leap_aux_decl_ngen"] opaque auxDeclNGen : BaseIO DeclNameGenerator

/-- Give the native elaborator the declaration name generator a run leaves (`Core.SavedState.restore` keeps it, so a
failed run's too). -/
@[extern "leap_set_aux_decl_ngen"] opaque setAuxDeclNGen : DeclNameGenerator → BaseIO Unit

/-- The file the build elaborates and its text's `FileMap`, which Lean code reads as `getFileName` and `getFileMap`. -/
initialize fileRef : IO.Ref (String × FileMap) ← IO.mkRef ("<leap>", default)

/-- The file Lean code runs in: `fileName`, whose text is `input`. -/
def setFile (fileName input : String) : IO (String × FileMap) := do
  let file := (fileName, FileMap.ofString input)
  fileRef.set file
  return file

/-- The command log shared with the native elaborator, including reported diagnostics and logged kinds. -/
@[extern "leap_current_messages"] opaque currentMessages : BaseIO MessageLog

/-- Return the log of an interpreted frame to its native caller. -/
@[extern "leap_commit_messages"] opaque commitMessages (initial final : MessageLog) : BaseIO Unit

def coreStateMessages (s : Core.State) : MessageLog := s.messages
def commandStateMessages (s : Command.State) : MessageLog := s.messages
def setCoreMessages (s : Core.State) (messages : MessageLog) : Core.State := { s with messages }
def setCommandMessages (s : Command.State) (messages : MessageLog) : Command.State := { s with messages }

/-- Report the frontend's info tree when the command and its snapshot tasks have finished. -/
@[extern "leap_defer_info_report"] opaque deferInfoReport (report : BaseIO (Option Message)) : BaseIO Unit

open Language in
/-- The snapshot tasks of the command shared with the native elaborator (`logSnapshotTask`), as its message log is. -/
@[extern "leap_current_snapshot_tasks"] opaque currentSnapshotTasks : BaseIO (Array (SnapshotTask SnapshotTree))

open Language in
/-- Return the snapshot tasks of an interpreted frame to its native caller. -/
@[extern "leap_commit_snapshot_tasks"] opaque commitSnapshotTasks (initial final : Array (SnapshotTask SnapshotTree)) :
  BaseIO Unit

open Language in
def coreStateSnapshotTasks (s : Core.State) : Array (SnapshotTask SnapshotTree) := s.snapshotTasks
open Language in
def commandStateSnapshotTasks (s : Command.State) : Array (SnapshotTask SnapshotTree) := s.snapshotTasks
open Language in
def setCoreSnapshotTasks (s : Core.State) (snapshotTasks : Array (SnapshotTask SnapshotTree)) : Core.State :=
  { s with snapshotTasks }
open Language in
def setCommandSnapshotTasks (s : Command.State) (snapshotTasks : Array (SnapshotTask SnapshotTree)) : Command.State :=
  { s with snapshotTasks }

/-- The Core state a realization runs in, from its caller's `s` (`realizeConst`'s `realizeAndReport`): a message log,
traces and snapshot tasks of its own. -/
def realizationState (s : Core.State) : Core.State :=
  { s with messages := {}, traceState := {}, snapshotTasks := #[] }

open Language in
/-- The caller's Core state after a realization that ran in `inner` (from `realizationState outer`): `outer`'s message
log, traces and snapshot tasks, with a snapshot task of what the realization logged, its traces as messages
(`realizeConst`'s `realizeAndReport`, `addTraceAsMessages`, and its `logSnapshotTask`). -/
def endRealizationState (outer inner : Core.State) (ctx : Core.Context) : BaseIO Core.State := do
  let inner ← match ← ((addTraceAsMessages : CoreM Unit).run ctx inner).toBaseIO with
    | .ok ((), st) => pure st
    | .error _ => pure inner
  let s := { inner with messages := outer.messages, traceState := outer.traceState, snapshotTasks := outer.snapshotTasks }
  match ← Core.mkSnapshot? "" ctx inner (desc := "Lean.Meta.realizeConst") with
  | some snap => return { s with snapshotTasks := s.snapshotTasks.push (.finished none snap) }
  | none => return s

open Language in
/-- The snapshot task of the realization `endRealizationState` added to `s` over `outer`'s, if it added one. -/
def realizationSnapshot? (outer s : Core.State) : Option (SnapshotTask SnapshotTree) :=
  if s.snapshotTasks.size > outer.snapshotTasks.size then s.snapshotTasks.back? else none

open Language in
/-- `s` with the snapshot task `task` of a memoized realization it replays (`realizeConst`'s `logSnapshotTask` of the
realization's `snap?`, for each request). -/
def replayRealizationSnapshot (s : Core.State) (task : SnapshotTask SnapshotTree) : Core.State :=
  { s with snapshotTasks := s.snapshotTasks.push task }

open Language in
/-- The messages the snapshot tasks `tasks` report, waiting for each, in tree preorder (`SnapshotTree.runAndReport`). -/
def snapshotMessages (tasks : Array (SnapshotTask SnapshotTree)) : BaseIO (Array Message) :=
  return (SnapshotTree.mk { diagnostics := .empty } tasks).getAll.foldl
    (fun msgs snap => msgs ++ snap.diagnostics.msgLog.unreported.toArray) #[]

open Language in
/-- Wrap a message log and child snapshot tasks as a finished snapshot task, preserving `reported`,
`unreported`, and `loggedKinds`. -/
def makeNativeSnapshotTask (messages : MessageLog)
    (children : Array (SnapshotTask SnapshotTree)) : BaseIO (SnapshotTask SnapshotTree) := do
  let diagnostics ← Snapshot.Diagnostics.ofMessageLog messages
  return .finished none (.mk { diagnostics } children)

open Language in
/-- A distinct finished empty `SnapshotTask` marker for an async `addDecl` check; its `id` tracks
the check's position across nested tasks and `Core.getAndEmptySnapshotTasks` without ever blocking
if Lean code forces `task.get` mid-command. -/
def newKernelCheckMarker (id : Nat) : SnapshotTask SnapshotTree :=
  { stx? := none, reportingRange := .skip,
    task := Task.pure (.mk { desc := s!"\x00leap.kernel.{id}", diagnostics := .empty } #[]),
    cancelTk? := none }

open Language in
/-- Push a fresh kernel-check marker onto `Core.State.snapshotTasks`. -/
def pushCoreKernelCheckMarker (id : Nat) (s : Core.State) : Core.State :=
  { s with snapshotTasks := s.snapshotTasks.push (newKernelCheckMarker id) }

open Language in
/-- Push a single snapshot task onto an owned array (unique reference gives O(1) amortized push). -/
def pushSnapshotTask (tasks : Array (SnapshotTask SnapshotTree)) (task : SnapshotTask SnapshotTree) :
    Array (SnapshotTask SnapshotTree) :=
  tasks.push task

open Language in
/-- Append `children` onto an owned snapshot-task array. -/
def appendSnapshotTasks (tasks children : Array (SnapshotTask SnapshotTree)) :
    Array (SnapshotTask SnapshotTree) :=
  tasks ++ children

open Language in
/-- Append a completed native task with custom `desc` (e.g. a kernel-check marker ID so a
`warnIfUsesSorry` task and its later kernel refusal stay on the same single `SnapshotTask`). -/
def appendMarkedSnapshotTask (tasks : Array (SnapshotTask SnapshotTree)) (desc : String)
    (messages : MessageLog) (children : Array (SnapshotTask SnapshotTree)) :
    BaseIO (Array (SnapshotTask SnapshotTree)) := do
  if !messages.hasUnreported && children.isEmpty then
    return tasks
  let diagnostics ← Snapshot.Diagnostics.ofMessageLog messages
  return tasks.push (.finished none (.mk { desc, diagnostics } children))

open Language in
/-- Transform `tasks` (recursing through both finished and pending `SnapshotTree` tasks via
`BaseIO.mapTask` without blocking in-place callers), replacing each kernel-check marker whose
`desc` matches `"\x00leap.kernel." ++ toString id` by appending `replacements[i]` to its
diagnostics (keeping any `warnIfUsesSorry` warning before the refusal on the same task), and
recording every matched `id` in the returned `IO.Ref`. -/
partial def replaceSnapshotTasks (tasks : Array (SnapshotTask SnapshotTree))
    (ids : Array Nat) (replacements : Array MessageLog) :
    BaseIO (Array (SnapshotTask SnapshotTree) × IO.Ref (Std.HashSet Nat)) := do
  let mut map : Std.HashMap Nat MessageLog := {}
  for i in [0:ids.size] do
    if let some id := ids[i]? then
      if let some log := replacements[i]? then
        map := map.insert id log
  let matchedRef ← IO.mkRef ({} : Std.HashSet Nat)
  let rec goTree (tree : SnapshotTree) : BaseIO SnapshotTree := do
    let mut tree := tree
    if let some rest := tree.element.desc.dropPrefix? "\x00leap.kernel." then
      if let some id := rest.copy.toNat? then
        if let some refusalLog := map[id]? then
          matchedRef.modify (·.insert id)
          let combined := tree.element.diagnostics.msgLog ++ refusalLog
          let diagnostics ← Snapshot.Diagnostics.ofMessageLog combined
          tree := { tree with element := { tree.element with desc := "addDecl", diagnostics } }
    if tree.children.isEmpty then
      return tree
    let newChildren ← tree.children.mapM fun t => do
      if ← IO.hasFinished t.task then
        return { t with task := Task.pure (← goTree t.task.get) }
      else
        return { t with task := ← BaseIO.mapTask (sync := true) goTree t.task }
    return { tree with children := newChildren }
  let out ← tasks.mapM fun t => do
    if ← IO.hasFinished t.task then
      return { t with task := Task.pure (← goTree t.task.get) }
    else
      return { t with task := ← BaseIO.mapTask (sync := true) goTree t.task }
  return (out, matchedRef)

/-- Return the IDs from `ids` that were NOT matched into `matchedRef` (e.g. markers discarded
by `Core.getAndEmptySnapshotTasks`), checked after `snapshotMessages` awaits all tasks. -/
def unmatchedMarkerIds (matchedRef : IO.Ref (Std.HashSet Nat)) (ids : Array Nat) : BaseIO (Array Nat) := do
  let matched ← matchedRef.get
  return ids.filter fun id => !matched.contains id

open Language in
/-- Append the completed native task to the caller's snapshot tasks, keeping its own child tasks. -/
def appendNativeSnapshotTask (tasks : Array (SnapshotTask SnapshotTree)) (messages : MessageLog)
    (children : Array (SnapshotTask SnapshotTree)) : BaseIO (Array (SnapshotTask SnapshotTree)) := do
  if !messages.hasUnreported && children.isEmpty then
    return tasks
  let diagnostics ← Snapshot.Diagnostics.ofMessageLog messages
  return tasks.push (.finished none (.mk { diagnostics } children))

/-- `log` with what a snapshot task logged into `task`, which started from `log`'s messages reported
(`wrapAsyncAsSnapshot`'s `markAllReported`): its unreported messages. -/
def appendTaskLog (log task : MessageLog) : MessageLog :=
  { log with unreported := log.unreported ++ task.unreported, loggedKinds := log.loggedKinds.merge task.loggedKinds }

/-- The log with message `i` of `reportedPlusUnreported` replaced by `m`. -/
def setMessage (log : MessageLog) (i : Nat) (m : Message) : MessageLog :=
  if i < log.reported.size then { log with reported := log.reported.set i m }
  else { log with unreported := log.unreported.set (i - log.reported.size) m }

/-- Record that the image initializers of `modules` have run. -/
def markModInitsRun (modules : Array Name) : IO Unit :=
  interpretedModInits.modify fun s => modules.foldl (·.insert ·) s

/-- Which of the regular initializers `decls` of the import `mod` run when a module imports it: `runInitAttrForMod`'s
phase test. -/
def initsToRun (env : Environment) (opts : Options) (mod : EffectiveImport) (decls : Array Name) : Array Bool :=
  let initRuntime := Elab.inServer.get opts || mod.irPhases != .runtime
  decls.map fun decl => initRuntime || getIRPhases env decl != .runtime

/-- Start runtime imports with the toolchain search path and the modules whose image initializers have run. -/
def initRuntime (initializedModules : Array Name) : IO Unit := do
  -- The host points IO.appPath at the installed toolchain, including during a stage-0 build.
  searchPathRef.set (← addSearchPathFromEnv [(← getBuildDir) / "lib" / "lean"])
  markModInitsRun initializedModules

/-- A logged message's severity (0 information, 1 warning, 2 error), line, column, end position, error name
(`errorNameOfKind?`) and text with its caption, as `SerialMessage.toString` prints them. -/
def messageParts (m : Message) : Nat × Nat × Nat × Option (Nat × Nat) × Option String × Bool :=
  let sev := match m.severity with | .information => 0 | .warning => 1 | .error => 2
  (sev, m.pos.line, m.pos.column, m.endPos.map (fun p => (p.line, p.column)), (errorNameOfKind? m.kind).map toString, m.isSilent)

/-- A message's text as `SerialMessage` has it, formatted when the message is reported. -/
def messageText (m : Message) : BaseIO String := do
  let r : Except IO.Error String ← EIO.toBaseIO (MessageData.toString m.data)
  let text := match r with
    | .ok t => t
    | .error e => toString e
  return if m.caption == "" then text else m.caption ++ ":\n" ++ text

/-- The text of a thrown exception's message, formatted when native code reads it. -/
def messageDataText (d : MessageData) : BaseIO String := do
  let r : Except IO.Error String ← EIO.toBaseIO d.toString
  return match r with
    | .ok t => t
    | .error e => toString e

private def messageSeverity (n : Nat) : MessageSeverity :=
  match n with | 0 => .information | 1 => .warning | _ => .error

/-- A plain native message in the file and options of its caller. -/
def nativeTextMessage (pos : Nat) (stop : Option Nat) (sev : Nat) (text : String) (opts : Options) : BaseIO Message := do
  let (fileName, map) ← fileRef.get
  let sev := messageSeverity sev
  let severity := if sev == .warning && warningAsError.get opts then .error else sev
  return { fileName, pos := map.toPosition ⟨pos⟩, endPos := stop.map (map.toPosition ⟨·⟩), severity, data := text }

def throwInductiveParamMismatch (e arg param : Expr) : MetaM Unit := do
  let (arg, param) ← Meta.addPPExplicitToExposeDiff arg param
  let msg := m!"Mismatched inductive type parameter in{indentExpr e}\nThe provided argument{indentExpr arg}\nis not definitionally equal to the expected parameter{indentExpr param}"
  throwNamedError lean.inductiveParamMismatch (msg ++ .note m!"The value of parameter `{param}` must be fixed throughout the inductive declaration. Consider making this parameter an index if it must vary.")

private def throwUnassignedLevels (msg : MessageData) (e : Expr) : MetaM Unit := do
  throwError "{msg}{indentExpr (← Term.exposeLevelMVars e)}"

def throwUnknownConstInTerm (name : Name) : MetaM Unit := throwUnknownConstant name

/-- `findDeprecatedBinderName?`'s warning (`rename`), else `ElabAppArgs`'s error for the removed parameter
`argName` of `declName`, about the named argument `ref`. -/
def throwDeprecatedArg (ref : Syntax) (declName argName : Name) (rename : Bool) : MetaM Unit := do
  let some entry := findDeprecatedArg? (← getEnv) declName argName
    | throwError "parameter `{argName}` of `{.ofConstName declName}` is not deprecated"
  let msg := formatDeprecatedArgMsg entry
  if rename then
    let span? := ref[1]
    let hint ←
      if span?.getHeadInfo matches .original .. then
        MessageData.hint "Rename this argument:" #[{
          suggestion := .string entry.newArg?.get!.toString
          span?
          toCodeActionTitle? := some fun s => s!"Rename argument `{entry.oldArg}` to `{s}`"
        }]
      else
        pure .nil
    throwError (.tagged ``deprecatedArgExt msg ++ hint)
  else
    let hint ←
      if ref.getHeadInfo matches .original .. then
        MessageData.hint "Delete this argument:" #[{
          suggestion := .string ""
          span? := ref
          toCodeActionTitle? := some fun _ => s!"Delete deprecated argument `{entry.oldArg}`"
        }]
      else
        pure .nil
    throwError (msg ++ hint)

/-- `throwInvalidNamedArg` for the named argument `ref` named `name` of `fn` (anonymous when no constant). -/
def throwInvalidNamedArg (ref : Syntax) (name fn : Name) (validNames : Array Name) : MetaM Unit :=
  Term.TermElabM.run' <| Term.throwInvalidNamedArg { ref, name, val := .stx .missing }
    (if fn.isAnonymous then none else some fn) validNames

/-- `CollectPatternVars`'s `throwInvalidNamedArgs`: the named arguments `refs` (`(x := p)`), named `names`, of the
pattern function `funId` whose parameters are named `paramNames`, `used` of them given. -/
def throwInvalidPatternNamedArgs (funId : Syntax) (refs : Array Syntax) (names paramNames used : Array Name) :
    MetaM Unit := do
  let nameMsgs := (names.map fun n => m!"`{n}`").toList
  let nameStr := if nameMsgs.length == 1 then "name" else "names"
  let validNames := paramNames.filter (!·.hasMacroScopes)
  let first := names[0]!
  let replacementSpan := refs[0]![1]
  let unused := validNames.filter (!used.contains ·)
  let hint ← do
    if replacementSpan.getHeadInfo matches .original .. then
      let suggestions := unused.map fun validName =>
        { suggestion := validName.toString
          span? := replacementSpan
          preInfo? := some s!"`{validName}`: "
          toCodeActionTitle? := some fun s => s!"Change argument name `{first}` to `{s}`" : Hint.Suggestion }
      MessageData.hint (forceList := true) m!"Replace `{first}` with one of the following parameter names:" suggestions
    else
      pure <| MessageData.hint' m!"Perhaps you meant one of the following parameter names: {MessageData.orList <| unused.map (m!"`{·}`") |>.toList}"
  throwError m!"Invalid argument {nameStr} {MessageData.andList nameMsgs} for function `{funId}`" ++ hint

/-- `elabNotation`'s quotation precheck of its right-hand side with antiquotations `qrhs`, as elaborating the
`macro_rules` it makes runs it (`elabPrecheckedQuot`'s `runPrecheck`, in the command's term context), for a local
notation with section variables allowed. Its error is logged. -/
def precheckNotation (allowSectionVars : Bool) (qrhs : Syntax) : Command.CommandElabM Unit := do
  let run := Command.runTermElabM fun _ => Term.Quotation.runPrecheck qrhs
  try
    if allowSectionVars then
      Command.withScope (fun sc => { sc with opts := Term.Quotation.quotPrecheck.allowSectionVars.set sc.opts true }) run
    else
      run
  catch ex => logException ex

def precheckNotationCommand : Command.CommandElab := precheckNotation false

def precheckLocalNotationCommand : Command.CommandElab := precheckNotation true

/-- `BuiltinCommand`'s `nameOfScopes`. -/
private def endNameOfScopes : (ss : List Command.Scope) → (n : Nat := ss.length) → Name
  | _, 0 => .anonymous
  | [], _ => .anonymous
  | s :: ss, n + 1 =>
    if s.header == "" then
      .anonymous
    else
    .str (endNameOfScopes ss n) s.header

/-- `BuiltinCommand`'s `findSuffixWithPrefix`. -/
private def endFindSuffixWithPrefix (base : Name) (seg : Name) : Option Name :=
  findSuffixMatch base seg true
where
  findSuffixMatch : (base : Name) → (seg : Name) → (allowOffset : Bool) → Option Name
  | _, .anonymous, _ => some .anonymous
  | .anonymous, _, _ => none
  | .num p n, seg@(.num p' n'), allowOffset => do
    if n == n' then
      if let some nm := findSuffixMatch p p' (allowOffset := false) then
        return .num nm n
    if allowOffset then
      return .num (← findSuffixMatch p seg allowOffset) n
    else
      none
  | .str p s, seg@(.str p' s'), allowOffset => do
    if s == s' then
      if let some nm := findSuffixMatch p p' (allowOffset := false) then
        return .str nm s
    if allowOffset then
      return .str (← findSuffixMatch p seg allowOffset) s
    else
      none
  | .str p s, seg, allowOffset =>
    if allowOffset then
      return .str (← findSuffixMatch p seg allowOffset) s
    else
      none
  | .num p n, seg, allowOffset =>
    if allowOffset then
      return .num (← findSuffixMatch p seg allowOffset) n
    else
      none

/-- `BuiltinCommand`'s `mkSingleScopeReplacementHint?`. -/
private def endSingleScopeReplacementHint? (scopes : List Command.Scope) : CoreM (Option MessageData) := do
  if scopes.length == 2 then
    let name := endNameOfScopes scopes
    some <$> MessageData.hint m!"Use current scope name `{name}`:" #[(← `(end $(mkIdent name)))]
      (codeActionPrefix? := "Replace scope name: ")
  else
    return none

/-- `elabEnd`'s checks of the scopes `end` closes (its errors, and its completion info), the scopes left to the
native elaborator to pop. -/
def checkEndCommand : Command.CommandElab := fun stx => do
  let `(end $[$header? $[.%$trailingDotTk?$_]?]?) := stx
    | throwUnsupportedSyntax
  let header? := header?.map (·.getId)
  let danglingDot := trailingDotTk?.join.isSome
  let endSize : Nat := match header? with
    | none   => 1
    | some n => n.getNumParts
  let scopes ← Command.getScopes
  let numScopes := scopes.length
  if numScopes == 1 then
    throwError m!"Invalid `end`: There is no current scope to end"
      ++ .note m!"Scopes are introduced using `namespace` and `section`"
  match header? with
  | none        =>
    addCompletionInfo <| .endSection stx none false <| scopes.map (·.header)
    let innermost? : Option Name := match scopes with
      | { header := "", .. } :: _ => none
      | { header := h, .. } :: _ => some <| .mkSimple h
      | _ => some .anonymous
    if let some name := innermost? then
      let hint ← Command.liftCoreM <| MessageData.hint m!"To end the current scope `{name}`, specify its name:"
        #[← `(end $(mkIdent name))] (codeActionPrefix? := "Add scope name: ")
      throwError "Missing name after `end`: Expected the current scope name `{name}`{hint}"
  | some header =>
    if endSize >= numScopes then
      let hint ← Command.liftCoreM do
        if let some hint ← endSingleScopeReplacementHint? scopes then
          pure hint
        else
          let scopesName := endNameOfScopes scopes
          pure <| MessageData.hint' m!"The name after `end` must be `{scopesName}` or some suffix thereof"
      throwError m!"Invalid name after `end`: `{header}` contains too many components" ++ hint
    else
      addCompletionInfo <| .endSection stx header danglingDot <| scopes.map (·.header)
      let scopesName := endNameOfScopes scopes endSize
      if scopesName != header then
        if scopesName == .anonymous then
          let hintMsg := m!"Delete the name `{header}` to end the current unnamed scope; outer named scopes \
            can then be closed using additional `end` command(s):"
          let hint ← Command.liftCoreM <| MessageData.hint hintMsg #[← `(end)] (codeActionPrefix? := "Delete name: ")
          throwError m!"Unexpected name `{header}` after `end`: The current section is unnamed" ++ hint
        else
          let correspondingScopes := endNameOfScopes scopes endSize
          let allScopes := endNameOfScopes scopes
          let help ← Command.liftCoreM do
            if let some hint ← endSingleScopeReplacementHint? scopes then
              pure hint
            else if let some suffix := endFindSuffixWithPrefix allScopes header then
              let hintMsg := m!"If you meant to end the outer scope(s) `{header}`, you must end all the \
                intervening scopes `{suffix}`:"
              MessageData.hint hintMsg #[← `(end $(mkIdent suffix))]
                (codeActionPrefix? := "Add intervening scopes: ")
            else if correspondingScopes != allScopes then
              pure <| .note m!"The current scopes are `{allScopes}`"
            else pure .nil
          throwError m!"Invalid name after `end`: Expected `{correspondingScopes}`, but found `{header}`" ++ help

/-- `addLValArg`'s `funMsg`: `f`'s head (eta-reduced), and when `coerced` the function `fPre` it was coerced from. -/
private def lvalFunMsg (coerced : Bool) (f fPre : Expr) : MessageData :=
  let msg (e : Expr) : MessageData :=
    let e := e.getAppFn.eta
    if let .const c .. := e then m!"`{.ofConstName c}`" else m!"`{e}`"
  if coerced then m!"{msg f} (coerced from {msg fPre})" else msg f

/-- `addLValArg`'s `throwUnusableParameter` for the parameter `userName : type` of `f`. -/
def throwLValUnusableParameter (userName : Name) (allowNamed coerced : Bool) (f fPre type : Expr) : MetaM Unit := do
  let fmsg := lvalFunMsg coerced f fPre
  let note : MessageData := if !allowNamed && !userName.hasMacroScopes then
    .note m!"Field notation cannot refer to parameter `{userName}` \
      by name because that constant was coerced to a function"
  else if allowNamed then
    let param := if userName.hasMacroScopes then .nil else m!" `{userName}`"
    .note m!"The parameter{param} cannot be referred to by name \
       because that function has a preceding parameter of the same name"
  else .nil
  let hint := MessageData.hint' <|
    m!"Consider rewriting this application without field notation (e.g., `C.f x` instead of `x.f`)" ++
    if allowNamed then
      m!" or changing the parameter names of the function to avoid this conflict"
    else .nil
  throwError m!"Invalid field notation: {fmsg} has a parameter with \
    expected type{indentExpr type}\nbut it cannot be used" ++ note ++ hint

/-- `addLValArg`'s failure: `f` has no usable parameter of type `baseName ...` for `e`. -/
def throwLValNoParameter (baseName : Name) (coerced : Bool) (f fPre e : Expr) : MetaM Unit := do
  let tyCtorMsg := MessageData.ofLazyM do
    let some decl := (← getEnv).find? baseName | return .ofConstName baseName
    if decl.type.isForall then
      return m!"{.ofConstName baseName} ..."
    else
      return .ofConstName baseName
  throwError m!"Invalid field notation: Function {lvalFunMsg coerced f fPre} does not have a usable \
    parameter of type `{tyCtorMsg}` for which to substitute{inlineExprTrailing e}"
    ++ .note m!"Such a parameter must be explicit, or implicit with a unique name, to be used by field notation"


def throwAppUnknownIdentifier (ident hint : Name) : MetaM Unit :=
  Term.TermElabM.run' (throwUnknownNameWithSuggestions ident (declHint := hint))

def throwAppUnknownAutoImplicit (ident hint : Name) : MetaM Unit := do
  let opts ← getOptions
  let extra := match checkValidAutoBoundImplicitName ident (autoImplicit.get opts) (relaxedAutoImplicit.get opts) with
    | .error message => message
    | .ok _ => .nil
  Term.TermElabM.run' (throwUnknownNameWithSuggestions ident (declHint := hint) (extraMsg := extra))

def throwDottedAtomic (id : Name) : MetaM Unit :=
  throwError "Invalid dotted identifier notation: The name `{id}` must be atomic"

def throwDottedNoExpectedType (id : Name) : MetaM Unit := do
  let env ← getEnv
  let suggestions := env.constants.fold (init := #[]) (fun names name _ =>
    match name with
    | .str _ s => if s == id.getString! && !name.isInternal then names.push name else names
    | _ => names) |>.qsort Name.lt
  let hint ← if suggestions.isEmpty then pure MessageData.nil else do
    let choice := if suggestions.size == 1 then m!"`{.ofConstName suggestions[0]!}`" else m!"one of these"
    m!"Using {choice} would be unambiguous:".hint (suggestions.map fun name => {
      suggestion := mkIdent name
      toCodeActionTitle? := some (s!"Change to {·}")
      messageData? := some m!"`{.ofConstName name}`"
    })
  throwNamedError lean.invalidDottedIdent
    (m!"Invalid dotted identifier notation: The expected type of `.{id}` could not be determined" ++ hint)

def throwDottedInvalidType (id : Name) (expected : Expr) : MetaM Unit :=
  throwNamedError lean.invalidDottedIdent
    "Invalid dotted identifier notation: The expected type of `.{id}`{indentExpr expected}\n\
    is not of the form `C ...` or `... → C ...` where C is a constant"

def throwDottedUnknown (id full : Name) (expected : Expr) : MetaM Unit := do
  throwUnknownIdentifierAt (← getRef) (declHint := full) <|
    m!"Unknown constant `{.ofConstName full}`" ++
    .note m!"Inferred this name from the expected resulting type of `.{id}`:{indentExpr expected}"

def throwDottedUniverse (sort : Expr) : MetaM Unit :=
  throwNamedError lean.invalidDottedIdent "Invalid dotted identifier notation: Not supported on type universe{indentExpr sort}"

def throwDottedPrivate (decl : Name) : MetaM Unit :=
  throwError "The private declaration `{.ofConstName decl}` is not accessible in the current context"

def throwDottedLocalUniverses (e : Expr) : MetaM Unit :=
  throwError "invalid use of explicit universe parameters, `{e}` is a local variable"

def throwBinderLevel (n : Name) (e : Expr) : MetaM Unit :=
  throwUnassignedLevels (if n.hasMacroScopes then m!"Failed to infer universe levels in binder type"
    else m!"Failed to infer universe levels in type of binder `{n}`") e

def throwLetLevel (e : Expr) : MetaM Unit :=
  throwUnassignedLevels "failed to infer universe levels in `let` declaration type" e

def throwHaveLevel (e : Expr) : MetaM Unit :=
  throwUnassignedLevels "failed to infer universe levels in `have` declaration type" e

def throwFieldLevel (n : Name) (e : Expr) : MetaM Unit :=
  throwUnassignedLevels m!"Failed to infer universe levels in type of field `{.ofConstName n}`" e

def throwFieldDefaultLevel (n : Name) (e : Expr) : MetaM Unit :=
  throwUnassignedLevels m!"Failed to infer universe levels in default value for field `{.ofConstName n}`" e

def throwDeclarationValueLevel (name : Name) (e value : Expr) : MetaM Unit := do
  throwError "declaration `{name}` contains universe level metavariables at the expression{indentExpr (← Term.exposeLevelMVars e)}\nin the declaration body{indentExpr (← Term.exposeLevelMVars value)}"

def throwInductiveTypeLevel (name : Name) (e type : Expr) : MetaM Unit := do
  throwError "Inductive type declaration `{name}` contains universe level metavariables at the expression{indentExpr (← Term.exposeLevelMVars e)}\nin the type{indentExpr (← Term.exposeLevelMVars type)}"

def throwInductiveFieldLevel (name : Name) (field e type : Expr) : MetaM Unit := do
  throwError "Constructor field `{field}` of `{name}` contains universe level metavariables at the expression{indentExpr (← Term.exposeLevelMVars e)}\nin its type{indentExpr (← Term.exposeLevelMVars type)}"

def throwInductiveCtorLevel (name : Name) (e type : Expr) : MetaM Unit := do
  throwError "Constructor `{name}` contains universe level metavariables at the expression{indentExpr (← Term.exposeLevelMVars e)}\nin the type{indentExpr (← Term.exposeLevelMVars type)}"

/-- Raise an exception whose data already carries the context of its construction. -/
def raiseDiagnostic (data : MessageData) : MetaM Unit := do
  throw <| .error (← getRef) data

/-- Each interpretation carries the context of its successful elaboration branch. -/
def throwAppAmbiguity (interpretations : Array MessageData) : MetaM Unit := do
  throwError "Ambiguous term{indentD (← getRef)}\nPossible interpretations:{toMessageList interpretations}"

/-- Construct a native edit using Lean's source ranges and pretty printer. -/
def nativeHintSuggestion (replacement : Lean.Meta.Tactic.TryThis.SuggestionText) (span? : Option (Nat × Nat))
    (previewSpan? : Option Syntax) (title? : Option String) (label? : Option Name) (noDiff : Bool)
    (preInfo? : Option String) : Hint.Suggestion := {
  previewSpan?
  preInfo?
  suggestion := replacement
  span? := span?.map fun (start, stop) => Syntax.ofRange ⟨⟨start⟩, ⟨stop⟩⟩
  toCodeActionTitle? := match title?, label? with
    | some title, _ => some (fun _ => title)
    | none, some _ => some (fun text => s!"Change to {text}")
    | none, none => none
  messageData? := label?.map fun name => m!"`{.ofConstName name}`"
  diffGranularity := if noDiff then .none else .auto
}

def throwText (text : String) : MetaM Unit := throwError text

/-- A message the native elaborator makes, as `MessageData` (`MsgData` in `meta/msg_data.rs`). -/
inductive NativeMsg where
  | text (s : String)
  | expr (e : Expr)
  | goal (mvarId : MVarId)
  | constName (n : Name)
  | name (n : Name)
  | line
  | nest (n : Nat) (m : NativeMsg)
  | compose (ms : Array NativeMsg)
  | inlineExpr (e : Expr)
  | note (ms : Array NativeMsg)
  | tagged (tag : Name) (m : NativeMsg)
  | indent (e : Expr)
  | hasTypeButIsExpected (actual expected : Expr)
  | hint (s : String)
  | exprArray (es : Array Expr)
  | optionalExprArray (es : Array (Option Expr))
  | captured (data : MessageData)
  | syntaxValue (stx : Syntax)
  | autoImplicitFailure (name : Name) (expected : String)
  | inlineExprTrailing (e : Expr)
  | level (l : Level)
  | exprList (es : Array Expr)
  | exprDiff (before : String) (lhs : Expr) (between : String) (rhs : Expr) (disableSmartUnfolding : Bool)
  | levelList (ls : Array Level)
  | universeConstraint (entry : Meta.PostponedEntry) (stuck : Bool)

private def mkAutoImplicitFailureHint (name : Name) (expected : String) : MetaM MessageData := do
  let message := m!"The identifier `{.ofName name}` is unknown, \
    and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly \
    bound variable with an unknown type. \
    However, the unknown type cannot be {expected}, and {expected} is what Lean expects here. \
    This is often the result of a typo or a missing `import` or `open` statement."
  let suggestions : MessageData := match (← getSuggestions name).toList with
    | [] => .nil
    | [alt] =>
      Format.line ++ Format.line ++ m!"Perhaps you meant `{.ofConstName alt}` in place of `{.ofName name}`?"
    | alts =>
      Format.line ++ Format.line ++ m!"Perhaps you meant one of these in place of `{.ofName name}`:" ++
        .joinSep (alts.map (indentD m!"• `{.ofConstName ·}`")) .nil
  return .hint' (message ++ suggestions)

partial def NativeMsg.toMessageData : NativeMsg → MetaM MessageData
  | .text s => pure (.ofFormat (format s))
  | .expr e => pure (.ofExpr e)
  | .goal m => pure (.ofGoal m)
  | .constName n => pure (.ofConstName n)
  | .name n => pure (.ofName n)
  | .line => pure (.ofFormat .line)
  | .nest n m => return .nest n (← m.toMessageData)
  | .compose ms => ms.foldlM (fun acc m => return acc ++ (← m.toMessageData)) .nil
  | .inlineExpr e => pure (Lean.inlineExpr e)
  | .note ms => return .note (← ms.foldlM (fun acc m => return acc ++ (← m.toMessageData)) .nil)
  | .tagged t m => return .tagged t (← m.toMessageData)
  | .indent e => pure (indentExpr e)
  | .hasTypeButIsExpected actual expected => mkHasTypeButIsExpectedMsg actual expected
  | .hint s => pure (.hint' s)
  | .exprArray es => pure (es : MessageData)
  | .optionalExprArray es => pure (Lean.toMessageData es)
  | .captured data => pure data
  | .syntaxValue stx => pure (Lean.toMessageData stx)
  | .autoImplicitFailure id expected => mkAutoImplicitFailureHint id expected
  | .inlineExprTrailing e => pure (Lean.inlineExprTrailing e)
  | .level l => pure (.ofLevel l)
  | .exprList es => pure (Lean.toMessageData es.toList)
  | .exprDiff before lhs between rhs disableSmartUnfolding => do
    let config ← getConfig
    pure <| MessageData.ofLazyM (es := #[lhs, rhs]) <| withConfig (fun _ => config) do
      let (lhs, rhs) ← if disableSmartUnfolding then
        withOptions (smartUnfolding.set · false) <| addPPExplicitToExposeDiff lhs rhs
      else
        addPPExplicitToExposeDiff lhs rhs
      return m!"{before}{indentExpr lhs}{between}{indentExpr rhs}"
  | .levelList ls => pure (Lean.toMessageData ls.toList)
  | .universeConstraint entry stuck =>
    if stuck then Meta.mkLevelStuckErrorMessage entry else Meta.mkLevelErrorMessage entry

/-- `throwTypeMismatchError header? expectedType eType e`, no header when `header` is empty. -/
def throwTypeMismatch (header : Name) (expectedType eType e : Expr) : MetaM Unit :=
  let header? : Option MessageData := match header with
    | .str .anonymous s => some (toMessageData s)
    | _ => none
  Term.throwTypeMismatchError header? expectedType eType e

/-- `decide`'s error on the goal `goal`, which the native `decide` failed to reduce to `true`: Lean's
`evalDecideCore` run on it, whose diagnosis is the error. -/
def throwDecideFailed (goal : Expr) : MetaM Unit := do
  let _ ← (Tactic.run goal.mvarId! (Tactic.evalDecideCore `decide {})).run'
  throwError "Tactic `decide` failed"

def throwCalcEndpoint (right : Bool) (actual expected : Expr) : MetaM Unit := do
  let side := if right then "right" else "left"
  let (actual, expected) ← addPPExplicitToExposeDiff actual expected
  let (actualType, expectedType) ← addPPExplicitToExposeDiff (← inferType actual) (← inferType expected)
  throwError "invalid 'calc' step, {side}-hand side is{indentD m!"{actual} : {actualType}"}\nbut is expected to be{indentD m!"{expected} : {expectedType}"}"

def throwCalcTransInstance (type : Expr) : MetaM Unit :=
  throwError "invalid 'calc' step, failed to synthesize `Trans` instance{indentExpr type}{useDiagnosticMsg}"

/-- Raise the native message `m`. -/
def throwData (m : NativeMsg) : MetaM Unit := do throwError (← m.toMessageData)

/-- Add a hint to the original diagnostic while recording its edits in the caller's info state. -/
def throwWithHint (base : MetaM Unit) (ref : Syntax) (hint : NativeMsg)
    (suggestions : Array Hint.Suggestion) : MetaM Unit := do
  try base catch
    | .error errRef msg =>
      let hint ← MessageData.hint (← hint.toMessageData) suggestions (ref? := ref)
      throw <| .error errRef (msg ++ hint)
    | ex => throw ex

/-- The kernel exception of constructor index `kind` (`Kernel.Exception`'s order) with the name `names[0]`, the terms
`exprs` and the text `msg` it holds, in the kernel environment of `env` and the local context `lctx`. -/
def kernelException (env : Environment) (lctx : LocalContext) (kind : Nat) (names : Array Name) (exprs : Array Expr)
    (msg : String) : Kernel.Exception :=
  let env := env.toKernelEnv
  let n := names.getD 0 .anonymous
  let e (i : Nat) : Expr := exprs.getD i default
  let decl : DefinitionVal := { name := n, levelParams := [], type := e 0, value := e 0, hints := .opaque, safety := .safe }
  match kind with
    | 0 => .unknownConstant env n
    | 1 => .alreadyDeclared env n
    | 2 => .declTypeMismatch env (.defnDecl decl) (e 1)
    | 3 => .declHasMVars env n (e 0)
    | 4 => .declHasFVars env n (e 0)
    | 5 => .funExpected env lctx (e 0)
    | 6 => .typeExpected env lctx (e 0)
    | 7 => .letTypeMismatch env lctx n (e 0) (e 1)
    | 8 => .exprTypeMismatch env lctx (e 0) (e 1)
    | 9 => .appTypeMismatch env lctx (e 0) (e 1) (e 2)
    | 10 => .invalidProj env lctx (e 0)
    | 11 => .thmTypeIsNotProp env n (e 0)
    | 12 => .other msg
    | 13 => .deterministicTimeout
    | 14 => .excessiveMemory
    | 15 => .deepRecursion
    | _ => .interrupted

/-- Log at `ref` the error `addDecl` raises for a kernel exception (`throwKernelException`): `kernelException`
of `kind`, its name, terms (over the local context `lctx`) and message. A declaration type
mismatch is a definition's (`toMessageData` reads its name and type). The message is made at once, in the
environment that has the kernel's provisional constants. -/
def logKernelException (ref : Syntax) (env : Environment) (lctx : LocalContext) (kind : Nat) (names : Array Name)
    (exprs : Array Expr) (msg : String) : Command.CommandElabM Unit := do
  let ex := kernelException env lctx kind names exprs msg
  -- With the command's context and naming context, as `logErrorAt` gives them to a message (`addMessageContext`,
  -- `logMessage`).
  let msg ← addMessageContext (ex.toMessageData (← getOptions))
  let msg := MessageData.withNamingContext { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls } msg
  logErrorAt ref (← msg.toString)

/-- Marks `r` as the term state of the running `runTerm` or `runTactic`: the synthetic metavariables pending in it
are the native caller's. The meta host implements it (the body reads `r` so that the compiled function keeps it). -/
@[noinline] opaque termStateRoot (r : IO.Ref Term.State) : BaseIO Unit := discard r.get

/-- `termStateRoot` on the term state running. -/
def markTermStateRoot : TermElabM Unit := fun _ r => (termStateRoot r : MetaM Unit)

/-- Invoke a native fixed term elaborator in the current term and meta contexts. -/
@[extern "leap_run_fixed_term"]
opaque runFixedTerm (id : Nat) : Term.FixedTermElab

@[noinline] def nativeFixedTerm (id : Nat) : Term.FixedTermElabRef :=
  (runFixedTerm id).toFixedTermElabRef

/-- A synthetic metavariable the term elaborator left pending (`Term.State.syntheticMVars`), for the caller to take
up as its own: the metavariable as an expression, and what its kind needs. -/
inductive PendingOut where
  | typeClass (mvar : Expr) (ref : Syntax) (extra? : Option MessageData)
  | coe (mvar : Expr) (expectedType e : Expr) (header? : Option String) (f? : Option Expr)
  | tactic (mvar : Expr) (code : Syntax) (kind : Term.TacticMVarKind) (context : Term.SavedContext) (delayOnMVars : Bool)
  | postponed (mvar : Expr) (stx : Syntax) (context : Term.SavedContext)

/-- The lexical reader fields a native elaborator inherits when called by Lean. -/
def termReaderFields (t : Term.Context) (c : Core.Context) :
    Option Name × List OpenDecl × MacroStack × Array Term.FixedTermElabRef × UInt8 :=
  let flags : UInt8 := (if t.saveRecAppSyntax then 1 else 0) + (if t.isNoncomputableSection then 2 else 0)
  (t.declName?, c.openDecls, t.macroStack, t.fixedTermElabs, flags)

/-- `Term.Context.sectionFVars`: the section variables' unique names and their locals, as `runTermElabM` binds them. -/
def termSectionFVars (t : Term.Context) : Array (Name × Expr) :=
  t.sectionFVars.foldl (init := #[]) fun a n e => a.push (n, e)

/-- The noncomputable tag visible in the caller's environment. -/
def isNoncomputableDecl (env : Environment) (declName : Name) : Bool :=
  Lean.isNoncomputable env declName

/-- The synthetic metavariables pending in `ts` (`Term.State.pendingMVars`), in registration order. -/
def pendingOuts (ts : Term.State) : Array PendingOut :=
  ts.pendingMVars.reverse.toArray.filterMap fun m => ts.syntheticMVars.get? m |>.map fun d =>
    match d.kind with
    | .typeClass extra? => .typeClass (.mvar m) d.stx extra?
    | .coe header? expectedType e f? _ => .coe (.mvar m) expectedType e header? f?
    | .tactic code ctx kind delayOnMVars => .tactic (.mvar m) code kind ctx delayOnMVars
    | .postponed ctx => .postponed (.mvar m) d.stx ctx

/-- The native term elaborator's registrations of where its metavariables came from, in the caller's term state as
`registerMVarErrorInfo` and `registerMVarArgName` make them (in registration order), for the caller's
`logUnassignedUsingErrorInfos`. -/
def addMVarErrorInfos (s : Term.State) (infos : Array Term.MVarErrorInfo) (argNames : Array (Expr × Name)) :
    Term.State :=
  { s with
    mvarErrorInfos := infos.foldl (fun l i => i :: l) s.mvarErrorInfos
    mvarArgNames := argNames.foldl (fun m (e, n) => m.insert e.mvarId! n) s.mvarArgNames }

/-- A `let rec` function the native term elaborator registered (its `registerLetRecsToLift`): its attribute instances
and its `Termination.suffix` as written, the number of parameters its value takes after the `:`. -/
structure NativeLetRec where
  ref : Syntax
  fvar : Expr
  attrs : Array Syntax
  shortDeclName : Name
  declName : Name
  parentName? : Option Name
  lctx : LocalContext
  localInstances : LocalInstances
  type : Expr
  val : Expr
  mvar : Expr
  termination : Syntax
  extraParams : Nat
  binders : Syntax
  docString? : Option Syntax

/-- The `let rec` blocks `blocks` the native term elaborator registered as Lean code's `elabTerm` ran it, in
registration order, in the term state, as `registerLetRecsToLift` adds them there for the caller's `elabMutualDef`. -/
def registerNativeLetRecs (blocks : Array (Array NativeLetRec)) : TermElabM Unit := do
  for block in blocks do
    let toLift ← block.mapM fun r => do
      let termination ← elabTerminationHints ⟨r.termination⟩
      return ({
        ref := r.ref, fvarId := r.fvar.fvarId!, attrs := ← r.attrs.mapM elabAttr, shortDeclName := r.shortDeclName
        declName := r.declName, parentName? := r.parentName?, lctx := r.lctx, localInstances := r.localInstances
        type := r.type, val := r.val, mvarId := r.mvar.mvarId!
        termination := { termination with extraParams := r.extraParams }, binders := r.binders
        docString? := r.docString?.map (⟨·⟩) } : Term.LetRecToLift)
    modify fun s => { s with letRecsToLift := toLift.toList ++ s.letRecsToLift }

def mvarErrorHole (mvar : Expr) (ref : Syntax) : Term.MVarErrorInfo :=
  { mvarId := mvar.mvarId!, ref, kind := .hole }

def mvarErrorImplicitArg (mvar : Expr) (ref : Syntax) (lctx : LocalContext) (app : Expr) : Term.MVarErrorInfo :=
  { mvarId := mvar.mvarId!, ref, kind := .implicitArg lctx app }

def mvarErrorCustom (mvar : Expr) (ref : Syntax) (msg : NativeMsg) : Term.MVarErrorInfo :=
  { mvarId := mvar.mvarId!, ref, kind := .custom (.ofLazyM msg.toMessageData) }

/-- The synthetic metavariables pending in the term state, taken out of it for the native synthesis loop, which
synthesizes them with its own. -/
def takePending : TermElabM (Array PendingOut) := do
  let ts ← get
  set { ts with pendingMVars := [] }
  return pendingOuts ts

/-! One frame for every entry: the contexts and states Lean code the native elaborator runs gets, as Lean has them
where it runs the code, and one account of what the run leaves. -/

/-- `Meta.Config` from its `Config.toKey`: the key a `ConfigWithKey` carries holds every field. -/
def metaConfigOfKey (key : UInt64) : Meta.Config :=
  let b (i : UInt64) : Bool := (key >>> i) &&& 1 == 1
  { transparency := match key &&& 7 with
      | 0 => .all | 1 => .default | 2 => .reducible | 3 => .instances | 4 => .none | _ => .implicit
    foApprox := b 3, ctxApprox := b 4, quasiPatternApprox := b 5, constApprox := b 6, isDefEqStuckEx := b 7,
    unificationHints := b 8, proofIrrelevance := b 9, assignSyntheticOpaque := b 10, offsetCnstrs := b 11,
    iota := b 12, beta := b 13, zeta := b 14, zetaDelta := b 15, univApprox := b 16,
    etaStruct := match (key >>> 17) &&& 3 with | 0 => .all | 1 => .notClasses | _ => .none
    proj := match (key >>> 19) &&& 3 with | 0 => .no | 1 => .yes | 2 => .yesWithDelta | _ => .yesWithDeltaI
    zetaHave := b 21, zetaUnused := b 22, canUnfoldPredicateConfig := ⟨b 23⟩, stringLitToCtor := b 24 }

/-- What the native elaborator has where it runs Lean code, from which the run's contexts and states are made. -/
structure FrameSpec where
  env : Environment
  opts : Options
  traces : List Name
  mainModule : Name
  currNamespace : Name
  openDecls : List OpenDecl
  /-- The macro scope the frame's code runs in and the next fresh one. -/
  currMacroScope : Nat
  nextMacroScope : Nat
  /-- The frame's `NameGenerator`: Lean's `_uniq`, from a first index of the frame's own. -/
  namePrefix : Name
  ngenIdx : Nat
  ref : Syntax
  lctx : LocalContext
  localInstances : LocalInstances
  mctx : MetavarContext
  configKey : UInt64
  declName? : Option Name
  levelNames : List Name
  autoBoundVars? : Option (Array Expr)
  sectionFVars : Array (Name × Expr)
  mayPostpone : Bool
  errToSorry : Bool
  heedElabAsElim : Bool
  saveRecAppSyntax : Bool
  inPattern : Bool
  isNoncomputableSection : Bool
  isMetaSection : Bool
  isPublic : Bool
  expose : Bool
  /-- The scope's section variables: its `variable` binders as written (`Scope.varDecls`) and their unique names. -/
  varDecls : Array Syntax
  varUIds : Array Name
  macroStack : MacroStack
  fixedTermElabs : Array Term.FixedTermElabRef
  /-- The header the scope was opened with (`Scope.header`) and, for a command's frame, the scopes around it,
  innermost first. -/
  scopeHeader : String
  includedVars : List Name
  omittedVars : List Name
  outerScopes : List Command.Scope
  /-- The caller's recursion depth (`Core.Context.currRecDepth`). -/
  recDepth : Nat
  /-- The active reader limit, if the caller inherited a Lean reader. -/
  maxRecDepth? : Option Nat
  postponed : Array Meta.PostponedEntry
  checkDeprecated : Core.DeprecationCheck
  ignoreTCFailures : Bool
  holesAsSyntheticOpaque : Bool

/-- A command scope from the native elaborator's parts. -/
def mkScope (header : String) (opts : Options) (currNamespace : Name) (openDecls : List OpenDecl)
    (levelNames : List Name) (varDecls : Array Syntax) (varUIds : Array Name) (includedVars omittedVars : List Name)
    (isNoncomputable isPublic isMeta expose : Bool) : Command.Scope :=
  { header, opts, currNamespace, openDecls, levelNames, varDecls := varDecls.map (⟨·⟩), varUIds, includedVars,
    omittedVars, isNoncomputable, isPublic, isMeta,
    attrs := if expose then [Unhygienic.run `(Parser.Term.attrInstance| expose)] else [] }

/-- The literal `set_option` writes for option value `v`, of the kinds it takes. -/
def optionLiteral? : DataValue → Option String
  | .ofBool b => some (toString b)
  | .ofNat n => some (toString n)
  | .ofString s => some s.quote
  | _ => none

/-- The `expose` scope modifier in the command's attribute list. -/
def scopeExposes (s : Command.Scope) : Bool :=
  s.attrs.any fun a => a matches `(Parser.Term.attrInstance| expose)

/-- The literal settings of a command scope for native readers starting from the project options. -/
def scopeOptionChanges (base opts : Options) : IO (Array (String × String)) := do
  let mut changes := #[]
  for (k, v) in opts do
    if base.find? k != some v then
      if let some literal := optionLiteral? v then
        changes := changes.push (k.toString, literal)
  for (k, _) in base do
    unless opts.contains k do
      if let some literal := optionLiteral? (← getOptionDecl k).defValue then
        changes := changes.push (k.toString, literal)
  return changes

/-- `FrameSpec`'s constructor, which the native elaborator calls. -/
def mkFrameSpec (env : Environment) (opts : Options) (traces : List Name) (mainModule currNamespace : Name)
    (openDecls : List OpenDecl) (currMacroScope nextMacroScope : Nat) (namePrefix : Name) (ngenIdx : Nat) (ref : Syntax)
    (lctx : LocalContext) (localInstances : LocalInstances) (mctx : MetavarContext) (configKey : UInt64) (declName? : Option Name)
    (levelNames : List Name) (autoBoundVars? : Option (Array Expr)) (sectionFVars : Array (Name × Expr))
    (varDecls : Array Syntax) (varUIds : Array Name)
    (macroStack : MacroStack) (fixedTermElabs : Array Term.FixedTermElabRef) (scopeHeader : String) (includedVars omittedVars : List Name)
    (outerScopes : List Command.Scope) (recDepth : Nat) (maxRecDepth? : Option Nat)
    (postponed : Array Meta.PostponedEntry)
    (mayPostpone errToSorry heedElabAsElim saveRecAppSyntax inPattern isNoncomputableSection isMetaSection isPublic expose isExporting checkDeprecated
      checkDeprecatedUserWritten ignoreTCFailures holesAsSyntheticOpaque : Bool) : FrameSpec :=
  { env := env.setExporting isExporting, opts, traces, mainModule, currNamespace, openDecls, currMacroScope, nextMacroScope, namePrefix, ngenIdx, ref, lctx, localInstances,
    mctx, configKey, declName?, levelNames, autoBoundVars?, sectionFVars, mayPostpone, errToSorry, heedElabAsElim, saveRecAppSyntax, inPattern,
    isNoncomputableSection, isMetaSection, isPublic, expose, varDecls, varUIds, macroStack, fixedTermElabs, scopeHeader, includedVars, omittedVars, outerScopes, recDepth, maxRecDepth?, postponed,
    checkDeprecated := if !checkDeprecated then .none else if checkDeprecatedUserWritten then .userWritten else .all,
    ignoreTCFailures, holesAsSyntheticOpaque }

def postponedFromArray (entries : Array Meta.PostponedEntry) : PersistentArray Meta.PostponedEntry :=
  entries.foldl PersistentArray.push {}

def postponedToArray (entries : PersistentArray Meta.PostponedEntry) : Array Meta.PostponedEntry :=
  entries.toArray

def coreReference (context : Core.Context) : Syntax := context.ref

/-- `getCurrNamespace` of a Core reader: the namespace its names resolve in. -/
def coreNamespace (context : Core.Context) : Name := context.currNamespace

def FrameSpec.metaState (s : FrameSpec) : Meta.State :=
  { mctx := s.mctx, postponed := postponedFromArray s.postponed }

/-- A run's options with the limits `Core.Context` reads from them. -/
structure FrameOptions where
  options : Options
  maxRecDepth : Nat
  maxHeartbeats : Nat
  deriving Inhabited

/-- The scope's options with the requested trace classes and core resource limits. -/
def frameOptionsOf (opts : Options) (traces : List Name) : FrameOptions :=
  let o := traces.foldl (fun o c => o.setBool (`trace ++ c) true) opts
  { options := o, maxRecDepth := maxRecDepth.get o, maxHeartbeats := Core.getMaxHeartbeats o }

/-- `frameOptionsOf`, cached by the host for each scope's options object. -/
@[extern "leap_frame_options"] opaque keptFrameOptions (opts : @& Options) (traces : @& List Name) : FrameOptions

def FrameSpec.frameOptions (s : FrameSpec) : BaseIO FrameOptions :=
  pure (keptFrameOptions s.opts s.traces)

def FrameSpec.options (s : FrameSpec) : BaseIO Options := do
  return (← s.frameOptions).options

def FrameSpec.coreContext (s : FrameSpec) : IO Core.Context := do
  let fo ← s.frameOptions
  let (fileName, fileMap) ← fileRef.get
  let initHeartbeats ← initHeartbeats
  let ctx : Core.Context := {
    fileName, fileMap, options := fo.options, currNamespace := s.currNamespace, openDecls := s.openDecls,
    maxRecDepth := s.maxRecDepth?.getD fo.maxRecDepth, currRecDepth := s.recDepth, ref := s.ref, maxHeartbeats := fo.maxHeartbeats,
    initHeartbeats, quotContext := s.mainModule, currMacroScope := s.currMacroScope,
    suppressElabErrors := ← suppressElabErrors,
    checkDeprecated := s.checkDeprecated }
  return ctx

def FrameSpec.coreState (s : FrameSpec) : BaseIO Core.State := do
  let auxDeclNGen ← auxDeclNGen
  let st : Core.State := {
    env := s.env, messages := ← currentMessages, snapshotTasks := ← currentSnapshotTasks,
    nextMacroScope := s.nextMacroScope, ngen := { namePrefix := s.namePrefix, idx := s.ngenIdx }, auxDeclNGen }
  return st

/-- `Meta.ConfigWithKey` of a configuration's key. -/
def keyedConfigOf (key : UInt64) : ConfigWithKey :=
  (metaConfigOfKey key).toConfigWithKey

/-- `keyedConfigOf`, which the host keeps for each key. -/
@[extern "leap_keyed_config"] opaque keptKeyedConfig (key : UInt64) : ConfigWithKey

def FrameSpec.metaContext (s : FrameSpec) : Meta.Context :=
  { keyedConfig := keptKeyedConfig s.configKey, lctx := s.lctx, localInstances := s.localInstances }

/-- The term context: section variables as `runTermElabM` gives them (`sectionVars` from each local's user name to
the variable's unique name, `sectionFVars` from the unique name to the local), the rest the native elaborator's. -/
def FrameSpec.termContext (s : FrameSpec) : Term.Context :=
  let sectionVars := s.sectionFVars.foldl (init := {}) fun m (uid, e) =>
    match s.lctx.find? e.fvarId! with
    | some d => m.insert d.userName uid
    | none => m
  let sectionFVars := s.sectionFVars.foldl (init := {}) fun m (n, e) => m.insert n e
  { declName? := s.declName?, macroStack := s.macroStack, fixedTermElabs := s.fixedTermElabs,
    mayPostpone := s.mayPostpone, errToSorry := s.errToSorry,
    heedElabAsElim := s.heedElabAsElim, saveRecAppSyntax := s.saveRecAppSyntax, inPattern := s.inPattern, implicitLambda := !s.inPattern, isNoncomputableSection := s.isNoncomputableSection,
    isMetaSection := s.isMetaSection, sectionVars, sectionFVars,
    ignoreTCFailures := s.ignoreTCFailures, holesAsSyntheticOpaque := s.holesAsSyntheticOpaque
    autoBoundImplicitContext := s.autoBoundVars?.map fun xs =>
      { autoImplicitEnabled := autoImplicit.get s.opts, boundVariables := xs.toPArray' } }

/-- The let variables `whnf` unfolds below default zeta-delta (`Meta.Context.zetaDeltaSet`) of Lean code calling the
engine. -/
def zetaDeltaFVarIds (ctx : Meta.Context) : Array FVarId :=
  ctx.zetaDeltaSet.foldl (init := #[]) fun acc x => acc.push x

/-- The auxiliary declarations of a local context (`LocalContext.auxDeclToFullName`): each local standing for a
definition being defined, with the definition's full name. -/
def auxDecls (lctx : LocalContext) : Array (FVarId × Name) :=
  (lctx.auxDeclToFullName : Std.TreeMap FVarId Name _).foldl (init := #[]) fun acc x n => acc.push (x, n)

/-- What a run leaves: its value, or the exception it threw with the states it threw in, and those states. -/
structure NativeDiagnostics where
  unfolded : Array (Name × Nat)
  axioms : Array (Name × Nat)
  heuristics : Array (Name × Nat)
  instances : Array (Name × Nat)
  pending : Array (Expr × MessageData)

structure Out (α : Type) where
  result : Except Exception α
  env : Environment
  mctx : MetavarContext
  nextMacroScope : Nat
  levelNames : List Name
  pending : Array PendingOut
  /-- The info trees the run recorded (its `InfoState`, holes filled in), for the native caller to take into its
  own where it ran the code. -/
  infoTrees : Array Elab.InfoTree
  postponed : Array Meta.PostponedEntry
  diagnostics? : Option NativeDiagnostics := none
  /-- The traces the run added, which stay traces until the native caller's command logs them (`addTraceAsMessages`):
  a state the caller restores keeps them, as `Core.SavedState.restore` keeps the trace state. -/
  traces : Array TraceElem := #[]

private structure FrontendProfile where
  startTime : Float
  opts : Options
  traces : Array TraceState := #[{}]

private initialize frontendProfile : IO.Ref (Option FrontendProfile) ← IO.mkRef none

/-- Start the trace snapshots of a file build with its input options. -/
def beginFrontendProfile (opts : Options) : IO Unit := do
  let startTime := (← IO.monoNanosNow).toFloat / 1e9
  frontendProfile.set (some { startTime, opts })

/-- Keep the timed trace paths and format the optional message text while its elaboration context is live. -/
private partial def freezeProfileMessage (pp : Bool) (ctx : Option MessageDataContext) :
    MessageData → BaseIO MessageData
  | .withContext ctx msg => freezeProfileMessage pp (some ctx) msg
  | .trace data msg children => do
    let msg ← if pp && data.startTime != 0 then
      pure <| MessageData.ofFormat (← msg.format ctx)
    else pure .nil
    return .trace data msg (← children.mapM (freezeProfileMessage pp ctx))
  | _ => pure .nil

private def captureFrontendTrace (state : TraceState) : BaseIO Unit := do
  unless state.traces.isEmpty do
    if let some profile ← frontendProfile.get then
      let pp := trace.profiler.output.pp.get profile.opts
      let traces : Array TraceElem ← state.traces.toArray.mapM fun t => do
        let msg ← freezeProfileMessage pp none t.msg
        pure { ref := .missing, msg }
      frontendProfile.modify fun capture => capture.map fun p =>
        { p with traces := p.traces.push { state with traces := traces.toPArray' } }

/-- Export the module's timed trace data as the frontend does. -/
def finishFrontendProfile (name : String) (finalOpts : Options) : IO Unit := do
  let some profile ← frontendProfile.get | return
  frontendProfile.set none
  let output := trace.profiler.output.get? profile.opts
  let serve := trace.profiler.serve.get finalOpts
  if output.isNone && !serve then return
  let data ← Firefox.Profile.export name profile.startTime profile.traces profile.opts
  let json := Json.compress (toJson data)
  if let some path := output then
    IO.FS.writeFile ⟨path⟩ json
  else
    Firefox.Profile.serve json

/-- Run `x` in the frame `s`: every exception it throws caught with the states it leaves, its traces and message log
returned to the caller, its declaration name generator the native elaborator's again. -/
def runFrame (s : FrameSpec) (x : TermElabM α) : IO (Out α) := do
  let coreCtx ← s.coreContext
  let x : TermElabM (Except Exception α) := do
    let r ← tryCatchRuntimeEx (.ok <$> x) fun
      -- Named as a logged message is (`logMessage` adds the naming context), for the native caller's text.
      | .error ref msg => do
        let nc := { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
        pure (.error (.error ref (MessageData.withNamingContext nc (← addMessageContext msg))))
      | ex => pure (.error ex)
    return r
  -- An interrupt, which `tryCatchRuntimeEx` lets through, goes to the native caller as the exception, with the state
  -- it leaves.
  let x : TermElabM (Except Exception α) := fun tc tr mc mr cc cr =>
    EIO.catchExceptions (x tc tr mc mr cc cr) fun ex => pure (.error ex)
  let st ← s.coreState
  let initial := st.messages
  let initialTasks := st.snapshotTasks
  let r ← ((x.run s.termContext { levelNames := s.levelNames }).run s.metaContext s.metaState).toIO coreCtx
    st |>.toBaseIO
  match r with
  | .ok (((result, ts), ms), cs) =>
    captureFrontendTrace cs.traceState
    setAuxDeclNGen cs.auxDeclNGen
    commitMessages initial cs.messages
    commitSnapshotTasks initialTasks cs.snapshotTasks
    let collect (counters : PHashMap Name Nat) :=
      counters.foldl (fun acc name count => acc.push (name, count)) #[]
    let diag := ms.diag
    let diagnostics? :=
      if diag.unfoldCounter.isEmpty && diag.unfoldAxiomCounter.isEmpty && diag.heuristicCounter.isEmpty &&
         diag.instanceCounter.isEmpty && diag.synthPendingFailures.isEmpty then none
      else some {
        unfolded := collect diag.unfoldCounter, axioms := collect diag.unfoldAxiomCounter
        heuristics := collect diag.heuristicCounter, instances := collect diag.instanceCounter
        pending := diag.synthPendingFailures.foldl (fun acc type msg => acc.push (type, msg)) #[] }
    return {
      result, env := cs.env, mctx := ms.mctx, nextMacroScope := cs.nextMacroScope, levelNames := ts.levelNames,
      pending := pendingOuts ts,
      infoTrees := cs.infoState.trees.toArray.map (·.substitute cs.infoState.assignment),
      postponed := ms.postponed.toArray, diagnostics?, traces := cs.traceState.traces.toArray }
  | .error _ => unreachable!

/-- What exception `e` is, for the native caller: an error (0), a postponement (1), a stuck unification (2), a rejected
syntax (3), a command abort after logged errors (4), another internal exception (5), named, a tactic abort (6), a term
abort (7), a runtime error of `maxRecDepth` (8) or of a heartbeat budget (9) with its message, or an interrupt (10),
named. -/
def exceptionInfo (e : Exception) : IO (Nat × String) := do
  match e with
  | .error .. =>
    if e.isMaxRecDepth then return (8, ← e.toMessageData.toString)
    if e.isMaxHeartbeat then return (9, ← e.toMessageData.toString)
    return (0, "")
  | .internal id _ =>
    if id == interruptExceptionId then return (10, s!"internal exception {← id.getName}")
    if id == postponeExceptionId then return (1, "")
    if id == isDefEqStuckExceptionId then return (2, "")
    if id == Meta.stringLitToCtorExceptionId then return (11, "")
    if id == unsupportedSyntaxExceptionId then return (3, "")
    if id == abortTacticExceptionId then return (6, "")
    if id == abortTermExceptionId then return (7, "")
    if Lean.Elab.isAbortExceptionId id then return (4, "")
    return (5, s!"internal exception {← id.getName}")

/-- Whether message `m` has tag `tag` (`MessageData.hasTag`). -/
def messageHasTag (m : MessageData) (tag : Name) : Bool :=
  m.hasTag (· == tag)

def throwTacticOccurs (term goal : Expr) : MetaM Unit :=
  throwError "Occurs check failed: Expression{indentExpr term}\ncontains the goal {goal}"

def withInstancesNote (base : MetaM Unit) (e : Expr) : MetaM Unit :=
  withInstancesTypeCheckNote e base

def throwRewriteMotive (base : MetaM Unit) (goal motive : Expr) : MetaM Unit := do
  try base catch ex =>
    throwTacticEx `rewrite goal.mvarId! m!"\
      motive is not type correct:{indentD motive}\nError: {ex.toMessageData}\
      \n\n\
      Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. \
      First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, \
      with the property that 'm a' is definitionally equal to 'e'. \
      Third, we observe that '{.ofConstName ``congrArg}' implies that 'm a = m b', which can be used with lemmas such as '{.ofConstName ``Eq.mpr}' to change the goal. \
      However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.\
      \n\n\
      Possible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, \
      or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies \
      (these tactics can handle proofs and '{.ofConstName ``Decidable}' instances whose types depend on the rewritten term, \
      and 'simp' can apply user-defined '@[congr]' theorems as well)."

def throwRewriteInvalid (heq type : Expr) : MetaM Unit := do
  let valueDescr := if ← Meta.isProp type then "a proof of" else "a value of type"
  throwError m!"Invalid rewrite argument: Expected an equality or iff proof or definition name, but{inlineExpr heq}is {valueDescr}{indentExpr type}"

def throwRewriteMVar (lhs type : Expr) : MetaM Unit :=
  throwError "Invalid rewrite argument: The pattern to be substituted is a metavariable (`{lhs}`) in this equality{indentExpr type}"

def throwRewriteNoOccurrence (goal e lhs : Expr) : MetaM Unit := do
  let (tgt, pat) ← addPPExplicitToExposeDiff e lhs
  throwTacticEx `rewrite goal.mvarId! m!"Did not find an occurrence of the pattern{indentExpr pat}\nin the target expression{indentExpr tgt}"

def throwRewriteDependent (goal motive e lhs : Expr) : MetaM Unit :=
  throwTacticEx `rewrite goal.mvarId! <| m!"Motive is dependent:{indentD motive}"
    ++ MessageData.note m!"The rewrite tactic cannot substitute terms on which the type of the target expression depends. \
      The type of the expression{indentExpr e}\ndepends on the value{indentExpr lhs}"

def throwRewriteAssigned (goal : Expr) : MetaM Unit :=
  goal.mvarId!.checkNotAssigned `rewrite

def throwRewriteAssignInstance (goal : Expr) : MetaM Unit :=
  throwTacticEx `rewrite goal.mvarId! "failed to assign synthesized instance"

def throwRewriteNoLocation (goal : Expr) : MetaM Unit :=
  throwTacticEx `rewrite goal.mvarId! "Did not find an occurrence of the pattern in the current goal"

def throwRewriteEquations (decl : Name) (hint : Bool) : MetaM Unit := do
  let hint := if hint then MessageData.hint' m!"Try rewriting with `{Name.str decl unfoldThmSuffix}`" else m!""
  throwError m!"Failed to rewrite using equation theorems for `{.ofConstName decl}`" ++ hint

def throwRwaTypeMismatch (hyp actual target : Expr) : MetaM Unit := do
  throwError "Type mismatch: The rewritten hypothesis{indentExpr hyp}\n{← Meta.mkHasTypeButIsExpectedMsg actual target}"

/-- The error raised by the final type check of a native `simpa using`. -/
def throwSimpaMismatch (term target actual h : Expr) : MetaM Unit :=
  Term.throwTypeMismatchError target actual h
    (header? := some m!"Type mismatch: After simplification, term{indentExpr term}\n")

def instanceNoteOfString (s : String) : MessageData := .ofFormat (.text s)

/-- `elabNumLit`'s note on the instance `OfNat typeMVar val`. -/
def numeralInstanceNote (val : String) (typeMVar : Expr) : MessageData :=
  m!"numerals are polymorphic in Lean, but the numeral `{val}` cannot be used in a context where the expected type is{indentExpr typeMVar}\ndue to the absence of the instance above"

def throwMissingInstance (type : Expr) (extra? : Option MessageData) : MetaM Unit := do
  let extra := Term.extraMsgToMsg extra?
  let msg ← match type with
    | .app (.const cls _) (.const typ _) =>
      if ← Term.hasDerivingHandler cls then
        pure <| extra ++ .hint' m!"Adding the command `deriving instance {cls} for {typ}` may allow Lean to derive the missing instance."
      else pure <| extra ++ Term.useTraceSynthMsg
    | _ => pure <| extra ++ Term.useTraceSynthMsg
  throwNamedError lean.synthInstanceFailed "failed to synthesize instance of type class{indentExpr type}{msg}"

def throwUnassignedInstance (val : Expr) (extra? : Option MessageData) : MetaM Unit :=
  throwError "failed to assign synthesized type class instance{indentExpr val}{Term.extraMsgToMsg extra?}"

def throwDifferentInstances (old val : Expr) (extra? : Option MessageData) : MetaM Unit := do
  let (old, val) ← addPPExplicitToExposeDiff old val
  throwError "synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized{indentExpr val}\ninferred{indentExpr old}{Term.extraMsgToMsg extra?}"

def throwDifferentInstanceTypes (val oldType valType : Expr) (extra? : Option MessageData) : MetaM Unit := do
  let (oldType, valType) ← addPPExplicitToExposeDiff oldType valType
  throwError "synthesized type class instance type is not definitionally equal to expected type, synthesized{indentExpr val}\nhas type{indentExpr valType}\nexpected{indentExpr oldType}{Term.extraMsgToMsg extra?}"

def throwStuckInstance (type : Expr) (extra? : Option MessageData) : MetaM Unit := do
  let extra := Term.extraMsgToMsg extra?
  let some note ← (Term.explainStuckTypeclassProblem type).run'
    | throwError "typeclass instance problem is stuck, it is often due to metavariables{indentExpr type}{extra}"
  throwError m!"typeclass instance problem is stuck{indentExpr type}{note}{extra}"

def throwMatchPatternCount (expected : Nat) (patterns : Array Syntax) : MetaM Unit := do
  Meta.Match.throwIncorrectNumberOfPatternsAt (← getRef)
    (if patterns.size < expected then "Not enough" else "Too many") expected patterns.size patterns.toList

def throwSimpaOccurs (term goal : Expr) : MetaM Unit :=
  throwError "Occurs check failed: Expression{indentExpr term}\ncontains the goal {goal}"

def throwSimpaClose (proof goal : Expr) : MetaM Unit :=
  throwTacticEx `simpa goal.mvarId! m!"attempting to close the goal using{indentExpr proof}\nthis is often due to an occurs-check failure"

/-- The file pair belongs to the diagnostic even after another module installs its file map. -/
def diagnosticFile : BaseIO (String × FileMap) := fileRef.get

/-- Include a matcher in the diagnostic's environment for delayed delaboration. -/
def addDiagnosticMatcher (env : Environment) (name : Name) (info : MatcherInfo) : Environment :=
  Meta.Match.Extension.addMatcherInfo env name info

/-- Construct the diagnostic readers when an exception is observed. Their inputs belong to the
throwing context, including its file, environment, options and metavariable declarations. -/
def forceDiagnostic (file : String × FileMap) (env : Environment) (opts : Options) (traces : List Name)
    (ns : Name) (opens : List OpenDecl) (ref : Syntax) (lctx : LocalContext) (insts : LocalInstances)
    (mctx : MetavarContext) (configKey : UInt64) (exporting : Bool) (action : MetaM Unit) :
    IO (MessageData × Array InfoTree) := do
  let fo := keptFrameOptions opts traces
  let core : Core.Context := {
    fileName := file.1
    fileMap := file.2
    ref
    currNamespace := ns
    openDecls := opens
    options := fo.options
    maxRecDepth := fo.maxRecDepth
    maxHeartbeats := fo.maxHeartbeats
    initHeartbeats := ← initHeartbeats
  }
  let metaCtx : Meta.Context := { lctx, localInstances := insts, keyedConfig := keptKeyedConfig configKey }
  let make : MetaM MessageData := do
    let ex ← tryCatchRuntimeEx (do action; pure none) (fun ex => pure (some ex))
    match ex with
      | some (.error _ msg) =>
        let nc := { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
        return .withNamingContext nc (← addMessageContext msg)
      | some ex => throw ex
      | none => throwError "native diagnostic operation returned without throwing"
  let (msg, st) ← (make.run' metaCtx { mctx }).toIO core
    { env := env.setExporting exporting, ngen := { namePrefix := `_pp_uniq } }
  return (msg, st.infoState.trees.toArray.map (·.substitute st.infoState.assignment))

/-- Emit the already contextualized message at its reporting location. -/
def nativeStructuredMessage (s : FrameSpec) (severity : Nat) (linter? : Option Name) (data : MessageData) : IO (Out Unit) :=
  runFrame s do
    match linter? with
    | some opt => Linter.logLint ⟨opt, true⟩ (← getRef) data
    | none => logAt (← getRef) data (messageSeverity severity)

/-- The warning `checkExponent` logs for an exponent the native engine refused, at the frame's reference. -/
def nativeExponentWarning (s : FrameSpec) (n : Nat) : IO (Out Unit) := runFrame s (discard <| checkExponent n)
def nativeShiftLeftWarning (s : FrameSpec) (a n : Nat) : IO (Out Unit) := runFrame s (discard <| checkShiftLeft a n)

/-- Report the inductive universe inference warning with the command's pretty-printing options. -/
def inductiveUniverseWarning (s : FrameSpec) (levels : Array Level) : IO (Out Unit) := runFrame s do
  let #[u, r, result, ideal] := levels.extract 0 4 | unreachable!
  let mut constraints := #[]
  for i in [0:(levels.size - 4) / 2] do
    constraints := constraints.push <| indentD m!"{levels[4 + 2*i]!} ≤ {levels[5 + 2*i]!}"
  logWarning <| m!"Inferred universe level for type may be unnecessarily high. The inferred resulting universe is{indentD <| mkSort result}\nbut it possibly could be{indentD <| mkSort ideal}\nExplicitly providing a resulting universe with no metavariables will silence this warning."
    ++ .note m!"The elaborated resulting universe after constructor elaboration is{indentD <| mkSort u}\nThe inference algorithm attempts to compute the smallest level for `{r}` such that all universe constraints for all constructor fields are satisfied, with some approximations. The following derived constraint(s) are the cause of this possible unnecessarily high universe:{MessageData.joinSep constraints.toList ""}\nFor example, if the resulting universe is of the form `Sort (?r + 1)` and a constructor field is in universe `Sort u`, the constraint `u ≤ ?r + 1` leads to the unnecessarily high resulting universe `Sort (u + 1)`. Using `Sort (max 1 u)` avoids this universe bump, if using it is possible."

/-- `addDecl`'s `warnIfUsesSorry (decl)`: under `Elab.async`, a single definition, theorem, opaque or axiom is checked
in a task (`addDeclCore`'s `addConstAsync` cases) whose snapshot has the warning, logged on top of the messages so
far (`wrapAsyncAsSnapshot`'s `markAllReported`); other declarations are checked in place. -/
def addDeclWarnIfUsesSorry (markerId : Nat) (decl : Declaration) : CoreM Bool := do
  let inTask := Elab.async.get (← getOptions) && match decl with
    | .thmDecl _ | .defnDecl _ | .mutualDefnDecl [_] | .opaqueDecl _ | .axiomDecl _ => true
    | _ => false
  unless inTask do
    warnIfUsesSorry decl
    return false
  let messages := (← get).messages
  modify fun s => { s with messages := messages.markAllReported }
  try
    warnIfUsesSorry decl
    let logged := (← get).messages
    if logged.hasUnreported then
      let diagnostics ← Language.Snapshot.Diagnostics.ofMessageLog logged
      Core.logSnapshotTask (.finished none (.mk { desc := s!"\x00leap.kernel.{markerId}", diagnostics } #[]))
      return true
    return false
  finally
    modify fun s => { s with messages }

/-- The kernel's refusal of a declaration it checked after the command that added it (`addDeclCore`'s checking task):
`Kernel.Exception.toMessageData` of `kernelException`, logged as an error at the reference. -/
def nativeKernelMessage (s : FrameSpec) (env : Environment) (lctx : LocalContext) (kind : Nat) (names : Array Name)
    (exprs : Array Expr) (msg : String) : IO (Out Unit) :=
  runFrame s do
    logError ((kernelException env lctx kind names exprs msg).toMessageData (← getOptions))

/-- Report a stand-alone tactic suggestion at the keyword while replacing its whole original tactic. -/
def nativeTacticSuggestion (s : FrameSpec) (original : Syntax) (replacement : TSyntax `tactic) : IO (Out Unit) :=
  runFrame s do
    Meta.Tactic.TryThis.addSuggestion (← getRef) replacement (origSpan? := original)

def nativeTermSuggestion (s : FrameSpec) (original : Syntax) (replacement : Expr) : IO (Out Unit) :=
  runFrame s do
    Meta.Tactic.TryThis.addTermSuggestion (← getRef) replacement (origSpan? := original)

/-- Run the library search and report either success or whether it returned any suggestions. -/
def searchLibraryForTerm (s : FrameSpec) (goal : MVarId) : IO (Out (Option Bool)) :=
  runFrame s do
    return (← Meta.LibrarySearch.librarySearch goal).map fun suggestions => !suggestions.isEmpty

/-- `GuessLex.reportTerminationMeasures` for one predefinition of value `value` and measure `fn`, or with `recArg?`
`Structural.reportTermMeasure` for its structural argument: the measure as `termination_by` syntax, logged when
`showInferredTerminationBy` and suggested at `termination_by?` (`byQ`). -/
def reportTerminationMeasure (s : FrameSpec) (preDefRef : Syntax) (byQ : Option Syntax) (value fn : Expr)
    (recArg? : Option Nat) (extraParams : Nat) : IO (Out Unit) :=
  runFrame s do
    let measure : Elab.TerminationMeasure ← match recArg? with
      | some i => do
        let fn ← lambdaTelescope value fun xs _ => mkLambdaFVars xs xs[i]!
        pure { ref := .missing, structural := true, fn }
      | none => pure { ref := .missing, structural := false, fn }
    let stx := do
      let arity ← lambdaTelescope value fun xs _ => pure xs.size
      measure.delab arity (extraParams := extraParams)
    if recArg?.isNone && Elab.WF.GuessLex.showInferredTerminationBy.get (← getOptions) then
      logInfoAt preDefRef m!"Inferred termination measure:\n{← stx}"
    if let some ref := byQ then
      Meta.Tactic.TryThis.addSuggestion ref (← stx)

/-- Terms from native instance registration, in the telescope where the diagnostic arose. -/
inductive InstanceDiagnostic where
  | nonClass (inst : Name) (target : Expr)
  | impossible (positions : Array Nat) (args : Array Expr)
  | stuck (inst : Name) (type : Expr) (remaining : Array Expr)
  | outParams (target : Expr)
  | synthOrder (inst : Name) (order : Array Nat) (types : Array Expr)

def instanceDiagnostic (s : FrameSpec) (problem : InstanceDiagnostic) : IO (Out String) :=
  runFrame s do
    withOptions (fun _ => s.opts) do
      let msg : MessageData ← match problem with
        | .nonClass inst target => pure m!"The declaration `{← mkConstWithLevelParams inst}` should not be an instance as its return type `{target}` is not a type class."
        | .impossible positions args => do
          let mut lines := #[]
          for pos in positions, arg in args do
            if let some binder ← arg.fvarId!.ppAsBinder then
              lines := lines.push <| indentD m!"argument {pos}: `{binder}`"
          pure m!"This instance has {lines.size} argument{if lines.size = 1 then "" else "s"} that cannot be inferred using typeclass synthesis. Specifically\n{.joinSep lines.toList .nil}\n\nThese arguments are not instance-implicit and appear neither in another instance-implicit argument nor the return type, so they cannot be inferred using typeclass synthesis."
        | .stuck inst type remaining =>
          pure m!"cannot find synthesization order for instance {← mkConstWithLevelParams inst} with type{indentExpr type}\nall remaining arguments have metavariables:{.joinSep (remaining.map (fun t => indentExpr (t.setPPExplicit true))).toList .nil}"
        | .outParams target => pure m!"instance does not provide concrete values for (semi-)out-params{indentExpr (target.setPPExplicit true)}"
        | .synthOrder inst order types => do
          trace[Meta.synthOrder] "synthesizing the arguments of {← mkConstWithLevelParams inst} in the order {order}:{.joinSep (types.map indentExpr).toList .nil}"
          addTraceAsMessages
          pure .nil
      let msg := MessageData.withNamingContext { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls } (← addMessageContext msg)
      msg.toString

/-- The exception Lean's `resolveLValAux e eType lval` throws, for the native field notation's `lval`: `field` the
projection index (a natural literal) or the field name (a string literal), `levels` its explicit universe levels (a
constant's), and for an identifier's first field `suffix` the identifier's fields from it (a constant's name, else
anonymous). -/
def throwResolveLVal (fieldRef fullRef : Syntax) (e eType field levels suffix : Expr) : MetaM Unit := do
  let fieldRef ← if fieldRef.getPos?.isSome then pure fieldRef else getRef
  let us := levels.constLevels!
  let lval : Term.LVal := match field with
    | .lit (.natVal i) => .fieldIdx fieldRef i us
    | .lit (.strVal s) => .fieldName fieldRef s us (if suffix.constName!.isAnonymous then none else some suffix.constName!) fullRef
    | _ => .fieldIdx fieldRef 0 us
  discard <| (Term.resolveLValAux e eType lval).run'

def throwApplyUnification (subject : Nat) (hasConclusion : Bool) (goal term type conclusion target : Expr) : MetaM Unit := do
  let term? : Option MessageData := match subject with
    | 0 => none
    | 1 => some m!"`{term}`"
    | _ => some m!"'{.ofConstName term.constName!}'"
  Lean.Meta.throwApplyError goal.mvarId! type (if hasConclusion then some conclusion else none) target term? false

def throwReflAssigned (goal : Expr) : MetaM Unit := goal.mvarId!.checkNotAssigned `refl

def throwReflExpectedEquality (goal target : Expr) : MetaM Unit :=
  throwTacticEx `rfl goal.mvarId! m!"equality expected{indentExpr target}"

def throwReflEqualityMismatch (goal lhs rhs : Expr) : MetaM Unit :=
  throwTacticEx `rfl goal.mvarId! m!"equality lhs{indentExpr lhs}\nis not definitionally equal to rhs{indentExpr rhs}"

def throwRflExpectedRelation (goal : Expr) : MetaM Unit :=
  throwTacticEx `rfl goal.mvarId! <| m!"Expected the goal to be a binary relation"
    ++ MessageData.hint' m!"Reflexivity tactics can only be used on goals of the form `x ~ x` or `R x x`"

def throwRflMismatch (goal lhs rhs : Expr) : MetaM Unit := do
  let config ← getConfig
  throwTacticEx `rfl goal.mvarId! <| MessageData.ofLazyM (es := #[lhs, rhs]) <| withConfig (fun _ => config) do
    let (lhs, rhs) ← addPPExplicitToExposeDiff lhs rhs
    return m!"The left-hand side{indentExpr lhs}\nis not definitionally equal to the right-hand side{indentExpr rhs}"

def throwRflNoLemma (goal rel : Expr) : MetaM Unit :=
  throwTacticEx `rfl goal.mvarId! <| m!"No `[refl]` lemma registered for relation{indentExpr rel}"
    ++ MessageData.hint' m!"Add the `[refl]` attribute to reflexivity lemmas for{inlineExpr rel}to use this tactic"

def throwRflUnsolved (heq : Bool) (goal : Expr) (remaining : Array Expr) : MetaM Unit := do
  let msg := MessageData.tagged `Tactic.unsolvedGoals m!"unsolved goals\n{goalsToMessageData (remaining.toList.map (·.mvarId!))}"
  if heq then throwTacticEx `rfl goal.mvarId! msg else throwError msg

/-- The `[deprecated_arg]` entries of `declName`: each deprecated parameter and its new parameter, `none` when it was
removed. -/
def deprecatedArgsOf (s : FrameSpec) (declName : Name) : IO (Out (Array (Name × Option Name))) :=
  runFrame s do
    let some m := deprecatedArgExt.getState (← getEnv) |>.find? declName | return #[]
    return m.foldl (init := #[]) fun acc old e => acc.push (old, e.newArg?)

/-- The keys tested by `isDeprecatedSyntax`. The warning reads the full entry in `checkDeprecatedSyntax`. -/
def deprecatedSyntaxKinds (env : Environment) : Array Name :=
  (deprecatedSyntaxExt.getState env).foldl (init := #[]) fun acc kind _ => acc.push kind

/-- `checkDeprecatedSyntax` of the frame's syntax under its macro stack: the warning for a kind `deprecated_syntax`
deprecates, with the hint its replacement makes, at the syntax the user wrote, else at the macro that produced it. -/
def checkDeprecatedSyntaxAt (s : FrameSpec) : IO (Out Unit) :=
  runFrame s do checkDeprecatedSyntax s.ref (← read).macroStack

/-- `checkDeprecatedOpenedName` of the frame's identifier, which names `declName` relative to an opened namespace (an
`open`'s explicit or renamed declaration): the warning, with the hint to its replacement in that namespace. -/
def checkDeprecatedOpenedNameAt (s : FrameSpec) (declName : Name) : IO (Out Unit) :=
  runFrame s do OpenDecl.checkDeprecatedOpenedName s.ref declName

/-- `applyAttributesCore`'s report of the attribute `attrName` (with syntax `attrStx`) from the declaration attributes
`attrsStx` on `declName` when it adds declarations to a set used by automation (`checkDeprecatedAutomationAttr`), with the
suggestion to remove it from the list. -/
def checkDeclAutomationAttr (s : FrameSpec) (declName attrName : Name) (attrStx attrsStx : Syntax) : IO (Out Unit) :=
  runFrame s do
    if (← isAutomationAttr attrName) then
      let insts := attrsStx[1].getSepArgs
      let removal? ← match insts.findIdx? (·[1].getRange? == attrStx.getRange?) with
        | some i => Linter.mkListRemovalSuggestion attrsStx insts i
        | none => pure none
      Linter.checkDeprecatedAutomationAttr attrStx declName attrName removal?

/-- `elabAttr`'s deprecation check of the frame's identifier, the `k`-th target `declName` of the `attribute` command
adding the attributes `attrNames`: the warning unless no attribute is added or the target is deprecated (by them or
before) and an automation attribute among them reports it instead. -/
def checkAttributeTargetDeprecated (s : FrameSpec) (declName : Name) (attrNames : Array Name) : IO (Out Unit) :=
  runFrame s do
    let automationAttrs ← attrNames.filterM (isAutomationAttr ·)
    let isDeprecated := Linter.isDeprecated (← getEnv) declName || attrNames.any (· == `deprecated)
    unless attrNames.isEmpty || (isDeprecated && !automationAttrs.isEmpty) do
      Linter.checkDeprecatedAt s.ref declName

/-- `elabAttr`'s report of the attribute `attrName` (with syntax `attrStx`) the `attribute` command `stx` adds to its
`k`-th target `declName` when it adds declarations to a set used by automation (`checkDeprecatedAutomationAttr`): the
removal suggested is the attribute's when the command has one target, the target's when it has one attribute. -/
def checkAttributeCommandAutomationAttr (s : FrameSpec) (stx : Syntax) (k : Nat) (declName attrName : Name)
    (attrStx : Syntax) : IO (Out Unit) :=
  runFrame s do
    unless (← isAutomationAttr attrName) do return
    let idents := stx[4].getArgs
    let insts := stx[2].getSepArgs
    -- Removing the attribute would also remove it from the other declarations, and removing the
    -- declaration would also remove the other attributes from it
    let removal? ← if idents.size == 1 then
        match insts.findIdx? (·[1].getRange? == attrStx.getRange?) with
        | some i => Linter.mkListRemovalSuggestion stx insts i
        | none => pure none
      else if insts.size == 1 then
        Linter.mkListRemovalSuggestion stx idents k
      else
        pure none
    Linter.checkDeprecatedAutomationAttr attrStx declName attrName removal?

def matchingReflLemmas (s : FrameSpec) (rel : Expr) : IO (Out (Array Name)) :=
  runFrame s do (Meta.Rfl.reflExt.getState (← getEnv)).getMatch rel

def throwApplyArity (n : Nat) (type : Expr) : MetaM Unit :=
  throwError "Applied type takes fewer than {n} arguments:\n{indentExpr type}"

def throwApplyNMismatch (n : Nat) (target type : Expr) : MetaM Unit :=
  throwError "Type mismatch: target is{indentExpr target}\nbut applied expression has type{indentExpr type}\nafter applying {n} arguments."

def throwApplyAssigned (goal : Expr) : MetaM Unit :=
  goal.mvarId!.checkNotAssigned `apply

def throwApplyAssignInstance (goal : Expr) : MetaM Unit :=
  throwTacticEx `apply goal.mvarId! "failed to assign synthesized instance"
/-- Print a term suggested in a source edit. Unsolved metavariables delaborate to holes. -/
def hintTerm (s : FrameSpec) (value : Expr) : IO (Out String) :=
  runFrame s do
    let stx ← withOptions (pp.mvars.set · false) <| PrettyPrinter.delab value
    pure (← PrettyPrinter.ppCategory `term stx).pretty

/-- The term as it appears in diagnostics and trace tables. -/
def diagnosticTerm (s : FrameSpec) (value : Expr) : IO (Out String) :=
  runFrame s do
    pure (← ppExpr value).pretty

def throwIntroAnnotation (fvar actual annotated : Expr) : MetaM Unit := do
  throwError m!"Type mismatch: Hypothesis `{fvar}` " ++
    (← mkHasTypeButIsExpectedMsg actual annotated (trailing? := "due to the provided type annotation"))

def throwAssumptionFailed (goal : Expr) : MetaM Unit := do
  goal.mvarId!.checkNotAssigned `assumption
  throwTacticEx `assumption goal.mvarId!

def throwSubstInvalidEq (goal type : Expr) : MetaM Unit :=
  throwTacticEx `subst goal.mvarId!
    m!"invalid equality proof, it is not of the form (x = t) or (t = x){indentExpr type}"

/-- Add native inference events to the diagnostics of its Lean caller. -/
def addNativeDiagnostics (s : Meta.State) (events : NativeDiagnostics) : Meta.State :=
  let addCounts (m : PHashMap Name Nat) (counts : Array (Name × Nat)) :=
    counts.foldl (fun m (name, count) => m.insert name (count + (m.find? name).getD 0)) m
  { s with diag := {
      unfoldCounter := addCounts s.diag.unfoldCounter events.unfolded
      unfoldAxiomCounter := addCounts s.diag.unfoldAxiomCounter events.axioms
      heuristicCounter := addCounts s.diag.heuristicCounter events.heuristics
      instanceCounter := addCounts s.diag.instanceCounter events.instances
      synthPendingFailures := events.pending.foldl (fun m (type, msg) =>
        if m.contains type then m else m.insert type msg) s.diag.synthPendingFailures } }

/-- Report the native Meta state at the end of an elaboration scope with diagnostics enabled. -/
def reportNativeDiagnostics (s : FrameSpec) (events : NativeDiagnostics) : IO (Out Unit) :=
  runFrame s do
    modifyThe Meta.State fun state => addNativeDiagnostics state events
    Meta.reportDiag

def simpLoopLinterEnabled (env : Environment) (opts : Options) : IO Bool := do
  let linterOpts := (Linter.linterSetsExt.getState env).merged
  return Linter.getLinterValue Simp.linter.loopingSimpArgs ⟨opts, linterOpts⟩

/-- Report the origin and the other rewrites used by a looping native simp run. -/
def warnNativeSimpLoop (s : FrameSpec) (origin : Meta.Origin) (others : Array Meta.Origin)
    (exception : String) (force : Bool) : IO (Out Unit) := runFrame s do
  let name ← Meta.ppOrigin origin
  trace[Meta.Tactic.simp.loopProtection] "loop protection for {name}: got exception{indentD (m!"{exception}")}"
  let mut msg := m!"Possibly looping simp theorem: `{name}`"
  unless others.isEmpty do
    let causes := MessageData.andList (← others.mapM (return m!"`{← Meta.ppOrigin ·}`")).toList
    msg := msg ++ .note m!"Possibly caused by: {causes}"
  msg := msg ++ .hint' m!"You can disable a simp theorem from the default simp set by passing `- theoremName` to `simp`."
  if force then logWarning msg
  else Linter.logLint Simp.linter.loopingSimpArgs (← getRef) msg

/-- `Simp.reportDiag` of a native simp tactic's counters (`withSimpDiagnostics`). -/
def reportSimpDiag (s : FrameSpec) (usedCounts triedCounts : Array (Meta.Origin × Nat)) (congrCounts : Array (Name × Nat))
    (badKeys : Array (Meta.Origin × Array DiscrTree.Key × Expr)) : IO (Out Unit) :=
  runFrame s do
    let toMap {α} [BEq α] [Hashable α] (ps : Array (α × Nat)) : PHashMap α Nat := ps.foldl (fun m p => m.insert p.1 p.2) {}
    Simp.reportDiag {
      usedThmCounter := toMap usedCounts
      triedThmCounter := toMap triedCounts
      congrThmCounter := toMap congrCounts
      thmsWithBadKeys := badKeys.foldl (fun thms (origin, keys, proof) =>
        thms.push { origin, keys, proof, rfl := false, backwardRfl := false }) {} }

/-- Print and log a native placeholder or implicit-argument diagnostic in its registration context. -/
def logUnassignedMVar (s : FrameSpec) (lead : String) (goal : MVarId) (app? : Option Expr) (extra? : Option NativeMsg) :
    IO (Out Unit) :=
  runFrame s do
    let mut msg : MessageData := lead
    if let some app := app? then
      msg := msg ++ indentExpr app.setAppPPExplicitForExposingMVars
    msg := msg ++ Format.line ++ "context:" ++ Format.line ++ MessageData.ofGoal goal
    if let some extra := extra? then msg := msg.composePreservingKind (← extra.toMessageData)
    if app?.isNone then msg := .tagged `Elab.synthPlaceholder msg
    logErrorAt s.ref msg

/-- `LevelMVarErrorInfo.logError` of a registration made by Lean code, for the native registry. -/
def logUnassignedLevels (s : FrameSpec) (msg? : Option NativeMsg) (e : Expr) : IO (Out Unit) :=
  runFrame s do
    let e' ← Term.exposeLevelMVars (← instantiateMVars e)
    let msg ← match msg? with
      | some msg => msg.toMessageData
      | none => pure m!"don't know how to synthesize universe level metavariables"
    logErrorAt s.ref m!"{msg}{indentExpr e'}"

/-- Goal diagnostics use Lean's delaborator and formatter, independently of the imported environment's printer. -/
def diagnosticGoalsMessage (s : FrameSpec) (goals : List MVarId) : IO (Out String) := do
  let fns : PPFns := {
    ppExprWithInfos := fun ctx e => ctx.runMetaM (PrettyPrinter.ppExprWithInfos e)
    ppConstNameWithInfos := fun ctx n => ctx.runMetaM (PrettyPrinter.ppConstNameWithInfos n)
    ppTerm := fun ctx stx => ctx.runCoreM (PrettyPrinter.ppTerm stx)
    ppLevel := fun ctx l => ctx.runMetaM (PrettyPrinter.ppLevel l)
    ppGoal := fun ctx g => ctx.runMetaM (Meta.ppGoal g)
  }
  runFrame { s with env := ppExt.setState s.env fns } do
    withOptions (fun opts => opts.setBool `pp.raw (pp.raw.get s.opts) |>.setBool `pp.implementationDetailHyps true |>.setBool `pp.rawOnError true) do
      let msg := MessageData.withNamingContext { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
        (← addMessageContext m!"unsolved goals\n{goalsToMessageData goals}")
      msg.toString

/-- Report a native match problem in the contexts of its goal and alternatives. -/
def throwStuckMatch (s : FrameSpec) (p : Meta.Match.Problem) : IO (Out Unit) :=
  runFrame s do
    let problem ← p.toMessageData
    throwError "Failed to compile pattern matching: Stuck at{indentD problem}"

/-- The conditional-equation prover's `splitDiteTree` and two SplitIf operations, using the goal's decidable instance. -/
def simplifyOrSplitMatcherIf : Tactic.Tactic := fun _ => Tactic.liftMetaTactic fun g => do
  try
    return (← Lean.Meta.Match.splitDiteTree g).toList
  catch _ => pure ()
  let newGoal ← simpIfTarget g (useDecide := true) (useNewSemantics := true)
  if newGoal != g then return [newGoal]
  let some (pos, neg) ← splitIfTarget? g (useNewSemantics := true) | failure
  return [← trySubst pos.mvarId pos.fvarId, neg.mvarId]

def isDeprecatedDecl (env : Environment) (name : Name) : Bool :=
  Linter.isDeprecated env name

/-- `Term.checkDeprecatedCore name hint` at the frame's syntax, or at its identifier component `component`. `hint` is
the deprecation hint of the use: 0 none, 1 the identifier's (`.ident`), 2 a field's (`elabAppLValsAux`'s
`checkDeprecatedField`), 3 a leading-dot identifier's (`elabAppFn`'s `checkDeprecatedDotIdent`). -/
def checkTermDeprecation (s : FrameSpec) (name : Name) (component : Option (Nat × Option Nat))
    (hint : Nat) : IO (Out Unit) := runFrame s do
  let ref := match component with
    | none => s.ref
    | some (i, nFields) => (s.ref.identComponents nFields)[i]?.getD s.ref
  let hint : Linter.DeprecationHint := match hint with
    | 0 => .none
    | 1 => .ident
    | 2 => .custom fun newName => do
      if newName.getPrefix == name.getPrefix then
        Linter.mkReplacementHint ref newName.getString!
      else
        return .nil
    | _ => .custom fun newName => do
      if newName.getPrefix == name.getPrefix then
        Linter.mkReplacementHint ref ("." ++ newName.getString!)
      else if let some replacement ← unresolveNameGlobalAvoidingLocals? newName then
        Linter.mkReplacementHint ref replacement.toString
      else
        return .nil
  withRef ref <| Term.checkDeprecatedCore name hint

/-- `liftMacroM`'s traces of an expansion's `Macro.State.traceMsgs` (newest first): each as `trace` adds it. -/
def macroTraces (s : FrameSpec) (msgs : List (Name × String)) : IO (Out Unit) :=
  runFrame s do
    msgs.reverse.forM fun (cls, msg) => trace cls fun _ => msg

/-- A tactic handler returns the goal list at the point where it succeeded or threw. -/
inductive TacticResult where
  | done (goals : List MVarId)
  | failed (goals : List MVarId) (exception : Exception)

def runTactic (s : FrameSpec) (tac : Tactic.Tactic) (elaborator : Name) (stx : Syntax) (goals : List MVarId) (recover : Bool) :
    IO (Out TacticResult) :=
  runFrame s do
    markTermStateRoot
    let run : Tactic.TacticM TacticResult := Tactic.tryCatch
      (do tac stx; return .done (← Tactic.getUnsolvedGoals))
      fun ex => return .failed (← Tactic.getGoals) ex
    run.run { elaborator, recover } |>.run' { goals }

/-- Evaluate rewrite's generated configuration elaborator in the calling tactic context. -/
def rewriteConfig (s : FrameSpec) (cfg : Syntax) (goals : List MVarId) (recover : Bool) :
    IO (Out (TransparencyMode × Bool × Meta.Occurrences)) :=
  runFrame s do
    let run := Tactic.elabRewriteConfig cfg
    let config ← run.run { elaborator := ``Tactic.evalRewriteSeq, recover } |>.run' { goals }
    return (config.transparency, config.offsetCnstrs, config.occs)

/-- Evaluate constructor's generated configuration elaborator in the calling tactic context. -/
def constructorFirst (s : FrameSpec) (cfg : Syntax) (goals : List MVarId) (recover : Bool) :
    IO (Out Bool) :=
  runFrame s do
    let run := Tactic.elabConstructorConfig cfg
    let config ← run.run { elaborator := ``Tactic.evalConstructor, recover } |>.run' { goals }
    return config.first

private def decideConfigCore (elaborator : Name) (s : FrameSpec) (cfg : Syntax)
    (goals : List MVarId) (recover : Bool) : IO (Out (Bool × Bool × Bool)) :=
  runFrame s do
    let run := Tactic.elabDecideConfig cfg
    let config ← run.run { elaborator, recover } |>.run' { goals }
    return (config.kernel, config.native, config.revert)

def decideConfig := decideConfigCore ``Tactic.evalDecide

def nativeDecideConfig := decideConfigCore ``Tactic.evalNativeDecide

def nativeDecideProof (s : FrameSpec) (tacticName : Name) (target dec : Expr) : IO (Out Expr) :=
  runFrame s do
    match ← Meta.nativeEqTrue tacticName dec (axiomDeclRange? := s.ref) with
    | .success proof => return proof
    | .notTrue =>
      throwError "Tactic `{tacticName}` evaluated that the proposition{indentExpr target}\nis false"

def omegaConfig (s : FrameSpec) (cfg : Syntax) (goals : List MVarId) (recover : Bool) :
    IO (Out (Bool × Bool × Bool × Bool)) :=
  runFrame s do
    let run := Tactic.Omega.elabOmegaConfig cfg
    let config ← run.run { elaborator := ``Tactic.Omega.evalOmega, recover } |>.run' { goals }
    return (config.splitDisjunctions, config.splitNatSub, config.splitNatAbs, config.splitMinMax)

def elabSimpConfig (s : FrameSpec) (cfg : Syntax) (goals : List MVarId) (kind : Tactic.SimpKind)
    (recover : Bool) : IO (Out (Simp.Config × Options)) :=
  runFrame s do
    let run := Tactic.elabSimpConfig cfg kind
    let config ← run.run { elaborator := ``Tactic.evalSimp, recover } |>.run' { goals }
    return (config.config, config.userConfig)

/-- `norm_cast`'s configuration `cfg` (its `optConfig`) as Lean's `elabNormCastConfig` elaborates it: the simp
configuration its `derive` runs its passes with (`NormCastConfig.toConfig`). -/
def elabNormCastConfig (s : FrameSpec) (cfg : Syntax) (goals : List MVarId) (recover : Bool) : IO (Out Simp.Config) :=
  runFrame s do
    let run := Tactic.NormCast.elabNormCastConfig cfg
    let config ← run.run { elaborator := ``Tactic.NormCast.evalNormCast0, recover } |>.run' { goals }
    return config.toConfig

/-- The term elaborator `elabFn` on `stx` with expected type `expectedType?`: the term, its metavariables
instantiated; the synthetic metavariables it leaves pending go back to the native caller (`Out.pending`). -/
def runTerm (s : FrameSpec) (elabFn : Term.TermElab) (stx : Syntax) (expectedType? : Option Expr) : IO (Out Expr) :=
  runFrame s do
    markTermStateRoot
    -- `elabUsingElabFnsAux`: under `errToSorry`, an error or a term abort is logged and the term is a `sorry`.
    let e ← try elabFn stx expectedType? catch ex => match ex with
      | .error .. =>
        if (← read).errToSorry then Term.exceptionToSorry ex expectedType? else throw ex
      | .internal id _ =>
        if (← read).errToSorry && id == abortTermExceptionId then Term.exceptionToSorry ex expectedType? else throw ex
    instantiateMVars e

/-- Compile and run the sequence of a `by_elab` term in the active elaborator. -/
unsafe def evalTermElabSequence : Term.TermElab := fun stx _ => do
  let cmds : TSyntax `Lean.Parser.Term.doSeq := ⟨stx[1]⟩
  (← Term.evalTerm (TermElabM Expr) (mkApp (Lean.mkConst ``TermElabM) (Lean.mkConst ``Expr))
    (← `(do $cmds)))

/-- Compile a `by_elab` lambda and apply it to the expected type. -/
unsafe def evalTermElabFunction : Term.TermElab := fun value expectedType? => do
  let expr := Lean.mkConst ``Expr
  let type := Lean.mkForall `x .default (mkApp (Lean.mkConst ``Option) expr)
    (mkApp (Lean.mkConst ``TermElabM) expr)
  let action ← Term.evalTerm (Option Expr → TermElabM Expr) type value
  action expectedType?

/-- Control effects returned by a source-defined do element's handler. -/
structure DoControlResult where
  numRegularExits : Nat
  reassigns : Array Name
  breaks : Bool
  continues : Bool
  returnsEarly : Bool
  noFallthrough : Bool

def runDoControlInfo (s : FrameSpec) : IO (Out DoControlResult) := runFrame s do
  markTermStateRoot
  let kind := s.ref.getKind
  for handler in Do.controlInfoElemAttribute.getEntries (← getEnv) kind do
    let result ← catchInternalId unsupportedSyntaxExceptionId
      (some <$> handler.value ⟨s.ref⟩) (fun _ => pure none)
    if let some info := result then
      return ⟨info.numRegularExits, info.reassigns.toList.toArray, info.breaks, info.continues,
        info.returnsEarly, info.noFallthrough⟩
  throwError "No `ControlInfo` inference handler found for `{kind}` in syntax {indentD s.ref}\n\
    Register a handler with `@[doElem_control_info {kind}]`."

/-- Invoke a native continuation in the term and do readers of its caller. -/
@[extern "leap_run_native_do_action"]
opaque runNativeDoAction (id : Nat) (reader : @& Do.Context) (arg : Option Expr) : TermElabM Expr

def nativeDoReader (m : Expr) (u v : Level) (muts : Array Do.MutVar) (blockType retType : Expr)
    (retId : Nat) (breakId continueId : Option Nat) (liveness : Do.CodeLiveness)
    (ops : Option Do.DoOpsRef) : Do.Context :=
  let cont : Do.ContInfo := {
    returnCont := ⟨retType, fun value reader => runNativeDoAction retId reader (some value)⟩
    breakCont := breakId.map fun id reader => runNativeDoAction id reader none
    continueCont := continueId.map fun id reader => runNativeDoAction id reader none
  }
  { monadInfo := { m, u, v }
    mutVars := muts
    mutVarDefs := muts.foldl (fun defs mutVar => defs.insert mutVar.getId mutVar) {}
    doBlockResultType := blockType
    contInfo := cont.toContInfoRef
    deadCode := liveness
    ops := ops.getD Do.DoOps.default.toDoOpsRef }

def runDoAction (s : FrameSpec) (reader : Do.Context) (action : Do.DoElabM Expr) : IO (Out Expr) :=
  runFrame s do
    markTermStateRoot
    action.run reader

def runDoReturn (s : FrameSpec) (reader : Do.Context) (action : Expr → Do.DoElabM Expr)
    (value : Expr) : IO (Out Expr) :=
  runDoAction s reader (action value)

def runDoMonadApp (s : FrameSpec) (reader : Do.Context) (type : Expr) : IO (Out Expr) :=
  runDoAction s reader (Do.mkMonadApp type)

def runDoPure (s : FrameSpec) (reader : Do.Context) (type value : Expr) : IO (Out Expr) :=
  runDoAction s reader (Do.mkPureApp type value)

def runDoBind (s : FrameSpec) (reader : Do.Context) (a b value cont : Expr) : IO (Out Expr) :=
  runDoAction s reader (reader.ops.toDoOps.mkBindApp a b value cont)

def doIsPure (ops : Do.DoOpsRef) (value : Expr) : Option Expr :=
  ops.toDoOps.isPureApp? value

abbrev DoBuiltinTable := KeyedDeclsAttribute.Table Do.DoElab

def doElemBuiltinTable : IO DoBuiltinTable := do
  return ← Do.doElemElabAttribute.tableRef.get

private def isDoBuiltin (builtins : DoBuiltinTable) (kind decl : Name) : Bool :=
  (builtins.findD kind []).any (·.declName == decl)

/-- Whether the first visible registered handler takes precedence over a native builtin. -/
def doElemOverridesBuiltin (builtins : DoBuiltinTable) (env : Environment) (kind : SyntaxNodeKind) : Bool :=
  match Do.doElemElabAttribute.getEntries env kind with
  | entry :: _ => !isDoBuiltin builtins kind entry.declName
  | [] => (builtins.find? kind).isSome

inductive DoElemResult where
  | declined
  | builtin
  | value (expr : Expr)
  | postponed (entry : KeyedDeclsAttribute.AttributeEntry Do.DoElab)

/-- Run one registered elaborator. A declined alternative also rolls back the native
caller, since the continuation can have elaborated native code before it declines. -/
def runDoElem (s : FrameSpec) (reader : Do.Context) (builtins : DoBuiltinTable) (resultName : Name) (resultType : Expr)
    (continuation index : Nat) (selected : Option (KeyedDeclsAttribute.AttributeEntry Do.DoElab))
    (duplicable nativeBuiltin catchPostpone : Bool) : IO (Out DoElemResult) :=
  runFrame s do
    markTermStateRoot
    let kind := s.ref.getKind
    let fn ← match selected with
      | some fn => pure fn
      | none => do
        let entries := Do.doElemElabAttribute.getEntries (← getEnv) kind
        if entries.isEmpty then
          throwError "elaboration function for `{kind}` has not been implemented{indentD s.ref}"
        let some fn := entries[index]? | throwError "unexpected `do` element syntax{indentD s.ref}"
        pure fn
    if nativeBuiltin && isDoBuiltin builtins kind fn.declName then return .builtin
    let cont : Do.DoElemCont := {
      resultName, resultType
      k := fun ctx => runNativeDoAction continuation ctx none
      kind := if duplicable then .duplicable else .nonDuplicable
    }
    let saved ← Term.saveState
    let expected ← (Do.mkMonadApp reader.doBlockResultType).run reader
    try
      let value ← Term.withTermInfoContext' fn.declName s.ref (expectedType? := expected) do
        (fn.value ⟨s.ref⟩ cont).run reader
      return .value value
    catch ex => match ex with
      | .internal id _ =>
        if selected.isNone && id == unsupportedSyntaxExceptionId then
          saved.restore
          return .declined
        else if catchPostpone && id == postponeExceptionId then
          saved.restore
          return .postponed fn
        else
          throw ex
      | _ => throw ex

/-- Run the legacy syntax translator in the current term reader. Its generated term
returns through the normal term elaboration boundary. -/
def runLegacyDo (s : FrameSpec) (expected : Option Expr) : IO (Out Expr) :=
  runFrame s do
    markTermStateRoot
    catchInternalId unsupportedSyntaxExceptionId (Term.Do.elabDo s.ref expected) fun _ =>
      throwError "unexpected syntax{indentD s.ref}"

/-- The cbv simproc `declName` on `e`, as `cbvCore`'s `SimpM` calls it (`cbvSimprocDispatch`), with `maxSteps`: `none` for
`.rfl`, else the new term and its proof; and whether the result is done and whether it is context dependent. -/
def runCbvSimproc (s : FrameSpec) (declName : Name) (e : Expr) (maxSteps : Nat) :
    IO (Out (Option (Expr × Expr) × Bool × Bool)) :=
  runFrame s do
    let simprocs ← Tactic.Cbv.getCbvSimprocs
    let entries := simprocs.pre.values ++ simprocs.eval.values ++ simprocs.post.values
    let some entry := entries.find? (·.declName == declName)
      | throwError "unknown cbv simproc `{declName}`"
    Sym.SymM.run do Sym.withoutShareCommonChecks do
      let e ← Sym.shareCommon e
      match ← Sym.Simp.SimpM.run' (entry.proc e) (methods := Tactic.Cbv.mkCbvMethods simprocs) (config := { maxSteps }) with
      | .rfl done cd => return (none, done, cd)
      | .step e' h done cd => return (some (e', h), done, cd)

/-! Simprocs of a native simp run: the sets a `simp` call uses, and what a simproc it calls back runs in. -/

/-- `x` in a Core context with `env` and `opts`, its error as text. -/
def runCoreIO (x : CoreM α) (env : Environment) (opts : Options) : IO (Except String α) := do
  let (fileName, fileMap) ← fileRef.get
  match ← (x.toIO { fileName, fileMap, options := opts } { env }).toBaseIO with
  | .ok (a, _) => return .ok a
  | .error e => return .error (toString e)

/-- The simprocs a `simp` call uses, as Lean's `mkSimpContext` and `elabSimpArgs` compute them: the default simprocs
unless `simp only`, those of the simp sets `sets` among its arguments, and the simprocs `listed` among them added
(post unless `↓`). The native run leaves out the erased ones. -/
def simprocsArray (useDefault : Bool) (sets : Array Name) (listed : Array (Name × Bool))
    (env : Environment) (opts : Options) : IO (Except String Simp.SimprocsArray) :=
  runCoreIO (do
    let base ← if useDefault then Simp.getSimprocs else pure {}
    let mut ss : Simp.SimprocsArray := #[base]
    for s in sets do
      if let some ext ← Simp.getSimprocExtension? s then
        ss := ss.push (← ext.getSimprocs)
    for (n, post) in listed do
      ss ← ss.add n post
    return ss) env opts

/-- `s` with what a native simp run recorded: the theorems it used, in the order it used them (`recordSimpTheorem`'s
`UsedSimps.insert`), and its diagnostic counters (`Simp.Diagnostics`) added to `s`'s. -/
def simpStateWith (s : Simp.State) (used : Array Meta.Origin) (usedCounts triedCounts : Array (Meta.Origin × Nat))
    (congrCounts : Array (Name × Nat)) (badKeys : Array (Meta.Origin × Array DiscrTree.Key × Expr)) (steps : Nat) : Simp.State :=
  let add {α} [BEq α] [Hashable α] (m : PHashMap α Nat) (p : α × Nat) := m.insert p.1 (m.findD p.1 0 + p.2)
  { s with
    numSteps := steps
    usedTheorems := used.foldl (·.insert ·) s.usedTheorems
    diag := { s.diag with
      usedThmCounter := usedCounts.foldl add s.diag.usedThmCounter
      triedThmCounter := triedCounts.foldl add s.diag.triedThmCounter
      congrThmCounter := congrCounts.foldl add s.diag.congrThmCounter
      thmsWithBadKeys := badKeys.foldl (fun thms (origin, keys, proof) =>
        thms.push { origin, keys, proof, rfl := false, backwardRfl := false }) s.diag.thmsWithBadKeys } }

/-- The declaration origins in the order `recordSimpUses` visits them. -/
def simpUseDecls (origins : Array Meta.Origin) : Array Name := Id.run do
  let used := origins.foldl Simp.UsedSimps.insert {}
  let mut decls := #[]
  for (origin, _) in used.map do
    if let .decl decl .. := origin then
      decls := decls.push decl
  return decls

/-- How many theorems `s` records as used. -/
def simpUsedCount (s : Simp.State) : Nat :=
  s.usedTheorems.size

/-- The theorems `s` records as used from the `n`th on, in the order they were first used. -/
def simpUsedSince (s : Simp.State) (n : Nat) : Array Meta.Origin :=
  let es := s.usedTheorems.map.foldl (fun es o i => if i ≥ n then es.push (o, i) else es) #[]
  (es.qsort (·.2 < ·.2)).map (·.1)

/-- Whether `n` is a simproc (`Simp.isSimproc`: its declaration has keys, or it is a builtin one). -/
def isSimprocDecl (n : Name) (env : Environment) (opts : Options) : IO Bool := do
  IO.ofExcept (← runCoreIO (Simp.isSimproc n) env opts)

/-- `env` with the auxiliary lemma `name` the native elaborator made in the module-local auxiliary lemma cache, as
`mkAuxLemma`'s `mkNewAuxLemma` enters a new one. -/
def addCachedAuxLemma (env : Environment) (name : Name) (levelParams : List Name) (type : Expr) (isPrivate defeq : Bool) :
    Environment :=
  auxLemmasExt.modifyState env fun ⟨lemmas⟩ => ⟨lemmas.insert { type, isPrivate, defeq } (name, levelParams)⟩

/-- The lemma for this statement and visibility in the module-local auxiliary lemma cache. -/
def cachedAuxLemma (s : AuxLemmas) (type : Expr) (isPrivate defeq : Bool) : Name :=
  (s.lemmas.find? { type, isPrivate, defeq }).map (·.1) |>.getD .anonymous

/-- The `pre` step (`kind` 0) or `post` step of the native simp run whose callback runs, on `e`. The host replaces
it; the body uses every argument so that the compiler keeps them all. -/
@[noinline] opaque nativeSimpStep (kind : Nat) (e : Expr) : Simp.SimpM Simp.Step := do
  if kind == 0 then return .continue else return .visit (← Simp.simp e)

/-- The discharger of the native simp run whose callback runs, on `e` (the host replaces it, as `nativeSimpStep`). -/
@[noinline] opaque nativeDischarge (e : Expr) : Simp.SimpM (Option Expr) := do
  return (← Simp.simp e).proof?

/-- The methods of a native simp run's callbacks: its `pre` and `post` steps and its discharger. `Simp.simp` and
`Simp.dsimp` with these methods continue the run too. -/
def nativeMethods : Simp.Methods :=
  { pre := nativeSimpStep 0, post := nativeSimpStep 1, discharge? := nativeDischarge }

/-- The instances the innermost scope of `env`'s instance extension has beyond the innermost scope of `env₀`'s, with
their priorities: Lean code's new ones, local ones (`classical`: `pushScope`, then
`addInstance Classical.propDecidable .local 10`) and scoped ones it activated (`open Classical in`: `pushScope`, then
`activateScoped`). -/
def addedInstances (env₀ env : Environment) : Array (Name × Nat) :=
  match (Meta.instanceExtension.ext.getState env).stateStack, (Meta.instanceExtension.ext.getState env₀).stateStack with
  | top :: _, top₀ :: _ =>
    top.state.instanceNames.fold (init := #[]) fun acc n e =>
      if !top₀.state.instanceNames.contains n then acc.push (n, e.priority) else acc
  | _, _ => #[]

/-- Overlay the native run's additions and erasures on its first theorem set. Return the original sets
for reuse by subsequent callbacks, which may run under different local hypotheses. -/
def callbackSimpTheorems (sets : Array Name) (hasBase : Bool) (thms : Array SimpTheorem)
    (unfold : Array Name) (erased : Array Meta.Origin) (cached : Option SimpTheoremsArray) :
    MetaM (SimpTheoremsArray × SimpTheoremsArray) := do
  let base ← match cached with
    | some base => pure base
    | none => do
      let mut base : SimpTheoremsArray := if hasBase then #[] else #[{}]
      -- The simp call recorded its sets' extensions when it resolved them (`elabSimpArgs`' `resolveExt`); rebuilding
      -- them here is the callback's, which records nothing.
      for n in sets do
        if let some ext := (← simpExtensionMapRef.get)[n]? then
          base := base.push (← ext.getTheorems)
      pure base
  let mut t := base[0]?.getD {}
  for thm in thms do
    t := (t.unerase thm.origin).addSimpTheorem thm
  for n in unfold do
    t := t.addDeclToUnfoldCore n
  for origin in erased do
    t := t.eraseCore origin
  let arr := if base.isEmpty then #[t] else base.set! 0 t
  return (arr, base)

/-- What a simproc a native simp run calls back runs in (`SimpM` and below): the native run's methods, a
`Simp.Context` with `config`, the run's theorems and simp congruence theorems, a fresh
`Simp.State`, and the frame's Meta and Core contexts and states (`s`), the Meta context as `SimpM.run` sets it
(`withSimpContext`: reducible, `config`'s `etaStruct`); and the run's theorems and its unmodified theorem sets, for the next
callbacks: `full` and `cached` when the run's overlay has not changed since, `cached` alone when only the overlay has. -/
def simpCallbackEnv (config : Simp.Config) (userConfig : Options) (full : Option SimpTheoremsArray) (cached : Option SimpTheoremsArray)
    (mkThms : Option SimpTheoremsArray → MetaM (SimpTheoremsArray × SimpTheoremsArray)) (s : FrameSpec) :
    IO (Except String (Simp.MethodsRef × Simp.Context × IO.Ref Simp.State × Meta.Context × IO.Ref Meta.State ×
      Core.Context × IO.Ref Core.State × SimpTheoremsArray × SimpTheoremsArray)) := do
  let coreCtx ← s.coreContext
  let coreRef ← IO.mkRef (← s.coreState)
  let metaRef ← IO.mkRef s.metaState
  let mk : MetaM (Simp.Context × Meta.Context × SimpTheoremsArray × SimpTheoremsArray) := do
    let (thms, base) ← match full, cached with
      | some thms, some base => pure (thms, base)
      | _, _ => mkThms cached
    let sctx ← (← Simp.mkContext config thms (← getSimpCongrTheorems) userConfig).setLctxInitIndices
    withConfig (fun c => { c with etaStruct := config.etaStruct }) <| withReducible do
      return (sctx, ← read, thms, base)
  match ← ((mk s.metaContext metaRef) coreCtx coreRef).toBaseIO with
  | .ok (sctx, metaCtx, thms, base) =>
    return .ok (nativeMethods.toMethodsRef, sctx, ← IO.mkRef {}, metaCtx, metaRef, coreCtx, coreRef, thms, base)
  | .error e => return .error (← e.toMessageData.toString)

def simpCongrTheoremsIn (env : Environment) : SimpCongrTheorems :=
  congrExtension.getState env

def simpCongrEntries (theorems : SimpCongrTheorems) : Array (Name × List SimpCongrTheorem) :=
  theorems.lemmas.fold (fun entries name lemmas => entries.push (name, lemmas)) #[]

/-- The exception `throwError msg` raises. -/
def mkError (msg : String) : Exception :=
  .error .missing (MessageData.ofFormat (.text msg))

/-- `mkError` at `ref`, the reference the native error has. -/
def mkErrorAt (ref : Syntax) (msg : String) : Exception :=
  .error ref (MessageData.ofFormat (.text msg))

/-- The error `addDecl` throws for the kernel exception `ex` (`throwKernelException`). -/
def kernelError (ex : Kernel.Exception) (opts : Options) : Exception :=
  .error .missing (ex.toMessageData opts)

/-- The internal exception caught when instance search waits for unresolved metavariables. -/
def mkStuckException (_ : Unit) : Exception :=
  .internal isDefEqStuckExceptionId

/-- The internal exception caught when `stringLitToCtor := false` rejects expanding a `String` literal. -/
def mkStringLitToCtorException (_ : Unit) : Exception :=
  .internal Meta.stringLitToCtorExceptionId

/-- The internal exception an elaborator throws to postpone (`tryPostpone`). -/
def mkPostponeException (_ : Unit) : Exception :=
  .internal postponeExceptionId

def mkUnsupportedSyntaxException (_ : Unit) : Exception :=
  .internal unsupportedSyntaxExceptionId

/-- The internal exception that stops tactic execution after diagnostics have been logged. -/
def mkAbortTacticException (_ : Unit) : Exception :=
  .internal abortTacticExceptionId

/-- The internal exception that stops a term's elaboration after its errors have been logged. -/
def mkAbortTermException (_ : Unit) : Exception :=
  .internal abortTermExceptionId

/-- The internal exception that stops a command after its errors have been logged. -/
def mkAbortCommandException (_ : Unit) : Exception :=
  .internal abortCommandExceptionId

/-- The restart requested by an auto-bound identifier in a native term callback. -/
def mkAutoBoundException (n : Name) : Exception :=
  .internal Elab.autoBoundImplicitExceptionId <| KVMap.empty.insert `localId n

/-- The message of exception `e`. -/
def exceptionToString (e : Exception) : IO String :=
  e.toMessageData.toString

/-! Parsers written in Lean, which leap's parser runs through the meta layer (`elab/src/elab/lean_meta/parser.rs`).
The constructors of `ParserContext` and `SyntaxStack`'s fields are private, so contexts and states are built and
read here. -/

open Parser in
/-- The token trie visible to a parser in its current scope. -/
def parserTokens (tokens : Array String) : TokenTable :=
  tokens.foldl (fun table tk => table.insert tk tk) ({} : TokenTable)

open Parser in
/-- Run `p` on `input` from `s` with the cacheable context `cc`. -/
def runParserFn (p : ParserFn) (input fileName : String) (env : Environment) (opts : Options) (currNamespace : Name)
    (tokens : TokenTable) (cc : CacheableParserContext) (s : ParserState) : ParserState :=
  let ictx := mkInputContext input fileName (normalizeLineEndings := false)
  (adaptCacheableContextFn (fun _ => cc) p).run ictx { env, options := opts, currNamespace } tokens s

open Parser in
/-- A parser state on `input`: the syntax stack, `lhsPrec`, the position, the error and the recovered errors, and
a fresh cache. -/
def parserState (input : String) (stack : SyntaxStack) (lhsPrec pos : Nat) (errorMsg : Option Error)
    (recovered : Array (String.Pos.Raw × SyntaxStack × Error)) : ParserState :=
  { stxStack := stack, lhsPrec, pos := ⟨pos⟩, cache := initCacheForInput input, errorMsg, recoveredErrors := recovered }

open Parser in
/-- The parts of a parser state `parserState` takes, but the cache. -/
def parserStateParts (s : ParserState) :
    SyntaxStack × Nat × Nat × Option Error × Array (String.Pos.Raw × SyntaxStack × Error) :=
  (s.stxStack, s.lhsPrec, s.pos.byteIdx, s.errorMsg, s.recoveredErrors)

open Parser in
/-- The parts of a parser context the meta layer's native parsers read: the input, the file name, the cacheable
context and the token table. -/
def parserContextParts (c : ParserContext) : String × String × CacheableParserContext × TokenTable :=
  (c.inputString, c.fileName, c.toCacheableParserContext, c.tokens)

open Parser in
/-- The cacheable context with these fields. -/
def cacheableContext (prec quotDepth : Nat) (suppressInsideQuot : Bool) (savedPos? : Option Nat)
    (forbiddenTks : Array String) : CacheableParserContext :=
  { prec, quotDepth, suppressInsideQuot, savedPos? := savedPos?.map (⟨·⟩), forbiddenTks }

open Parser in
/-- The fields of a cacheable context. -/
def cacheableContextParts (c : CacheableParserContext) : Nat × Nat × Bool × Option Nat × Array String :=
  (c.prec, c.quotDepth, c.suppressInsideQuot, c.savedPos?.map (·.byteIdx), c.forbiddenTks)

open Parser in
/-- The first tokens, registered tokens and syntax kinds of a parser. -/
def parserInfoParts (p : Parser) : FirstTokens × List Token × Array SyntaxNodeKind :=
  (p.info.firstTokens, p.info.collectTokens [], (p.info.collectKinds {}).foldl (fun ks k _ => ks.push k) #[])

open Parser in
/-- The parser aliases registered by initializers, with the information used by syntax elaboration. -/
def parserAliasEntries (aliases : @& AliasTable Parser) :
    IO (Array (Name × Nat × Name × Option Name × Option Nat × Bool)) := do
  let kinds ← parserAlias2kindRef.get
  let infos ← parserAliases2infoRef.get
  return aliases.foldl (init := #[]) fun entries name value =>
    let arity := match value with | .const _ => 0 | .unary _ => 1 | .binary _ => 2
    let info := (infos.find? name).getD {}
    entries.push (name, arity, info.declName, kinds.find? name, info.stackSz?, info.autoGroupArgs)

open Parser in
/-- Apply the parser value installed by an initializer. -/
def applyParserAlias (name : Name) (args : Array Parser) : IO Parser := do
  match args.size with
  | 0 => getConstAlias parserAliasesRef name
  | 1 => return (← getUnaryAlias parserAliasesRef name) args[0]!
  | 2 => return (← getBinaryAlias parserAliasesRef name) args[0]! args[1]!
  | _ => throw <| IO.userError "invalid parser alias arity"

open Parser in
/-- The parser function of the meta layer's native parser `id` (replaced by the meta layer). -/
@[noinline] opaque nativeParserFn (id : Nat) (c : ParserContext) (s : ParserState) : ParserState := s

open Parser in
/-- The meta layer's native parser `id` and its registration information. -/
def nativeParser (id : Nat) (parts : Option (FirstTokens × List Token × Array SyntaxNodeKind)) : Parser :=
  let info := match parts with
    | none => {}
    | some (firstTokens, tokens, kinds) => {
      firstTokens
      collectTokens := (tokens ++ ·)
      collectKinds := fun ks => kinds.foldl (fun ks kind => ks.insert kind) ks }
  { info, fn := nativeParserFn id }

/-- The position where the top-level command being elaborated begins, its frames' `Command.Context.cmdPos`. -/
private initialize commandPosRef : IO.Ref String.Pos.Raw ← IO.mkRef 0

/-- Set the position where the top-level command being elaborated begins. -/
def setCommandPos (pos : Nat) : BaseIO Unit :=
  commandPosRef.set ⟨pos⟩

/-- The module's stateful linters' states after its last command (`Command.State.prevLinterStates`) and its code quality
entry tasks so far (`Command.State.codeQualityEntryTasks`), which its linters update and its commands read, a guarded
command's own linters among them: the file's command state keeps them across commands, as Lean's frontend does. -/
private initialize frontendLinterStates : IO.Ref (Option (Task (Array Command.LinterState))) ← IO.mkRef none
private initialize frontendCodeQualityEntryTasks : IO.Ref (Array (Task (Array Linter.CodeQualityLogEntry))) ← IO.mkRef #[]

/-- The frame's command context and state: one scope with the frame's namespace, open declarations, options,
universe names and visibility (`public section`, `meta section`, `noncomputable section`). -/
def FrameSpec.command (s : FrameSpec) : IO (Command.Context × Command.State) := do
  -- The scope's options as the command elaborator has them: its messages are the command's own.
  let opts := s.traces.foldl (fun o c => o.setBool (`trace ++ c) true) s.opts
  let (fileName, fileMap) ← fileRef.get
  let ctx : Command.Context := {
    fileName, fileMap, cmdPos := ← commandPosRef.get, quotContext? := s.mainModule, currMacroScope := s.currMacroScope,
    ref := s.ref, macroStack := s.macroStack, snap? := none, cancelTk? := none, suppressElabErrors := ← suppressElabErrors,
    checkDeprecated := s.checkDeprecated }
  let st : Command.State := {
    env := s.env
    maxRecDepth := maxRecDepth.get opts
    messages := ← currentMessages
    snapshotTasks := ← currentSnapshotTasks
    prevLinterStates := ← frontendLinterStates.get
    scopes := mkScope s.scopeHeader opts s.currNamespace s.openDecls s.levelNames s.varDecls s.varUIds s.includedVars s.omittedVars
      s.isNoncomputableSection s.isPublic s.isMetaSection s.expose :: s.outerScopes
    nextMacroScope := s.nextMacroScope, ngen := { namePrefix := s.namePrefix, idx := s.ngenIdx }, auxDeclNGen := ← auxDeclNGen }
  return (ctx, st)

private unsafe def sameObjectImpl {α : Type} (a b : α) : Bool := ptrEq a b

/-- Whether a command left an immutable state or one of its fields untouched. -/
@[implemented_by sameObjectImpl] private opaque sameObject {α : Type} (a b : α) : Bool

/-- Run the command elaborator `cmd` on `stx` in the frame `s`: the environment it leaves, the next macro scope and the
info trees it recorded (holes filled in), or `none` when it rejects the syntax (`unsupportedSyntax`, whose state `elabCommandUsing` discards). A command that
throws leaves the state it threw in, its exception logged, as Lean's command loop runs it (`withLogging`); its
message log is returned to the caller. -/
private initialize forwardedLazyInfo : IO.Ref (Array (MVarId × InfoTree)) ← IO.mkRef #[]

/-- The proof trees of asynchronous theorems behind holes of the trees `runCommand` returned last (its state's
`lazyAssignment`), which its caller keeps. -/
def takeForwardedLazyInfo : IO (Array (MVarId × InfoTree)) :=
  forwardedLazyInfo.modifyGet ((·, #[]))

private inductive CommandStatus where
  | completed
  | unsupported
  | threw

private abbrev CommandOutput := Option (Environment × Nat × Array Elab.InfoTree × Option (List Command.Scope))

-- A thrown exception terminates a command, even when logging it commits the state
-- the command reached. A caller continuing the same declaration needs both results.
private def runCommandWith {α : Type} (s : FrameSpec) (cmd : Command.CommandElab) (stx : Syntax)
    (finish : Bool → CommandOutput → α) : IO α := do
  let (ctx, st) ← s.command
  let scopes0 := st.scopes
  let initial := st.messages
  let initialTasks := st.snapshotTasks
  -- `elabCommand`: the command's exception logged (`withLogging`), then its traces become its messages
  -- (`addTraceAsMessages`), whatever it throws.
  let body : Command.CommandElabM CommandStatus := do
    try
      cmd stx
      pure .completed
    catch ex =>
      if let .internal id _ := ex then
        if id == unsupportedSyntaxExceptionId then return .unsupported
      logException ex
      pure .threw
  let run : Command.CommandElabM CommandStatus := tryFinally body addTraceAsMessages
  -- `withLoggingExceptions`: an exception `try … catch` lets through (an interrupt) ends the command silently, with
  -- the state it leaves.
  let run : Command.CommandElabM CommandStatus := fun ctx ref => EIO.catchExceptions (run ctx ref) fun _ => pure .threw
  match ← (run.run ctx |>.run st).toBaseIO with
  | .ok (.unsupported, _) => return finish false none
  | .ok (status, st) =>
    captureFrontendTrace st.traceState
    setAuxDeclNGen st.auxDeclNGen
    commitMessages initial st.messages
    commitSnapshotTasks initialTasks st.snapshotTasks
    frontendLinterStates.set st.prevLinterStates
    -- The scopes the command leaves, when it changed them (`modifyScope`, scope commands it ran).
    let scopes := if sameObject st.scopes scopes0 then none else some st.scopes
    forwardedLazyInfo.set <| st.infoState.lazyAssignment.toList.toArray.map fun (m, t) => (m, t.get)
    return finish (status matches .threw) <| some (st.env, st.nextMacroScope, st.infoState.trees.toArray.map (·.substitute st.infoState.assignment), scopes)
  | .error _ => unreachable!

def runCommand (s : FrameSpec) (cmd : Command.CommandElab) (stx : Syntax) :
    IO (Option (Environment × Nat × Array Elab.InfoTree × Option (List Command.Scope))) :=
  runCommandWith s cmd stx fun _ out => out

/-! Records of what a command adds to extensions, in the format of the term-elab exporter's `meta` records
(`bench/term-elab/TermElab.lean`), which the engine takes up. -/

def nameToJson (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

/-- A key as text; names are escaped component by component (`toStringWithSep`), with macro scopes too, so that
the name reads back: `toString` leaves a name with macro scopes unescaped, a digit-only component of its module then
reading as a number. -/
def keyToString : DiscrTree.Key → String
  | .const n a => s!"const:{n.toStringWithSep "." true}:{a}"
  | .fvar .. => "fvar"
  | .lit (.natVal v) => s!"lit:{v}"
  | .lit (.strVal v) => s!"lit:{v.quote}"
  | .star => "*"
  | .other => "other"
  | .arrow => "arrow"
  | .proj s i n => s!"proj:{s.toStringWithSep "." true}:{i}:{n}"

abbrev InstanceLeafChange := Array String × Array (Name × Nat × Array Nat)

structure InstanceViewChange where
  leaves : Array InstanceLeafChange
  opened : Array Name
  closed : Array Name
  erased : Array Name
  restored : Array Name

private unsafe def instanceLeafChanges (keys : Array DiscrTree.Key)
    (before after : Option (DiscrTree.Trie InstanceEntry))
    (changes : Array InstanceLeafChange) : Array InstanceLeafChange := Id.run do
  if let (some before, some after) := (before, after) then
    if ptrAddrUnsafe before == ptrAddrUnsafe after then return changes
  let empty : DiscrTree.Trie InstanceEntry := .node #[] #[]
  let rec unpack : DiscrTree.Trie InstanceEntry → Array InstanceEntry × Array (DiscrTree.Key × DiscrTree.Trie InstanceEntry)
    | .node vs cs => (vs, cs)
    | .chain k c => (#[], #[(k, c)])
    | .lazy t => unpack t.get
    | .suffix ks i v => if h : i < ks.size then (#[], #[(ks[i], .suffix ks (i + 1) v)]) else (#[v], #[])
  let (oldValues, oldChildren) := unpack (before.getD empty)
  let (values, children) := unpack (after.getD empty)
  let mut changes := changes
  if (!oldValues.isEmpty || !values.isEmpty) && ptrAddrUnsafe oldValues != ptrAddrUnsafe values then
    changes := changes.push (keys.map keyToString, values.filterMap fun entry => do
      return (← entry.globalName?, entry.priority, entry.synthOrder))
  let find (cs : Array (DiscrTree.Key × DiscrTree.Trie InstanceEntry)) (key : DiscrTree.Key) :=
    (cs.binSearch (key, empty) (fun a b => a.1 < b.1)).map Prod.snd
  for (key, child) in children do
    changes := instanceLeafChanges (keys.push key) (find oldChildren key) (some child) changes
  for (key, oldChild) in oldChildren do
    if (find children key).isNone then
      changes := instanceLeafChanges (keys.push key) (some oldChild) none changes
  return changes

private unsafe def changedInstanceView (before after : ScopedEnvExtension.State Instances) : Option InstanceViewChange := do
  let oldRoot := before.state.discrTree.root
  let root := after.state.discrTree.root
  let mut leaves := #[]
  if ptrAddrUnsafe oldRoot != ptrAddrUnsafe root then
    leaves := root.foldl (init := leaves) fun leaves key child =>
      instanceLeafChanges #[key] (oldRoot.find? key) (some child) leaves
    leaves := oldRoot.foldl (init := leaves) fun leaves key child =>
      if root.contains key then leaves else instanceLeafChanges #[key] (some child) none leaves
  let opened := after.activeScopes.toList.filter (!before.activeScopes.contains ·)
  let closed := before.activeScopes.toList.filter (!after.activeScopes.contains ·)
  let erased := after.state.erased.toList.filter (!before.state.erased.contains ·)
  let restored := before.state.erased.toList.filter (!after.state.erased.contains ·)
  if leaves.isEmpty && opened.isEmpty && closed.isEmpty && erased.isEmpty && restored.isEmpty then
    failure
  return ⟨leaves, opened.toArray, closed.toArray, erased.toArray, restored.toArray⟩

/-- Replay the affected discrimination-tree leaves of the caller's instance extension in their actual order. -/
unsafe def instanceViewChange (env₀ env : Environment) : Option InstanceViewChange := do
  let top (env : Environment) := (instanceExtension.ext.getState env).stateStack.head?
  changedInstanceView (← top env₀) (← top env)

/-- The instance changes in each layer of the returned command scope. -/
unsafe def instanceScopeChanges (env₀ env : Environment) : Array (Nat × InstanceViewChange) := Id.run do
  let stack (env : Environment) := (instanceExtension.ext.getState env).stateStack.reverse.toArray
  let before := stack env₀
  let after := stack env
  let mut changes := #[]
  for h : i in [:after.size] do
    let some old := before[i]? <|> after[i-1]? | continue
    if let some change := changedInstanceView old after[i] then
      changes := changes.push (i, change)
  return changes

def scopeOf {α} : ScopedEnvExtension.Entry α → Json × α
  | .global a => (Json.null, a)
  | .scoped ns a => (nameToJson ns, a)

def reducibilityToString : ReducibilityStatus → String
  | .reducible => "reducible"
  | .semireducible => "semireducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible"
  | .instanceReducible => "instanceReducible"

def reducibilityOfString : String → Except String ReducibilityStatus
  | "reducible" => pure .reducible
  | "semireducible" => pure .semireducible
  | "irreducible" => pure .irreducible
  | "implicitReducible" => pure .implicitReducible
  | "instanceReducible" => pure .instanceReducible
  | s => throw s!"a reducibility status {s}"

def record (fields : List (String × Json)) : String :=
  "{" ++ ",".intercalate (fields.map fun (k, v) => s!"{(Json.str k).compress}:{v.compress}") ++ "}"

/-- An extension's entries of the current module in an environment: how many, and the newest `k` of them, oldest
first. -/
structure ModuleEntries (α : Type) where
  size : Nat
  top : Nat → List α
  /-- Whether this holds the `size` entries read from `raw` (another `ModuleEntries`' `raw`) as they are, the same
  objects, and after them only entries of its own: that list is a tail of this one's, or that array this one's prefix,
  element by element. -/
  holds : (raw : NonScalar) → (size : Nat) → Bool
  /-- The list (newest first) or array (oldest first) the entries are read from. -/
  raw : NonScalar

instance {α} : Inhabited (ModuleEntries α) :=
  ⟨{ size := 0, top := fun _ => [], holds := fun _ size => size == 0, raw := default }⟩

/-- The entries `l`, newest first. -/
unsafe def ModuleEntries.ofListUnsafe {α} (l : List α) : ModuleEntries α :=
  let n := l.length
  { size := n, top := fun k => (l.take k).reverse, raw := unsafeCast l
    holds := fun raw size => size ≤ n && ptrEq (l.drop (n - size)) (unsafeCast raw : List α) }

@[implemented_by ModuleEntries.ofListUnsafe]
opaque ModuleEntries.ofList {α} (l : List α) : ModuleEntries α

/-- The entries `es`, oldest first. -/
unsafe def ModuleEntries.ofArrayUnsafe {α} (es : Array α) : ModuleEntries α :=
  { size := es.size, top := fun k => (es.extract (es.size - k) es.size).toList, raw := unsafeCast es
    holds := fun raw _ => @Array.isPrefixOf α ⟨ptrEq⟩ (unsafeCast raw) es }

@[implemented_by ModuleEntries.ofArrayUnsafe]
opaque ModuleEntries.ofArray {α} (es : Array α) : ModuleEntries α

/-- Scoped extension `ext`'s entries of the current module in `env`. -/
def scopedEntries {α β σ} [Inhabited σ] (ext : ScopedEnvExtension α β σ) (env : Environment) :
    ModuleEntries (ScopedEnvExtension.Entry α) :=
  .ofList (ext.ext.getState env).newEntries

/-- The entry of the current module's entries (`scopedEntries`) that scoped extension `ext`'s state adds for its entry
`e` (`ScopedEnvExtension.addEntryFn`): a simproc extension's entry carries the simproc, its module entry does not. -/
def scopedModuleEntry {α β σ} (ext : ScopedEnvExtension α β σ) : ScopedEnvExtension.Entry β → ScopedEnvExtension.Entry α
  | .global b => .global (ext.descr.toOLeanEntry b)
  | .scoped ns b => .scoped ns (ext.descr.toOLeanEntry b)

/-- The simp sets, `norm_cast`'s three simp sets among them. -/
def simpSets : IO (Array (Name × SimpExtension)) := do
  let sets := (← simpExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  return sets ++ #[(`Lean.Meta.NormCast.normCastExt.up, NormCast.normCastExt.up),
    (`Lean.Meta.NormCast.normCastExt.down, NormCast.normCastExt.down),
    (`Lean.Meta.NormCast.normCastExt.squash, NormCast.normCastExt.squash),
    -- `grind`'s normalizer (`@[grind norm]`, `@[grind unfold]`), which is not a simp attribute either.
    (`Lean.Meta.Grind.normExt, Grind.normExt)]

/-- The simproc sets in attribute name order. -/
def simprocSets : IO (Array (Name × Simp.SimprocExtension)) :=
  return (← Simp.simprocExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)

abbrev AttributeAdd := Name → Syntax → AttributeKind → AttrM Unit

/-- The outer option says whether the attribute is registered. When the attribute also names a simp set,
return that set, its handler, and the handler of `simp` for identifying `mkSimpAttr`'s implementation. -/
def attributeHandlers (env : Environment) (n : Name) : IO (Option (Option (SimpExtension × AttributeAdd × AttributeAdd))) := do
  let .ok attr := getAttributeImpl env n | return none
  let some ext := (← simpExtensionMapRef.get)[n]? | return some none
  let .ok simpAttr := getAttributeImpl env `simp | return some none
  return some (some (ext, attr.add, simpAttr.add))

/-- The declaration that registers attribute `n` (its `ref`), when `env`'s imports register it. -/
def attributeRef (env : Environment) (n : Name) : IO (Option Name) :=
  return (getAttributeImpl env n).toOption.map (·.ref)

/-- The declaration that registers attribute `n` when a regular `initialize` does (`elabAttr` records it as a
dependency; `builtin_initialize` attributes are skipped). -/
def regularAttributeRef (env : Environment) (n : Name) : Option Name := do
  let impl ← (getAttributeImpl env n).toOption
  guard (regularInitAttr.getParam? env impl.ref).isSome
  return impl.ref

/-- Validate attribute use in the private environment, independently of the handler's visibility. -/
def attributeUseError (env : Environment) (name : Name) : Option String := Id.run do
  let .ok impl := getAttributeImpl env name
    | return some s!"Unknown attribute `[{name}]`"
  if (regularInitAttr.getParam? env impl.ref).isSome then
    if let some idx := env.getModuleIdxFor? impl.ref then
      if let some mod := env.header.modules[idx]? then
        if !mod.hasData then
          return some s!"Cannot use attribute `[{name}]`: module `{mod.module}` is loaded for IR \
            only (reached as a private `meta` dependency). Add an import of `{mod.module}`."
  return none

/-- The phase at which the registered handler runs, with the ordinary type-checking phase for unknown attributes. -/
def attributeApplicationTime (env : Environment) (n : Name) : IO AttributeApplicationTime :=
  return (getAttributeImpl env n).toOption.map (·.applicationTime) |>.getD .afterTypeChecking

/-- Apply pending scope operations to a scoped extension's stack, preserving 4.36 scope-change and write-log tracking. -/
def scopeOps (env : Environment) (ext : ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)
    (ops : Array (Nat × Name × Nat)) : Environment :=
  ops.foldl (init := env) fun env (op, ns, depth) =>
    match op with
    | 0 => ext.pushScope env
    | 1 => ext.popScope env
    | 2 => ext.activateScoped env ns
    | _ => ext.setDelimitsLocal env depth

/-- Parser-category membership in the environment of a pre-parsed declaration. -/
def parserCategoryContains (env : Environment) (category kind : Name) : Bool :=
  (Parser.getParserCategory? env category).any (·.kinds.contains kind)

/-- The declarations of the `[macro]`, `[command_elab]`, `[term_elab]` or `[tactic]` entries (`table` 0 to 3) for
syntax kind `kind` in `env`, the latest first (`KeyedDeclsAttribute.getEntries`). -/
def keyedDecls (env : Environment) (table : Nat) (kind : Name) : IO (Array Name) := do
  let decls {γ} (attr : KeyedDeclsAttribute γ) :=
    (attr.getEntries env kind).toArray.map (·.declName)
  return match table with
    | 0 => decls macroAttribute
    | 1 => decls Command.commandElabAttribute
    | 2 => decls Term.termElabAttribute
    | _ => decls Tactic.tacticElabAttribute

/-- Run attribute `attrName`'s handler on `decl` with the attribute's syntax `stx` and kind `kind`, as `runCommand` runs a
command and `applyAttributesCore` runs the handler: under `withExporting` unless the attribute is local or `decl` is
private, naming auxiliary declarations with the declaration name generator `auxPrefix`, `auxIdx`, `auxParents`
(`decl`'s, under `withDeclName decl`). -/
def runAttribute (s : FrameSpec) (attrName decl : Name) (stx : Syntax) (kind : AttributeKind) (auxPrefix : Name)
    (auxIdx : Nat) (auxParents : List Nat) : IO (Option (Environment × Nat × Array Elab.InfoTree × Option (List Command.Scope))) :=
  runCommand s (fun _ => do
      let attr ← ofExcept (getAttributeImpl (← getEnv) attrName)
      Command.liftCoreM <| withExporting (isExporting := kind != .local && !isPrivateName decl) do
        setDeclNGen { namePrefix := auxPrefix, idx := auxIdx, parentIdxs := auxParents }
        attr.add decl stx kind)
    stx

/-- `elabAttr`'s erasure of attribute `attrName` from `decl` (`Attribute.erase`), at the identifier `stx`, as a
command. -/
def runEraseAttribute (s : FrameSpec) (attrName decl : Name) (stx : Syntax) :
    IO (Option (Environment × Nat × Array Elab.InfoTree × Option (List Command.Scope))) :=
  runCommand s (fun _ => Command.liftTermElabM <| Attribute.erase decl attrName) stx

/-- `finalizeImport`'s map of the imported constants at the private level (`ConstMap.map₁`): the constants of each of
`moduleData` in turn, merged into an `ImportedConsts`, a constant imported again replaced or kept as `subsumesInfo`
decides. -/
def importedConstantMap (moduleData : Array ModuleData) : ImportedConsts ConstantInfo :=
  let trees := moduleData.mapIdx fun modIdx data =>
    (modIdx, data.constTrie?.getD (ConstTrie.ofArrays data.constNames data.constants))
  let find? := (ImportedConsts.mergeModuleTreesLazy trees).find?
  ImportedConsts.mergeModuleTreesLazy trees fun entries =>
    match entries[0]? with
    | none => none
    | some (c₀, i₀) =>
      let winner := entries[1:].foldl (init := c₀) fun w (c, _) =>
        if Lean.subsumesInfo find? c w then c else w
      some (winner, i₀)

/-- `mkModuleData`'s order of a module's constants `names` (in the order the module added them): at the private level,
`foldStage2` of the kernel environment's constants (the `PersistentHashMap` stage the module added them to); at an
exported one, sorted by `Name.quickCmp`. -/
def moduleDataOrder (names : Array Name) («private» : Bool) : Array Name :=
  if «private» then
    let m : PersistentHashMap Name Unit := names.foldl (init := {}) fun m n => m.insert n ()
    m.foldl (fun ns n _ => ns.push n) #[]
  else
    names.qsort (lt := fun n₁ n₂ => n₁.quickCmp n₂ == .lt)

/-- `finalizeImport`'s `importedExtraConsts`: the auxiliary declarations each imported module's IR has
(`extraConstNames`, `extra` at the module's position), merged into an `ImportedConsts Unit`. -/
def importedExtraConsts (extra : Array (Array Name)) : ImportedConsts Unit :=
  ImportedConsts.mergeModuleTreesLazy <|
    extra.mapIdx fun modIdx names => (modIdx, ConstTrie.ofNames names)

/-- The empty collection of constants of `Environment.asyncConstsMap` at one level. -/
private def emptyAsyncConsts : AsyncConsts := default

/-- `aconsts`, a collection of constants of `Environment.asyncConstsMap` at one level, with the current module's constants
`entries` it lacks, in their order: each with the constants added on the elaboration branch of its own it has (a theorem
`elabAsync` elaborates), in the branch's order and itself among them, or with none. -/
private def addAsyncConsts (aconsts : AsyncConsts) (entries : Array (ConstantInfo × Array ConstantInfo)) : AsyncConsts :=
  entries.foldl (init := aconsts) fun aconsts (info, branch) =>
    if (aconsts.find? info.name).isSome then aconsts
    else aconsts.add <| asyncConst info <| branch.foldl (init := default) fun nested c =>
      if (nested.find? c.name).isSome then nested else nested.add (asyncConst c default)
where
  asyncConst (info : ConstantInfo) (nested : AsyncConsts) : AsyncConst :=
    { constInfo := .ofConstantInfo info, exts? := none, aconstsImpl := .pure <| .mk nested }

/-- The entries of the current module that extension `ext` exports (its `exportEntriesFn` on `env`'s state). -/
unsafe def moduleEntriesUnsafe (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
    Array EnvExtensionEntry :=
  (ext.exportEntriesFn env (ext.getState env)).private

@[implemented_by moduleEntriesUnsafe]
opaque moduleEntries (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
  Array EnvExtensionEntry

/-- Compare the complete typed declarations after allocating their bound variables in a fresh
local context. Each declaration starts with the same name generator. -/
def sameLCNFDecl (lhs rhs : Compiler.LCNF.Decl pu) : CoreM Bool := do
  return (← Compiler.LCNF.normalizeFVarIds lhs) == (← Compiler.LCNF.normalizeFVarIds rhs)

/-- The persisted LCNF phase extensions store either pure declarations or impure signatures.
A signature is the header of a declaration, so the same normalization covers its parameters. -/
unsafe def sameLCNFEntries (env : Environment) (ext : Name)
    (lhs rhs : Array EnvExtensionEntry) : IO Bool := do
  let asDecl (entry : EnvExtensionEntry) : Compiler.LCNF.Decl .impure :=
    { toSignature := unsafeCast entry, value := .extern { entries := [] }, inlineAttr? := none }
  let compare : CoreM Bool := do
    if lhs.size != rhs.size then return false
    for l in lhs, r in rhs do
      let same ← if ext == Compiler.LCNF.impureSigExt.name then
          sameLCNFDecl (asDecl l) (asDecl r)
        else
          sameLCNFDecl (pu := .pure) (unsafeCast l) (unsafeCast r)
      unless same do return false
    return true
  return (← compare.toIO { fileName := "", fileMap := default } { env }).1

/-- The entries extension `ext` exports at each olean level. -/
unsafe def exportEntriesUnsafe (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
    OLeanEntries (Array EnvExtensionEntry) :=
  let mode := match ext.toEnvExtension.asyncMode with
    | .async _ => .sync
    | m => m
  ext.exportEntriesFn env (ext.getState (asyncMode := mode) env)

/-- The state of Lean's `exportedAxiomsExt` (`Lean.Util.CollectAxioms`, private there): each imported module's entries,
sorted by `Name.quickLt`. -/
structure ExportedAxiomsState where
  importedModuleEntries : Array (Array (Name × Array Name)) := #[]

/-- The axioms an imported declaration `c` depends on, from the entries its module exported to `exportedAxiomsExt`
(`ext`), as `ExportedAxiomsState.find?` reads them. -/
unsafe def importedAxiomsUnsafe (env : Environment)
    (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) (c : Name) : Option (Array Name) :=
  let s : ExportedAxiomsState := unsafeCast (ext.getState env)
  match env.getModuleIdxFor? c with
  | some modIdx =>
    if h : modIdx.toNat < s.importedModuleEntries.size then
      (s.importedModuleEntries[modIdx].binSearch (c, #[]) (fun a b => Name.quickLt a.1 b.1)).map (·.2)
    else none
  | none => none

/-- A module's `exportedAxiomsExt` entries from its declarations' axioms, ordered as its `exportEntriesFnEx` orders
them: each declaration's axioms by `Name.lt`, the declarations by `Name.quickLt`. -/
def exportedAxiomsEntries (es : Array (Name × Array Name)) : Array (Name × Array Name) :=
  (es.map fun (n, axs) => (n, axs.qsort Name.lt)).qsort fun a b => Name.quickLt a.1 b.1

/-- The current module's entries of the persistent extension named `n` in `env₀` and `env`. -/
def persistentEntries (env₀ env : Environment) (n : Name) :
    IO (ModuleEntries EnvExtensionEntry × ModuleEntries EnvExtensionEntry) := do
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == n) | return (.ofArray #[], .ofArray #[])
  return (.ofArray (moduleEntries env₀ ext), .ofArray (moduleEntries env ext))

/-- The name of `grind`'s private `symbolPrioExt` (in `Lean.Meta.Tactic.Grind.EMatchTheorem`). -/
def grindSymbolPrioExtName : Name :=
  Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
    (Name.mkStr .anonymous "_private") "Lean") "Meta") "Tactic") "Grind") "EMatchTheorem") 0) "Lean") "Meta") "Grind") "symbolPrioExt"

unsafe def grindSymbolPrioUnsafe (e : EnvExtensionEntry) : Json × Name × Nat :=
  let e : ScopedEnvExtension.Entry Grind.SymbolPriorityEntry := unsafeCast e
  let (scope, e) := scopeOf e
  (scope, e.declName, e.prio)

/-- An entry of `grind`'s `symbolPrioExt` (`@[grind symbol]`): its scope, declaration and priority. -/
@[implemented_by grindSymbolPrioUnsafe]
opaque grindSymbolPrio (e : EnvExtensionEntry) : Json × Name × Nat

def binderInfoToString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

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

/-- The record of an entry of the extension of `grind` attribute `attr`, as `TermElab.emitGrindEntries` writes it. -/
def grindRecord (attr : Name) (scope : Json) : Grind.Entry → String
  | .cases n eager => record [("grind", nameToJson attr), ("cases", nameToJson n), ("eager", toJson eager), ("scope", scope)]
  | .ext n => record [("grind", nameToJson attr), ("ext", nameToJson n), ("scope", scope)]
  | .funCC n => record [("grind", nameToJson attr), ("funCC", nameToJson n), ("scope", scope)]
  | .inj t => record [("grind", nameToJson attr), ("inj", originDecl t.origin), ("proof", proofConst t.proof),
      ("symbols", Json.arr (t.symbols.toArray.map headJson)), ("levelParams", Json.arr (t.levelParams.map nameToJson)),
      ("scope", scope)]
  | .ematch t => record [("grind", nameToJson attr), ("ematch", originDecl t.origin), ("proof", proofConst t.proof), ("kind", t.kind.toAttributeCore),
      ("minIndexable", toJson t.minIndexable), ("numParams", t.numParams),
      ("patterns", Json.arr (t.patterns.toArray.map exprJson)), ("symbols", Json.arr (t.symbols.toArray.map headJson)),
      ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("cnstrs", Json.arr (t.cnstrs.toArray.map cnstrJson)),
      ("scope", scope)]

/-- The `grind` attributes' extensions (`grind`, `lia`, and those registered with `register_grind_attr`), in
attribute name order. -/
def grindExtensions : IO (Array (Name × Grind.Extension)) :=
  return (← Grind.extensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)

/-- Imported grind rules follow the declaration visibility of the replay environment. -/
private def visibleGrindState (env : Environment) (s : Grind.ExtensionState) : Grind.ExtensionState := Id.run do
  let mut result := s
  for (name, _) in s.casesTypes.casesMap.toList do
    unless env.contains name do
      result := { result with casesTypes.casesMap := result.casesTypes.casesMap.erase name }
  for name in s.extThms.toList do
    unless env.contains name do result := { result with extThms := result.extThms.erase name }
  for name in s.funCC.toList do
    unless env.contains name do result := { result with funCC := result.funCC.erase name }
  for origin in s.ematch.getOrigins do
    if let .decl name := origin then
      unless env.contains name do result := { result with ematch := result.ematch.erase origin }
  for origin in s.inj.getOrigins do
    if let .decl name := origin then
      unless env.contains name do result := { result with inj := result.inj.erase origin }
  return result

private def visibleGrindEntry (env : Environment) : Grind.Entry → Bool
  | .cases name _ | .ext name | .funCC name => env.contains name
  | .ematch thm => match thm.origin with | .decl name => env.contains name | _ => true
  | .inj thm => match thm.origin with | .decl name => env.contains name | _ => true

/-- A fresh declaration view, leaving cached imports intact. Pending scoped rules cannot reintroduce a hidden rule. -/
unsafe def grindVisibleState (env : Environment) (name : Name) (value : EnvExtensionState) :
    IO (Bool × EnvExtensionState) := do
  unless (← grindExtensions).any (fun (_, ext) => ext.ext.name == name) do
    return (false, value)
  -- Rules may name private declarations available through `import all`, including in public proofs.
  let env := env.setExporting false
  let state : ScopedEnvExtension.StateStack Grind.Entry Grind.Entry Grind.ExtensionState := unsafeCast value
  let stateStack := state.stateStack.map fun s => { s with state := visibleGrindState env s.state }
  let mut scopedEntries := state.scopedEntries
  for (ns, entries) in state.scopedEntries.map.toList do
    if entries.any (fun entry => !visibleGrindEntry env entry) then
      let entries := entries.foldl (init := ({} : PArray Grind.Entry)) fun es entry =>
        if visibleGrindEntry env entry then es.push entry else es
      scopedEntries := { map := scopedEntries.map.insert ns entries }
  let newEntries := state.newEntries.filter fun entry =>
    match entry with | .global e | .scoped _ e => visibleGrindEntry env e
  return (true, unsafeCast { state with stateStack, scopedEntries, newEntries })

/-- The argument kinds of a generated congruence theorem. -/
def congrKindToString : CongrArgKind → String
  | .fixed => "fixed"
  | .fixedNoParam => "fixedNoParam"
  | .eq => "eq"
  | .cast => "cast"
  | .heq => "heq"
  | .subsingletonInst => "subsingletonInst"

def congrKindOfString : String → Except String CongrArgKind
  | "fixed" => pure .fixed
  | "fixedNoParam" => pure .fixedNoParam
  | "eq" => pure .eq
  | "cast" => pure .cast
  | "heq" => pure .heq
  | "subsingletonInst" => pure .subsingletonInst
  | s => throw s!"a congruence argument kind {s}"

def congrKindsRecord (n : Name) (kinds : Array CongrArgKind) : String :=
  record [("congrKinds", nameToJson n), ("kinds", toJson (kinds.map congrKindToString))]

def funIndParamToString : FunIndParamKind → String
  | .dropped => "dropped"
  | .param => "param"
  | .target => "target"

def funIndParamOfString : String → Except String FunIndParamKind
  | "dropped" => pure .dropped
  | "param" => pure .param
  | "target" => pure .target
  | s => throw s!"a functional induction parameter kind {s}"

def funIndInfoRecord (v : FunIndInfo) : String :=
  record [("funIndInfo", nameToJson v.funIndName), ("funName", nameToJson v.funName),
    ("levelMask", toJson v.levelMask), ("params", toJson (v.params.map funIndParamToString))]

/-- The name of Lean's private `structureExt` (in `Lean.Structure`). -/
def structureExtName : Name :=
  Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr .anonymous "_private") "Lean") "Structure") 0)
    "Lean") "structureExt"

/-- The private extensions that mark sparse `casesOn`s and hold their shape. -/
def sparseCasesOnExtName : Name := Name.mkNum `_private.Lean.AuxRecursor 0 ++ `Lean.sparseCasesOnExt

def metaExtName : Name := Name.mkNum `_private.Lean.Compiler.MetaAttr 0 ++ `Lean.metaExt

def sparseCasesOnInfoExtName : Name :=
  Name.mkNum `_private.Lean.Meta.Constructions.SparseCasesOn 0 ++ `Lean.Meta.sparseCasesOnInfoExt

def specCacheExtName : Name :=
  Name.mkNum `_private.Lean.Compiler.LCNF.Specialize 0 ++ `Lean.Compiler.LCNF.Specialize.specCacheExt

/-- The name of Lean's private `methodSpecsAttr` (in `Lean.Meta.MethodSpecs`). -/
def methodSpecsExtName : Name := Name.mkNum `_private.Lean.Meta.MethodSpecs 0 ++ `Lean.methodSpecsAttr

/-- The extensions whose module states take the current module's records (`env::catch_up`) and whose entries the
module exports from them. -/
def decodedExtensions : IO (Array Name) := do
  return (← simpSets).map (·.2.ext.name) ++ (← grindExtensions).map (·.2.ext.name) ++
    (← Simp.simprocExtensionMapRef.get).toArray.map (·.2.ext.name) ++
    #[grindSymbolPrioExtName, congrKindsExt.name, funIndInfoExt.name, methodSpecsExtName, reducibilityCoreExt.name,
      reducibilityExtraExt.ext.name, Ext.extExtension.ext.name, structureExtName, projectionFnInfoExt.name, auxParentProjInfoExt.name,
      Meta.Match.Extension.extension.name, auxRecExt.name, noConfusionExt.name, sparseCasesOnExtName,
      sparseCasesOnInfoExtName, metaExtName, noncomputableExt.name, Meta.matcherLikeExt.name, Meta.completionBlackListExt.name,
      classExtension.name,
      defeqAttr.ext.name, backwardDefeqAttr.ext.name, coeExt.ext.name, instanceExtension.ext.name, protectedExt.name,
      namespacesExt.name, Elab.Term.elabAsElim.ext.name, matchPatternAttr.ext.name, customEliminatorExt.ext.name,
      unificationHintExtension.ext.name, Elab.Term.elabWithoutExpectedTypeAttr.ext.name,
      Rfl.reflExt.ext.name, Monotonicity.monotoneExt.ext.name, congrExtension.ext.name, defaultInstanceExtension.name,
      aliasExtension.name, Meta.recExt.name, Structural.eqnInfoExt.name, WF.eqnInfoExt.name,
      PartialFixpoint.eqnInfoExt.name, declRangeExt.name, extraModUses.name, indirectModUseExt.name, Meta.coeDeclAttr.ext.name]

/-! Records into entries: the extension entries a record of the build's own modules holds, for the meta layer's states
of those extensions (`env::catch_up`) and for what the module exports. Lean code's entries come with their records
(`newRecords`); the native elaborator's are made by the constructors below, from the record's typed fields. -/

/-- An entry of the persistent extension named `ext`, as the extension's state adds it (a simproc extension's entry
carries the simproc, `toSimprocEntry`). -/
structure RecordEntry where
  ext : Name
  entry : EnvExtensionEntry

unsafe def recordEntry {α} (ext : Name) (e : α) : RecordEntry := ⟨ext, unsafeCast e⟩

/-- A scoped extension's entry: global when `scope` is anonymous, else scoped to namespace `scope`. -/
def scopedEntry {α} (scope : Name) (a : α) : ScopedEnvExtension.Entry α :=
  if scope.isAnonymous then .global a else .scoped scope a

/-- The proof a record names: the constant at its universe parameters. -/
def recordProof (env : Environment) (p : Name) : IO Expr := do
  let some c := env.find? p | throw <| IO.userError s!"a record's proof {p} is not in the environment"
  return mkConst p (c.levelParams.map Level.param)

/-- A discrimination tree key: `.const n a` (0), `.star` (1), `.other` (2), `.arrow` (3), `.proj n a b` (4), a natural
literal `a` (5) or a string literal `s` (6). -/
def mkKey (kind : Nat) (n : Name) (a b : Nat) (s : String) : DiscrTree.Key :=
  match kind with
  | 0 => .const n a
  | 1 => .star
  | 2 => .other
  | 3 => .arrow
  | 4 => .proj n a b
  | 5 => .lit (.natVal a)
  | _ => .lit (.strVal s)

def binderInfoOfString : String → Except String BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | s => throw s!"a binder info {s}"

def simpSetExt (set : Name) : IO SimpExtension := do
  let some (_, e) := (← simpSets).find? (·.1 == set) | throw <| IO.userError s!"no simp set {set}"
  return e

/-- A simp theorem of simp set `set`. -/
unsafe def simpThmEntries (env : Environment) (set thm proof : Name) (levelParams : Array Name)
    (keys : Array DiscrTree.Key) (priority : Nat) (post perm inv rfl backwardRfl : Bool) (scope : Name) :
    IO (Array RecordEntry) := do
  let proof ← recordProof env proof
  let e : SimpEntry := .thm {
    keys, levelParams, proof, priority, post, perm
    origin := .decl thm post inv
    rfl, backwardRfl }
  return #[recordEntry (← simpSetExt set).ext.name (scopedEntry scope e)]

/-- A declaration simp set `set` unfolds, with its equation theorems `thms` when `withThms`. -/
unsafe def simpUnfoldEntries (set decl : Name) (withThms : Bool) (thms : Array Name) (scope : Name) :
    IO (Array RecordEntry) := do
  let e : SimpEntry := if withThms then .toUnfoldThms decl thms else .toUnfold decl
  return #[recordEntry (← simpSetExt set).ext.name (scopedEntry scope e)]

/-- Install a prepared simp entry in the current local scope. -/
unsafe def addLocalSimpEntry (env : Environment) (set : Name) (entries : Array RecordEntry) : IO (Environment × Nat) := do
  let ext ← simpSetExt set
  let #[r] := entries | throw <| IO.userError "expected one simp entry"
  let .global e := (unsafeCast r.entry : ScopedEnvExtension.Entry SimpEntry)
    | throw <| IO.userError "unexpected namespace on a local simp entry"
  return (ext.addLocalEntry env e, ext.ext.toEnvExtension.idx)

/-- The simp attribute's `erase` of declaration `decl` from simp set `set` in the current scope (`SimpTheorems.erase`
under `ext.modifyState`), without the warning for a declaration that is no simp theorem, which the native erasure
gives. -/
unsafe def eraseLocalSimp (env : Environment) (set decl : Name) : IO (Environment × Nat) := do
  let ext ← simpSetExt set
  let d := ext.getState env
  let thmId : Origin := .decl decl
  let d :=
    if d.isLemma thmId || d.isDeclToUnfold decl || d.toUnfoldThms.contains decl then d.eraseCore thmId
    else match thmId.converse with
      | some thmId' => if d.isLemma thmId' then d.eraseCore thmId' else d
      | none => d
  return (ext.modifyState env fun _ => d, ext.ext.toEnvExtension.idx)

/-- A `grind` attribute `attr`'s entry: `cases decl eager` (0), `ext decl` (1), `funCC decl` (2), or the injectivity
theorem `decl` (3) proved by `proof` about the functions `symbols`. -/
unsafe def grindEntries (env : Environment) (attr : Name) (kind : Nat) (decl : Name) (eager : Bool) (proof : Name)
    (symbols levelParams : Array Name) (scope : Name) : IO (Array RecordEntry) := do
  let some (_, ext) := (← grindExtensions).find? (·.1 == attr) | throw <| IO.userError s!"no grind attribute {attr}"
  let e : Grind.Entry ← match kind with
    | 0 => pure (.cases decl eager)
    | 1 => pure (.ext decl)
    | 2 => pure (.funCC decl)
    | _ => do
      let proof ← recordProof env proof
      pure (.inj {
        levelParams, proof
        symbols := symbols.toList.map .const
        origin := .decl decl })
  return #[recordEntry ext.ext.name (scopedEntry scope e)]

unsafe def grindSymbolPrioEntries (decl : Name) (prio : Nat) (scope : Name) : IO (Array RecordEntry) :=
  let e : Grind.SymbolPriorityEntry := { declName := decl, prio }
  return #[recordEntry grindSymbolPrioExtName (scopedEntry scope e)]

unsafe def extEntries (decl : Name) (keys : Array DiscrTree.Key) (priority : Nat) (scope : Name) :
    IO (Array RecordEntry) :=
  let thm : Ext.ExtTheorem := { declName := decl, keys, priority }
  return #[recordEntry Ext.extExtension.ext.name (scopedEntry scope thm)]

/-- Install a prepared ext theorem entry in the current local scope, as `extExtension.add` adds a `local` one. -/
unsafe def addLocalExtEntry (env : Environment) (entries : Array RecordEntry) : IO (Environment × Nat) := do
  let #[r] := entries | throw <| IO.userError "expected one ext entry"
  let .global e := (unsafeCast r.entry : ScopedEnvExtension.Entry Ext.ExtTheorem)
    | throw <| IO.userError "unexpected namespace on a local ext entry"
  return (Ext.extExtension.addLocalEntry env e, Ext.extExtension.ext.toEnvExtension.idx)

/-- Reflexivity lemma `n` (`@[refl]`) with discrimination keys `keys`, global when `scope` is anonymous. -/
unsafe def reflEntries (n : Name) (keys : Array DiscrTree.Key) (scope : Name) : IO (Array RecordEntry) :=
  return #[recordEntry Rfl.reflExt.ext.name (scopedEntry scope (n, keys))]

/-- Monotonicity lemma `n` for `partial_fixpoint` (`@[partial_fixpoint_monotone]`) with discrimination keys `keys`,
global when `scope` is anonymous. -/
unsafe def monotoneEntries (n : Name) (keys : Array DiscrTree.Key) (scope : Name) : IO (Array RecordEntry) :=
  return #[recordEntry Monotonicity.monotoneExt.ext.name (scopedEntry scope (n, keys))]

/-- Simp congruence theorem `n` (`@[congr]`) for function `f`, its hypotheses at positions `hyps`. -/
unsafe def congrEntries (n f : Name) (hyps : Array Nat) (priority : Nat) (scope : Name) : IO (Array RecordEntry) :=
  let e : SimpCongrTheorem := { theoremName := n, funName := f, hypothesesPos := hyps, priority }
  return #[recordEntry congrExtension.ext.name (scopedEntry scope e)]

/-- Default instance `n` of class `cls` (`@[default_instance]`). -/
unsafe def defaultInstanceEntries (n cls : Name) (priority : Nat) : IO (Array RecordEntry) :=
  let e : DefaultInstanceEntry := { className := cls, instanceName := n, priority }
  return #[recordEntry defaultInstanceExtension.name e]

/-- The source ranges of declaration `n` (`addDeclarationRanges`): the declaration's and its name's, each as line,
column and UTF-16 column of its start and its end. -/
unsafe def declRangeEntries (n : Name) (range selection : Array Nat) : IO (Array RecordEntry) := do
  let mk (a : Array Nat) : DeclarationRange :=
    { pos := ⟨a[0]!, a[1]!⟩, charUtf16 := a[2]!, endPos := ⟨a[3]!, a[4]!⟩, endCharUtf16 := a[5]! }
  let r : DeclarationRanges := { range := mk range, selectionRange := mk selection }
  return #[recordEntry declRangeExt.name (n, r)]

/-- The alias `a` of `t` (`export`). -/
unsafe def aliasEntries (a t : Name) : IO (Array RecordEntry) :=
  return #[recordEntry aliasExtension.name ((a, t) : AliasEntry)]

/-- The additional import dependency on `module` (`extraModUses`). -/
unsafe def extraModUseEntries (module : Name) (isExported isMeta : Bool) : IO (Array RecordEntry) :=
  return #[recordEntry extraModUses.name ({ module, isExported, isMeta } : ExtraModUse)]

/-- The extension whose live state supplies the module's extra dependencies. -/
def extraModUsesName : Name := extraModUses.name

def hasExtraModUse (env : Environment) (module : Name) (isExported isMeta : Bool) : Bool :=
  (extraModUses.getState (asyncMode := .local) env).contains { module, isExported, isMeta }

def extraModUsesIn (env : Environment) : List ExtraModUse :=
  extraModUses.getEntries (asyncMode := .local) env

def extraModUsesInSync (env : Environment) : List ExtraModUse :=
  extraModUses.getEntries (asyncMode := .sync) env

/-- Attribute `kind` the module gave `declName`, a declaration of another module (`indirectModUseExt`). -/
unsafe def indirectModUseEntries (declName : Name) (kind : String) : IO (Array RecordEntry) :=
  return #[recordEntry indirectModUseExt.name ({ kind, declName } : IndirectModUse)]

/-- The `extraModUses` entries `recordExtraModUseFromDecl declName isMeta` makes in `env` under `isExporting`, as module
name, exported and meta flags: none for a declaration of the current module. -/
def extraModUsesOfDecl (env : Environment) (declName : Name) (isMeta isExporting : Bool) : Array (Name × Bool × Bool) := Id.run do
  let env := env.setExporting isExporting
  let some mod := env.getModuleIdxFor? declName |>.bind (env.header.modules[·]?) | return #[]
  let isMeta := isMeta && !isMarkedMeta env declName
  let mut out := #[(mod.module, isExporting, isMeta)]
  for modIdx in (indirectModUseExt.getState (asyncMode := .local) env)[declName]?.getD #[] do
    out := out.push (env.header.modules[modIdx]!.module, isExporting, false)
  return out

/-- The structural predefinition, recursion argument and fixed parameters used by smart unfolding and equations. -/
unsafe def structuralEqnEntries (n : Name) (levelParams : Array Name) (type value : Expr) (recArgPos : Nat)
    (declNames : Array Name) (numFixed : Nat) (perms : Array FixedParamPerm) (revDeps : Array (Array (Array Nat))) :
    IO (Array RecordEntry) := do
  let info : Structural.EqnInfo := {
    declName := n
    levelParams := levelParams.toList
    type, value, recArgPos, declNames
    fixedParamPerms := { numFixed, perms, revDeps }
  }
  return #[recordEntry Structural.eqnInfoExt.name (n, info)]

/-- The well-founded recursion definition (`registerEqnsInfo`'s cleaned predefinition), its clique, non-recursive
definition, argument packer and fixed parameters, used by equations and functional induction. -/
unsafe def wfEqnEntries (n : Name) (levelParams : Array Name) (type value : Expr) (declNames : Array Name)
    (declNameNonRec : Name) (varNamess : Array (Array Name)) (numFixed : Nat) (perms : Array FixedParamPerm)
    (revDeps : Array (Array (Array Nat))) : IO (Array RecordEntry) := do
  let info : WF.EqnInfo := {
    declName := n
    levelParams := levelParams.toList
    type, value, declNames, declNameNonRec
    argsPacker := { varNamess }
    fixedParamPerms := { numFixed, perms, revDeps }
  }
  return #[recordEntry WF.eqnInfoExt.name (n, info)]

/-- The `partial_fixpoint`, `inductive_fixpoint` or `coinductive_fixpoint` definition (`registerEqnsInfo`'s cleaned
predefinition), its clique, packed non-recursive definition, fixed parameters and the clique's fixpoint kinds (0
partial, 1 coinductive, 2 inductive), used by its equations and (co)induction principles. -/
unsafe def partialFixpointEntries (n : Name) (levelParams : Array Name) (type value : Expr) (declNames : Array Name)
    (declNameNonRec : Name) (kinds : Array Nat) (numFixed : Nat) (perms : Array FixedParamPerm)
    (revDeps : Array (Array (Array Nat))) (fixEq? : Option Name) : IO (Array RecordEntry) := do
  let kind : Nat → PartialFixpointType
    | 0 => .partialFixpoint
    | 1 => .coinductiveFixpoint
    | _ => .inductiveFixpoint
  let info : PartialFixpoint.EqnInfo := {
    declName := n
    levelParams := levelParams.toList
    type, value, declNames, declNameNonRec
    fixedParamPerms := { numFixed, perms, revDeps }
    fixpointType := kinds.map kind
    fixEq?
  }
  return #[recordEntry PartialFixpoint.eqnInfoExt.name (n, info)]

/-- Custom eliminator `n` for `typeNames`, of `induction` or of `cases`, global when `scope` is anonymous. -/
unsafe def customEliminatorEntries (n : Name) (induction : Bool) (typeNames : Array Name) (scope : Name) :
    IO (Array RecordEntry) :=
  let e : CustomEliminator := { induction, typeNames, elimName := n }
  return #[recordEntry customEliminatorExt.ext.name (scopedEntry scope e)]

/-- Unification hint `n` with discrimination keys `keys`, global when `scope` is anonymous. -/
unsafe def unificationHintEntries (n : Name) (keys : Array DiscrTree.Key) (scope : Name) : IO (Array RecordEntry) :=
  let e : UnificationHintEntry := { keys, val := n }
  return #[recordEntry unificationHintExtension.ext.name (scopedEntry scope e)]

/-- Instance `n` as `addInstance` adds it: the constant at its universe parameters, global when `scope` is anonymous,
else scoped to it. None for a declaration `env` lacks. -/
unsafe def instanceEntries (env : Environment) (n : Name) (keys : Array DiscrTree.Key) (priority : Nat)
    (synthOrder : Array Nat) (scope : Name) : IO (Array RecordEntry) := do
  let some c := env.find? n | return #[]
  let attrKind := if scope.isAnonymous then AttributeKind.global else .scoped
  let val := mkConst n (c.levelParams.map Level.param)
  let e : InstanceEntry := { keys, val, priority, globalName? := some n, attrKind, synthOrder }
  return #[recordEntry instanceExtension.ext.name (scopedEntry scope e)]

/-- Install a prepared instance entry in the current local scope, as `addInstance` adds a `local` instance. -/
unsafe def addLocalInstanceEntry (env : Environment) (entries : Array RecordEntry) : IO (Environment × Nat) := do
  let #[r] := entries | throw <| IO.userError "expected one instance entry"
  let .global e := (unsafeCast r.entry : ScopedEnvExtension.Entry InstanceEntry)
    | throw <| IO.userError "unexpected namespace on a local instance entry"
  return (instanceExtension.addLocalEntry env { e with attrKind := .local }, instanceExtension.ext.toEnvExtension.idx)

/-- `n`'s reducibility `status`: in the core extension for a global status of a declaration of the module, else in the
scoped one. An instance header can set its status before its declaration is in the environment. -/
unsafe def reducibilityEntries (env : Environment) (n : Name) (status : String) (scope : Name) :
    IO (Array RecordEntry) := do
  let status ← IO.ofExcept (reducibilityOfString status)
  if scope.isAnonymous && (env.getModuleIdxFor? n).isNone then
    return #[recordEntry reducibilityCoreExt.name (n, status)]
  return #[recordEntry reducibilityExtraExt.ext.name (scopedEntry scope (n, status))]

/-- Install a prepared reducibility status in the current local scope. -/
unsafe def addLocalReducibilityEntry (env : Environment) (entries : Array RecordEntry) : IO (Environment × Nat) := do
  let #[r] := entries | throw <| IO.userError "expected one reducibility entry"
  let entry : Name × ReducibilityStatus ←
    if r.ext == reducibilityCoreExt.name then
      pure (unsafeCast r.entry)
    else do
      let .global e := (unsafeCast r.entry : ScopedEnvExtension.Entry (Name × ReducibilityStatus))
        | throw <| IO.userError "unexpected namespace on a local reducibility entry"
      pure e
  return (reducibilityExtraExt.addLocalEntry env entry, reducibilityExtraExt.ext.toEnvExtension.idx)

/-- Declaration `n` in a tag extension, in the order of the native bridge's `TAGS`. -/
unsafe def tagEntries (kind : Nat) (n : Name) : IO (Array RecordEntry) :=
  let ext := match kind with
    | 0 => metaExtName
    | 1 => noncomputableExt.name
    | 2 => auxRecExt.name
    | 3 => sparseCasesOnExtName
    | 4 => Meta.matcherLikeExt.name
    | 5 => defeqAttr.ext.name
    | 6 => backwardDefeqAttr.ext.name
    | 7 => protectedExt.name
    | 8 => namespacesExt.name
    | 9 => Elab.Term.elabAsElim.ext.name
    | 10 => matchPatternAttr.ext.name
    | 11 => Elab.Term.elabWithoutExpectedTypeAttr.ext.name
    | 13 => Meta.coeDeclAttr.ext.name
    | 14 => Meta.completionBlackListExt.name
    | _ => Meta.recExt.name
  return #[recordEntry ext n]

/-- A coercion's type as a record names it. -/
def coeFnTypeString : CoeFnType → String
  | .coe => "coe"
  | .coeFun => "coeFun"
  | .coeSort => "coeSort"

def coeFnTypeOfString : String → Except String CoeFnType
  | "coe" => pure .coe
  | "coeFun" => pure .coeFun
  | "coeSort" => pure .coeSort
  | s => throw s!"a coercion type {s}"

/-- The coercion `n` (`coeExt`): `numArgs` arguments, the `coercee`th coerced. -/
unsafe def coeEntries (n : Name) (numArgs coercee : Nat) (type : String) (scope : Name) : IO (Array RecordEntry) := do
  let type ← IO.ofExcept (coeFnTypeOfString type)
  let info : CoeFnInfo := { numArgs, coercee, type }
  return #[recordEntry coeExt.ext.name (scopedEntry scope (n, info))]

/-- `n`'s `noConfusion` shape: per constructor with `fields` when `perCtor`, else regular with `lhs` and `rhs`. -/
unsafe def noConfusionEntries (n : Name) (arity : Nat) (perCtor : Bool) (fields lhs rhs : Nat) :
    IO (Array RecordEntry) :=
  let info : NoConfusionInfo := if perCtor then .perCtor arity fields else .regular arity lhs rhs
  return #[recordEntry noConfusionExt.name (n, info)]

/-- The sparse `casesOn` `n`: marked, with its shape. -/
unsafe def sparseCasesOnEntries (n indName : Name) (majorPos arity : Nat) (ctors : Array Name) :
    IO (Array RecordEntry) :=
  let info : Meta.SparseCasesOnInfo := { indName, majorPos, arity, insterestingCtors := ctors }
  return #[recordEntry sparseCasesOnExtName n, recordEntry sparseCasesOnInfoExtName (n, info)]

/-- A generated congruence theorem's argument kinds. None for a theorem `env` lacks, one another branch realized (an
earlier declaration's asynchronous proof) included, as `mkMapDeclarationExtension`'s export keeps it. -/
unsafe def congrKindsEntries (env : Environment) (n : Name) (kinds : Array String) : IO (Array RecordEntry) := do
  unless env.contains (skipRealize := false) n do return #[]
  let kinds ← IO.ofExcept (kinds.mapM congrKindOfString)
  return #[recordEntry congrKindsExt.name (n, kinds)]

/-- `congrKindsExt.insert` of a congruence theorem the native elaborator realized for Lean code, as the reserved-name
action's `modifyEnv` does. -/
def publishCongrKinds (env : Environment) (n : Name) (kinds : Array String) : IO Environment := do
  return congrKindsExt.insert env n (← IO.ofExcept (kinds.mapM congrKindOfString))

/-- A functional induction principle's correspondence with its function. None for a principle `env` lacks, one
another branch realized included, as `mkMapDeclarationExtension`'s export keeps it. -/
unsafe def funIndInfoEntries (env : Environment) (n funName : Name) (levelMask : Array Bool) (params : Array String) :
    IO (Array RecordEntry) := do
  unless env.contains (skipRealize := false) n do return #[]
  let info : FunIndInfo := ⟨funName, n, levelMask, ← IO.ofExcept (params.mapM funIndParamOfString)⟩
  return #[recordEntry funIndInfoExt.name (n, info)]

/-- `@[method_specs]` attribute data for an instance (`Lean.Meta.MethodSpecs`). -/
unsafe def methodSpecsEntries (n cls : Name) (privateSpecs : Bool) : IO (Array RecordEntry) :=
  return #[recordEntry methodSpecsExtName (n, ({ clsName := cls, privateSpecs } : MethodSpecsAttrData))]

/-- The registered fields and direct parents of a structure, in constructor and extends order. -/
unsafe def structureEntries (n : Name) (fieldNames names projFns subobjects : Array Name)
    (binderInfos : Array String) (parentNames : Array Name) (parentSubobjects : Array Bool)
    (parentProjFns : Array Name) : IO (Array RecordEntry) := do
  let opt (a : Name) : Option Name := if a.isAnonymous then none else some a
  let mut fields := #[]
  for i in [0:names.size] do
    let binderInfo ← IO.ofExcept (binderInfoOfString binderInfos[i]!)
    fields := fields.push ({
      fieldName := names[i]!
      projFn := projFns[i]!
      subobject? := opt subobjects[i]!
      binderInfo } : StructureFieldInfo)
  let parents := (List.range parentNames.size).toArray.map fun i => ({
    structName := parentNames[i]!
    subobject := parentSubobjects[i]!
    projFn := parentProjFns[i]! } : StructureParentInfo)
  let info : StructureInfo := {
    structName := n, fieldNames
    fieldInfo := fields.qsort StructureFieldInfo.lt
    parentInfo := parents }
  return #[recordEntry structureExtName info]

/-- A matcher's `MatcherInfo`: its alternatives' fields, overlap counts and unit thunks, its eliminator universe's
position when `hasUElim`, its discriminants' equation names (anonymous when none), and for each alternative in
`overlapped` the alternatives that may overlap it. -/
def matcherInfo (numParams numDiscrs : Nat) (altFields altOverlaps : Array Nat) (altUnitThunks : Array Bool)
    (hasUElim : Bool) (uElimPos : Nat) (hNames : Array Name) (overlapped : Array Nat) (overlapping : Array (Array Nat)) :
    Meta.MatcherInfo := Id.run do
  let mut overlaps : Meta.Match.Overlaps := {}
  for i in [0:overlapped.size] do
    for s in overlapping[i]! do
      overlaps := overlaps.insert s overlapped[i]!
  let altInfos := (List.range altFields.size).toArray.map fun i => ({
    numFields := altFields[i]!
    numOverlaps := altOverlaps[i]!
    hasUnitThunk := altUnitThunks[i]! } : Meta.Match.AltParamInfo)
  let discrInfos := hNames.map fun h => if h.isAnonymous then ({} : Meta.Match.DiscrInfo) else { hName? := some h }
  return {
    numParams, numDiscrs, altInfos, discrInfos, overlaps
    uElimPos? := if hasUElim then some uElimPos else none }

unsafe def matcherEntries (n : Name) (info : Meta.MatcherInfo) : IO (Array RecordEntry) :=
  let e : Meta.Match.Extension.Entry := { name := n, info }
  return #[recordEntry Meta.Match.Extension.extension.name e]

/-- Lean's `MatchEqns` of the native elaborator's equations of a matcher: their names, the splitter and the splitter's
`MatcherInfo`. -/
def matchEqnsOf (eqnNames : Array Name) (splitterName : Name) (info : Meta.MatcherInfo) : Meta.Match.MatchEqns :=
  { eqnNames, splitterName, splitterMatchInfo := info }

/-- A class with its out-parameters and out-universe-parameters. `classExtension` exports every entry, a private
class's too. -/
unsafe def classEntries (n : Name) (outParams outLevelParams : Array Nat) : IO (Array RecordEntry) :=
  let e : ClassEntry := { name := n, outParams, outLevelParams }
  return #[recordEntry classExtension.name e]

unsafe def auxParentProjectionEntries (n : Name) (numParams : Nat) (fromClass : Bool) : IO (Array RecordEntry) := do
  let p : AuxParentProjectionInfo := { numParams, fromClass }
  return #[recordEntry auxParentProjInfoExt.name (n, p)]

unsafe def projectionEntries (n ctorName : Name) (numParams i : Nat) (fromClass : Bool) : IO (Array RecordEntry) :=
  let p : ProjectionFunctionInfo := { ctorName, numParams, i, fromClass }
  return #[recordEntry projectionFnInfoExt.name (n, p)]

/-- What a module whose entries of extension `ext` are `entries` (as its state adds them) exports at the exported and
the private level, as `.olean` stores them: the extension's `exportEntriesFn` on the state of no imports with the
entries added, in `env`. -/
unsafe def recordsExportUnsafe (env : Environment)
    (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) (entries : Array EnvExtensionEntry) :
    IO (OLeanEntries (Array EnvExtensionEntry)) := do
  let s ← ext.addImportedFn #[] { env, opts := {} }
  return ext.exportEntriesFn env (entries.foldl ext.addEntryFn s)



/-- The names of the extensions `newRecords` takes records from. -/
def recordExtensions : IO (Array Name) := do
  let procs := (← Simp.simprocExtensionMapRef.get).toArray
  return (← simpSets).map (·.2.ext.name) ++ procs.map (·.2.ext.name) ++
    #[classExtension.name, instanceExtension.ext.name, customEliminatorExt.ext.name, Ext.extExtension.ext.name,
      reducibilityExtraExt.ext.name, reducibilityCoreExt.name, protectedExt.name,
      namespacesExt.name, grindSymbolPrioExtName, congrKindsExt.name, funIndInfoExt.name, methodSpecsExtName, metaExtName,
      noncomputableExt.name, defeqAttr.ext.name, backwardDefeqAttr.ext.name, matchPatternAttr.ext.name, unificationHintExtension.ext.name,
      Elab.Term.elabAsElim.ext.name, Elab.Term.elabWithoutExpectedTypeAttr.ext.name, Meta.Match.Extension.extension.name,
      sparseCasesOnInfoExtName,
      coeExt.ext.name, Rfl.reflExt.ext.name, Monotonicity.monotoneExt.ext.name, congrExtension.ext.name,
      defaultInstanceExtension.name, aliasExtension.name, Meta.recExt.name, auxRecExt.name, Meta.matcherLikeExt.name,
      Meta.completionBlackListExt.name, Structural.eqnInfoExt.name, WF.eqnInfoExt.name, PartialFixpoint.eqnInfoExt.name, declRangeExt.name,
      indirectModUseExt.name, extraModUses.name] ++
      (← grindExtensions).map (·.2.ext.name)

/-- The declarations the tag extension named `ext` tags in `env` (`TagDeclarationExtension`'s state). -/
unsafe def tagStateUnsafe (ext : Name) (env : Environment) : IO NameSet := do
  let some e := (← persistentEnvExtensionsRef.get).find? (·.name == ext) | throw <| IO.userError s!"no extension {ext}"
  let e : SimplePersistentEnvExtension Name NameSet := unsafeCast e
  return e.getState env

@[implemented_by tagStateUnsafe]
opaque tagState (ext : Name) (env : Environment) : IO NameSet

/-- The record of simp set `attr`'s entry `e`, global when `scope` is `null`. -/
def simpRecord (attr : Name) (scope : Json) : SimpEntry → String
  | .thm t =>
    let (n, inv) := match t.origin with
      | .decl n _ inv => (nameToJson n, inv)
      | _ => (Json.null, false)
    let proof := match t.proof with
      | .const p _ => nameToJson p
      | _ => Json.null
    record [("simp", nameToJson attr), ("thm", n), ("proof", proof),
      ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("inv", toJson inv),
      ("keys", toJson (t.keys.map keyToString)), ("priority", t.priority), ("post", toJson t.post),
      ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope)]
  | .toUnfold n => record [("simp", nameToJson attr), ("unfold", nameToJson n), ("scope", scope)]
  | .toUnfoldThms n thms =>
    record [("simp", nameToJson attr), ("unfoldThms", nameToJson n), ("thms", Json.arr (thms.map nameToJson)),
      ("scope", scope)]

/-- Matcher `n`'s record, as stock's elaboration data has it. -/
def matcherRecord (n : Name) (m : Meta.MatcherInfo) : String :=
  let overlaps := (m.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (i, s) =>
    Json.arr #[i, Json.arr ((s.toArray.qsort (· < ·)).map toJson)]
  let hName : Option Name → Json := fun | some h => nameToJson h | none => .null
  record [("matcher", nameToJson n), ("numParams", m.numParams), ("numDiscrs", m.numDiscrs),
    ("altNumParams", toJson m.altNumParams),
    ("altInfos", Json.arr (m.altInfos.map fun a => Json.mkObj [("numFields", a.numFields),
      ("numOverlaps", a.numOverlaps), ("hasUnitThunk", a.hasUnitThunk)])),
    ("uElimPos", toJson m.uElimPos?),
    ("discrInfos", Json.arr (m.discrInfos.map fun d => Json.mkObj [("hName", hName d.hName?)])),
    ("overlaps", Json.arr overlaps)]

/-- The state adds a fresh global or scoped wrapper around a module entry.
The payload can still be the same object as the one kept by a record. -/
private unsafe def sameScopedEntry {α} : ScopedEnvExtension.Entry α → ScopedEnvExtension.Entry α → Bool
  | .global x, .global y => ptrEq x y
  | .scoped n x, .scoped m y => n == m && ptrEq x y
  | _, _ => false

/-- The records of the entries Lean code added to extension `ext` from environment `env₀` to `env`, whose current
module's entries are `e₀` and `e` (`records` makes the records of entries, oldest first). `recent` holds the entries of
the records logged since the command began, native work's and those earlier frames took up: `env₀` holds them after
all its others. `held` holds those of them whose records `env` holds (an environment Lean code kept from before some
were logged, a message's, holds fewer), interleaved with Lean code's entries in the order they were made, after the
others `env₀` has. Lean code's entries are `env`'s beyond those others, without one entry of the same record for each
held one. `ofEntry` is the module entry the extension's state adds for a record's entry (`RecordEntry.entry`). -/
unsafe def addedRecords {α} (recent held : Array RecordEntry) (ext : Name) (e₀ e : ModuleEntries α)
    (ofEntry : EnvExtensionEntry → α) (same : α → α → Bool)
    (records : List α → IO (Array (String × Array RecordEntry))) : IO (Array (String × Array RecordEntry)) := do
  let ofExt (rs : Array RecordEntry) : List α :=
    rs.toList.filterMap fun r => if r.ext == ext then some (ofEntry r.entry) else none
  -- Lean code went on from `env₀` without taking any of its entries back: its entries are those after `env₀`'s.
  if e.holds e₀.raw e₀.size then return ← records (e.top (e.size - e₀.size))
  let (recent, held) := (ofExt recent, ofExt held)
  let n := recent.length
  let additions := e.top (e.size + n - e₀.size)
  if n == 0 then return ← records additions
  let suffix := e₀.top n
  -- A callback can rebuild both lists from the log. If the starting
  -- suffix and the final additions are exactly the recorded entries,
  -- there is nothing to serialize or reconcile.
  if e₀.size ≥ n && suffix.isEqv recent same && additions.isEqv held same then return #[]
  let mut out ← records additions
  let sorted (rs : Array (String × Array RecordEntry)) := (rs.map (·.1)).qsort (· < ·)
  unless e₀.size ≥ n && sorted (← records suffix) == sorted (← records recent) do
    throw <| IO.userError s!"meta layer: extension {ext}'s entries in the environment a frame began with do not end with those of the records logged since its command began"
  -- Each held record takes back at most one matching addition. Only a
  -- missing addition needs a look in the older entries: the environment
  -- may predate the record, or keep just one entry for repeated records.
  let mut missing := #[]
  for (r, _) in ← records held do
    match out.findIdx? (·.1 == r) with
    | some i => out := out.eraseIdx! i
    | none => missing := missing.push r
  unless missing.isEmpty do
    let older ← records ((e.top e.size).take (e₀.size - n))
    for r in missing do
      if older.any (·.1 == r) then
        throw <| IO.userError s!"meta layer: extension {ext}'s entries in a frame's environment lack a record it holds: {r}"
  return out

/-- The current module's new or replaced declaration ranges in name order. Shared subtrees
contain only unchanged entries. Rotations can move a key to another position, so compare a
non-shared node against the entire old map. -/
private unsafe def changedDeclRanges (old current : NameMap DeclarationRanges) :
    Array (Name × DeclarationRanges) :=
  let rec visit (before after : Std.DTreeMap.Internal.Impl Name (fun _ => DeclarationRanges))
      (out : Array (Name × DeclarationRanges)) : Array (Name × DeclarationRanges) := Id.run do
    if ptrEq before after then return out
    let .inner _ n r left right := after | return out
    let (left₀, right₀) := match before with
      | .inner _ _ _ l r => (l, r)
      | .leaf => (.leaf, .leaf)
    let mut out := visit left₀ left out
    unless (old.find? n).any (fun previous =>
        decide (previous.range = r.range) && decide (previous.selectionRange = r.selectionRange)) do
      out := out.push (n, r)
    return visit right₀ right out
  visit old.inner.inner current.inner.inner #[]

/-- The extra module uses of the current file. The extension prepends entries and exports
the list in insertion order. Stop at the shared tail, or reconcile the two exported sequences
when the frame returned a different branch. -/
private unsafe def newExtraModUses (env₀ env : Environment) (recent held : Array RecordEntry) :
    IO (Array (String × Array RecordEntry)) := do
  let encode (es : List ExtraModUse) := es.toArray.map fun e =>
    (record [("extraModUse", nameToJson e.module), ("exported", e.isExported), ("meta", e.isMeta)],
      #[recordEntry extraModUses.name e])
  let old := extraModUses.getEntries env₀
  let current := extraModUses.getEntries env
  let mut added := []
  let mut rest := current
  while !(ptrEq old rest) do
    let e :: es := rest
      | return ← addedRecords recent held extraModUses.name (.ofArray old.reverse.toArray)
          (.ofArray current.reverse.toArray) unsafeCast ptrEq fun es => pure (encode es)
    added := e :: added
    rest := es
  return encode added

/-- The records of what `env` adds beyond `env₀` to the extensions named `changed`, each with the entries it holds of
the extensions whose module states take the module's records (`decodedExtensions`); `recent` are the entries of the
records logged since the command began and `held` those of them `env` holds (`addedRecords`). -/
unsafe def newRecords (env₀ env : Environment) (changed : Array Name) (recent held : Array RecordEntry) :
    IO (Array (String × Array RecordEntry)) := do
  if changed.isEmpty then return #[]
  -- Local updates to a scoped extension leave its list of module entries intact.
  -- Coercions are read from the active map, including local declarations.
  let mut changed := changed
  unless changed.size == 1 && changed[0]! == extraModUses.name do
    for ext in ← scopedEnvExtensionsRef.get do
      let n := ext.ext.name
      if n != coeExt.ext.name && changed.contains n &&
          ptrEq (ext.ext.getState env₀).newEntries (ext.ext.getState env).newEntries then
        changed := changed.erase n
        if changed.isEmpty then return #[]
  if changed.size == 1 && changed[0]! == extraModUses.name then
    return ← newExtraModUses env₀ env recent held
  let mut out := #[]
  -- The records Lean code added to scoped extension `ext` and to the persistent extension named `n`.
  let scopedRecords {α β σ} [Inhabited σ] (ext : ScopedEnvExtension α β σ)
      (records : List (ScopedEnvExtension.Entry α) → IO (Array (String × Array RecordEntry))) :=
    addedRecords recent held ext.ext.name (scopedEntries ext env₀) (scopedEntries ext env)
      (fun r => scopedModuleEntry ext (unsafeCast r)) sameScopedEntry records
  let persistentRecords (n : Name) (records : List EnvExtensionEntry → IO (Array (String × Array RecordEntry))) := do
    let (e₀, e) ← persistentEntries env₀ env n
    addedRecords recent held n e₀ e id ptrEq records
  for (attr, ext) in ← simpSets do
    unless changed.contains ext.ext.name do continue
    out := out ++ (← scopedRecords ext fun es => return es.toArray.map fun entry =>
      let (scope, e) := scopeOf entry
      (simpRecord attr scope e, #[recordEntry ext.ext.name entry]))
  for (attr, ext) in ← simprocSets do
    unless changed.contains ext.ext.name do continue
    out := out ++ (← scopedRecords ext fun es => es.toArray.mapM fun entry => do
      let (scope, e) := scopeOf entry
      let proc ← (Simp.toSimprocEntry e).run { env, opts := {} }
      let added : ScopedEnvExtension.Entry Simp.SimprocEntry := match entry with
        | .global _ => .global proc
        | .scoped ns _ => .scoped ns proc
      return (record [("simproc", nameToJson e.declName), ("set", nameToJson attr), ("post", toJson e.post),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)], #[⟨ext.ext.name, unsafeCast added⟩]))
  if changed.contains classExtension.name then
    out := out ++ (← addedRecords recent held classExtension.name (.ofList (classExtension.getEntries env₀))
      (.ofList (classExtension.getEntries env)) unsafeCast ptrEq fun es => return es.toArray.map fun entry =>
        (record [("class", nameToJson entry.name), ("outParams", toJson entry.outParams),
          ("outLevelParams", toJson entry.outLevelParams)], #[recordEntry classExtension.name entry]))
  if changed.contains Rfl.reflExt.ext.name then
    out := out ++ (← scopedRecords Rfl.reflExt fun es => return es.toArray.map fun entry =>
      let (scope, (n, keys)) := scopeOf entry
      (record [("refl", nameToJson n), ("keys", toJson (keys.map keyToString)),
        ("scope", scope)], #[recordEntry Rfl.reflExt.ext.name entry]))
  if changed.contains Monotonicity.monotoneExt.ext.name then
    out := out ++ (← scopedRecords Monotonicity.monotoneExt fun es => return es.toArray.map fun entry =>
      let (scope, (n, keys)) := scopeOf entry
      (record [("partialFixpointMonotone", nameToJson n), ("keys", toJson (keys.map keyToString)),
        ("scope", scope)], #[recordEntry Monotonicity.monotoneExt.ext.name entry]))
  if changed.contains congrExtension.ext.name then
    out := out ++ (← scopedRecords congrExtension fun es => return es.toArray.map fun entry =>
      let (scope, e) := scopeOf entry
      (record [("congr", nameToJson e.theoremName), ("fun", nameToJson e.funName),
        ("hyps", toJson e.hypothesesPos), ("priority", e.priority), ("scope", scope)],
        #[recordEntry congrExtension.ext.name entry]))
  if changed.contains defaultInstanceExtension.name then
    out := out ++ (← persistentRecords defaultInstanceExtension.name fun es => return es.toArray.map fun entry =>
      let e : DefaultInstanceEntry := unsafeCast entry
      (record [("defaultInstance", nameToJson e.instanceName), ("class", nameToJson e.className),
        ("priority", e.priority)], #[⟨defaultInstanceExtension.name, entry⟩]))
  if changed.contains Structural.eqnInfoExt.name then
    let old := Structural.eqnInfoExt.getState env₀
    for (n, info) in (Structural.eqnInfoExt.getState env).toList do
      unless old.contains n do
        out := out.push (record [("structuralRec", nameToJson n), ("recArgPos", info.recArgPos)],
          #[recordEntry Structural.eqnInfoExt.name (n, info)])
  if changed.contains WF.eqnInfoExt.name then
    let old := WF.eqnInfoExt.getState env₀
    for (n, info) in (WF.eqnInfoExt.getState env).toList do
      unless old.contains n do
        out := out.push (record [("wfRec", nameToJson n)], #[recordEntry WF.eqnInfoExt.name (n, info)])
  if changed.contains PartialFixpoint.eqnInfoExt.name then
    let old := PartialFixpoint.eqnInfoExt.getState env₀
    for (n, info) in (PartialFixpoint.eqnInfoExt.getState env).toList do
      unless old.contains n do
        out := out.push (record [("partialFixpoint", nameToJson n)], #[recordEntry PartialFixpoint.eqnInfoExt.name (n, info)])
  if changed.contains declRangeExt.name then
    let rangeJson (r : DeclarationRange) : Json :=
      toJson [r.pos.line, r.pos.column, r.charUtf16, r.endPos.line, r.endPos.column, r.endCharUtf16]
    let old := declRangeExt.toPersistentEnvExtension.getState (asyncMode := .local) env₀
    let current := declRangeExt.toPersistentEnvExtension.getState (asyncMode := .local) env
    for (n, r) in changedDeclRanges old current do
      out := out.push (record [("declRanges", nameToJson n), ("range", rangeJson r.range),
        ("selection", rangeJson r.selectionRange)], #[recordEntry declRangeExt.name (n, r)])
  if changed.contains aliasExtension.name then
    out := out ++ (← persistentRecords aliasExtension.name fun es => return es.toArray.map fun entry =>
      let (a, t) : AliasEntry := unsafeCast entry
      (record [("alias", nameToJson a), ("target", nameToJson t)], #[⟨aliasExtension.name, entry⟩]))
  if changed.contains extraModUses.name then
    out := out ++ (← newExtraModUses env₀ env recent held)
  if changed.contains indirectModUseExt.name then
    out := out ++ (← persistentRecords indirectModUseExt.name fun es => return es.toArray.map fun entry =>
      let e : IndirectModUse := unsafeCast entry
      (record [("indirectModUse", nameToJson e.declName), ("kind", Json.str e.kind)], #[⟨indirectModUseExt.name, entry⟩]))
  if changed.contains instanceExtension.ext.name then
    out := out ++ (← scopedRecords instanceExtension fun es => do
      let mut rs := #[]
      for entry in es do
        let (scope, e) := scopeOf entry
        let some n := e.globalName? | continue
        let cls := match (e.keys[0]? : Option DiscrTree.Key) with | some (.const c _) => nameToJson c | _ => Json.null
        rs := rs.push (record [("instance", nameToJson n), ("class", cls), ("priority", e.priority),
          ("synthOrder", toJson e.synthOrder), ("scope", scope), ("keys", toJson (e.keys.map keyToString))],
          #[recordEntry instanceExtension.ext.name entry])
      return rs)
  if changed.contains customEliminatorExt.ext.name then
    out := out ++ (← scopedRecords customEliminatorExt fun es => return es.toArray.map fun entry =>
      let (scope, e) := scopeOf entry
      (record [("customEliminator", nameToJson e.elimName), ("induction", toJson e.induction),
        ("typeNames", Json.arr (e.typeNames.map nameToJson)), ("scope", scope)], #[recordEntry customEliminatorExt.ext.name entry]))
  if changed.contains Ext.extExtension.ext.name then
    out := out ++ (← scopedRecords Ext.extExtension fun es => return es.toArray.map fun entry =>
      let (scope, e) := scopeOf entry
      (record [("ext", nameToJson e.declName), ("priority", e.priority),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)], #[recordEntry Ext.extExtension.ext.name entry]))
  if changed.contains unificationHintExtension.ext.name then
    out := out ++ (← scopedRecords unificationHintExtension fun es => return es.toArray.map fun entry =>
      let (scope, e) := scopeOf entry
      (record [("unificationHint", nameToJson e.val), ("scope", scope),
        ("keys", toJson (e.keys.map keyToString))], #[recordEntry unificationHintExtension.ext.name entry]))
  if changed.contains Term.termElabAttribute.ext.ext.name then
    out := out ++ (← scopedRecords Term.termElabAttribute.ext fun es => return es.toArray.map fun e =>
      let (scope, e) := scopeOf e
      (record [("termElab", nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)], #[]))
  if changed.contains macroAttribute.ext.ext.name then
    out := out ++ (← scopedRecords macroAttribute.ext fun es => return es.toArray.map fun e =>
      let (scope, e) := scopeOf e
      (record [("macro", nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)], #[]))
  if changed.contains reducibilityExtraExt.ext.name then
    out := out ++ (← scopedRecords reducibilityExtraExt fun es => do
      let mut rs := #[]
      for entry in es do
        let (scope, (n, status)) := scopeOf entry
        -- Setting the status a constant already has by default changes nothing stock records.
        unless status matches .semireducible && getReducibilityStatusCore env₀ n matches .semireducible do
          rs := rs.push (record [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", scope)],
            #[recordEntry reducibilityExtraExt.ext.name entry])
      return rs)
  if changed.contains reducibilityCoreExt.name then
    let old := reducibilityCoreExt.getState env₀
    for (n, status) in (reducibilityCoreExt.getState env).toList do
      if old.find? n != some status && !(status matches .semireducible && getReducibilityStatusCore env₀ n matches .semireducible) then
        out := out.push (record [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", Json.null)],
          #[recordEntry reducibilityCoreExt.name (n, status)])
  for (attr, ext) in ← grindExtensions do
    unless changed.contains ext.ext.name do continue
    out := out ++ (← scopedRecords ext fun es => return es.toArray.map fun entry =>
      let (scope, e) := scopeOf entry
      (grindRecord attr scope e, #[recordEntry ext.ext.name entry]))
  if changed.contains grindSymbolPrioExtName then
    out := out ++ (← persistentRecords grindSymbolPrioExtName fun es => return es.toArray.map fun e =>
      let (scope, n, prio) := grindSymbolPrio e
      (record [("grindSymbolPrio", nameToJson n), ("prio", prio), ("scope", scope)], #[⟨grindSymbolPrioExtName, e⟩]))
  if changed.contains namespacesExt.name then
    let old := namespacesExt.getState env₀
    let current := namespacesExt.getState env
    -- getNamespaces visits the imported map before the local one. A shared import map
    -- contributes no new names, including private imports registered again locally.
    unless ptrEq old.map₁ current.map₁ do
      for (n, _) in current.map₁.iter do
        unless old.contains n do
          out := out.push (record [("namespace", nameToJson n)], #[recordEntry namespacesExt.name n])
    for (n, _) in current.map₂.iter do
      unless old.contains n do
        out := out.push (record [("namespace", nameToJson n)], #[recordEntry namespacesExt.name n])
  if changed.contains protectedExt.name then
    let old := protectedExt.getState env₀
    for n in (protectedExt.getState env).toList do
      unless old.contains n do
        out := out.push (record [("protected", nameToJson n)], #[recordEntry protectedExt.name n])
  if changed.contains congrKindsExt.name then
    let old := congrKindsExt.getState env₀
    for (n, kinds) in (congrKindsExt.getState env).toList do
      unless old.find? n == some kinds do
        out := out.push (congrKindsRecord n kinds, #[recordEntry congrKindsExt.name (n, kinds)])
  if changed.contains funIndInfoExt.name then
    let old := funIndInfoExt.getState env₀
    for (n, info) in (funIndInfoExt.getState env).toList do
      unless (old.find? n).map funIndInfoRecord == some (funIndInfoRecord info) do
        out := out.push (funIndInfoRecord info, #[recordEntry funIndInfoExt.name (n, info)])
  if changed.contains methodSpecsExtName then
    let some e := (← persistentEnvExtensionsRef.get).find? (·.name == methodSpecsExtName)
      | throw <| IO.userError s!"no extension {methodSpecsExtName}"
    let e : PersistentEnvExtension (Name × MethodSpecsAttrData) (Name × MethodSpecsAttrData) (List Name × NameMap MethodSpecsAttrData) := unsafeCast e
    let old := (e.getState env₀).2
    for (n, info) in (e.getState env).2.toList do
      unless (old.find? n).map (fun d => (d.clsName, d.privateSpecs)) == some (info.clsName, info.privateSpecs) do
        out := out.push (record [("methodSpecs", nameToJson n), ("class", nameToJson info.clsName), ("privateSpecs", toJson info.privateSpecs)],
          #[recordEntry methodSpecsExtName (n, info)])
  if changed.contains defeqAttr.ext.name then
    let old := defeqAttr.ext.getState env₀
    for n in (defeqAttr.ext.getState env).toList do
      unless old.contains n do
        out := out.push (record [("defeq", nameToJson n)], #[recordEntry defeqAttr.ext.name n])
  if changed.contains backwardDefeqAttr.ext.name then
    let old := backwardDefeqAttr.ext.getState env₀
    for n in (backwardDefeqAttr.ext.getState env).toList do
      unless old.contains n do
        out := out.push (record [("backwardDefeq", nameToJson n)], #[recordEntry backwardDefeqAttr.ext.name n])
  if changed.contains coeExt.ext.name then
    let old := coeExt.getState env₀
    for (n, info) in (coeExt.getState env).toList do
      unless (old.find? n).isSome do
        out := out.push (record [("coe", nameToJson n), ("type", toJson (coeFnTypeString info.type)),
          ("numArgs", info.numArgs), ("coercee", info.coercee), ("scope", Json.null)],
          #[recordEntry coeExt.ext.name (ScopedEnvExtension.Entry.global (n, info))])
  if changed.contains matchPatternAttr.ext.name then
    let old := matchPatternAttr.ext.getState env₀
    for n in (matchPatternAttr.ext.getState env).toList do
      unless old.contains n do
        out := out.push (record [("matchPattern", nameToJson n)], #[recordEntry matchPatternAttr.ext.name n])
  if changed.contains Meta.Match.Extension.extension.name then
    -- The matcher extension exports every entry privately, oldest first. Its visibility
    -- filter only affects the exported and server arrays.
    let ext := Meta.Match.Extension.extension
    let entries (e : Environment) := ModuleEntries.ofArray (ext.getEntries e).reverse.toArray
    out := out ++ (← addedRecords recent held ext.name (entries env₀) (entries env) unsafeCast ptrEq fun es =>
      return es.toArray.map fun m => (matcherRecord m.name m.info, #[recordEntry ext.name m]))
  if changed.contains sparseCasesOnInfoExtName then
    let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == sparseCasesOnInfoExtName)
      | throw <| IO.userError s!"no extension {sparseCasesOnInfoExtName}"
    let ext : PersistentEnvExtension (Name × SparseCasesOnInfo) (Name × SparseCasesOnInfo)
        (NameMap SparseCasesOnInfo) := unsafeCast ext
    let old := ext.getState env₀
    for (n, info) in (ext.getState env).toList do
      unless old.contains n do
        let entries := #[recordEntry sparseCasesOnExtName n, recordEntry sparseCasesOnInfoExtName (n, info)]
        out := out.push (record [("sparseCasesOn", nameToJson n), ("indName", nameToJson info.indName),
          ("majorPos", info.majorPos), ("arity", info.arity), ("ctors", toJson (info.insterestingCtors.map nameToJson))], entries)
  for (ext, key) in [(Elab.Term.elabAsElim.ext, "elabAsElim"),
      (Elab.Term.elabWithoutExpectedTypeAttr.ext, "elabWithoutExpectedType"), (Meta.coeDeclAttr.ext, "coeDecl")] do
    if changed.contains ext.name then
      let old := ext.getState env₀
      for n in (ext.getState env).toList do
        unless old.contains n do
          out := out.push (record [(key, nameToJson n)], #[recordEntry ext.name n])
  for (ext, key) in [(metaExtName, "meta"), (noncomputableExt.name, "noncomputable"), (Meta.recExt.name, "recursive"),
      (auxRecExt.name, "auxRecursor"), (Meta.matcherLikeExt.name, "matcherLike"),
      (Meta.completionBlackListExt.name, "completionBlackList")] do
    if changed.contains ext then
      let old ← tagState ext env₀
      for n in (← tagState ext env).toList do
        unless old.contains n do
          out := out.push (record [(key, nameToJson n)], #[recordEntry ext n])
  return out

abbrev UnificationHintView := Array (Name × Array String) × Array Name

private unsafe def changedUnificationHintView
    (before : Option (ScopedEnvExtension.State UnificationHints))
    (after : ScopedEnvExtension.State UnificationHints) : Option UnificationHintView := do
  if let some before := before then
    if ptrAddrUnsafe before.state == ptrAddrUnsafe after.state &&
        ptrAddrUnsafe before.activeScopes == ptrAddrUnsafe after.activeScopes then
      failure
  let hints := after.state.discrTree.toArray.map fun (keys, n) => (n, keys.map keyToString)
  return (hints, after.activeScopes.toList.toArray)

/-- The active hint view of a changed environment passed to a native callback. -/
unsafe def unificationHintOverlay (env₀ env : Environment) : Option UnificationHintView := do
  let top (env : Environment) := (unificationHintExtension.ext.getState env).stateStack.head?
  changedUnificationHintView (top env₀) (← top env)

/-- The changed layers of a command's hint extension, in order from the enclosing scope inward. -/
unsafe def unificationHintScopeViews (env₀ env : Environment) : Array (Nat × UnificationHintView) := Id.run do
  let stack (env : Environment) := (unificationHintExtension.ext.getState env).stateStack.reverse.toArray
  let before := stack env₀
  let after := stack env
  let mut views := #[]
  for h : i in [:after.size] do
    if let some view := changedUnificationHintView before[i]? after[i] then
      views := views.push (i, view)
  return views

/-- The theorems of the subtrie `t` whose origins `names₀` lacks, in `Trie.foldValuesM`'s order. -/
partial def simpTrieValues (names₀ : SimpLemmaNames) (t : DiscrTree.Trie SimpTheorem) (out : Array SimpTheorem) :
    Array SimpTheorem :=
  match t with
  | .chain _ c => simpTrieValues names₀ c out
  | .lazy t => simpTrieValues names₀ t.get out
  | .suffix _ _ v => if names₀.contains v.origin then out else out.push v
  | .node vs cs =>
    let out := vs.foldl (fun out v => if names₀.contains v.origin then out else out.push v) out
    cs.foldl (fun out (_, c) => simpTrieValues names₀ c out) out

/-- `simpTrieValues names₀ t`, visiting only the subtries `t` does not share with `t₀`, whose theorems `names₀` holds. -/
unsafe def simpTrieAdded (names₀ : SimpLemmaNames) (t₀ t : DiscrTree.Trie SimpTheorem) (out : Array SimpTheorem) :
    Array SimpTheorem :=
  if ptrAddrUnsafe t₀ == ptrAddrUnsafe t then out else
  let rec unpack : DiscrTree.Trie SimpTheorem → Array SimpTheorem × Array (DiscrTree.Key × DiscrTree.Trie SimpTheorem)
    | .node vs cs => (vs, cs)
    | .chain k c => (#[], #[(k, c)])
    | .lazy t => unpack t.get
    | .suffix ks i v => if h : i < ks.size then (#[], #[(ks[i], .suffix ks (i + 1) v)]) else (#[v], #[])
  let (_, cs₀) := unpack t₀
  let (vs, cs) := unpack t
  let out := vs.foldl (fun out v => if names₀.contains v.origin then out else out.push v) out
  cs.foldl (init := out) fun out (k, c) =>
    match cs₀.binSearch (k, default) (fun a b => a.1 < b.1) with
    | some (_, c₀) => simpTrieAdded names₀ c₀ c out
    | none => simpTrieValues names₀ c out

/-- `simpTrieValues names₀` of each root trie of `n`, the root node of a discrimination tree whose earlier version has
root tries `root₀` (sharing `n₀`'s nodes), visiting only the nodes `n` does not share with `n₀`, in `foldlM`'s order. -/
unsafe def simpRootAdded (names₀ : SimpLemmaNames) (root₀ : PersistentHashMap DiscrTree.Key (DiscrTree.Trie SimpTheorem))
    (n₀ n : PersistentHashMap.Node DiscrTree.Key (DiscrTree.Trie SimpTheorem)) (out : Array SimpTheorem) : Array SimpTheorem :=
  let trie (out : Array SimpTheorem) (k : DiscrTree.Key) (t : DiscrTree.Trie SimpTheorem) :=
    match root₀.find? k with
    | some t₀ => simpTrieAdded names₀ t₀ t out
    | none => simpTrieValues names₀ t out
  if ptrAddrUnsafe n₀ == ptrAddrUnsafe n then out else
  match n with
  | .collision ks vs _ => (ks.zip vs).foldl (fun out (k, t) => trie out k t) out
  | .entries es =>
    let es₀ : Array (PersistentHashMap.Entry DiscrTree.Key (DiscrTree.Trie SimpTheorem)
        (PersistentHashMap.Node DiscrTree.Key (DiscrTree.Trie SimpTheorem))) := match n₀ with
      | .entries es₀ => es₀
      | .collision .. => #[]
    es.size.fold (init := out) fun i h out =>
      let e := es[i]
      let e₀ := es₀[i]?
      if e₀.any (ptrAddrUnsafe · == ptrAddrUnsafe e) then out else
      match e, e₀ with
      | .null, _ => out
      | .entry k t, _ => trie out k t
      | .ref m, some (.ref m₀) => simpRootAdded names₀ root₀ m₀ m out
      | .ref m, _ => simpRootAdded names₀ root₀ (.entries #[]) m out

/-- The theorems of the discrimination tree `d` whose origins `names₀` lacks, given its earlier version `d₀`, whose
theorems `names₀` holds: `d.values` filtered, visiting only what `d` does not share with `d₀`. -/
unsafe def simpTreeAdded (names₀ : SimpLemmaNames) (d₀ d : DiscrTree SimpTheorem) (out : Array SimpTheorem) : Array SimpTheorem :=
  simpRootAdded names₀ d₀.root d₀.root.root d.root.root out

/-- What the environment `env` of Lean code has beyond the module's `env₀` that the native elaborator takes up for a
run the Lean code calls: the records of the entries `newRecords` finds in the extensions named `changed` (but the simp
sets'), with the entries `recent` of the records logged since the command began and `held` those `env` holds; the records of every theorem and declaration to unfold a simp set's state in `env` has beyond its state in
`env₀`, local, scoped and activated ones too; and the namespaces whose scoped entries `env` activated beyond `env₀`'s
(`activateScoped`, as `open … in` does). -/
unsafe def envOverlay (env₀ env : Environment) (changed : Array Name) (recent held : Array RecordEntry)
    (isFileBuild : Bool) (compare : Array Nat) : IO (Array String) := do
  let sets ← simpSets
  let changed := changed.filter fun n => !sets.any (·.2.ext.name == n) && !(isFileBuild && n == extraModUses.name)
  let mut out := (← newRecords env₀ env changed recent held).map (·.1)
  -- Only the sets the engine found the two environments may read differently: reading a set's state builds it.
  for (attr, ext) in sets do
    unless compare.contains ext.ext.toEnvExtension.idx do continue
    let s₀ := ext.getState env₀
    let s := ext.getState env
    if ptrAddrUnsafe s == ptrAddrUnsafe s₀ then continue
    for t in simpTreeAdded s₀.lemmaNames s₀.pre s.pre (simpTreeAdded s₀.lemmaNames s₀.post s.post #[]) do
      out := out.push (simpRecord attr Json.null (.thm t))
    for n in s.toUnfold.toList do
      unless s₀.toUnfold.contains n || s.toUnfoldThms.contains n do
        out := out.push (simpRecord attr Json.null (.toUnfold n))
    for (n, thms) in s.toUnfoldThms.toList do
      unless s₀.toUnfoldThms.contains n do
        out := out.push (simpRecord attr Json.null (.toUnfoldThms n thms))
  return out

/-- The effective reducibility overrides that differ in the caller's scoped extension state. -/
def reducibilityScopeChanges (base caller : Environment) : Array (Name × ReducibilityStatus) := Id.run do
  let previous := reducibilityExtraExt.getState base
  let current := reducibilityExtraExt.getState caller
  let mut changes := #[]
  for (name, status) in current.toList do
    if previous.find? name != some status then
      changes := changes.push (name, status)
  for (name, _) in previous.toList do
    if (current.find? name).isNone then
      changes := changes.push (name, getReducibilityStatusCore caller name)
  return changes

/-- The records of the entries Lean code added to the simp sets of `env` beyond `env₀` as local ones
(`ScopedEnvExtension.addLocalEntry`, an attribute applied `local`): what the innermost scope's state has beyond `env₀`'s
that the module entries `env` added (`newEntries`) do not hold. -/
unsafe def localSimpRecords (env₀ env : Environment) (compare : Array Nat) : IO (Array String) := do
  let mut out := #[]
  for (attr, ext) in ← simpSets do
    unless compare.contains ext.ext.toEnvExtension.idx do continue
    let s₀ := ext.getState env₀
    let s := ext.getState env
    if ptrAddrUnsafe s == ptrAddrUnsafe s₀ then continue
    let entries := (ext.ext.getState env).newEntries
    let module := (entries.take (entries.length - (ext.ext.getState env₀).newEntries.length)).map
      fun | .global e | .scoped _ e => e
    let isModule (e : SimpEntry) : Bool := module.any fun m => match m, e with
      | .thm t, .thm u => t.origin == u.origin
      | .toUnfold n, .toUnfold n' => n == n'
      | .toUnfoldThms n _, .toUnfoldThms n' _ => n == n'
      | _, _ => false
    let mut added := (simpTreeAdded s₀.lemmaNames s₀.pre s.pre (simpTreeAdded s₀.lemmaNames s₀.post s.post #[])).map .thm
    for n in s.toUnfold.toList do
      unless s₀.toUnfold.contains n || s.toUnfoldThms.contains n do
        added := added.push (.toUnfold n)
    for (n, thms) in s.toUnfoldThms.toList do
      unless s₀.toUnfoldThms.contains n do
        added := added.push (.toUnfoldThms n thms)
    for e in added do
      unless isModule e do
        out := out.push (simpRecord attr Json.null e)
  return out

/-- This file's text as it was built, which the meta layer checks against the text it was compiled with. -/
def sourceText : String := include_str "LeapMeta.lean"

/-! Code generation: Lean's compiler on the build's own declarations, and the IR the interpreter runs. -/

/-- The deriving handlers Lean's own initialization registers: `derivingHandlersRef` once the toolchain's builtin
initializers ran. This module's builtin initializers run after those of the `Lean` it imports, and before any module's
`initialize`, which registers a project's handlers. -/
builtin_initialize toolchainDerivingHandlers : NameMap (List Lean.Elab.DerivingHandler) ← Lean.Elab.derivingHandlersRef.get

/-- Whether class `className`'s deriving handlers are the toolchain's alone, so that the native ports of them stand in
for `applyDerivingHandlers`: `registerDerivingHandler` puts a project's before them. -/
def derivingHandlersAreToolchain (className : Name) : IO Bool := do
  let count (handlers : NameMap (List Lean.Elab.DerivingHandler)) := (handlers.find? className).map List.length
  return count (← Lean.Elab.derivingHandlersRef.get) == count toolchainDerivingHandlers

/-- Lean's deriving handlers for class `className` on the types `typeNames` (`applyDerivingHandlers`), as a command:
those of a class without a native port, or with a project's handlers. -/
def derivingCommand (className : Name) (typeNames : Array Name) : Command.CommandElab := fun _ =>
  Lean.Elab.applyDerivingHandlers className typeNames

/-- Finalize the computed fields of a checked inductive block. The native elaborator supplies the
resolved type names and field syntax. The mutual definitions generated here re-enter it through
`elabCommand`; the compiler gets their constructor and projection overrides in the same environment. -/
def computedFieldsCommand : Command.CommandElab := fun block => do
  let views := block.getArgs.map fun type =>
    let computedFields := type[1].getArgs.map fun cf =>
      { ref := cf, modifiers := cf[0], fieldId := cf[1].getId, type := ⟨cf[3]⟩,
        matchAlts := ⟨cf[4]⟩ : Command.ComputedFieldView }
    { (default : Command.InductiveView) with declName := type[0].getId, computedFields }
  Command.applyComputedFields views

/-- Native command views supply the two source spans used by the declaration range extension. -/
def inductiveRanges : Command.CommandElab := fun refs => do
  for entry in refs.getArgs do
    addDeclarationRangesFromSyntax entry[0].getId entry[1] entry[2]

/-- Copied fields inherit their original projection's documentation at the parent declaration site. -/
def copiedStructureFields : Command.CommandElab := fun fields => do
  for field in fields.getArgs do
    addInheritedDocString field[0].getId field[1].getId
    let entry := field[2]
    addDeclarationRangesFromSyntax entry[0].getId entry[1] entry[2]

def inductiveDeprecatedSyntax : Command.CommandElab := fun keyword =>
  Linter.logLintIf Linter.linter.deprecated keyword
    "`inductive ... :=` has been deprecated in favor of `inductive ... where`"

def structureDeprecatedSyntax : Command.CommandElab := fun stx => withRef stx[0] do
  let cmd := if stx[0].getKind == ``Parser.Command.classTk then "class" else "structure"
  Linter.logLintIf Linter.linter.deprecated stx[4][0]
    s!"`{cmd} ... :=` has been deprecated in favor of `{cmd} ... where`."

/-- Enable realizations in the current environment for the given declarations of an inductive block. -/
def enableInductiveRealizations : Command.CommandElab := fun names => Command.liftCoreM do
  for id in names.getArgs do
    enableRealizationsForConst id.getId

/-- Check a mutual block's declaration and constructor documentation in declaration order. -/
def inductiveDocs : Command.CommandElab := fun block => Command.liftTermElabM do
  Term.withDeclName block[0].getId do
    for item in block[1].getArgs do
      withoutExporting (when := isPrivateName item[0].getId) <| withRef item[1] <| addDocString item[0].getId item[2] ⟨item[3]⟩

/-- Commit parser dependencies selected from the top-level command's local view.
The checked extension may also contain uses recorded by an asynchronous proof. -/
def recordUsedSyntaxKinds (uses : Array (ExtraModUse × Name)) : Command.CommandElab := fun _ => do
  for (entry, hint) in uses do
    trace[extraModUses] "recording {if entry.isExported then "public" else "private"} \
      {if entry.isMeta then "meta" else "regular"} extra mod use {entry.module} of {hint}"
    modifyEnv (extraModUses.addEntry · entry)
  addTraceAsMessages
/-- The name of the extension of simp set `n` (`getSimpExtension?`'s `ext.ext.name`), the declaration its use records. -/
def simpExtensionName? (n : Name) : IO (Option Name) :=
  return (← simpExtensionMapRef.get)[n]?.map (·.ext.name)

/-- Whether Lean registered simproc `n` itself (`isBuiltinSimproc`: `simprocDeclExt`'s builtin declarations, which
`builtinSimprocDeclsRef` holds once the builtin initializers ran). -/
def isBuiltinSimproc (n : Name) : IO Bool :=
  return (← Meta.Simp.builtinSimprocDeclsRef.get).keys.contains n

/-- Effective equation options in the declaration's environment, including defaults. -/
def equationOptions (env : Environment) (decl : Name) : Array (String × String) := Id.run do
  let mut opts : Options := {}
  for (key, value) in (Meta.eqnOptionsExt.find? env decl).getD #[] do
    opts := opts.insert key value
  return Meta.eqnAffectingOptions.map fun o => (o.name.toString, toString (o.get opts))

/-- Query this runtime's registered equation getters, newest first (`getEqnsFor?Core`'s loop, in `getEqnsFor?`'s
empty local context and the declaration's equation options); the engine registers what they return. -/
def queryEqns (s : FrameSpec) (decl : Name) : IO (Out (Option (Array Name))) :=
  runFrame s <| withLCtx {} {} <| Meta.withEqnOptions decl do
    for f in (← Meta.getEqnsFnsRef.get) do
      if let some r ← f decl then
        return some r
    return none

/-- Save equation-affecting options and enable the clique's realizations in elaboration order. -/
def finishPreDefRealizations : Command.CommandElab := fun actions => Command.liftTermElabM do
  for action in actions.getArgs do
    if action.isIdent then
      enableRealizationsForConst action.getId
    else
      Meta.saveEqnAffectingOptions action[0].getId

/-- Report the native C3 merge at the structure declaration. Names in warnings use the active naming context. -/
def reportResolutionOrder : Command.CommandElab := fun stx => withRef stx[0] do
  let conflicts := stx[2].getArgs
  unless conflicts.isEmpty do
    let direct := stx[1].getArgs.map Syntax.getId
    let parent (n : Name) := m!"{if direct.contains n then "parent" else "indirect parent"} `{MessageData.ofConstName n}`"
    let defects := conflicts.map fun c =>
      let before := c[1].getArgs.map fun id => parent id.getId
      m!"- {parent c[0].getId} must come after {MessageData.andList before.toList}"
    logWarning m!"Failed to compute strict resolution order:\n{MessageData.joinSep defects.toList "\n"}"
  addTraceAsMessages

private def traceStructView (stx : Syntax) (locals : Array Expr) : TermElabM Term.StructInst.StructInstView := do
  let explicit := locals.map fun e => { stx := .missing, fvar := e, structName := .anonymous : Term.StructInst.ExplicitSourceView }
  let implicit := if stx[3][0].isNone then none else some stx[3]
  liftMacroM <| Term.StructInst.mkStructView stx { explicit, implicit, useInhabited := false }

inductive TraceField where
  | term (stx : Syntax)
  | proj (stx : Syntax) (parent field : Name)
  | source (e : Expr)
  | nested (stx : Syntax) (sources : Array Expr)

private def TraceField.value : TraceField → TermElabM Term.StructInst.ExpandedFieldVal
  | .term stx => return .term ⟨stx⟩
  | .proj stx parent field => return .proj ⟨.anonymous⟩ ⟨stx⟩ parent field
  | .source e => return .source e
  | .nested stx sources => do
    let view ← traceStructView stx sources
    return .nested view.fields view.sources.explicit #[]

/-- Operands of trace messages produced by the native structure elaborator. -/
inductive StructureTracePart where
  | text (s : String)
  | name (n : Name)
  | constName (n : Name)
  | names (ns : Array Name)
  | indent (e : Expr)
  | stx (s : Syntax)
  | binder (bi : BinderInfo)
  | defaults (ds : Array (Name × Command.Structure.StructFieldDefault))

  | expr (e : Expr)
  | nest (e : Expr)
  | inlineTrailing (e : Expr)
  | view (stx : Syntax) (sources : Array Expr)
  | expanded (fs : Array (Name × TraceField))
  | values (fs : Array (Name × Expr))
  | defaultVal (e : Expr) (deps : Array Name)
  | exception (ex : Exception)
  | stxs (ss : Array Syntax)
  | goal (e : Expr)
  | exprs (es : Array Expr)

private def StructureTracePart.message : StructureTracePart → TermElabM MessageData
  | .text s => return m!"{s}"
  | .name n => return m!"{n}"
  | .constName n => return .ofConstName n
  | .names ns => return m!"{ns.toList}"
  | .indent e => return indentExpr e
  | .stx s => return m!"{s}"
  | .stxs ss => return m!"{ss}"
  | .binder bi => return m!"{repr bi}"
  | .defaults ds => return m!"{repr ds}"
  | .expr e => return m!"{e}"
  | .nest e => return .nestD e
  | .inlineTrailing e => return inlineExprTrailing e
  | .view ref sources => return indentD <| toMessageData (← traceStructView ref sources)
  | .expanded fs => do
    let fs : NameMap TraceField := fs.foldl (init := {}) fun m (k, f) => m.insert k f
    let msgs ← fs.toList.mapM fun (n, f) => do
      let field : Term.StructInst.ExpandedField := { ref := .missing, name := n, val := ← f.value }
      return MessageData.group m!"- {MessageData.nest 2 (toMessageData field)}"
    return .joinSep msgs "\n"
  | .values fs => do
    let fs : NameMap Expr := fs.foldl (init := {}) fun m (k, e) => m.insert k e
    let msgs := fs.toList.map fun (n, e) => MessageData.nestD m!"{n} := {e}"
    return indentD <| MessageData.joinSep msgs m!",{Format.line}"
  | .defaultVal e deps => do
    let deps : NameSet := deps.foldl (init := {}) fun s n => s.insert n
    return inlineExpr e ++ (if deps.isEmpty then m!"" else m!"(depends on fields {deps.toArray})")
  | .exception ex => return ex.toMessageData
  | .goal e => return .ofGoal e.mvarId!
  | .exprs es => return m!"{es}"

/-- Result, time counters and children of a native execution of a traced action. -/
structure NativeTraceNode where
  failed : Bool
  value? : Option Expr
  start : Nat
  stop : Nat
  children : Array TraceElem

/-- Capture the context at the trace site; the enclosing command groups traces by source range. -/
def structureTrace (s : FrameSpec) (cls : Name) (parts : Array StructureTracePart) (node? : Option NativeTraceNode) : IO (Out TraceElem) :=
  runFrame s <| withOptions (fun _ => s.opts) do
    let msg ← try pure <| MessageData.joinSep (← parts.toList.mapM StructureTracePart.message) .nil
      catch _ => pure m!"<exception thrown while producing trace node message>"
    match node? with
    | none => addTrace cls msg
    | some n =>
      let opts ← getOptions
      let scale := if trace.profiler.useHeartbeats.get opts then 1.0 else 1e9
      let result := if n.failed then TraceResult.error else if n.value?.any (·.hasSyntheticSorry) then .failure else .success
      let data : TraceData := { cls, result? := some result, startTime := n.start.toFloat / scale, stopTime := n.stop.toFloat / scale }
      addRawTrace (.trace data msg (n.children.map (·.msg)))
    let t := (← getTraces).toArray.back!
    resetTraceState
    return t

def nativeTraceEnabled (opts : Options) (cls : Name) : IO Bool := do
  if !opts.hasTrace then return false
  return checkTraceOption (← inheritedTraceOptions.get) opts cls

/-- Run a captured message's delayed printer in its own metavariable context. -/
@[extern "leap_render_captured_message"]
opaque renderCapturedMessage (render : Option PPContext → BaseIO Dynamic)
    (ctx? : Option PPContext) : BaseIO Dynamic

private partial def isolateTracePrinter : MessageData → MessageData
  | .ofLazy f hasSorry => .ofLazy (renderCapturedMessage f) hasSorry
  | .withContext ctx msg => .withContext ctx (isolateTracePrinter msg)
  | .withNamingContext ctx msg => .withNamingContext ctx (isolateTracePrinter msg)
  | .ofOriginatingSyntax stx msg => .ofOriginatingSyntax stx (isolateTracePrinter msg)
  | .ofWidget w msg => .ofWidget w (isolateTracePrinter msg)
  | .nest n msg => .nest n (isolateTracePrinter msg)
  | .group msg => .group (isolateTracePrinter msg)
  | .compose lhs rhs => .compose (isolateTracePrinter lhs) (isolateTracePrinter rhs)
  | .tagged tag msg => .tagged tag (isolateTracePrinter msg)
  | .trace data msg children => .trace data (isolateTracePrinter msg) (children.map isolateTracePrinter)
  | msg => msg

/-- Build a trace element from a native Meta operation's contextualized message. -/
def nativeMetaTrace (ref : Syntax) (cls : Name) (msg : MessageData) (outcome start stop : Nat)
    (heartbeats : Bool) (children : Array TraceElem) : TraceElem :=
  let result? := match outcome with
    | 0 => none
    | 1 => some TraceResult.success
    | 2 => some TraceResult.failure
    | _ => some TraceResult.error
  let scale := if heartbeats then 1.0 else 1e9
  let data : TraceData := {
    cls
    collapsed := result?.isSome
    result?
    startTime := start.toFloat / scale
    stopTime := stop.toFloat / scale
  }
  let node (header : MessageData) := MessageData.trace data header (children.map (·.msg))
  let msg := isolateTracePrinter msg
  let msg := match result?, msg with
    | some _, .withNamingContext naming (.withContext ctx header) =>
      .withContext ctx (node (.withNamingContext naming header))
    | _, _ => node msg
  { ref, msg }

def appendNativeMetaTraces (state : Core.State) (entries : Array TraceElem) : Core.State :=
  { state with traceState.traces := entries.foldl (·.push ·) state.traceState.traces }

def appendNativeCommandTraces (state : Command.State) (entries : Array TraceElem) : Command.State :=
  { state with traceState.traces := entries.foldl (·.push ·) state.traceState.traces }


def flushNativeTraces (s : FrameSpec) (entries : Array TraceElem) : IO (Out Unit) :=
  runFrame s <| withOptions (fun _ => s.opts) do
    modifyTraces (fun traces => entries.foldl (·.push ·) traces)
    addTraceAsMessages

/-- Trace the descriptive name computed for an anonymous or explicitly named instance. -/
def traceInstanceName : Command.CommandElab := fun stx => withRef stx[0] do
  let name := stx[1].getId
  if let some declId := stx[2].getOptional? then
    trace[Elab.instance.mkInstanceName] "generated {name} for {declId}"
  else
    trace[Elab.instance.mkInstanceName] "generated {name}"
  addTraceAsMessages

/-- Save the Markdown comment of a native declaration in the current module's documentation extension. -/
def markdownDocCommand : Command.CommandElab := fun stx =>
  addMarkdownDocString stx[0].getId ⟨stx[1]⟩

/-- Elaborate the Verso comment of a native declaration (`addVersoDocString`) with the declaration's parameter
binders, and save it in the current module's documentation extension. The section variables are in scope, as in
`addPreDefDocs`' local context. -/
def versoDocCommand : Command.CommandElab := fun stx =>
  Command.runTermElabM fun _ => addVersoDocString stx[0].getId stx[2] ⟨stx[1]⟩

/-- Elaborate the Verso comment of a native declaration (`addVersoDocString`) in the local context
captured before `addDecl` (`s.lctx`, `s.localInstances`, `s.mctx`, `s.sectionFVars`) when non-empty,
matching `addPreDefDocs docCtx` without re-elaborating section variables after `addDecl`. -/
def runVersoDoc (s : FrameSpec) (stx : Syntax) :
    IO (Option (Environment × Nat × Array Elab.InfoTree × Option (List Command.Scope))) :=
  runCommand s (fun stx => do
    if s.lctx.isEmpty then
      Command.runTermElabM fun _ => addVersoDocString stx[0].getId stx[2] ⟨stx[1]⟩
    else
      let tctx := s.termContext
      Command.liftTermElabM do
        setMCtx s.mctx
        Meta.withLCtx s.lctx s.localInstances do
          withReader (fun ctx => { ctx with sectionVars := tctx.sectionVars, sectionFVars := tctx.sectionFVars }) do
            addVersoDocString stx[0].getId stx[2] ⟨stx[1]⟩) stx

/-- Register a deprecated syntax node kind (`elabSyntax`'s `deprecatedSyntaxExt.addEntry`). -/
def addDeprecatedSyntaxCommand : Command.CommandElab := fun stx => do
  let kind := stx[0].getId
  let text? := if stx[1].isNone then none else stx[1][0].isStrLit?
  let since? := if stx[2].isNone then none else stx[2][0].isStrLit?
  modifyEnv (deprecatedSyntaxExt.addEntry · { kind, text?, since? })

/-- Lean's delta deriving for the definition `declName` (`elabMutualDef`'s `processDeriving`): each class of its
`deriving` clause (`classes`, `derivingClass` syntax), as a command. -/
def defDerivingCommand (declName : Name) (classes : Array Syntax) : Command.CommandElab := fun _ =>
  Command.liftTermElabM do
    for classStx in classes do
      let view ← DerivingClassView.ofSyntax ⟨classStx⟩
      withRef classStx <| withLogging <| withLCtx {} {} do
        let info ← withoutExporting <| getConstInfo declName
        lambdaTelescope info.value! fun xs _ => do
          let decl := mkAppN (.const declName (info.levelParams.map mkLevelParam)) xs
          Term.processDefDeriving view decl

open Language in
/-- Compile in the task's context and turn its diagnostic state into a snapshot. -/
def runCompileDeclsSnapshot (decls : Array Name) (logErrors : Bool) : CoreM (Option SnapshotTree) := do
  let (output, ()) ← IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get (← getOptions)) do
    let tid ← IO.getTID
    modify fun st => { st with
      messages := st.messages.markAllReported
      traceState := { tid }
      snapshotTasks := #[]
      infoState := {}
    }
    -- wrapAsyncAsSnapshot catches at the underlying EIO layer, including runtime
    -- exceptions. An interrupt finishes the task silently.
    let compile : CoreM Unit := withTraceNode `Elab.async (fun _ => return "Lean.compileDecls") do
      compileDecls.doCompile decls logErrors
    let run : CoreM Unit := fun ctx ref => do
      try compile ctx ref
      catch e =>
        unless e.isInterrupt do
          (logError e.toMessageData : CoreM Unit) ctx ref
    tryFinally run addTraceAsMessages
  Core.mkSnapshot? output (← read) (← get) (desc := "Lean.compileDecls")

/-- The module whose declarations `closedTermsBefore` holds, and for each of its compiled declarations the closed-term
cache (`closedTermCacheExt`) before Lean compiled it: the cache of the environment `enableRealizationsForConst` saved
for it, which Lean saves before it compiles the declaration (`mkMatcherAuxDefinition`). -/
initialize closedTermsBefore : IO.Ref (Name × NameMap ClosedTermCache) ← IO.mkRef (.anonymous, {})

/-- The closed-term caches the module's declarations `names` see as Lean compiles them, now, in `closedTermsBefore`. -/
def recordClosedTermsBefore (names : Array Name) : CoreM (NameMap ClosedTermCache) := do
  let module := (← getEnv).mainModule
  let (owner, cache) ← closedTermsBefore.get
  let before := closedTermCacheExt.getState (← getEnv)
  let cache := names.foldl (init := if owner == module then cache else {}) fun c n => c.insert n before
  closedTermsBefore.set (module, cache)
  return cache

/-- The declaration groups compiled in the current module, for giving repeated groups distinct compiler variables. -/
initialize compileNGenCounts : IO.Ref (Name × Std.HashMap (Array Name) Nat) ← IO.mkRef (.anonymous, {})

/-- The name generator Lean's compiler names the free variables of `decls`' code from. The first compilation uses
`_uniq.N`, `N` a hash of the names in a range above the native elaborator's (`frame::RUN_NAMES`, the info trees'
conversions). Later compilations of the same group also include the source position and occurrence, since separate
`example` commands compile the same `_example` name. The compiler orders variables added to a join point by their
name hashes (`extendJoinPointContext`), so its code does not depend on how many Lean runs came before it. -/
def compileNGen (decls : Array Name) : CoreM NameGenerator := do
  let module := (← getEnv).mainModule
  let occurrence ← compileNGenCounts.modifyGet fun (owner, counts) =>
    let counts := if owner == module then counts else {}
    let occurrence := counts.getD decls 0
    (occurrence, (module, counts.insert decls (occurrence + 1)))
  let root : Name := .num `_uniq ((1 <<< 62) ||| (3 <<< 60) ||| (hash decls).toNat % (1 <<< 60))
  let namePrefix ← if occurrence == 0 then pure root else do
    let pos := (← getRef).getPos?.map (·.byteIdx) |>.getD 0
    pure <| .num root (hash (module, pos, occurrence)).toNat
  return { namePrefix := namePrefix }

/-- Run `Lean.compileDecls` in the caller's runtime, its compiler naming from `compileNGen`. An asynchronous call
forks the declaration name generator and diagnostic state and publishes its compiler environment and snapshot to the
calling command. -/
def compileDeclsInPlace (decls : Array Name) (logErrors : Bool) : CoreM Unit := do
  let _ ← recordClosedTermsBefore decls
  let compilerNGen ← compileNGen decls
  if !Elab.async.get (← getOptions) then
    let _ ← traceBlock "compiler env" (← getEnv).checked
    let ngen ← getNGen
    setNGen compilerNGen
    try return (← compileDecls.doCompile decls logErrors) finally setNGen ngen
  let _ ← IO.wait (← getEnv).checked
  let (_, parentNGen) := (← getNGen).mkChild
  let (childDeclNGen, parentDeclNGen) := (← getDeclNGen).mkChild
  let outer ← get
  set { outer with ngen := compilerNGen, auxDeclNGen := childDeclNGen }
  let snapshot ← runCompileDeclsSnapshot decls logErrors
  let inner ← get
  set { inner with ngen := parentNGen, auxDeclNGen := parentDeclNGen, messages := outer.messages,
                   traceState := outer.traceState, snapshotTasks := outer.snapshotTasks, infoState := outer.infoState }
  if let some tree := snapshot then
    Core.logSnapshotTask (.finished none tree)

inductive CompileErrors where
  | report
  | ignore
  | metaOnly

/-- `compileDecls names` of a realization for `forConst`, as `realizeConst` compiles it: in the closed-term cache of
`forConst`'s environment (the imports' for an imported constant, which have none of the module's), the closed terms it
adds then replayed into the current one (`closedTermCacheExt`'s `replay?`). -/
def compileRealization (forConst : Name) (names : Array Name) (logErrors : Bool) (cache : NameMap ClosedTermCache) :
    CoreM Unit := do
  -- A constant of the module's that it never compiled has no code its realization's compilation could use (the
  -- matcher of a splitter without `bootstrap.genMatcherCode`, compiled without logging errors): the current cache.
  let saved ← if ((← getEnv).getModuleIdxFor? forConst).isSome then pure {} else
    pure ((cache.find? forConst).getD (closedTermCacheExt.getState (← getEnv)))
  let current := closedTermCacheExt.getState (← getEnv)
  modifyEnv (closedTermCacheExt.setState · saved)
  try
    compileDecls names (logErrors := logErrors)
  finally
    let after := closedTermCacheExt.getState (← getEnv)
    let newExprs := after.revExprs.take (after.revExprs.length - saved.revExprs.length)
    let replayed := newExprs.foldl (init := current) fun s e =>
      let c := after.map.find! e
      { s with map := s.map.insert e c, constNames := s.constNames.insert c, revExprs := e :: s.revExprs }
    modifyEnv (closedTermCacheExt.setState · replayed)

/-- The inline attributes `inlines` (kinds numbered as `InlineAttributeKind`; an attribute application runs the
attribute's `add`, Lean's own marks `setInlineAttribute`) and the
implementations `impls` (`setImplementedBy`), then Lean's `compileDecls` on each group with its error policy, a realization's as `realizeConst` compiles it
(`compileRealization`). -/
def compileDeclarations (inlines : Array (Name × Nat × Bool)) (impls : Array (Name × Name))
    (groups : Array (Array Name × CompileErrors × Syntax × Option Name × Option DeclNameGenerator)) : CoreM Unit := do
  for (n, k, attr) in inlines do
    let kind : Compiler.InlineAttributeKind := match k with
      | 0 => .inline | 1 => .noinline | 2 => .macroInline | 3 => .inlineIfReduce | _ => .alwaysInline
    if attr then
      let attrName := #[`inline, `noinline, `macro_inline, `inline_if_reduce, `always_inline][k]!
      let impl ← ofExcept (getAttributeImpl (← getEnv) attrName)
      impl.add n .missing .global
    else
      setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) n kind))
  for (n, i) in impls do
    Lean.setImplementedBy n i
  for (names, errors, ref, realizedFor?, gen?) in groups do
    let logErrors ← match errors with
      | .report => pure true
      | .ignore => pure false
      | .metaOnly => do
        let env ← getEnv
        pure (names.any (isMarkedMeta env))
    let cache ← recordClosedTermsBefore names
    -- The declaration already reserved this fork when it queued the group.
    -- Give compileDecls the parent at that point, even when the enclosing
    -- command has left the declaration's scope or advanced to another group.
    let compile := withRef ref <| match realizedFor? with
      | none => compileDecls names (logErrors := logErrors)
      | some forConst => compileRealization forConst names logErrors cache
    if let some gen := gen? then
      let outer ← getDeclNGen
      setDeclNGen gen
      try compile finally setDeclNGen outer
    else
      compile

def compileCommand (inlines : Array (Name × Nat × Bool)) (impls : Array (Name × Name))
    (groups : Array (Array Name × CompileErrors × Syntax × Option Name × Option DeclNameGenerator)) : Command.CommandElab := fun _ =>
  Command.liftCoreM <| compileDeclarations inlines impls groups

/-- Synchronous compilation in a recursive recovery attempt. A compilation error
returns the discarded command result to the caller so it can restore the attempt. -/
def compileRecoveryCommand (inlines : Array (Name × Nat × Bool)) (impls : Array (Name × Name))
    (groups : Array (Array Name × CompileErrors × Syntax × Option Name × Option DeclNameGenerator)) : Command.CommandElab := fun _ =>
  Command.liftCoreM do
    try compileDeclarations inlines impls groups
    catch _ => throwUnsupportedSyntax

/-- Record whether the compiler threw, even when logging the exception
commits the environment and messages it produced. -/
def runCompileCommand (s : FrameSpec) (cmd : Command.CommandElab) :
    IO (Bool × Option (Environment × Nat × Array Elab.InfoTree × Option (List Command.Scope))) :=
  runCommandWith s cmd .missing Prod.mk

/-- Lean's parser extension takes up the entries a command of the native elaborator registered (`scope`: 0 global, 1
scoped to `ns`, 2 local), as `addSyntaxNodeKind`, `addToken`, `registerParserCategory` and the parser attributes add them;
a parser is made of its declaration (`mkParserOfConstant`), its tokens and node kinds taken up before it as
`ParserAttribute.add` adds them (`collectTokens`, of the parser's scope; `collectKinds`, global). A parser attribute
hook's error is the declaration command's, logged when `logHooks`, its parser kept (`ParserAttribute.add` adds the
parser before it runs the hooks). -/
def parserEntriesCore (logHooks : Bool) (entries : Array (Nat × Name × Parser.ParserExtension.OLeanEntry)) :
    Command.CommandElabM Unit := do
  let add (scope : Nat) (ns : Name) (entry : Parser.ParserExtension.Entry) : Command.CommandElabM Unit :=
    modifyEnv fun env => match scope with
      | 0 => Parser.parserExtension.addEntry env entry
      | 1 => Parser.parserExtension.addScopedEntry env ns entry
      | _ => Parser.parserExtension.addLocalEntry env entry
  for (scope, ns, e) in entries do
    match e with
    | .token tk => add scope ns (.token tk)
    | .kind k => add scope ns (.kind k)
    | .category c d b =>
      setEnv (← Parser.registerParserCategory (← getEnv) (c.appendAfter "_parser") c b d)
    | .parser cat d _ _ prio =>
      let categories := (Parser.parserExtension.getState (← getEnv)).categories
      let (leading, p) ← ((Parser.mkParserOfConstant categories d).run { env := ← getEnv, opts := ← getOptions } : IO _)
      for tk in p.info.collectTokens [] do
        add scope ns (.token tk)
      (p.info.collectKinds {}).forM fun k _ => add 0 .anonymous (.kind k)
      add scope ns (.parser cat d leading p prio)
      try
        Command.liftCoreM <| Parser.runParserAttributeHooks cat d (builtin := false)
      catch ex =>
        if logHooks then logException ex

def parserEntriesCommand (entries : Array (Nat × Name × Parser.ParserExtension.OLeanEntry)) : Command.CommandElab :=
  fun _ => parserEntriesCore true entries

/-- `parserEntriesCommand` again in the state of the Lean code that ran the command, whose hook errors were logged
the first time. -/
def forwardedParserEntriesCommand (entries : Array (Nat × Name × Parser.ParserExtension.OLeanEntry)) :
    Command.CommandElab :=
  fun _ => parserEntriesCore false entries

/-- The option Lean's C++ interpreter registers at startup (`initialize_ir_interpreter`'s `register_bool_option`),
which no Lean initializer declares: registered here where it is not (our runtime), stock's own kept (stock code
importing LeapMeta, such as the meta export of its dependency part). -/
initialize do
  unless (← Lean.getOptionDecls).contains `interpreter.prefer_native do
    Lean.registerOption `interpreter.prefer_native {
      name := `interpreter.prefer_native, declName := .anonymous, defValue := .ofBool true,
      descr := "(interpreter) whether to use precompiled code where available" }

/-- Lean's `registerPersistentEnvExtensionUnsafe`. Scan the registry with a direct loop so
the duplicate check does not allocate a monadic continuation for every installed extension. -/
unsafe def registerPersistentExtension {α β σ : Type} (descr : PersistentEnvExtensionDescr α β σ) : IO (PersistentEnvExtension α β σ) := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name == descr.name then
      throw (IO.userError s!"invalid environment extension, '{descr.name}' has already been used")
  let replay? := descr.replay?.map fun replay =>
    fun oldState newState newConsts s => { s with state := replay oldState.state newState.state newConsts s.state }
  let ext ← registerEnvExtension (asyncMode := descr.asyncMode) (replay? := replay?)
      (name := descr.name) (trackGen := descr.trackGen)
      (logWrites := descr.logWrites) do
    let initial ← descr.mkInitial
    let s : PersistentEnvExtensionState α σ := {
      importedEntries := #[],
      state           := initial
    }
    pure s
  let pExt : PersistentEnvExtension α β σ := {
    toEnvExtension  := ext,
    name            := descr.name,
    addImportedFn   := descr.addImportedFn,
    addEntryFn      := descr.addEntryFn,
    exportEntriesFn := descr.exportEntriesFnEx,
    statsFn         := descr.statsFn
  }
  persistentEnvExtensionsRef.modify fun pExts => pExts.push (unsafeCast pExt)
  return pExt

/-- The `[init]` declarations the build's process has run. -/
initialize ranInits : IO.Ref NameSet ← IO.mkRef {}

/-- Lean's `runInitAttrForMod` for a module of the build that `env` imports as `mod` (at `modIdx`), in the build's one
process: each `[init]` declaration at most once (`interpretedModInits`, per declaration since each module's importers
reach it with their own phases), when the import's IR phases run it. -/
unsafe def runModuleInits (env : Environment) (opts : Options) (mod : EffectiveImport) (modIdx : Nat) : IO Unit := do
  let initRuntime := Elab.inServer.get opts || mod.irPhases != .runtime
  let modEntries := regularInitAttr.ext.getModuleEntries env modIdx
  let modEntries := modEntries ++ (regularInitAttr.ext.getModuleIREntries env modIdx).filter (!modEntries.contains ·)
  for (decl, initDecl) in modEntries do
    if !initRuntime && getIRPhases env decl == .runtime then continue
    if (← ranInits.get).contains decl then continue
    ranInits.modify (·.insert decl)
    if initDecl.isAnonymous then
      let initFn ← IO.ofExcept <| env.evalConst (checkMeta := false) (IO Unit) opts decl
      initFn
    else
      runInit env opts decl initDecl


/-- The main module's own initializers, as the executable's `initialize` function for it runs them before `main`
(`EmitC.emitDeclInit` with `builtin` set, over the module's declarations in order): an `IO Unit` initializer runs, and a
declaration without parameters that has an initializer gets its result as its value. -/
unsafe def runMainModuleInits (env : Environment) (opts : Options) : IO Unit := do
  for decl in (IR.getDecls env).reverse do
    let n := decl.name
    if isIOUnitBuiltinInitFn env n || isIOUnitInitFn env n then
      let initFn ← IO.ofExcept <| env.evalConst (checkMeta := false) (IO Unit) opts n
      initFn
    else if decl.params.isEmpty then
      if let some initFn := getBuiltinInitFnNameFor? env n <|> getInitFnNameFor? env n then
        runInit env opts n initFn

/-- The functions the IR declaration `d` of `env` calls (`IR.collectUsedDecls`). -/
def irUses (env : Environment) (d : IR.Decl) : Array Name :=
  IR.collectUsedDecls env [d]

/-- The interface of the IR declaration `d` a call of it is made against: its parameters' IR types, `@& ` before a
borrowed one's, and its result's, as `IRType.toString` writes them. -/
def irSig (d : IR.Decl) : String :=
  let ps := d.params.toList.map fun p => (if p.borrow then "@& " else "") ++ toString p.ty
  s!"({", ".intercalate ps}) → {d.resultType}"

/-- When the body of the IR declaration `d` applies its reduced-arity form (`d.name ++ `_redArg`, of which
`reduceArity` leaves `d` the wrapper: of a hygienic name, `_redArg` before its macro scopes), the positions of the
parameters it passes it (`◾` for an irrelevant argument, `?` for another variable). -/
partial def irVia (d : IR.Decl) : Option String :=
  match d with
  | .fdecl (xs := xs) (body := b) .. =>
    (reduced (d.name ++ `_redArg) b).map fun ys =>
      let at_ : IR.Arg → String
        | .var x => (xs.findIdx? (·.x == x)).map toString |>.getD "?"
        | .erased => "◾"
      s!"({", ".intercalate (ys.toList.map at_)})"
  | .extern .. => none
where
  reduced (r : Name) : IR.FnBody → Option (Array IR.Arg)
    | .vdecl _ _ (.fap c ys) b => if c == r then some ys else reduced r b
    | .jdecl _ _ v b => reduced r v <|> reduced r b
    | .case _ _ _ alts => alts.findSome? (reduced r ·.body)
    | b => if b.isTerminal then none else reduced r b.body

/-- The IR function body `b` with the functions it calls and partially applies renamed by `r`. -/
partial def renameIRBody (r : Name → Name) : IR.FnBody → IR.FnBody
  | .vdecl x ty (.fap c ys) b => .vdecl x ty (.fap (r c) ys) (renameIRBody r b)
  | .vdecl x ty (.pap c ys) b => .vdecl x ty (.pap (r c) ys) (renameIRBody r b)
  | .vdecl x ty e b => .vdecl x ty e (renameIRBody r b)
  | .jdecl j xs v b => .jdecl j xs (renameIRBody r v) (renameIRBody r b)
  | .set x i y b => .set x i y (renameIRBody r b)
  | .setTag x c b => .setTag x c (renameIRBody r b)
  | .uset x i y b => .uset x i y (renameIRBody r b)
  | .sset x i o y ty b => .sset x i o y ty (renameIRBody r b)
  | .inc x m c p b => .inc x m c p (renameIRBody r b)
  | .dec x m c p b => .dec x m c p (renameIRBody r b)
  | .del x b => .del x (renameIRBody r b)
  | .case t x ty cs => .case t x ty (cs.map fun
      | .ctor i b => .ctor i (renameIRBody r b)
      | .default b => .default (renameIRBody r b))
  | b => b

/-- The IR declarations `decls`, which an evaluation reaches in an environment of its own (one Lake loaded a lakefile
into, `#eval`'s), under names of evaluation scope `k`: each name and the calls and partial applications among them
prefixed with `_leap_eval.k`, so that the runtime, whose functions are named, holds them apart from another
environment's declarations of the same names. An extern keeps its name: it has no body to hold apart, and an
`adhoc` extern's C symbol is its name's. With `n` (one of them, or not) under its name there. -/
def scopeIRDecls (k : Nat) (decls : Array IR.Decl) (n : Name) : Array IR.Decl × Name :=
  let own : NameSet := decls.foldl (fun s d => if d matches .fdecl .. then s.insert d.name else s) {}
  let scope := Name.mkNum `_leap_eval k
  let r (f : Name) : Name := if own.contains f then scope ++ f else f
  let decl : IR.Decl → IR.Decl
    | .fdecl f xs ty b info => .fdecl (r f) xs ty (renameIRBody r b) info
    | d@(.extern ..) => d
  (decls.map decl, r n)

/-- The shell returns a successful `main`'s result as an exit code when its `IO` result type is `UInt32`. -/
def mainReturnsUInt32 (env : Environment) : Bool :=
  match env.find? `main with
  | none => false
  | some info =>
    let type := if info.type.isForall then info.type.bindingBody! else info.type
    type.appArg!.isConstOf ``UInt32

def emptyRealizationContexts (_ : Unit) : NameMap NonScalar := {}

/-- The declaration name and signature of a theorem are visible before its body.
    Lookup of the full information is local to the environment that exposed it. -/
def pendingTheoremInfo (env : Environment) (sig : ConstantVal) : AsyncConstantInfo where
  name := sig.name
  kind := .thm
  sig := .pure sig
  constInfo := Task.spawn fun _ => (env.find? sig.name (skipRealize := true)).get!

/-- The `Meta.Context` a realization runs in (`realizeConst`'s `act.run'`): the default configuration and an empty
local context. -/
def freshMetaContext (_ : Unit) : Meta.Context := {}

def realizationContext? (m : NameMap α) (n : Name) : Option α := m.find? n

def insertRealizationContext (m : NameMap α) (n : Name) (ctx : α) : NameMap α := m.insert n ctx

/-- The option values used by native primitives in a realization's fresh meta state. -/
def realizationNativeOptions (opts : Options) : Array String := #[
  toString (Lean.Meta.debug.terminalTacticsAsSorry.get opts),
  toString (backward.isDefEq.respectTransparency.get opts),
  toString (backward.isDefEq.respectTransparency.types.get opts),
  toString (maxSynthPendingDepth.get opts), toString (autoImplicit.get opts),
  toString (relaxedAutoImplicit.get opts), toString (Elab.Term.«match».ignoreUnusedAlts.get opts),
  toString (Elab.async.get opts), toString (maxHeartbeats.get opts),
  toString (synthInstance.maxHeartbeats.get opts), toString (backward.inferInstanceAs.wrap.reuseSubInstances.get opts),
  toString (Lean.Meta.tactic.hygienic.get opts), toString (opts.getBool `tactic.simp.trace false),
  toString (Lean.Meta.tactic.skipAssignedInstances.get opts),
  toString (backward.inferInstanceAs.wrap.get opts), toString (backward.inferInstanceAs.wrap.instances.get opts),
  toString (backward.inferInstanceAs.wrap.data.get opts), toString (Lean.Meta.autoLift.get opts),
  toString (backward.isDefEq.lazyWhnfCore.get opts), toString (backward.isDefEq.lazyProjDelta.get opts),
  toString (backward.isDefEq.implicitBump.get opts), toString (backward.isDefEq.throwOnStuckAfterApp.get opts),
  toString (backward.isDefEq.respectTransparency.instanceSearchTypes.get opts),
  toString (backward.whnf.reducibleClassField.get opts), toString (backward.synthInstance.canonInstances.get opts),
  toString (Lean.Meta.simp.rfl.checkTransparency.get opts)]

/-- Run a realization callback with the native state belonging to its saved environment. -/
@[extern "leap_realize_value_isolated"]
opaque realizeValueIsolated (realize : Environment → Options → BaseIO Dynamic)
    (env : Environment) (opts : Options) : BaseIO Dynamic


/-! The native elaborator's info trees as Lean's `InfoTree`s (`elab/src/elab/lean_meta/info.rs`). -/

def infoNode (i : Elab.Info) (children : Array Elab.InfoTree) : Elab.InfoTree := .node i children.toPArray'

def infoContext (c : Elab.PartialContextInfo) (t : Elab.InfoTree) : Elab.InfoTree := .context c t

def infoHole (m : MVarId) : Elab.InfoTree := .hole m

/-- `flags`: bit 0 `isBinder`, bit 1 `isDisplayableTerm`. -/
def termInfo (elaborator : Name) (stx : Syntax) (lctx : LocalContext) (expectedType? : Option Expr) (expr : Expr)
    (flags : Nat) : Elab.Info :=
  .ofTermInfo { elaborator, stx, lctx, expectedType?, expr, isBinder := flags % 2 == 1, isDisplayableTerm := flags / 2 % 2 == 1 }

def partialTermInfo (elaborator : Name) (stx : Syntax) (lctx : LocalContext) (expectedType? : Option Expr) : Elab.Info :=
  .ofPartialTermInfo { elaborator, stx, lctx, expectedType? }

def commandInfo (elaborator : Name) (stx : Syntax) : Elab.Info := .ofCommandInfo { elaborator, stx }

def tacticInfo (elaborator : Name) (stx : Syntax) (mctxBefore : MetavarContext) (goalsBefore : Array MVarId)
    (mctxAfter : MetavarContext) (goalsAfter : Array MVarId) : Elab.Info :=
  .ofTacticInfo { elaborator, stx, mctxBefore, goalsBefore := goalsBefore.toList, mctxAfter, goalsAfter := goalsAfter.toList }

def macroExpansionInfo (lctx : LocalContext) (stx output : Syntax) : Elab.Info := .ofMacroExpansionInfo { lctx, stx, output }

def fieldInfo (projName fieldName : Name) (lctx : LocalContext) (val : Expr) (stx : Syntax) : Elab.Info :=
  .ofFieldInfo { projName, fieldName, lctx, val, stx }

def fieldRedeclInfo (stx : Syntax) : Elab.Info := .ofFieldRedeclInfo { stx }

def fieldCompletion (stx : Syntax) (name : Name) (lctx : LocalContext) (structName : Name) : Elab.Info :=
  .ofCompletionInfo (.fieldId stx (some name) lctx structName)

def dotTermCompletion (stx : Syntax) (lctx : LocalContext) (expr : Expr) (expectedType? : Option Expr) : Elab.Info :=
  .ofCompletionInfo (.dot { expr, stx, lctx, elaborator := .anonymous, expectedType? } expectedType?)

def dotCompletion (stx : Syntax) (name : Name) (lctx : LocalContext) (expectedType? : Option Expr) : Elab.Info :=
  .ofCompletionInfo (.dotId stx name lctx expectedType?)

def idCompletion (stx : Syntax) (id : Name) (danglingDot : Bool) (lctx : LocalContext) (expectedType? : Option Expr) : Elab.Info :=
  .ofCompletionInfo (.id stx id danglingDot lctx expectedType?)

def endSectionCompletion (stx : Syntax) (id? : Option Name) (danglingDot : Bool) (scopeNames : Array String) : Elab.Info :=
  .ofCompletionInfo (.endSection stx id? danglingDot scopeNames.toList)

def errorNameCompletion (stx partialId : Syntax) : Elab.Info :=
  .ofCompletionInfo (.errorName stx partialId)

def errorNameInfo (stx : Syntax) (name : Name) : Elab.Info :=
  .ofErrorNameInfo { stx, errorName := name }

def errorExplanationVersion (env : Environment) (name : Name) : Option (Option String) :=
  (errorExplanationExt.getState env |>.find? name).map (·.metadata.removedVersion?)

def fvarAliasInfo (userName : Name) (id baseId : FVarId) : Elab.Info := .ofFVarAliasInfo { userName, id, baseId }

def bodyInfo (stx : Syntax) (value? : Option Expr) : Elab.Info := Term.mkBodyInfo stx value?

def declValueInfo (stx : Syntax) (declName : Name) (headerRef : Syntax) (isProof : Bool) : Elab.Info :=
  .ofCustomInfo { stx, value := .mk ({ declName, headerRef, isProof } : Term.DeclValueInfo) }

def asyncBodyInfo (stx : Syntax) : Elab.Info :=
  .ofCustomInfo { stx, value := Dynamic.mk (α := Term.AsyncBodyInfo) {} }

def coeExpansionInfo (stx : Syntax) (decls : Array Name) : Elab.Info :=
  .ofCustomInfo { stx, value := Dynamic.mk (Term.CoeExpansionTrace.mk decls.toList) }

def unusedSimpArgsInfo (stx : Syntax) (mask : Array Bool) : Elab.Info :=
  .ofCustomInfo { stx, value := .mk ({ mask } : Tactic.UnusedSimpArgsInfo) }

def choiceResolutionInfo (stx : Syntax) (chosenAltIdx : Nat) : Elab.Info :=
  .ofChoiceResolutionInfo { stx, chosenAltIdx }

/-- The command context of a native elaboration's trees, in the build's file. -/
def commandCtx (env : Environment) (mctx : MetavarContext) (options : Options) (currNamespace : Name)
    (openDecls : List OpenDecl) (namePrefix : Name) : IO Elab.PartialContextInfo := do
  let (_, fileMap) ← fileRef.get
  return .commandCtx { env, fileMap, mctx, options, currNamespace, openDecls, ngen := { namePrefix } }

/-- `s` with the trees `ts` the native elaborator recorded for Lean code running in a declaration added to its info
state, and the holes `ids` it filled with the trees `vals` in its assignment. -/
def pushCoreInfoTrees (s : Core.State) (ts : Array Elab.InfoTree) (ids : Array MVarId) (vals : Array Elab.InfoTree) :
    Core.State :=
  if s.infoState.enabled then
    let assignment := (ids.zip vals).foldl (fun a (m, t) => a.insert m t) s.infoState.assignment
    { s with infoState := { s.infoState with trees := ts.foldl (·.push ·) s.infoState.trees, assignment } }
  else s

/-- `s` with the trees `ts` the native elaborator recorded for a command added to its info state. -/
def pushCommandInfoTrees (s : Command.State) (ts : Array Elab.InfoTree) : Command.State :=
  if s.infoState.enabled then
    { s with infoState := { s.infoState with trees := ts.foldl (·.push ·) s.infoState.trees } }
  else s

/-! A tree Lean code recorded, made to outlive the declaration whose engine terms it refers to: its terms
materialized with their metavariables instantiated, its local contexts rebuilt from them, the engine's free variables
and metavariables renamed as the native trees of the same conversion name them (`info.rs`). Outside a conversion these
are the identity. -/

@[noinline] opaque freezeExpr (e : Expr) : Expr := e
@[noinline] opaque freezeFVarId (x : FVarId) : FVarId := x
@[noinline] opaque freezeMVarId (m : MVarId) : MVarId := m
/-- The conversion's metavariable context, standing for `m`. -/
@[noinline] opaque frozenMCtx (m : MetavarContext) : MetavarContext := m
/-- `freezeLCtxCore`, once per local context of a conversion. -/
@[noinline] opaque freezeLCtx (lctx : LocalContext) : LocalContext := lctx
/-- A value whose type the freezing functions do not walk (a custom info's payload, a widget's properties, a delayed
docstring), owned, with the engine terms it reaches materialized under their own names. -/
@[noinline] opaque freezeObject {α : Type} (a : α) : α := a

def freezeLCtxCore (lctx : LocalContext) : LocalContext :=
  lctx.foldl (init := {}) fun l d => match d with
    | .cdecl _ x n ty bi k => l.mkLocalDecl (freezeFVarId x) n (freezeExpr ty) bi k
    | .ldecl _ x n ty v nonDep k => l.mkLetDecl (freezeFVarId x) n (freezeExpr ty) (freezeExpr v) nonDep k

/-- `e` with what Lean's metavariable context `mctx` assigns instantiated, without synchronizing the engine with it:
the context of a tree whose declaration's frames have ended. -/
@[noinline] opaque instantiateInContext (mctx : @& MetavarContext) (e : @& Expr) : Expr := (instantiateMVarsCore mctx e).1

/-- `e` read in the metavariable context `mctx?` of the tree it is in (the innermost `commandCtx` above it, as
`InfoTree.visitM` merges contexts): what that context assigns instantiated, as a reader of the tree sees it. -/
def instantiateIn (mctx? : Option MetavarContext) (e : Expr) : Expr :=
  match mctx? with
  | some mctx => if e.hasMVar then instantiateInContext mctx e else e
  | none => e

/-- `freezeExpr` of `e` read in `mctx?`. -/
def freezeExprIn (mctx? : Option MetavarContext) (e : Expr) : Expr :=
  freezeExpr (instantiateIn mctx? e)

/-- `freezeLCtx` of `lctx` read in `mctx?`; a context whose declarations name no metavariable is frozen as it is,
once per context. -/
def freezeLCtxIn (mctx? : Option MetavarContext) (lctx : LocalContext) : LocalContext :=
  match mctx? with
  | some _ =>
    if lctx.any (fun d => d.type.hasMVar || (d.value?.any (·.hasMVar))) then
      freezeLCtx (lctx.foldl (init := {}) fun l d => match d with
        | .cdecl _ x n ty bi k => l.mkLocalDecl x n (instantiateIn mctx? ty) bi k
        | .ldecl _ x n ty v nonDep k => l.mkLetDecl x n (instantiateIn mctx? ty) (instantiateIn mctx? v) nonDep k)
    else freezeLCtx lctx
  | none => freezeLCtx lctx

def freezeTermInfo (m : Option MetavarContext) (i : Elab.TermInfo) : Elab.TermInfo :=
  { i with lctx := freezeLCtxIn m i.lctx, expectedType? := i.expectedType?.map (freezeExprIn m), expr := freezeExprIn m i.expr }

def freezeInfo (m : Option MetavarContext) : Elab.Info → Elab.Info
  | .ofTermInfo i => .ofTermInfo (freezeTermInfo m i)
  | .ofPartialTermInfo i =>
    .ofPartialTermInfo { i with lctx := freezeLCtxIn m i.lctx, expectedType? := i.expectedType?.map (freezeExprIn m) }
  | .ofTacticInfo i => .ofTacticInfo { i with
      mctxBefore := frozenMCtx i.mctxBefore, goalsBefore := i.goalsBefore.map freezeMVarId,
      mctxAfter := frozenMCtx i.mctxAfter, goalsAfter := i.goalsAfter.map freezeMVarId }
  | .ofMacroExpansionInfo i => .ofMacroExpansionInfo { i with lctx := freezeLCtxIn m i.lctx }
  | .ofFieldInfo i => .ofFieldInfo { i with lctx := freezeLCtxIn m i.lctx, val := freezeExprIn m i.val }
  | .ofCompletionInfo c => .ofCompletionInfo <| match c with
    | .dot ti e? => .dot (freezeTermInfo m ti) (e?.map (freezeExprIn m))
    | .id stx id dot lctx e? => .id stx id dot (freezeLCtxIn m lctx) (e?.map (freezeExprIn m))
    | .dotId stx id lctx e? => .dotId stx id (freezeLCtxIn m lctx) (e?.map (freezeExprIn m))
    | .fieldId stx id lctx s => .fieldId stx id (freezeLCtxIn m lctx) s
    | c => c
  | .ofFVarAliasInfo i => .ofFVarAliasInfo { i with id := freezeFVarId i.id, baseId := freezeFVarId i.baseId }
  | .ofCustomInfo i => match i.value.get? Term.BodyInfo with
    | some b => Term.mkBodyInfo i.stx (b.value?.map (freezeExprIn m))
    | none => match i.value.get? InlayHint with
      | some h => .ofCustomInfo { i with value := freezeObject (.mk { h with lctx := freezeLCtxIn m h.lctx }) }
      | none => .ofCustomInfo { i with value := freezeObject i.value }
  | .ofUserWidgetInfo i => .ofUserWidgetInfo { i with props := freezeObject i.props }
  | .ofDelabTermInfo i => .ofDelabTermInfo { i with
      toTermInfo := freezeTermInfo m i.toTermInfo, mkDocString? := freezeObject i.mkDocString? }
  | i@(.ofCommandInfo _) | i@(.ofOptionInfo _) | i@(.ofErrorNameInfo _) | i@(.ofFieldRedeclInfo _)
  | i@(.ofChoiceInfo _) | i@(.ofChoiceResolutionInfo _) | i@(.ofDocInfo _) | i@(.ofDocElabInfo _) => i

def freezePartialContext (m : Option MetavarContext) : Elab.PartialContextInfo → Elab.PartialContextInfo
  | .commandCtx c => .commandCtx { c with mctx := frozenMCtx c.mctx }
  | .autoImplicitCtx xs => .autoImplicitCtx (xs.map (freezeExprIn m))
  | c => c

/-- `freezeInfoTree` of a tree whose terms are read in `mctx?`: each `commandCtx` gives its subtree its own. -/
partial def freezeInfoTreeIn (mctx? : Option MetavarContext) : Elab.InfoTree → Elab.InfoTree
  | .context c t =>
    let inner := match c with
      | .commandCtx ci => some ci.mctx
      | _ => mctx?
    .context (freezePartialContext mctx? c) (freezeInfoTreeIn inner t)
  | .node i cs => .node (freezeInfo mctx? i) (cs.map (freezeInfoTreeIn mctx?))
  | .hole m => .hole (freezeMVarId m)

def freezeInfoTree (t : Elab.InfoTree) : Elab.InfoTree :=
  freezeInfoTreeIn none t

/-- The trees `ts` with their holes filled in: hole `ids[i]` by `vals[i]` (`InfoTree.substitute`). -/
def substituteInfoTrees (ts : Array Elab.InfoTree) (ids : Array MVarId) (vals : Array Elab.InfoTree) : Array Elab.InfoTree :=
  let a : PersistentHashMap MVarId Elab.InfoTree := (ids.zip vals).foldl (fun m (i, t) => m.insert i t) {}
  ts.map (·.substitute a)

/-- Apply the ambiguous-open linter to an identifier and its resolved namespaces. -/
def lintOpenNamespace : Command.CommandElab := fun stx => do
  Linter.checkAmbiguousOpen ⟨stx[0]⟩ (stx[1].getArgs.toList.map Syntax.getId)

/-- Lean's `syntax` command elaborator (`elabSyntax`), which makes its parser declaration's command and elaborates it. -/
def elabSyntaxCommand : Command.CommandElab := fun stx =>
  discard <| Command.elabSyntax stx

private initialize frontendLintCommands : IO.Ref (Array Syntax) ← IO.mkRef #[]

@[noinline] private def runSyncLinter (log : IO.Ref (Array Linter.CodeQualityLogEntry))
    (stx : Syntax) (linter : Command.Linter) : Command.CommandElabM Unit := do
  let saved ← get
  try
    linter.run stx
  catch ex =>
    match ex with
    | .error ref msg => logException (.error ref m!"linter {.ofConstName linter.name} failed: {msg}")
    | .internal _ _ => logException ex
  finally
    let current ← get
    unless sameObject saved current do
      let newState := Linter.codeQualityLogExt.getState current.env
      set { saved with messages := current.messages, traceState := current.traceState }
      let oldSize := (Linter.codeQualityLogExt.getState saved.env).size
      if oldSize < newState.size then
        log.modify (· ++ newState.extract oldSize)

/-- The synchronous branch of Command.runLintersAsync. It keeps messages, traces and
code quality entries. Only the asynchronous branch publishes linter info trees. -/
private def runSyncLinters (stx : Syntax) : Command.CommandElabM Unit := do
  withoutModifyingEnv do
    let entries ← profileitM Exception "linting" (← getOptions) do
      withTraceNode `Elab.lint (fun _ => return m!"running linters") do
        let log ← IO.mkRef (#[] : Array Linter.CodeQualityLogEntry)
        let opts ← getOptionsUnrestricted
        let traced ← if opts.hasTrace then do
          pure ((← isTracingEnabledFor `Elab.lint) || trace.profiler.get opts)
        else pure false
        for linter in ← Command.lintersRef.get do
          if traced then
            withTraceNode `Elab.lint (fun _ => return m!"running linter: {.ofConstName linter.name}")
                (tag := linter.name.toString) do
              runSyncLinter log stx linter
          else
            runSyncLinter log stx linter
        log.get
    modify fun s => { s with codeQualityEntryTasks := s.codeQualityEntryTasks.push (.pure entries) }

/-- `is` with the holes `lazy` names filled once read (`elabAsync`'s `lazyAssignment` of its proof's trees). -/
def addLazyInfo (is : InfoState) (lazy : Array (MVarId × InfoTree)) : InfoState :=
  { is with lazyAssignment := lazy.foldl (fun a (m, t) => a.insert m (.pure t)) is.lazyAssignment }

/-- `elabCommandTopLevel` leaves linting to a guard that runs its own command. -/
def guardedCommand (stx : Syntax) : Bool :=
  (stx.find? (·.isOfKind ``Lean.guardMsgsCmd)).isSome

/-- Without an info trace or end-of-file tasks the only remaining frontend work
for a guarded command is collecting its syntax for the module linters. -/
def collectGuardedCommand (stx : Syntax) (opts : Options) (traces : List Name) : IO Bool := do
  if Parser.isTerminalCommand stx then return false
  let opts := traces.foldl (fun o c => o.setBool (`trace ++ c) true) opts
  if checkTraceOption (← inheritedTraceOptions.get) opts `Elab.info then return false
  frontendLintCommands.modify (·.push stx)
  return true

/-- Run the file frontend's linters with the completed command's messages and info trees, as `elabCommandTopLevel`
runs them (`runLintersAsync`, `runStatefulLintersAsync`): under `Elab.async` in snapshot tasks of the command's, which
run once its other snapshot tasks are done and put the info trees the linters made in a `LinterInfoGroup` node of the
command's tree; otherwise in place, the proof trees of the command's asynchronous theorems still the holes `lazy`
fills (`elabAsync`'s `lazyAssignment`). -/
def runFrontendLinters (s : FrameSpec) (stx : Syntax) (guarded : Bool) (trees : Array InfoTree) (lazy : Array (MVarId × InfoTree)) :
    IO (Option (Environment × Nat × Array InfoTree × Option (List Command.Scope))) := do
  let result ← runCommand s (fun stx => do
    if !Parser.isTerminalCommand stx then
      frontendLintCommands.modify (·.push stx)
    let old ← getInfoState
    modifyInfoState fun i => addLazyInfo { i with trees := trees.toPArray' } lazy
    -- The guard elaborator runs its own top-level command and collects its linter messages.
    let linted ← try
      unless guarded do
        unless (← read).suppressElabErrors do
          if Elab.async.get (← getOptions) then
            Command.runLintersAsync stx
          else
            runSyncLinters stx
        Command.runStatefulLintersAsync stx
        if Parser.isTerminalCommand stx then
          Command.runModuleLintersAsync (← frontendLintCommands.get)
      getInfoState
    finally
      modifyInfoState fun _ => old
    -- `runFrontend`: accumulate per-command capture tasks without leaking them into the next command's state,
    -- then merge them into the module's environment at end of file.
    frontendCodeQualityEntryTasks.modify (· ++ (← get).codeQualityEntryTasks)
    if Parser.isTerminalCommand stx then
      for task in ← frontendCodeQualityEntryTasks.get do
        modifyEnv fun env => Linter.codeQualityLogExt.modifyState env (· ++ task.get)
    -- `Language.Lean`'s report of the command's info tree under `trace.Elab.info`, after its messages, once the
    -- linters' trees are in it.
    if checkTraceOption (← inheritedTraceOptions.get) (← getOptions) `Elab.info then
      let fileName ← getFileName
      let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
      let currNamespace ← getCurrNamespace
      let openDecls ← getOpenDecls
      deferInfoReport do
        let some tree := linted.substituteLazy.get.trees[0]? | return none
        let .ok msg ← tree.format.toBaseIO | return none
        let data := MessageData.tagged `trace <| .trace { cls := `Elab.info } .nil #[msg]
        let data := MessageData.withNamingContext { currNamespace, openDecls } data
        return some { fileName, severity := .information, pos, data }) stx
  return result.map fun (env, _, infos, scopes) => (env, s.nextMacroScope, infos, scopes)

/-- The messages Lean's header processing logs once the imports of the module's header `header` are loaded
(`processHeaderCore`), in the module's environment `env` with the options `opts`: an import of a deprecated module
(`checkDeprecatedImports`) and a module name some operating system cannot have as a file name
(`checkModuleNamePortability`). Both are functions of the message log, which Lean runs outside any command: they run
in no frame and change nothing but the module's messages. -/
def runHeaderChecks (env : Environment) (opts : Options) (header : Syntax) : IO Unit := do
  let header : HeaderSyntax := ⟨header⟩
  let (fileName, fileMap) ← fileRef.get
  let inputCtx := Parser.mkInputContext fileMap.source fileName
  let initial ← currentMessages
  let messages := checkDeprecatedImports env header.imports opts inputCtx header.startPos initial
    (headerStx? := some header)
  let messages := checkModuleNamePortability env.mainModule inputCtx header.startPos messages
  commitMessages initial messages

/-- The file frontend's linter state at the start of a module's elaboration, as a `lean` process starts it. -/
def resetFrontendLinters (_ : Unit) : IO Unit := do
  frontendLintCommands.set #[]
  frontendLinterStates.set none
  frontendCodeQualityEntryTasks.set #[]

/-- The trees of `s`'s info state and `s` with them replaced by `ts`. -/
def commandInfoTrees (s : Command.State) : Array Elab.InfoTree := s.infoState.trees.toArray

def setCommandInfoTrees (s : Command.State) (ts : Array Elab.InfoTree) : Command.State :=
  { s with infoState := { s.infoState with trees := ts.toPArray' } }

/-- The metavariable context of native trees, whose terms have their metavariables instantiated. -/
def emptyMCtx (_ : Unit) : MetavarContext := {}

def parentDeclCtx (n : Name) : Elab.PartialContextInfo := .parentDeclCtx n

def autoImplicitCtx (xs : Array Expr) : Elab.PartialContextInfo := .autoImplicitCtx xs

/-- The first elaborator of syntax kind `kind` among the term (`cat` 0), command (1) or tactic (2) elaborators, the
one whose declaration an `ElabInfo` names. -/
def elaboratorOf (env : Environment) (cat : Nat) (kind : Name) : Name :=
  let first {γ} (a : KeyedDeclsAttribute γ) : Name :=
    (a.getEntries env kind).head?.map (·.declName) |>.getD .anonymous
  match cat with
  -- A term of a kind without term elaborators is elaborated as its macro expands it (`mkTermInfo decl`).
  | 0 => match first Term.termElabAttribute with
    | .anonymous => first macroAttribute
    | n => n
  | 1 => first Command.commandElabAttribute
  | _ => first Tactic.tacticElabAttribute

/-! Lean's exceptions and records for what the native implementations of Meta functions reject or record. -/

def throwUnknownFVarId (id : FVarId) : CoreM Unit := id.throwUnknown
def throwUnknownConst (n : Name) : CoreM Unit := throwUnknownConstant n
def throwIncorrectLevels (n : Name) (us : List Level) : MetaM Unit := throwIncorrectNumberOfLevels n us
def throwInterrupt : CoreM Unit := throwInterruptException
def throwHeartbeats (moduleName : String) (max : Nat) : CoreM Unit :=
  Core.throwMaxHeartbeat (.mkSimple moduleName) `maxHeartbeats max
def recordUnfoldAxiomOf (n : Name) : MetaM Unit := recordUnfoldAxiom n
/-- The warning `checkExponent` logs for an exponent the native implementation refused. -/
def warnExponent (n : Nat) : CoreM Unit := discard <| checkExponent n
/-- The warning `checkShiftLeft` logs for a left shift the native implementation refused. -/
def warnShiftLeft (a n : Nat) : CoreM Unit := discard <| checkShiftLeft a n

/-- `s` with `n` names drawn from its name generator, as Lean's implementation of an engine call would have. -/
def advanceNGen (s : Core.State) (n : Nat) : Core.State :=
  { s with ngen := { s.ngen with idx := s.ngen.idx + n } }

/-- `MetavarContext.mkBinding`'s `mkFreshBinderName`: `x` with the next macro scope of `s`. -/
def freshBinderName (ctx : Core.Context) (s : Core.State) : Name × Core.State :=
  (addMacroScope ctx.quotContext `x s.nextMacroScope, { s with nextMacroScope := s.nextMacroScope + 1 })

/-- `s` with the let variables `whnf` unfolded under `trackZetaDelta` added to `zetaDeltaFVarIds`. -/
def addZetaDeltaFVarIds (s : Meta.State) (ids : Array FVarId) : Meta.State :=
  { s with zetaDeltaFVarIds := ids.foldl (·.insert ·) s.zetaDeltaFVarIds }

/-- The declarations marked `@[cbv_opaque]`, the theorems of each function's `@[cbv_eval]` rules in
order, and the active simprocs with their phase (0 `pre`, 1 `eval`, 2 `post`) and discrimination keys. -/
def cbvData (env : Environment) : Array Name × Array (Name × Array Name) × Array (Name × Nat × Array DiscrTree.Key) :=
  let opaques := (Tactic.Cbv.cbvOpaqueExt.getState env).toArray
  let evalState := Tactic.Cbv.cbvEvalExt.getState env
  let eval := Id.run do
    let mut out : Array (Name × Array Name) := #[]
    for (f, es) in evalState.entries do
      out := out.push (f, es.filterMap (·.thm.declName))
    return out
  let s := Tactic.Cbv.cbvSimprocExtension.getState env
  let trees : Array (Nat × DiscrTree Tactic.Cbv.CbvSimprocEntry) := #[(0, s.pre), (1, s.eval), (2, s.post)]
  let procs := trees.foldl (init := (#[] : Array (Name × Nat × Array DiscrTree.Key))) fun acc (phase, t) =>
    t.values.foldl (init := acc) fun acc e =>
      if s.erased.contains e.declName then acc
      else acc.push (e.declName, phase, e.keys)
  (opaques, eval, procs)

/-!
## Normal form for jump arguments

Each join point uses one parameter order at its definition and every jump. The body's first
uses determine the order, with the type, borrow flag and ownership uses ordering parameters
used only for reference counting. Equal slots are ordered by their input columns across all
jumps. The compiler's `JoinPointContextExtender` collects free variables in a map keyed by
`FVarId`, so its order depends on the hashes of fresh compiler names.

At a jump, a terminal run of unboxes and their attached reference-count operations can move
as groups keyed by input. Every cast result must be a jump argument, and each distinct input
must already be bound outside the run. Order groups by the first jump slot they produce and
keep the casts and ownership operations within a group in their original order. A repeated
input must be released after its last cast. When a run contains ownership operations, the
first operation attached to each group must release an owned reference. An ownership operation
outside a cast group, or any other instruction, is a barrier between groups.

After assigning local IDs, order contiguous increments and contiguous releases by variable.
A release is a decrement or `del`, which frees a unique cell without releasing its fields.
Keep every operation's kind, count and flags, and keep their order for each variable. An
increment or any other non-release instruction ends a release run.
-/

namespace IRCanon
open Lean.IR

/-- Each variable used so far, by index, with the position of its first use. -/
private abbrev Uses := Std.HashMap Nat Nat

private def useVar (acc : Uses) (x : VarId) : Uses := acc.insertIfNew x.idx acc.size

private def useArg (acc : Uses) : Arg → Uses
  | .var x => useVar acc x
  | .erased => acc

private def usesExpr (acc : Uses) : IR.Expr → Uses
  | .ctor _ ys | .fap _ ys | .pap _ ys => ys.foldl useArg acc
  | .reuse x _ _ ys | .ap x ys => ys.foldl useArg (useVar acc x)
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => useVar acc x
  | .lit _ => acc

private abbrev RcOnlySlots := Std.HashMap JoinPointId (Array Bool)

/-- The variables used outside ownership instructions (and outside ownership-only join-point
argument slots listed in `rcOnly`), in first-use order. -/
private partial def usesBody (acc : Uses) (b : FnBody) (rcOnly : RcOnlySlots := {}) : Uses :=
  match b with
  | .vdecl _ _ e b => usesBody (usesExpr acc e) b rcOnly
  | .jdecl _ _ v b => usesBody (usesBody acc v rcOnly) b rcOnly
  | .set x _ y b => usesBody (useArg (useVar acc x) y) b rcOnly
  | .setTag x _ b => usesBody (useVar acc x) b rcOnly
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => usesBody acc b rcOnly
  | .uset x _ y b | .sset x _ _ y _ b => usesBody (useVar (useVar acc x) y) b rcOnly
  | .case _ x _ cs => cs.foldl (init := useVar acc x) fun acc c => match c with
    | .ctor _ b | .default b => usesBody acc b rcOnly
  | .ret a => useArg acc a
  | .jmp j ys =>
    match rcOnly[j]? with
    | some mask =>
      (Array.range ys.size).foldl (init := acc) fun acc i =>
        if mask.getD i false then acc else useArg acc ys[i]!
    | none => ys.foldl useArg acc
  | .unreachable => acc

private inductive OwnershipKind where
  | inc | dec | del
  deriving BEq, Ord

private abbrev RCUses := Std.HashMap Nat (List (Nat × OwnershipKind × Nat × Bool × Bool))

/-- Record the runs of ownership instructions that use each parameter, including each
operation's kind, count and flags. The run index is independent of the order
of the operations within the run. -/
private partial def rcUses (track : Nat → Bool) (b : FnBody) (previous : Option Bool := none) :
    StateM (Nat × RCUses) Unit := do
  match b with
  | .inc x n c p b => visit .inc x n c p b
  | .dec x n c p b => visit .dec x n c p b
  | .del x b => visit .del x 0 false false b
  | .jdecl _ _ v b =>
    rcUses track v
    rcUses track b
  | .case _ _ _ alts => alts.forM fun alt => rcUses track alt.body
  | b => unless b.isTerminal do rcUses track b.body
where
  visit (kind : OwnershipKind) (x : VarId) (n : Nat) (c p : Bool) (next : FnBody) : StateM (Nat × RCUses) Unit := do
    let (run, uses) ← get
    let increment := kind == .inc
    let run := if previous == some increment then run else run + 1
    let uses := if track x.idx then uses.insert x.idx ((run, kind, n, c, p) :: (uses[x.idx]?.getD [])) else uses
    set (run, uses)
    rcUses track next (some increment)

section
attribute [local instance] lexOrd

private def paramOrder (rcOnly : RcOnlySlots) (xs : Array Param) (v : FnBody) : Array Nat × Array Bool :=
  let uses := usesBody {} v rcOnly
  let indices := Array.range xs.size
  let order :=
    if xs.all (fun p => uses.contains p.x.idx) then
      indices.qsort fun i j => uses[xs[i]!.x.idx]! < uses[xs[j]!.x.idx]!
    else
      let rawUses := if rcOnly.isEmpty then uses else usesBody {} v {}
      let rcParams : Std.HashSet Nat := xs.foldl (init := {}) fun acc p =>
        if uses.contains p.x.idx then acc else acc.insert p.x.idx
      let refs := ((rcUses rcParams.contains v).run (0, {})).2.2
      let used := indices.filter fun i => rawUses.contains xs[i]!.x.idx || refs.contains xs[i]!.x.idx
      let keys := xs.map fun p =>
        match uses[p.x.idx]? with
        | some first => (first, 0, false, [])
        | none => (uses.size, p.ty.ctorIdx, p.borrow, refs[p.x.idx]?.getD [])
      used.qsort fun i j => compare keys[i]! keys[j]! == .lt
  let mask := order.map fun i => !uses.contains xs[i]!.x.idx
  (order, mask)

end

private structure JumpRefcount where
  input : VarId
  count : Nat
  check : Bool
  persistent : Bool
  increment : Bool

private def JumpRefcount.attach (op : JumpRefcount) (b : FnBody) : FnBody :=
  if op.increment then .inc op.input op.count op.check op.persistent b
  else .dec op.input op.count op.check op.persistent b

private def jumpRefcount? : FnBody → Option (JumpRefcount × FnBody)
  | .inc x n c p b => some (⟨x, n, c, p, true⟩, b)
  | .dec x n c p b => some (⟨x, n, c, p, false⟩, b)
  | _ => none

private structure JumpCast where
  output : VarId
  type : IRType
  input : VarId
  refs : Array JumpRefcount
  deriving Inhabited

private inductive JumpPreparation where
  | cast (cast : JumpCast)
  | refcount (op : JumpRefcount)

private def JumpPreparation.attach (op : JumpPreparation) (b : FnBody) : FnBody :=
  match op with
  | .cast c => .vdecl c.output c.type (.unbox c.input) (c.refs.foldr JumpRefcount.attach b)
  | .refcount rc => rc.attach b

private partial def takeCastRefs (x : VarId) (b : FnBody) (ops : Array JumpRefcount := #[]) :
    Array JumpRefcount × FnBody :=
  match jumpRefcount? b with
  | some (op, rest) => if op.input == x then takeCastRefs x rest (ops.push op) else (ops, b)
  | none => (ops, b)

private partial def takeJumpPreparation (b : FnBody) (ops : Array JumpPreparation := #[]) :
    Array JumpPreparation × FnBody :=
  match b with
  | .vdecl y t (.unbox x) rest =>
    let (refs, rest) := takeCastRefs x rest
    takeJumpPreparation rest (ops.push (.cast ⟨y, t, x, refs⟩))
  | b => match jumpRefcount? b with
    | some (op, rest) => takeJumpPreparation rest (ops.push (.refcount op))
    | none => (ops, b)

private def jumpArgPositions (args : Array Arg) : Uses := Id.run do
  let mut positions := {}
  for i in [:args.size] do
    if let .var x := args[i]! then
      positions := positions.insertIfNew x.idx i
  return positions

private def orderJumpInputs (before after : Uses) (casts : Array JumpCast) :
    Array JumpCast := Id.run do
  if casts.size < 2 then return casts
  let touchesRefs := casts.any fun c => !c.refs.isEmpty
  let mut byInput : Std.HashMap Nat (Array JumpCast) := {}
  for c in casts do
    if !before.contains c.output.idx || !after.contains c.output.idx || before.contains c.input.idx then
      return casts
    byInput := byInput.insert c.input.idx ((byInput[c.input.idx]?.getD #[]).push c)
  let mut ordered : Array (Nat × Array JumpCast) := #[]
  for (_, group) in byInput do
    if touchesRefs then
      let some first := group.findSome? (·.refs[0]?) | return casts
      if first.increment || first.count == 0 then return casts
    let position := group.foldl (init := after[group[0]!.output.idx]!) fun i c => min i after[c.output.idx]!
    ordered := ordered.push (position, group)
  return (ordered.qsort fun a b => a.1 < b.1).foldl (fun acc (_, group) => acc ++ group) #[]

private def normalizeJumpPreparation (ops : Array JumpPreparation) (before after : Array Arg) :
    Array JumpPreparation := Id.run do
  let before := jumpArgPositions before
  let after := jumpArgPositions after
  let mut result := #[]
  let mut casts := #[]
  let mut released : Std.HashSet Nat := {}
  for op in ops do
    match op with
    | .cast c =>
      if released.contains c.input.idx then return ops
      if c.refs.any (!·.increment) then released := released.insert c.input.idx
      casts := casts.push c
    | .refcount rc =>
      if !rc.increment then released := released.insert rc.input.idx
      result := (result ++ (orderJumpInputs before after casts).map JumpPreparation.cast).push op
      casts := #[]
  return result ++ (orderJumpInputs before after casts).map JumpPreparation.cast

/-- Apply the chosen order to a join point's parameters and all the jumps in its scope. -/
private partial def canonBody (orderFor : RcOnlySlots → JoinPointId → Array Param → FnBody → Option (Array Nat × Array Bool))
    (perms : Std.HashMap JoinPointId (Array Nat)) (rcOnly : RcOnlySlots := {}) : FnBody → FnBody
  | .jdecl j xs v b =>
    let v := canonBody orderFor perms rcOnly v
    match orderFor rcOnly j xs v with
    | some (order, mask) =>
      let rcOnly' := if mask.any id then rcOnly.insert j mask else rcOnly
      .jdecl j (order.map (xs[·]!)) v (canonBody orderFor (perms.insert j order) rcOnly' b)
    | none => .jdecl j xs v (canonBody orderFor perms rcOnly b)
  | .jmp j ys => match perms[j]? with
    | some order => .jmp j (order.map (ys[·]!))
    | none => .jmp j ys
  | b@(.vdecl _ _ (.unbox _) _) =>
    let (ops, rest) := takeJumpPreparation b
    let tail := canonBody orderFor perms rcOnly rest
    let ops := match rest, tail with
      | .jmp _ before, .jmp _ after => normalizeJumpPreparation ops before after
      | _, _ => ops
    ops.foldr JumpPreparation.attach tail
  | .vdecl x t e b => .vdecl x t e (canonBody orderFor perms rcOnly b)
  | .set x i y b => .set x i y (canonBody orderFor perms rcOnly b)
  | .setTag x i b => .setTag x i (canonBody orderFor perms rcOnly b)
  | .uset x i y b => .uset x i y (canonBody orderFor perms rcOnly b)
  | .sset x i o y t b => .sset x i o y t (canonBody orderFor perms rcOnly b)
  | .inc x n c p b => .inc x n c p (canonBody orderFor perms rcOnly b)
  | .dec x n c p b => .dec x n c p (canonBody orderFor perms rcOnly b)
  | .del x b => .del x (canonBody orderFor perms rcOnly b)
  | .case tid x t cs => .case tid x t (cs.map fun c => match c with
    | .ctor i b => .ctor i (canonBody orderFor perms rcOnly b)
    | .default b => .default (canonBody orderFor perms rcOnly b))
  | b => b

private structure JoinTies where
  size : Nat
  groups : Array (Nat × Nat)
  jumps : Array (Array Arg) := #[]

/-- Contiguous ownership-only slots tied by `paramOrder`. -/
private def tiedParams (rcOnly : RcOnlySlots) (xs : Array Param) (v : FnBody) : Array (Nat × Nat) × Array Bool := Id.run do
  let uses := usesBody {} v rcOnly
  let mask := xs.map fun p => !uses.contains p.x.idx
  if xs.size < 2 then return (#[], mask)
  let tracked : Std.HashSet Nat := xs.foldl (init := {}) fun acc p =>
    if uses.contains p.x.idx then acc else acc.insert p.x.idx
  if tracked.size < 2 then return (#[], mask)
  let refs := ((rcUses tracked.contains v).run (0, {})).2.2
  let mut groups := #[]
  let mut start := 0
  for stop in [1:xs.size + 1] do
    let p := xs[start]!
    let q := xs[stop]?.getD p
    if stop == xs.size || !tracked.contains p.x.idx || !tracked.contains q.x.idx ||
        p.ty != q.ty || p.borrow != q.borrow || refs[p.x.idx]? != refs[q.x.idx]? then
      if stop > start + 1 then groups := groups.push (start, stop)
      start := stop
  return (groups, mask)

private partial def collectJoinTies (b : FnBody) (rcOnly : RcOnlySlots := {}) : StateM (Std.HashMap JoinPointId JoinTies) Unit := do
  match b with
  | .jdecl j xs v b =>
    let (groups, mask) := tiedParams rcOnly xs v
    unless groups.isEmpty do modify (·.insert j { size := xs.size, groups })
    collectJoinTies v rcOnly
    let rcOnly' := if mask.any id then rcOnly.insert j mask else rcOnly
    collectJoinTies b rcOnly'
  | .jmp j ys => modify (·.modify j fun t => { t with jumps := t.jumps.push ys })
  | .case _ _ _ alts => alts.forM fun a => collectJoinTies a.body rcOnly
  | b => unless b.isTerminal do collectJoinTies b.body rcOnly

private def argOrder : Arg → Nat
  | .erased => 0
  | .var x => x.idx + 1

/-- Break ties by the argument columns across all jumps. The normalized variable IDs rank
arguments by binding position. Comparing whole columns chooses one permutation for the join,
including when two slots pass the same argument in the first jump. -/
private def JoinTies.order (ties : JoinTies) : Array Nat := Id.run do
  let mut order := Array.range ties.size
  for (start, stop) in ties.groups do
    let slots := (Array.range (stop - start)).map (· + start)
    let ordered := slots.qsort fun i j => Id.run do
      for args in ties.jumps do
        let a := argOrder args[i]!
        let b := argOrder args[j]!
        if a != b then return a < b
      return i < j
    for i in [:ordered.size] do
      order := order.set! (start + i) ordered[i]!
  return order

/-- Normalize IR `VarId` and `JoinPointId` namespaces separately so a join-point index never
shadows a parameter or local variable of the same numeric index. -/
private abbrev NormM := ReaderT (Std.HashMap Nat Nat × Std.HashMap Nat Nat) (StateM Nat)

private def normFresh : NormM Nat :=
  modifyGet fun n => (n, n + 1)

private def normVar (x : VarId) : NormM VarId := do
  return ⟨(← read).1.getD x.idx x.idx⟩

private def normJP (j : JoinPointId) : NormM JoinPointId := do
  return ⟨(← read).2.getD j.idx j.idx⟩

private def normArg : Arg → NormM Arg
  | .var x => return .var (← normVar x)
  | .erased => return .erased

private def normArgs (as : Array Arg) : NormM (Array Arg) :=
  as.mapM normArg

private def normExpr : IR.Expr → NormM IR.Expr
  | .ctor i ys => return .ctor i (← normArgs ys)
  | .reset n x => return .reset n (← normVar x)
  | .reuse x i u ys => return .reuse (← normVar x) i u (← normArgs ys)
  | .proj i x => return .proj i (← normVar x)
  | .uproj i x => return .uproj i (← normVar x)
  | .sproj n o x => return .sproj n o (← normVar x)
  | .fap c ys => return .fap c (← normArgs ys)
  | .pap c ys => return .pap c (← normArgs ys)
  | .ap x ys => return .ap (← normVar x) (← normArgs ys)
  | .box t x => return .box t (← normVar x)
  | .unbox x => return .unbox (← normVar x)
  | .isShared x => return .isShared (← normVar x)
  | e@(.lit _) => return e

private def withNormParams (ps : Array Param) (k : Array Param → NormM α) : NormM α := do
  let (vm, jm) ← read
  let mut vm := vm
  let mut ps' := Array.mkEmpty ps.size
  for p in ps do
    let n ← normFresh
    vm := vm.insert p.x.idx n
    ps' := ps'.push { p with x := ⟨n⟩ }
  withReader (fun _ => (vm, jm)) (k ps')

private partial def normFnBody : FnBody → NormM FnBody
  | .vdecl x t v b => do
    let v ← normExpr v
    let n ← normFresh
    let b ← withReader (fun (vm, jm) => (vm.insert x.idx n, jm)) (normFnBody b)
    return .vdecl ⟨n⟩ t v b
  | .jdecl j ys v b => do
    let (ys, v) ← withNormParams ys fun ys => return (ys, ← normFnBody v)
    let n ← normFresh
    let b ← withReader (fun (vm, jm) => (vm, jm.insert j.idx n)) (normFnBody b)
    return .jdecl ⟨n⟩ ys v b
  | .set x i y b => return .set (← normVar x) i (← normArg y) (← normFnBody b)
  | .uset x i y b => return .uset (← normVar x) i (← normVar y) (← normFnBody b)
  | .sset x i o y t b => return .sset (← normVar x) i o (← normVar y) t (← normFnBody b)
  | .setTag x i b => return .setTag (← normVar x) i (← normFnBody b)
  | .inc x n c p b => return .inc (← normVar x) n c p (← normFnBody b)
  | .dec x n c p b => return .dec (← normVar x) n c p (← normFnBody b)
  | .del x b => return .del (← normVar x) (← normFnBody b)
  | .case tid x t cs => return .case tid (← normVar x) t (← cs.mapM fun c => c.modifyBodyM normFnBody)
  | .jmp j ys => return .jmp (← normJP j) (← normArgs ys)
  | .ret x => return .ret (← normArg x)
  | .unreachable => return .unreachable

private def normalizeDeclIds : IR.Decl → IR.Decl
  | .fdecl f xs ty b info =>
    let (xs', b') := ((withNormParams xs fun xs' => return (xs', ← normFnBody b)).run ({}, {})).run' 1
    .fdecl f xs' ty b' info
  | d => d

private def orderTiedJoins (d : IR.Decl) : IR.Decl :=
  match d with
  | .fdecl f xs ty b info =>
    let ties := (collectJoinTies b |>.run {}).2
    let orders := ties.fold (init := ({} : Std.HashMap JoinPointId (Array Nat))) fun acc j t =>
      let order := t.order
      if order == Array.range t.size then acc else acc.insert j order
    if orders.isEmpty then d
    else normalizeDeclIds (.fdecl f xs ty (canonBody (fun _ j _ _ => orders[j]?.map (·, #[])) {} {} b) info)
  | _ => d

private def ownershipRun (increment : Bool) (ops : Array (Nat × Nat × FnBody)) :
    FnBody → Array (Nat × Nat × FnBody) × FnBody
  | op@(.inc x _ _ _ tail) =>
    if increment then ownershipRun increment (ops.push (x.idx, ops.size, op)) tail else (ops, op)
  | op@(.dec x _ _ _ tail) | op@(.del x tail) =>
    if increment then (ops, op) else ownershipRun increment (ops.push (x.idx, ops.size, op)) tail
  | tail => (ops, tail)

private partial def normalizeOwnershipRuns : FnBody → FnBody
  | b@(.inc ..) | b@(.dec ..) | b@(.del ..) =>
    let (ops, rest) := ownershipRun (b matches .inc ..) #[] b
    let ops := ops.qsort fun (x, i, _) (y, j, _) => x < y || (x == y && i < j)
    ops.foldr (fun (_, _, op) tail => op.setBody tail) (normalizeOwnershipRuns rest)
  | .jdecl j xs v b => .jdecl j xs (normalizeOwnershipRuns v) (normalizeOwnershipRuns b)
  | .vdecl x t e b => .vdecl x t e (normalizeOwnershipRuns b)
  | .set x i y b => .set x i y (normalizeOwnershipRuns b)
  | .setTag x i b => .setTag x i (normalizeOwnershipRuns b)
  | .uset x i y b => .uset x i y (normalizeOwnershipRuns b)
  | .sset x i o y t b => .sset x i o y t (normalizeOwnershipRuns b)
  | .case tid x t cs => .case tid x t (cs.map fun c => match c with
    | .ctor i b => .ctor i (normalizeOwnershipRuns b)
    | .default b => .default (normalizeOwnershipRuns b))
  | b => b

private def canonParams (params : Array Param) : Array Param :=
  params.mapIdx fun i param => { param with x := ⟨i + 1⟩ }

private def normalizeArgumentSchedule (d : IR.Decl) : IR.Decl :=
  match d with
  | .fdecl f xs ty b info =>
    let b := canonBody (fun rcOnly _ xs v => some (paramOrder rcOnly xs v)) {} {} b
    let normalized := normalizeDeclIds (IR.Decl.fdecl f xs ty b info)
    match orderTiedJoins normalized with
    | .fdecl f xs ty b info => .fdecl f (canonParams xs) ty (normalizeOwnershipRuns b) info
    | d => d
  | .extern f xs ty ext => .extern f (canonParams xs) ty ext

end IRCanon

/-- Put `d` in the IR comparator's jump-argument normal form. -/
def canonIRDecl (d : IR.Decl) : IR.Decl :=
  IRCanon.normalizeArgumentSchedule d

namespace IRCanon
open Lean.IR

private abbrev ClosureOrders := Std.HashMap Name (Array Nat)

private partial def directCalls (b : FnBody) (calls : Array (Name × Nat)) :
    Array (Name × Nat) :=
  match b with
  | .vdecl _ _ (.fap f args) b | .vdecl _ _ (.pap f args) b =>
    directCalls b (calls.push (f, args.size))
  | .jdecl _ _ v b => directCalls b (directCalls v calls)
  | .case _ _ _ alts => alts.foldl (fun calls alt => directCalls alt.body calls) calls
  | b => if b.isTerminal then calls else directCalls b.body calls

private def permutePrefix (order : Array Nat) (args : Array α) : Array α :=
  if order.isEmpty then args
  else args.mapIdx fun i arg => (order[i]?.bind fun j => args[j]?).getD arg

private partial def reorderClosureCalls (orders : ClosureOrders) (b : FnBody) : FnBody :=
  let reorder (f : Name) (args : Array Arg) :=
    match orders[f]? with
    | some order => permutePrefix order args
    | none => args
  match b with
  | .vdecl x ty (.fap f args) b => .vdecl x ty (.fap f (reorder f args)) (reorderClosureCalls orders b)
  | .vdecl x ty (.pap f args) b => .vdecl x ty (.pap f (reorder f args)) (reorderClosureCalls orders b)
  | .jdecl j xs v b => .jdecl j xs (reorderClosureCalls orders v) (reorderClosureCalls orders b)
  | .case t x ty alts => .case t x ty (alts.map (·.modifyBody (reorderClosureCalls orders)))
  | b => if b.isTerminal then b else b.setBody (reorderClosureCalls orders b.body)

private partial def closureOrder (bodies : Std.HashMap Name Decl) (bounds : Std.HashMap Name Nat)
    (active : Std.HashSet Name) (f : Name) : StateM ClosureOrders Unit := do
  let some bound := bounds[f]? | return ()
  if bound < 2 || active.contains f || (← get).contains f then return ()
  let .fdecl _ _ _ body _ := bodies[f]! | return ()
  let active := active.insert f
  for (callee, _) in directCalls body #[] do
    closureOrder bodies bounds active callee
  let reordered := bodies[f]!.updateBody! (reorderClosureCalls (← get) body)
  let .fdecl _ params _ body _ := canonIRDecl reordered | return ()
  let uses := usesBody {} body
  -- Keep unused and reference-count-only parameters in their existing slots.
  let identity := Array.range bound
  let slots := identity.filter fun i => uses.contains params[i]!.x.idx
  let sorted := slots.qsort fun i j => uses[params[i]!.x.idx]! < uses[params[j]!.x.idx]!
  let order := if slots == sorted then #[] else
    (slots.zip sorted).foldl (fun order (i, j) => order.set! i j) identity
  modify (·.insert f order)

end IRCanon

/-- Normalize the captured prefixes of compiler-generated, module-local functions in `eligible`.
The first `JoinPointContextExtender` pass precedes lambda lifting. A lifted function can
therefore inherit the hash order of fresh `FVarId`s when its free variables are collected
from jump arguments. Only slots supplied at every direct reference can move. The
paired function's remaining parameters keep their positions, and each parameter
carries its type and borrow flag through the permutation. -/
def canonIRClosures (decls : Array IR.Decl) (eligible : Array Name) : Array IR.Decl := Id.run do
  let bodies := decls.foldl (fun (map : Std.HashMap Name IR.Decl) d => map.insert d.name d) {}
  let mut bounds : Std.HashMap Name Nat := {}
  for f in eligible do
    if let some d := bodies[f]? then
      bounds := bounds.insert f d.params.size
  let mut referenced : Std.HashSet Name := {}
  for d in decls do
    if let .fdecl _ _ _ body _ := d then
      for (f, arity) in IRCanon.directCalls body #[] do
        if let some bound := bounds[f]? then
          bounds := bounds.insert f (min bound arity)
          referenced := referenced.insert f
  bounds := bounds.filter fun f _ => referenced.contains f
  let orders := (eligible.forM (IRCanon.closureOrder bodies bounds {}) |>.run {}).2
  return decls.map fun d =>
    match d with
    | .fdecl f xs ty b info =>
      let b := IRCanon.reorderClosureCalls orders b
      let xs := IRCanon.permutePrefix (orders[f]?.getD #[]) xs
      canonIRDecl (.fdecl f xs ty b info)
    | d => canonIRDecl d

/-! ## Records of a module known from its stock `.olean`

`stockModuleRecords` makes the records of a module that leap did not build: those `TermElab.exportMeta` writes for it,
in its order, from the module's data at each olean level, as an environment that imports the module answers them. The
lane's environment has the module's imports, their initializers run, and the module's constants, without any of its
extension entries: each extension's entries of the module are read from its data at their imported entry type, and
every lookup of a declaration of the module goes to them, as stock's lookups of an imported module do. -/

def optName : Option Name → Json
  | some n => nameToJson n
  | none => Json.null

/-- Extension `ext`'s entries in module data `d`, matching `ext`'s exact registered name. -/
unsafe def stockEntries (α : Type) (d : ModuleData) (ext : Name) : Array α :=
  match d.entries.find? fun (n, _) => n == ext with
  | some (_, es) => es.map fun e => unsafeCast e
  | none => #[]

/-- The constants and functions LCNF code `code` names, into `s` (as `LCNF.Visibility`'s `collectUsedDecls`). -/
partial def lcnfUses (code : Compiler.LCNF.Code pu) (s : NameSet) : NameSet :=
  match code with
  | .let decl k => lcnfUses k <| match decl.value with
    | .const n .. | .fap n .. | .pap n .. => s.insert n
    | _ => s
  | .jp decl k | .fun decl k _ => lcnfUses decl.value <| lcnfUses k s
  | .cases c => c.alts.foldl (init := s) fun s alt =>
    match alt with
    | .default k | .alt _ _ k _ | .ctorAlt _ k _ => lcnfUses k s
  | _ => s

/-- The constants and functions a stock module's compiler data names, which leap's compiler takes when it compiles an
importer: first those of the LCNF bodies it exports (`baseExt`'s and `monoExt`'s entries), which an importer inlines,
and its specialisations (`specCacheExt`'s entries' names); then the constants of its specialisation cache's keys, which
an importer's specialisation matches its own against (`ToExpr`'s encoding, whose markers, `cases` and the like, are no
declarations). `d` is its private part's data. -/
unsafe def stockCompilerUses (d : ModuleData) : Array Name × Array Name := Id.run do
  let mut uses : NameSet := {}
  let mut keys : NameSet := {}
  for ext in [Compiler.LCNF.baseExt.name, Compiler.LCNF.monoExt.name] do
    for decl in stockEntries (Compiler.LCNF.Decl .pure) d ext do
      if let .code c := decl.value then uses := lcnfUses c uses
  for e in stockEntries Compiler.LCNF.Specialize.CacheEntry d specCacheExtName do
    uses := uses.insert e.declName
    keys := e.key.getUsedConstants.foldl (·.insert ·) keys
  return (uses.toArray, keys.toArray)

/-- The names of the IR declarations of a stock module's IR data `d` (`declMapExt`'s entries). -/
unsafe def irNames (d : ModuleData) : Array Name :=
  (stockEntries IR.Decl d IR.declMapExt.name).map (·.name)

/-- Of each function of `names`, the interface ([`irSig`]) and reduced-arity positions ([`irVia`]) of its declaration
in a stock module's IR data `d`, whose `declMapExt` entries are sorted by name; none when it has none. -/
unsafe def irHeadsAt (d : ModuleData) (names : Array Name) : Array (Option (String × Option String)) :=
  let decls := stockEntries IR.Decl d IR.declMapExt.name
  names.map fun n =>
    (decls.binSearch (IR.Decl.extern n #[] default default) (fun a b => Name.quickLt a.name b.name)).map fun d =>
      (irSig d, irVia d)

/-- A module known from its stock `.olean`: the lane's environment, and the module's data at the private level, which
an environment that imports it outside the module system holds, and its constants' names. -/
structure StockModule where
  env : Environment
  data : ModuleData
  names : NameSet
  /-- The module's constants as its data has them: their terms keep the metadata (`no_index`) the lane's store drops. -/
  constants : Std.HashMap Name ConstantInfo

namespace StockModule

/-- Whether tag extension `ext` (a `TagDeclarationExtension` or a `TagAttribute`'s) tags the module's `n`. -/
unsafe def tagged (m : StockModule) (ext n : Name) : Bool :=
  (stockEntries Name m.data ext).binSearchContains n Name.quickLt

/-- Map extension `ext`'s (a `MapDeclarationExtension`'s) value of the module's `n`. -/
unsafe def find? {α} [Inhabited α] (m : StockModule) (ext n : Name) : Option α :=
  ((stockEntries (Name × α) m.data ext).binSearch (n, default) fun a b => Name.quickLt a.1 b.1).map (·.2)

/-- `getStructureInfo?`: the module's structure, or one of its imports'. -/
unsafe def structureInfo? (m : StockModule) (n : Name) : Option StructureInfo :=
  (stockEntries StructureInfo m.data structureExtName).binSearch { structName := n } StructureInfo.lt
    <|> getStructureInfo? m.env n

/-- Whether the module or its imports have the constant `n`. -/
def contains (m : StockModule) (n : Name) : Bool :=
  m.names.contains n || m.env.contains n

/-- `getFnForFieldUsing?`: the auxiliary definition `mkName` names for the structure's field, when it exists. -/
unsafe def fnForField? (m : StockModule) (mkName : Name → Name) (structName fieldName : Name) : Option Name :=
  let field := (m.structureInfo? structName).bind fun info =>
    info.fieldInfo.binSearch { fieldName, projFn := default, subobject? := none, binderInfo := default } StructureFieldInfo.lt
  let defFn := match field with
    | some fi => mkName fi.projFn
    | none => mkName (structName ++ fieldName)
  if m.contains defFn then some defFn else none

/-- `getStructureResolutionOrder`: the C3 linearization `computeStructureResolutionOrder (relaxed := true)` makes. -/
unsafe def resolutionOrder (m : StockModule) (n : Name) : StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some order := (← get)[n]? then return order
  let parents := ((m.structureInfo? n).map (·.parentInfo)).getD #[] |>.map (·.structName)
  let parentOrders ← parents.mapM m.resolutionOrder
  let mut resOrders := (#[parents] ++ parentOrders).filter (!·.isEmpty)
  let mut order := #[n]
  while !resOrders.isEmpty do
    let name := select resOrders
    order := order.push name
    resOrders := resOrders.map (·.filter (· != name)) |>.filter (!·.isEmpty)
  modify (·.insert n order)
  return order
where
  /-- `mergeStructureResolutionOrders.selectParent`'s parent. -/
  select (resOrders : Array (Array Name)) : Name := Id.run do
    for n' in [0:resOrders.size] do
      let hi := resOrders.size - n'
      for i in [0:hi] do
        let parent := resOrders[i]![0]!
        let consistent (r : Array Name) := (r.extract 1 r.size).all (· != parent)
        if (resOrders.extract 0 i).all consistent && (resOrders.extract (i + 1) hi).all consistent then
          return parent
    return resOrders[0]![0]!

end StockModule

/-- The keys of the simp theorems `mkSimpTheoremFromConst t.name (inv := inv)` makes of the theorem `t`, from its statement
`t.type` (the auxiliary lemmas' statements are the ones `preprocess` makes of it). -/
def stockSimpKeys (t : TheoremVal) (inv : Bool) : MetaM (Array (Array DiscrTree.Key)) :=
  withSimpGlobalConfig do
    unless (← isProp t.type) do
      throwError "Invalid simp theorem: Expected a proposition, but found{indentExpr t.type}"
    if inv || (← shouldPreprocess t.type) then
      -- The keys are the statement's: a hypothesis of it stands for the theorem, which the environment may lack (a
      -- private auxiliary lemma of the module's).
      withLocalDeclD `h t.type fun h => do
        (← preprocess h t.type inv (isGlobal := true)).toArray.mapM fun (_, type) =>
          return (← mkSimpTheoremKeys type (noIndexAtArgs := false)).1
    else
      return #[(← mkSimpTheoremKeys t.type (noIndexAtArgs := false)).1]

/-- `TermElab.emitConstant` of the module's constant `n`. -/
unsafe def stockConstantRecords (m : StockModule) (emit : List (String × Json) → IO Unit) (n : Name) : CoreM Unit := do
  let j := nameToJson n
  let status := (m.find? (α := ReducibilityStatus) reducibilityCoreExt.name n).getD .semireducible
  if status != .semireducible then
    emit [("reducibility", j), ("status", reducibilityToString status), ("scope", Json.null)]
  if let some info := (stockEntries StructureInfo m.data structureExtName).binSearch { structName := n } StructureInfo.lt then
    let default? f := m.fnForField? mkDefaultFnOfProjFn n f
    let fields := info.fieldNames.filterMap fun f =>
      info.fieldInfo.binSearch { fieldName := f, projFn := default, subobject? := none, binderInfo := default }
        StructureFieldInfo.lt |>.map fun fi =>
      Json.mkObj [("name", nameToJson f), ("projFn", nameToJson fi.projFn),
        ("subobject", optName fi.subobject?), ("binderInfo", binderInfoToString fi.binderInfo),
        ("default", optName (default? f)),
        ("inheritedDefault", optName (((default? f) <|> m.fnForField? mkInheritedDefaultFnOfProjFn n f).filter
          (some · != default? f))),
        ("autoParam", optName (m.fnForField? mkAutoParamFnOfProjFn n f))]
    let parents := info.parentInfo.map fun p => Json.mkObj [("structName", nameToJson p.structName),
      ("subobject", p.subobject), ("projFn", nameToJson p.projFn)]
    let order := (m.resolutionOrder n).run' {}
    emit [("structure", j), ("fieldNames", Json.arr (info.fieldNames.map nameToJson)),
      ("fields", Json.arr fields), ("parents", Json.arr parents),
      ("resolutionOrder", Json.arr (order.map nameToJson))]
  if let some p := m.find? (α := AuxParentProjectionInfo) auxParentProjInfoExt.name n then
    emit [("auxParentProjection", j), ("nparams", p.numParams), ("fromClass", p.fromClass)]
  if let some p := m.find? (α := ProjectionFunctionInfo) projectionFnInfoExt.name n then
    emit [("projection", j), ("ctor", nameToJson p.ctorName), ("nparams", p.numParams),
      ("i", p.i), ("fromClass", p.fromClass)]
  let matcher := (stockEntries Match.Extension.Entry m.data Match.Extension.extension.name).find? (·.name == n)
  if let some m := matcher.map (·.info) then
    let overlaps := (m.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (i, s) =>
      Json.arr #[i, Json.arr ((s.toArray.qsort (· < ·)).map toJson)]
    emit [("matcher", j), ("numParams", m.numParams), ("numDiscrs", m.numDiscrs),
      ("altNumParams", toJson m.altNumParams),
      ("altInfos", Json.arr (m.altInfos.map fun a => Json.mkObj [("numFields", a.numFields),
        ("numOverlaps", a.numOverlaps), ("hasUnitThunk", a.hasUnitThunk)])),
      ("uElimPos", toJson m.uElimPos?),
      ("discrInfos", Json.arr (m.discrInfos.map fun d => Json.mkObj [("hName", optName d.hName?)])),
      ("overlaps", Json.arr overlaps)]
  if let some s := m.find? (α := SparseCasesOnInfo) sparseCasesOnInfoExtName n then
    emit [("sparseCasesOn", j), ("indName", nameToJson s.indName), ("majorPos", s.majorPos),
      ("arity", s.arity), ("ctors", Json.arr (s.insterestingCtors.map nameToJson))]
  else if m.tagged sparseCasesOnExtName n then emit [("ctorElim", j)]
  if m.tagged Elab.Term.elabAsElim.ext.name n then emit [("elabAsElim", j)]
  if m.tagged Elab.Term.elabWithoutExpectedTypeAttr.ext.name n then emit [("elabWithoutExpectedType", j)]
  if m.tagged Meta.coeDeclAttr.ext.name n then emit [("coeDecl", j)]
  if m.tagged protectedExt.name n then emit [("protected", j)]
  if m.tagged defeqAttr.ext.name n then emit [("defeq", j)]
  if m.tagged backwardDefeqAttr.ext.name n then emit [("backwardDefeq", j)]
  if m.tagged auxRecExt.name n || n == ``Eq.ndrec || n == ``Eq.ndrec_symm || n == ``Eq.ndrecOn then
    emit [("auxRecursor", j)]
  if m.tagged Meta.matcherLikeExt.name n then emit [("matcherLike", j)]
  if m.tagged Meta.completionBlackListExt.name n then emit [("completionBlackList", j)]
  if m.tagged metaExtName n then emit [("meta", j)]
  if m.tagged noncomputableExt.name n then emit [("noncomputable", j)]
  if m.tagged matchPatternAttr.ext.name n then emit [("matchPattern", j)]
  if let some info := m.find? (α := NoConfusionInfo) noConfusionExt.name n then
    emit <| ("noConfusion", j) :: match info with
      | .regular arity lhs rhs => [("arity", toJson arity), ("lhs", toJson lhs), ("rhs", toJson rhs)]
      | .perCtor arity fields => [("arity", toJson arity), ("fields", toJson fields)]
  if let some info := m.find? (α := Structural.EqnInfo) Structural.eqnInfoExt.name n then
    emit [("structuralRec", j), ("recArgPos", info.recArgPos)]
  if (m.find? (α := WF.EqnInfo) WF.eqnInfoExt.name n).isSome then emit [("wfRec", j)]
  if (m.find? (α := PartialFixpoint.EqnInfo) PartialFixpoint.eqnInfoExt.name n).isSome then emit [("partialFixpoint", j)]
  -- A theorem whose statement has `no_index` annotations, which the kernel export drops: the keys of the simp
  -- theorems `simp [n]` and `simp [← n]` make of it, from its statement as the module's data has it.
  if let some (.thmInfo t) := m.constants[n]? then
    if (t.type.find? DiscrTree.hasNoindexAnnotation).isSome then
      for inv in [false, true] do
        let keys? ← try some <$> (stockSimpKeys t inv).run' catch e => do
          -- A theorem stock's `mkSimpTheoremFromConst` refuses has no record; `LEAP_STOCK_RECORDS_TRACE` says why ours did.
          if (← IO.getEnv "LEAP_STOCK_RECORDS_TRACE").isSome then
            emit [("stockRecordsTrace", Json.str s!"{n} inv {inv}: {← e.toMessageData.toString}")]
          pure none
        if let some keys := keys? then
          emit [("noIndex", j), ("inv", toJson inv),
            ("keys", Json.arr (keys.map fun ks => toJson (ks.map keyToString)))]

/-- The records `TermElab.exportMeta` writes for module `mod`, known from its stock `.olean` data `levels` (exported,
server and private), in its order: the module's entries, of its simp and simproc sets, of its `grind` attributes, its
constants', its aliases and its namespaces. `exportMeta` imports outside the module system, so the module's data is the
private level's. `env` is the lane's environment with the module's imports and constants. -/
unsafe def stockModuleRecords (env : Environment) (levels : Array ModuleData) (mod : Name) : IO (Array String) := do
  let data := levels[2]!
  let names := data.constNames.foldl (·.insert ·) {}
  let constants := data.constNames.zip data.constants |>.foldl (fun c (n, i) => c.insert n i) {}
  let m : StockModule := { env, data, names, constants }
  let out ← IO.mkRef (#[] : Array String)
  let emit (fields : List (String × Json)) : IO Unit := out.modify (·.push (record fields))
  let d := m.data
  -- `LEAP_STOCK_RECORDS_TRACE`: `stockRecordsTrace` lines first, the sets the records see and the extensions the
  -- module's data has entries of.
  if (← IO.getEnv "LEAP_STOCK_RECORDS_TRACE").isSome then
    let names {α} (xs : Array (Name × α)) (ext : α → Name) := xs.toList.map fun (a, e) => s!"{a}:{ext e}"
    emit [("stockRecordsTrace", Json.str s!"{mod}: simp sets {names (← simpExtensionMapRef.get).toArray (·.ext.name)}")]
    emit [("stockRecordsTrace", Json.str s!"{mod}: simproc sets {names (← Simp.simprocExtensionMapRef.get).toArray (·.ext.name)}")]
    emit [("stockRecordsTrace", Json.str s!"{mod}: grind sets {names (← Grind.extensionMapRef.get).toArray (·.ext.name)}")]
    emit [("stockRecordsTrace", Json.str s!"{mod}: entries of {d.entries.toList.filterMap fun (n, es) => if es.isEmpty then none else some n}")]
  let scopedIn (α : Type) (ext : Name) : Array (ScopedEnvExtension.Entry α) := stockEntries _ d ext
  -- `emitModuleEntries`.
  for e in stockEntries ExtraModUse d extraModUses.name do
    emit [("extraModUse", nameToJson e.module), ("exported", toJson e.isExported), ("meta", toJson e.isMeta)]
  for e in stockEntries IndirectModUse d indirectModUseExt.name do
    emit [("indirectModUse", nameToJson e.declName), ("kind", Json.str e.kind)]
  let rangeJson (r : DeclarationRange) : Json :=
    toJson [r.pos.line, r.pos.column, r.charUtf16, r.endPos.line, r.endPos.column, r.endCharUtf16]
  for (decl, r) in stockEntries (Name × DeclarationRanges) d declRangeExt.name do
    emit [("declRanges", nameToJson decl), ("range", rangeJson r.range), ("selection", rangeJson r.selectionRange)]
  for e in scopedIn InstanceEntry instanceExtension.ext.name do
    let (scope, e) := scopeOf e
    let some n := e.globalName? | continue
    let cls := match (e.keys[0]? : Option DiscrTree.Key) with | some (.const c _) => nameToJson c | _ => Json.null
    emit [("instance", nameToJson n), ("class", cls), ("priority", e.priority),
      ("synthOrder", toJson e.synthOrder), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in stockEntries DefaultInstanceEntry d defaultInstanceExtension.name do
    emit [("defaultInstance", nameToJson e.instanceName), ("class", nameToJson e.className),
      ("priority", e.priority)]
  for e in stockEntries ClassEntry d classExtension.name do
    emit [("class", nameToJson e.name), ("outParams", toJson e.outParams),
      ("outLevelParams", toJson e.outLevelParams)]
  for e in scopedIn (Name × ReducibilityStatus) reducibilityExtraExt.ext.name do
    let (scope, (n, status)) := scopeOf e
    emit [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", scope)]
  for e in scopedIn (Name × CoeFnInfo) coeExt.ext.name do
    let (scope, (n, info)) := scopeOf e
    let type := match info.type with | .coe => "coe" | .coeFun => "coeFun" | .coeSort => "coeSort"
    emit [("coe", nameToJson n), ("type", type), ("numArgs", info.numArgs),
      ("coercee", info.coercee), ("scope", scope)]
  for e in scopedIn UnificationHintEntry unificationHintExtension.ext.name do
    let (scope, e) := scopeOf e
    emit [("unificationHint", nameToJson e.val), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in stockEntries DeprecatedArgEntry d deprecatedArgExt.name do
    emit [("deprecatedArg", nameToJson e.declName), ("oldArg", nameToJson e.oldArg),
      ("newArg", optName e.newArg?)]
  for e in scopedIn CustomEliminator customEliminatorExt.ext.name do
    let (scope, e) := scopeOf e
    emit [("customEliminator", nameToJson e.elimName), ("induction", toJson e.induction),
      ("typeNames", Json.arr (e.typeNames.map nameToJson)), ("scope", scope)]
  for e in scopedIn Ext.ExtTheorem Ext.extExtension.ext.name do
    let (scope, e) := scopeOf e
    emit [("ext", nameToJson e.declName), ("priority", e.priority),
      ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]
  for e in scopedIn SimpCongrTheorem congrExtension.ext.name do
    let (scope, e) := scopeOf e
    emit [("congr", nameToJson e.theoremName), ("fun", nameToJson e.funName),
      ("hyps", toJson e.hypothesesPos), ("priority", e.priority), ("scope", scope)]
  for (n, kinds) in stockEntries (Name × Array CongrArgKind) d congrKindsExt.name do
    let kinds := kinds.map fun k => match k with
      | .fixed => "fixed"
      | .fixedNoParam => "fixedNoParam"
      | .eq => "eq"
      | .cast => "cast"
      | .heq => "heq"
      | .subsingletonInst => "subsingletonInst"
    emit [("congrKinds", nameToJson n), ("kinds", toJson kinds)]
  for n in stockEntries Name d recExt.name do
    emit [("recursive", nameToJson n)]
  for (n, info) in stockEntries (Name × FunIndInfo) d funIndInfoExt.name do
    let params := info.params.map fun k => match k with
      | .dropped => "dropped"
      | .param => "param"
      | .target => "target"
    emit [("funIndInfo", nameToJson n), ("funName", nameToJson info.funName),
      ("levelMask", toJson info.levelMask), ("params", toJson params)]
  for (n, info) in stockEntries (Name × MethodSpecsAttrData) d methodSpecsExtName do
    emit [("methodSpecs", nameToJson n), ("class", nameToJson info.clsName), ("privateSpecs", toJson info.privateSpecs)]
  for e in scopedIn (Name × Array DiscrTree.Key) Rfl.reflExt.ext.name do
    let (scope, (decl, keys)) := scopeOf e
    emit [("refl", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  for e in scopedIn (Name × Array DiscrTree.Key) Monotonicity.monotoneExt.ext.name do
    let (scope, (decl, keys)) := scopeOf e
    emit [("partialFixpointMonotone", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  let keyed := (scopedIn KeyedDeclsAttribute.OLeanEntry Term.termElabAttribute.ext.ext.name).map (("termElab", ·))
    |>.append ((scopedIn KeyedDeclsAttribute.OLeanEntry macroAttribute.ext.ext.name).map (("macro", ·)))
  for (kind, e) in keyed do
    let (scope, e) := scopeOf e
    emit [(kind, nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)]
  -- `emitSimpEntries`.
  let sets := (← simpExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  let normCast := #[(`Lean.Meta.NormCast.normCastExt.up, NormCast.normCastExt.up),
    (`Lean.Meta.NormCast.normCastExt.down, NormCast.normCastExt.down),
    (`Lean.Meta.NormCast.normCastExt.squash, NormCast.normCastExt.squash)]
  let grindNorm := #[(`Lean.Meta.Grind.normExt, Grind.normExt)]
  for (attr, ext) in sets ++ normCast ++ grindNorm do
    for e in scopedIn SimpEntry ext.ext.name do
      let (scope, e) := scopeOf e
      match e with
      | .thm t =>
        let (n, inv) := match t.origin with
          | .decl n _ inv => (nameToJson n, inv)
          | _ => (Json.null, false)
        let proof := match t.proof with
          | .const p _ => nameToJson p
          | _ => Json.null
        emit [("simp", nameToJson attr), ("thm", n), ("proof", proof),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("inv", toJson inv),
          ("keys", toJson (t.keys.map keyToString)), ("priority", t.priority), ("post", toJson t.post),
          ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope)]
      | .toUnfold n => emit [("simp", nameToJson attr), ("unfold", nameToJson n), ("scope", scope)]
      | .toUnfoldThms n thms =>
        emit [("simp", nameToJson attr), ("unfoldThms", nameToJson n),
          ("thms", Json.arr (thms.map nameToJson)), ("scope", scope)]
  let procs ← simprocSets
  for (attr, ext) in procs do
    for e in scopedIn Simp.SimprocOLeanEntry ext.ext.name do
      let (scope, e) := scopeOf e
      emit [("simproc", nameToJson e.declName), ("set", nameToJson attr), ("post", toJson e.post),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]
  -- `emitGrindEntries`.
  let exts := (← Grind.extensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (attr, ext) in exts do
    for e in scopedIn Grind.Entry ext.ext.name do
      let (scope, e) := scopeOf e
      let a := nameToJson attr
      match e with
      | .cases n eager => emit [("grind", a), ("cases", nameToJson n), ("eager", toJson eager), ("scope", scope)]
      | .ext n => emit [("grind", a), ("ext", nameToJson n), ("scope", scope)]
      | .funCC n => emit [("grind", a), ("funCC", nameToJson n), ("scope", scope)]
      | .inj t => emit [("grind", a), ("inj", originDecl t.origin), ("proof", proofConst t.proof),
          ("symbols", Json.arr (t.symbols.toArray.map headJson)), ("levelParams", Json.arr (t.levelParams.map nameToJson)),
          ("scope", scope)]
      | .ematch t => emit [("grind", a), ("ematch", originDecl t.origin), ("proof", proofConst t.proof),
          ("kind", t.kind.toAttributeCore),
          ("minIndexable", toJson t.minIndexable), ("numParams", t.numParams),
          ("patterns", Json.arr (t.patterns.toArray.map exprJson)), ("symbols", Json.arr (t.symbols.toArray.map headJson)),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("cnstrs", Json.arr (t.cnstrs.toArray.map cnstrJson)),
          ("scope", scope)]
  for e in scopedIn Grind.SymbolPriorityEntry grindSymbolPrioExtName do
    let (scope, e) := scopeOf e
    emit [("grindSymbolPrio", nameToJson e.declName), ("prio", e.prio), ("scope", scope)]
  -- `emitConstant` of each constant, then the aliases and namespaces.
  let constants : CoreM Unit := d.constNames.forM (stockConstantRecords m emit)
  discard <| constants.toIO { fileName := "<stock records>", fileMap := default, options := {}, maxHeartbeats := 0 } { env }
  for (a, t) in stockEntries AliasEntry d aliasExtension.name do
    emit [("alias", nameToJson a), ("target", nameToJson t)]
  for n in stockEntries Name d namespacesExt.name do
    -- The anonymous namespace is needed by `open _root_ renaming …`.
    emit [("namespace", nameToJson n)]
  out.get

/-- The accumulator of a constant fold whose caller discards the traversal state. -/
@[noinline] unsafe def foldConstsResult {α : Type} (f : Name → α → α) (e : Expr) (init : α)
    (s : Expr.FoldConstsImpl.State) : α :=
  (Expr.FoldConstsImpl.fold f e init s).1

/-- Append the pending entries of newly selected imported declarations to the
same trie that performed earlier matches. Each entry keeps its declaration's
index for restoring module order within a terminal node. -/
def extendLibraryTree {α : Type} (base : Option (LazyDiscrTree (Nat × α)))
    (extra : Array (Nat × LazyDiscrTree.PreDiscrTree α)) : LazyDiscrTree (Nat × α) := Id.run do
  let { roots, tries } := base.getD {}
  let mut roots := roots
  let mut tries := tries
  for (slot, piece) in extra do
    for (key, i) in piece.roots do
      let extra := piece.tries[i]!.map fun (todo, ctx, value) => (todo, ctx, slot, value)
      match roots[key]? with
      | none =>
        roots := roots.insert key tries.size
        tries := tries.push (.node #[] 0 {} extra)
      | some j =>
        tries := tries.modify j fun t => { t with pending := t.pending ++ extra }
  return { roots, tries }

/-- Report the failures accumulated by the import tasks in declaration order. -/
def logLibraryFailures (failures : Array LazyDiscrTree.ImportFailure) : MetaM Unit :=
  failures.forM LazyDiscrTree.logImportFailure

end Leap
