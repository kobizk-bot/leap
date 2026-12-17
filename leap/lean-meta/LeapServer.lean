/-
Leap LSP request adapter: wraps leap's per-command snapshots and frozen InfoTrees
as a stock `Lean.Server.FileWorker.EditableDocument` + `RequestContext` so stock's
hover, go-to-definition, plain goal, interactive goal, interactive diagnostics, and
RPC handlers run directly on `lean-rt`.
-/
import Lean.Server.CodeActions.UnknownIdentifier
import Lean.Server.Completion.ImportCompletion
import Lean.Server.FileWorker.RequestHandling
import Lean.Server.FileWorker.WidgetRequests
import Lean.Server.GoTo
import Lean.Server.References
import Lean.Server.Rpc.RequestHandling
import Lean.Widget.UserWidget

namespace LeapServer

open Lean
open Lean.Lsp
open Lean.Server
open Lean.Server.FileWorker
open Lean.Widget

/-- Global per-worker RPC sessions map (mirrors `FileWorker.WorkerState.rpcSessions`). -/
initialize rpcSessionsRef : IO.Ref (Std.TreeMap UInt64 (IO.Ref RpcSession)) ← IO.mkRef {}

/-- Cached available import names for `textDocument/completion` in file headers. -/
initialize availableImportsRef : IO.Ref (Option ImportCompletion.AvailableImports) ← IO.mkRef none

/-- Cached `(CompletionItemKind, tags)` per declaration name so `whnf` runs only on matched items. -/
initialize declCompletionMetaRef :
    IO.Ref (Std.HashMap Name (CompletionItemKind × Array CompletionItemTag)) ← IO.mkRef {}

initialize phaseClockRef : IO.Ref Nat ← IO.mkRef 0

/-- `LEAP_LOG_STARTUP`: the wall time since the previous phase on stderr. -/
def phase (label : String) : IO Unit := do
  if (← IO.getEnv "LEAP_LOG_STARTUP").isSome then
    let now ← IO.monoMsNow
    let last ← phaseClockRef.swap now
    IO.eprintln s!"lsp phase {label}: {now - last} ms"

@[extern "leap_completion_match_id"]
opaque matchIdDecls (namespaces : @& Array (Name × Array Name)) (id : @& Name) (danglingDot : Bool) :
    BaseIO (Array (Name × Name))

@[extern "leap_completion_match_prefix"]
opaque matchPrefixDecls (prefixes : @& Array Name) (filter : @& String) : BaseIO (Array Name)

/-- Per-command (or header) snapshot input supplied by leap's Rust file worker. -/
structure SnapInput where
  stx : Syntax
  endPos : Nat
  env : Environment
  infoTrees : Array Elab.InfoTree

def mkSnapInput (stx : Syntax) (endPos : Nat) (env : Environment) (infoTrees : Array Elab.InfoTree) : SnapInput :=
  { stx, endPos, env, infoTrees }

def mkFileMap (src : String) : FileMap :=
  src.toFileMap

def msgToInteractiveDiag (text : FileMap) (msg : Message) (hasWidgets : Bool) : IO InteractiveDiagnostic :=
  Widget.msgToInteractiveDiagnostic text msg hasWidgets

def mkStickyDiag (text : FileMap) (msg : String) : InteractiveDiagnostic := {
  range := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
  fullRange? := some ⟨⟨0, 0⟩, text.utf8PosToLspPos text.source.rawEndPos⟩
  severity? := some .information
  message := .text msg
}

def parseInitParams (jsonStr : String) : IO InitializeParams := do
  match Json.parse jsonStr >>= fromJson? with
  | .ok p => return p
  | .error _ => return { capabilities := {} }

private def combineInfoTrees (fileMap : FileMap) (env : Environment) (stx : Syntax)
    (trees : Array Elab.InfoTree) : Elab.InfoTree :=
  let defaultCtx : Elab.CommandContextInfo := {
    env, cmdEnv? := some env, fileMap, mctx := {}, currNamespace := .anonymous, openDecls := [], options := {}, ngen := {}
  }
  if h : trees.size = 1 then
    match trees[0] with
    | .context (.commandCtx cc) t => Elab.InfoTree.context (.commandCtx { cc with env, cmdEnv? := some env }) t
    | t => Elab.InfoTree.context (.commandCtx defaultCtx) t
  else
    let cc := trees.findSome? (fun | .context (.commandCtx cc) _ => some { cc with env, cmdEnv? := some env } | _ => none) |>.getD defaultCtx
    let inner := Elab.InfoTree.node
      (Elab.Info.ofCommandInfo { elaborator := .anonymous, stx })
      (trees.foldl (init := .empty) (·.push ·))
    Elab.InfoTree.context (.commandCtx cc) inner

private def mkCmdState (env : Environment) (tree : Elab.InfoTree) : Elab.Command.State :=
  { Elab.Command.mkState env with
    infoState := { enabled := true, trees := PersistentArray.empty.push tree } }

private def mkCmdParsedSnap (fileMap : FileMap) (s : SnapInput)
    (next? : Option (Language.SnapshotTask Language.Lean.CommandParsedSnapshot)) :
    Language.Lean.CommandParsedSnapshot :=
  let tree := combineInfoTrees fileMap s.env s.stx s.infoTrees
  let cmdState := mkCmdState s.env tree
  let leaf : Language.SnapshotLeaf := {
    desc := "command infoTree"
    diagnostics := .empty
    infoTree? := some tree
  }
  let resSnap : Language.Lean.CommandResultSnapshot := {
    desc := "command result"
    diagnostics := .empty
    cmdState
  }
  let elabSnap : Language.Lean.CommandElaboratingSnapshot := {
    desc := "command elab"
    diagnostics := .empty
    elabSnap := .finished none (Language.DynamicSnapshot.ofTyped (default : Language.SnapshotLeaf))
    resultSnap := .finished (some s.stx) resSnap
    infoTreeSnap := .finished (some s.stx) leaf
    reportSnap := .finished none { element := default, children := #[] }
  }
  {
    desc := "command parsed"
    diagnostics := .empty
    stx := s.stx
    parserState := { pos := ⟨s.endPos⟩, recovering := false }
    elabSnap
    nextCmdSnap? := next?
  }

def buildDocument
    (uri : String)
    (mod : Name)
    (version : Nat)
    (text : FileMap)
    (header : SnapInput)
    (snaps : Array SnapInput)
    (diags : Array InteractiveDiagnostic)
    (stickyDiags : Array InteractiveDiagnostic) : IO EditableDocument := do
  let docMeta : DocumentMeta := {
    uri
    mod
    version
    text
    dependencyBuildMode := .never
  }
  let headerTree := combineInfoTrees text header.env header.stx header.infoTrees
  let headerCmdState := mkCmdState header.env headerTree
  let terminalSnap : Language.Lean.CommandParsedSnapshot :=
    mkCmdParsedSnap text {
      stx := mkNode ``Parser.Command.eoi #[mkAtom ""]
      endPos := text.source.rawEndPos.byteIdx
      env := (snaps.back?.map (·.env)).getD header.env
      infoTrees := #[]
    } none
  let firstCmd : Language.Lean.CommandParsedSnapshot :=
    snaps.foldr (init := terminalSnap) fun s next =>
      mkCmdParsedSnap text s (some (.finished (some next.stx) next))
  let headerMetaLeaf : Language.SnapshotLeaf := {
    desc := "header meta"
    diagnostics := .empty
    infoTree? := some headerTree
  }
  let headerProcessed : Language.Lean.HeaderProcessedSnapshot := {
    desc := "header processed"
    diagnostics := .empty
    metaSnap := .finished (some header.stx) headerMetaLeaf
    result? := some {
      cmdState := headerCmdState
      firstCmdSnap := .finished (some firstCmd.stx) firstCmd
    }
  }
  let initSnap : Language.Lean.InitialSnapshot := {
    desc := "header parsed"
    diagnostics := .empty
    metaSnap := .finished (some header.stx) headerMetaLeaf
    ictx := docMeta.mkInputContext
    stx := header.stx
    result? := some {
      parserState := { pos := ⟨header.endPos⟩, recovering := false }
      processedSnap := .finished (some header.stx) headerProcessed
    }
  }
  let stickyPArray := stickyDiags.foldl (init := PersistentArray.empty) (·.push ·)
  let stickyDiagsRef ← IO.mkRef stickyPArray
  let diagsPArray := diags.foldl (init := PersistentArray.empty) (·.push ·)
  let diagnosticsMutex ← Std.Mutex.new {
    stickyDiagsRef
    diags := diagsPArray
    isIncremental := false
    publishedDiagsAmount := diags.size
  }
  return {
    «meta» := docMeta
    initSnap
    diagnosticsMutex
    reporter := .pure ()
  }

private def expireRpcSessions : IO Unit := do
  let sessions ← rpcSessionsRef.get
  let mut alive := sessions
  for (id, seshRef) in sessions do
    if ← (← seshRef.get).hasExpired then
      alive := alive.erase id
  rpcSessionsRef.set alive

private def mkRequestContext (doc : EditableDocument) (initParams : InitializeParams) : IO RequestContext := do
  expireRpcSessions
  let rpcSessions ← rpcSessionsRef.get
  let cancelTk ← RequestCancellationToken.new
  let hLog ← IO.getStderr
  let emitter : ServerRequestEmitter := fun _ _ =>
    pure <| ServerTask.pure (.failure .methodNotFound "server requests unsupported")
  return {
    rpcSessions
    doc
    hLog
    initParams
    cancelTk
    serverRequestEmitter := emitter
  }

private def encodeOk (j : Json) : String :=
  (Json.mkObj [("ok", j)]).compress

private def encodeErr (code : JsonRpc.ErrorCode) (message : String) : String :=
  (Json.mkObj [("error", Json.mkObj [("code", toJson code), ("message", toJson message)])]).compress

private def runRequestJson [ToJson α] (doc : EditableDocument) (initParams : InitializeParams)
    (act : RequestM (RequestTask α)) : IO String := do
  let rc ← mkRequestContext doc initParams
  match ← (act.run rc).toBaseIO with
  | .error e => return encodeErr e.code e.message
  | .ok task =>
    match task.get with
    | .error e => return encodeErr e.code e.message
    | .ok val => return encodeOk (toJson val)

private def runDirectJson [ToJson α] (doc : EditableDocument) (initParams : InitializeParams)
    (act : RequestM α) : IO String := do
  let rc ← mkRequestContext doc initParams
  match ← (act.run rc).toBaseIO with
  | .error e => return encodeErr e.code e.message
  | .ok val => return encodeOk (toJson val)

private def parseJsonParam [FromJson α] (paramsJson : String) : Except RequestError α :=
  match Json.parse paramsJson with
  | .error e => .error (.invalidParams s!"Invalid JSON: {e}")
  | .ok j => Server.parseRequestParams α j

def rpcConnect (newId : UInt64) (initParams : InitializeParams) : IO String := do
  expireRpcSessions
  let wireFormat := initParams.capabilities.rpcWireFormat
  let newSesh : RpcSession := {
    objects := { wireFormat }
    expireTime := (← IO.monoMsNow) + RpcSession.keepAliveTimeMs
  }
  let newSeshRef ← IO.mkRef newSesh
  rpcSessionsRef.modify (·.insert newId newSeshRef)
  let resp : Lsp.RpcConnected := { sessionId := newId }
  return encodeOk (toJson resp)

def rpcKeepAlive (paramsJson : String) : IO Unit := do
  let .ok (p : Lsp.RpcKeepAliveParams) := parseJsonParam paramsJson | return
  if let some seshRef := (← rpcSessionsRef.get).get? p.sessionId then
    seshRef.modify (·.keptAlive (← IO.monoMsNow))

def rpcRelease (paramsJson : String) : IO Unit := do
  let .ok (p : Lsp.RpcReleaseParams) := parseJsonParam paramsJson | return
  if let some seshRef := (← rpcSessionsRef.get).get? p.sessionId then
    let monoMsNow ← IO.monoMsNow
    let wireFormat ← seshRef.modifyGet fun st =>
      (st.objects.wireFormat, st.keptAlive monoMsNow)
    for ref in p.refs do
      if let .ok ptr := ref.getObjVal? wireFormat.refFieldName >>= fromJson? then
        seshRef.modify fun st =>
          let (_, objects) := rpcReleaseRef ⟨ptr⟩ |>.run st.objects
          { st with objects }

def handleHover (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := HoverParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleHover p)

def handleDefinition (doc : EditableDocument) (initParams : InitializeParams) (kind : Nat) (paramsJson : String) : IO String := do
  let goToKind : GoToKind := match kind with
    | 0 => .declaration
    | 2 => .type
    | _ => .definition
  match parseJsonParam (α := TextDocumentPositionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    runRequestJson doc initParams do
      let t ← FileWorker.handleDefinition goToKind p
      return t.mapCheap fun
        | .error e => .error e
        | .ok links => .ok (links.map (·.toLocationLink))

def handlePlainGoal (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := PlainGoalParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handlePlainGoal p)

def handlePlainTermGoal (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := PlainTermGoalParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handlePlainTermGoal p)

private def handleGetInteractiveDiagnostics (doc : EditableDocument) (params : GetInteractiveDiagnosticsParams) :
    IO (Array InteractiveDiagnostic) := do
  let allDiags ← doc.collectCurrentDiagnostics
  return PersistentArray.toArray <| allDiags.filter fun diag =>
    let r := diag.fullRange
    let diagStartLine := r.start.line
    let diagEndLine :=
      if r.end.character == 0 then r.end.line else r.end.line + 1
    params.lineRange?.all fun ⟨s, e⟩ =>
      s ≤ diagStartLine ∧ diagStartLine < e ∨
      diagStartLine ≤ s ∧ s < diagEndLine

def handleRpcCall (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := Lsp.RpcCallParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    expireRpcSessions
    if p.method == `Lean.Widget.getInteractiveDiagnostics then
      let some seshRef := (← rpcSessionsRef.get).get? p.sessionId
        | return encodeErr .rpcNeedsReconnect "Outdated RPC session"
      let monoMsNow ← IO.monoMsNow
      seshRef.modify (·.keptAlive monoMsNow)
      match Server.parseRequestParams GetInteractiveDiagnosticsParams p.params with
      | .error e => return encodeErr e.code e.message
      | .ok diagParams =>
        let resp ← handleGetInteractiveDiagnostics doc diagParams
        let encoded ← seshRef.modifyGet fun st =>
          rpcEncode resp st.objects |>.map (·) ({ st with objects := · })
        return encodeOk encoded
    else
      runRequestJson doc initParams (Server.handleRpcCall p)

section FastCompletion

open Lean.Server.Completion
open Lean.Meta

private def cachedDeclMeta (declName : Name) (c : ConstantInfo) :
    MetaM (CompletionItemKind × Array CompletionItemTag) := do
  let cache ← declCompletionMetaRef.get
  if let some entry := cache[declName]? then
    return entry
  let kind ← getCompletionKindForDecl c
  let tags ← getCompletionTagsForDecl declName
  declCompletionMetaRef.modify (·.insert declName (kind, tags))
  return (kind, tags)

private def mkResolvableItem (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (label : String) (id? : Option CompletionIdentifier := none)
    (kind? : Option CompletionItemKind := none)
    (tags? : Option (Array CompletionItemTag) := none)
    (detail? : Option String := none) : ResolvableCompletionItem :=
  let data : ResolvableCompletionItemData := { uri, pos, cPos? := cPos, id? }
  { label, kind?, tags?, detail?, data? := some data }

private def normPrivateName? (declName : Name) : MetaM (Option Name) := do
  match privateToUserName? declName with
  | none => return some declName
  | some userName =>
    if mkPrivateName (← getEnv) userName == declName then
      return some userName
    else
      return none

private def matchAtomicName (id : Name) (declName : Name) (danglingDot : Bool) : Bool :=
  if danglingDot then
    false
  else
    match id, declName with
    | .str .anonymous s₁, .str .anonymous s₂ => s₁.charactersIn s₂
    | _, _ => false

private def matchDeclName? (ns : Name) (id : Name) (danglingDot : Bool) (declName : Name) :
    MetaM (Option Name) := do
  let some declName ← normPrivateName? declName | return none
  if !ns.isPrefixOf declName then return none
  let declName := declName.replacePrefix ns .anonymous
  if danglingDot then
    if id.isPrefixOf declName then
      let declName := declName.replacePrefix id .anonymous
      if declName.isAtomic && !declName.isAnonymous then
        return some declName
  else if let (.str p₁ s₁, .str p₂ s₂) := (id, declName) then
    if p₁ == p₂ then
      if s₁.charactersIn s₂ then
        return some (.mkSimple s₂)
    else if p₁.isAnonymous then
      if s₁.charactersIn s₂ then
        return some declName
  return none

private partial def truncateId (id : Name) (newLen : Nat) : Name :=
  (go id).1
where
  go : Name → Name × Nat
  | .anonymous => (.anonymous, 0)
  | .num p k => (.num p k, 0)
  | .str p s =>
    let (p', len) := go p
    if len + 1 >= newLen then
      (p', len)
    else
      let optDot := if p.isAnonymous then 0 else 1
      let len' := len + optDot + s.length
      if len' ≤ newLen then
        (.str p s, len')
      else
        (Name.mkStr p (String.Pos.Raw.extract s 0 ⟨newLen - optDot - len⟩), newLen)

private def collectSearchNamespaces (ctx : Elab.ContextInfo) : Array (Name × Array Name) := Id.run do
  let mut out : Array (Name × Array Name) := #[]
  let mut ns := ctx.currNamespace
  while !ns.isAnonymous do
    match ns with
    | .str p _ =>
      out := out.push (ns, #[])
      ns := p
    | _ => break
  for openDecl in ctx.openDecls do
    if let .simple ons exs := openDecl then
      out := out.push (ons, exs.toArray)
  out := out.push (.anonymous, #[])
  return out

private def bestLabelLocal? (namespaces : Array (Name × Array Name))
    (declName : Name) (id : Name) (danglingDot : Bool) : MetaM (Option Name) := do
  let mut best : Option Name := none
  for (ns, exs) in namespaces do
    if exs.contains declName then continue
    if let some label ← matchDeclName? ns id danglingDot declName then
      best := match best with
        | none => some label
        | some b => if label.isSuffixOf b then some label else some b
  return best

private partial def isDefEqToAppOfFast (e : Expr) (declName : Name) : MetaM Bool := do
  let isConstOf := match e.getAppFn with
    | .const name .. => (privateToUserName? name).getD name == declName
    | _ => false
  if isConstOf then return true
  let some e ← unfoldDefinitionGuarded? e | return false
  isDefEqToAppOfFast e declName

private def isDotCompletionMethodFast (typeName : Name) (info : ConstantInfo) : MetaM Bool :=
  forallTelescopeReducing info.type fun xs _ => do
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      let type := localDecl.type.consumeMData
      if ← isDefEqToAppOfFast type typeName then
        return true
    return false

private partial def isDotIdCompletionMethodFast (typeNames : Array Name) (info : ConstantInfo) : MetaM Bool :=
  visit info.type
where
  matchesType (n : Name) : Bool :=
    let un := (privateToUserName? n).getD n
    typeNames.any fun t => (privateToUserName? t).getD t == un
  visit (type : Expr) : MetaM Bool := do
    let type ← try whnfCoreUnfoldingAnnotations type catch _ => pure type
    if type.isForall then
      forallTelescope type fun _ type => visit type
    else
      let type ← instantiateMVars type
      let .const typeName _ := type.getAppFn | return false
      if matchesType typeName then
        return true
      else if let some type' ← unfoldDefinitionGuarded? type then
        visit type'
      else
        return false

private def fastIdCompletion
    (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (ctx : Elab.ContextInfo) (lctx : LocalContext) (stx : Syntax)
    (id : Name) (hoverInfo : HoverInfo) (danglingDot : Bool) :
    IO (Array ResolvableCompletionItem) :=
  ctx.runMetaM lctx do
    let mut id := id
    if id.hasMacroScopes then
      if stx.getHeadInfo matches .original .. then
        id := id.eraseMacroScopes
      else
        return #[]
    let mut danglingDot := danglingDot
    if let .inside delta := hoverInfo then
      id := truncateId id delta
      danglingDot := false
    let itemsRef ← IO.mkRef (#[] : Array ResolvableCompletionItem)
    let pushItem (item : ResolvableCompletionItem) : MetaM Unit :=
      itemsRef.modify (·.push item)
    if id.isAtomic then
      for localDecl in ← getLCtx do
        if matchAtomicName id localDecl.userName danglingDot then
          pushItem (mkResolvableItem uri pos cPos localDecl.userName.toString
            (id? := some (.fvar localDecl.fvarId)) (kind? := some .variable) (tags? := some #[]))
    let env ← getEnv
    let namespaces := collectSearchNamespaces ctx
    let addDeclItem (label declName : Name) (c : ConstantInfo) : MetaM Unit := do
      let (kind, tags) ← cachedDeclMeta declName c
      pushItem (mkResolvableItem uri pos cPos label.toString
        (id? := some (.const declName)) (kind? := some kind) (tags? := some tags))
    phase "completion: local context"
    -- 1. Local declarations in the current file (`map₂` is small, ranked ahead of imported matches).
    env.constants.map₂.forM fun declName c => do
      if Lean.Meta.allowCompletion env declName then
        if let some label ← bestLabelLocal? namespaces declName id danglingDot then
          addDeclItem label declName c
    phase "completion: local declarations"
    -- 2. Imported declarations via native Rust index (skips `getEligibleHeaderDecls` full-env scan + whnf).
    let matched ← matchIdDecls namespaces id danglingDot
    for (declName, label) in matched do
      if let some c := env.find? declName then
        if Lean.Meta.allowCompletion env declName then
          addDeclItem label declName c
    phase "completion: imported declarations"
    -- 3. Explicitly opened declarations and aliases.
    let matchAlias (ns alias : Name) : Bool :=
      if ns.isPrefixOf alias then
        matchAtomicName id (alias.replacePrefix ns .anonymous) danglingDot
      else
        false
    for openDecl in ctx.openDecls do
      match openDecl with
      | .explicit openedId resolvedId =>
        if let some c := env.find? resolvedId then
          if Lean.Meta.allowCompletion env resolvedId && matchAtomicName id openedId danglingDot then
            addDeclItem (.mkSimple openedId.getString!) resolvedId c
      | .simple ns _ =>
        getAliasState env |>.forM fun alias declNames => do
          if matchAlias ns alias then
            for declName in declNames do
              if let some c := env.find? declName then
                if Lean.Meta.allowCompletion env declName then
                  addDeclItem (.mkSimple alias.getString!) declName c
    getAliasState env |>.forM fun alias declNames => do
      let mut ns := ctx.currNamespace
      let mut matchedAlias := false
      while !ns.isAnonymous do
        if matchAlias ns alias then
          matchedAlias := true
          break
        match ns with
        | .str p _ => ns := p
        | _ => break
      if matchedAlias then
        for declName in declNames do
          if let some c := env.find? declName then
            if Lean.Meta.allowCompletion env declName then
              addDeclItem (.mkSimple alias.getString!) declName c
    phase "completion: aliases"
    -- 4. Keywords.
    if !danglingDot then
      if let .str .anonymous s := id then
        let keywords := Parser.getTokenTable env
        for keyword in keywords.findPrefix s do
          pushItem (mkResolvableItem uri pos cPos keyword
            (kind? := some .keyword) (detail? := some "keyword"))
    phase "completion: keywords"
    -- 5. Namespaces.
    for ns in env.getNamespaces do
      unless ns.isInternal || env.contains ns do
        if let some bestLabel ← bestLabelLocal? namespaces ns id danglingDot then
          pushItem (mkResolvableItem uri pos cPos bestLabel.toString
            (kind? := some .module) (detail? := some "namespace"))
    phase "completion: namespaces"
    itemsRef.get

private def fastDotCompletion
    (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (ctx : Elab.ContextInfo) (info : Elab.TermInfo) :
    IO (Array ResolvableCompletionItem) :=
  ctx.runMetaM info.lctx do
    let typeNames ← try
      getDotCompletionTypeNames (← instantiateMVars (← inferType info.expr))
    catch _ =>
      pure #[]
    if typeNames.isEmpty then return #[]
    let env ← getEnv
    let itemsRef ← IO.mkRef (#[] : Array ResolvableCompletionItem)
    let candidates ← matchPrefixDecls typeNames ""
    for declName in candidates do
      if let some c := env.find? declName then
        if Lean.Meta.allowCompletion env declName then
          if ← isDotCompletionMethodFast declName.getPrefix c then
            let (kind, tags) ← cachedDeclMeta declName c
            itemsRef.modify (·.push (mkResolvableItem uri pos cPos c.name.getString!
              (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
    let typeMatches (p : Name) : Bool :=
      let up := (privateToUserName? p).getD p
      typeNames.any fun t => (privateToUserName? t).getD t == up
    env.constants.map₂.forM fun declName c => do
      if typeMatches declName.getPrefix && Lean.Meta.allowCompletion env declName then
        if let some normName ← normPrivateName? declName then
          if ← isDotCompletionMethodFast normName.getPrefix c then
            let (kind, tags) ← cachedDeclMeta declName c
            itemsRef.modify (·.push (mkResolvableItem uri pos cPos c.name.getString!
              (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
    itemsRef.get

private def fastDotIdCompletion
    (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (ctx : Elab.ContextInfo) (lctx : LocalContext) (id : Name) (expectedType? : Option Expr) :
    IO (Array ResolvableCompletionItem) :=
  ctx.runMetaM lctx do
    let some expectedType := expectedType? | return #[]
    let typeNames ← getDotIdCompletionTypeNames expectedType
    if typeNames.isEmpty then return #[]
    if !id.isAnonymous && !id.isAtomic then return #[]
    let filterStr := match id with | .str .anonymous s => s | _ => ""
    let env ← getEnv
    let itemsRef ← IO.mkRef (#[] : Array ResolvableCompletionItem)
    let candidates ← matchPrefixDecls typeNames filterStr
    for declName in candidates do
      if let some c := env.find? declName then
        if Lean.Meta.allowCompletion env declName then
          if ← isDotIdCompletionMethodFast typeNames c then
            let (kind, tags) ← cachedDeclMeta declName c
            itemsRef.modify (·.push (mkResolvableItem uri pos cPos c.name.getString!
              (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
    let typeMatches (p : Name) : Bool :=
      let up := (privateToUserName? p).getD p
      typeNames.any fun t => (privateToUserName? t).getD t == up
    env.constants.map₂.forM fun declName c => do
      if typeMatches declName.getPrefix && Lean.Meta.allowCompletion env declName then
        if let some normName ← normPrivateName? declName then
          if ← isDotIdCompletionMethodFast typeNames c then
            if id.isAnonymous then
              let (kind, tags) ← cachedDeclMeta declName c
              itemsRef.modify (·.push (mkResolvableItem uri pos cPos c.name.getString!
                (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
            else if let some label ← matchDeclName? normName.getPrefix id false normName then
              let (kind, tags) ← cachedDeclMeta declName c
              itemsRef.modify (·.push (mkResolvableItem uri pos cPos label.toString
                (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
    itemsRef.get

private def dedupCompletionItems (items : Array ResolvableCompletionItem) :
    Array ResolvableCompletionItem := Id.run do
  let mut r : Array ResolvableCompletionItem := #[]
  let mut index : Std.HashSet (String × Option InsertReplaceEdit) := ∅
  for i in items do
    let key := (i.label, i.textEdit?)
    let (isDup, index') := index.containsThenInsert key
    index := index'
    if !isDup then
      r := r.push i
  return r

private def findCompletionFast?
    (uri : DocumentUri) (pos : Lsp.Position) (fileMap : FileMap)
    (hoverPos : String.Pos.Raw) (cmdStx : Syntax) (infoTree : Elab.InfoTree)
    (caps : ClientCapabilities) : IO ResolvableCompletionList := do
  let (prioritizedPartitions, isComplete) :=
    findPrioritizedCompletionPartitionsAt fileMap hoverPos cmdStx infoTree
  let tk ← RequestCancellationToken.new
  let mut allCompletions : Array ResolvableCompletionItem := #[]
  for partition in prioritizedPartitions do
    for (i, cPos) in partition do
      let completions : Array ResolvableCompletionItem ←
        match i.info with
        | .id stx id danglingDot lctx .. =>
          fastIdCompletion uri pos cPos i.ctx lctx stx id i.hoverInfo danglingDot
        | .dot info .. =>
          fastDotCompletion uri pos cPos i.ctx info
        | .dotId _ id lctx expectedType? =>
          fastDotIdCompletion uri pos cPos i.ctx lctx id expectedType?
        | .fieldId _ id lctx structName =>
          match ← (fieldIdCompletion uri pos cPos i.ctx lctx id structName).run tk with
          | .ok cs => pure cs | .error _ => pure #[]
        | .option stx =>
          optionCompletion uri pos cPos i.ctx stx caps
        | .errorName _ partialId =>
          errorNameCompletion uri pos cPos i.ctx partialId caps
        | .endSection _ id? danglingDot scopeNames =>
          endSectionCompletion uri pos cPos id? danglingDot scopeNames
        | .tactic .. =>
          tacticCompletion uri pos cPos i.ctx
        | _ => pure #[]
      allCompletions := allCompletions ++ completions
    if !allCompletions.isEmpty then
      break
  return { items := dedupCompletionItems allCompletions, isIncomplete := !isComplete }

end FastCompletion

def handleCompletion (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CompletionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    if ImportCompletion.isImportCompletionRequest doc.meta.text ⟨doc.initSnap.stx⟩ p then
      let avail ← match ← availableImportsRef.get with
        | some a => pure a
        | none =>
          let a ← ImportCompletion.collectAvailableImportsFromSrcSearchPath
          availableImportsRef.set (some a)
          pure a
      let list := ImportCompletion.find doc.meta.uri p.position doc.meta.text ⟨doc.initSnap.stx⟩ avail
      return encodeOk (toJson list)
    else
      let text := doc.meta.text
      let pos := text.lspPosToUtf8Pos p.position
      phase "completion: start"
      let cmdData? := (FileWorker.findCompletionCmdDataAtPos doc pos).get
      phase "completion: command data"
      let val : ResolvableCompletionList ← match cmdData? with
        | none => pure { items := #[], isIncomplete := true }
        | some (cmdStx, infoTree) =>
          findCompletionFast? doc.meta.uri p.position text pos cmdStx infoTree initParams.capabilities
      phase "completion: collected"
      let out := "{\"ok\":" ++ val.compressFast ++ "}"
      phase "completion: compressed"
      return out

def handleCompletionItemResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CompletionItem) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleCompletionItemResolve p)

def handleDocumentHighlight (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := DocumentHighlightParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleDocumentHighlight p)

def handleDocumentSymbol (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := DocumentSymbolParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleDocumentSymbol p)

def handleFoldingRange (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := FoldingRangeParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleFoldingRange p)

def handleSignatureHelp (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SignatureHelpParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleSignatureHelp p)

def handleSemanticTokensFull (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SemanticTokensParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runDirectJson doc initParams do
    let (resp, _) ← FileWorker.handleSemanticTokensFull p ⟨⟩
    return resp.response

def handleSemanticTokensRange (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SemanticTokensRangeParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleSemanticTokensRange p)

def handleInlayHints (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := InlayHintParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runDirectJson doc initParams do
    let (resp, _) ← FileWorker.handleInlayHints p FileWorker.InlayHintState.init
    return resp.response

def handleCodeAction (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CodeActionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (Server.handleCodeAction p)

def handleCodeActionResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CodeAction) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (Server.handleCodeActionResolve p)

private def serializeRefLoc (loc : Lsp.RefInfo.Location) : Json :=
  Json.mkObj [
    ("startLine", toJson loc.startPosLine),
    ("startChar", toJson loc.startPosCharacter),
    ("endLine", toJson loc.endPosLine),
    ("endChar", toJson loc.endPosCharacter),
    ("parentDecl", match loc.parentDecl? with | some s => toJson s | none => Json.null)
  ]

private def serializeRefEntry (ident : Lsp.RefIdent) (info : Lsp.RefInfo) : Json :=
  let identJson := match ident with
    | .const m n => Json.mkObj [("kind", "c"), ("m", toJson m), ("n", toJson n)]
    | .fvar m i  => Json.mkObj [("kind", "f"), ("m", toJson m), ("i", toJson i)]
  Json.mkObj [
    ("ident", identJson),
    ("definition", match info.definition? with | some l => serializeRefLoc l | none => Json.null),
    ("usages", Json.arr (info.usages.map serializeRefLoc))
  ]

def collectSnapRefs (text : FileMap) (snap : SnapInput) : IO (Lsp.ModuleRefs × Lsp.Decls) := do
  let tree := combineInfoTrees text snap.env snap.stx snap.infoTrees
  findModuleRefs text #[tree] (localVars := true) |>.toLspModuleRefs

def encodeModuleRefs (version : Nat) (modName : String) (header : SnapInput)
    (parts : Array (Lsp.ModuleRefs × Lsp.Decls)) : IO String := do
  let mut mergedRefs : Lsp.ModuleRefs := ∅
  let mut mergedDecls : Lsp.Decls := ∅
  for (refs, decls) in parts do
    for (ident, info) in refs do
      mergedRefs := mergedRefs.alter ident fun
        | some existing => some {
            definition? := existing.definition?.orElse fun _ => info.definition?
            usages := existing.usages ++ info.usages
          }
        | none => some info
    mergedDecls := mergedDecls.insertMany decls
  let directImports := collectImports ⟨header.stx⟩
  let importsJson := directImports.map fun i =>
    Json.mkObj [
      ("module", toJson i.module),
      ("isPrivate", toJson i.isPrivate),
      ("isAll", toJson i.isAll),
      ("isMeta", toJson i.isMeta)
    ]
  let mut refEntries : Array Json := #[]
  for (ident, info) in mergedRefs do
    refEntries := refEntries.push (serializeRefEntry ident info)
  let payload := Json.mkObj [
    ("version", toJson version),
    ("module", toJson modName),
    ("isSetupFailure", toJson false),
    ("directImports", Json.arr importsJson),
    ("references", Json.arr refEntries),
    ("decls", toJson mergedDecls)
  ]
  return payload.compress

end LeapServer
