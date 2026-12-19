import Lean

open Lean Elab Command

/-- Logs ONLY when the command already has an error (including a kernel refusal).
    Speculative linting that retries only when a linter logged something misses this. -/
def errOnlyLinter : Linter where
  run stx := do
    if (← get).messages.hasErrors then
      logInfoAt stx "ERR_ONLY_LINTER_SAW_ERROR"

/-- Mutates an `IO.Ref` without logging anything, counting commands with vs without errors. -/
initialize lintCounts : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

def silentRefLinter : Linter where
  run _ := do
    let hasErr := (← get).messages.hasErrors
    lintCounts.modify fun (ok, err) => if hasErr then (ok, err + 1) else (ok + 1, err)

/-- Checks that a later command's declaration does not leak into the deferred linter's environment. -/
def envLeakLinter : Linter where
  run stx := do
    if (← getEnv).contains `laterDecl && !(← getEnv).contains `afterLaterDecl then
      if stx.prettyPrint.pretty.startsWith "def earlierDecl" then
        logInfoAt stx "ENV_LEAKED_LATER_DECL"

/-- Stateful linter recording `hasErrors` across consecutive commands in order. -/
initialize histLinter : StatefulLinter (Array Bool) Unit ←
  registerStatefulLinter (init := (#[] : Array Bool)) (τ := Unit)
    (post := fun stx prev _ _ _ => do
      let next := prev.push (← get).messages.hasErrors
      if stx.prettyPrint.pretty.startsWith "def checkHist" then
        logInfoAt stx m!"HIST={next}"
      return next)

/-- Forwarded command logging a direct Lean snapshot task (`logSnapshotTask`). -/
elab "childInfo" : command => do
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo "CHILD_SNAP_TASK") none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))

/-- Forwarded command logging a snapshot task and calling `liftCoreM <| addDecl` in the same elab body. -/
elab "childThenBadAx" : command => do
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo "CHILD_BEFORE_AX") none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))
  liftCoreM <| addDecl (.axiomDecl {
    name := `badAxInElab, levelParams := [],
    type := mkApp (mkConst ``Fin) (mkConst `badType), isUnsafe := false
  })

/-- Forwarded command logging Core info A immediately before an async refused `addDecl` in one `liftCoreM`. -/
elab "logAThenBadAx" : command => do
  liftCoreM do
    logInfo "CORE_A"
    addDecl (.axiomDecl {
      name := `badAxAfterCoreA, levelParams := [],
      type := mkApp (mkConst ``Fin) (mkConst `badType), isUnsafe := false
    })

/-- Forwarded command emptying `Core.State.snapshotTasks` (`Core.getAndEmptySnapshotTasks`). -/
elab "clearTasks" : command =>
  liftCoreM <| discard Core.getAndEmptySnapshotTasks

/-- Forwarded command adding a refused async axiom, moving its task behind a new `childInfo` via
    `Core.getAndEmptySnapshotTasks` and `logSnapshotTask`. -/
elab "moveBadAxAfterChild" : command => do
  liftCoreM <| addDecl (.axiomDecl {
    name := `badAxMoved, levelParams := [],
    type := mkApp (mkConst ``Fin) (mkConst `badType), isUnsafe := false
  })
  let old ← liftCoreM Core.getAndEmptySnapshotTasks
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo "CHILD_BEFORE_MOVED_AX") none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))
  for t in old do
    Lean.Elab.Command.logSnapshotTask t

/-- Forwarded command wrapping an async refused `addDecl` task inside an unfinished `BaseIO.asTask`. -/
elab "moveBadAxPending" : command => do
  liftCoreM <| addDecl (.axiomDecl {
    name := `badAxPending, levelParams := [],
    type := mkApp (mkConst ``Fin) (mkConst `badType), isUnsafe := false
  })
  let old ← liftCoreM Core.getAndEmptySnapshotTasks
  let task ← BaseIO.asTask do
    IO.sleep 100
    return Lean.Language.SnapshotTree.mk { diagnostics := .empty } old
  Lean.Elab.Command.logSnapshotTask { stx? := none, task, cancelTk? := none }

/-- Forwarded command reversing `Core.State.snapshotTasks`. -/
elab "reverseTasks" : command => do
  let old ← liftCoreM Core.getAndEmptySnapshotTasks
  for t in old.reverse do
    Lean.Elab.Command.logSnapshotTask t

/-- Forwarded command logging a snapshot task then calling `addDecl` under a Core-local `Elab.async true`. -/
elab "childThenAsyncBadAx" : command => do
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo "CHILD_BEFORE_ASYNC_AX") none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))
  liftCoreM <| withOptions (Elab.async.set · true) <| addDecl (.axiomDecl {
    name := `badAxCoreAsync, levelParams := [],
    type := mkApp (mkConst ``Fin) (mkConst `badType), isUnsafe := false
  })

/-- Forwarded command whose snapshot task logs an error and marks it reported (linters see `hasErrors`, CLI succeeds). -/
elab "childReportedErr" : command => do
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => do
    logError "HIDDEN_REPORTED_ERR"
    modify fun s => { s with messages := s.messages.markAllReported }) none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))

/-- Forwarded command logging info A, registering snapshot task C (inheriting A), then logging warning B. -/
elab "cmdOrderProbe" : command => do
  logInfo "ORDER_A"
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo "ORDER_C") none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))
  logWarning "ORDER_B"

/-- Forwarded command whose snapshot task inserts `` `probeKind `` into its own `messages.loggedKinds`. -/
elab "childWithKind" : command => do
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) =>
    modify fun s => { s with messages := { s.messages with loggedKinds := s.messages.loggedKinds.insert `probeKind } }) none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))

/-- Forwarded command seeding `messages.loggedKinds` with `` `probeKind ``. -/
elab "seedLoggedKind" : command =>
  modify fun s => { s with messages := { s.messages with loggedKinds := s.messages.loggedKinds.insert `probeKind } }

/-- Forwarded command elaborating an async refused theorem with `sorry`, then logging `NEXT`. -/
elab "forwardBad" : command => do
  let id := mkIdent `levelsBad
  Lean.Elab.Command.elabCommand (← `(theorem forwardedBad : True ∧ True := ⟨$id, by sorry⟩))
  logInfo "NEXT"

/-- Forwarded command logging an outer error before elaborating a theorem with `sorry` via `elabCommand`. -/
elab "outerErrThenGoodInner" : command => do
  logError "OUTER_ERROR"
  Lean.Elab.Command.elabCommand (← `(theorem goodInner : True := by sorry))

/-- Linter verifying `loggedKinds` survived message splicing and snapshot-task merging. -/
def loggedKindLinter : Linter where
  run stx := do
    if (← get).messages.loggedKinds.contains `probeKind then
      logInfoAt stx "LOGGED_KIND_PRESERVED"

/-- Linter verifying in-place linters under `Elab.async false` still see `childInfo`'s pending snapshot task,
    native proof diagnostics (`sorry`), and forced async kernel refusals in `snapshotTasks`. -/
def snapTasksLinter : Linter where
  run stx := do
    let s := stx.prettyPrint.pretty
    if s == "childBeforeSyncDef" || s == "childBeforeAsyncThm" then
      let msgs ← (← get).snapshotTasks.foldlM (init := #[]) fun acc t => do
        let tree := t.task.get
        let mut out := acc
        for snap in tree.getAll do
          for m in snap.diagnostics.msgLog.unreported do
            out := out.push (← m.data.toString)
        return out
      let hasChild := msgs.contains "CHILD_SNAP_TASK"
      let hasSorry := msgs.any (·.startsWith "declaration uses `sorry`")
      let hasKernelErr := msgs.any (·.startsWith "(kernel) unknown constant 'badType'")
      logInfoAt stx m!"INPLACE_SNAP child={hasChild} sorry={hasSorry} kerr={hasKernelErr}"

/-- Linter verifying async linters see exact `reported` order across command messages, tasks,
    `liftCoreM`, proof-local `logInfo`, and sibling commands (`Command.lean:292-315,569-574`). -/
def reportedOrderLinter : Linter where
  run stx := do
    let s := stx.prettyPrint.pretty
    if s == "cmdOrderProbe" || s == "logAThenBadAx" || s == "checkThenBadDef"
        || s == "checkThenInnerThm"
        || s.startsWith "theorem probeInner" || s.startsWith "def probeInnerDef" then
      let reps ← (← get).messages.reported.toArray.mapM fun m => do
        let sev := match m.severity with
          | .information => "info"
          | .warning => "warn"
          | .error => "err"
        return s!"{sev}:{← m.data.toString}"
      logInfoAt stx m!"REPORTED_ORDER={reps}"

initialize
  addLinter errOnlyLinter
  addLinter silentRefLinter
  addLinter envLeakLinter
  addLinter loggedKindLinter
  addLinter snapTasksLinter
  addLinter reportedOrderLinter
