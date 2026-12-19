import Aeneas

open Lean Elab Command

-- Abandoned theorem whose kernel check fails on references to it.
theorem badType : Nat := 7

-- Valid def followed by another def (overlaps with the first def's kernel check).
def earlierDecl : Nat := 1

def laterDecl : Nat := 2

-- Kernel-refused def followed by another def (overlaps with its kernel check).
def refusedDef : badType = badType := rfl

def afterLaterDecl : Nat := 3

-- Must flush `afterLaterDecl` first, count `refusedDef` in the error bucket exactly once,
-- and preserve the parent `auxDeclNGen` advance from deferred async linters.
run_cmd do
  let (ok, err) ← lintCounts.get
  let idx := (← getDeclNGen).idx
  logInfo m!"COUNTS ok={ok} err={err} idx={idx}"

-- Partial syntax (`suppressElabErrors`) skips ordinary linters (`runLintersAsync`) while still
-- running stateful linters (`runStatefulLintersAsync`), matching `Command.lean:936`.
def incompletePartial : Nat :=

run_cmd do
  let (ok, err) ← lintCounts.get
  let idx := (← getDeclNGen).idx
  logInfo m!"PARTIAL_COUNTS ok={ok} err={err} idx={idx}"

-- Stateful linter history across deferred commands and `#guard_msgs`.
def beforeGuard : Nat := 4

#guard_msgs in
def insideGuard : Nat := 5

def checkHist : Nat := 6

-- Snapshot preorder under outer `Elab.async true`: `asyncBad1`'s kernel refusal must precede
-- `asyncBad2`'s `sorry` warning, followed by `asyncBad2`'s refusal, then linters.
universe u
theorem levelsBad : True := (fun (_ : Type u) => True.intro) (ULift.{u} Unit)

macro "mixedAsync" : command => `(
  set_option Elab.async true in
  theorem asyncBad1 : True := levelsBad
  set_option Elab.async true in
  theorem asyncBad2 : True ∧ True := ⟨levelsBad, by sorry⟩
  def syncChecked : True := trivial
)

mixedAsync

-- Under outer `Elab.async true`, a synchronous refusal (`Elab.async false in`) precedes all
-- async proof task logs/refusals, precedes later synchronous command messages (`#check`), and
-- preserves `messages.loggedKinds` across message splicing.
macro "syncBeforeAsyncAndMsg" : command => `(
  seedLoggedKind
  set_option Elab.async true in
  theorem asyncBad3 : True := levelsBad
  set_option Elab.async true in
  theorem asyncBad4 : True ∧ True := ⟨levelsBad, by sorry⟩
  set_option Elab.async false in
  def syncBadInOuterTrue : badType = badType := rfl
  #check Nat
)

syncBeforeAsyncAndMsg

-- Direct Lean `logSnapshotTask` before a kernel-refused async def under outer `Elab.async true`.
macro "leanTaskBeforeRefusal" : command => `(
  childInfo
  def failingAfterChild : badType = badType := rfl
)

leanTaskBeforeRefusal

-- Imported `elab` logging a snapshot task then calling `liftCoreM <| addDecl` in the same body.
childThenBadAx

-- Snapshot task inserting `loggedKinds` before a valid deferred def: linters must see the kind.
macro "childKindThenDef" : command => `(
  childWithKind
  def okAfterChildKind : Nat := 1
)

childKindThenDef

-- Command logging A, snapshot task C (inheriting A), then warning B: async linters must see [A, B, A, C].
cmdOrderProbe

-- Core `logInfo "CORE_A"` before async refused `addDecl`: linter sees CORE_A twice, CLI prints it once.
logAThenBadAx

-- Clearing `Core.State.snapshotTasks` mid-command clears earlier tasks without dropping later proof diagnostics.
macro "clearTasksProbe" : command => `(
  childInfo
  theorem firstCleared : True := trivial
  clearTasks
  theorem lastAfterClear : True := by sorry
)

clearTasksProbe

-- Nested `where` helper refusal must precede the outer theorem's later `sorry` warning.
theorem outerWhere : True ∧ True := ⟨helper, by sorry⟩
where
  helper : True := levelsBad

-- Moving an async `addDecl`'s snapshot task after a new `childInfo` via `getAndEmptySnapshotTasks`.
moveBadAxAfterChild

-- Wrapping an async `addDecl`'s task inside a pending `BaseIO.asTask` wrapper still delivers refusal to linters and CLI.
moveBadAxPending

-- Reversing top-level `snapshotTasks` keeps `sorry` before the kernel refusal for both `theorem` and `def`.
macro "reverseBadThm" : command => `(
  theorem revBadThm : True ∧ True := ⟨levelsBad, by sorry⟩
  reverseTasks
)
reverseBadThm

macro "reverseBadDef" : command => `(
  def revBadDef : True ∧ True := ⟨levelsBad, by sorry⟩
  reverseTasks
)
reverseBadDef

-- Proof-local `logInfo "INNER"` before async kernel refusal: linter sees `[INNER, INNER, err]`, CLI prints `INNER` once.
theorem probeInner : True := by
  run_tac Lean.logInfo "INNER"
  exact levelsBad

-- Def body's own `logInfo "INNERDEF"` is inherited by its own `addDecl` task: `[INNERDEF, INNERDEF, err]`.
def probeInnerDef : True := by
  run_tac Lean.logInfo "INNERDEF"
  exact levelsBad

-- Earlier sibling `#check Nat` in a macro is NOT inherited by a subsequent top-level `def`'s Core `addDecl` task.
macro "checkThenBadDef" : command => `(
  #check Nat
  def badAfterCheck : badType = badType := rfl
)

checkThenBadDef

-- Earlier sibling `#check Nat` in a macro is NOT inherited by a subsequent theorem's proof task (`[Nat : Type, INNER, INNER, err]`).
macro "checkThenInnerThm" : command => `(
  #check Nat
  theorem probeAfterCheck : True := by
    run_tac Lean.logInfo "INNER2"
    exact levelsBad
)

checkThenInnerThm

-- Silent declaration in a macro after `#check Nat` preserves `loggedKinds` (`Message.lean:690-693`).
macro "checkThenSeedInBody" : command => `(
  #check Nat
  def seedInBody : Nat := by
    run_tac modifyThe Core.State fun s =>
      { s with messages := { s.messages with loggedKinds := s.messages.loggedKinds.insert `probeKind } }
    exact 0
)

checkThenSeedInBody

-- Forwarded `elabCommand` keeps async refusals in snapshot tasks (after `NEXT` and `sorry`) and isolates Core messages.
forwardBad
outerErrThenGoodInner

-- Earlier sibling error in a macro must not suppress `example`'s kernel check (`Command.lean:292-315`).
macro "badCheckThenExample" : command => `(
  #check noSuchThing
  example : True := levelsBad
)

badCheckThenExample

-- Same macro under outer `Elab.async false`: linters run in place before async proof tasks/refusals.
set_option Elab.async false

mixedAsync

-- Exclusively async declarations under outer `Elab.async false`: still interleave refusals with task logs.
macro "asyncOnlyUnderFalse" : command => `(
  set_option Elab.async true in
  theorem asyncOnly1 : True := levelsBad
  set_option Elab.async true in
  theorem asyncOnly2 : True ∧ True := ⟨levelsBad, by sorry⟩
)

asyncOnlyUnderFalse

-- Async def followed by direct Lean `logSnapshotTask` under outer `Elab.async false`.
macro "refusalBeforeLeanTask" : command => `(
  set_option Elab.async true in
  def failingBeforeChild : badType = badType := rfl
  childInfo
)

refusalBeforeLeanTask

-- Under outer `Elab.async false`, in-place linters still see `childInfo`'s snapshot task across
-- both a sync def and an async theorem proof task.
macro "childBeforeSyncDef" : command => `(
  childInfo
  def syncAfterChild : Nat := 1
)

childBeforeSyncDef

macro "childBeforeAsyncThm" : command => `(
  childInfo
  set_option Elab.async true in
  theorem thAfterChild : True := by sorry
  set_option Elab.async true in
  def asyncBadInPlace : badType = badType := rfl
)

childBeforeAsyncThm

-- Under outer `Elab.async false`, a Core-local `Elab.async true` override on `addDecl` keeps its
-- refusal asynchronous (invisible to in-place `errOnlyLinter`, reported after `childInfo`).
childThenAsyncBadAx

def syncRefused : badType = badType := rfl

-- Final count check after sync refused command.
run_cmd do
  let (ok, err) ← lintCounts.get
  logInfo m!"FINAL_COUNTS ok={ok} err={err}"
