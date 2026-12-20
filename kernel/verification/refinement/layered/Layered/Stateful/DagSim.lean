import LeapRefinement.Fixpoint
import Layered.Stateful.DagTypes
import Layered.Stateful.DagHost
import LeapRefinement.Statement.MultiProcessSoundness
import Layered.Host.PureProgramM6
import Layered.Host.M6Refinement
import Layered.Stateful.Module
import Layered.Stateful.ModuleDeclare
import Layered.Stateful.ModuleOpenImport
import Layered.Stateful.ModuleCommit
import Layered.Stateful.ModuleWriteBootstrap
import Layered.Stateful.ModuleReleaseMem
import Layered.Stateful.StepSim
import Layered.Stateful.PureSim
import Layered.Check.Unwind
import LeapRefinement.Statement.Runs
import LeapRefinement.Statement.Soundness
import LeapRefinement.EndStatement.Statement
import LeapRefinement.Statement.ConsistencyBridge
import LeapRefinement.Statement.AnswerSim
import LeapRefinement.Host.Concurrent

/-!
# Milestone 6d multi-process DAG simulation outline (`Layered.Stateful.DagSim`)

Outlines M6d against the rank-based site order
`InvImage (· < ·) W.rank`, establishing settled-prefix soundness across the DAG directly through
`HostSimM6`, `CertReg`, `dag_trace_sim`, and `soundDagTranscript_of_traceSim`:
1. The serial step graph (`StepSessionM6`, `StepGraphM6`, `ExecPinnedM6`, `held_owners_distinct`), `RunsM6`
   over the concurrent host `ExecToConcurrentM6` (`Layered.Stateful.DagHost`), `thaw_in_run`, `CallM6.entry`,
   `MultiProcess.ConsumerCallsCovered`. The pure call surface is in `LeapRefinement.Statement.MultiProcessAPI`.
2. Open-checkpoint tracking (`OpenCp`, `cpStep`, `cpStackAt`, `OwnsModule`, `IsRollbackAtM6`,
   `RollsBackToM6`), rank-based causal wiring `DagWiring F`, `HasBlake3CollisionM6`, `ReadableM6`,
   `ReadableDag`, rank-terminating settled-declaration pass (`AcceptedStateM6`, `stepOwn`,
   `moduleDecls`, `freezeSite`, `acceptedDagState`, `acceptedDag`, `acceptedDagState_saved`),
   `DepClosedM6`, `QuotEqNameM6`, and `AnswerHoldsM6`.
3. Certified product registry (`CertSection`, `CertSnapshot`, `CertFrozen`, `CertReg`) and
   process-wide M6 host simulation invariant (`HostSimM6`).
4. Single-site DAG simulation lemmas (`dag_step_import`, `dag_step_loadBootstrap`, `dag_step_thaw`)
   and simple-host step leaves (`dag_step_local_simple`, `dag_step_import_simple`,
   `dag_step_loadBootstrap_simple`, `dag_step_thaw_simple`) connecting `Layered.Stateful.Module*`
   to `Model.KM.Inv`, `QuotEqNameM6`, `Model.ArtifactsCertified`, and `AcceptedSyncM6`.
5. Well-founded strong induction along `W.wf` (`dag_trace_sim`), settled-prefix soundness
   (`soundDagTranscript_of_traceSim`, `m6_depClosed_consistent`), and top-level assembly
   (`pure_kernel_sound_multi_process`, `kernel_sound_multi_process_assembled`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session
open Leap.Host (Cursor)

attribute [local instance] Classical.propDecidable


/-- The 14 non-checkpoint session calls lifted to `HostStateM6`,
preserving `tokens`, `nextTokenEvent`, `modTokens`, `nextModToken`, `frozens`, `nextFrozenId`,
and `nextOwner`. -/
def StepSessionNonCpM6 (c : Call) (pre : MultiProcess.HostState) (ret : CallReturn c) (post : MultiProcess.HostState) :
    Prop :=
  match c, ret with
  | .newInput threads, retId =>
      ∃ inp', parse.Input.new threads = .ok inp' ∧ retId = pre.nextInputId ∧
        post = pre.allocInput inp'
  | .mkStrName iid pfx s, h =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hs : s.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.Input.str_name inp pfx (stringToStr s hs) = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .mkNumName iid pfx k, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.num_name inp pfx k = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .level iid u, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.level inp u = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .node iid e, h =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.node inp e = .ok (h, inp') ∧
        post = pre.updateInput iid inp'
  | .declare iid d, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        declaration.Input.declare inp d = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .flush iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.flush inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .whnfUnder iid ps e n, r =>
      ∃ (inp : _) (inp' : _) (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.whnf_under inp (listToVec ps hp) e n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .inferUnder iid ps e n, r =>
      ∃ (inp : _) (inp' : _) (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.infer_under inp (listToVec ps hp) e n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .defEqUnder iid ps a b n, r =>
      ∃ (inp : _) (inp' : _) (hp : ps.length ≤ Usize.max), pre.inputs iid = some inp ∧
        parse.query.Input.is_def_eq_under inp (listToVec ps hp) a b n = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .inspect iid op, r =>
      ∃ inp, pre.inputs iid = some inp ∧ op.run inp = .ok r ∧ post = pre
  | .viewOp iid op, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧ op.run inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .releaseCheckingMemory iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.release_checking_memory inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | .takeRelease iid, r =>
      ∃ inp inp', pre.inputs iid = some inp ∧
        parse.Input.take_large_checking_release inp = .ok (r, inp') ∧
        post = pre.updateInput iid inp'
  | _, _ => False

/-- All 17 session calls on `HostStateM6`: checkpoint ownership is
read directly from `Input.transaction` and `Checkpoint.owner`, with `checkpoint` draw-explicit. -/
def StepSessionM6 (c : Call) (pre : MultiProcess.HostState) (ret : CallReturn c) (post : MultiProcess.HostState) : Prop :=
  match c, ret with
  | .checkpoint iid, ret =>
      ∃ inp inp1 flushRet,
        pre.inputs iid = some inp ∧
        parse.Input.flush inp = .ok (flushRet, inp1) ∧
        match flushRet with
        | .Err e =>
            ret = .Err e ∧ post = pre.updateInput iid inp1
        | .Ok () =>
            ∃ drawAns nextOwner' inp' rawRet,
              DrawOwner pre.nextOwner drawAns nextOwner' ∧
              parse.transaction.Input.checkpoint_after_flush inp1 drawAns = .ok (rawRet, inp') ∧
              match rawRet with
              | .Ok cp =>
                  ret = .Ok (pre.nextTokenEvent, 0) ∧
                  post = { (pre.updateInput iid inp').allocToken cp with nextOwner := nextOwner' }
              | .Err e =>
                  ret = .Err e ∧
                  post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | .commitCheckpoint iid tid, ret =>
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        parse.transaction.Input.commit_checkpoint inp cp = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | .rollbackCheckpoint iid tid, ret =>
      ∃ inp inp' cp,
        pre.inputs iid = some inp ∧
        pre.tokens tid = some cp ∧
        parse.transaction.Input.rollback inp cp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropToken tid
  | c, ret => StepSessionNonCpM6 c pre ret post

/-- One normally returning M6 step. -/
def StepGraphM6 (st : MultiProcess.HostState) (ev : MultiProcess.CallEvent) : Prop :=
  ev.pre = ev.hostObs.apply st ∧
  match ev with
  | ⟨.session c, pre, ret, post, _⟩ =>
      StepSessionM6 c pre ret post
  | ⟨.newRoot threads, pre, ret, post, _⟩ =>
      ∃ inp',
        parse.Input.new_root threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'
  | ⟨.nameNativeModule iid idx nm, pre, ret, post, _⟩ =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hn : nm.toUTF8.size ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.name_native_module inp idx (stringToStr nm hn) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.registerUnexposedDefs iid idx names, pre, ret, post, _⟩ =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hn : names.length ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.register_unexposed_defs inp idx (MultiProcess.abiSlice names hn) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.enterRootView iid idx nm imports mask exposeAll exposed, pre, ret, post, _⟩ =>
      ∃ (inp : parse.Input) (inp' : parse.Input) (hn : nm.toUTF8.size ≤ Usize.max)
        (hi : imports.length ≤ Usize.max) (hm : mask.length ≤ Usize.max) (hp : exposed.length ≤ Usize.max),
        pre.inputs iid = some inp ∧
        parse.views.Input.enter_root_view inp idx (stringToStr nm hn)
          (MultiProcess.abiSlice imports hi) (MultiProcess.abiSlice mask hm) exposeAll (MultiProcess.abiSlice exposed hp) = .ok (ret, inp') ∧
        post = pre.updateInput iid inp'
  | ⟨.beginModuleArtifact iid arg, pre, ret, post, _⟩ =>
      ∃ inp inp' rawArg draw₁ draw₂ midOwner nextOwner' rawRet,
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        DrawOwner pre.nextOwner draw₁ midOwner ∧
        DrawOwner midOwner draw₂ nextOwner' ∧
        beginModuleArtifactDraw draw₁ draw₂ inp rawArg = .ok (rawRet, inp') ∧
        match rawRet with
        | .Ok rawCp =>
            ret = .Ok pre.nextModToken ∧
            post = { (pre.updateInput iid inp').allocModToken rawCp with nextOwner := nextOwner' }
        | .Err e =>
            ret = .Err e ∧
            post = { pre.updateInput iid inp' with nextOwner := nextOwner' }
  | ⟨.commitModuleArtifact iid cp arg prov, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp rawArg rawRet,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        arg.AtABI rawArg ∧
        parse.artifact.io.Input.commit_module_artifact
          inp rawCp rawArg (MultiProcess.abiProvenance prov) = .ok (rawRet, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp ∧
        match rawRet with
        | .Ok sec => ret = .Ok (MultiProcess.bytesOfU8List sec.bytes.val, MultiProcess.digestOfArray sec.hash)
        | .Err e => ret = .Err e
  | ⟨.rollbackModuleArtifact iid cp, pre, ret, post, _⟩ =>
      ∃ inp inp' rawCp,
        pre.inputs iid = some inp ∧
        pre.modTokens cp = some rawCp ∧
        parse.artifact.Input.rollback_module_artifact inp rawCp = .ok (ret, inp') ∧
        post = (pre.updateInput iid inp').dropModToken cp
  | ⟨.importModuleArtifact iid arg bytes hash, pre, ret, post, _⟩ =>
      ∃ (inp : _) (inp' : _) (rawArg : _) (hb : bytes.length ≤ Usize.max) (draw₁ : _) (draw₂ : _) (midOwner : _) (nextOwner' : _) (rawRet : _),
        pre.inputs iid = some inp ∧
        arg.AtABI rawArg ∧
        DrawOwner pre.nextOwner draw₁ midOwner ∧
        DrawOwner midOwner draw₂ nextOwner' ∧
        importModuleArtifactDraw draw₁ draw₂
          inp rawArg (MultiProcess.abiBytes bytes hb) (MultiProcess.abiDigest hash) = .ok (rawRet, inp') ∧
        post = { pre.updateInput iid inp' with nextOwner := nextOwner' } ∧
        match rawRet with
        | .Ok p => ret = .Ok (MultiProcess.provenanceOfRaw p)
        | .Err e => ret = .Err e
  | ⟨.writeBootstrap iid _path secs tc, pre, ret, post, _⟩ =>
      ∃ inp,
        pre.inputs iid = some inp ∧
        post = pre ∧
        match ret with
        | .Ok bytes => WriteBootstrapBytes inp secs tc bytes
        | .Err _ => True
  | ⟨.loadBootstrapMapped bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ (backing : MultiProcess.Backing) (rawRet : _),
        BackingBytes backing bytes ∧
        LoadBootstrapStep false backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e => ret = .Err e ∧ post = pre
  | ⟨.loadBootstrapMappedRoot bytes secs tc threads, pre, ret, post, _⟩ =>
      ∃ (backing : MultiProcess.Backing) (rawRet : _),
        BackingBytes backing bytes ∧
        LoadBootstrapStep true backing secs tc threads rawRet ∧
        match rawRet with
        | .Ok inp' => ret = .Ok pre.nextInputId ∧ post = pre.allocInput inp'
        | .Err e => ret = .Err e ∧ post = pre
  | ⟨.freeze iid, pre, ret, post, _⟩ =>
      ∃ inp rawRet,
        pre.inputs iid = some inp ∧
        snapshot.thaw.freeze inp = .ok rawRet ∧
        match rawRet with
        | .Ok arcFr =>
            ret = .Ok pre.nextFrozenId ∧
            post = (pre.dropInput iid).allocFrozen arcFr
        | .Err (e, inp') =>
            ret = .Err e ∧
            post = pre.updateInput iid inp'
  | ⟨.thaw fid threads, pre, ret, post, _⟩ =>
      ∃ arcFr inp',
        pre.frozens fid = some arcFr ∧
        snapshot.thaw.thaw' arcFr threads = .ok inp' ∧
        ret = pre.nextInputId ∧
        post = pre.allocInput inp'
  | ⟨.checkerPool _, pre, ret, post, _⟩ =>
      ∃ ch,
        ret = pre.nextPoolId ∧
        post = pre.allocPool ch
  | ⟨.cloneCheckers pid, pre, ret, post, _⟩ =>
      ∃ ch ch',
        pre.pools pid = some ch ∧
        parse.checkers.Checkers.Insts.CoreCloneClone.clone ch = .ok ch' ∧
        ret = pre.nextPoolId ∧
        post = pre.allocPool ch'
  | ⟨.bindCheckers iid pid, pre, ret, post, _⟩ =>
      ∃ inp ch inp',
        pre.inputs iid = some inp ∧
        pre.pools pid = some ch ∧
        parse.Input.bind_checkers inp ch = .ok inp' ∧
        ret = () ∧
        post = (pre.updateInput iid inp').dropPool pid

/-- Serial step-graph prefix pinned to build `b`. -/
inductive ExecPinnedM6 (b : BuildIdentity) : List MultiProcess.CallEvent → Prop where
  | nil : b.kernel = extractedImage → ExecPinnedM6 b ([] : List _)
  | snoc {p : List MultiProcess.CallEvent} {ev : MultiProcess.CallEvent} :
      ExecPinnedM6 b p → StepGraphM6 (MultiProcess.endState p) ev → ExecPinnedM6 b (p ++ [ev])

/-- The owners of checkpoints the caller currently holds in `st`. -/
def heldOwners (st : MultiProcess.HostState) (o : U64) : Prop :=
  (∃ tid cp, st.tokens tid = some cp ∧ cp.owner = o) ∨
  (∃ m mcp, st.modTokens m = some mcp ∧ (mcp.publication.owner = o ∨ mcp.module.owner = o))

section HeldOwnersDistinctSection
set_option autoImplicit false
namespace HeldOwnersDistinctProof

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check Layered.Session Leap.Refinement.Fixpoint
open Lean Elab Meta Command Tactic

/-! ### 1. Automated `.transaction` preservation framework (`KeepsTx`) -/

universe u v

class KeepsTx (α : Type u) where
  keeps : Option U64 → α → Prop

local instance (priority := low) keepsTxUntracked {α : Type u} : KeepsTx α := ⟨fun _ _ => True⟩
local instance : KeepsTx parse.Input := ⟨fun tx inp => inp.transaction = tx⟩
local instance {α : Type u} {β : Type v} [KeepsTx α] [KeepsTx β] : KeepsTx (α × β) :=
  ⟨fun tx p => KeepsTx.keeps tx p.1 ∧ KeepsTx.keeps tx p.2⟩
local instance {α : Type u} {β : Type v} [KeepsTx α] [KeepsTx β] : KeepsTx (α ⊕ β) :=
  ⟨fun tx => Sum.elim (KeepsTx.keeps tx) (KeepsTx.keeps tx)⟩
local instance : KeepsTx (core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
    (core.io.error.Error × parse.Input)) :=
  ⟨fun tx r => match r with | .Ok _ => True | .Err p => p.2.transaction = tx⟩
local instance : KeepsTx declaration.Input.declare.closure_1 :=
  ⟨fun tx c => c.2.2.1.transaction = tx⟩

private theorem tx_bind_eq_ok {α : Type u} {β : Type v} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = Result.ok out) :
    ∃ v, a = Result.ok v ∧ k v = Result.ok out := by
  cases a using Result.cases with
  | ret v => exact ⟨v, rfl, by simpa using call⟩
  | vis i k' => exact (vis_not_ok ((bind_vis i k' k).symm.trans call)).elim
  | div => exact (div_not_ok ((bind_div k).symm.trans call)).elim

private theorem tx_uncurry_projections {α : Type u} {β : Type v} {γ : Sort _}
    (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p; rfl

private theorem fail_not_ok {α : Type u} {e : Error} {v : α} (h : Result.fail e = Result.ok v) : False :=
  vis_not_ok h

private def txFramePrefix : Name := `Layered.Stateful.HeldOwnersDistinctProof.TxFrames

private partial def findTxInput (x : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``parse.Input then
    return some x
  else if ty.isAppOfArity ``Prod 2 then
    if let some e ← findTxInput (← mkAppM ``Prod.fst #[x]) ty.appFn!.appArg! then
      return some e
    else
      findTxInput (← mkAppM ``Prod.snd #[x]) ty.appArg!
  else
    return none

private def txFrameParameters (fnName : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels fnName
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) fnName
    | return Array.replicate arity false
  if info.declNames.size != 1 then return Array.replicate arity false
  let fiName := fnName ++ `fixpoint_induct
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let all ← forallTelescope (← inferType fn)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fixed ← forallTelescope (← inferType fi) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return all.map (fun x => fixed.contains x)

private def txFrameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

private def txFrameType (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  forallTelescopeReducing (← inferType fn) fun xs result => do
    let mut foundInput := none
    for x in xs do
      if let some found ← findTxInput x (← inferType x) then
        foundInput := some found
        break
    let some inp := foundInput | throwError "parse.Input argument not found for {fn}"
    let tx ← mkAppM ``parse.Input.transaction #[inp]
    unless result.isAppOfArity ``Result 1 do
      throwError "expected Result return for {fn}, got {result}"
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let keeps ← mkAppM ``KeepsTx.keeps #[tx, out]
      let implication ← mkArrow eq keeps
      mkForallFVars ((txFrameArgs xs parameters).push out) implication

private theorem tx_bind_step {α : Type u} {β : Type v} {a : Result α} {k : α → Result β} {out : β} {P : Prop}
    (call : Aeneas.Std.bind a k = Result.ok out) (next : ∀ x, a = Result.ok x → k x = Result.ok out → P) : P := by
  obtain ⟨x, step, run⟩ := tx_bind_eq_ok call
  exact next x step run

private theorem tx_bind_frame {α : Type u} {β : Type v} [KeepsTx α] [KeepsTx β] {tx : Option U64}
    {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = Result.ok out)
    (step : ∀ x, a = Result.ok x → KeepsTx.keeps tx x)
    (rest : ∀ x, KeepsTx.keeps tx x → k x = Result.ok out → KeepsTx.keeps tx out) :
    KeepsTx.keeps tx out := by
  obtain ⟨x, run, next⟩ := tx_bind_eq_ok call
  exact rest x (step x run) next

private def txUnwindStep (h : Ident) : TacticM Unit := withMainContext do
  let ld ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars ld.type
  let some (_, lhs, _) := ty.eq? | throwError "tx_unwind: expected equation"
  let lhs := lhs.consumeMData
  if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    -- Keep the run equation for opaque steps. For a branch returning an input,
    -- prove its frame once so the continuation need not split over its alternatives.
    let tracksInput := ((← inferType x).find? (·.isConstOf ``parse.Input)).isSome
    if !x.isAppOf ``Result.ok && !tracksInput then
      evalTactic (← `(tactic| refine tx_bind_step $h:ident ?_; clear $h:ident; intro _ _ $h:ident))
      return
    if x.isAppOf ``dite || x.isAppOf ``ite || (← isMatcherApp x) then
      let v := mkIdent (← mkFreshUserName `bound)
      let frame := mkIdent (← mkFreshUserName `boundFrame)
      evalTactic (← `(tactic| refine tx_bind_frame $h:ident ?_ ?_ <;> clear $h:ident))
      evalTactic (← `(tactic| intro _ $h:ident))
      let step :: rest ← getGoals | failure
      setGoals rest
      evalTactic (← `(tactic| intro $v:ident $frame:ident $h:ident))
      Layered.Check.unwindDestruct v
      setGoals (step :: (← getGoals))
      return
  if lhs.isAppOf ``Aeneas.Std.uncurry then
    let args := lhs.getAppArgs
    let step ← mkAppM ``tx_uncurry_projections #[args[3]!, args[4]!]
    let proof ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[step], ld.toExpr]
    let goal ← (← getMainGoal).assert h.getId (← inferType proof) proof
    let (_, goal) ← goal.intro1P
    replaceMainGoal [← goal.clear ld.fvarId]
  else
    let saved ← saveState
    try
      Layered.Check.unwindStepCore h #[] ty
    catch e =>
      saved.restore
      unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throw e
      let v := mkIdent (← mkFreshUserName `bound)
      let eq := mkIdent (← mkFreshUserName `boundRun)
      evalTactic (← `(tactic|
        obtain ⟨$v:ident, $eq:ident, $h:ident⟩ := tx_bind_eq_ok $h:ident))
      Layered.Check.unwindDestruct v

local elab "tx_unwind_step " h:ident : tactic => txUnwindStep h
local macro "tx_unwind " h:ident : tactic => `(tactic| repeat' tx_unwind_step $h:ident)

local elab "tx_name_last " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

local elab "tx_intro_fixed " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let k := (← txFrameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN k
  replaceMainGoal [g]

private def applyTxRuleToHyp (hyp : LocalDecl) (localFrames : Array (Name × Name)) :
    TacticM (Option Ident) := withMainContext do
  let ty ← instantiateMVars hyp.type
  let some (_, lhs, rhs) := ty.eq? | return none
  unless rhs.consumeMData.isAppOf ``Result.ok do return none
  let lhs := lhs.consumeMData
  let head := lhs.getAppFn.consumeMData
  let mut ruleExpr? : Option Expr := none
  if head.isFVar then
    let fname := (← head.fvarId!.getDecl).userName
    for (loopNm, ihNm) in localFrames do
      if fname == loopNm then
        if let some ihDecl := (← getLCtx).findFromUserName? ihNm then
          ruleExpr? := some ihDecl.toExpr
  else if head.isConst then
    let cname := head.constName!
    let thmName := txFramePrefix ++ cname ++ `kept
    if (← getEnv).contains thmName then
      ruleExpr? := some (← mkConstWithFreshMVarLevels thmName)
  let some ruleExpr := ruleExpr? | return none
  let (mvars, _, _) ← forallMetaTelescopeReducing (← inferType ruleExpr)
  if mvars.isEmpty then return none
  let lastMVar := mvars.back!
  unless ← isDefEq (← inferType lastMVar) ty do return none
  lastMVar.mvarId!.assign hyp.toExpr
  let proof ← instantiateMVars (mkAppN ruleExpr mvars)
  if (← proof.hasExprMVar |> pure) then
    for mv in mvars do
      unless ← mv.mvarId!.isAssigned do
        let mvTy ← instantiateMVars (← inferType mv)
        if let some inst ← synthInstance? mvTy then
          mv.mvarId!.assign inst
  let proof ← instantiateMVars proof
  let factNm ← mkFreshUserName `txFact
  let factTy ← instantiateMVars (← inferType proof)
  let g ← (← getMainGoal).assert factNm factTy proof
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  return some (mkIdent factNm)

private def finishTxFrame (call : Ident) (localFrames : Array (Name × Name)) : TacticM Unit := do
  withMainContext do
    let callDecl ← getLocalDeclFromUserName call.getId
    let callTy ← instantiateMVars callDecl.type
    if let some (_, lhs, _) := callTy.eq? then
      let lhs := lhs.consumeMData
      if lhs.isAppOf ``Result.fail then
        evalTactic (← `(tactic| exact (vis_not_ok $call:ident).elim))
        return
      if lhs.isAppOf ``Result.div then
        evalTactic (← `(tactic| exact (div_not_ok $call:ident).elim))
        return
      if lhs.isAppOf ``Result.ok then
        evalTactic (← `(tactic| have hOkEq := Result.ok_injective $call:ident; try cases hOkEq))
  if (← getGoals).isEmpty then return
  let mut facts : Array Ident := #[]
  let decls ← withMainContext do
    pure ((← getLCtx).decls.toArray.filterMap id)
  for ld in decls do
    if ld.isImplementationDetail then continue
    if ld.type.isAppOf ``KeepsTx.keeps then facts := facts.push (mkIdent ld.userName)
    if let some f ← applyTxRuleToHyp ld localFrames then
      facts := facts.push f
  let casesAt ← withMainContext do
    let mut eqs : Array Ident := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      if let some (_, lhs, rhs) := ty.eq? then
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        let isCtor (e : Expr) :=
          e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr || e.isAppOf ``Prod.mk ||
          e.isAppOf ``Option.some || e.isAppOf ``Option.none ||
          e.isAppOf ``core.result.Result.Ok || e.isAppOf ``core.result.Result.Err
        if lhs.isFVar && isCtor rhs then
          eqs := eqs.push (mkIdent ld.userName)
        else if rhs.isFVar && isCtor lhs then
          let rev ← mkAppM ``Eq.symm #[ld.toExpr]
          let n ← mkFreshUserName `caseEq
          let g ← (← getMainGoal).assert n (← inferType rev) rev
          let (_, g) ← g.intro1P
          replaceMainGoal [g]
          eqs := eqs.push (mkIdent n)
    pure eqs
  evalTactic (← `(tactic|
    try dsimp only at $[$facts]* ⊢))
  evalTactic (← `(tactic|
    try simp only [KeepsTx.keeps, true_and, and_true, Sum.elim_inl, Sum.elim_inr,
      Prod.fst, Prod.snd, $[$casesAt:ident],*] at $[$facts]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    -- Extract equality/conjunction facts (excluding `Sum.elim` / `match` facts) to rewrite all facts & goal
    let (eqFacts, otherFacts) ← withMainContext do
      let mut eqs : Array Ident := #[]
      let mut others : Array Ident := #[]
      for f in facts do
        let ld ← getLocalDeclFromUserName f.getId
        let ty ← instantiateMVars ld.type
        if ty.isEq || ty.isAppOf ``And then
          eqs := eqs.push f
        else
          others := others.push f
      pure (eqs, others)
    unless eqFacts.isEmpty do
      evalTactic (← `(tactic|
        try simp only [$[$eqFacts:ident],*] at $[$otherFacts]* ⊢))
    unless (← getUnsolvedGoals).isEmpty do
      evalTactic (← `(tactic|
        repeat' first
          | trivial
          | rfl
          | assumption
          | constructor))
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let target ← getMainTarget
      throwError "tx frame goal unsolved: {target}"

local elab "finish_tx_frame " call:ident : tactic => finishTxFrame call #[]
local elab "finish_tx_loop " call:ident loop:ident ih:ident : tactic =>
  finishTxFrame call #[(loop.getId, ih.getId)]
local syntax "finish_tx_mutual " ident "[" (ident ident),* "]" : tactic
local elab_rules : tactic
  | `(tactic| finish_tx_mutual $call:ident [ $[$fns:ident $ihs:ident],* ]) =>
    finishTxFrame call (fns.zip ihs |>.map fun (a, b) => (a.getId, b.getId))

local elab "derive_tx_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let thmName := txFramePrefix ++ declName ++ `kept
  let thmIdent := mkIdent (`_root_ ++ thmName)
  let frameName := txFramePrefix ++ declName ++ `Type
  let frameIdent := mkIdent (`_root_ ++ frameName)
  let recursive ← liftTermElabM do
    let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) declName | return false
    return info.declNames.size == 1
  liftTermElabM do
    let levels := (← getConstInfo declName).levelParams
    let pred ← txFrameType (mkConst declName (levels.map mkLevelParam)) (← txFrameParameters declName)
    addDecl (.defnDecl {
      «name» := frameName
      levelParams := levels
      type := mkSort .zero
      value := pred
      hints := .regular 0
      safety := .safe })
  if recursive then
    elabCommand (← `(command|
      theorem $thmIdent:ident : $frameIdent := by
        unfold $frameIdent
        tx_intro_fixed $fn
        partial_induct $fn
        intro loop ih
        intros
        tx_name_last call
        tx_unwind call
        all_goals finish_tx_loop call loop ih))
  else
    elabCommand (← `(command|
      theorem $thmIdent:ident : $frameIdent := by
        unfold $frameIdent
        intros
        tx_name_last call
        unfold $fn at call
        tx_unwind call
        all_goals finish_tx_frame call))

/-! ### 2. All non-checkpoint `.transaction` preservation lemmas -/

private theorem guarded_tx_kept {T T1 : Type _}
    {inst : core.ops.function.FnOnce T1 parse.Input
      ((core.result.Result T (error_ast.Error error.Diagnostic)) × parse.Input)}
    {self : parse.Input} {f : T1} {out}
    (hf : ∀ inp out', inst.call_once f inp = Result.ok out' → out'.2.transaction = inp.transaction)
    (h : parse.Input.guarded inst self f = Result.ok out) :
    out.2.transaction = self.transaction := by
  unfold parse.Input.guarded at h
  obtain ⟨⟨r, self1⟩, hcall, hok⟩ := tx_bind_eq_ok h
  have := Result.ok_injective hok
  subst this
  exact hf { self with transaction_failed := true } (r, self1) hcall

-- Basic builders, views, memory, freeze, thaw helpers
derive_tx_frame Kernel.parse.Input.str_name
derive_tx_frame Kernel.parse.Input.num_name
derive_tx_frame Kernel.parse.Input.level
derive_tx_frame Kernel.parse.Input.node
derive_tx_frame Kernel.parse.Input.into_root
derive_tx_frame Kernel.parse.Input.take_large_checking_release
derive_tx_frame Kernel.parse.Input.thaw_views
derive_tx_frame Kernel.parse.Input.freeze_views
derive_tx_frame Kernel.parse.transaction.Input.transaction_result
derive_tx_frame Kernel.declaration.identical.Input.forget_fingerprints
derive_tx_frame Kernel.parse.views.Input.name_native_module
derive_tx_frame Kernel.parse.views.Input.register_unexposed_defs
derive_tx_frame Kernel.parse.views.Input.refresh_context
derive_tx_frame Kernel.parse.Input.clear_dependencies
derive_tx_frame Kernel.parse.transaction.Input.clear_checking_stores
derive_tx_frame Kernel.parse.transaction.Input.clear_checking_stores_for_mask
derive_tx_frame Kernel.parse.views.Input.restore_partial_definitions
derive_tx_frame Kernel.parse.views.Input.enter_module_view
derive_tx_frame Kernel.parse.views.Input.enter_root_view
derive_tx_frame Kernel.parse.Input.release_checking_memory_loop
derive_tx_frame Kernel.parse.pages.Budget.visit_input
derive_tx_frame Kernel.parse.pages.trim
derive_tx_frame Kernel.parse.pages.trim_decoded_pages
derive_tx_frame Kernel.parse.Input.release_checking_memory
derive_tx_frame Kernel.parse.views.Input.display
derive_tx_frame Kernel.parse.views.Input.display_name
derive_tx_frame Kernel.parse.views.Input.relocate_minted_prefix
derive_tx_frame Kernel.parse.views.Input.minted_prefix
derive_tx_frame Kernel.parse.views.Input.view_declaration_name_loop
derive_tx_frame Kernel.parse.views.Input.view_declaration_name
derive_tx_frame Kernel.parse.views.Input.declaration_name
derive_tx_frame Kernel.parse.views.Input.replay_declaration_name
derive_tx_frame Kernel.snapshot.thaw.freeze_within
derive_tx_frame Kernel.snapshot.thaw.freeze

-- Flush and query
derive_tx_frame Kernel.parse.Input.join_abandoned_loop
derive_tx_frame Kernel.parse.Input.join_abandoned
derive_tx_frame Kernel.parse.Input.pooled_store
derive_tx_frame Kernel.parse.Input.dispatch_loop
derive_tx_frame Kernel.parse.Input.dispatch
derive_tx_frame Kernel.parse.Input.release_batch
derive_tx_frame Kernel.parse.Input.dispatch_batch
derive_tx_frame Kernel.parse.Input.recheck
derive_tx_frame Kernel.parse.Input.settle_batch_loop
derive_tx_frame Kernel.parse.Input.settle_batch
derive_tx_frame Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once

theorem _root_.Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.parse.Input.check_queued_with_order.kept
    (self : parse.Input) (store_budget : Usize × Usize) (use_ns_lex : Bool) (out)
    (h : parse.Input.check_queued_with_order self store_budget use_ns_lex = Result.ok out) :
    KeepsTx.keeps self.transaction out := by
  unfold parse.Input.check_queued_with_order at h
  tx_unwind h
  · have := Result.ok_injective h; subst this; exact ⟨trivial, rfl⟩
  · refine ⟨trivial, guarded_tx_kept ?_ h⟩
    intro inp out' hc
    exact (TxFrames.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once.kept
      (store_budget, use_ns_lex) inp out' hc).2

derive_tx_frame Kernel.parse.Input.flush_with_order
derive_tx_frame Kernel.parse.Input.flush
derive_tx_frame Kernel.parse.Input.string_literal_support
derive_tx_frame Kernel.parse.Input.check_string_literals_loop
derive_tx_frame Kernel.parse.Input.check_string_literals
derive_tx_frame Kernel.parse.query.Input.query_loop0_loop0
derive_tx_frame Kernel.parse.query.Input.query_loop0
derive_tx_frame Kernel.parse.query.Input.query'
derive_tx_frame Kernel.parse.query.Input.whnf_under
derive_tx_frame Kernel.parse.query.Input.infer_under
derive_tx_frame Kernel.parse.query.Input.is_def_eq_under

-- Bootstrap decode
derive_tx_frame Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy
derive_tx_frame Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0
derive_tx_frame Kernel.parse.views.bootstrap.Input.restore_bootstrap_module
derive_tx_frame Kernel.parse.artifact.io.bootstrap.read_module_loop0
derive_tx_frame Kernel.parse.artifact.io.bootstrap.read_module
derive_tx_frame Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations
derive_tx_frame Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
derive_tx_frame Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
derive_tx_frame Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry

-- Shared decl/replay helpers
derive_tx_frame Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0
derive_tx_frame Kernel.parse.Input.check_uninterpreted_expr_loop0
derive_tx_frame Kernel.parse.Input.check_uninterpreted_expr
derive_tx_frame Kernel.parse.Input.insert_decl_arc
derive_tx_frame Kernel.parse.Input.insert_decl
derive_tx_frame Kernel.parse.Input.mutual_definitions_loop0_loop0
derive_tx_frame Kernel.parse.Input.mutual_definitions_loop0
derive_tx_frame Kernel.parse.Input.mutual_definitions
derive_tx_frame Kernel.declaration.Input.mutual_definition_block_loop
derive_tx_frame Kernel.declaration.Input.mutual_definition_block

theorem _root_.Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.quotient.check_primitive.kept {cfg : limits.Config}
    (input : parse.Input) (d : env.Decl) (kind : Str) (quot mk : U32) (eq : Option U32) (out)
    (h : quotient.check_primitive cfg input d kind quot mk eq = Result.ok out) :
    KeepsTx.keeps input.transaction out := by
  unfold quotient.check_primitive at h
  tx_unwind h
  all_goals finish_tx_frame h

derive_tx_frame Kernel.quotient.check_replayed
derive_tx_frame Kernel.quotient.prerequisite
derive_tx_frame Kernel.quotient.declare

-- Artifact replay
derive_tx_frame Kernel.parse.artifact.arena.read_tables_loop0_loop0
derive_tx_frame Kernel.parse.artifact.arena.read_tables_loop0
derive_tx_frame Kernel.parse.artifact.arena.read_tables
derive_tx_frame Kernel.parse.artifact.arena.read_terms_loop
derive_tx_frame Kernel.parse.artifact.arena.read_terms
derive_tx_frame Kernel.parse.views.Input.register_artifact_declaration
derive_tx_frame Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
derive_tx_frame Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
derive_tx_frame Kernel.parse.artifact.decls.BlockReader.read_block_loop0
derive_tx_frame Kernel.parse.artifact.decls.BlockReader.read_block
derive_tx_frame Kernel.parse.artifact.decls.Directory.read_block_loop
derive_tx_frame Kernel.parse.artifact.decls.Directory.read_block
derive_tx_frame Kernel.parse.artifact.decls.read_blocks_loop
derive_tx_frame Kernel.parse.artifact.decls.read_blocks
derive_tx_frame Kernel.parse.artifact.decls.read_directory_loop
derive_tx_frame Kernel.parse.artifact.decls.read_directory
derive_tx_frame Kernel.parse.artifact.replay

-- Inductive & declare
derive_tx_frame Kernel.inductive.block_header
derive_tx_frame Kernel.inductive.check_block_literals_loop0
derive_tx_frame Kernel.inductive.check_block_literals_loop1_loop0
derive_tx_frame Kernel.inductive.check_block_literals_loop1
derive_tx_frame Kernel.inductive.check_block_literals
derive_tx_frame Kernel.inductive.Nested.check_occurrences_loop
derive_tx_frame Kernel.inductive.Nested.check_occurrences
derive_tx_frame Kernel.inductive.Nested.check_original_ctors
derive_tx_frame Kernel.inductive.Nested.new_inner
derive_tx_frame Kernel.inductive.Nested.new_template
derive_tx_frame Kernel.inductive.Nested.bind
derive_tx_frame Kernel.inductive.Nested.instantiate_params_loop
derive_tx_frame Kernel.inductive.Nested.instantiate_params
derive_tx_frame Kernel.inductive.Nested.add_auxiliary_ctor
derive_tx_frame Kernel.inductive.Nested.add_auxiliary_loop
derive_tx_frame Kernel.inductive.Nested.auxiliary_name_loop
derive_tx_frame Kernel.inductive.Nested.auxiliary_name
derive_tx_frame Kernel.inductive.Nested.add_auxiliary
derive_tx_frame Kernel.inductive.Nested.replace_uncached_loop

-- Mutual block 1: Nested.replace / Nested.replace_uncached
private abbrev NestedReplaceOut :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input

theorem _root_.Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.inductive.Nested.replace.kept :
    ∀ self input e (out : NestedReplaceOut),
      inductive.Nested.replace self input e = Result.ok out → KeepsTx.keeps input.transaction out := by
  let P := fun (f : inductive.Nested → parse.Input → U32 → Result NestedReplaceOut) =>
    ∀ self input e out, f self input e = Result.ok out → KeepsTx.keeps input.transaction out
  refine inductive.Nested.replace.fixpoint_induct P P
    (by unfold P; admissible_call_eq_ok) (by unfold P; admissible_call_eq_ok) ?_ ?_
  · intro uncached ihUncached self input e out call
    tx_unwind call
    all_goals finish_tx_mutual call [uncached ihUncached]
  · intro rep ihRep self input e out call
    tx_unwind call
    all_goals finish_tx_mutual call [rep ihRep]

derive_tx_frame Kernel.inductive.Nested.replace_ctors_loop
derive_tx_frame Kernel.inductive.Nested.replace_ctors
derive_tx_frame Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop0
derive_tx_frame Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop1
derive_tx_frame Kernel.inductive.Nested.zero_rank_nested_family_loop0
derive_tx_frame Kernel.inductive.Nested.zero_rank_nested_family
derive_tx_frame Kernel.inductive.Nested.check_zero_rank_inner_loop1
derive_tx_frame Kernel.inductive.Nested.check_zero_rank_inner
derive_tx_frame Kernel.inductive.Nested.check_zero_rank_loop
derive_tx_frame Kernel.inductive.Nested.check_zero_rank
derive_tx_frame Kernel.inductive.Nested.new
derive_tx_frame Kernel.inductive.Nested.recursor_names_loop
derive_tx_frame Kernel.inductive.Nested.recursor_names
derive_tx_frame Kernel.inductive.check_restored
derive_tx_frame Kernel.inductive.check_all_restored_loop
derive_tx_frame Kernel.inductive.check_all_restored
derive_tx_frame Kernel.inductive.check_recursor_rules
derive_tx_frame Kernel.inductive.check_computation_rules_loop
derive_tx_frame Kernel.inductive.check_computation_rules
derive_tx_frame Kernel.inductive.declare_loop
derive_tx_frame Kernel.inductive.declare
derive_tx_frame Kernel.inductive.declare_constructors_loop
derive_tx_frame Kernel.inductive.declare_constructors
derive_tx_frame Kernel.inductive.declare_inductives_loop
derive_tx_frame Kernel.inductive.declare_inductives
derive_tx_frame Kernel.inductive.declare_checked_inductives_loop
derive_tx_frame Kernel.inductive.declare_checked_inductives
derive_tx_frame Kernel.inductive.replace
derive_tx_frame Kernel.inductive.install_rules_loop
derive_tx_frame Kernel.inductive.install_rules
derive_tx_frame Kernel.inductive.generate_inner
derive_tx_frame Kernel.inductive.generate
derive_tx_frame Kernel.inductive.Nested.check_container_levels_loop0
derive_tx_frame Kernel.inductive.Nested.check_container_levels

-- Mutual block 2: Nested.restore_all_loop / restore_all / restore_loop / restore
private abbrev NestedRestoreAllOut :=
  core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input
private abbrev NestedRestoreOut :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input

private abbrev RestoreP1 := fun (fn : core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 → Result NestedRestoreAllOut) =>
  ∀ iter self input outv out, fn iter self input outv = Result.ok out → KeepsTx.keeps input.transaction out
private abbrev RestoreP2 := fun (fn : inductive.Nested → parse.Input → U32 → Result NestedRestoreOut) =>
  ∀ self input e out, fn self input e = Result.ok out → KeepsTx.keeps input.transaction out
private abbrev RestoreP3 := fun (fn : inductive.Nested → parse.Input → Slice U32 → Result NestedRestoreAllOut) =>
  ∀ self input es out, fn self input es = Result.ok out → KeepsTx.keeps input.transaction out
private abbrev RestoreP4 := fun (fn : inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments → U32 → Bool → U32 → Bool → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 → core.slice.iter.Iter U32 → Result NestedRestoreOut) =>
  ∀ n input e f args n1 empty n2 empty1 aux nf template template1 s s1 iter out,
    fn n input e f args n1 empty n2 empty1 aux nf template template1 s s1 iter = Result.ok out →
    KeepsTx.keeps input.transaction out

theorem _root_.Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.inductive.Nested.restore_all.kept
    (self : inductive.Nested) (input : parse.Input) (es : Slice U32) (recmap : Slice (U32 × U32))
    (out : NestedRestoreAllOut)
    (h : inductive.Nested.restore_all self input es recmap = Result.ok out) :
    KeepsTx.keeps input.transaction out := by
  have hAll : RestoreP3 (fun s i e => inductive.Nested.restore_all s i e recmap) := by
    refine inductive.Nested.restore_all.fixpoint_induct recmap RestoreP1 RestoreP2 RestoreP3 RestoreP4
      (by unfold RestoreP1; admissible_call_eq_ok) (by unfold RestoreP2; admissible_call_eq_ok)
      (by unfold RestoreP3; admissible_call_eq_ok) (by unfold RestoreP4; admissible_call_eq_ok)
      ?_ ?_ ?_ ?_
    · intro ral r ihRal ihR iter self input outv out call
      tx_unwind call
      all_goals finish_tx_mutual call [ral ihRal, r ihR]
    · intro r ra rl ihR ihRa ihRl self input e out call
      tx_unwind call
      all_goals finish_tx_mutual call [r ihR, ra ihRa, rl ihRl]
    · intro ral ihRal self input es out call
      tx_unwind call
      finish_tx_mutual call [ral ihRal]
    · intro r ra rl ihR ihRa ihRl n input e f args n1 empty n2 empty1 aux nf template template1 s s1 iter out call
      tx_unwind call
      all_goals finish_tx_mutual call [r ihR, ra ihRa, rl ihRl]
  exact hAll self input es out h

theorem _root_.Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.inductive.Nested.restore.kept
    (self : inductive.Nested) (input : parse.Input) (e : U32) (recmap : Slice (U32 × U32))
    (out : NestedRestoreOut)
    (h : inductive.Nested.restore self input e recmap = Result.ok out) :
    KeepsTx.keeps input.transaction out := by
  have hRest : RestoreP2 (fun s i e => inductive.Nested.restore s i e recmap) := by
    refine inductive.Nested.restore.fixpoint_induct recmap RestoreP1 RestoreP2 RestoreP3 RestoreP4
      (by unfold RestoreP1; admissible_call_eq_ok) (by unfold RestoreP2; admissible_call_eq_ok)
      (by unfold RestoreP3; admissible_call_eq_ok) (by unfold RestoreP4; admissible_call_eq_ok)
      ?_ ?_ ?_ ?_
    · intro ral r ihRal ihR iter self input outv out call
      tx_unwind call
      all_goals finish_tx_mutual call [ral ihRal, r ihR]
    · intro r ra rl ihR ihRa ihRl self input e out call
      tx_unwind call
      all_goals finish_tx_mutual call [r ihR, ra ihRa, rl ihRl]
    · intro ral ihRal self input es out call
      tx_unwind call
      finish_tx_mutual call [ral ihRal]
    · intro r ra rl ihR ihRa ihRl n input e f args n1 empty n2 empty1 aux nf template template1 s s1 iter out call
      tx_unwind call
      all_goals finish_tx_mutual call [r ihR, ra ihRa, rl ihRl]
  exact hRest self input e out h

derive_tx_frame Kernel.inductive.Nested.restore_binders_loop
derive_tx_frame Kernel.inductive.Nested.restore_binders
derive_tx_frame Kernel.inductive.Nested.restore_recursor_loop
derive_tx_frame Kernel.inductive.Nested.restore_recursor
derive_tx_frame Kernel.inductive.Nested.restore_recursors_loop
derive_tx_frame Kernel.inductive.Nested.restore_recursors
derive_tx_frame Kernel.inductive.generate_auxiliary
derive_tx_frame Kernel.inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once
derive_tx_frame Kernel.parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
derive_tx_frame Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
derive_tx_frame Kernel.inductive.generate_nested
derive_tx_frame Kernel.inductive.install_inductive_metadata_loop
derive_tx_frame Kernel.inductive.install_inductive_metadata
derive_tx_frame Kernel.inductive.reserved_recursor_names_loop
derive_tx_frame Kernel.inductive.reserved_recursor_names
derive_tx_frame Kernel.parse.Input.check_dependencies_loop_loop
derive_tx_frame Kernel.parse.Input.check_dependencies_loop
derive_tx_frame Kernel.parse.Input.check_dependencies_monotonic_loop_loop
derive_tx_frame Kernel.parse.Input.check_dependencies_monotonic_loop
derive_tx_frame Kernel.parse.Input.check_dependencies_monotonic
derive_tx_frame Kernel.parse.Input.mark_dependency
derive_tx_frame Kernel.parse.Input.check_dependencies
derive_tx_frame Kernel.inductive.validate_all_loop0_loop0
derive_tx_frame Kernel.inductive.validate_all_loop0
derive_tx_frame Kernel.inductive.validate_all
derive_tx_frame Kernel.inductive.declare_supplied_loop
derive_tx_frame Kernel.inductive.declare_supplied
derive_tx_frame Kernel.inductive.verify_rec_loop0_loop0
derive_tx_frame Kernel.inductive.verify_rec_loop0_loop1
derive_tx_frame Kernel.inductive.verify_rec_loop0
derive_tx_frame Kernel.inductive.verify_rec
derive_tx_frame Kernel.inductive.verify_recs_loop0
derive_tx_frame Kernel.inductive.verify_recs
derive_tx_frame Kernel.inductive.check_block_with_store
derive_tx_frame Kernel.parse.Input.return_package_verdicts
derive_tx_frame Kernel.parse.Input.take_package_store
derive_tx_frame Kernel.inductive.check_block
derive_tx_frame Kernel.inductive.add_typed_loop0
derive_tx_frame Kernel.inductive.add_typed
derive_tx_frame Kernel.declaration.identical.fingerprint_of
derive_tx_frame Kernel.parse.Input.level_param_bit
derive_tx_frame Kernel.parse.Input.params_within_fast_loop0_loop1
derive_tx_frame Kernel.parse.Input.params_within_fast_loop0
derive_tx_frame Kernel.parse.Input.params_within_fast
derive_tx_frame Kernel.parse.Input.check_universe_scope
derive_tx_frame Kernel.parse.Input.install
derive_tx_frame Kernel.parse.Input.declaration
derive_tx_frame Kernel.parse.Input.finish_package
derive_tx_frame Kernel.parse.Input.typed_theorem
derive_tx_frame Kernel.declaration.Input.declare_inner
derive_tx_frame Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
derive_tx_frame Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1
derive_tx_frame Kernel.parse.views.Input.register_installed_loop0
derive_tx_frame Kernel.parse.views.Input.register_installed_loop1
derive_tx_frame Kernel.parse.views.Input.register_installed_loop2
private theorem register_installed_tx_core
    (h0 : ∀ types self installed i out,
      parse.views.Input.register_installed_loop0 types self installed i = Result.ok out →
      out.1.transaction = self.transaction)
    (h1 : ∀ i1 f f1 n i inst k out,
      parse.views.Input.register_installed_loop1 i inst i1 f f1 n k = Result.ok out →
      out.1.transaction = i.transaction)
    (h2 : ∀ inst self ch i out,
      parse.views.Input.register_installed_loop2 self inst ch i = Result.ok out →
      out.1.transaction = self.transaction)
    (hr : ∀ self force out,
      parse.views.Input.refresh_context self force = Result.ok out →
      out.transaction = self.transaction)
    {self : parse.Input} {names types : Slice U32} {out : parse.Input}
    (h : parse.views.Input.register_installed self names types = Result.ok out) :
    out.transaction = self.transaction := by
  unfold parse.views.Input.register_installed at h
  obtain ⟨installed, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, installed1, i⟩, hl0, h⟩ := bind_eq_ok h
  have ht0 := h0 _ _ _ _ _ hl0
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self2, installed2⟩, hm, h⟩ := bind_eq_ok h
  have ht1 : self2.transaction = self1.transaction := by
    cases o with
    | none => cases Result.ok_injective hm; rfl
    | some first =>
      obtain ⟨r, _, hm⟩ := bind_eq_ok hm
      cases r with
      | Err _ => dsimp only at hm; exact (vis_not_ok hm).elim
      | Ok d =>
        dsimp only at hm
        cases hk : d.kind with
        | Inductive _ _ _ _ _ nested _ _ _ =>
          rw [hk] at hm; dsimp only at hm; exact h1 _ _ _ _ _ _ _ _ hm
        | _ => rw [hk] at hm; dsimp only at hm; exact (vis_not_ok hm).elim
  obtain ⟨⟨self3, changed⟩, hl2, h⟩ := bind_eq_ok h
  have ht2 := h2 _ _ _ _ _ hl2
  obtain ⟨self4, hrf, h⟩ := bind_eq_ok h
  have ht3 : self4.transaction = self3.transaction := by
    cases changed with
    | false => cases Result.ok_injective hrf; rfl
    | true => exact hr _ _ _ hrf
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => cases Result.ok_injective h; exact ht3.trans (ht2.trans (ht1.trans ht0))
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ht3.trans (ht2.trans (ht1.trans ht0))


theorem _root_.Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.parse.views.Input.register_installed.kept
    (self : parse.Input) (names types : Slice U32) (out : parse.Input)
    (h : parse.views.Input.register_installed self names types = Result.ok out) :
    KeepsTx.keeps self.transaction out :=
  register_installed_tx_core
    (fun types self installed i out h => (TxFrames.Kernel.parse.views.Input.register_installed_loop0.kept types self installed i out h).1)
    (fun i1 f f1 n i inst k out h => (TxFrames.Kernel.parse.views.Input.register_installed_loop1.kept i1 f f1 n i inst k out h).1)
    (fun inst self ch i out h => (TxFrames.Kernel.parse.views.Input.register_installed_loop2.kept inst self ch i out h).1)
    (fun self force out h => TxFrames.Kernel.parse.views.Input.refresh_context.kept self force out h)
    h

derive_tx_frame Kernel.declaration.Input.declare


/-! ### Part B: Fresh inputs, checkpoints, module artifacts, and `HeldOwnersInv` -/

structure NonCpTxFrames where
  str_name : ∀ s pfx part out, parse.Input.str_name s pfx part = Result.ok out → out.2.transaction = s.transaction
  num_name : ∀ s pfx k out, parse.Input.num_name s pfx k = Result.ok out → out.2.transaction = s.transaction
  level : ∀ s u out, parse.Input.level s u = Result.ok out → out.2.transaction = s.transaction
  node : ∀ s e out, parse.Input.node s e = Result.ok out → out.2.transaction = s.transaction
  declare : ∀ s d out, declaration.Input.declare s d = Result.ok out → out.2.transaction = s.transaction
  flush : ∀ s out, parse.Input.flush s = Result.ok out → out.2.transaction = s.transaction
  whnf_under : ∀ s ps e n out, parse.query.Input.whnf_under s ps e n = Result.ok out → out.2.transaction = s.transaction
  infer_under : ∀ s ps e n out, parse.query.Input.infer_under s ps e n = Result.ok out → out.2.transaction = s.transaction
  is_def_eq_under : ∀ s ps a b n out, parse.query.Input.is_def_eq_under s ps a b n = Result.ok out → out.2.transaction = s.transaction
  declaration_name : ∀ s n out, parse.views.Input.declaration_name s n = Result.ok out → out.2.transaction = s.transaction
  display_name : ∀ s n out, parse.views.Input.display_name s n = Result.ok out → out.2.transaction = s.transaction
  release_checking_memory : ∀ s out, parse.Input.release_checking_memory s = Result.ok out → out.2.transaction = s.transaction
  take_large_checking_release : ∀ s out, parse.Input.take_large_checking_release s = Result.ok out → out.2.transaction = s.transaction
  name_native_module : ∀ s idx nm out, parse.views.Input.name_native_module s idx nm = Result.ok out → out.2.transaction = s.transaction
  register_unexposed_defs : ∀ s idx ns out, parse.views.Input.register_unexposed_defs s idx ns = Result.ok out → out.2.transaction = s.transaction
  enter_root_view : ∀ s idx nm imps mask exposeAll exposed out, parse.views.Input.enter_root_view s idx nm imps mask exposeAll exposed = Result.ok out → out.2.transaction = s.transaction
  enter_module_view : ∀ s idx nm imps mask exposeAll exposed out, parse.views.Input.enter_module_view s idx nm imps mask exposeAll exposed = Result.ok out → out.2.transaction = s.transaction
  replay : ∀ s r m prov out, parse.artifact.replay s r m prov = Result.ok out → out.2.transaction = s.transaction
  decode_bootstrap : ∀ s img secs tc out, parse.artifact.io.bootstrap.decode_bootstrap_registry s img secs tc = Result.ok out → out.2.transaction = s.transaction
  freeze : ∀ s e s', snapshot.thaw.freeze s = Result.ok (.Err (e, s')) → s'.transaction = s.transaction
  refresh_context : ∀ s f out, parse.views.Input.refresh_context s f = Result.ok out → out.transaction = s.transaction
  thaw_views : ∀ s v out, parse.Input.thaw_views s v = Result.ok out → out.transaction = s.transaction
  into_root : ∀ s out, parse.Input.into_root s = Result.ok out → out.transaction = s.transaction

private theorem input_new_tx {threads inp'} (h : parse.Input.new threads = Result.ok inp') :
    inp'.transaction = none := by
  unfold parse.Input.new at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem checkpoint_after_flush_tx {inp inp' : parse.Input} {owner : Option U64}
    {rawRet : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.checkpoint_after_flush inp owner = Result.ok (rawRet, inp')) :
    (∀ cp, rawRet = .Ok cp →
      ∃ o, owner = some o ∧ cp.owner = o ∧ cp.parent = inp.transaction ∧ inp'.transaction = some o) ∧
    (∀ e, rawRet = .Err e → inp'.transaction = inp.transaction) := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  obtain ⟨r, hr, h⟩ := tx_bind_eq_ok h
  cases owner with
  | none =>
    simp only [core.option.Option.ok_or, Result.ok.injEq] at hr
    subst hr
    obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ hc => (nomatch hc), fun _ _ => rfl⟩
  | some o =>
    simp only [core.option.Option.ok_or, Result.ok.injEq] at hr
    subst hr
    obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
    obtain ⟨⟨r1, e⟩, _, h⟩ := tx_bind_eq_ok h
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective h
      exact ⟨fun _ hc => (nomatch hc), fun _ _ => rfl⟩
    | Ok val1 =>
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨⟨parent, o'⟩, hrep, h⟩ := tx_bind_eq_ok h
      simp only [core.option.Option.replace, Result.ok.injEq, Prod.mk.injEq] at hrep
      obtain ⟨rfl, rfl⟩ := hrep
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨fun cp hc => by cases hc; exact ⟨o, rfl, rfl, rfl, rfl⟩, fun _ hc => by cases hc⟩

private theorem rollback_tx {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {ret : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.rollback inp cp = Result.ok (ret, inp')) :
    inp'.transaction = inp.transaction ∨ inp'.transaction = cp.parent := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, _, h⟩ := tx_bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact Or.inl rfl
  | Ok _ =>
    unwind h
    cases Result.ok_injective h
    exact Or.inr rfl

private theorem rollback_module_artifact_tx {inp inp' : parse.Input}
    {cp : parse.artifact.ModuleCheckpoint} {ret}
    (h : parse.artifact.Input.rollback_module_artifact inp cp = Result.ok (ret, inp')) :
    inp'.transaction = inp.transaction ∨
    inp'.transaction = cp.module.parent ∨
    inp'.transaction = cp.publication.parent := by
  unfold parse.artifact.Input.rollback_module_artifact at h
  obtain ⟨⟨r, self1⟩, hr1, h⟩ := tx_bind_eq_ok h
  have h1 := rollback_tx hr1
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  | Ok _ =>
    have h2 := rollback_tx h
    rcases h2 with h2 | h2
    · rcases h1 with h1 | h1
      · exact Or.inl (h2.trans h1)
      · exact Or.inr (Or.inl (h2.trans h1))
    · exact Or.inr (Or.inr h2)

section WithFrames
variable (F : NonCpTxFrames)
include F

private theorem input_new_root_tx {threads inp'} (h : parse.Input.new_root threads = Result.ok inp') :
    inp'.transaction = none := by
  unfold parse.Input.new_root at h
  obtain ⟨i, hi, h2⟩ := tx_bind_eq_ok h
  exact (F.into_root i inp' h2).trans (input_new_tx hi)

private theorem from_image_tx {img threads inp'}
    (h : snapshot.thaw.from_image img threads = Result.ok (.Ok inp')) :
    inp'.transaction = none := by
  unfold snapshot.thaw.from_image at h
  unwind h
  · cases Result.ok_injective h
    have hrf := F.refresh_context _ false inp' (by assumption)
    dsimp only at hrf
    exact hrf.trans (input_new_tx (by assumption))
  · cases Result.ok_injective h

private theorem thaw_tx {fr threads inp'}
    (h : snapshot.thaw.thaw' fr threads = Result.ok inp') :
    inp'.transaction = none := by
  unfold snapshot.thaw.thaw' at h
  unwind h
  have h1 := F.refresh_context _ false inp' h
  dsimp only at h1
  have h2 := F.thaw_views _ _ _ (by assumption)
  dsimp only at h2
  exact h1.trans (h2.trans (input_new_tx (by assumption)))

private theorem commit_checkpoint_tx {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {ret : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (ret, inp')) :
    inp'.transaction = inp.transaction ∨ inp'.transaction = cp.parent := by
  unfold parse.transaction.Input.commit_checkpoint at h
  obtain ⟨r, _, h⟩ := tx_bind_eq_ok h
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact Or.inl rfl
  | Ok _ =>
    dsimp only at h
    obtain ⟨closes, _, h⟩ := tx_bind_eq_ok h
    obtain ⟨⟨_, _⟩, vis, h⟩ := tx_bind_eq_ok h
    cases commitVisibility vis
    obtain ⟨s, hs, h⟩ := tx_bind_eq_ok h
    cases s with
    | inr p =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases closes with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨b1, _, hs⟩ := tx_bind_eq_ok hs
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          cases Result.ok_injective hs
        | true =>
          simp only [↓reduceIte] at hs
          obtain ⟨_, _, hs⟩ := tx_bind_eq_ok hs
          cases Result.ok_injective hs
          exact Or.inl rfl
    | inl _ =>
      obtain ⟨⟨r1, self1⟩, hfl, h⟩ := tx_bind_eq_ok h
      cases r1 with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact Or.inl (F.flush inp _ hfl)
      | Ok _ =>
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        split at h
        · obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
          simp only [parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at h
          cases Result.ok_injective h
          exact Or.inr rfl
        · cases Result.ok_injective h
          exact Or.inr rfl

private theorem commit_artifact_checkpoint_tx {inp inp' : parse.Input}
    {cp : parse.transaction.Checkpoint} {ret}
    (h : parse.artifact.Input.commit_artifact_checkpoint inp cp = Result.ok (ret, inp')) :
    inp'.transaction = inp.transaction ∨ inp'.transaction = cp.parent := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at h
  obtain ⟨⟨r, self1⟩, hc, h⟩ := tx_bind_eq_ok h
  have h1 := commit_checkpoint_tx F hc
  cases r with
  | Ok _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | Err _ =>
    obtain ⟨⟨r1, self2⟩, hr, h⟩ := tx_bind_eq_ok h
    have h2 := rollback_tx hr
    cases r1 with
    | Ok _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exact Or.inl (h2.trans h1)
        · exact Or.inr (h2.trans h1)
      · exact Or.inr h2
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exact Or.inl (h2.trans h1)
        · exact Or.inr (h2.trans h1)
      · exact Or.inr h2

private theorem commit_module_artifact_tx {inp inp' : parse.Input}
    {cp : parse.artifact.ModuleCheckpoint} {m : parse.artifact.Module}
    {prov : parse.artifact.manifest.Provenance} {ret}
    (h : parse.artifact.io.Input.commit_module_artifact inp cp m prov = Result.ok (ret, inp')) :
    inp'.transaction = inp.transaction ∨
    inp'.transaction = cp.module.parent ∨
    inp'.transaction = cp.publication.parent := by
  unfold parse.artifact.io.Input.commit_module_artifact at h
  obtain ⟨r, _, h⟩ := tx_bind_eq_ok h
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact Or.inl rfl
  | Ok _ =>
    unfold parse.artifact.Input.commit_hashed_artifact at h
    obtain ⟨r0, _, h⟩ := tx_bind_eq_ok h
    cases r0 with
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact Or.inl rfl
    | Ok _ =>
      obtain ⟨b, _, h⟩ := tx_bind_eq_ok h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨r1, self1⟩, hrb, h⟩ := tx_bind_eq_ok h
        have h1 := rollback_module_artifact_tx hrb
        cases r1 with
        | Ok _ =>
          obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact h1
        | Err _ =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact h1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, _, h⟩ := tx_bind_eq_ok h
        cases r1 with
        | Err _ =>
          obtain ⟨⟨r2, self1⟩, hrb, h⟩ := tx_bind_eq_ok h
          have h1 := rollback_module_artifact_tx hrb
          cases r2 with
          | Ok _ =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact h1
          | Err _ =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact h1
        | Ok imports =>
          obtain ⟨⟨blocks, v⟩, _, h⟩ := tx_bind_eq_ok h
          obtain ⟨⟨r2, self1⟩, hc1, h⟩ := tx_bind_eq_ok h
          have h1 := commit_artifact_checkpoint_tx F hc1
          dsimp only at h1
          cases r2 with
          | Err _ =>
            obtain ⟨⟨r3, self2⟩, hrb, h⟩ := tx_bind_eq_ok h
            have h2 := rollback_tx hrb
            have hfin : self2.transaction = inp.transaction ∨
                self2.transaction = cp.module.parent ∨
                self2.transaction = cp.publication.parent := by
              rcases h2 with h2 | h2
              · rcases h1 with h1 | h1
                · exact Or.inl (h2.trans h1)
                · exact Or.inr (Or.inl (h2.trans h1))
              · exact Or.inr (Or.inr h2)
            cases r3 with
            | Ok _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hfin
            | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hfin
          | Ok _ =>
            obtain ⟨r3, _, h⟩ := tx_bind_eq_ok h
            cases r3 with
            | Err _ =>
              obtain ⟨⟨r4, self2⟩, hrb, h⟩ := tx_bind_eq_ok h
              have h2 := rollback_tx hrb
              have hfin : self2.transaction = inp.transaction ∨
                  self2.transaction = cp.module.parent ∨
                  self2.transaction = cp.publication.parent := by
                rcases h2 with h2 | h2
                · rcases h1 with h1 | h1
                  · exact Or.inl (h2.trans h1)
                  · exact Or.inr (Or.inl (h2.trans h1))
                · exact Or.inr (Or.inr h2)
              cases r4 with
              | Ok _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hfin
              | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hfin
            | Ok encoded =>
              obtain ⟨sec, rows, addrs⟩ := encoded
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨⟨r4, self2⟩, hc2, h⟩ := tx_bind_eq_ok h
              have h2 := commit_artifact_checkpoint_tx F hc2
              have hfin : self2.transaction = inp.transaction ∨
                  self2.transaction = cp.module.parent ∨
                  self2.transaction = cp.publication.parent := by
                rcases h2 with h2 | h2
                · rcases h1 with h1 | h1
                  · exact Or.inl (h2.trans h1)
                  · exact Or.inr (Or.inl (h2.trans h1))
                · exact Or.inr (Or.inr h2)
              cases r4 with
              | Ok _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hfin
              | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hfin

private theorem checkpointWithDraw_tx {draw : Option U64} {inp inp' : parse.Input} {ret}
    (h : checkpointWithDraw draw inp = Result.ok (ret, inp')) :
    (∀ cp, ret = .Ok cp →
      ∃ o, draw = some o ∧ cp.owner = o ∧ cp.parent = inp.transaction ∧ inp'.transaction = some o) ∧
    (∀ e, ret = .Err e → inp'.transaction = inp.transaction) := by
  unfold checkpointWithDraw at h
  obtain ⟨⟨r, self1⟩, hfl, h⟩ := tx_bind_eq_ok h
  have h1 := F.flush inp _ hfl
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨fun _ hc => (nomatch hc), fun _ _ => h1⟩
  | Ok _ =>
    have ⟨hok, herr⟩ := checkpoint_after_flush_tx h
    refine ⟨fun cp hc => ?_, fun e hc => (herr e hc).trans h1⟩
    obtain ⟨o, ho, hown, hpar, htx⟩ := hok cp hc
    exact ⟨o, ho, hown, hpar.trans h1, htx⟩

private theorem openModuleArtifactDraw_tx {draw₁ draw₂ : Option U64} {inp inp' : parse.Input}
    {m : parse.artifact.Module} {imps : parse.artifact.ResolvedImports} {ret}
    (h : openModuleArtifactDraw draw₁ draw₂ inp m imps = Result.ok (ret, inp')) :
    (∀ rawCp, ret = .Ok rawCp →
      ∃ o₁ o₂, draw₁ = some o₁ ∧ draw₂ = some o₂ ∧
        rawCp.publication.owner = o₁ ∧ rawCp.publication.parent = inp.transaction ∧
        rawCp.module.owner = o₂ ∧ rawCp.module.parent = some o₁ ∧
        inp'.transaction = some o₂) ∧
    (∀ e, ret = .Err e →
      inp'.transaction = inp.transaction ∨
      (∃ o₁, draw₁ = some o₁ ∧ inp'.transaction = some o₁) ∨
      (∃ o₂, draw₂ = some o₂ ∧ inp'.transaction = some o₂)) := by
  unfold openModuleArtifactDraw at h
  obtain ⟨r, _, h⟩ := tx_bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl rfl⟩
  | Ok _ =>
    obtain ⟨b, _, h⟩ := tx_bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨b1, _, h⟩ := tx_bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b2, _, h⟩ := tx_bind_eq_ok h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨⟨r1, self1⟩, hc1, h⟩ := tx_bind_eq_ok h
          have ⟨hc1_ok, hc1_err⟩ := checkpointWithDraw_tx F hc1
          cases r1 with
          | Err e =>
            cases Result.ok_injective h
            exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl (hc1_err e rfl)⟩
          | Ok val =>
            obtain ⟨o₁, ho₁, hval_own, hval_par, hs1_tx⟩ := hc1_ok val rfl
            obtain ⟨⟨r2, self2⟩, hc2, h⟩ := tx_bind_eq_ok h
            have ⟨hc2_ok, hc2_err⟩ := checkpointWithDraw_tx F hc2
            cases r2 with
            | Err e =>
              have hs2_tx : self2.transaction = some o₁ := (hc2_err e rfl).trans hs1_tx
              obtain ⟨⟨r3, self3⟩, hrb, h⟩ := tx_bind_eq_ok h
              have hrb_tx := rollback_tx hrb
              have hs3_tx : self3.transaction = inp.transaction ∨
                  (∃ o₁, draw₁ = some o₁ ∧ self3.transaction = some o₁) ∨
                  (∃ o₂, draw₂ = some o₂ ∧ self3.transaction = some o₂) := by
                rcases hrb_tx with hrb_tx | hrb_tx
                · exact Or.inr (Or.inl ⟨o₁, ho₁, hrb_tx.trans hs2_tx⟩)
                · exact Or.inl (hrb_tx.trans hval_par)
              cases r3 with
              | Ok _ =>
                cases Result.ok_injective h
                exact ⟨fun _ hc => (nomatch hc), fun _ _ => hs3_tx⟩
              | Err _ =>
                cases Result.ok_injective h
                exact ⟨fun _ hc => (nomatch hc), fun _ _ => hs3_tx⟩
            | Ok checkpoint =>
              obtain ⟨o₂, ho₂, hcp_own, hcp_par, hs2_tx⟩ := hc2_ok checkpoint rfl
              have hcp_par' : checkpoint.parent = some o₁ := hcp_par.trans hs1_tx
              obtain ⟨⟨r3, self3⟩, hev, h⟩ := tx_bind_eq_ok h
              have hs3_tx : self3.transaction = some o₂ := (F.enter_module_view _ _ _ _ _ _ _ _ hev).trans hs2_tx
              cases r3 with
              | Ok _ =>
                cases Result.ok_injective h
                refine ⟨fun rawCp hc => ?_, fun _ hc => (nomatch hc)⟩
                cases hc
                exact ⟨o₁, o₂, ho₁, ho₂, hval_own, hval_par, hcp_own, hcp_par', hs3_tx⟩
              | Err _ =>
                obtain ⟨⟨r4, self4⟩, hrb, h⟩ := tx_bind_eq_ok h
                have hrb_tx := rollback_module_artifact_tx hrb
                have hs4_tx : self4.transaction = inp.transaction ∨
                    (∃ o₁, draw₁ = some o₁ ∧ self4.transaction = some o₁) ∨
                    (∃ o₂, draw₂ = some o₂ ∧ self4.transaction = some o₂) := by
                  rcases hrb_tx with hrb_tx | hrb_tx | hrb_tx
                  · exact Or.inr (Or.inr ⟨o₂, ho₂, hrb_tx.trans hs3_tx⟩)
                  · exact Or.inr (Or.inl ⟨o₁, ho₁, hrb_tx.trans hcp_par'⟩)
                  · exact Or.inl (hrb_tx.trans hval_par)
                cases r4 with
                | Ok _ =>
                  cases Result.ok_injective h
                  exact ⟨fun _ hc => (nomatch hc), fun _ _ => hs4_tx⟩
                | Err _ =>
                  cases Result.ok_injective h
                  exact ⟨fun _ hc => (nomatch hc), fun _ _ => hs4_tx⟩

private theorem beginModuleArtifactDraw_tx {draw₁ draw₂ : Option U64} {inp inp' : parse.Input}
    {m : parse.artifact.Module} {ret}
    (h : beginModuleArtifactDraw draw₁ draw₂ inp m = Result.ok (ret, inp')) :
    (∀ rawCp, ret = .Ok rawCp →
      ∃ o₁ o₂, draw₁ = some o₁ ∧ draw₂ = some o₂ ∧
        rawCp.publication.owner = o₁ ∧ rawCp.publication.parent = inp.transaction ∧
        rawCp.module.owner = o₂ ∧ rawCp.module.parent = some o₁ ∧
        inp'.transaction = some o₂) ∧
    (∀ e, ret = .Err e →
      inp'.transaction = inp.transaction ∨
      (∃ o₁, draw₁ = some o₁ ∧ inp'.transaction = some o₁) ∨
      (∃ o₂, draw₂ = some o₂ ∧ inp'.transaction = some o₂)) := by
  unfold beginModuleArtifactDraw at h
  obtain ⟨r, _, h⟩ := tx_bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl rfl⟩
  | Ok _ =>
    obtain ⟨r1, _, h⟩ := tx_bind_eq_ok h
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨fun _ hc => (nomatch hc), fun _ _ => Or.inl rfl⟩
    | Ok val => exact openModuleArtifactDraw_tx F h

private theorem importModuleArtifactDraw_tx {draw₁ draw₂ : Option U64} {inp inp' : parse.Input}
    {m : parse.artifact.Module} {bytes : Slice Std.U8} {hash : Array Std.U8 32#usize} {ret}
    (h : importModuleArtifactDraw draw₁ draw₂ inp m bytes hash = Result.ok (ret, inp')) :
    inp'.transaction = inp.transaction ∨
    (∃ o₁, draw₁ = some o₁ ∧ inp'.transaction = some o₁) ∨
    (∃ o₂, draw₂ = some o₂ ∧ inp'.transaction = some o₂) := by
  unfold importModuleArtifactDraw importHashedArtifactDraw at h
  obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
  obtain ⟨b, _, h⟩ := tx_bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact Or.inl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, _, h⟩ := tx_bind_eq_ok h
    cases r with
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact Or.inl rfl
    | Ok val =>
      obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
      obtain ⟨⟨r1, reader1⟩, _, h⟩ := tx_bind_eq_ok h
      cases r1 with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact Or.inl rfl
      | Ok val1 =>
        obtain ⟨⟨r2, self1⟩, hop, h⟩ := tx_bind_eq_ok h
        have ⟨hop_ok, hop_err⟩ := openModuleArtifactDraw_tx F hop
        cases r2 with
        | Err e =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact hop_err e rfl
        | Ok val2 =>
          obtain ⟨o₁, o₂, ho₁, ho₂, _, hpub_par, _, hmod_par, hs1_tx⟩ := hop_ok val2 rfl
          obtain ⟨⟨result, self2⟩, hrep, h⟩ := tx_bind_eq_ok h
          have hs2_tx : self2.transaction = some o₂ := (F.replay _ _ _ _ _ hrep).trans hs1_tx
          cases result with
          | Err _ =>
            obtain ⟨⟨r3, self3⟩, hrb, h⟩ := tx_bind_eq_ok h
            have hrb_tx := rollback_module_artifact_tx hrb
            have hs3_tx : self3.transaction = inp.transaction ∨
                (∃ o₁, draw₁ = some o₁ ∧ self3.transaction = some o₁) ∨
                (∃ o₂, draw₂ = some o₂ ∧ self3.transaction = some o₂) := by
              rcases hrb_tx with hrb_tx | hrb_tx | hrb_tx
              · exact Or.inr (Or.inr ⟨o₂, ho₂, hrb_tx.trans hs2_tx⟩)
              · exact Or.inr (Or.inl ⟨o₁, ho₁, hrb_tx.trans hmod_par⟩)
              · exact Or.inl (hrb_tx.trans hpub_par)
            cases r3 with
            | Ok _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs3_tx
            | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs3_tx
          | Ok result1 =>
            obtain ⟨rows, addresses⟩ := result1
            obtain ⟨⟨r3, self3⟩, hc1, h⟩ := tx_bind_eq_ok h
            have hs3_tx : self3.transaction = some o₂ ∨ self3.transaction = some o₁ := by
              rcases commit_artifact_checkpoint_tx F hc1 with h1 | h1
              · exact Or.inl (h1.trans hs2_tx)
              · exact Or.inr (h1.trans hmod_par)
            cases r3 with
            | Err _ =>
              obtain ⟨⟨r4, self4⟩, hrb, h⟩ := tx_bind_eq_ok h
              have hs4_tx : self4.transaction = inp.transaction ∨
                  (∃ o₁, draw₁ = some o₁ ∧ self4.transaction = some o₁) ∨
                  (∃ o₂, draw₂ = some o₂ ∧ self4.transaction = some o₂) := by
                rcases rollback_tx hrb with hrb | hrb
                · rcases hs3_tx with h3 | h3
                  · exact Or.inr (Or.inr ⟨o₂, ho₂, hrb.trans h3⟩)
                  · exact Or.inr (Or.inl ⟨o₁, ho₁, hrb.trans h3⟩)
                · exact Or.inl (hrb.trans hpub_par)
              cases r4 with
              | Ok _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs4_tx
              | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs4_tx
            | Ok _ =>
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨_, _, h⟩ := tx_bind_eq_ok h
              obtain ⟨⟨r4, self4⟩, hc2, h⟩ := tx_bind_eq_ok h
              have hs4_tx : self4.transaction = inp.transaction ∨
                  (∃ o₁, draw₁ = some o₁ ∧ self4.transaction = some o₁) ∨
                  (∃ o₂, draw₂ = some o₂ ∧ self4.transaction = some o₂) := by
                rcases commit_artifact_checkpoint_tx F hc2 with h2 | h2
                · rcases hs3_tx with h3 | h3
                  · exact Or.inr (Or.inr ⟨o₂, ho₂, h2.trans h3⟩)
                  · exact Or.inr (Or.inl ⟨o₁, ho₁, h2.trans h3⟩)
                · exact Or.inl (h2.trans hpub_par)
              cases r4 with
              | Ok _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs4_tx
              | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs4_tx

end WithFrames

/-! ### Part C: `DrawOwner` helpers & Strengthened 8-conjunct `HeldOwnersInv` -/

private theorem drawOwner_mono {c c' : U64} {ans : Option U64}
    (h : DrawOwner c ans c') : c.val ≤ c'.val := by
  unfold DrawOwner at h
  split at h
  · obtain ⟨_, rfl⟩ := h; exact le_refl _
  · rename_i hne
    obtain ⟨_, rfl⟩ := h
    have hmax : U64.max = 2 ^ 64 - 1 := by scalar_tac
    have hlt : c.val < U64.max := Nat.lt_of_le_of_ne (by scalar_tac) hne
    have hval : (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val = c.val + 1 := by
      change (BitVec.ofNat 64 (c.val + 1)).toNat = c.val + 1
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    omega

private theorem drawOwner_some {c c' o : U64}
    (h : DrawOwner c (some o) c') : c.val < o.val ∧ c' = o := by
  unfold DrawOwner at h
  split at h
  · obtain ⟨hnone, _⟩ := h; cases hnone
  · rename_i hne
    obtain ⟨hsome, rfl⟩ := h
    cases hsome
    have hmax : U64.max = 2 ^ 64 - 1 := by scalar_tac
    have hlt : c.val < U64.max := Nat.lt_of_le_of_ne (by scalar_tac) hne
    have hval : (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val = c.val + 1 := by
      change (BitVec.ofNat 64 (c.val + 1)).toNat = c.val + 1
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨by omega, rfl⟩

/-- Strengthened 8-conjunct invariant on `HostStateM6` (adding parent bounds for session and module
checkpoints so commit/rollback steps preserve conjunct 6). -/
private def HeldOwnersInv (st : MultiProcess.HostState) : Prop :=
  (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
  (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
     (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
      c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
  (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
  (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
     c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
  (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
  (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val) ∧
  (∀ t c o, st.tokens t = some c → c.parent = some o → o.val ≤ st.nextOwner.val) ∧
  (∀ m mc o, st.modTokens m = some mc → (mc.publication.parent = some o ∨ mc.module.parent = some o) →
     o.val ≤ st.nextOwner.val)

private theorem HeldOwnersInv.empty : HeldOwnersInv MultiProcess.HostState.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · rintro o (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) <;> cases h
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h

private theorem HeldOwnersInv.hostObs {st : MultiProcess.HostState} (h : HeldOwnersInv st) (obs : MultiProcess.HostObs) :
    HeldOwnersInv (obs.apply st) := by
  have htok : ∀ t c, (obs.apply st).tokens t = some c → st.tokens t = some c := by
    intro t c ht; unfold MultiProcess.HostObs.apply at ht; dsimp only at ht
    split at ht
    · cases ht
    · exact ht
  have hmod : ∀ m mc, (obs.apply st).modTokens m = some mc → st.modTokens m = some mc := by
    intro m mc hm; unfold MultiProcess.HostObs.apply at hm; dsimp only at hm
    split at hm
    · cases hm
    · exact hm
  have hinp : ∀ i inp, (obs.apply st).inputs i = some inp → st.inputs i = some inp := by
    intro i inp hi; unfold MultiProcess.HostObs.apply at hi; dsimp only at hi
    split at hi
    · cases hi
    · exact hi
  have hheld : ∀ o, heldOwners (obs.apply st) o → heldOwners st o := by
    rintro o (⟨t, c, ht, rfl⟩ | ⟨m, mc, hm, ho⟩)
    · exact Or.inl ⟨t, c, htok t c ht, rfl⟩
    · exact Or.inr ⟨m, mc, hmod m mc hm, ho⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ c₁ c₂ h₁ h₂ ho; exact h.1 t₁ t₂ c₁ c₂ (htok _ _ h₁) (htok _ _ h₂) ho
  · intro m₁ m₂ c₁ c₂ h₁ h₂ ho; exact h.2.1 m₁ m₂ c₁ c₂ (hmod _ _ h₁) (hmod _ _ h₂) ho
  · intro m c hm; exact h.2.2.1 m c (hmod _ _ hm)
  · intro t c m mc ht hm; exact h.2.2.2.1 t c m mc (htok _ _ ht) (hmod _ _ hm)
  · intro o ho; exact h.2.2.2.2.1 o (hheld o ho)
  · intro i inp o hi htx; exact h.2.2.2.2.2.1 i inp o (hinp _ _ hi) htx
  · intro t c o ht hp; exact h.2.2.2.2.2.2.1 t c o (htok _ _ ht) hp
  · intro m mc o hm hp; exact h.2.2.2.2.2.2.2 m mc o (hmod _ _ hm) hp

private theorem HeldOwnersInv.bumpNextOwner {st : MultiProcess.HostState} {n' : U64}
    (h : HeldOwnersInv st) (hle : st.nextOwner.val ≤ n'.val) :
    HeldOwnersInv { st with nextOwner := n' } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   fun o ho => (h.2.2.2.2.1 o ho).trans hle,
   fun i inp o hi htx => (h.2.2.2.2.2.1 i inp o hi htx).trans hle,
   fun t c o ht hp => (h.2.2.2.2.2.2.1 t c o ht hp).trans hle,
   fun m mc o hm hp => (h.2.2.2.2.2.2.2 m mc o hm hp).trans hle⟩

private theorem HeldOwnersInv.updateInput {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (iid : InputId) (inp' : parse.Input)
    (htx : ∀ o, inp'.transaction = some o → o.val ≤ st.nextOwner.val) :
    HeldOwnersInv (st.updateInput iid inp') := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  intro i inp o hi htr
  simp only [MultiProcess.HostState.updateInput, MultiProcess.setFn] at hi
  split at hi
  · cases hi; exact htx o htr
  · exact h.2.2.2.2.2.1 i inp o hi htr

private theorem HeldOwnersInv.allocInput {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (inp' : parse.Input) (hnone : inp'.transaction = none) :
    HeldOwnersInv (st.allocInput inp') := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  intro i inp o hi htr
  simp only [MultiProcess.HostState.allocInput, MultiProcess.setFn] at hi
  split at hi
  · cases hi; rw [hnone] at htr; cases htr
  · exact h.2.2.2.2.2.1 i inp o hi htr

private theorem HeldOwnersInv.dropInput {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (iid : InputId) : HeldOwnersInv (st.dropInput iid) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  intro i inp o hi htr
  simp only [MultiProcess.HostState.dropInput, MultiProcess.setFn] at hi
  split at hi
  · cases hi
  · exact h.2.2.2.2.2.1 i inp o hi htr

private theorem HeldOwnersInv.allocFrozen {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (fr : alloc.sync.Arc snapshot.thaw.Frozen) : HeldOwnersInv (st.allocFrozen fr) := h

private theorem HeldOwnersInv.dropToken {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (tid : TokenId) : HeldOwnersInv (st.dropToken tid) := by
  have htok : ∀ t c, (st.dropToken tid).tokens t = some c → st.tokens t = some c := by
    intro t c ht; simp only [MultiProcess.HostState.dropToken, MultiProcess.setFn] at ht
    split at ht
    · cases ht
    · exact ht
  refine ⟨fun t₁ t₂ c₁ c₂ h₁ h₂ ho => h.1 t₁ t₂ c₁ c₂ (htok _ _ h₁) (htok _ _ h₂) ho,
    h.2.1, h.2.2.1,
    fun t c m mc ht hm => h.2.2.2.1 t c m mc (htok _ _ ht) hm,
    fun o ho => ?_, h.2.2.2.2.2.1,
    fun t c o ht hp => h.2.2.2.2.2.2.1 t c o (htok _ _ ht) hp,
    h.2.2.2.2.2.2.2⟩
  rcases ho with ⟨t, c, ht, rfl⟩ | ⟨m, mc, hm, ho⟩
  · exact h.2.2.2.2.1 _ (Or.inl ⟨t, c, htok _ _ ht, rfl⟩)
  · exact h.2.2.2.2.1 _ (Or.inr ⟨m, mc, hm, ho⟩)

private theorem HeldOwnersInv.dropModToken {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (mid : MultiProcess.ModuleTokenId) : HeldOwnersInv (st.dropModToken mid) := by
  have hmod : ∀ m mc, (st.dropModToken mid).modTokens m = some mc → st.modTokens m = some mc := by
    intro m mc hm; simp only [MultiProcess.HostState.dropModToken, MultiProcess.setFn] at hm
    split at hm
    · cases hm
    · exact hm
  refine ⟨h.1,
    fun m₁ m₂ c₁ c₂ h₁ h₂ ho => h.2.1 m₁ m₂ c₁ c₂ (hmod _ _ h₁) (hmod _ _ h₂) ho,
    fun m c hm => h.2.2.1 m c (hmod _ _ hm),
    fun t c m mc ht hm => h.2.2.2.1 t c m mc ht (hmod _ _ hm),
    fun o ho => ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun m mc o hm hp => h.2.2.2.2.2.2.2 m mc o (hmod _ _ hm) hp⟩
  rcases ho with ⟨t, c, ht, rfl⟩ | ⟨m, mc, hm, ho⟩
  · exact h.2.2.2.2.1 _ (Or.inl ⟨t, c, ht, rfl⟩)
  · exact h.2.2.2.2.1 _ (Or.inr ⟨m, mc, hmod _ _ hm, ho⟩)

private theorem HeldOwnersInv.allocTokenFresh {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (cp : parse.transaction.Checkpoint) (n' : U64)
    (hlt : st.nextOwner.val < cp.owner.val)
    (hle : cp.owner.val ≤ n'.val)
    (hpar : ∀ o, cp.parent = some o → o.val ≤ n'.val) :
    HeldOwnersInv { st.allocToken cp with nextOwner := n' } := by
  have hn : st.nextOwner.val ≤ n'.val := by omega
  refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ c₁ c₂ h₁ h₂ ho
    simp only [MultiProcess.HostState.allocToken, MultiProcess.setFn] at h₁ h₂
    by_cases e₁ : t₁ = (st.nextTokenEvent, 0) <;> by_cases e₂ : t₂ = (st.nextTokenEvent, 0)
    · exact e₁.trans e₂.symm
    · simp only [e₁, e₂, ↓reduceIte, Option.some.injEq] at h₁ h₂
      subst h₁
      have hle2 := h.2.2.2.2.1 c₂.owner (Or.inl ⟨t₂, c₂, h₂, rfl⟩)
      rw [← ho] at hle2; omega
    · simp only [e₁, e₂, ↓reduceIte, Option.some.injEq] at h₁ h₂
      subst h₂
      have hle1 := h.2.2.2.2.1 c₁.owner (Or.inl ⟨t₁, c₁, h₁, rfl⟩)
      rw [ho] at hle1; omega
    · simp only [e₁, e₂, ↓reduceIte] at h₁ h₂
      exact h.1 t₁ t₂ c₁ c₂ h₁ h₂ ho
  · intro t c m mc ht hm
    simp only [MultiProcess.HostState.allocToken, MultiProcess.setFn] at ht
    split at ht
    · cases ht
      have hp := h.2.2.2.2.1 mc.publication.owner (Or.inr ⟨m, mc, hm, Or.inl rfl⟩)
      have hmd := h.2.2.2.2.1 mc.module.owner (Or.inr ⟨m, mc, hm, Or.inr rfl⟩)
      exact ⟨fun he => by rw [he] at hlt; omega, fun he => by rw [he] at hlt; omega⟩
    · exact h.2.2.2.1 t c m mc ht hm
  · rintro o (⟨t, c, ht, rfl⟩ | ⟨m, mc, hm, ho⟩)
    · simp only [MultiProcess.HostState.allocToken, MultiProcess.setFn] at ht
      split at ht
      · cases ht; exact hle
      · exact (h.2.2.2.2.1 c.owner (Or.inl ⟨t, c, ht, rfl⟩)).trans hn
    · exact (h.2.2.2.2.1 o (Or.inr ⟨m, mc, hm, ho⟩)).trans hn
  · intro i inp o hi htr; exact (h.2.2.2.2.2.1 i inp o hi htr).trans hn
  · intro t c o ht hp
    simp only [MultiProcess.HostState.allocToken, MultiProcess.setFn] at ht
    split at ht
    · cases ht; exact hpar o hp
    · exact (h.2.2.2.2.2.2.1 t c o ht hp).trans hn
  · intro m mc o hm hp; exact (h.2.2.2.2.2.2.2 m mc o hm hp).trans hn

private theorem HeldOwnersInv.allocModTokenFresh {st : MultiProcess.HostState} (h : HeldOwnersInv st)
    (mc : parse.artifact.ModuleCheckpoint) (n' : U64)
    (hlt1 : st.nextOwner.val < mc.publication.owner.val)
    (hlt2 : mc.publication.owner.val < mc.module.owner.val)
    (hle : mc.module.owner.val ≤ n'.val)
    (hpar1 : ∀ o, mc.publication.parent = some o → o.val ≤ n'.val)
    (hpar2 : ∀ o, mc.module.parent = some o → o.val ≤ n'.val) :
    HeldOwnersInv { st.allocModToken mc with nextOwner := n' } := by
  have hn : st.nextOwner.val ≤ n'.val := by omega
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ c₁ c₂ h₁ h₂ ho
    simp only [MultiProcess.HostState.allocModToken, MultiProcess.setFn] at h₁ h₂
    by_cases e₁ : m₁ = st.nextModToken <;> by_cases e₂ : m₂ = st.nextModToken
    · exact e₁.trans e₂.symm
    · simp only [e₁, e₂, ↓reduceIte, Option.some.injEq] at h₁ h₂
      subst h₁
      have hp2 := h.2.2.2.2.1 c₂.publication.owner (Or.inr ⟨m₂, c₂, h₂, Or.inl rfl⟩)
      have hm2 := h.2.2.2.2.1 c₂.module.owner (Or.inr ⟨m₂, c₂, h₂, Or.inr rfl⟩)
      rcases ho with he | he | he
      · rw [← he] at hp2; omega
      · rw [← he] at hm2; omega
      · rw [← he] at hm2; omega
    · simp only [e₁, e₂, ↓reduceIte, Option.some.injEq] at h₁ h₂
      subst h₂
      have hp1 := h.2.2.2.2.1 c₁.publication.owner (Or.inr ⟨m₁, c₁, h₁, Or.inl rfl⟩)
      have hm1 := h.2.2.2.2.1 c₁.module.owner (Or.inr ⟨m₁, c₁, h₁, Or.inr rfl⟩)
      rcases ho with he | he | he
      · rw [he] at hp1; omega
      · rw [he] at hm1; omega
      · rw [he] at hp1; omega
    · simp only [e₁, e₂, ↓reduceIte] at h₁ h₂
      exact h.2.1 m₁ m₂ c₁ c₂ h₁ h₂ ho
  · intro m c hm
    simp only [MultiProcess.HostState.allocModToken, MultiProcess.setFn] at hm
    split at hm
    · cases hm; intro he; rw [he] at hlt2; omega
    · exact h.2.2.1 m c hm
  · intro t c m mc' ht hm
    simp only [MultiProcess.HostState.allocModToken, MultiProcess.setFn] at hm
    split at hm
    · cases hm
      have hct := h.2.2.2.2.1 c.owner (Or.inl ⟨t, c, ht, rfl⟩)
      exact ⟨fun he => by rw [he] at hct; omega, fun he => by rw [he] at hct; omega⟩
    · exact h.2.2.2.1 t c m mc' ht hm
  · rintro o (⟨t, c, ht, rfl⟩ | ⟨m, mc', hm, ho⟩)
    · exact (h.2.2.2.2.1 c.owner (Or.inl ⟨t, c, ht, rfl⟩)).trans hn
    · simp only [MultiProcess.HostState.allocModToken, MultiProcess.setFn] at hm
      split at hm
      · cases hm
        dsimp only
        rcases ho with rfl | rfl <;> omega
      · exact (h.2.2.2.2.1 o (Or.inr ⟨m, mc', hm, ho⟩)).trans hn
  · intro i inp o hi htr; exact (h.2.2.2.2.2.1 i inp o hi htr).trans hn
  · intro t c o ht hp; exact (h.2.2.2.2.2.2.1 t c o ht hp).trans hn
  · intro m mc' o hm hp
    simp only [MultiProcess.HostState.allocModToken, MultiProcess.setFn] at hm
    split at hm
    · cases hm
      rcases hp with hp | hp
      · exact hpar1 o hp
      · exact hpar2 o hp
    · exact (h.2.2.2.2.2.2.2 m mc' o hm hp).trans hn

private theorem endStateM6_snoc (p : List MultiProcess.CallEvent) (ev : MultiProcess.CallEvent) :
    MultiProcess.endState (p ++ [ev]) = ev.post := by
  simp [MultiProcess.endState]

section StepAndMain
variable (F : NonCpTxFrames)
include F

private theorem held_owners_inv_step
    {st : MultiProcess.HostState} {ev : MultiProcess.CallEvent}
    (hst : HeldOwnersInv st) (hstep : StepGraphM6 st ev) :
    HeldOwnersInv ev.post := by
  obtain ⟨hpreEq, hbody⟩ := hstep
  have hpre : HeldOwnersInv ev.pre := hpreEq ▸ hst.hostObs ev.hostObs
  have hload : ∀ (isRoot : Bool) backing secs tc threads inp',
      LoadBootstrapStep isRoot backing secs tc threads (.Ok inp') → inp'.transaction = none := by
    intro isRoot backing secs tc threads inp' ⟨hsecs, hcall⟩
    have hbase : ∀ r, snapshot.load_bootstrap_mapped backing (MultiProcess.abiSections secs hsecs) (MultiProcess.abiDigest tc) threads = Result.ok (.Ok r) →
        r.transaction = none := by
      intro r hl
      unfold snapshot.load_bootstrap_mapped at hl
      obtain ⟨r0, _, hl⟩ := tx_bind_eq_ok hl
      cases r0 with
      | Err _ => cases Result.ok_injective hl
      | Ok val =>
        obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
        obtain ⟨r1, hfi, hl⟩ := tx_bind_eq_ok hl
        cases r1 with
        | Err _ => cases Result.ok_injective hl
        | Ok val1 =>
          have hv1 := from_image_tx F hfi
          obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
          obtain ⟨⟨r2, val2⟩, hdec, hl⟩ := tx_bind_eq_ok hl
          have hv2 : val2.transaction = none := (F.decode_bootstrap _ _ _ _ _ hdec).trans hv1
          cases r2 with
          | Err _ =>
            obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
            obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
            obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
            cases Result.ok_injective hl
          | Ok _ =>
            obtain ⟨r3, _, hl⟩ := tx_bind_eq_ok hl
            cases r3 with
            | Err _ =>
              obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
              obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
              obtain ⟨_, _, hl⟩ := tx_bind_eq_ok hl
              cases Result.ok_injective hl
            | Ok _ =>
              cases Result.ok_injective hl
              exact hv2
    cases isRoot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      exact hbase inp' hcall
    | true =>
      simp only [↓reduceIte] at hcall
      unfold snapshot.load_bootstrap_mapped_root at hcall
      obtain ⟨r0, hl, hmap⟩ := tx_bind_eq_ok hcall
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.map] at hmap
        cases Result.ok_injective hmap
      | Ok val =>
        simp only [core.result.Result.map,
          parse.Input.into_root.Insts.CoreOpsFunctionFnOnceTupleInputInput.call_once] at hmap
        obtain ⟨y, hy, hok⟩ := tx_bind_eq_ok hmap
        cases Result.ok_injective hok
        exact (F.into_root val inp' hy).trans (hbase val hl)
  rcases ev with ⟨call, pre, ret, post, hostObs⟩
  dsimp only at hpre hbody ⊢
  cases call with
  | session c =>
    cases c with
    | newInput threads =>
      obtain ⟨inp', hnew, _, rfl⟩ := hbody
      exact hpre.allocInput inp' (input_new_tx hnew)
    | mkStrName iid pfx s =>
      obtain ⟨inp, inp', _, hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.str_name _ _ _ _ hc).symm.trans ho))
    | mkNumName iid pfx k =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.num_name _ _ _ _ hc).symm.trans ho))
    | level iid u =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.level _ _ _ hc).symm.trans ho))
    | node iid e =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.node _ _ _ hc).symm.trans ho))
    | declare iid d =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.declare _ _ _ hc).symm.trans ho))
    | flush iid =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.flush _ _ hc).symm.trans ho))
    | whnfUnder iid ps e n =>
      obtain ⟨inp, inp', _, hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.whnf_under _ _ _ _ _ hc).symm.trans ho))
    | inferUnder iid ps e n =>
      obtain ⟨inp, inp', _, hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.infer_under _ _ _ _ _ hc).symm.trans ho))
    | defEqUnder iid ps a b n =>
      obtain ⟨inp, inp', _, hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.is_def_eq_under _ _ _ _ _ _ hc).symm.trans ho))
    | inspect iid op =>
      obtain ⟨_, _, _, rfl⟩ := hbody; exact hpre
    | viewOp iid op =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      have htx : inp'.transaction = inp.transaction := by
        cases op with
        | declarationName n => exact F.declaration_name _ _ _ hc
        | displayName n => exact F.display_name _ _ _ hc
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi (htx.symm.trans ho))
    | releaseCheckingMemory iid =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.release_checking_memory _ _ hc).symm.trans ho))
    | takeRelease iid =>
      obtain ⟨inp, inp', hi, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.take_large_checking_release _ _ hc).symm.trans ho))
    | checkpoint iid =>
      obtain ⟨inp, inp1, flushRet, hi, hfl, hrest⟩ := hbody
      have htx1 : inp1.transaction = inp.transaction := F.flush inp _ hfl
      cases flushRet with
      | Err e =>
        obtain ⟨_, rfl⟩ := hrest
        exact hpre.updateInput iid inp1 (fun o ho =>
          hpre.2.2.2.2.2.1 iid inp o hi (htx1.symm.trans ho))
      | Ok u =>
        obtain ⟨drawAns, nextOwner', inp', rawRet, hdraw, hcaf, hmatch⟩ := hrest
        have ⟨hcaf_ok, hcaf_err⟩ := checkpoint_after_flush_tx hcaf
        have hmono := drawOwner_mono hdraw
        cases rawRet with
        | Err e =>
          obtain ⟨_, rfl⟩ := hmatch
          have htx' : inp'.transaction = inp.transaction := (hcaf_err e rfl).trans htx1
          exact (hpre.updateInput iid inp' (fun o ho =>
            hpre.2.2.2.2.2.1 iid inp o hi (htx'.symm.trans ho))).bumpNextOwner hmono
        | Ok cp =>
          obtain ⟨_, rfl⟩ := hmatch
          obtain ⟨o, ho, hown, hpar, htx'⟩ := hcaf_ok cp rfl
          subst ho
          obtain ⟨hlt, rfl⟩ := drawOwner_some hdraw
          have hupd : HeldOwnersInv { pre.updateInput iid inp' with nextOwner := nextOwner' } := by
            have hb := hpre.bumpNextOwner (le_of_lt hlt)
            exact hb.updateInput iid inp' (fun o' ho' => by
              rw [htx'] at ho'; cases ho'; exact le_refl _)
          have hpre_alloc := hpre.allocTokenFresh cp nextOwner' (hown ▸ hlt) (hown ▸ le_refl _)
            (fun p hp => by
              have hp' : inp.transaction = some p := (hpar.trans htx1).symm.trans hp
              exact (hpre.2.2.2.2.2.1 iid inp p hi hp').trans (le_of_lt hlt))
          refine ⟨hpre_alloc.1, hpre_alloc.2.1, hpre_alloc.2.2.1, hpre_alloc.2.2.2.1,
            hpre_alloc.2.2.2.2.1, hupd.2.2.2.2.2.1, hpre_alloc.2.2.2.2.2.2.1, hpre_alloc.2.2.2.2.2.2.2⟩
    | commitCheckpoint iid tid =>
      obtain ⟨inp, inp', cp, hi, ht, hc, rfl⟩ := hbody
      exact hpre.updateInput iid inp' (fun o ho => by
        rcases commit_checkpoint_tx F hc with he | he
        · exact hpre.2.2.2.2.2.1 iid inp o hi (he.symm.trans ho)
        · exact hpre.2.2.2.2.2.2.1 tid cp o ht (he.symm.trans ho))
    | rollbackCheckpoint iid tid =>
      obtain ⟨inp, inp', cp, hi, ht, hr, rfl⟩ := hbody
      exact (hpre.updateInput iid inp' (fun o ho => by
        rcases rollback_tx hr with he | he
        · exact hpre.2.2.2.2.2.1 iid inp o hi (he.symm.trans ho)
        · exact hpre.2.2.2.2.2.2.1 tid cp o ht (he.symm.trans ho))).dropToken tid
  | newRoot threads =>
    obtain ⟨inp', hnew, _, rfl⟩ := hbody
    exact hpre.allocInput inp' (input_new_root_tx F hnew)
  | nameNativeModule iid idx nm =>
    obtain ⟨inp, inp', _, hi, hc, rfl⟩ := hbody
    exact hpre.updateInput iid inp' (fun o ho =>
      hpre.2.2.2.2.2.1 iid inp o hi ((F.name_native_module _ _ _ _ hc).symm.trans ho))
  | registerUnexposedDefs iid idx names =>
    obtain ⟨inp, inp', _, hi, hc, rfl⟩ := hbody
    exact hpre.updateInput iid inp' (fun o ho =>
      hpre.2.2.2.2.2.1 iid inp o hi ((F.register_unexposed_defs _ _ _ _ hc).symm.trans ho))
  | enterRootView iid idx nm imports mask exposeAll exposed =>
    obtain ⟨inp, inp', _, _, _, _, hi, hc, rfl⟩ := hbody
    exact hpre.updateInput iid inp' (fun o ho =>
      hpre.2.2.2.2.2.1 iid inp o hi ((F.enter_root_view _ _ _ _ _ _ _ _ hc).symm.trans ho))
  | beginModuleArtifact iid arg =>
    obtain ⟨inp, inp', rawArg, draw₁, draw₂, midOwner, nextOwner', rawRet, hi, _, hd₁, hd₂, hbm, hmatch⟩ := hbody
    have ⟨hbm_ok, hbm_err⟩ := beginModuleArtifactDraw_tx F hbm
    have hm1 := drawOwner_mono hd₁
    have hm2 := drawOwner_mono hd₂
    have hm12 : pre.nextOwner.val ≤ nextOwner'.val := hm1.trans hm2
    cases rawRet with
    | Err e =>
      obtain ⟨_, rfl⟩ := hmatch
      have hb := hpre.bumpNextOwner hm12
      exact hb.updateInput iid inp' (fun o ho => by
        rcases hbm_err e rfl with he | ⟨o₁, ho₁, he⟩ | ⟨o₂, ho₂, he⟩
        · exact (hpre.2.2.2.2.2.1 iid inp o hi (he.symm.trans ho)).trans hm12
        · subst ho₁; obtain ⟨_, rfl⟩ := drawOwner_some hd₁
          rw [he] at ho; cases ho; exact hm2
        · subst ho₂; obtain ⟨_, rfl⟩ := drawOwner_some hd₂
          rw [he] at ho; cases ho; exact le_refl _)
    | Ok rawCp =>
      obtain ⟨_, rfl⟩ := hmatch
      obtain ⟨o₁, o₂, ho₁, ho₂, hpub_own, hpub_par, hmod_own, hmod_par, htx'⟩ := hbm_ok rawCp rfl
      subst ho₁; subst ho₂
      obtain ⟨hlt1, rfl⟩ := drawOwner_some hd₁
      obtain ⟨hlt2, rfl⟩ := drawOwner_some hd₂
      have hupd : HeldOwnersInv { pre.updateInput iid inp' with nextOwner := nextOwner' } := by
        have hb := hpre.bumpNextOwner (by omega)
        exact hb.updateInput iid inp' (fun o' ho' => by
          rw [htx'] at ho'; cases ho'; exact le_refl _)
      have hpre_alloc := hpre.allocModTokenFresh rawCp nextOwner' (hpub_own ▸ hlt1) (hpub_own ▸ hmod_own ▸ hlt2)
        (hmod_own ▸ le_refl _)
        (fun p hp => (hpre.2.2.2.2.2.1 iid inp p hi (hpub_par.symm.trans hp)).trans (by omega))
        (fun p hp => by rw [hmod_par] at hp; cases hp; omega)
      refine ⟨hpre_alloc.1, hpre_alloc.2.1, hpre_alloc.2.2.1, hpre_alloc.2.2.2.1,
        hpre_alloc.2.2.2.2.1, hupd.2.2.2.2.2.1, hpre_alloc.2.2.2.2.2.2.1, hpre_alloc.2.2.2.2.2.2.2⟩
  | commitModuleArtifact iid cp arg prov =>
    obtain ⟨inp, inp', rawCp, rawArg, rawRet, hi, hm, _, hc, rfl, _⟩ := hbody
    exact (hpre.updateInput iid inp' (fun o ho => by
      rcases commit_module_artifact_tx F hc with he | he | he
      · exact hpre.2.2.2.2.2.1 iid inp o hi (he.symm.trans ho)
      · exact hpre.2.2.2.2.2.2.2 cp rawCp o hm (Or.inr (he.symm.trans ho))
      · exact hpre.2.2.2.2.2.2.2 cp rawCp o hm (Or.inl (he.symm.trans ho)))).dropModToken cp
  | rollbackModuleArtifact iid cp =>
    obtain ⟨inp, inp', rawCp, hi, hm, hr, rfl⟩ := hbody
    exact (hpre.updateInput iid inp' (fun o ho => by
      rcases rollback_module_artifact_tx hr with he | he | he
      · exact hpre.2.2.2.2.2.1 iid inp o hi (he.symm.trans ho)
      · exact hpre.2.2.2.2.2.2.2 cp rawCp o hm (Or.inr (he.symm.trans ho))
      · exact hpre.2.2.2.2.2.2.2 cp rawCp o hm (Or.inl (he.symm.trans ho)))).dropModToken cp
  | importModuleArtifact iid arg bytes hash =>
    obtain ⟨inp, inp', rawArg, hb, draw₁, draw₂, midOwner, nextOwner', rawRet, hi, _, hd₁, hd₂, himp, rfl, _⟩ := hbody
    have hm1 := drawOwner_mono hd₁
    have hm2 := drawOwner_mono hd₂
    have hm12 : pre.nextOwner.val ≤ nextOwner'.val := hm1.trans hm2
    have hinv := hpre.bumpNextOwner hm12
    exact hinv.updateInput iid inp' (fun o ho => by
      rcases importModuleArtifactDraw_tx F himp with he | ⟨o₁, ho₁, he⟩ | ⟨o₂, ho₂, he⟩
      · exact (hpre.2.2.2.2.2.1 iid inp o hi (he.symm.trans ho)).trans hm12
      · subst ho₁; obtain ⟨_, rfl⟩ := drawOwner_some hd₁
        rw [he] at ho; cases ho; exact hm2
      · subst ho₂; obtain ⟨_, rfl⟩ := drawOwner_some hd₂
        rw [he] at ho; cases ho; exact le_refl _)
  | writeBootstrap iid path secs tc =>
    obtain ⟨_, _, rfl, _⟩ := hbody; exact hpre
  | loadBootstrapMapped bytes secs tc threads =>
    obtain ⟨backing, rawRet, _, hstepB, hmatch⟩ := hbody
    cases rawRet with
    | Err _ => obtain ⟨_, rfl⟩ := hmatch; exact hpre
    | Ok inp' =>
      obtain ⟨_, rfl⟩ := hmatch
      exact hpre.allocInput inp' (hload false backing secs tc threads inp' hstepB)
  | loadBootstrapMappedRoot bytes secs tc threads =>
    obtain ⟨backing, rawRet, _, hstepB, hmatch⟩ := hbody
    cases rawRet with
    | Err _ => obtain ⟨_, rfl⟩ := hmatch; exact hpre
    | Ok inp' =>
      obtain ⟨_, rfl⟩ := hmatch
      exact hpre.allocInput inp' (hload true backing secs tc threads inp' hstepB)
  | freeze iid =>
    obtain ⟨inp, rawRet, hi, hfr, hmatch⟩ := hbody
    cases rawRet with
    | Ok arcFr =>
      obtain ⟨_, rfl⟩ := hmatch
      exact (hpre.dropInput iid).allocFrozen arcFr
    | Err p =>
      obtain ⟨e, inp'⟩ := p
      obtain ⟨_, rfl⟩ := hmatch
      exact hpre.updateInput iid inp' (fun o ho =>
        hpre.2.2.2.2.2.1 iid inp o hi ((F.freeze inp e inp' hfr).symm.trans ho))
  | thaw fid threads =>
    obtain ⟨arcFr, inp', _, hth, _, rfl⟩ := hbody
    exact hpre.allocInput inp' (thaw_tx F hth)
  | checkerPool _ =>
    obtain ⟨ch, _, rfl⟩ := hbody
    exact hpre
  | cloneCheckers pid =>
    obtain ⟨ch, ch', _, _, _, rfl⟩ := hbody
    exact hpre
  | bindCheckers iid pid =>
    obtain ⟨inp, ch, inp', hi, _, hbind, _, rfl⟩ := hbody
    have hinp' : inp' = { inp with checkers := ch } := Result.ok_injective hbind.symm
    subst hinp'
    exact hpre.updateInput iid { inp with checkers := ch } (fun o ho =>
      hpre.2.2.2.2.2.1 iid inp o hi ho)

private theorem held_owners_inv_of_exec {b p} (hrun : ExecPinnedM6 b p) :
    HeldOwnersInv (MultiProcess.endState p) := by
  induction hrun with
  | nil _ => exact HeldOwnersInv.empty
  | @snoc p ev _ hstep ih =>
    rw [endStateM6_snoc]
    exact held_owners_inv_step F ih hstep

theorem held_owners_distinct_of_frames {b p} (hrun : ExecPinnedM6 b p) :
    let st := MultiProcess.endState p
    (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
    (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
       (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
        c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
    (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
    (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
       c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
    (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
    (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val) := by
  have h := held_owners_inv_of_exec F hrun
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end StepAndMain


private theorem nonCpTxFramesInst : NonCpTxFrames := {
  str_name s pfx part out h := (TxFrames.Kernel.parse.Input.str_name.kept s pfx part out h).2
  num_name s pfx k out h := (TxFrames.Kernel.parse.Input.num_name.kept s pfx k out h).2
  level s u out h := (TxFrames.Kernel.parse.Input.level.kept s u out h).2
  node s e out h := (TxFrames.Kernel.parse.Input.node.kept s e out h).2
  declare s d out h := (TxFrames.Kernel.declaration.Input.declare.kept s d out h).2
  flush s out h := (TxFrames.Kernel.parse.Input.flush.kept s out h).2
  whnf_under s ps e n out h := (TxFrames.Kernel.parse.query.Input.whnf_under.kept s ps e n out h).2
  infer_under s ps e n out h := (TxFrames.Kernel.parse.query.Input.infer_under.kept s ps e n out h).2
  is_def_eq_under s ps a b n out h := (TxFrames.Kernel.parse.query.Input.is_def_eq_under.kept s ps a b n out h).2
  declaration_name s n out h := (TxFrames.Kernel.parse.views.Input.declaration_name.kept s n out h).2
  display_name s n out h := (TxFrames.Kernel.parse.views.Input.display_name.kept s n out h).2
  release_checking_memory s out h := (TxFrames.Kernel.parse.Input.release_checking_memory.kept s out h).2
  take_large_checking_release s out h := (TxFrames.Kernel.parse.Input.take_large_checking_release.kept s out h).2
  name_native_module s idx nm out h := (TxFrames.Kernel.parse.views.Input.name_native_module.kept s idx nm out h).2
  register_unexposed_defs s idx ns out h := (TxFrames.Kernel.parse.views.Input.register_unexposed_defs.kept s idx ns out h).2
  enter_root_view s idx nm imps mask exposeAll exposed out h := (TxFrames.Kernel.parse.views.Input.enter_root_view.kept s idx nm imps mask exposeAll exposed out h).2
  enter_module_view s idx nm imps mask exposeAll exposed out h := (TxFrames.Kernel.parse.views.Input.enter_module_view.kept s idx nm imps mask exposeAll exposed out h).2
  replay s r m prov out h := (TxFrames.Kernel.parse.artifact.replay.kept s r m prov out h).2
  decode_bootstrap s img secs tc out h := (TxFrames.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry.kept s img secs tc out h).2
  freeze s e s' h := TxFrames.Kernel.snapshot.thaw.freeze.kept s (.Err (e, s')) h
  refresh_context s f out h := TxFrames.Kernel.parse.views.Input.refresh_context.kept s f out h
  thaw_views s v out h := TxFrames.Kernel.parse.Input.thaw_views.kept s v out h
  into_root s out h := TxFrames.Kernel.parse.Input.into_root.kept s out h }

/-- Distinctness and `nextOwner` bound of all held checkpoint owners along `ExecPinnedM6`. -/
theorem held_owners_distinct_impl {b p} (hrun : ExecPinnedM6 b p) :
    let st := MultiProcess.endState p
    (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
    (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
       (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
        c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
    (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
    (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
       c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
    (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
    (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val) :=
  held_owners_distinct_of_frames nonCpTxFramesInst hrun

end HeldOwnersDistinctProof
end HeldOwnersDistinctSection

/-- Distinctness and `nextOwner` bound of all held checkpoint owners along `ExecPinnedM6`. -/
theorem held_owners_distinct {b p} (hrun : ExecPinnedM6 b p) :
    let st := MultiProcess.endState p
    (∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ → c₁.owner = c₂.owner → t₁ = t₂) ∧
    (∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
       (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
        c₁.publication.owner = c₂.module.owner) → m₁ = m₂) ∧
    (∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner) ∧
    (∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
       c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner) ∧
    (∀ o, heldOwners st o → o.val ≤ st.nextOwner.val) ∧
    (∀ iid inp o, st.inputs iid = some inp → inp.transaction = some o → o.val ≤ st.nextOwner.val) :=
  HeldOwnersDistinctProof.held_owners_distinct_impl hrun

private def _root_.Leap.Statement.MultiProcess.Event.frozen? : MultiProcess.Event → Option MultiProcess.FrozenId
  | ⟨.freeze _, .Ok fid⟩ => some fid
  | _ => none

private theorem _root_.Leap.Statement.MultiProcess.Event.frozen?_eq_some {ev : MultiProcess.Event} {fid : MultiProcess.FrozenId} :
    ev.frozen? = some fid ↔ ∃ iid, ev = ⟨.freeze iid, .Ok fid⟩ := by
  cases ev with
  | mk c r =>
    cases c with
    | freeze iid =>
      cases r with
      | Ok f => simp [MultiProcess.Event.frozen?]
      | Err e => simp [MultiProcess.Event.frozen?]
    | _ => simp [MultiProcess.Event.frozen?]

private theorem m6LeaveState_frozen {st post : MultiProcess.HostState} {c : MultiProcess.Call} {args : MultiProcess.Args c}
    {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c args ret}
    (h : MultiProcess.leaveState st c args ret out = some post) :
    (∀ fid fr, post.frozens fid = some fr →
      st.frozens fid = some fr ∨
      (fid = st.nextFrozenId ∧ post.nextFrozenId = fid + 1 ∧
        (⟨c, ret⟩ : MultiProcess.Event).frozen? = some fid)) ∧
    st.nextFrozenId ≤ post.nextFrozenId ∧
    (∀ fid, (⟨c, ret⟩ : MultiProcess.Event).frozen? = some fid →
      post.nextFrozenId = st.nextFrozenId + 1 ∧ fid = st.nextFrozenId) := by
  cases c <;> cases args <;> (try cases ret) <;> (try cases out) <;>
    simp only [MultiProcess.leaveState, MultiProcess.sessionLeaveState, MultiProcess.loadLeaveState] at h <;>
    (repeat' split at h) <;>
    (try (simp only [Option.some.injEq] at h)) <;>
    cases h <;>
    simp only [MultiProcess.HostState.updateInput, MultiProcess.HostState.allocInput, MultiProcess.HostState.allocToken,
      MultiProcess.HostState.dropToken, MultiProcess.HostState.allocModToken, MultiProcess.HostState.dropModToken,
      MultiProcess.HostState.dropInput, MultiProcess.HostState.allocFrozen, MultiProcess.HostState.allocPool, MultiProcess.HostState.dropPool,
      MultiProcess.setFn, Nat.le_succ, le_refl, MultiProcess.Event.frozen?, true_and, reduceCtorEq] <;>
    (try exact ⟨fun _ _ hfr => Or.inl hfr, fun _ h => h.elim⟩)
  case freeze.up.Ok.Ok.isTrue.refl =>
    rename_i iid0 down0 fid0 fr0 hidx
    refine ⟨fun fid fr hfr => ?_, fun fid hf2 => ?_⟩
    · by_cases hf : fid = st.nextFrozenId
      · right
        refine ⟨hf, by rw [hf], ?_⟩
        change (⟨MultiProcess.Call.freeze iid0, core.result.Result.Ok fid0⟩ : MultiProcess.Event).frozen? = some fid
        simp only [MultiProcess.Event.frozen?]
        rw [hf, ← hidx]
      · left
        rw [ite_eq_right hf] at hfr
        exact hfr
    · change some fid0 = some fid at hf2
      have hff : fid0 = fid := Option.some.inj hf2
      obtain rfl : fid = fid0 := hff.symm
      exact hidx

private def eventOfM6 (ev : MultiProcess.CallEvent) : MultiProcess.Event := ⟨ev.call, ev.ret⟩

private theorem hostObs_apply_frozens {obs : MultiProcess.HostObs} {st : MultiProcess.HostState} {fid : MultiProcess.FrozenId} {fr : _}
    (h : (obs.apply st).frozens fid = some fr) : st.frozens fid = some fr := by
  unfold MultiProcess.HostObs.apply at h
  simp only at h
  split at h
  · cases h
  · exact h

private theorem hostObs_apply_next (obs : MultiProcess.HostObs) (st : MultiProcess.HostState) :
    (obs.apply st).nextFrozenId = st.nextFrozenId := rfl

private def OkFreezeAt (pref : List MultiProcess.CallEvent) (j : Nat) (fid : MultiProcess.FrozenId) : Prop :=
  ∃ ev : MultiProcess.CallEvent, pref[j]? = some ev ∧ (⟨ev.call, ev.ret⟩ : MultiProcess.Event).frozen? = some fid

private theorem okFreezeAt_transcript {pref : List MultiProcess.CallEvent} {tr : MultiProcess.Transcript}
    (htr : tr = pref.map eventOfM6) (j : Nat) (fid : MultiProcess.FrozenId) :
    OkFreezeAt pref j fid ↔ ∃ iid, tr[j]? = some (⟨.freeze iid, .Ok fid⟩ : MultiProcess.Event) := by
  subst htr
  unfold OkFreezeAt
  rw [List.getElem?_map]
  constructor
  · rintro ⟨ev, hev, hf⟩
    obtain ⟨iid, hiid⟩ := MultiProcess.Event.frozen?_eq_some.mp hf
    exact ⟨iid, by simp only [hev, Option.map_some, hiid, eventOfM6]⟩
  · rintro ⟨iid, hiid⟩
    cases h : pref[j]? with
    | none => rw [h] at hiid; simp at hiid
    | some ev =>
      refine ⟨ev, rfl, ?_⟩
      have h1 := hiid
      rw [h, Option.map_some] at h1
      simp only [Option.some.injEq, eventOfM6] at h1 ⊢
      rw [h1]
      simp [MultiProcess.Event.frozen?]

private theorem okFreezeAt_of_transcript {pref : List MultiProcess.CallEvent} {tr : MultiProcess.Transcript}
    (htr : tr = pref.map eventOfM6) {j : Nat} {fid : MultiProcess.FrozenId} {iid : InputId}
    (h : tr[j]? = some (⟨.freeze iid, .Ok fid⟩ : MultiProcess.Event)) : OkFreezeAt pref j fid :=
  (okFreezeAt_transcript htr j fid).mpr ⟨iid, h⟩

private structure FrozenInv (pref : List MultiProcess.CallEvent) (k : Nat) : Prop where
  alloc : ∀ (fid : MultiProcess.FrozenId) (fr : _), (MultiProcess.endState (pref.take k)).frozens fid = some fr →
    ∃ j, j < k ∧ OkFreezeAt pref j fid
  ident : ∀ j, j < k → ∀ fid, OkFreezeAt pref j fid →
    fid = (MultiProcess.endState (pref.take j)).nextFrozenId
  mono : ∀ j j', j ≤ j' → j' ≤ k →
    (MultiProcess.endState (pref.take j)).nextFrozenId ≤ (MultiProcess.endState (pref.take j')).nextFrozenId
  incr : ∀ j, j < k → ∀ fid, OkFreezeAt pref j fid →
    (MultiProcess.endState (pref.take (j + 1))).nextFrozenId =
      (MultiProcess.endState (pref.take j)).nextFrozenId + 1

private theorem frozenInv_empty (pref : List MultiProcess.CallEvent) : FrozenInv pref 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro fid fr hfr
    simp [MultiProcess.endState, MultiProcess.HostState.empty] at hfr
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro j j' hj hj'
    have h2 : j' = 0 := Nat.le_zero.mp hj'
    subst h2
    have h1 : j = 0 := Nat.le_zero.mp hj
    subst h1
    exact Nat.le_refl _
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)

private theorem frozenInv_succ {b : BuildIdentity} {relied : Nat → Prop} {pref : List MultiProcess.CallEvent}
    {σ : MultiProcess.ConcurrentRuntime}
    (hexec : MultiProcess.ExecToConcurrent b relied pref σ) {k : Nat} (hk : k < pref.length)
    (ih : FrozenInv pref k) : FrozenInv pref (k + 1) := by
  have hev : pref[k]? = some (pref[k]'hk) := List.getElem?_eq_getElem hk
  have htake : pref.take (k + 1) = pref.take k ++ [pref[k]'hk] := by
    rw [← List.take_concat_get' pref k hk]
  have hpost : MultiProcess.endState (pref.take (k + 1)) = (pref[k]'hk).post := by
    rw [htake]
    simp only [MultiProcess.endState, List.getLast?_concat]
  obtain ⟨heqpre, owner, prior, inner, later, args, out, hlog, hlen, hframe, hren⟩ :=
    hexec.2.2 k hk
  obtain ⟨_hargs, hleave⟩ := hframe
  obtain ⟨hfrz, hle, hid⟩ := m6LeaveState_frozen hleave
  have hpreNext : (pref[k]'hk).pre.nextFrozenId = (MultiProcess.endState (pref.take k)).nextFrozenId := by
    rw [heqpre]; exact hostObs_apply_next _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro fid fr h
    rw [hpost] at h
    rcases hfrz fid fr h with h1 | ⟨h2, h3, h4⟩
    · rw [heqpre] at h1
      obtain ⟨j, hj, hok⟩ := ih.alloc fid fr (hostObs_apply_frozens h1)
      exact ⟨j, Nat.lt_succ_of_lt hj, hok⟩
    · exact ⟨k, Nat.lt_succ_self k, ⟨pref[k]'hk, hev, h4⟩⟩
  · intro j hj fid hok
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · exact ih.ident j hlt fid hok
    · rw [heq] at hok
      obtain ⟨ev0, hev0, hf0⟩ := hok
      have hEq : ev0 = pref[k]'hk := by
        rw [hev] at hev0
        exact (Option.some.inj hev0).symm
      subst hEq
      rw [heq, ← hpreNext]
      exact (hid fid hf0).2
  · intro j j' hj hjk
    rcases Nat.lt_or_eq_of_le hjk with hj' | hj'
    · exact ih.mono j j' hj (Nat.lt_succ_iff.mp hj')
    · subst hj'
      have hmid : (MultiProcess.endState (pref.take k)).nextFrozenId ≤ (pref[k]'hk).post.nextFrozenId := by
        rw [← hpreNext]; exact hle
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · have h1 := ih.mono j k (Nat.lt_succ_iff.mp hlt) (Nat.le_refl k)
        rw [hpost]
        exact Nat.le_trans h1 hmid
      · subst heq
        exact Nat.le_refl _
  · intro j hj fid hok
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · exact ih.incr j hlt fid hok
    · rw [heq] at hok
      obtain ⟨ev0, hev0, hf0⟩ := hok
      have hEq : ev0 = pref[k]'hk := by
        rw [hev] at hev0
        exact (Option.some.inj hev0).symm
      subst hEq
      rw [heq, hpost, ← hpreNext]
      exact (hid fid hf0).1

private theorem frozenInv_of_exec {b : BuildIdentity} {relied : Nat → Prop} {pref : List MultiProcess.CallEvent}
    {σ : MultiProcess.ConcurrentRuntime}
    (hexec : MultiProcess.ExecToConcurrent b relied pref σ) :
    ∀ k, k ≤ pref.length → FrozenInv pref k := by
  intro k
  induction k with
  | zero => intro _; exact frozenInv_empty pref
  | succ k ih =>
    intro hk
    exact frozenInv_succ hexec (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))

private theorem m6ArgsAt_thaw {st : MultiProcess.HostState} {c : MultiProcess.Call} {args : MultiProcess.Args c} {fid : MultiProcess.FrozenId}
    {thr : NonZeroUsize} (h : MultiProcess.argsAt st c args) (hc : c = .thaw fid thr) :
    ∃ fr, st.frozens fid = some fr := by
  subst hc
  exact ⟨args.down, h⟩

/-- Every `thaw` in a run cites a unique earlier `Ok` `freeze` in the same run. -/
theorem thaw_in_run {b relied tr i fid threads iid'} (hrun : MultiProcess.Runs b relied tr)
    (hi : tr[i]? = some (⟨.thaw fid threads, iid'⟩ : MultiProcess.Event)) :
    ∃ (j : Nat) (iidF : InputId), j < i ∧ tr[j]? = some (⟨.freeze iidF, .Ok fid⟩ : MultiProcess.Event) ∧
      ∀ (j' : Nat) (iidF' : InputId), tr[j']? = some (⟨.freeze iidF', .Ok fid⟩ : MultiProcess.Event) → j' = j ∧ iidF' = iidF := by
  obtain ⟨pref, ⟨σ, hexec⟩, htr⟩ := hrun
  have hi' : (pref.map eventOfM6)[i]? = some (⟨.thaw fid threads, iid'⟩ : MultiProcess.Event) := by
    rw [htr] at hi
    exact hi
  rw [List.getElem?_map] at hi'
  have hsome : ∃ ev : MultiProcess.CallEvent, pref[i]? = some ev ∧
      eventOfM6 ev = (⟨.thaw fid threads, iid'⟩ : MultiProcess.Event) := by
    cases h : pref[i]? with
    | none => rw [h] at hi'; cases hi'
    | some ev =>
      refine ⟨ev, rfl, ?_⟩
      rw [h, Option.map_some] at hi'
      exact Option.some.inj hi'
  obtain ⟨ev, hev, hevEv⟩ := hsome
  have hlen : i < pref.length := (List.getElem?_eq_some_iff.mp hev).1
  have hevget : ev = pref[i]'hlen := by
    have h1 := hev
    rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at h1
    exact h1.symm
  have hevEv' : eventOfM6 (pref[i]'hlen) = (⟨.thaw fid threads, iid'⟩ : MultiProcess.Event) := by
    rw [← hevget]; exact hevEv
  have hcall : (pref[i]'hlen).call = .thaw fid threads := congrArg MultiProcess.Event.call hevEv'
  obtain ⟨heqpre, _owner, _prior, _inner, _later, args, out, _hlog, _hlenk, hframe, _hren⟩ :=
    hexec.2.2 i hlen
  obtain ⟨hargs, _hleave⟩ := hframe
  obtain ⟨fr, hargs2⟩ := m6ArgsAt_thaw hargs hcall
  have hst : (MultiProcess.endState (pref.take i)).frozens fid = some fr := by
    rw [heqpre] at hargs2
    exact hostObs_apply_frozens hargs2
  have hinvI : FrozenInv pref i := frozenInv_of_exec hexec i (Nat.le_of_lt hlen)
  obtain ⟨j, hj, hok⟩ := hinvI.alloc fid fr hst
  obtain ⟨iidF, hiF⟩ := (okFreezeAt_transcript htr j fid).mp hok
  have hinvL : FrozenInv pref pref.length := frozenInv_of_exec hexec pref.length (Nat.le_refl _)
  refine ⟨j, iidF, hj, hiF, ?_⟩
  intro j' iidF' hj'
  have hokj : OkFreezeAt pref j fid := okFreezeAt_of_transcript htr hiF
  have hokj' : OkFreezeAt pref j' fid := okFreezeAt_of_transcript htr hj'
  have hjlen : j < pref.length := by omega
  have hj'len : j' < pref.length := by
    have h1 : j' < tr.length := (List.getElem?_eq_some_iff.mp hj').1
    rwa [htr, List.length_map] at h1
  have hjeq : j' = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hA := hinvL.ident j' hj'len fid hokj'
      have hB := hinvL.ident j hjlen fid hokj
      have hC := hinvL.incr j' hj'len fid hokj'
      have hD := hinvL.mono (j' + 1) j (by omega) (Nat.le_of_lt hjlen)
      rw [← hA] at hC
      rw [← hB] at hD
      have hcon : fid + 1 ≤ fid := by rw [← hC]; exact hD
      exact Nat.lt_irrefl fid (Nat.lt_of_succ_le hcon)
    · have hA := hinvL.ident j' hj'len fid hokj'
      have hB := hinvL.ident j hjlen fid hokj
      have hC := hinvL.incr j hjlen fid hokj
      have hD := hinvL.mono (j + 1) j' (by omega) (Nat.le_of_lt hj'len)
      rw [← hB] at hC
      rw [← hA] at hD
      have hcon : fid + 1 ≤ fid := by rw [← hC]; exact hD
      exact Nat.lt_irrefl fid (Nat.lt_of_succ_le hcon)
  refine ⟨hjeq, ?_⟩
  have h1 : (⟨.freeze iidF', .Ok fid⟩ : MultiProcess.Event) = ⟨.freeze iidF, .Ok fid⟩ := by
    have h2 := hj'
    rw [hjeq] at h2
    exact Option.some.inj (h2.symm.trans hiF)
  have h3 : MultiProcess.Call.freeze iidF' = MultiProcess.Call.freeze iidF := congrArg MultiProcess.Event.call h1
  simpa using h3

/-! ### 2. Proof-side lemmas for open checkpoints, rollbacks, and `settledDeclsState` -/

theorem hasBlake3CollisionM6_iff_not_noHashCollision (F : List MultiProcess.Transcript) :
    MultiProcess.HasBlake3Collision F ↔ ¬ Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F) := by
  unfold MultiProcess.HasBlake3Collision Model.NoHashCollision
  constructor
  · rintro ⟨s₁, h₁, s₂, h₂, hne, hEq⟩ hnc
    exact hne (hnc s₁ h₁ s₂ h₂ hEq)
  · intro h
    push Not at h
    obtain ⟨s₁, h₁, s₂, h₂, hEq, hne⟩ := h
    exact ⟨s₁, h₁, s₂, h₂, hne, hEq⟩

theorem freezeSite_lt {tr : MultiProcess.Transcript} {i : Nat} {fid : MultiProcess.FrozenId} {j : Nat} {iidF : InputId}
    (h : MultiProcess.freezeSite tr i fid = some (j, iidF)) : j < i := by
  unfold MultiProcess.freezeSite at h
  obtain ⟨j', hj', hval⟩ := List.exists_of_findSome?_eq_some h
  have hjlt : j' < i := List.mem_range.mp hj'
  cases hget : tr[j']? with
  | none => simp [hget] at hval
  | some ev =>
    rcases ev with ⟨c, r⟩
    cases c <;> simp [hget] at hval
    case freeze iid0 =>
      cases r <;> simp at hval
      case Ok f =>
        obtain ⟨_, rfl, _⟩ := hval
        exact hjlt

private theorem cpStackAt_succ (tr : MultiProcess.Transcript) (i : Nat) (iid : InputId) :
    MultiProcess.cpStackAt tr (i + 1) iid =
      match tr[i]? with
      | none => MultiProcess.cpStackAt tr i iid
      | some ev => MultiProcess.cpStep iid ev (MultiProcess.cpStackAt tr i iid) := by
  unfold MultiProcess.cpStackAt
  cases hget : tr[i]? with
  | none =>
    have hle : tr.length ≤ i := by
      by_contra hlt
      have h' : tr[i]? = some tr[i] := List.getElem?_eq_getElem (Nat.lt_of_not_le hlt)
      rw [hget] at h'; cases h'
    rw [List.take_of_length_le (by omega), List.take_of_length_le hle]
  | some ev =>
    rw [List.take_add_one, hget, Option.toList_some, List.foldl_append]
    rfl

private theorem stepOwn_saved_map (m : HandleInterp) (iid : InputId) (ev : MultiProcess.Event) (st : MultiProcess.SettledState)
    (hinp : ev.input? = some iid)
    (hother : (∀ fid th r, ev ≠ ⟨.thaw fid th, r⟩) ∧
      (∀ bs secs tc th j, ev ≠ ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩) ∧
      (∀ bs secs tc th j, ev ≠ ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩)) :
    (MultiProcess.stepOwn m ev st).saved.map Prod.fst = MultiProcess.cpStep iid ev (st.saved.map Prod.fst) := by
  unfold MultiProcess.cpStep
  rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
  rcases st with ⟨decls, saved⟩
  rcases ev with ⟨c, ret⟩
  match c, ret with
  | .session (.declare _ raw), .Ok () =>
    dsimp only [MultiProcess.stepOwn]
    cases m.readDecl raw with
    | none => rfl
    | some d =>
      dsimp only
      split <;> rfl
  | .session (.flush _), .Ok ()
  | .session (.whnfUnder ..), .Ok _ | .session (.inferUnder ..), .Ok _ | .session (.defEqUnder ..), .Ok _
  | .writeBootstrap .., .Ok _ =>
    rfl
  | .session (.checkpoint _), .Ok tid =>
    rfl
  | .session (.commitCheckpoint _ tid), .Ok () =>
    dsimp only [MultiProcess.stepOwn]
    cases saved with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨oc, snap⟩
      cases oc with
      | session t =>
        simp only [List.map_cons]
        by_cases ht : t = tid <;> simp [ht, MultiProcess.SettledState.settle]
      | modOuter _ | modInner _ => rfl
  | .session (.rollbackCheckpoint _ tid), .Ok () =>
    dsimp only [MultiProcess.stepOwn]
    cases saved with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨oc, snap⟩
      cases oc with
      | session t =>
        simp only [List.map_cons]
        by_cases ht : t = tid <;> simp [ht]
      | modOuter _ | modInner _ => rfl
  | .beginModuleArtifact _ _, .Ok cp =>
    rfl
  | .commitModuleArtifact _ cp _ _, .Ok _ =>
    dsimp only [MultiProcess.stepOwn]
    cases saved with
    | nil => rfl
    | cons p₁ r₁ =>
      rcases p₁ with ⟨o₁, _⟩
      cases r₁ with
      | nil => cases o₁ <;> rfl
      | cons p₂ rest =>
        rcases p₂ with ⟨o₂, _⟩
        cases o₁ <;> cases o₂ <;> simp only [List.map_cons]
        case modInner.modOuter a b =>
          by_cases h : a = cp ∧ b = cp <;> simp [h, MultiProcess.SettledState.settle]
  | .commitModuleArtifact _ cp _ _, .Err _ | .rollbackModuleArtifact _ cp, .Ok () =>
    dsimp only [MultiProcess.stepOwn]
    cases saved with
    | nil => rfl
    | cons p₁ r₁ =>
      rcases p₁ with ⟨o₁, _⟩
      cases r₁ with
      | nil => cases o₁ <;> rfl
      | cons p₂ rest =>
        rcases p₂ with ⟨o₂, _⟩
        cases o₁ <;> cases o₂ <;> simp only [List.map_cons]
        case modInner.modOuter a b =>
          by_cases h : a = cp ∧ b = cp <;> simp [h]
  | .thaw fid th, r => exact absurd rfl (hother.1 fid th r)
  | .loadBootstrapMapped bs secs tc th, .Ok j => exact absurd rfl (hother.2.1 bs secs tc th j)
  | .loadBootstrapMappedRoot bs secs tc th, .Ok j => exact absurd rfl (hother.2.2 bs secs tc th j)
  | .session (.newInput _), _ | .session (.mkStrName ..), _ | .session (.mkNumName ..), _
  | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), .Err _
  | .session (.flush _), .Err _ | .session (.checkpoint _), .Err _
  | .session (.commitCheckpoint ..), .Err _ | .session (.rollbackCheckpoint ..), .Err _
  | .session (.whnfUnder ..), .Err _ | .session (.inferUnder ..), .Err _ | .session (.defEqUnder ..), .Err _
  | .session (.inspect ..), _ | .session (.viewOp ..), _
  | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _
  | .newRoot _, _ | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _
  | .beginModuleArtifact .., .Err _ | .rollbackModuleArtifact .., .Err _
  | .importModuleArtifact .., _ | .writeBootstrap .., .Err _
  | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _
  | .freeze _, _ | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ => rfl

/-- The saved checkpoints of `acceptedDagState` agree with `cpStackAt` on every transcript. -/
theorem acceptedDagState_saved (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming)
    (k i : Nat) (iid : InputId) (tr : MultiProcess.Transcript) (h : F[k]? = some tr) :
    (MultiProcess.settledDeclsState F W ms importRen k i iid).saved.map (·.1) = MultiProcess.cpStackAt tr i iid := by
  induction i with
  | zero =>
    rw [MultiProcess.settledDeclsState]; rfl
  | succ i ih =>
    rw [cpStackAt_succ]
    conv_lhs => rw [MultiProcess.settledDeclsState]
    have hbind : (F[k]?).bind (·[i]?) = tr[i]? := by rw [h]; rfl
    rw [hbind]
    cases hget : tr[i]? with
    | none => exact ih
    | some ev =>
      dsimp only
      by_cases hinp : ev.input? ≠ some iid
      · rw [ite_eq_left_iff.mpr (fun h => absurd hinp h)]
        unfold MultiProcess.cpStep; rw [ite_eq_left_iff.mpr (fun h => absurd hinp h)]
        exact ih
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hinp)]
        push Not at hinp
        rcases ev with ⟨c, ret⟩
        match c, ret with
        | .thaw fid th, r =>
          dsimp only
          unfold MultiProcess.cpStep; rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
          dsimp only
          split <;> rfl
        | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
          dsimp only
          unfold MultiProcess.cpStep; rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
          dsimp only
          split
          · split <;> rfl
          · rfl
        | .importModuleArtifact .., .Ok _ =>
          dsimp only
          unfold MultiProcess.cpStep; rw [ite_eq_right_iff.mpr (fun h => absurd hinp h)]
          dsimp only
          split
          · split <;> exact ih
          · exact ih
        | .session (.newInput _), _ | .session (.mkStrName ..), _ | .session (.mkNumName ..), _
        | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
        | .session (.flush _), _ | .session (.checkpoint _), _ | .session (.commitCheckpoint ..), _
        | .session (.rollbackCheckpoint ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
        | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
        | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _
        | .newRoot _, _ | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _
        | .beginModuleArtifact .., _ | .commitModuleArtifact .., _
        | .rollbackModuleArtifact .., _ | .importModuleArtifact .., .Err _
        | .writeBootstrap .., _ | .loadBootstrapMapped .., .Err _
        | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _
        | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
          dsimp only
          rw [stepOwn_saved_map _ _ _ _ hinp ⟨(fun _ _ _ h => by cases h),
            (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩, ih]

/-- Whether `ev` allocates a fresh input handle (`newInput`, `newRoot`, `thaw`, or an `Ok`
bootstrap load). -/
def IsAllocEventM6 (ev : MultiProcess.Event) : Prop :=
  match ev.call, ev.ret with
  | .session (.newInput _), _ => True
  | .newRoot _, _ => True
  | .thaw _ _, _ => True
  | .loadBootstrapMapped .., .Ok _ => True
  | .loadBootstrapMappedRoot .., .Ok _ => True
  | _, _ => False

/-! ### 3. Lockstep (`AcceptedSyncM6`, `ModelEventSimM6`), site-linked `CertReg`, and `HostSimM6` -/

/-- Lockstep invariant between `k : Model.KM` and `st : AcceptedStateM6` (M6 analogue of
`TraceSim.AcceptedSync`, matching `acceptedDag` to `Model.checkedPrefix k.toK.entries`). -/
structure AcceptedSyncM6 (k : Model.KM) (st : MultiProcess.SettledState) : Prop where
  declsEq : st.decls.map Prod.fst = k.toK.entries.map (·.decl)
  settledPrefix : ∀ (j : Nat) (p : Model.Decl × Bool), st.decls[j]? = some p →
    (p.2 = true ↔ j < settledCount st.decls)
  settledLeChecked : settledCount st.decls ≤ (Model.checkedPrefix k.toK.entries).length
  savedLen : st.saved.length = k.marks.length
  savedAt : ∀ (r : Nat) (hr : r < k.marks.length),
    let mk := k.marks[r]'hr
    let sv := st.saved[r]'(savedLen ▸ hr)
    (match mk.kind, sv.1 with
      | .session, .session _ => True
      | .modOuter, .modOuter _ => True
      | .modInner, .modInner _ => True
      | _, _ => False) ∧
    sv.2.map Prod.fst = (k.toK.entries.take mk.len).map (·.decl) ∧
    (∀ p ∈ sv.2, p.2 = true) ∧
    mk.len ≤ (Model.checkedPrefix k.toK.entries).length

section

open Model

private theorem allPresent_of_identical_lookup {observed installed : List Entry} {d : Decl}
    (found : ∀ n r, Model.findRow observed n = some r →
      (∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T) →
      n ∈ installed.flatMap (fun e => Decl.primaryNames e.decl))
    (hid : Identical observed d) :
    (Decl.primaryNames d).all (· ∈ installed.flatMap (fun e => Decl.primaryNames e.decl)) = true := by
  rw [List.all_eq_true]
  intro n hn
  apply decide_eq_true
  unfold Decl.primaryNames at hn
  cases d with
  | mutualDefs defs sf =>
    obtain ⟨-, -, hall⟩ := hid
    simp only [Decl.sigs, List.map_map, List.mem_map] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    obtain ⟨r, hf, hsi⟩ := hall m hm
    obtain ⟨-, hk, -⟩ := hsi
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | «inductive» np types =>
    obtain ⟨-, -, hall⟩ := hid
    simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap, List.map_cons, List.mem_cons,
      List.map_map] at hn
    obtain ⟨t, ht, hn⟩ := hn
    obtain ⟨r, hf, -, -, -, ⟨rec, refl, nst, res, idx, hk⟩, hctors⟩ := hall t ht
    rcases hn with rfl | hn
    · exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      obtain ⟨rc, hfc, -, -, -, hkc⟩ := hctors c hc
      exact found _ rc hfc fun _ _ _ _ _ _ _ h => by rw [hkc] at h; cases h
  | «axiom» sig u =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | definition sig v hs sf =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | «theorem» sig v =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | «opaque» sig v u =>
    obtain ⟨n', r, hn', hf, -, hk, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h
  | quotient sig qk =>
    obtain ⟨n', r, hn', hf, -, ⟨fam, eqName, hk⟩, -⟩ := hid
    simp only [Decl.sigs, List.map_cons, List.map_nil, List.mem_singleton] at hn
    simp only [Model.declName, Option.some.injEq] at hn'
    subst hn hn'
    exact found _ r hf fun _ _ _ _ _ _ _ h => by rw [hk] at h; cases h

private theorem mask_targets_partial {k : KM} (inv : KM.Inv k) {r : Row}
    (mem : r ∈ allRows k.toK.entries) {m : MaskedDef} (inMasks : m ∈ k.masked)
    (same : m.actualName = r.name) : r.partialFlag = true := by
  have v := inv.viewOK
  cases hv : k.view with
  | none =>
    rw [hv] at v
    change k.masked = [] at v
    rw [v] at inMasks
    cases inMasks
  | some view =>
    rw [hv] at v
    obtain ⟨_, _, _, _, masks⟩ := v
    obtain ⟨masked, found, _, isPartial, _⟩ := masks m inMasks
    rw [List.take_length] at found
    have foundMem : masked ∈ allRows k.toK.entries := List.mem_of_find?_eq_some found
    have named : masked.name = m.actualName := by simpa using List.find?_some found
    have equal := List.inj_on_of_nodup_map (KM.allRows_names_nodup inv) foundMem mem (named.trans same)
    exact equal ▸ isPartial

private theorem allPresent_of_effectiveIdentical {k : KM} (inv : KM.Inv k) {d : Decl}
    (identical : Identical k.effectiveEntries d) :
    (Decl.primaryNames d).all
      (· ∈ k.toK.entries.flatMap (fun e => Decl.primaryNames e.decl)) = true := by
  apply allPresent_of_identical_lookup _ identical
  intro n actual found nonRec
  have actualMem : actual ∈ allRows k.effectiveEntries := List.mem_of_find?_eq_some found
  rw [KM.allRows_effectiveEntries] at actualMem
  obtain ⟨r, mem, rfl⟩ := List.mem_map.mp actualMem
  have nameEq : (maskRow k.masked r).name = n := by simpa using List.find?_some found
  have rName : r.name = n := by
    unfold maskRow at nameEq
    split at nameEq <;> exact nameEq
  obtain ⟨e, he, inRows⟩ := List.mem_flatMap.mp mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have layout := inv.base.rows j _ (List.getElem?_eq_getElem hj)
  have oldNonRec : ∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T := by
    intro p i m mi rules kk T kRec
    unfold maskRow at nonRec
    split at nonRec
    · rename_i selected
      obtain ⟨m, hm, equal⟩ := List.any_eq_true.mp selected
      have pf := mask_targets_partial inv mem hm (beq_iff_eq.mp equal)
      exact Bool.noConfusion (pf.symm.trans (inv.base.recursor_not_partial mem
        ⟨_, _, _, _, _, _, _, kRec⟩))
    · exact nonRec p i m mi rules kk T kRec
  exact List.mem_flatMap.mpr ⟨_, he, rName ▸ rowsOf_nonRec_primary layout inRows oldNonRec⟩

private theorem settledCount_append_false (l : List (Decl × Bool)) (d : Decl) :
    settledCount (l ++ [(d, false)]) = settledCount l := by
  induction l with
  | nil => simp [settledCount]
  | cons h t ih => cases hsettled : h.2 <;> simp_all [settledCount]

private theorem AcceptedSyncM6.appendPending {k : KM} {st : MultiProcess.SettledState}
    (hs : AcceptedSyncM6 k st) (e : MEntry) :
    AcceptedSyncM6 { k with entries := k.entries ++ [e] }
      { st with decls := st.decls ++ [(e.decl, false)] } := by
  have count : settledCount (st.decls ++ [(e.decl, false)]) = settledCount st.decls :=
    settledCount_append_false st.decls e.decl
  have lengthBound := settledCount_le_length st.decls
  have checked :
      (checkedPrefix k.toK.entries).length ≤ (checkedPrefix (k.toK.entries ++ [e.toEntry])).length := by
    rw [checkedPrefix_append_length]
    split
    · exact Nat.le_succ_of_le (checkedPrefix_length_le _)
    · exact le_rfl
  have entries : ({ k with entries := k.entries ++ [e] } : KM).toK.entries =
      k.toK.entries ++ [e.toEntry] := by simp [KM.toK]
  refine ⟨?_, ?_, ?_, hs.savedLen, ?_⟩
  · simp only [entries, List.map_append, List.map_cons, List.map_nil, hs.declsEq]
  · intro j p atPair
    rw [count]
    rcases Model.getElem?_append_singleton atPair with ⟨_, previous⟩ | ⟨rfl, rfl⟩
    · exact hs.settledPrefix j p previous
    · simp only [Bool.false_eq_true, false_iff]
      omega
  · simpa only [entries, count] using hs.settledLeChecked.trans checked
  · intro r hr
    obtain ⟨tag, decls, settled, beforeCut⟩ := hs.savedAt r hr
    have lengthCut := beforeCut.trans (checkedPrefix_length_le k.toK.entries)
    refine ⟨tag, ?_, settled, ?_⟩
    · rw [entries, List.take_append_of_le_length lengthCut]
      exact decls
    · rw [entries]
      exact beforeCut.trans checked

end

/-- Per-event simulation agreement for `EventM6` at site `⟨runIdx, i⟩` on input `iid`
(extending `TraceSim.ModelEventSim` to M6 module, bootstrap, and freeze/thaw events, keeping
existing rows and sticky failure across every non-rollback, non-allocating step). -/
def ModelEventSimM6 (tr : MultiProcess.Transcript) (ms : Nat → Nat → InputId → HandleInterp)
    (runIdx i : Nat) (iid : InputId) (ev : MultiProcess.Event)
    (k k' : Model.KM) : Prop :=
  if ev.input? ≠ some iid then
    k' = k
  else match ev.call, ev.ret with
  | .session (.declare _ raw), .Ok () =>
      ∃ d, (ms runIdx i iid).readDecl raw = some d ∧
        Model.KM.Step MultiProcess.blake3 k (.session (.declare d)) .ok k'
  | .session (.declare _ _), .Err _ =>
      k' = k ∨ k' = { k with failed := true }
  | .session (.inspect _ (.getDecl rawName)), .Ok rawRow =>
      k' = k ∧
      ∃ nm row,
        (ms runIdx (i + 1) iid).name rawName = some nm ∧
        (ms runIdx (i + 1) iid).readRow rawRow = some row ∧
        row.name = nm ∧
        (∀ r ∈ k.effectiveRows, r.name = nm → row = eraseQuotMetaRow r) ∧
        (k.failed = false → ∃ r ∈ k.effectiveRows, r.name = nm)
  | .session c, r =>
      ∃ tids tids',
        ModelEventSim (ms runIdx) iid i ⟨c, r⟩ k.toK k'.toK tids tids'
  | .newRoot _, _ =>
      k' = Model.KM.init true
  | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
      True
  | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _ =>
      k'.toK.entries = k.toK.entries ∧ (k.failed = true → k'.failed = true)
  | .beginModuleArtifact .., .Ok _ =>
      k.failed = false ∧ k'.failed = false ∧ k'.toK.entries = k.flushed.toK.entries
  | .beginModuleArtifact .., .Err _ =>
      (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
      (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .commitModuleArtifact .., .Ok (bytes, hash) =>
      hash = MultiProcess.blake3 bytes ∧ k.failed = false ∧ k'.failed = false ∧
      k'.toK.entries = k.flushed.toK.entries
  | .commitModuleArtifact _ cp _ _, .Err _ =>
      if MultiProcess.OwnsModule tr i iid cp then True
      else
        (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
        (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .rollbackModuleArtifact .., .Ok () =>
      True
  | .rollbackModuleArtifact .., .Err _ =>
      k'.toK.entries = k.toK.entries ∧ (k.failed = true → k'.failed = true)
  | .importModuleArtifact .., .Ok _ =>
      k.failed = false ∧ k'.failed = false ∧
      ∃ new, k'.toK.entries = k.flushed.toK.entries ++ new
  | .importModuleArtifact .., .Err _ =>
      (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
      (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .writeBootstrap .., .Ok _ =>
      k.failed = false ∧ k'.failed = false ∧ k'.toK.entries = k.flushed.toK.entries
  | .writeBootstrap .., .Err _ =>
      k' = k
  | .freeze _, .Ok _ =>
      k' = k
  | .freeze _, .Err _ =>
      (k'.toK.entries = k.toK.entries ∨ k'.toK.entries = k.flushed.toK.entries) ∧
      (k.failed = true → k'.failed = true ∧ k'.toK.entries = k.toK.entries)
  | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _
  | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
      k' = k

/-- The accepted-declaration fold tracks both successful installs and effective-row redeclarations. -/
theorem acceptedSyncM6_declare_ok {tr : MultiProcess.Transcript} {ms : Nat → Nat → InputId → HandleInterp}
    {runIdx i : Nat} {iid : InputId}
    {raw : declaration.Declaration} {k k' : Model.KM} {st : MultiProcess.SettledState}
    (inv : Model.KM.Inv k) (sync : AcceptedSyncM6 k st)
    (event : ModelEventSimM6 tr ms runIdx i iid ⟨.session (.declare iid raw), .Ok ()⟩ k k') :
    AcceptedSyncM6 k' (MultiProcess.stepOwn (ms runIdx i iid) ⟨.session (.declare iid raw), .Ok ()⟩ st) := by
  simp only [ModelEventSimM6, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
    ne_eq, not_true_eq_false, ↓reduceIte] at event
  obtain ⟨d, decoded, stepped⟩ := event
  have names : (st.decls.flatMap fun p => Decl.primaryNames p.1) =
      k.toK.entries.flatMap (fun e => Decl.primaryNames e.decl) := by
    simpa [List.flatMap_map] using congrArg (List.flatMap Decl.primaryNames) sync.declsEq
  cases stepped with
  | declareIdentical _ identical =>
    have present := allPresent_of_effectiveIdentical inv identical
    simpa only [MultiProcess.stepOwn, decoded, names, present, ↓reduceIte] using sync
  | declareNow _ _ rows _ _ _ =>
    have absent := not_allPresent_of_rowsOf (inv_entries inv.base) rows
    simpa only [MultiProcess.stepOwn, decoded, names, absent, Bool.false_eq_true, ↓reduceIte] using sync.appendPending _
  | declareDeferred _ _ rows _ =>
    have absent := not_allPresent_of_rowsOf (inv_entries inv.base) rows
    simpa only [MultiProcess.stepOwn, decoded, names, absent, Bool.false_eq_true, ↓reduceIte] using sync.appendPending _

/-- Certified artifact section emitted by producer site `t`'s `kW` and `acceptedDagState` `stW`. -/
structure CertSection (emitted : List (List UInt8)) (kW : Model.KM) (stW : MultiProcess.SettledState)
    (cpW : MultiProcess.ModuleTokenId) (bytes : List UInt8) (h : Model.Digest) : Prop where
  mem : bytes ∈ emitted
  hashEq : MultiProcess.blake3 bytes = h
  flushOK : kW.toK.FlushOK
  invW : Model.KM.Inv kW
  notRootW : kW.isRoot = false
  quotW : QuotEqNameM6 kW
  certW : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) kW
  witness : ∃ (MW : Model.ModuleArg) (σ : Model.ASection),
    (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) ∧
    Model.SectionOf kW.flushed MW σ ∧
    Model.Encodes σ bytes ∧
    (kW.flushed.entries.filter (·.owner == some MW.index)).map (·.decl) = MultiProcess.moduleDecls stW cpW

/-- Certified quiescent bootstrap snapshot emitted by producer site `t`'s `(kW, mW, stW)`. -/
structure CertSnapshot (emitted : List (List UInt8)) (kW : Model.KM) (mW : HandleInterp)
    (stW : MultiProcess.SettledState)
    (bytes : List UInt8) (secs : List (U32 × Model.Digest)) (tc : Model.Digest) : Prop where
  quiescent : kW.Quiescent
  noUnowned : Model.NoUnowned kW
  secsMatch : Model.SectionsMatch kW (secs.map fun p => (UInt32.ofNat p.1.val, p.2)) tc
  invW : Model.KM.Inv kW
  quotW : QuotEqNameM6 kW
  certW : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) kW
  syncW : AcceptedSyncM6 kW stW
  witness : ∃ (sW : parse.Input) (gW : RepGhost) (ctrW : Nat),
    RepM sW kW gW ctrW ∧
    meaningOfInput sW = mW ∧
    WriteBootstrapBytes sW secs tc bytes

/-- Certified frozen state created by an earlier `freeze` site `(kF, mF)` in the same run. -/
structure CertFrozen (emitted : List (List UInt8)) (kF : Model.FrozenK) (mF : HandleInterp)
    (fr : snapshot.thaw.Frozen) : Prop where
  quiescent : kF.Quiescent
  invF : Model.KM.Inv kF
  quotF : QuotEqNameM6 kF
  certF : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) kF
  witness : ∃ (sF : parse.Input) (gF : RepGhost) (ctrF : Nat),
    RepM sF kF gF ctrF ∧ meaningOfInput sF = mF ∧ RepFrozen fr kF sF

/-- Site-linked product registry certified at every site `t` strictly below `cur` in `W.lt`,
binding each producer's `CertSection` / `CertSnapshot` directly to `kAt`, `ms`, and
`acceptedDagState` at `t`. -/
structure CertReg (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming)
    (kAt : Nat → Nat → InputId → Model.KM) (cur : Model.EventPos) : Prop where
  sections : ∀ (t : Model.EventPos) (trJ : MultiProcess.Transcript) (iidJ : InputId) (cpJ : MultiProcess.ModuleTokenId)
      (argJ : MultiProcess.AbiModuleArg) (provJ : Model.Provenance) (bytes : List UInt8) (h : Model.Digest),
      W.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ : MultiProcess.Event) →
      CertSection (MultiProcess.emittedSections F) (kAt t.run t.step iidJ)
        (MultiProcess.settledDeclsState F W ms importRen t.run t.step iidJ) cpJ bytes h
  snapshots : ∀ (t : Model.EventPos) (trJ : MultiProcess.Transcript) (iidJ : InputId) (pathJ : String)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (bytes : List UInt8),
      W.lt t cur → F[t.run]? = some trJ →
      trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ : MultiProcess.Event) →
      MultiProcess.UsedSnapshotWrite W t.run t.step →
      CertSnapshot (MultiProcess.emittedSections F) (kAt t.run t.step iidJ) (ms t.run t.step iidJ)
        (MultiProcess.settledDeclsState F W ms importRen t.run t.step iidJ) bytes secs tc

/-- Checkpoint owners currently held by live session or module tokens in a `SimpleStateM6`. -/
def heldOwnersSimple (st : Layered.Host.SimpleStateM6) (o : U64) : Prop :=
  (∃ tid cp, st.tokens tid = some cp ∧ cp.owner = o) ∨
  (∃ m mcp, st.modTokens m = some mcp ∧
    (mcp.publication.owner = o ∨ mcp.module.owner = o))

/-- Cross-input M6 checkpoint and module-token ownership invariant tying `SimpleStateM6`'s
`tokens`, `modTokens`, `nextTokenEvent`, `nextModToken`, and the process's actual `draws`
to each live input's `RepGhost.marks`, `ctr`, and `cpStack`. -/
structure HostTokensM6OK (st : Layered.Host.SimpleStateM6) (draws : Draws)
    (g : InputId → RepGhost) (cpStack : InputId → List MultiProcess.OpenCheckpoint) (ctr : InputId → Nat) : Prop where
  tokenOwnerInj : ∀ t₁ t₂ c₁ c₂, st.tokens t₁ = some c₁ → st.tokens t₂ = some c₂ →
    c₁.owner = c₂.owner → t₁ = t₂
  modOwnerInj : ∀ m₁ m₂ c₁ c₂, st.modTokens m₁ = some c₁ → st.modTokens m₂ = some c₂ →
    (c₁.publication.owner = c₂.publication.owner ∨ c₁.module.owner = c₂.module.owner ∨
     c₁.publication.owner = c₂.module.owner) → m₁ = m₂
  modDistinct : ∀ m c, st.modTokens m = some c → c.publication.owner ≠ c.module.owner
  disjointOwners : ∀ t c m mc, st.tokens t = some c → st.modTokens m = some mc →
    c.owner ≠ mc.publication.owner ∧ c.owner ≠ mc.module.owner
  heldDrawn : ∀ o, heldOwnersSimple st o → ∃ iid, (iid, o) ∈ draws
  markDrawn : ∀ iid inp m, st.inputs iid = some inp → m ∈ (g iid).marks →
    ∃ iid', (iid', m.cp.owner) ∈ draws
  ctrDrawn : ∀ iid, ctr iid = 0 ∨ ∃ v, (iid, v) ∈ draws ∧ ctr iid ≤ v.val
  tokensLt : ∀ tid cp, st.tokens tid = some cp → ∃ oid, oid < st.nextTokenEvent ∧ tid = (oid, 0)
  modTokensLt : ∀ m mcp, st.modTokens m = some mcp → m < st.nextModToken
  inputMarks : ∀ iid inp, st.inputs iid = some inp →
    (cpStack iid).length = (g iid).marks.length ∧
    (∀ (pos : Nat) tid m, (cpStack iid)[pos]? = some (.session tid) → (g iid).marks[pos]? = some m →
      m.tokenId = tid ∧ ∀ cp, st.tokens tid = some cp → cp = m.cp) ∧
    (∀ (pos : Nat) cp mIn mOut,
      (cpStack iid)[pos]? = some (.modInner cp) →
      (cpStack iid)[pos + 1]? = some (.modOuter cp) →
      (g iid).marks[pos]? = some mIn →
      (g iid).marks[pos + 1]? = some mOut →
      ∀ mcp, st.modTokens cp = some mcp → mcp.module = mIn.cp ∧ mcp.publication = mOut.cp)
  openMarkSessionDisjoint : ∀ iid inp (pos : Nat) m tid cp,
    st.inputs iid = some inp → (g iid).marks[pos]? = some m →
    (cpStack iid)[pos]? ≠ some (.session tid) → st.tokens tid = some cp →
    cp.owner ≠ m.cp.owner
  openMarkModDisjoint : ∀ iid inp (pos : Nat) m mId mcp,
    st.inputs iid = some inp → (g iid).marks[pos]? = some m →
    st.modTokens mId = some mcp →
    ((cpStack iid)[pos]? ≠ some (.modInner mId) → mcp.module.owner ≠ m.cp.owner) ∧
    ((cpStack iid)[pos]? ≠ some (.modOuter mId) → mcp.publication.owner ≠ m.cp.owner)

/-- Every installed artifact predates any open outer module mark (module imports require `k.view = none`,
so no artifact can be installed while a `.modOuter` mark is live). -/
def ModOuterBoundsArtifacts (k : Model.KM) : Prop :=
  ∀ m ∈ k.marks, m.kind = .modOuter → ∀ p ∈ k.artifacts, p.2.1 ≤ m.len

/-- Every checkpoint or module token recorded on `cpStack` lies strictly below the host's
monotonic allocator counters `nextTokenEvent` / `nextModToken`, even after caller drops. -/
def CpStackTokensLt (st : Layered.Host.SimpleStateM6) (cpStack : InputId → List MultiProcess.OpenCheckpoint) : Prop :=
  ∀ iid oc, oc ∈ cpStack iid →
    match oc with
    | .session tid => ∃ oid, oid < st.nextTokenEvent ∧ tid = (oid, 0)
    | .modOuter m | .modInner m => m < st.nextModToken

/-- Process-wide M6 simple-host simulation invariant (`RepM` / `RepMFailed` + `KM.Inv` + `QuotEqNameM6` +
`ArtifactsCertified` + `ModOuterBoundsArtifacts` + `HostTokensM6OK` + site-linked certified `frozens`). -/
structure HostSimM6 (emitted : List (List UInt8)) (st : Layered.Host.SimpleStateM6) (draws : Draws)
    (k : InputId → Model.KM) (g : InputId → RepGhost)
    (cpStack : InputId → List MultiProcess.OpenCheckpoint) (ctr : InputId → Nat)
    (frozenModel : MultiProcess.FrozenId → Model.FrozenK) (frozenMeaning : MultiProcess.FrozenId → HandleInterp) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ k iid = Model.KM.init false ∧
    (g iid).marks = [] ∧ cpStack iid = [] ∧ ctr iid = 0
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepMFailed inp (k iid) (g iid) (ctr iid)
    else RepM inp (k iid) (g iid) (ctr iid)
  allModelInv : ∀ iid,
    Model.KM.Inv (k iid) ∧
    QuotEqNameM6 (k iid) ∧
    Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) (k iid)
  modOuterBound : ∀ iid, ModOuterBoundsArtifacts (k iid)
  frozenCert : ∀ fid fr, st.frozens fid = some fr →
    fid < st.nextFrozenId ∧ CertFrozen emitted (frozenModel fid) (frozenMeaning fid) fr
  tokens : HostTokensM6OK st draws g cpStack ctr

/-! ### 4. Single-site DAG simulation lemmas -/

/-- Certified module import step (`import_realizes` + `certified_import_entries` + `CertReg.sections`):
from an earlier commit at `src` (`W.lt src cur`), produces `φ : Model.Renaming` with the exact
renamed writer entries and preserves `KM.Inv`, `QuotEqNameM6`, `ArtifactsCertified`, `ArenasExtend`,
`g'.marks`, and `RepM`. -/
theorem dag_step_import {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {importRen : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {cur src : Model.EventPos} {trJ : MultiProcess.Transcript} {iidJ : InputId} {cpJ : MultiProcess.ModuleTokenId}
    {argJ : MultiProcess.AbiModuleArg} {provJ : Model.Provenance}
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {prov : parse.artifact.manifest.Provenance}
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    (hreg : CertReg F W ms importRen kAt cur)
    (hlt : W.lt src cur)
    (hFsrc : F[src.run]? = some trJ)
    (hevSrc : trJ[src.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ,
      .Ok (MultiProcess.bytesOfU8List rawBytes.val, MultiProcess.digestOfArray rawHash)⟩ : MultiProcess.Event))
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hcert : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k)
    (hmod : DenotesModuleArg s rawMod M)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s rawMod rawBytes rawHash) used rest (.Ok prov, s')) :
    ∃ (φ : Model.Renaming) (MW : Model.ModuleArg) (σ : Model.ASection)
      (k' : Model.KM) (g' : RepGhost),
      let kW := kAt src.run src.step iidJ
      let new := (kW.flushed.entries.filter (·.owner == some MW.index)).map
        (Model.MEntry.renameForImport φ M.index)
      k' = { k.flushed with
        entries := k.flushed.entries ++ new
        artifacts := (M.index, k.flushed.entries.length + new.length,
          ⟨M.name, MultiProcess.digestOfArray rawHash, M.toolchain, σ.provenance,
            M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
      new.map (·.decl) = (MultiProcess.moduleDecls (MultiProcess.settledDeclsState F W ms importRen src.run src.step iidJ) cpJ).map
        (·.rename φ) ∧
      Model.KM.Inv k' ∧
      QuotEqNameM6 k' ∧
      Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
      ArenasExtend s s' ∧
      g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
      RepM s' k' g' ctr := by
  have hcertS := hreg.sections src trJ iidJ cpJ argJ provJ
    (MultiProcess.bytesOfU8List rawBytes.val) (MultiProcess.digestOfArray rawHash) hlt hFsrc hevSrc
  obtain ⟨MW, σ, hclosW, hsecW, hencW, hdeclsW⟩ := hcertS.witness
  let kW := kAt src.run src.step iidJ
  have hsecHash : Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F) (MultiProcess.digestOfArray rawHash) = some σ := by
    rw [← hcertS.hashEq]
    exact Model.secOfHashFrom_of_encodes hnc hcertS.mem hencW
  have hinvWF : Model.KM.Inv kW.flushed := Model.KM.inv_flushed hcertS.invW hcertS.flushOK
  have hnotRootWF : kW.flushed.isRoot = false := by
    simpa only [Model.KM.flushed] using hcertS.notRootW
  have hquotWF : QuotEqNameM6 kW.flushed := by
    intro e he r hr qk fam eqName hq'
    simp only [Model.KM.flushed, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hcertS.quotW e₀ he₀ r hr qk fam eqName hq'
  have hcertWF : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) kW.flushed :=
    hcertS.certW.of_flushed
  have hcheckedWF : ∀ e ∈ kW.flushed.entries, e.owner = some MW.index → e.checked = true := by
    intro e he _
    simp only [Model.KM.flushed, List.mem_map] at he
    obtain ⟨e₀, _, rfl⟩ := he
    rfl
  have hclosWF : ∀ o, o ∈ Model.closureOfAt kW.flushed MW.index ↔ o ∈ Model.closureOf kW.flushed MW :=
    hclosW
  obtain ⟨_, hinact, hnoUn⟩ := import_ok_guards hq hrun
  have healthy : k.failed = false := hrep.notFailed.2
  have inactive : k.view = none := hrep.views.viewMatch.1.mp hinact
  have owned : Model.NoUnowned k := hrep.views.ownersMatch.1.mp hnoUn
  obtain ⟨ν, decoded, g', _, flushed, refs, realized, noncopy, growth, marks, publish⟩ :=
    import_realizes hrep hinv hmod hctr hq hencW hrun
  obtain ⟨φ, installed, identities, safe, hquot', hstep⟩ :=
    certified_import_entries hinv hinvWF hquot hquotWF hnotRootWF hcert hcertWF
      hcheckedWF hclosWF hsecW healthy inactive owned flushed hcertS.hashEq hencW
      refs realized noncopy
  let new := (kW.flushed.entries.filter (·.owner == some MW.index)).map
    (Model.MEntry.renameForImport φ M.index)
  let k' : Model.KM := { k.flushed with
    entries := k.flushed.entries ++ new
    artifacts := (M.index, k.flushed.entries.length + new.length,
      ⟨M.name, MultiProcess.digestOfArray rawHash, M.toolchain, σ.provenance,
        M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
  have hdecls : new.map (·.decl) =
      (MultiProcess.moduleDecls (MultiProcess.settledDeclsState F W ms importRen src.run src.step iidJ) cpJ).map (·.rename φ) := by
    rw [← hdeclsW]
    dsimp only [new]
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  refine ⟨φ, MW, σ, k', g', rfl, hdecls, Model.KM.inv_step hinv hstep, hquot',
    Model.ArtifactsCertified.of_importModule hinv inactive hcert refs installed hsecHash,
    growth, marks, publish new installed identities safe⟩

private theorem termCell_termsCellsEq {t₁ t₂ : term.Terms} (h : TermsCellsEq t₁ t₂) (i : Nat) :
    termCell t₁.scope i = termCell t₂.scope i := by
  obtain ⟨h12, h21, -, -⟩ := h
  cases h1 : termCell t₁.scope i with
  | none =>
    cases h2 : termCell t₂.scope i with
    | none => rfl
    | some x => rw [h21 i x h2] at h1; cases h1
  | some x => exact (h12 i x h1).symm

private theorem arenaCell_of_arenaVals_eq {α : Type} [ArenaRecord α]
    {a b : Kernel.verified_arena.Arena α}
    (ha : Leap.Refinement.Terms.ArenaWF a) (hb : Leap.Refinement.Terms.ArenaWF b)
    (h : Leap.Refinement.Terms.arenaVals a = Leap.Refinement.Terms.arenaVals b) (i : Nat) :
    arenaCell a i = arenaCell b i := by
  rw [Leap.Refinement.Terms.arenaCell_eq_vals ha i,
    Leap.Refinement.Terms.arenaCell_eq_vals hb i, h]

private theorem m6_nameKeysWF {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : RepM s k g ctr) : Leap.Refinement.Terms.ArenaWF s.env.name_keys :=
  h.packed.keys.keys.tables.2.1

private theorem m6_levelsWF {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : RepM s k g ctr) : Leap.Refinement.Terms.ArenaWF s.t.u.levels :=
  h.packed.terms.phys.levels.mem

private theorem nameKeyDenotes_congr {c₁ c₂ : Nat → Option env.NameKey}
    (h : ∀ i, c₁ i = c₂ i) {n : U32} {nm : Model.Name} :
    NameKeyDenotes c₁ n nm ↔ NameKeyDenotes c₂ n nm := by
  constructor
  · intro hd
    induction hd with
    | root hk => exact .root (by rw [← h _]; exact hk)
    | str hk hs _ ih => exact .str (by rw [← h _]; exact hk) hs ih
    | num hk _ ih => exact .num (by rw [← h _]; exact hk) ih
  · intro hd
    induction hd with
    | root hk => exact .root (by rw [h _]; exact hk)
    | str hk hs _ ih => exact .str (by rw [h _]; exact hk) hs ih
    | num hk _ ih => exact .num (by rw [h _]; exact hk) ih

private theorem denotesLevel_congr {s₁ s₂ : parse.Input}
    (hn : ∀ i, arenaCell s₁.env.name_keys i = arenaCell s₂.env.name_keys i)
    (hl : ∀ i, arenaCell s₁.t.u.levels i = arenaCell s₂.t.u.levels i)
    {l : U32} {u : Model.ULevel} :
    DenotesLevel s₁ l u ↔ DenotesLevel s₂ l u := by
  constructor
  · intro hd
    induction hd with
    | zero hk => exact .zero (by rw [← hl _]; exact hk)
    | param hk hnm => exact .param (by rw [← hl _]; exact hk) ((nameKeyDenotes_congr hn).mp hnm)
    | succ hk _ ih => exact .succ (by rw [← hl _]; exact hk) ih
    | max hk _ _ iha ihb => exact .max (by rw [← hl _]; exact hk) iha ihb
    | imax hk _ _ iha ihb => exact .imax (by rw [← hl _]; exact hk) iha ihb
  · intro hd
    induction hd with
    | zero hk => exact .zero (by rw [hl _]; exact hk)
    | param hk hnm => exact .param (by rw [hl _]; exact hk) ((nameKeyDenotes_congr hn).mpr hnm)
    | succ hk _ ih => exact .succ (by rw [hl _]; exact hk) ih
    | max hk _ _ iha ihb => exact .max (by rw [hl _]; exact hk) iha ihb
    | imax hk _ _ iha ihb => exact .imax (by rw [hl _]; exact hk) iha ihb

private theorem denotesTerm_congr {s₁ s₂ : parse.Input}
    (hn : ∀ i, arenaCell s₁.env.name_keys i = arenaCell s₂.env.name_keys i)
    (hl : ∀ i, arenaCell s₁.t.u.levels i = arenaCell s₂.t.u.levels i)
    (ht : ∀ i, termCell s₁.t.scope i = termCell s₂.t.scope i)
    {e : U32} {t : Model.Term} :
    DenotesTerm s₁ e t ↔ DenotesTerm s₂ e t := by
  constructor
  · intro hd
    induction hd with
    | bound hk => exact .bound (by rw [← ht _]; exact hk)
    | free hk => exact .free (by rw [← ht _]; exact hk)
    | sort hk hl' => exact .sort (by rw [← ht _]; exact hk) ((denotesLevel_congr hn hl).mp hl')
    | const hk hnm hls =>
      exact .const (by rw [← ht _]; exact hk) ((nameKeyDenotes_congr hn).mp hnm)
        (hls.imp fun _ _ x => (denotesLevel_congr hn hl).mp x)
    | app hk _ _ ihf iha => exact .app (by rw [← ht _]; exact hk) ihf iha
    | lam hk _ _ iht ihb => exact .lam (by rw [← ht _]; exact hk) iht ihb
    | pi hk _ _ iht ihb => exact .pi (by rw [← ht _]; exact hk) iht ihb
    | letE hk _ _ _ iht ihv ihb => exact .letE (by rw [← ht _]; exact hk) iht ihv ihb
    | proj hk hnm _ iha => exact .proj (by rw [← ht _]; exact hk) ((nameKeyDenotes_congr hn).mp hnm) iha
    | natLit hk => exact .natLit (by rw [← ht _]; exact hk)
    | strLit hk => exact .strLit (by rw [← ht _]; exact hk)
  · intro hd
    induction hd with
    | bound hk => exact .bound (by rw [ht _]; exact hk)
    | free hk => exact .free (by rw [ht _]; exact hk)
    | sort hk hl' => exact .sort (by rw [ht _]; exact hk) ((denotesLevel_congr hn hl).mpr hl')
    | const hk hnm hls =>
      exact .const (by rw [ht _]; exact hk) ((nameKeyDenotes_congr hn).mpr hnm)
        (hls.imp fun _ _ x => (denotesLevel_congr hn hl).mpr x)
    | app hk _ _ ihf iha => exact .app (by rw [ht _]; exact hk) ihf iha
    | lam hk _ _ iht ihb => exact .lam (by rw [ht _]; exact hk) iht ihb
    | pi hk _ _ iht ihb => exact .pi (by rw [ht _]; exact hk) iht ihb
    | letE hk _ _ _ iht ihv ihb => exact .letE (by rw [ht _]; exact hk) iht ihv ihb
    | proj hk hnm _ iha => exact .proj (by rw [ht _]; exact hk) ((nameKeyDenotes_congr hn).mpr hnm) iha
    | natLit hk => exact .natLit (by rw [ht _]; exact hk)
    | strLit hk => exact .strLit (by rw [ht _]; exact hk)

private theorem funext_option {α β : Type} {f g : α → Option β}
    (h : ∀ a b, f a = some b ↔ g a = some b) : f = g := by
  funext a
  cases hf : f a with
  | none =>
    cases hg : g a with
    | none => rfl
    | some b => exact absurd ((h a b).mpr hg) (by rw [hf]; exact fun h => nomatch h)
  | some b => exact ((h a b).mp hf).symm

private theorem meaningOfInput_cellsEq {s₁ s₂ : parse.Input}
    (ht : ∀ i, termCell s₁.t.scope i = termCell s₂.t.scope i)
    (hl : ∀ i, arenaCell s₁.t.u.levels i = arenaCell s₂.t.u.levels i)
    (hn : ∀ i, arenaCell s₁.env.name_keys i = arenaCell s₂.env.name_keys i) :
    meaningOfInput s₁ = meaningOfInput s₂ := by
  have hname : (meaningOfInput s₁).name = (meaningOfInput s₂).name :=
    funext_option fun n nm => by
      rw [meaningOfInput_name_iff, meaningOfInput_name_iff]; exact nameKeyDenotes_congr hn
  have hlev : (meaningOfInput s₁).level = (meaningOfInput s₂).level :=
    funext_option fun l u => by
      rw [meaningOfInput_level_iff, meaningOfInput_level_iff]; exact denotesLevel_congr hn hl
  have hterm : (meaningOfInput s₁).term = (meaningOfInput s₂).term :=
    funext_option fun e t => by
      rw [meaningOfInput_term_iff, meaningOfInput_term_iff]; exact denotesTerm_congr hn hl ht
  cases h₂ : meaningOfInput s₂ with
  | mk n' l' t' =>
    rw [h₂] at hname hlev hterm
    simp only at hname hlev hterm
    cases h₁ : meaningOfInput s₁ with
    | mk n l t =>
      rw [h₁] at hname hlev hterm
      simp only at hname hlev hterm
      rw [hname, hlev, hterm]

private theorem digestOfArray_abiDigest (d : Model.Digest) : MultiProcess.digestOfArray (MultiProcess.abiDigest d) = d := by
  apply Vector.ext
  intro i hi
  simp only [MultiProcess.digestOfArray, MultiProcess.abiDigest, Array.from_val, List.map_map, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_map, Function.comp_def, MultiProcess.u8OfUInt8, UScalar.ofNatCore_val_eq]
  exact UInt8.ofNat_toNat

private theorem abiSections_inj {xs ys : List (U32 × Model.Digest)}
    {hx : xs.length ≤ Usize.max} {hy : ys.length ≤ Usize.max}
    (h : ((MultiProcess.abiSections xs hx).val.map fun p => (UInt32.ofNat p.1.val, MultiProcess.digestOfArray p.2)) =
      ((MultiProcess.abiSections ys hy).val.map fun p => (UInt32.ofNat p.1.val, MultiProcess.digestOfArray p.2))) :
    xs = ys := by
  simp only [MultiProcess.abiSections, MultiProcess.abiSlice, Slice.from_val, List.map_map, Function.comp_def,
    digestOfArray_abiDigest] at h
  have hinj : Function.Injective (fun p : U32 × Model.Digest => (UInt32.ofNat p.1.val, p.2)) := by
    intro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ heq
    obtain ⟨ha, hd⟩ := Prod.mk.inj heq
    have hval : a₁.val = a₂.val := by
      have ha' := congrArg UInt32.toNat ha
      have h1 : a₁.val < 2 ^ 32 := by scalar_tac
      have h2 : a₂.val < 2 ^ 32 := by scalar_tac
      simpa [UInt32.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using ha'
    exact Prod.ext (UScalar.eq_of_val_eq hval) hd
  exact List.map_injective_iff.mpr hinj h

/-- Certified bootstrap load step (`CertReg.snapshots` + `Module.load_bootstrap_mapped_sim`):
from producer site `src` (`W.lt src cur`), verifies the generated Twin run of
`load_bootstrap_mapped{,_root}` derives `secsL = secsW ∧ tcL = tcW` from
`decode_bootstrap_registry` (`snapshot.rs:118-132`) and produces a fresh input at
`(kAt src.run src.step iidJ).loadBootstrap isRoot` with
`meaningOfInput s' = ms src.run src.step iidJ` (for `ReadableDag.loadInherits`). -/
theorem dag_step_loadBootstrap {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {importRen : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {cur src : Model.EventPos} {trJ : MultiProcess.Transcript} {iidJ : InputId} {pathJ : String}
    {backing : MultiProcess.Backing} {bytes : List UInt8}
    {secsW secsL : List (U32 × Model.Digest)} {tcW tcL : Model.Digest}
    {threads : NonZeroUsize} {s' : parse.Input} {own : Option InputId}
    {q rest : Leap.Host.Cursor Leap.Statement.pureSignature}
    (laws : StdLibraryLaws)
    (isRoot : Bool)
    (hreg : CertReg F W ms importRen kAt cur)
    (hlt : W.lt src cur)
    (hFsrc : F[src.run]? = some trJ)
    (hevSrc : trJ[src.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : MultiProcess.Event))
    (hrel : MultiProcess.UsedSnapshotWrite W src.run src.step)
    (hback : BackingBytes backing bytes)
    (hsecsL : secsL.length ≤ Usize.max)
    (hlegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures own) q)
    (hload : ((if isRoot then Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root
        else Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped)
      backing (MultiProcess.abiSections secsL hsecsL) (MultiProcess.abiDigest tcL) threads).eval
      ((if isRoot then Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root
        else Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped)
      backing (MultiProcess.abiSections secsL hsecsL) (MultiProcess.abiDigest tcL) threads).entry q = .ok (.Ok s', rest)) :
    let kW := kAt src.run src.step iidJ
    secsL = secsW ∧ tcL = tcW ∧
    ∃ (g' : RepGhost),
      kW.Quiescent ∧
      AcceptedSyncM6 kW (MultiProcess.settledDeclsState F W ms importRen src.run src.step iidJ) ∧
      meaningOfInput s' = ms src.run src.step iidJ ∧
      Model.KM.Inv (kW.loadBootstrap isRoot) ∧
      QuotEqNameM6 (kW.loadBootstrap isRoot) ∧
      Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F))
        (kW.loadBootstrap isRoot) ∧
      RepM s' (kW.loadBootstrap isRoot) g' 0 := by
  have hcert := hreg.snapshots src trJ iidJ pathJ secsW tcW bytes hlt hFsrc hevSrc hrel
  obtain ⟨sW, gW, ctrW, hrepW, hmeanW, hsecsW, reg, hregLen, r, ioErr, buf, _hqRaw, hregEnc, himgEnc, hbytes⟩ :=
    hcert.witness
  have hback' : BackingBytes backing buf.bytes := by rwa [← hbytes]
  have hslice : Slice.from reg.val hregLen = alloc.vec.Vec.deref reg := by
    simp [alloc.vec.Vec.deref, Slice.from]
  have hsrc0 : (0#u64, 0#u64) = snapshot.BOOTSTRAP_SOURCE := by
    unfold snapshot.BOOTSTRAP_SOURCE; rfl
  rw [hslice, hsrc0] at himgEnc
  obtain ⟨hsecsEq, htcEq, g', hcells, hnames, hrepM⟩ :=
    load_bootstrap_mapped_sim laws.platform64 laws.sizeOfTotal laws.sizeOfUsize
      laws.sortUnstableByKeyLaw laws.sortUnstableByLaw isRoot hrepW hcert.invW hcert.quiescent
      hregEnc himgEnc hback' hlegal hload
  have hsecs : secsL = secsW := abiSections_inj hsecsEq
  have htc : tcL = tcW := by
    simpa only [digestOfArray_abiDigest] using htcEq
  refine ⟨hsecs, htc, g', hcert.quiescent, hcert.syncW, ?_, ?_, ?_, ?_, hrepM⟩
  · rw [← hmeanW]
    exact meaningOfInput_cellsEq (fun i => termCell_termsCellsEq hcells i)
      (fun i => arenaCell_of_arenaVals_eq (m6_levelsWF hrepM) (m6_levelsWF hrepW) hcells.2.2.2 i)
      (fun i => arenaCell_of_arenaVals_eq (m6_nameKeysWF hrepM) (m6_nameKeysWF hrepW) hnames.2 i)
  · exact Model.KM.inv_loadBootstrap hcert.invW hcert.quiescent hcert.noUnowned isRoot
  · exact QuotEqNameM6.of_loadBootstrap hcert.quiescent hcert.quotW isRoot
  · exact Model.ArtifactsCertified.of_loadBootstrap isRoot hcert.certW

/-- Certified in-run `thaw` step (`thaw_sim` + `CertFrozen`): produces a fresh input at `kF.thaw`
preserving quiescence, `meaningOfInput s' = mF`, `KM.Inv`, `QuotEqNameM6`, `ArtifactsCertified`,
and `RepM`. -/
theorem dag_step_thaw {emitted : List (List UInt8)}
    {kF : Model.FrozenK} {mF : HandleInterp}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen} {threads : NonZeroUsize} {s' : parse.Input}
    (hcertF : CertFrozen emitted kF mF fr)
    (hcall : snapshot.thaw.thaw' fr threads = .ok s') :
    ∃ (g' : RepGhost),
      kF.Quiescent ∧
      meaningOfInput s' = mF ∧
      Model.KM.Inv kF.thaw ∧
      QuotEqNameM6 kF.thaw ∧
      Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) kF.thaw ∧
      RepM s' kF.thaw g' 0 := by
  obtain ⟨sF, gF, ctrF, hrepF, hmeanF, hfrF⟩ := hcertF.witness
  obtain ⟨g', hcells, hnames, hrepM⟩ := thaw_sim hfrF hcall
  refine ⟨g', hcertF.quiescent, ?_, ?_, ?_, ?_, hrepM⟩
  · rw [← hmeanF]
    exact meaningOfInput_cellsEq (fun i => termCell_termsCellsEq hcells i)
      (fun i => arenaCell_of_arenaVals_eq (m6_levelsWF hrepM) (m6_levelsWF hrepF) hcells.2.2.2 i)
      (fun i => arenaCell_of_arenaVals_eq (m6_nameKeysWF hrepM) (m6_nameKeysWF hrepF) hnames.2 i)
  · exact Model.KM.inv_thaw hcertF.invF hcertF.quiescent
  · exact QuotEqNameM6.of_thaw hcertF.quiescent hcertF.quotF
  · exact Model.ArtifactsCertified.of_thaw hcertF.certF

/-! ### 5. Well-founded DAG trace simulation (`dag_trace_sim`) -/

/-- The model trajectory `kAt k` simulates transcript `tr` of process `k`: every input starts
at `KM.init false`, no input handle is used before the event that allocates it, at every prefix
and on every input the model is invariant, names its quotient equalities, has its artifacts
certified and is synchronised with what the process accepted, each event is a model step, and
between rollbacks the settled prefix only grows. -/
def DagTraceSimAt (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F) (ms : Nat → Nat → InputId → HandleInterp)
    (importRen : Model.EventPos → Model.Renaming) (kAt : Nat → Nat → InputId → Model.KM) (k : Nat)
    (tr : MultiProcess.Transcript) : Prop :=
  (∀ iid, kAt k 0 iid = Model.KM.init false) ∧
  (∀ (iid : InputId) (j₁ j₂ : Nat) (ev₁ ev₂ : MultiProcess.Event), j₁ < j₂ → tr[j₁]? = some ev₁ → tr[j₂]? = some ev₂ →
    ev₁.input? = some iid → ev₂.input? = some iid → ¬ IsAllocEventM6 ev₂) ∧
  ∀ (i : Nat) (iid : InputId), i ≤ tr.length →
    Model.KM.Inv (kAt k i iid) ∧
    QuotEqNameM6 (kAt k i iid) ∧
    Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) (kAt k i iid) ∧
    AcceptedSyncM6 (kAt k i iid) (MultiProcess.settledDeclsState F W ms importRen k i iid) ∧
    (∀ ev, tr[i]? = some ev →
      ModelEventSimM6 tr ms k i iid ev (kAt k i iid) (kAt k (i + 1) iid)) ∧
    (∀ i₀, i₀ ≤ i → MultiProcess.NoRollbackBetween tr iid i₀ i →
      let sc := settledCount (MultiProcess.settledDeclsState F W ms importRen k i₀ iid).decls
      sc ≤ settledCount (MultiProcess.settledDeclsState F W ms importRen k i iid).decls ∧
      (kAt k i₀ iid).toK.entries.take sc = (kAt k i iid).toK.entries.take sc)

/-- Freeze-on-drop handle meaning along a sequence of M6 simple-host states (M6 analogue of
`Layered.Stateful.meaningAt`). -/
noncomputable def meaningAtM6 (st : Nat → Layered.Host.SimpleStateM6) : Nat → InputId → HandleInterp
  | 0, _ => defaultMeaning
  | i + 1, iid =>
      match (st (i + 1)).inputs iid with
      | some inp => meaningOfInput inp
      | none => meaningAtM6 st i iid

/-- Meaning map `m` matches `st`: live inputs denote their arenas, unallocated IDs are
`defaultMeaning`, and every ID maps `0 ↦ .anonymous` / `.zero`. -/
def MeaningMatchesStateM6 (st : Layered.Host.SimpleStateM6) (m : InputId → HandleInterp) : Prop :=
  (∀ iid inp, st.inputs iid = some inp → m iid = meaningOfInput inp) ∧
  (∀ iid, st.nextInputId ≤ iid → m iid = defaultMeaning) ∧
  (∀ iid, (m iid).name 0#u32 = some .anonymous ∧ (m iid).level 0#u32 = some .zero)

/-- Single-step clauses of `ReadableDag` at event `i` of run `k`. -/
structure StepReadableM6 (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (k i : Nat) (tr : MultiProcess.Transcript) (ev : MultiProcess.Event) : Prop where
  built : ∀ (c : Call) (r : CallReturn c), ev = ⟨.session c, r⟩ →
    BuilderAgrees (ms k i) ⟨c, r⟩ (ms k (i + 1))
  inspected : ∀ (c : Call) (r : CallReturn c), ev = ⟨.session c, r⟩ →
    InspectionAgrees (ms k (i + 1)) ⟨c, r⟩
  named : ∀ (iid : InputId) (op : ViewCallOp) (n : U32), ev = ⟨.session (.viewOp iid op), n⟩ →
    ((ms k i iid).name (MultiProcess.viewCallOpOperand op)).isSome →
    ((ms k (i + 1) iid).name n).isSome
  kept : ∀ iid, (ev.input? ≠ some iid ∨ ¬ MultiProcess.IsRollbackAt tr i) → ms k i iid ≤ ms k (i + 1) iid
  otherInput : ∀ iid, ev.input? ≠ some iid → ms k (i + 1) iid = ms k i iid
  restored : ∀ j iid, ev.input? = some iid → MultiProcess.RollsBackTo tr i j →
    ms k (i + 1) iid = ms k j iid
  declared : ∀ iid raw, ev = ⟨.session (.declare iid raw), .Ok ()⟩ →
    ((ms k i iid).readDecl raw).isSome
  thawInherits : ∀ j fid threads iidF iid', ev = ⟨.thaw fid threads, iid'⟩ → j < i →
    tr[j]? = some ⟨.freeze iidF, .Ok fid⟩ → ms k (i + 1) iid' = ms k j iidF
  loadInherits : ∀ bytes secsL secsW tcL tcW threads iid' t trJ iidJ pathJ,
    (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
     ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
    W.snapshotSrc ⟨k, i⟩ = some t → F[t.run]? = some trJ →
    trJ[t.step]? = some ⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ →
    ms k (i + 1) iid' = ms t.run t.step iidJ

/-- Links every open `SavedMark` in `(g iid).marks` at prefix `i` back to the earlier `checkpoint`
or `beginModuleArtifact` event `j < i` in `tr` that created it, with `meaningOfInput m.inpC = ms j iid`. -/
def MarksMatchTranscriptM6 (tr : MultiProcess.Transcript) (ms : Nat → InputId → HandleInterp)
    (g : InputId → RepGhost) (cpStack : InputId → List MultiProcess.OpenCheckpoint) (i : Nat) : Prop :=
  ∀ iid (pos : Nat) m, (g iid).marks[pos]? = some m →
    ∃ j < i, meaningOfInput m.inpC = ms j iid ∧
      match (cpStack iid)[pos]? with
      | some (.session tid) => tr[j]? = some ⟨.session (.checkpoint iid), .Ok tid⟩
      | some (.modOuter cp) | some (.modInner cp) =>
          ∃ M, tr[j]? = some ⟨.beginModuleArtifact iid M, .Ok cp⟩
      | none => False

/-- Links every live frozen handle in `st.frozens` back to the earlier `Ok` `freeze` event `j < i`
in `tr` that created it, with `fms fid = ms k j iidF` and `AcceptedSyncM6 (fm fid)` against the
producing prefix's `acceptedDagState` at `⟨k, j⟩`. -/
def FrozensMatchTranscriptM6 (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (ren : Model.EventPos → Model.Renaming)
    (k : Nat) (tr : MultiProcess.Transcript) (st : Layered.Host.SimpleStateM6)
    (fm : MultiProcess.FrozenId → Model.FrozenK) (fms : MultiProcess.FrozenId → HandleInterp) (i : Nat) : Prop :=
  ∀ fid fr, st.frozens fid = some fr →
    ∃ j < i, ∃ iidF,
      tr[j]? = some ⟨.freeze iidF, .Ok fid⟩ ∧
      fms fid = ms k j iidF ∧
      AcceptedSyncM6 (fm fid) (MultiProcess.settledDeclsState F W ms ren k j iidF)

/-- Full single-step simulation postcondition at site `⟨k, i⟩` of process `k`'s simple-host run,
producing the site's renaming `renAt`, post-state `(kPost, gPost, cpStackPost, ctrPost, fmPost,
fmsPost)`, lockstep `AcceptedSyncM6`, `ModelEventSimM6`, `StepReadableM6`, mark/frozen history,
settled-prefix preservation, and producer `CertSection` / `CertSnapshot` certifications. -/
def DagStepPost (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F)
    (ms : Nat → Nat → InputId → HandleInterp) (ren : Model.EventPos → Model.Renaming)
    (k i : Nat) (tr : MultiProcess.Transcript) (ev : MultiProcess.Event)
    (post : Layered.Host.SimpleStateM6) (draws' : Draws)
    (kPre : InputId → Model.KM) (cpStackPre : InputId → List MultiProcess.OpenCheckpoint) : Prop :=
  ∃ (renAt : Model.Renaming)
    (kPost : InputId → Model.KM) (gPost : InputId → RepGhost)
    (cpStackPost : InputId → List MultiProcess.OpenCheckpoint) (ctrPost : InputId → Nat)
    (fmPost : MultiProcess.FrozenId → Model.FrozenK) (fmsPost : MultiProcess.FrozenId → HandleInterp),
    let ren' : Model.EventPos → Model.Renaming := fun s => if s = ⟨k, i⟩ then renAt else ren s
    HostSimM6 (MultiProcess.emittedSections F) post draws' kPost gPost cpStackPost ctrPost fmPost fmsPost ∧
    (∀ iid, cpStackPost iid = MultiProcess.cpStep iid ev (cpStackPre iid)) ∧
    (∀ iid, AcceptedSyncM6 (kPost iid) (MultiProcess.settledDeclsState F W ms ren' k (i + 1) iid)) ∧
    (∀ iid, ModelEventSimM6 tr ms k i iid ev (kPre iid) (kPost iid)) ∧
    StepReadableM6 F W ms k i tr ev ∧
    MarksMatchTranscriptM6 tr (ms k) gPost cpStackPost (i + 1) ∧
    FrozensMatchTranscriptM6 F W ms ren' k tr post fmPost fmsPost (i + 1) ∧
    (∀ iid, (ev.input? ≠ some iid ∨ ¬ MultiProcess.IsRollbackAt tr i) →
      let sc := settledCount (MultiProcess.settledDeclsState F W ms ren k i iid).decls
      sc ≤ settledCount (MultiProcess.settledDeclsState F W ms ren' k (i + 1) iid).decls ∧
      (kPre iid).toK.entries.take sc = (kPost iid).toK.entries.take sc) ∧
    (∀ iidJ cpJ argJ provJ bytes h,
      ev = ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ →
      CertSection (MultiProcess.emittedSections F) (kPre iidJ)
        (MultiProcess.settledDeclsState F W ms ren k i iidJ) cpJ bytes h) ∧
    (∀ iidJ pathJ secs tc bytes,
      ev = ⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ →
      MultiProcess.UsedSnapshotWrite W k i →
      CertSnapshot (MultiProcess.emittedSections F) (kPre iidJ) (ms k i iidJ)
        (MultiProcess.settledDeclsState F W ms ren k i iidJ) bytes secs tc)

private theorem acceptedDagState_succ_of_lt {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren₁ ren₂ : Model.EventPos → Model.Renaming}
    {k i : Nat} {iid : InputId}
    (hcur : ren₁ ⟨k, i⟩ = ren₂ ⟨k, i⟩)
    (hrec : ∀ t : Model.EventPos, W.lt t ⟨k, i + 1⟩ →
      ∀ iid', MultiProcess.settledDeclsState F W ms ren₁ t.run t.step iid' =
        MultiProcess.settledDeclsState F W ms ren₂ t.run t.step iid') :
    MultiProcess.settledDeclsState F W ms ren₁ k (i + 1) iid =
      MultiProcess.settledDeclsState F W ms ren₂ k (i + 1) iid := by
  have hltStep : W.lt ⟨k, i⟩ ⟨k, i + 1⟩ := W.rankStep k i
  have ihStep := hrec ⟨k, i⟩ hltStep iid
  rw [MultiProcess.settledDeclsState, MultiProcess.settledDeclsState]
  cases hget : (F[k]?).bind (·[i]?) with
  | none => exact ihStep
  | some ev =>
    dsimp only
    by_cases hinp : ev.input? ≠ some iid
    · rw [ite_eq_left_iff.mpr (fun h => absurd hinp h),
          ite_eq_left_iff.mpr (fun h => absurd hinp h)]
      exact ihStep
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hinp),
          ite_eq_right_iff.mpr (fun h => absurd h hinp)]
      rcases ev with ⟨c, ret⟩
      match c, ret with
      | .thaw fid th, r =>
        dsimp only
        split
        · rename_i j iidF hfr
          have hltJ : j < i := by
            cases hfk : F[k]? with
            | none => simp [hfk] at hfr
            | some tr => simp [hfk] at hfr; exact freezeSite_lt hfr
          have ihJ := hrec ⟨k, j⟩ (Nat.lt_trans (W.runMono k j i hltJ) hltStep) iidF
          rw [ihJ]
        · rfl
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW _ _ _ _ _
            have ihT := hrec t (Nat.lt_trans (W.acyclic ⟨k, i⟩ t (.inr hsrc)) hltStep) iidW
            rw [ihT]
          · rfl
        · rfl
      | .importModuleArtifact .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW cp _ _ _ _
            have ihT := hrec t (Nat.lt_trans (W.acyclic ⟨k, i⟩ t (.inl hsrc)) hltStep) iidW
            rw [ihStep, ihT, hcur]
          · exact ihStep
        · exact ihStep
      | .session (.newInput _), _ | .session (.mkStrName ..), _ | .session (.mkNumName ..), _
      | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
      | .session (.flush _), _ | .session (.checkpoint _), _ | .session (.commitCheckpoint ..), _
      | .session (.rollbackCheckpoint ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
      | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
      | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _
      | .newRoot _, _ | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _
      | .beginModuleArtifact .., _ | .commitModuleArtifact .., _
      | .rollbackModuleArtifact .., _ | .importModuleArtifact .., .Err _
      | .writeBootstrap .., _ | .loadBootstrapMapped .., .Err _
      | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _
      | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
        dsimp only; rw [ihStep]

private theorem acceptedDagState_congr_lt {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren₁ ren₂ : Model.EventPos → Model.Renaming} :
    ∀ (s : Model.EventPos) (iid : InputId),
      (∀ t, W.lt t s → ren₁ t = ren₂ t) →
      MultiProcess.settledDeclsState F W ms ren₁ s.run s.step iid =
        MultiProcess.settledDeclsState F W ms ren₂ s.run s.step iid := by
  intro s
  refine WellFounded.induction
    (C := fun s => ∀ iid, (∀ t, W.lt t s → ren₁ t = ren₂ t) →
      MultiProcess.settledDeclsState F W ms ren₁ s.run s.step iid =
        MultiProcess.settledDeclsState F W ms ren₂ s.run s.step iid)
    W.wf s ?_
  intro ⟨k, i⟩ ih iid hren
  cases i with
  | zero => rw [MultiProcess.settledDeclsState, MultiProcess.settledDeclsState]
  | succ i =>
    exact acceptedDagState_succ_of_lt (hren ⟨k, i⟩ (W.rankStep k i))
      fun t ht iid' => ih t ht iid' fun u hu => hren u (Nat.lt_trans hu ht)

private theorem meaningOfInput_base_packed {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) :
    (meaningOfInput s).name 0#u32 = some .anonymous ∧
    (meaningOfInput s).level 0#u32 = some .zero := by
  have hdn : DenotesName s 0#u32 .anonymous := NameKeyDenotes.root hp.keys.rootKey
  have hdl : DenotesLevel s 0#u32 .zero := DenotesLevel.zero hp.terms.levelZero
  refine ⟨?_, ?_⟩
  · simp only [meaningOfInput]
    split
    · rename_i hex
      exact congrArg some (DenotesName.functional hex.choose_spec hdn)
    · rename_i hne
      exact absurd ⟨.anonymous, hdn⟩ hne
  · simp only [meaningOfInput]
    split
    · rename_i hex
      exact congrArg some (DenotesLevel.functional hex.choose_spec hdl)
    · rename_i hne
      exact absurd ⟨.zero, hdl⟩ hne

private theorem bytesOfU8List_abiBytes (bs : List UInt8) (h : bs.length ≤ Usize.max) :
    MultiProcess.bytesOfU8List (MultiProcess.abiBytes bs h).val = bs := by
  simp only [MultiProcess.bytesOfU8List, MultiProcess.abiBytes, MultiProcess.abiSlice, Slice.from_val, List.map_map, Function.comp_def,
    MultiProcess.u8OfUInt8, UScalar.ofNatCore_val_eq]
  have hid : (fun b : UInt8 => UInt8.ofNat b.toNat) = id := funext fun _ => UInt8.ofNat_toNat
  rw [hid, List.map_id]

private theorem ownerMap_owner_some_implies_lookup {om : storage.packed.OwnerMap} {h ord : U32}
    (ho : storage.packed.OwnerMap.owner om h = .ok (some ord)) :
    om.lookup_entry h ≠ .ok none := by
  intro hnone
  unfold storage.packed.OwnerMap.owner at ho
  rw [hnone, bind_ok] at ho
  cases Result.ok_injective ho

private theorem denotesPartialAxiom_exists {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (p : U32 × U32) :
    ∃ q : Model.ModIdx × Model.Name, DenotesPartialAxiom s p q := by
  classical
  by_cases hsel : ∃ h, SelectedPartialHandle s.views p h
  · obtain ⟨h, hsp⟩ := hsel
    have ⟨ord, _, ho, _⟩ := hsp
    have hne := ownerMap_owner_some_implies_lookup ho
    cases hrow : g.rows h with
    | none => exact absurd (hrep.views.ownerSupport h hrow) hne
    | some raw =>
      obtain ⟨r, _, hdenRow⟩ := hrep.views.effectiveBackward h raw hrow
      have hnameEq : raw.«name» = h := hrep.packed.envRows.names h raw hrow
      exact ⟨(UInt32.ofNat p.1.val, r.name), rfl, Or.inl ⟨h, hsp, hnameEq ▸ hdenRow.1⟩⟩
  · by_cases hnm : ∃ nm, DenotesName s p.2 nm
    · obtain ⟨nm, hden⟩ := hnm
      exact ⟨(UInt32.ofNat p.1.val, nm), rfl, Or.inr ⟨hsel, Or.inl hden⟩⟩
    · exact ⟨(UInt32.ofNat p.1.val, .anonymous), rfl, Or.inr ⟨hsel, Or.inr ⟨hnm, rfl⟩⟩⟩

private theorem denotesModuleArg_of_atABI {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) {arg : MultiProcess.AbiModuleArg} {raw : parse.artifact.Module}
    (h : arg.AtABI raw) :
    ∃ M, DenotesModuleArg s raw M := by
  classical
  obtain ⟨hn, hi, hm, hp, rfl⟩ := h
  let f : U32 × U32 → Model.ModIdx × Model.Name := fun p => Classical.choose (denotesPartialAxiom_exists hrep p)
  refine ⟨Model.ModuleArg.mk (UInt32.ofNat arg.index.val) arg.name arg.toolchain
    (arg.imports.map fun p => (UInt32.ofNat p.1.val, p.2)) (arg.partialAxioms.map f) arg.exposeAll
    (arg.exposePrivateOf.map fun i => UInt32.ofNat i.val), ?_⟩
  refine
    { indexEq := rfl
      nameEq := abi_strToUTF8_eq arg.name hn
      toolchainEq := digestOfArray_abiDigest arg.toolchain
      importsEq := by
        simp [MultiProcess.abiSlice, Slice.from_val, List.map_map, Function.comp_def, digestOfArray_abiDigest]
      exposeAllEq := rfl
      exposePrivateOfEq := by simp [MultiProcess.abiSlice, Slice.from_val]
      axiomsLen := by simp [MultiProcess.abiSlice, Slice.from_val]
      axiomsDen := fun i rawPair mPair hr hm' => by
        simp only [MultiProcess.abiSlice, Slice.from_val] at hr
        rw [List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hm'
        subst hm'
        exact Classical.choose_spec (denotesPartialAxiom_exists hrep rawPair) }

private theorem clearMarkDeps_meaning (m : SavedMark) :
    meaningOfInput (EnterViewProof.clearMarkDeps m).inpC = meaningOfInput m.inpC := by
  have h1 : ArenasExtend (EnterViewProof.clearMarkDeps m).inpC m.inpC := by
    change ArenasExtend { m.inpC with dependencies := _ } m.inpC
    exact ArenasExtend.refl m.inpC
  have h2 : ArenasExtend m.inpC (EnterViewProof.clearMarkDeps m).inpC := by
    change ArenasExtend m.inpC { m.inpC with dependencies := _ }
    exact ArenasExtend.refl m.inpC
  exact meaningOfInput_eq_of_mutual_arenasExtend h1 h2

private theorem acceptedSyncM6_of_flushed {k : Model.KM} {st : MultiProcess.SettledState}
    (hsync : AcceptedSyncM6 k st) : AcceptedSyncM6 k.flushed st := by
  have hallChecked : ∀ e ∈ k.flushed.toK.entries, e.checked = true := by
    intro e he
    simp only [Model.KM.toK, Model.KM.flushed, List.mem_map] at he
    obtain ⟨e0, ⟨e1, _, rfl⟩, rfl⟩ := he
    rfl
  have hcp : Model.checkedPrefix k.flushed.toK.entries = k.flushed.toK.entries :=
    Leap.Statement.takeWhile_eq_self_of_all hallChecked
  have hdecls : st.decls.map Prod.fst = k.flushed.toK.entries.map (·.decl) := by
    simpa only [Model.KM.toK, Model.KM.flushed, List.map_map, Function.comp_def] using hsync.declsEq
  have hlenEq : k.flushed.toK.entries.length = k.toK.entries.length := by
    simp [Model.KM.toK, Model.KM.flushed]
  refine
    { declsEq := hdecls
      settledPrefix := hsync.settledPrefix
      settledLeChecked := by
        rw [hcp, hlenEq]
        exact hsync.settledLeChecked.trans (Leap.Statement.checkedPrefix_length_le _)
      savedLen := hsync.savedLen
      savedAt := fun r hr => by
        obtain ⟨htag, htake, htrue, hle⟩ := hsync.savedAt r hr
        have htake' : k.flushed.toK.entries.take (k.marks[r]'hr).len =
            k.toK.entries.take (k.marks[r]'hr).len := by
          rw [Model.KM.toK_flushed]
          exact Leap.Statement.flushed_take_of_le hle
        refine ⟨htag, ?_, htrue, ?_⟩
        · change (st.saved[r]'(hsync.savedLen ▸ hr)).2.map Prod.fst =
              (k.flushed.toK.entries.take (k.marks[r]'hr).len).map (·.decl)
          rw [htake']
          exact htake
        · rw [hcp, hlenEq]
          exact hle.trans (Leap.Statement.checkedPrefix_length_le _) }

private theorem acceptedSyncM6_of_import {k k' : Model.KM} {st : MultiProcess.SettledState}
    {new : List Model.MEntry} {newDecls : List Model.Decl} {arts' : List (Model.ModIdx × Nat × Model.Installed)}
    (hsync : AcceptedSyncM6 k st)
    (hk' : k' = { k.flushed with entries := k.flushed.entries ++ new, artifacts := arts' })
    (hnewChecked : ∀ e ∈ new, e.checked = true)
    (hdecls : new.map (·.decl) = newDecls) :
    AcceptedSyncM6 k' { st.settle with decls := st.settle.decls ++ newDecls.map (·, true) } := by
  have hallTrue : ∀ p ∈ st.settle.decls ++ newDecls.map (·, true), p.2 = true := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1; rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h2; rfl
  have hallChecked : ∀ e ∈ k'.toK.entries, e.checked = true := by
    intro e he
    rw [hk'] at he
    simp only [Model.KM.toK, Model.KM.flushed, List.map_append, List.mem_append, List.mem_map] at he
    rcases he with ⟨e0, ⟨e1, _, rfl⟩, rfl⟩ | ⟨e0, he0, rfl⟩
    · rfl
    · exact hnewChecked e0 he0
  have hcp : Model.checkedPrefix k'.toK.entries = k'.toK.entries :=
    Leap.Statement.takeWhile_eq_self_of_all hallChecked
  have hsc : settledCount (st.settle.decls ++ newDecls.map (·, true)) =
      (st.settle.decls ++ newDecls.map (·, true)).length :=
    Leap.Statement.settledCount_of_all hallTrue
  have hdeclsEq : (st.settle.decls ++ newDecls.map (·, true)).map Prod.fst =
      k'.toK.entries.map (·.decl) := by
    rw [hk']
    simp only [MultiProcess.SettledState.settle, Model.KM.toK, Model.KM.flushed, List.map_append,
      List.map_map, Function.comp_def]
    congr 1
    · simpa only [Model.KM.toK, List.map_map, Function.comp_def] using hsync.declsEq
    · rw [List.map_id'' (fun _ => rfl), hdecls]
  have hlenEq : (st.settle.decls ++ newDecls.map (·, true)).length = k'.toK.entries.length := by
    have := congrArg List.length hdeclsEq
    simpa only [List.length_map] using this
  have hmarksEq : k'.marks = k.marks := by rw [hk']; rfl
  refine
    { declsEq := hdeclsEq
      settledPrefix := fun idx p hp => by
        rw [hsc]
        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
          fun _ => hallTrue p (List.mem_of_getElem? hp)⟩
      settledLeChecked := by rw [hsc, hcp, hlenEq]
      savedLen := by rw [hmarksEq]; exact hsync.savedLen
      savedAt := fun r hr => by
        have hr' : r < k.marks.length := hmarksEq ▸ hr
        obtain ⟨htag, htake, htrue, hle⟩ := hsync.savedAt r hr'
        have hmkEq : k'.marks[r]'hr = k.marks[r]'hr' := by
          simp only [hk', Model.KM.flushed]
        have hleK : (k.marks[r]'hr').len ≤ k.toK.entries.length :=
          hle.trans (Leap.Statement.checkedPrefix_length_le _)
        have htake' : (k'.toK.entries.take (k.marks[r]'hr').len).map (·.decl) =
            (k.toK.entries.take (k.marks[r]'hr').len).map (·.decl) := by
          have htakeFl : k.flushed.toK.entries.take (k.marks[r]'hr').len =
              k.toK.entries.take (k.marks[r]'hr').len := by
            rw [Model.KM.toK_flushed]
            exact Leap.Statement.flushed_take_of_le hle
          have happ : k'.toK.entries = k.flushed.toK.entries ++ new.map (·.toEntry) := by
            rw [hk']; simp [Model.KM.toK, Model.KM.flushed]
          rw [happ, List.take_append_of_le_length (by simpa only [Model.KM.toK, Model.KM.flushed, List.length_map] using hleK),
            htakeFl]
        refine ⟨?_, ?_, htrue, ?_⟩
        · simpa only [MultiProcess.SettledState.settle, hmkEq] using htag
        · simpa only [MultiProcess.SettledState.settle, hmkEq, htake'] using htake
        · rw [hcp, hmkEq, hk']
          simp only [Model.KM.toK, Model.KM.flushed, List.length_map, List.length_append]
          have hleK' : (k.marks[r]'hr').len ≤ k.entries.length := by
            simpa only [Model.KM.toK, List.length_map] using hleK
          exact hleK'.trans (Nat.le_add_right _ _) }

private theorem import_err_failed_same {s s' : parse.Input} {rawMod : parse.artifact.Module}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {err : KernelError} {used rest : Cursor pureSignature}
    (htf : s.transaction_failed = true)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s rawMod rawBytes rawHash) used rest (.Err err, s')) :
    s' = s := by
  rw [BodyRun, Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact.eq_body,
    Leap.Host.Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L046_0.eq_body] at hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨b, _, hrun⟩ := BodyRun.lift_bind hrun
  cases b with
  | true =>
    simp only [↓reduceDIte] at hrun
    obtain ⟨hres, _⟩ := BodyRun.lift hrun
    obtain ⟨_, _, hres⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hres
    exact (Prod.mk.inj (Result.ok_injective hres)).2.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
    obtain ⟨r, _, _, _, _, hrun⟩ := BodyRun.bind hrun
    cases r with
    | Err _ => exact (Prod.mk.inj (Result.ok_injective (BodyRun.lift hrun).1)).2.symm
    | Ok imports =>
      obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
      obtain ⟨⟨rm, rdr⟩, _, hrun⟩ := BodyRun.lift_bind hrun
      cases rm with
      | Err _ => exact (Prod.mk.inj (Result.ok_injective (BodyRun.lift hrun).1)).2.symm
      | Ok prov =>
        obtain ⟨⟨openRes, out1⟩, _, _, _, openRun, tailRun⟩ := BodyRun.bind hrun
        rw [BodyRun, Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at openRun
        obtain ⟨resReady, hready, openRun⟩ := BodyRun.lift_bind openRun
        unfold parse.transaction.Input.transaction_ready at hready
        simp only [htf, ↓reduceIte] at hready
        obtain ⟨_, _, hready⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hready
        cases Result.ok_injective hready
        obtain ⟨hopen, hout1⟩ := Prod.mk.inj (Result.ok_injective (BodyRun.lift openRun).1)
        subst hopen; subst hout1
        exact (Prod.mk.inj (Result.ok_injective (BodyRun.lift tailRun).1)).2.symm

private theorem new_root_body_src {threads : NonZeroUsize} {s' : parse.Input}
    {o : Option InputId} {used : Cursor pureSignature} {rs rs' : ReplyState}
    (replies : SimpleReplies pureClosures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.new_root threads) used List.nil s') :
    parse.Input.new_root threads = .ok s' := by
  rw [BodyRun, List.append_nil, Leap.Host.Twin.Body.Kernel.parse.Input.new_root.eq_body] at hrun
  obtain ⟨init, q1, hnew, htail⟩ := Leap.Host.PureRun.body_bind_ok hrun
  have hsrc : parse.Input.new threads = .ok init :=
    Leap.Host.Transfer.input_new_src (Leap.Host.PureRun.SimpleReplies.allLegal replies) hnew
  have hinto := (Leap.Host.PureRun.body_lift_ok htail).1
  unfold parse.Input.new_root
  rw [hsrc, bind_ok]
  exact hinto

private theorem bodyRun_of_eval_nil {β : Type} {b : Leap.Host.Occurrence.Body pureSignature β}
    {used : Cursor pureSignature} {out : β}
    (h : b.eval b.entry used = .ok (out, List.nil)) :
    BodyRun b used List.nil out := by
  unfold BodyRun
  rwa [List.append_nil]

open Layered.Host in
private theorem import_step_run {relied : Prop} {j : InputId} {arg : MultiProcess.AbiModuleArg}
    {bs : List UInt8} {h : Model.Digest} {p : Model.Provenance}
    {pre post : SimpleStateM6} {draws draws' : Draws}
    (step : SimpleStepM6 pureM6Program relied draws pre ⟨.importModuleArtifact j arg bs h, .Ok p⟩ post draws') :
    ∃ (s : parse.Input) (rawMod : parse.artifact.Module) (hbs : bs.length ≤ Usize.max)
      (s' : parse.Input) (rp : parse.artifact.manifest.Provenance)
      (used : Cursor pureSignature) (rs' : ReplyState),
      pre.inputs j = some s ∧
      arg.AtABI rawMod ∧
      SimpleReplies pureClosures (some j) ⟨draws, [], none, none⟩ used rs' ∧
      rs'.draws = draws' ∧
      BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
        s rawMod (MultiProcess.abiBytes bs hbs) (MultiProcess.abiDigest h)) used List.nil (.Ok rp, s') ∧
      p = MultiProcess.provenanceOfRaw rp ∧
      post = pre.updateInput j s' := by
  classical
  cases step with
  | intro args used out staged published input run replies _ leave =>
    rcases args with ⟨⟨s, ⟨rawMod, hat⟩, ⟨hbs⟩⟩⟩
    obtain ⟨s', raw⟩ := out
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      simplePackM6] at run
    have body := bodyRun_of_eval_nil run
    cases raw with
    | Err _ => simp [simpleLeaveStateM6] at leave
    | Ok rp =>
      simp only [simpleLeaveStateM6] at leave
      split at leave
      · exact ⟨s, rawMod, hbs, s', rp, used, ⟨draws', [], staged, published⟩, input, hat,
          replies, rfl, body, by assumption, (Option.some.inj leave).symm⟩
      · cases leave
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall

open Layered.Host in
private theorem import_err_step_run {relied : Prop} {j : InputId} {arg : MultiProcess.AbiModuleArg}
    {bs : List UInt8} {h : Model.Digest} {err : KernelError}
    {pre post : SimpleStateM6} {draws draws' : Draws}
    (step : SimpleStepM6 pureM6Program relied draws pre ⟨.importModuleArtifact j arg bs h, .Err err⟩ post draws') :
    ∃ (s : parse.Input) (rawMod : parse.artifact.Module) (hbs : bs.length ≤ Usize.max)
      (s' : parse.Input) (used : Cursor pureSignature) (rs' : ReplyState),
      pre.inputs j = some s ∧
      arg.AtABI rawMod ∧
      SimpleReplies pureClosures (some j) ⟨draws, [], none, none⟩ used rs' ∧
      rs'.draws = draws' ∧
      BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
        s rawMod (MultiProcess.abiBytes bs hbs) (MultiProcess.abiDigest h)) used List.nil (.Err err, s') ∧
      post = pre.updateInput j s' := by
  classical
  cases step with
  | intro args used out staged published input run replies _ leave =>
    rcases args with ⟨⟨s, ⟨rawMod, hat⟩, ⟨hbs⟩⟩⟩
    obtain ⟨s', raw⟩ := out
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      simplePackM6] at run
    have body := bodyRun_of_eval_nil run
    cases raw with
    | Ok _ => simp [simpleLeaveStateM6] at leave
    | Err err' =>
      simp only [simpleLeaveStateM6] at leave
      split at leave
      · rename_i heq; subst heq
        exact ⟨s, rawMod, hbs, s', used, ⟨draws', [], staged, published⟩, input, hat,
          replies, rfl, body, (Option.some.inj leave).symm⟩
      · cases leave
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall

open Layered.Host in
private theorem load_err_step_run {relied : Prop} {isRoot : Bool}
    {bs : List UInt8} {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {th : NonZeroUsize} {err : MultiProcess.IoError}
    {pre post : SimpleStateM6} {draws draws' : Draws}
    (step : SimpleStepM6 pureM6Program relied draws pre
      (if isRoot then ⟨.loadBootstrapMappedRoot bs secs tc th, .Err err⟩
       else ⟨.loadBootstrapMapped bs secs tc th, .Err err⟩) post draws') :
    post = pre ∧ ∀ q, q ∈ draws → q ∈ draws' := by
  classical
  cases isRoot with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    cases step with
    | intro args used out staged published input run replies _ leave =>
      have hsub : ∀ q, q ∈ draws → q ∈ draws' := fun q hq => simpleReplies_draws_sub replies q hq
      cases out with
      | Ok _ => simp [simpleLeaveStateM6, simpleLoadLeaveState] at leave
      | Err e' =>
        simp only [simpleLeaveStateM6, simpleLoadLeaveState] at leave
        split at leave
        · exact ⟨(Option.some.inj leave).symm, hsub⟩
        · cases leave
    | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | true =>
    simp only [↓reduceIte] at step
    cases step with
    | intro args used out staged published input run replies _ leave =>
      have hsub : ∀ q, q ∈ draws → q ∈ draws' := fun q hq => simpleReplies_draws_sub replies q hq
      cases out with
      | Ok _ => simp [simpleLeaveStateM6, simpleLoadLeaveState] at leave
      | Err e' =>
        simp only [simpleLeaveStateM6, simpleLoadLeaveState] at leave
        split at leave
        · exact ⟨(Option.some.inj leave).symm, hsub⟩
        · cases leave
    | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall

open Layered.Host in
private theorem new_step_run {relied : Prop} {isRoot : Bool} {th : NonZeroUsize} {retId : InputId}
    {pre post : SimpleStateM6} {draws draws' : Draws}
    (step : SimpleStepM6 pureM6Program relied draws pre
      (if isRoot then ⟨.newRoot th, retId⟩ else ⟨.session (.newInput th), retId⟩) post draws') :
    ∃ (s' : parse.Input) (used : Cursor pureSignature) (rs' : ReplyState),
      SimpleReplies pureClosures none ⟨draws, [], none, none⟩ used rs' ∧
      rs'.draws = draws' ∧
      (if isRoot then parse.Input.new_root th = .ok s' else parse.Input.new th = .ok s') ∧
      retId = pre.nextInputId ∧
      post = pre.allocInput s' := by
  classical
  cases isRoot with
  | true =>
    simp only [↓reduceIte] at step ⊢
    cases step with
    | intro args used out staged published _ run replies _ leave =>
      have body : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.new_root th) used List.nil out := by
        change (Leap.Host.Twin.Body.Kernel.parse.Input.new_root th).eval _ (used ++ []) = .ok (out, [])
        rw [List.append_nil]; exact run
      have hcall : parse.Input.new_root th = .ok out := new_root_body_src replies body
      simp only [simpleLeaveStateM6] at leave
      split at leave
      · exact ⟨out, used, ⟨draws', [], staged, published⟩, replies, rfl, hcall,
          by assumption, (Option.some.inj leave).symm⟩
      · cases leave
    | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step ⊢
    cases step with
    | intro args used out staged published _ run replies _ leave =>
      cases args with
      | up a =>
        cases a
        have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.Input.new th).eval
            (Leap.Host.Twin.Body.Kernel.parse.Input.new th).entry used = .ok (out, []) := by
          simpa only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
            Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
            simplePack, SimpleOutput] using run
        have hcall : parse.Input.new th = .ok out :=
          Leap.Host.Transfer.input_new_src (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun0
        simp only [simpleLeaveStateM6, simpleLeaveState, Option.map_eq_some_iff] at leave
        obtain ⟨sPost, hsPost, hwith⟩ := leave
        split at hsPost
        · rename_i hret
          have hsEq : sPost = pre.toSession.allocInput out := (Option.some.inj hsPost).symm
          subst hsEq
          have hpostEq : pre.withSession (pre.toSession.allocInput out) = pre.allocInput out := rfl
          rw [hpostEq] at hwith
          exact ⟨out, used, ⟨draws', [], staged, published⟩, replies, rfl, hcall, hret, hwith.symm⟩
        · cases hsPost
    | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall

private theorem dag_step_local_import_err {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {j : InputId} {arg : MultiProcess.AbiModuleArg} {bs : List UInt8} {h : Model.Digest} {err : KernelError}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some (⟨.importModuleArtifact j arg bs h, .Err err⟩ : MultiProcess.Event))
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.importModuleArtifact j arg bs h, .Err err⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.importModuleArtifact j arg bs h, .Err err⟩ post draws' kPre cpStackPre := by
  classical
  obtain ⟨s, rawMod, hbs, s', used, rs', live, hat, replies, postDraws, run, hpost⟩ :=
    import_err_step_run hstep
  have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := by
    intro q hq; rw [← postDraws]; exact simpleReplies_draws_sub replies q hq
  have hrenEq : (fun site : Model.EventPos => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; split <;> simp_all
  have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.importModuleArtifact j arg bs h, .Err err⟩ (cpStackPre x) = cpStackPre x := by
    intro x; unfold MultiProcess.cpStep; split <;> rfl
  have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt]
    split <;> rfl
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  have hex : ∃ (k' : Model.KM) (g' : RepGhost),
      ArenasExtend s s' ∧
      Model.KM.Inv k' ∧
      QuotEqNameM6 k' ∧
      Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
      ModOuterBoundsArtifacts k' ∧
      AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k i j) ∧
      (g'.marks = (gPre j).marks ∨ g'.marks = (gPre j).marks.map EnterViewProof.clearMarkDeps) ∧
      (k'.toK.entries = (kPre j).toK.entries ∨ k'.toK.entries = (kPre j).flushed.toK.entries) ∧
      ((kPre j).failed = true → k'.failed = true ∧ k'.toK.entries = (kPre j).toK.entries) ∧
      (if k'.failed then RepMFailed s' k' g' (ctrPre j) else RepM s' k' g' (ctrPre j)) := by
    cases hf : (kPre j).failed with
    | true =>
      have hl := hsim.liveInv j s live
      simp only [hf, ↓reduceIte] at hl
      have hsEq : s' = s := import_err_failed_same hl.failed.1 run
      subst hsEq
      refine ⟨kPre j, gPre j, ArenasExtend.refl s', (hsim.allModelInv j).1, (hsim.allModelInv j).2.1,
        (hsim.allModelInv j).2.2, hsim.modOuterBound j, hsync j, Or.inl rfl, Or.inl rfl,
        (fun _ => ⟨hf, rfl⟩), ?_⟩
      simpa only [hf, ↓reduceIte] using hl
    | false =>
      have hl := hsim.liveInv j s live
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨M, hmod⟩ := denotesModuleArg_of_atABI hl hat
      obtain ⟨k', g', hgrow, hquot', hmarks', hkmStep, hrep'⟩ :=
        (import_module_artifact_sim (secOfHash := Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F))
          (by simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hl)
          (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2
          hmod (hsim.tokens.ctrDrawn j) replies run).2 err rfl
      have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hkmStep
      cases hkmStep with
      | importModuleRefusedBefore =>
        exact ⟨kPre j, g', hgrow, hinv', hquot', (hsim.allModelInv j).2.2, hsim.modOuterBound j,
          hsync j, hmarks', Or.inl rfl, (fun h => nomatch h), hrep'⟩
      | importModuleRefusedInFlush =>
        have hsyncF : AcceptedSyncM6 { kPre j with failed := true } (MultiProcess.settledDeclsState F W ms ren k i j) :=
          ⟨(hsync j).declsEq, (hsync j).settledPrefix, (hsync j).settledLeChecked,
            (hsync j).savedLen, (hsync j).savedAt⟩
        exact ⟨{ kPre j with failed := true }, g', hgrow, hinv', hquot',
          (hsim.allModelInv j).2.2, hsim.modOuterBound j, hsyncF, hmarks', Or.inl rfl,
          (fun h => nomatch h), hrep'⟩
      | importModuleRefusedAfter _ _ =>
        exact ⟨(kPre j).flushed, g', hgrow, hinv', hquot', (hsim.allModelInv j).2.2.of_flushed,
          hsim.modOuterBound j, acceptedSyncM6_of_flushed (hsync j), hmarks', Or.inr rfl,
          (fun h => nomatch h), hrep'⟩
  obtain ⟨k', g', hgrow, hinv', hquot', hcert', hmodB', hsync', hmarks', hentries', hsticky', hrep'⟩ := hex
  have hmeanLe : meaningOfInput s ≤ meaningOfInput s' := meaningOfInput_le_of_arenasExtend hgrow
  have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
    intro x hne
    rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
    rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
  refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g', cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hpost
    refine
      { freshInputs := fun x hx => by
          have hfx := hsim.freshInputs x hx
          have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
          refine ⟨?_, ?_, ?_, hfx.2.2.2.1, hfx.2.2.2.2⟩
          · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
          · simpa only [Function.update_of_ne hne] using hfx.2.1
          · simpa only [Function.update_of_ne hne] using hfx.2.2.1
        liveInv := fun x inpX hx => by
          simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
          by_cases hxj : x = j
          · subst x
            simp only [↓reduceIte, Option.some.injEq] at hx
            subst hx
            simpa only [Function.update_self] using hrep'
          · simp only [hxj, ↓reduceIte] at hx
            simpa only [Function.update_of_ne hxj] using hsim.liveInv x inpX hx
        allModelInv := fun x => by
          by_cases hxj : x = j
          · subst x; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
          · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
        modOuterBound := fun x => by
          by_cases hxj : x = j
          · subst x; simpa only [Function.update_self] using hmodB'
          · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
        frozenCert := hsim.frozenCert
        tokens := by
          have ht := hsim.tokens
          have hpreInp : ∀ x inpX, (pre.updateInput j s').inputs x = some inpX →
              (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
            by_cases hxj : x = j
            · subst x; simp only [↓reduceIte, Option.some.injEq] at hx; exact Or.inl ⟨rfl, hx.symm⟩
            · simp only [hxj, ↓reduceIte] at hx; exact Or.inr ⟨hxj, hx⟩
          have hmarkAt : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
              ∃ m0, (gPre j).marks[pos]? = some m0 ∧ m.cp = m0.cp ∧ m.tokenId = m0.tokenId ∧
                meaningOfInput m.inpC = meaningOfInput m0.inpC := by
            intro pos m hm
            rcases hmarks' with hEq | hMap
            · rw [hEq] at hm; exact ⟨m, hm, rfl, rfl, rfl⟩
            · rw [hMap, List.getElem?_map] at hm
              cases h0 : (gPre j).marks[pos]? with
              | none => simp [h0] at hm
              | some m0 =>
                simp only [h0, Option.map_some, Option.some.injEq] at hm
                subst hm
                exact ⟨m0, rfl, rfl, rfl, clearMarkDeps_meaning m0⟩
          have hmarksLen : g'.marks.length = (gPre j).marks.length := by
            rcases hmarks' with hEq | hMap
            · rw [hEq]
            · rw [hMap, List.length_map]
          exact
            { tokenOwnerInj := ht.tokenOwnerInj
              modOwnerInj := ht.modOwnerInj
              modDistinct := ht.modDistinct
              disjointOwners := ht.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := ht.heldDrawn o ho
                exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self] at hm
                  rcases hmarks' with hEq | hMap
                  · rw [hEq] at hm
                    obtain ⟨x', hx'⟩ := ht.markDrawn x s m live hm
                    exact ⟨x', hdrawsSub _ hx'⟩
                  · rw [hMap] at hm
                    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
                    obtain ⟨x', hx'⟩ := ht.markDrawn x s m0 live hm0
                    exact ⟨x', hdrawsSub _ hx'⟩
                · rw [Function.update_of_ne hne] at hm
                  obtain ⟨x', hx'⟩ := ht.markDrawn x inpX m hx' hm
                  exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (ht.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := ht.tokensLt
              modTokensLt := ht.modTokensLt
              inputMarks := fun x inpX hx => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self]
                  obtain ⟨hlen, hses, hmodM⟩ := ht.inputMarks x s live
                  refine ⟨by rw [hmarksLen]; exact hlen, ?_, ?_⟩
                  · intro pos tid m hcpP hmP
                    obtain ⟨m0, h0, hcp0, htid0, _⟩ := hmarkAt pos m hmP
                    obtain ⟨h1, h2⟩ := hses pos tid m0 hcpP h0
                    exact ⟨htid0.trans h1, fun cp hcp => (h2 cp hcp).trans hcp0.symm⟩
                  · intro pos cp mIn mOut hIn hOut hmIn hmOut
                    obtain ⟨m0, h0, hcp0, _, _⟩ := hmarkAt pos mIn hmIn
                    obtain ⟨m1, h1, hcp1, _, _⟩ := hmarkAt (pos + 1) mOut hmOut
                    intro mcp hmcp
                    obtain ⟨ha, hb⟩ := hmodM pos cp m0 m1 hIn hOut h0 h1 mcp hmcp
                    exact ⟨ha.trans hcp0.symm, hb.trans hcp1.symm⟩
                · rw [Function.update_of_ne hne]
                  exact ht.inputMarks x inpX hx'
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx hm hne htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self] at hm
                  obtain ⟨m0, h0, hcp0, _, _⟩ := hmarkAt pos m hm
                  rw [hcp0]
                  exact ht.openMarkSessionDisjoint x s pos m0 tid cp live h0 hne htok
                · rw [Function.update_of_ne hneX] at hm
                  exact ht.openMarkSessionDisjoint x inpX pos m tid cp hx' hm hne htok
              openMarkModDisjoint := fun x inpX pos m mId mcp hx hm htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self] at hm
                  obtain ⟨m0, h0, hcp0, _, _⟩ := hmarkAt pos m hm
                  rw [hcp0]
                  exact ht.openMarkModDisjoint x s pos m0 mId mcp live h0 htok
                · rw [Function.update_of_ne hneX] at hm
                  exact ht.openMarkModDisjoint x inpX pos m mId mcp hx' hm htok } }
  · intro x; exact (hcpEq x).symm
  · intro x
    rw [hrenEq, haccEq x]
    by_cases hxj : x = j
    · subst x; simpa only [Function.update_self] using hsync'
    · simpa only [Function.update_of_ne hxj] using hsync x
  · intro x
    unfold ModelEventSimM6
    by_cases hxj : x = j
    · subst x
      simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
        Function.update_self]
      exact ⟨hentries', hsticky'⟩
    · have hne' : ¬ (MultiProcess.Event.input? ⟨.importModuleArtifact j arg bs h, .Err err⟩ = some x) := by
        simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
      simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
  · refine
      { built := fun _ _ h => by cases h
        inspected := fun _ _ h => by cases h
        named := fun _ _ _ h => by cases h
        kept := fun x _ => by
          by_cases hxj : x = j
          · subst x; rw [hmsJ, hmsPre.1 j s live]; exact hmeanLe
          · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
        otherInput := fun x hx => by
          have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
          exact hmsOther x hne
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    by_cases hxj : x = j
    · subst x
      rw [Function.update_self] at hm
      rcases hmarks' with hEq | hMap
      · rw [hEq] at hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
      · rw [hMap, List.getElem?_map] at hm
        cases h0 : (gPre j).marks[pos]? with
        | none => simp [h0] at hm
        | some m0 =>
          simp only [h0, Option.map_some, Option.some.injEq] at hm
          subst hm
          obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m0 h0
          exact ⟨j0, Nat.lt_succ_of_lt hj0, by rw [clearMarkDeps_meaning]; exact hmj0, hcpj0⟩
    · rw [Function.update_of_ne hxj] at hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
      hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _
    rw [hrenEq, haccEq x]
    by_cases hxj : x = j
    · subst x
      rw [Function.update_self]
      refine ⟨le_rfl, ?_⟩
      rcases hentries' with hEq | hFl
      · rw [hEq]
      · rw [hFl, Model.KM.toK_flushed]
        exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
    · rw [Function.update_of_ne hxj]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

private theorem dag_step_local_load_err {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {isRoot : Bool} {bs : List UInt8} {secs : List (U32 × Model.Digest)}
    {tc : Model.Digest} {th : NonZeroUsize} {err : MultiProcess.IoError}
    (hFk : F[k]? = some tr)
    (hevAt : tr[i]? = some (if isRoot then (⟨.loadBootstrapMappedRoot bs secs tc th, .Err err⟩ : MultiProcess.Event)
      else ⟨.loadBootstrapMapped bs secs tc th, .Err err⟩))
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      (if isRoot then ⟨.loadBootstrapMappedRoot bs secs tc th, .Err err⟩
       else ⟨.loadBootstrapMapped bs secs tc th, .Err err⟩) post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr
      (if isRoot then ⟨.loadBootstrapMappedRoot bs secs tc th, .Err err⟩
       else ⟨.loadBootstrapMapped bs secs tc th, .Err err⟩) post draws' kPre cpStackPre := by
  classical
  obtain ⟨hpost, hdrawsSub⟩ := load_err_step_run hstep
  have hrenEq : (fun site : Model.EventPos => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; split <;> simp_all
  have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
    intro x
    rw [hmsPost, hpost]
    dsimp only
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  cases isRoot
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hevAt hstep ⊢
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x
      conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt]
      split <;> rfl
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      exact
        { freshInputs := hsim.freshInputs
          liveInv := hsim.liveInv
          allModelInv := hsim.allModelInv
          modOuterBound := hsim.modOuterBound
          frozenCert := hsim.frozenCert
          tokens :=
            { tokenOwnerInj := hsim.tokens.tokenOwnerInj
              modOwnerInj := hsim.tokens.modOwnerInj
              modDistinct := hsim.tokens.modDistinct
              disjointOwners := hsim.tokens.disjointOwners
              heldDrawn := fun o ho => by obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx hm; exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x => (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := hsim.tokens.tokensLt
              modTokensLt := hsim.tokens.modTokensLt
              inputMarks := hsim.tokens.inputMarks
              openMarkSessionDisjoint := hsim.tokens.openMarkSessionDisjoint
              openMarkModDisjoint := hsim.tokens.openMarkModDisjoint } }
    · intro x; unfold MultiProcess.cpStep; split <;> rfl
    · intro x; rw [hrenEq, haccEq x]; exact hsync x
    · intro x; unfold ModelEventSimM6; split <;> rfl
    · refine
        { built := fun _ _ h => by cases h
          inspected := fun _ _ h => by cases h
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
          otherInput := fun x _ => hmsEq x
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr (by simpa only [hpost] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

private theorem dag_step_local_new {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (isRoot : Bool) {th : NonZeroUsize} {retId : InputId}
    (hFk : F[k]? = some tr)
    (hevAt : tr[i]? = some (if isRoot then ⟨.newRoot th, retId⟩ else ⟨.session (.newInput th), retId⟩))
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      (if isRoot then ⟨.newRoot th, retId⟩ else ⟨.session (.newInput th), retId⟩) post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr
      (if isRoot then ⟨.newRoot th, retId⟩ else ⟨.session (.newInput th), retId⟩) post draws' kPre cpStackPre := by
  classical
  obtain ⟨s', used, rs', replies, postDraws, hcall, hret, hpost⟩ := new_step_run hstep
  have hrep' : RepM s' (Model.KM.init isRoot) ⟨fun _ => none, []⟩ 0 := by
    cases isRoot with
    | true => exact new_root_sim hcall
    | false => exact new_sim hcall
  have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := by
    intro q hq; rw [← postDraws]; exact simpleReplies_draws_sub replies q hq
  have hrenEq : (fun site : Model.EventPos => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; split <;> simp_all
  have hcpEq : ∀ x, MultiProcess.cpStep x (if isRoot then ⟨.newRoot th, retId⟩ else ⟨.session (.newInput th), retId⟩)
      (cpStackPre x) = cpStackPre x := by
    intro x
    cases isRoot with
    | true => simp only [↓reduceIte]; unfold MultiProcess.cpStep; split <;> rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; unfold MultiProcess.cpStep; split <;> rfl
  have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt]
    cases isRoot with
    | true => simp only [↓reduceIte]; split <;> rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    cases isRoot with
    | true =>
      simp only [↓reduceIte] at h
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  obtain ⟨hfreshInp, hfreshK, hfreshG, hfreshCp, hfreshCtr⟩ := hsim.freshInputs pre.nextInputId le_rfl
  have hbaseS' : (meaningOfInput s').name 0#u32 = some .anonymous ∧
      (meaningOfInput s').level 0#u32 = some .zero :=
    meaningOfInput_base_packed hrep'.packed
  have hdefLe : defaultMeaning ≤ meaningOfInput s' := by
    refine ⟨fun n nm hn => ?_, fun l u hl => ?_, fun e t he => ?_⟩
    · simp only [defaultMeaning] at hn
      split at hn
      · rename_i h0; subst h0; cases Option.some.inj hn; exact hbaseS'.1
      · cases hn
    · simp only [defaultMeaning] at hl
      split at hl
      · rename_i h0; subst h0; cases Option.some.inj hl; exact hbaseS'.2
      · cases hl
    · simp [defaultMeaning] at he
  have hmsOther : ∀ x, x ≠ pre.nextInputId → ms k (i + 1) x = ms k i x := by
    intro x hne
    rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, hne, ↓reduceIte]
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hmsNew : ms k (i + 1) pre.nextInputId = meaningOfInput s' := by
    rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, ↓reduceIte]
  have hsyncInit : AcceptedSyncM6 (Model.KM.init isRoot) (MultiProcess.settledDeclsState F W ms ren k i pre.nextInputId) := by
    have h0 := hsync pre.nextInputId
    rw [hfreshK] at h0
    exact ⟨h0.declsEq, h0.settledPrefix, h0.settledLeChecked, h0.savedLen, h0.savedAt⟩
  have hinvInit : Model.KM.Inv (Model.KM.init isRoot) := Model.KM.inv_init isRoot
  have hquotInit : QuotEqNameM6 (Model.KM.init isRoot) := fun _ h => by cases h
  have hcertInit : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) (Model.KM.init isRoot) :=
    fun _ _ _ h => by cases h
  have hmodBInit : ModOuterBoundsArtifacts (Model.KM.init isRoot) := fun _ h => by cases h
  subst hret
  refine ⟨ren ⟨k, i⟩,
    Function.update kPre pre.nextInputId (Model.KM.init isRoot),
    Function.update gPre pre.nextInputId ⟨fun _ => none, []⟩,
    cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hpost
    refine
      { freshInputs := fun x hx => by
          have hgt : pre.nextInputId < x := Nat.lt_of_succ_le hx
          have hne : x ≠ pre.nextInputId := Nat.ne_of_gt hgt
          have hfx := hsim.freshInputs x (Nat.le_of_lt hgt)
          refine ⟨?_, ?_, ?_, hfx.2.2.2.1, hfx.2.2.2.2⟩
          · simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
          · simpa only [Function.update_of_ne hne] using hfx.2.1
          · simpa only [Function.update_of_ne hne] using hfx.2.2.1
        liveInv := fun x inpX hx => by
          simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn] at hx
          by_cases hxn : x = pre.nextInputId
          · subst x
            simp only [↓reduceIte, Option.some.injEq] at hx
            subst hx
            simp only [Function.update_self, hfreshCtr, Model.KM.init, Bool.false_eq_true, ↓reduceIte]
            exact hrep'
          · simp only [hxn, ↓reduceIte] at hx
            simpa only [Function.update_of_ne hxn] using hsim.liveInv x inpX hx
        allModelInv := fun x => by
          by_cases hxn : x = pre.nextInputId
          · subst x; simpa only [Function.update_self] using ⟨hinvInit, hquotInit, hcertInit⟩
          · simpa only [Function.update_of_ne hxn] using hsim.allModelInv x
        modOuterBound := fun x => by
          by_cases hxn : x = pre.nextInputId
          · subst x; simpa only [Function.update_self] using hmodBInit
          · simpa only [Function.update_of_ne hxn] using hsim.modOuterBound x
        frozenCert := hsim.frozenCert
        tokens := by
          have ht := hsim.tokens
          have hpreInp : ∀ x inpX, (pre.allocInput s').inputs x = some inpX →
              (x = pre.nextInputId ∧ inpX = s') ∨ (x ≠ pre.nextInputId ∧ pre.inputs x = some inpX) := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn] at hx
            by_cases hxn : x = pre.nextInputId
            · subst x; simp only [↓reduceIte, Option.some.injEq] at hx; exact Or.inl ⟨rfl, hx.symm⟩
            · simp only [hxn, ↓reduceIte] at hx; exact Or.inr ⟨hxn, hx⟩
          exact
            { tokenOwnerInj := ht.tokenOwnerInj
              modOwnerInj := ht.modOwnerInj
              modDistinct := ht.modDistinct
              disjointOwners := ht.disjointOwners
              heldDrawn := fun o ho => by obtain ⟨x, hx⟩ := ht.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self] at hm; cases hm
                · rw [Function.update_of_ne hne] at hm
                  obtain ⟨x', hx'⟩ := ht.markDrawn x inpX m hx' hm
                  exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x => (ht.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := ht.tokensLt
              modTokensLt := ht.modTokensLt
              inputMarks := fun x inpX hx => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self, hfreshCp]
                  exact ⟨rfl, (fun _ _ _ h _ => by cases h), (fun _ _ _ _ h _ _ _ => by cases h)⟩
                · rw [Function.update_of_ne hne]
                  exact ht.inputMarks x inpX hx'
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx hm hne htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self] at hm; simp at hm
                · rw [Function.update_of_ne hneX] at hm
                  exact ht.openMarkSessionDisjoint x inpX pos m tid cp hx' hm hne htok
              openMarkModDisjoint := fun x inpX pos m mId mcp hx hm htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self] at hm; simp at hm
                · rw [Function.update_of_ne hneX] at hm
                  exact ht.openMarkModDisjoint x inpX pos m mId mcp hx' hm htok } }
  · intro x; exact (hcpEq x).symm
  · intro x
    rw [hrenEq, haccEq x]
    by_cases hxn : x = pre.nextInputId
    · subst x; simpa only [Function.update_self] using hsyncInit
    · simpa only [Function.update_of_ne hxn] using hsync x
  · intro x
    unfold ModelEventSimM6
    cases isRoot with
    | true =>
      simp only [↓reduceIte]
      by_cases hxn : x = pre.nextInputId
      · subst x
        simp only [MultiProcess.Event.input?, ne_eq, not_true_eq_false, ↓reduceIte, Function.update_self]
        trivial
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.newRoot th, pre.nextInputId⟩ = some x) := by
          simp [MultiProcess.Event.input?, Ne.symm hxn]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxn]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hxn : x = pre.nextInputId
      · subst x
        simp only [MultiProcess.Event.input?, ne_eq, not_true_eq_false, ↓reduceIte, Function.update_self]
        refine ⟨[], [], ?_⟩
        simp only [ModelEventSim, Call.targetInput, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
          hfreshK, and_true]
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.newInput th), pre.nextInputId⟩ = some x) := by
          simp [MultiProcess.Event.input?, Ne.symm hxn]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxn]
  · refine
      { built := fun _ _ h => by
          cases isRoot with
          | true => simp only [↓reduceIte] at h; cases h
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h; trivial
        inspected := fun _ _ h => by
          cases isRoot with
          | true => simp only [↓reduceIte] at h; cases h
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h; trivial
        named := fun _ _ _ h => by cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h)
        kept := fun x _ => by
          by_cases hxn : x = pre.nextInputId
          · subst x; rw [hmsNew, hmsPre.2.1 pre.nextInputId le_rfl]; exact hdefLe
          · rw [hmsOther x hxn]; exact HandleInterp.le_refl _
        otherInput := fun x hx => by
          have hne : x ≠ pre.nextInputId := fun heq => hx (by cases isRoot <;> simp [MultiProcess.Event.input?, heq])
          exact hmsOther x hne
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h)
        thawInherits := fun _ _ _ _ _ h => by cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h)
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by
          cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h; rcases h with h | h <;> cases h) }
  · intro x pos m hm
    by_cases hxn : x = pre.nextInputId
    · subst x; rw [Function.update_self] at hm; simp at hm
    · rw [Function.update_of_ne hxn] at hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
      hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.allocInput] using hfr)
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _
    rw [hrenEq, haccEq x]
    by_cases hxn : x = pre.nextInputId
    · subst x
      rw [Function.update_self, hfreshK]
      exact ⟨le_rfl, rfl⟩
    · rw [Function.update_of_ne hxn]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases isRoot <;> cases h
  · intro _ _ _ _ _ h; cases isRoot <;> cases h

/-- If `jF < i` is the unique earlier `freeze` returning `fid` in `tr`, then `freezeSite tr i fid`
returns `some (jF, iidF)`. -/
private theorem freezeSite_eq_some_of_uniq {tr : MultiProcess.Transcript} {i jF : Nat}
    {fid : MultiProcess.FrozenId} {iidF : InputId}
    (hjF : jF < i) (hevF : tr[jF]? = some (⟨.freeze iidF, .Ok fid⟩ : MultiProcess.Event))
    (huniqF : ∀ j₁ j₂ iidF₁ iidF₂, j₁ < i → j₂ < i →
      tr[j₁]? = some (⟨.freeze iidF₁, .Ok fid⟩ : MultiProcess.Event) →
      tr[j₂]? = some (⟨.freeze iidF₂, .Ok fid⟩ : MultiProcess.Event) → j₁ = j₂ ∧ iidF₁ = iidF₂) :
    MultiProcess.freezeSite tr i fid = some (jF, iidF) := by
  cases hfs : MultiProcess.freezeSite tr i fid with
  | none =>
    unfold MultiProcess.freezeSite at hfs
    have hnone := List.findSome?_eq_none_iff.mp hfs jF (List.mem_range.mpr hjF)
    simp [hevF] at hnone
  | some p =>
    unfold MultiProcess.freezeSite at hfs
    obtain ⟨j0, hj0, hval⟩ := List.exists_of_findSome?_eq_some hfs
    have hj0Lt : j0 < i := List.mem_range.mp hj0
    cases hget : tr[j0]? with
    | none => simp [hget] at hval
    | some ev =>
      rcases ev with ⟨c, r⟩
      cases c <;> simp [hget] at hval
      case freeze iid0 =>
        cases r <;> simp at hval
        case Ok f =>
          obtain ⟨rfl, rfl⟩ := hval
          obtain ⟨rfl, rfl⟩ := huniqF j0 jF iid0 iidF hj0Lt hjF hget hevF
          rfl

/-- `AcceptedSyncM6` transfers from a quiescent frozen model `kF` and its accepted state `st` to
`kF.thaw` and `st.inherit`. -/
private theorem acceptedSyncM6_of_thaw {kF : Model.FrozenK} {st : MultiProcess.SettledState}
    (hq : kF.Quiescent) (hsync : AcceptedSyncM6 kF st) :
    AcceptedSyncM6 kF.thaw st.inherit := by
  have hallChecked : ∀ e ∈ kF.thaw.toK.entries, e.checked = true := by
    intro e he
    simp only [Model.KM.thaw, Model.KM.toK, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact hq.2.2.2.2 e0 he0
  have hcp : Model.checkedPrefix kF.thaw.toK.entries = kF.thaw.toK.entries :=
    Leap.Statement.takeWhile_eq_self_of_all hallChecked
  have hallTrue : ∀ p ∈ st.inherit.decls, p.2 = true := by
    intro p hp
    simp only [MultiProcess.SettledState.inherit, MultiProcess.SettledState.settle, List.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp; rfl
  have hsc : settledCount st.inherit.decls = st.inherit.decls.length :=
    Leap.Statement.settledCount_of_all hallTrue
  have hdecls : st.inherit.decls.map Prod.fst = kF.thaw.toK.entries.map (·.decl) := by
    simpa only [MultiProcess.SettledState.inherit, MultiProcess.SettledState.settle, Model.KM.thaw, Model.KM.toK,
      List.map_map, Function.comp_def] using hsync.declsEq
  have hlenEq : st.inherit.decls.length = kF.thaw.toK.entries.length := by
    have := congrArg List.length hdecls
    simpa only [List.length_map] using this
  refine
    { declsEq := hdecls
      settledPrefix := fun idx p hp => by
        rw [hsc]
        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
          fun _ => hallTrue p (List.mem_of_getElem? hp)⟩
      settledLeChecked := by rw [hsc, hcp, hlenEq]
      savedLen := by simp [MultiProcess.SettledState.inherit, Model.KM.thaw, hq.2.2.1]
      savedAt := fun r hr => by simp [Model.KM.thaw, hq.2.2.1] at hr }

/-- `AcceptedSyncM6` transfers from a quiescent writer model `kW` and its accepted state `st` to
`kW.loadBootstrap isRoot` and `st.inherit`. -/
private theorem acceptedSyncM6_of_loadBootstrap (isRoot : Bool) {kW : Model.KM} {st : MultiProcess.SettledState}
    (hq : kW.Quiescent) (hsync : AcceptedSyncM6 kW st) :
    AcceptedSyncM6 (kW.loadBootstrap isRoot) st.inherit := by
  have hallChecked : ∀ e ∈ (kW.loadBootstrap isRoot).toK.entries, e.checked = true := by
    intro e he
    simp only [Model.KM.loadBootstrap, Model.KM.toK, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact hq.2.2.2.2 e0 he0
  have hcp : Model.checkedPrefix (kW.loadBootstrap isRoot).toK.entries = (kW.loadBootstrap isRoot).toK.entries :=
    Leap.Statement.takeWhile_eq_self_of_all hallChecked
  have hallTrue : ∀ p ∈ st.inherit.decls, p.2 = true := by
    intro p hp
    simp only [MultiProcess.SettledState.inherit, MultiProcess.SettledState.settle, List.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp; rfl
  have hsc : settledCount st.inherit.decls = st.inherit.decls.length :=
    Leap.Statement.settledCount_of_all hallTrue
  have hdecls : st.inherit.decls.map Prod.fst = (kW.loadBootstrap isRoot).toK.entries.map (·.decl) := by
    simpa only [MultiProcess.SettledState.inherit, MultiProcess.SettledState.settle, Model.KM.loadBootstrap, Model.KM.toK,
      List.map_map, Function.comp_def] using hsync.declsEq
  have hlenEq : st.inherit.decls.length = (kW.loadBootstrap isRoot).toK.entries.length := by
    have := congrArg List.length hdecls
    simpa only [List.length_map] using this
  refine
    { declsEq := hdecls
      settledPrefix := fun idx p hp => by
        rw [hsc]
        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
          fun _ => hallTrue p (List.mem_of_getElem? hp)⟩
      settledLeChecked := by rw [hsc, hcp, hlenEq]
      savedLen := by simp [MultiProcess.SettledState.inherit, Model.KM.loadBootstrap]
      savedAt := fun r hr => by simp [Model.KM.loadBootstrap] at hr }

/-- Every `.modInner a` in an `OpenCp` stack sits immediately above `.modOuter a`. -/
private inductive CpStackModPaired : List MultiProcess.OpenCheckpoint → Prop where
  | nil : CpStackModPaired []
  | session {tid : TokenId} {rest : List MultiProcess.OpenCheckpoint} :
      CpStackModPaired rest → CpStackModPaired (.session tid :: rest)
  | modPair {cp : MultiProcess.ModuleTokenId} {rest : List MultiProcess.OpenCheckpoint} :
      CpStackModPaired rest → CpStackModPaired (.modInner cp :: .modOuter cp :: rest)

private theorem cpStep_modPaired (iid : InputId) (ev : MultiProcess.Event) {s : List MultiProcess.OpenCheckpoint}
    (hs : CpStackModPaired s) : CpStackModPaired (MultiProcess.cpStep iid ev s) := by
  unfold MultiProcess.cpStep
  split
  · exact hs
  · rcases ev with ⟨c, r⟩
    match c, r with
    | .session (.checkpoint _), .Ok tid => exact .session hs
    | .session (.commitCheckpoint _ tid), .Ok () | .session (.rollbackCheckpoint _ tid), .Ok () =>
      cases hs with
      | nil => exact .nil
      | session hrest => dsimp only; split <;> [exact hrest; exact .session hrest]
      | modPair hrest => exact .modPair hrest
    | .beginModuleArtifact _ _, .Ok cp => exact .modPair hs
    | .commitModuleArtifact _ cp _ _, _ | .rollbackModuleArtifact _ cp, .Ok () =>
      cases hs with
      | nil => exact .nil
      | session hrest => exact .session hrest
      | modPair hrest => dsimp only; split <;> [exact hrest; exact .modPair hrest]
    | .thaw _ _, _ | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ => exact .nil
    | .session (.newInput _), _ | .session (.mkStrName ..), _ | .session (.mkNumName ..), _
    | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
    | .session (.flush _), _ | .session (.checkpoint _), .Err _
    | .session (.commitCheckpoint ..), .Err _ | .session (.rollbackCheckpoint ..), .Err _
    | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
    | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
    | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _
    | .newRoot _, _ | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _
    | .beginModuleArtifact .., .Err _ | .rollbackModuleArtifact .., .Err _
    | .importModuleArtifact .., _ | .writeBootstrap .., _
    | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _
    | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
      exact hs

private theorem cpStackAt_modPaired (tr : MultiProcess.Transcript) (i : Nat) (iid : InputId) :
    CpStackModPaired (MultiProcess.cpStackAt tr i iid) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    rw [cpStackAt_succ]
    cases tr[i]? with
    | none => exact ih
    | some ev => exact cpStep_modPaired iid ev ih

/-- When a live input `s` has `s.transaction = some mcp.module.owner` for a live module token
`cp ↦ mcp`, `HostTokensM6OK` + `MarksPaired` + `CpStackModPaired` force `cp` to be the innermost
paired `(modInner, modOuter)` mark on `kPre`, `gPre`, and `cpStackPre`. -/
private theorem mod_tx_owner_implies_top_pair {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {pre : Layered.Host.SimpleStateM6} {draws : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {j : InputId} {s : parse.Input} {cp : MultiProcess.ModuleTokenId} {mcp : parse.artifact.ModuleCheckpoint}
    (hFk : F[k]? = some tr)
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hsync : AcceptedSyncM6 (kPre j) (MultiProcess.settledDeclsState F W ms ren k i j))
    (hcp : cpStackPre j = MultiProcess.cpStackAt tr i j)
    (live : pre.inputs j = some s) (hmodTok : pre.modTokens cp = some mcp)
    (htx : s.transaction = some mcp.module.owner) :
    ∃ mIn mOut ms0 smIn smOut srest cpRest,
      (kPre j).marks = mIn :: mOut :: ms0 ∧
      (gPre j).marks = smIn :: smOut :: srest ∧
      cpStackPre j = .modInner cp :: .modOuter cp :: cpRest ∧
      mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
      smIn.cp = mcp.module ∧ smOut.cp = mcp.publication := by
  have hm : RepMarksM s (kPre j) (gPre j) (ctrPre j) := by
    have hl := hsim.liveInv j s live
    cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
    · exact hl.marks
    · exact hl.marks
  have hhead : (gPre j).marks.head?.map (·.cp.owner) = some mcp.module.owner :=
    hm.transaction.symm.trans htx
  cases hgm : (gPre j).marks with
  | nil => rw [hgm] at hhead; cases hhead
  | cons smIn restG =>
    rw [hgm] at hhead
    have hownEq : smIn.cp.owner = mcp.module.owner := Option.some.inj hhead
    have htopCp : (cpStackPre j)[0]? = some (.modInner cp) := by
      by_contra hne
      exact (hsim.tokens.openMarkModDisjoint j s 0 smIn cp mcp live (by rw [hgm]; rfl) hmodTok).1
        hne hownEq.symm
    have hpaired : CpStackModPaired (cpStackPre j) := hcp ▸ cpStackAt_modPaired tr i j
    generalize hcpList : cpStackPre j = cpL at hpaired htopCp
    cases hpaired with
    | nil => cases htopCp
    | session _ => cases htopCp
    | @modPair cp0 cpRest _ =>
      have hcpEq : cp0 = cp := by simpa using htopCp
      subst cp0
      have hlenG : (gPre j).marks.length = cpRest.length + 2 := by
        have := (hsim.tokens.inputMarks j s live).1
        rw [hcpList] at this; simp only [List.length_cons] at this; omega
      cases restG with
      | nil => rw [hgm] at hlenG; simp at hlenG
      | cons smOut srest =>
        have hlenK : (kPre j).marks.length = srest.length + 2 := by
          have := hm.model.lenEq; rw [hgm] at this; simp only [List.length_cons] at this; omega
        cases hkm : (kPre j).marks with
        | nil => rw [hkm] at hlenK; simp at hlenK
        | cons mIn restK =>
          cases restK with
          | nil => rw [hkm] at hlenK; simp at hlenK
          | cons mOut ms0 =>
            have hmp := (hsim.allModelInv j).1.marksPaired
            rw [hkm] at hmp
            have ⟨hmInK, hmOutK⟩ : mIn.kind = .modInner ∧ mOut.kind = .modOuter := by
              cases hmp with
              | session hmInS _ =>
                exfalso
                have hlenSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved.length = (kPre j).marks.length :=
                  hsync.savedLen
                have h0 := (hsync.savedAt 0 (by rw [hkm]; simp)).1
                have hsv0 : (MultiProcess.settledDeclsState F W ms ren k i j).saved[0]? =
                    some ((MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'(by rw [hlenSaved, hkm]; simp)) :=
                  List.getElem?_eq_getElem _
                have hmap0 : ((MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst)[0]? =
                    some ((MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'(by rw [hlenSaved, hkm]; simp)).1 := by
                  rw [List.getElem?_map, hsv0]; rfl
                rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp, hcpList] at hmap0
                have htag : ((MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'(by rw [hlenSaved, hkm]; simp)).1 =
                    .modInner cp := Option.some.inj hmap0.symm
                have hmk0 : ((kPre j).marks[0]'(by rw [hkm]; simp)).kind = .session := by
                  simp [hkm, hmInS]
                simp [hmk0, htag] at h0
              | modPair hIn hOut _ _ _ _ _ _ _ => exact ⟨hIn, hOut⟩
            obtain ⟨hsmInCp, hsmOutCp⟩ := (hsim.tokens.inputMarks j s live).2.2 0 cp smIn smOut
              (by rw [hcpList]; rfl) (by rw [hcpList]; rfl)
              (by rw [hgm]; rfl) (by rw [hgm]; rfl) mcp hmodTok
            exact ⟨mIn, mOut, ms0, smIn, smOut, srest, cpRest, rfl, rfl, rfl,
              hmInK, hmOutK, hsmInCp.symm, hsmOutCp.symm⟩

/-- Simple-host single-step proof for `.nameNativeModule` (both `Ok` and `Err`, poisoned or healthy). -/
private theorem dag_step_local_nameNative {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {idx : U32} {nm : String}
    {ret : MultiProcess.CallReturn (.nameNativeModule j idx nm)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.nameNativeModule j idx nm, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.nameNativeModule j idx nm, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.nameNativeModule j idx nm, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, hn⟩⟩
    dsimp only [Layered.Host.simpleArgsAtM6] at live
    have hpost : post = pre.updateInput j out := (Option.some.inj leave).symm
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      Layered.Host.simplePackM6] at run
    have hrun' := run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hstepCore : ∃ k',
        k'.entries = (kPre j).entries ∧ k'.marks = (kPre j).marks ∧
        k'.artifacts = (kPre j).artifacts ∧ k'.failed = (kPre j).failed ∧
        Model.KM.Inv k' ∧ QuotEqNameM6 k' ∧
        Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
        ModOuterBoundsArtifacts k' ∧
        ArenasExtend s out ∧
        (if k'.failed then RepMFailed out k' (gPre j) (ctrPre j)
         else RepM out k' (gPre j) (ctrPre j)) := by
      have hl := hsim.liveInv j s live
      cases hf : (kPre j).failed with
      | true =>
        simp only [hf, ↓reduceIte] at hl
        have ⟨_, houtEq⟩ := name_native_module_failed_twin hl.failed.1 hrun'
        rw [houtEq]
        exact ⟨kPre j, rfl, rfl, rfl, hf, (hsim.allModelInv j).1, (hsim.allModelInv j).2.1,
          (hsim.allModelInv j).2.2, hsim.modOuterBound j, ArenasExtend.refl s,
          by simpa only [hf, ↓reduceIte] using hl⟩
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
        have hcall := Leap.Host.Transfer.parse.views.Input.name_native_module_src
          (fun fm hf => by rw [hl.views.nativeIndicesFlatNone] at hf; cases hf)
          (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
        obtain ⟨k', hExtF, _, hstepK, hrep'⟩ :=
          name_native_module_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 (abi_strToUTF8_eq nm hn) hcall
        have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
        have hstepInfo : k'.entries = (kPre j).entries ∧ k'.marks = (kPre j).marks ∧
            k'.artifacts = (kPre j).artifacts ∧ k'.failed = false ∧ k'.isRoot = (kPre j).isRoot ∧
            Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' := by
          have hcert := (hsim.allModelInv j).2.2
          cases ret with
          | Ok u =>
            cases u; dsimp only at hstepK
            cases hstepK with
            | nameNative _ _ _ => exact ⟨rfl, rfl, rfl, hf, rfl, hcert⟩
          | Err _ =>
            dsimp only at hstepK
            cases hstepK with
            | nameNativeRefused => exact ⟨rfl, rfl, rfl, hf, rfl, hcert⟩
        refine ⟨k', hstepInfo.1, hstepInfo.2.1, hstepInfo.2.2.1, hstepInfo.2.2.2.1, hinv', ?_,
          hstepInfo.2.2.2.2.2, ?_, hExtF,
          by simpa only [hstepInfo.2.2.2.1, Bool.false_eq_true, ↓reduceIte] using hrep'⟩
        · intro e he; rw [hstepInfo.1] at he; rw [hstepInfo.2.2.2.2.1]; exact (hsim.allModelInv j).2.1 e he
        · intro m hm hk p hp; rw [hstepInfo.2.1] at hm; rw [hstepInfo.2.2.1] at hp
          exact hsim.modOuterBound j m hm hk p hp
    obtain ⟨k', hkEnt, hkMks, hkArt, hkFail, hinv', hquot', hcert', hmodB', hExtF, hrep'⟩ := hstepCore
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.nameNativeModule j idx nm, ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne
      rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hsync' : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k i j) := by
      have hs0 := hsync j
      have htoK : k'.toK.entries = (kPre j).toK.entries := by simp [Model.KM.toK, hkEnt]
      exact
        { declsEq := by rw [htoK]; exact hs0.declsEq
          settledPrefix := hs0.settledPrefix
          settledLeChecked := by rw [htoK]; exact hs0.settledLeChecked
          savedLen := by rw [hkMks]; exact hs0.savedLen
          savedAt := fun r hr => by
            have hr0 : r < (kPre j).marks.length := hkMks ▸ hr
            obtain ⟨htag, htake, htrue, hle⟩ := hs0.savedAt r hr0
            refine ⟨by simpa only [hkMks] using htag, ?_, htrue, ?_⟩
            · simpa only [htoK, hkMks] using htake
            · simpa only [htoK, hkMks] using hle }
    refine ⟨ren ⟨k, i⟩, Function.update kPre j k', gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      have hpreInp : ∀ x inpX, (pre.updateInput j out).inputs x = some inpX →
          ∃ inp0, pre.inputs x = some inp0 := by
        intro x inpX hx
        simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
        by_cases hxj : x = j
        · subst hxj; exact ⟨s, live⟩
        · simp only [hxj, ↓reduceIte] at hx; exact ⟨inpX, hx⟩
      refine
        { freshInputs := fun x hx => by
            have hfx := hsim.freshInputs x hx
            have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
            refine ⟨?_, ?_, hfx.2.2.1, hfx.2.2.2.1, hfx.2.2.2.2⟩
            · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
            · simpa only [Function.update_of_ne hne] using hfx.2.1
          liveInv := fun x inpX hx => by
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte] at hx; cases Option.some.inj hx
              simpa only [Function.update_self] using hrep'
            · simp only [hxj, ↓reduceIte] at hx
              simpa only [Function.update_of_ne hxj] using hsim.liveInv x inpX hx
          allModelInv := fun x => by
            by_cases hxj : x = j
            · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
            · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
          modOuterBound := fun x => by
            by_cases hxj : x = j
            · subst hxj; simpa only [Function.update_self] using hmodB'
            · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
          frozenCert := hsim.frozenCert
          tokens :=
            { tokenOwnerInj := hsim.tokens.tokenOwnerInj
              modOwnerInj := hsim.tokens.modOwnerInj
              modDistinct := hsim.tokens.modDistinct
              disjointOwners := hsim.tokens.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inp0 m h0 hm
                exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := hsim.tokens.tokensLt
              modTokensLt := hsim.tokens.modTokensLt
              inputMarks := fun x inpX hx => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx; exact hsim.tokens.inputMarks x inp0 h0
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                exact hsim.tokens.openMarkSessionDisjoint x inp0 pos m tid cp h0
              openMarkModDisjoint := fun x inpX pos m mId mcp hx => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                exact hsim.tokens.openMarkModDisjoint x inp0 pos m mId mcp h0 } }
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]
      by_cases hxj : x = j
      · subst x; simpa only [Function.update_self] using hsync'
      · simpa only [Function.update_of_ne hxj] using hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
          Function.update_self, Model.KM.toK, hkEnt, hkFail]
        exact ⟨trivial, id⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.nameNativeModule j idx nm, ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
    · refine
        { built := fun _ _ h => by cases h
          inspected := fun _ _ h => by cases h
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by
            by_cases hxj : x = j
            · subst x; rw [hmsJ, hmsPre.1 j s live]; exact meaningOfInput_le_of_arenasExtend hExtF
            · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
          otherInput := fun x hx => by
            have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
            exact hmsOther x hne
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]
      by_cases hxj : x = j
      · subst x; simp only [Function.update_self, Model.KM.toK, hkEnt, le_rfl, and_self]
      · rw [Function.update_of_ne hxj]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step proof for `.enterRootView` (both `Ok` and `Err`, poisoned or healthy). -/
private theorem dag_step_local_enterRootView {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {idx : U32} {nm : String}
    {imports : List U32} {mask : List (U32 × U32)} {exposeAll : Bool} {exposed : List U32}
    {ret : MultiProcess.CallReturn (.enterRootView j idx nm imports mask exposeAll exposed)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.enterRootView j idx nm imports mask exposeAll exposed, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.enterRootView j idx nm imports mask exposeAll exposed, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.enterRootView j idx nm imports mask exposeAll exposed, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, hn, hi, hm, hp⟩⟩
    dsimp only [Layered.Host.simpleArgsAtM6] at live
    have hpost : post = pre.updateInput j out := (Option.some.inj leave).symm
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      Layered.Host.simplePackM6] at run
    have hrun' := run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    obtain ⟨k', g', axioms, hExtF, _, hgMarksRel, hstepK, hrep'⟩ :=
      enter_root_view_twin_sim (blake3 := MultiProcess.blake3) (hsim.liveInv j s live) (hsim.allModelInv j).1
        (abi_strToUTF8_eq nm hn) (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
    have hstepInfo : k'.entries = (kPre j).entries ∧ k'.marks = (kPre j).marks ∧
        k'.artifacts = (kPre j).artifacts ∧ k'.failed = (kPre j).failed ∧ k'.isRoot = (kPre j).isRoot ∧
        Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' := by
      have hcert := (hsim.allModelInv j).2.2
      cases ret with
      | Ok u =>
        cases u; dsimp only at hstepK
        cases hstepK with
        | enterRootView hnf _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, hcert⟩
      | Err _ =>
        dsimp only at hstepK
        cases hstepK with
        | enterRootViewRefused => exact ⟨rfl, rfl, rfl, rfl, rfl, hcert⟩
    obtain ⟨hkEnt, hkMks, hkArt, hkFail, hkRoot, hcert'⟩ := hstepInfo
    have hquot' : QuotEqNameM6 k' := fun e he => by
      rw [hkEnt] at he; rw [hkRoot]; exact (hsim.allModelInv j).2.1 e he
    have hmodB' : ModOuterBoundsArtifacts k' := fun m hm0 hk p hp => by
      rw [hkMks] at hm0; rw [hkArt] at hp; exact hsim.modOuterBound j m hm0 hk p hp
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.enterRootView j idx nm imports mask exposeAll exposed, ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne
      rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hsync' : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k i j) := by
      have hs0 := hsync j
      have htoK : k'.toK.entries = (kPre j).toK.entries := by simp [Model.KM.toK, hkEnt]
      exact
        { declsEq := by rw [htoK]; exact hs0.declsEq
          settledPrefix := hs0.settledPrefix
          settledLeChecked := by rw [htoK]; exact hs0.settledLeChecked
          savedLen := by rw [hkMks]; exact hs0.savedLen
          savedAt := fun r hr => by
            have hr0 : r < (kPre j).marks.length := hkMks ▸ hr
            obtain ⟨htag, htake, htrue, hle⟩ := hs0.savedAt r hr0
            refine ⟨by simpa only [hkMks] using htag, ?_, htrue, ?_⟩
            · simpa only [htoK, hkMks] using htake
            · simpa only [htoK, hkMks] using hle }
    have hmarkAt : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
        ∃ m0 : SavedMark, (gPre j).marks[pos]? = some m0 ∧ m.cp = m0.cp ∧ m.tokenId = m0.tokenId ∧
          meaningOfInput m.inpC = meaningOfInput m0.inpC := by
      intro pos m hm0
      rcases hgMarksRel with hEq | hMap
      · rw [hEq] at hm0; exact ⟨m, hm0, rfl, rfl, rfl⟩
      · rw [hMap, List.getElem?_map] at hm0
        cases h0 : (gPre j).marks[pos]? with
        | none => rw [h0] at hm0; cases hm0
        | some m0 =>
          rw [h0] at hm0
          have hmEq : m = EnterViewProof.clearMarkDeps m0 := (Option.some.inj hm0).symm
          subst hmEq
          obtain ⟨hEF, hEB⟩ := EnterViewProof.arenasExtend_of_eq (s := (EnterViewProof.clearMarkDeps m0).inpC) (s' := m0.inpC) rfl rfl rfl
          exact ⟨m0, rfl, rfl, rfl, meaningOfInput_eq_of_mutual_arenasExtend hEF hEB⟩
    have hmarksLen : g'.marks.length = (gPre j).marks.length := by
      rcases hgMarksRel with hEq | hMap
      · rw [hEq]
      · rw [hMap, List.length_map]
    refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g', cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      have hpreInp : ∀ x inpX, (pre.updateInput j out).inputs x = some inpX →
          (x = j ∧ inpX = out) ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
        intro x inpX hx
        simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
        by_cases hxj : x = j
        · subst hxj; simp only [↓reduceIte] at hx; exact Or.inl ⟨rfl, (Option.some.inj hx).symm⟩
        · simp only [hxj, ↓reduceIte] at hx; exact Or.inr ⟨hxj, hx⟩
      refine
        { freshInputs := fun x hx => by
            have hfx := hsim.freshInputs x hx
            have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
            refine ⟨?_, ?_, ?_, hfx.2.2.2.1, hfx.2.2.2.2⟩
            · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
            · simpa only [Function.update_of_ne hne] using hfx.2.1
            · simpa only [Function.update_of_ne hne] using hfx.2.2.1
          liveInv := fun x inpX hx => by
            rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
            · subst x; simpa only [Function.update_self] using hrep'
            · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
          allModelInv := fun x => by
            by_cases hxj : x = j
            · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
            · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
          modOuterBound := fun x => by
            by_cases hxj : x = j
            · subst hxj; simpa only [Function.update_self] using hmodB'
            · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
          frozenCert := hsim.frozenCert
          tokens :=
            { tokenOwnerInj := hsim.tokens.tokenOwnerInj
              modOwnerInj := hsim.tokens.modOwnerInj
              modDistinct := hsim.tokens.modDistinct
              disjointOwners := hsim.tokens.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm0 => by
                rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
                · subst x; rw [Function.update_self] at hm0
                  obtain ⟨pos, hpos⟩ := List.mem_iff_getElem?.mp hm0
                  obtain ⟨m0, hm0', hcp0, _, _⟩ := hmarkAt pos m hpos
                  obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn j s m0 live (List.mem_of_getElem? hm0')
                  exact ⟨x', hcp0 ▸ hdrawsSub _ hx'⟩
                · rw [Function.update_of_ne hne] at hm0
                  obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm0
                  exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := hsim.tokens.tokensLt
              modTokensLt := hsim.tokens.modTokensLt
              inputMarks := fun x inpX hx => by
                rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
                · subst x; rw [Function.update_self]
                  obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks j s live
                  refine ⟨hlen.trans hmarksLen.symm, fun pos tid m hcpP hmP => ?_,
                    fun pos cp mIn mOut a1 a2 a3 a4 mcp hmt => ?_⟩
                  · obtain ⟨m0, hm0, hcp0, htid0, _⟩ := hmarkAt pos m hmP
                    obtain ⟨h1, h2⟩ := hses pos tid m0 hcpP hm0
                    exact ⟨htid0.trans h1, fun c hc => (h2 c hc).trans hcp0.symm⟩
                  · obtain ⟨mIn0, hmIn0, hcpIn0, _, _⟩ := hmarkAt pos mIn a3
                    obtain ⟨mOut0, hmOut0, hcpOut0, _, _⟩ := hmarkAt (pos + 1) mOut a4
                    obtain ⟨h1, h2⟩ := hmodM pos cp mIn0 mOut0 a1 a2 hmIn0 hmOut0 mcp hmt
                    exact ⟨h1.trans hcpIn0.symm, h2.trans hcpOut0.symm⟩
                · rw [Function.update_of_ne hne]; exact hsim.tokens.inputMarks x inpX hx'
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx hmP hne htok => by
                rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hneX, hx'⟩
                · subst x; rw [Function.update_self] at hmP
                  obtain ⟨m0, hm0, hcp0, _, _⟩ := hmarkAt pos m hmP
                  exact hcp0 ▸ hsim.tokens.openMarkSessionDisjoint j s pos m0 tid cp live hm0 hne htok
                · rw [Function.update_of_ne hneX] at hmP
                  exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid cp hx' hmP hne htok
              openMarkModDisjoint := fun x inpX pos m mId mcp hx hmP htok => by
                rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hneX, hx'⟩
                · subst x; rw [Function.update_self] at hmP
                  obtain ⟨m0, hm0, hcp0, _, _⟩ := hmarkAt pos m hmP
                  exact hcp0 ▸ hsim.tokens.openMarkModDisjoint j s pos m0 mId mcp live hm0 htok
                · rw [Function.update_of_ne hneX] at hmP
                  exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mcp hx' hmP htok } }
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]
      by_cases hxj : x = j
      · subst x; simpa only [Function.update_self] using hsync'
      · simpa only [Function.update_of_ne hxj] using hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
          Function.update_self, Model.KM.toK, hkEnt, hkFail]
        exact ⟨trivial, id⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.enterRootView j idx nm imports mask exposeAll exposed, ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
    · refine
        { built := fun _ _ h => by cases h
          inspected := fun _ _ h => by cases h
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by
            by_cases hxj : x = j
            · subst x; rw [hmsJ, hmsPre.1 j s live]; exact meaningOfInput_le_of_arenasExtend hExtF
            · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
          otherInput := fun x hx => by
            have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
            exact hmsOther x hne
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm0
      by_cases hxj : x = j
      · subst x; rw [Function.update_self] at hm0
        obtain ⟨m0, hm0', _, _, hmean⟩ := hmarkAt pos m hm0
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m0 hm0'
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmean.trans hmj0, hcpj0⟩
      · rw [Function.update_of_ne hxj] at hm0
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm0
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]
      by_cases hxj : x = j
      · subst x; simp only [Function.update_self, Model.KM.toK, hkEnt, le_rfl, and_self]
      · rw [Function.update_of_ne hxj]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- `AcceptedSyncM6` after popping the top paired `(modInner, modOuter)` checkpoints by truncating
to `mOut.len` (shared by `rollbackModuleArtifact Ok` and owned `commitModuleArtifact Err`). -/
private theorem acceptedSyncM6_of_modRollback {k : Model.KM} {st : MultiProcess.SettledState}
    {mIn mOut : Model.Mark} {ms0 : List Model.Mark}
    {sv0 sv1 : MultiProcess.OpenCheckpoint × List (Model.Decl × Bool)} {restSv : List (MultiProcess.OpenCheckpoint × List (Model.Decl × Bool))}
    (hsync : AcceptedSyncM6 k st)
    (hkm : k.marks = mIn :: mOut :: ms0)
    (hdesc : (k.marks.map (·.len)).Pairwise (· ≥ ·))
    (hstSaved : st.saved = sv0 :: sv1 :: restSv) :
    AcceptedSyncM6
      { k with
        entries := k.entries.take mOut.len
        marks := ms0
        artifacts := k.artifactsAt mOut.artLen
        failed := false
        view := mOut.view
        masked := mOut.masked }
      ⟨sv1.2, restSv⟩ := by
  let k' : Model.KM :=
    { k with
      entries := k.entries.take mOut.len
      marks := ms0
      artifacts := k.artifactsAt mOut.artLen
      failed := false
      view := mOut.view
      masked := mOut.masked }
  obtain ⟨_, hsv1Decls, hsv1True, hmOutLe⟩ := hsync.savedAt 1 (by rw [hkm]; simp)
  have hsv1Eq : st.saved[1]'(hsync.savedLen ▸ (by rw [hkm]; simp)) = sv1 := by simp [hstSaved]
  have hmk1Eq : k.marks[1]'(by rw [hkm]; simp) = mOut := by simp [hkm]
  rw [hsv1Eq] at hsv1Decls hsv1True
  rw [hmk1Eq] at hsv1Decls hmOutLe
  have hcpK' : Model.checkedPrefix k'.toK.entries = k'.toK.entries := by
    simpa only [k', Model.KM.toK, List.map_take] using Leap.Statement.checkedPrefix_take hmOutLe
  have hsc : settledCount sv1.2 = sv1.2.length := Leap.Statement.settledCount_of_all hsv1True
  have hdecls' : sv1.2.map Prod.fst = k'.toK.entries.map (·.decl) := by
    simpa only [k', Model.KM.toK, List.map_take] using hsv1Decls
  have hlenSv1 : sv1.2.length = k'.toK.entries.length := by
    have := congrArg List.length hdecls'; simpa only [List.length_map] using this
  have hlenRest : restSv.length = ms0.length := by
    have := hsync.savedLen; rw [hstSaved, hkm] at this; simp only [List.length_cons] at this; omega
  have hmarksDesc : ∀ r (hr : r < ms0.length), (ms0[r]'hr).len ≤ mOut.len := by
    intro r hr
    rw [hkm] at hdesc
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hdesc).2).1 _
      (List.mem_map_of_mem (List.getElem_mem hr))
  refine
    { declsEq := hdecls'
      settledPrefix := fun idx p hp => by
        rw [hsc]
        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
          fun _ => hsv1True p (List.mem_of_getElem? hp)⟩
      settledLeChecked := by rw [hsc, hcpK', hlenSv1]
      savedLen := hlenRest
      savedAt := fun r hr => by
        have hr0 : r < ms0.length := by simpa only [k'] using hr
        have hr2 : r + 2 < k.marks.length := by rw [hkm]; simp only [List.length_cons]; omega
        obtain ⟨htag, htake, htrue, _⟩ := hsync.savedAt (r + 2) hr2
        have hleR : (ms0[r]'hr0).len ≤ mOut.len := hmarksDesc r hr0
        have hmkR : k.marks[r + 2]'hr2 = ms0[r]'hr0 := by simp [hkm]
        have hsvR : st.saved[r + 2]'(hsync.savedLen ▸ hr2) = restSv[r]'(hlenRest ▸ hr0) := by
          simp [hstSaved]
        rw [hmkR] at htag htake
        rw [hsvR] at htag htake htrue
        have htakeK' : k'.toK.entries.take (ms0[r]'hr0).len = k.toK.entries.take (ms0[r]'hr0).len := by
          simp only [k', Model.KM.toK, ← List.map_take, List.take_take, Nat.min_eq_left hleR]
        have hmOutLeLen : mOut.len ≤ k.entries.length := by
          have := hmOutLe.trans (Leap.Statement.checkedPrefix_length_le _)
          simpa only [Model.KM.toK, List.length_map] using this
        refine ⟨htag, ?_, htrue, ?_⟩
        · rw [htakeK']; exact htake
        · rw [hcpK']
          simp only [k', Model.KM.toK, List.length_map, List.length_take]
          omega }

/-- Simple-host single-step proof for `.rollbackModuleArtifact` (both `Ok ()` double-rollback
and `Err` unowned refusal). -/
private theorem dag_step_local_rollbackModule {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {cp : MultiProcess.ModuleTokenId}
    {ret : MultiProcess.CallReturn (.rollbackModuleArtifact j cp)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.rollbackModuleArtifact j cp, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.rollbackModuleArtifact j cp, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = MultiProcess.cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (huniqRoll : ∀ j₁ j₂ iid, (⟨.rollbackModuleArtifact j cp, ret⟩ : MultiProcess.Event).input? = some iid →
      MultiProcess.RollsBackTo tr i j₁ → MultiProcess.RollsBackTo tr i j₂ → j₁ = j₂) :
    DagStepPost F W ms ren k i tr ⟨.rollbackModuleArtifact j cp, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published hargs run replies _ leave =>
    rcases args with ⟨⟨s, mcp⟩⟩
    obtain ⟨live, hmodTok⟩ := hargs
    have hpost : post = (pre.updateInput j out).dropModToken cp := (Option.some.inj leave).symm
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      Layered.Host.simplePackM6] at run
    have hrun' := bodyRun_of_eval_nil run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hkind : s.transaction = some mcp.module.owner →
        ∃ mIn mOut ms0 smIn smOut srest,
          (kPre j).marks = mIn :: mOut :: ms0 ∧ (gPre j).marks = smIn :: smOut :: srest ∧
          mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication := by
      intro htx
      obtain ⟨mIn, mOut, ms0, smIn, smOut, srest, _, hkm, hgm, _, hmInK, hmOutK, h1, h2⟩ :=
        mod_tx_owner_implies_top_pair hFk hsim (hsync j) (hcp j) live hmodTok htx
      exact ⟨mIn, mOut, ms0, smIn, smOut, srest, hkm, hgm, hmInK, hmOutK, h1, h2⟩
    have hcall : parse.artifact.Input.rollback_module_artifact s mcp = .ok (ret, out) :=
      rollback_module_artifact_twin_src (hsim.liveInv j s live) (hsim.allModelInv j).1 hkind
        (by rw [List.append_nil]; exact Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne
      rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
        MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
        MultiProcess.setFn, ↓reduceIte]
    have hmodDrop : ∀ m c, ((pre.updateInput j out).dropModToken cp).modTokens m = some c →
        pre.modTokens m = some c := by
      intro m c hm
      simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
        MultiProcess.setFn] at hm
      by_cases hmc : m = cp
      · simp [hmc] at hm
      · simp only [hmc, ↓reduceIte] at hm; exact hm
    have hheldDrop : ∀ o, heldOwnersSimple ((pre.updateInput j out).dropModToken cp) o →
        heldOwnersSimple pre o := by
      intro o ho
      rcases ho with ⟨tid, c, ht, heq⟩ | ⟨m, mc, hm, heq⟩
      · exact .inl ⟨tid, c, ht, heq⟩
      · exact .inr ⟨m, mc, hmodDrop m mc hm, heq⟩
    cases ret with
    | Err e =>
      obtain ⟨_, _, _, herr⟩ := rollback_module_artifact_sim (blake3 := MultiProcess.blake3)
        (hsim.liveInv j s live) (hsim.allModelInv j).1 hkind hcall
      obtain ⟨_, houtEq⟩ := herr e rfl
      rw [houtEq] at hpost hmsJ hmodDrop hheldDrop
      have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.rollbackModuleArtifact j cp, .Err e⟩ (cpStackPre x) = cpStackPre x := by
        intro x; unfold MultiProcess.cpStep; split <;> rfl
      have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
        intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, MultiProcess.stepOwn]
        by_cases h : ¬ (some j = some x) <;> simp [h]
      have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
        intro j0 ⟨ev', hev', h⟩
        rw [hevAt] at hev'; cases Option.some.inj hev'
        rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
      refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hpost
        have hpreInp : ∀ x inpX, ((pre.updateInput j s).dropModToken cp).inputs x = some inpX →
            pre.inputs x = some inpX := by
          intro x inpX hx
          simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
            MultiProcess.setFn] at hx
          by_cases hxj : x = j
          · subst hxj; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact live
          · simp only [hxj, ↓reduceIte] at hx; exact hx
        refine
          { freshInputs := fun x hx => by
              have hfx := hsim.freshInputs x hx
              have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
              refine ⟨?_, hfx.2.1, hfx.2.2.1, hfx.2.2.2.1, hfx.2.2.2.2⟩
              simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                MultiProcess.setFn, hne, ↓reduceIte]
              exact hfx.1
            liveInv := fun x inpX hx => hsim.liveInv x inpX (hpreInp x inpX hx)
            allModelInv := hsim.allModelInv
            modOuterBound := hsim.modOuterBound
            frozenCert := hsim.frozenCert
            tokens :=
              { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                modOwnerInj := fun m₁ m₂ c₁ c₂ h1 h2 =>
                  hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ (hmodDrop m₁ c₁ h1) (hmodDrop m₂ c₂ h2)
                modDistinct := fun m c h => hsim.tokens.modDistinct m c (hmodDrop m c h)
                disjointOwners := fun t c m mc ht hm =>
                  hsim.tokens.disjointOwners t c m mc ht (hmodDrop m mc hm)
                heldDrawn := fun o ho => by
                  obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (hheldDrop o ho)
                  exact ⟨x, hdrawsSub _ hx⟩
                markDrawn := fun x inpX m hx hm => by
                  obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m (hpreInp x inpX hx) hm
                  exact ⟨x', hdrawsSub _ hx'⟩
                ctrDrawn := fun x =>
                  (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                tokensLt := hsim.tokens.tokensLt
                modTokensLt := fun m mc hm => hsim.tokens.modTokensLt m mc (hmodDrop m mc hm)
                inputMarks := fun x inpX hx => by
                  obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX (hpreInp x inpX hx)
                  exact ⟨h1, h2, fun pos cp0 mIn mOut a1 a2 a3 a4 mcp0 hm =>
                    h3 pos cp0 mIn mOut a1 a2 a3 a4 mcp0 (hmodDrop cp0 mcp0 hm)⟩
                openMarkSessionDisjoint := fun x inpX pos m tid c hx =>
                  hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c (hpreInp x inpX hx)
                openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok =>
                  hsim.tokens.openMarkModDisjoint x inpX pos m mId mc (hpreInp x inpX hx) hm
                    (hmodDrop mId mc htok) } }
      · intro x; exact (hcpEq x).symm
      · intro x; rw [hrenEq, haccEq x]; exact hsync x
      · intro x; unfold ModelEventSimM6; split
        · rfl
        · exact ⟨rfl, id⟩
      · refine
          { built := fun _ _ h => by cases h
            inspected := fun _ _ h => by cases h
            named := fun _ _ _ h => by cases h
            kept := fun x _ => by
              by_cases hxj : x = j
              · subst x; rw [hmsJ, hmsPre.1 j s live]; exact HandleInterp.le_refl _
              · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
            otherInput := fun x hx => by
              have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
              exact hmsOther x hne
            restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
            declared := fun _ _ h => by cases h
            thawInherits := fun _ _ _ _ _ h => by cases h
            loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
      · intro x pos m hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
      · intro fid fr hfr
        rw [hrenEq]
        obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
          hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.dropModToken,
            Layered.Host.SimpleStateM6.updateInput] using hfr)
        exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
      · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
      · intro _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
    | Ok u =>
      cases u
      -- Extract the two sequential `rollback` calls and ownership via `Module` helpers
      obtain ⟨s2, hrb1, hcall2⟩ : ∃ s2,
          parse.transaction.Input.rollback s mcp.module = .ok (.Ok (), s2) ∧
          parse.transaction.Input.rollback s2 mcp.publication = .ok (.Ok (), out) := by
        rcases ModuleRollbackProof.rollback_module_calls hcall with ⟨_, h, _⟩ | h
        · cases h
        · exact h
      have htx : s.transaction = some mcp.module.owner :=
        (ModuleRollbackProof.rollback_ok_iff_owner hrb1).mp rfl
      obtain ⟨mIn, mOut, ms0, smIn, smOut, srest, cpRest, hkm, hgm, hcpList, hmInK, hmOutK, hsmInCp, hsmOutCp⟩ :=
        mod_tx_owner_implies_top_pair hFk hsim (hsync j) (hcp j) live hmodTok htx
      obtain ⟨_, hExtFwd, hExtBwd, g', hg'Marks, hrep'⟩ :=
        rollback_module_artifact_exact (blake3 := MultiProcess.blake3) (hsim.liveInv j s live) (hsim.allModelInv j).1
          hkm hgm hmInK hmOutK hsmInCp hsmOutCp hrb1 hcall2
      let k' : Model.KM :=
        { kPre j with
          entries := (kPre j).entries.take mOut.len
          marks := ms0
          artifacts := (kPre j).artifactsAt mOut.artLen
          failed := false
          view := mOut.view
          masked := mOut.masked }
      have hstepK : Model.KM.Step MultiProcess.blake3 (kPre j) .rollbackModule .ok k' :=
        Model.KM.Step.rollbackModule hkm hmInK hmOutK
      have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
      have hquot' : QuotEqNameM6 k' := fun e he =>
        (hsim.allModelInv j).2.1 e (List.mem_of_mem_take he)
      have hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' :=
        (hsim.allModelInv j).2.2.of_truncate (hsim.allModelInv j).1
          (by rw [hkm]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hmodB' : ModOuterBoundsArtifacts k' := by
        intro m hm hk p hp
        have hm0 : m ∈ (kPre j).marks := by rw [hkm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
        have hp0 : p ∈ (kPre j).artifacts := List.mem_of_mem_drop hp
        exact hsim.modOuterBound j m hm0 hk p hp0
      have hmeanEq : meaningOfInput out = meaningOfInput smOut.inpC :=
        meaningOfInput_eq_of_mutual_arenasExtend hExtBwd hExtFwd
      have hcpPost : ∀ x, MultiProcess.cpStep x ⟨.rollbackModuleArtifact j cp, .Ok ()⟩ (cpStackPre x) =
          Function.update cpStackPre j cpRest x := by
        intro x
        by_cases hxj : x = j
        · subst x
          simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
            hcpList, Function.update_self, and_self]
        · have hne' : ¬ (MultiProcess.Event.input? ⟨.rollbackModuleArtifact j cp, .Ok ()⟩ = some x) := by
            simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
          simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
      -- Unpack `st.saved` at `j` from `acceptedDagState_saved`
      have hsavedMap : (MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst =
          .modInner cp :: .modOuter cp :: cpRest := by
        rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp j, hcpList]
      cases hstSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
      | nil => rw [hstSaved] at hsavedMap; cases hsavedMap
      | cons sv0 restSv1 =>
        cases restSv1 with
        | nil => simp [hstSaved] at hsavedMap
        | cons sv1 restSv =>
          rw [hstSaved] at hsavedMap
          simp only [List.map_cons, List.cons.injEq] at hsavedMap
          obtain ⟨hsv0Fst, hsv1Fst, hrestSvMap⟩ := hsavedMap
          have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = ⟨sv1.2, restSv⟩ := by
            conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
              ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn, hstSaved]
            rcases sv0 with ⟨a0, b0⟩; rcases sv1 with ⟨a1, b1⟩
            dsimp only at hsv0Fst hsv1Fst
            rw [hsv0Fst, hsv1Fst]
            simp
          have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
              MultiProcess.settledDeclsState F W ms ren k i x := by
            intro x hne
            conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
              ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
          have hsync' : AcceptedSyncM6 k' ⟨sv1.2, restSv⟩ := by
            have hdesc : ((kPre j).marks.map (·.len)).Pairwise (· ≥ ·) := by
              have hl := hsim.liveInv j s live
              cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
              · exact hl.marks.model.markDesc
              · exact hl.marks.model.markDesc
            exact acceptedSyncM6_of_modRollback (hsync j) hkm hdesc hstSaved
          have hisRoll : MultiProcess.IsRollbackAt tr i :=
            ⟨_, hevAt, Or.inr (Or.inl ⟨j, cp, rfl⟩)⟩
          refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g',
            Function.update cpStackPre j cpRest, ctrPre, fmPre, fmsPre,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · subst hpost
            have hpreInp : ∀ x inpX, ((pre.updateInput j out).dropModToken cp).inputs x = some inpX →
                (x = j ∧ inpX = out) ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
              intro x inpX hx
              simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                MultiProcess.setFn] at hx
              by_cases hxj : x = j
              · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
              · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
            refine
              { freshInputs := fun x hx => by
                  have hfx := hsim.freshInputs x hx
                  have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
                  refine ⟨?_, ?_, ?_, ?_, hfx.2.2.2.2⟩
                  · simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                      MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
                liveInv := fun x inpX hx => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                  · simpa only [Function.update_self, k', Bool.false_eq_true, ↓reduceIte] using hrep'
                  · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
                allModelInv := fun x => by
                  by_cases hxj : x = j
                  · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
                  · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
                modOuterBound := fun x => by
                  by_cases hxj : x = j
                  · subst hxj; simpa only [Function.update_self] using hmodB'
                  · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
                frozenCert := hsim.frozenCert
                tokens :=
                  { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                    modOwnerInj := fun m₁ m₂ c₁ c₂ h1 h2 =>
                      hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ (hmodDrop m₁ c₁ h1) (hmodDrop m₂ c₂ h2)
                    modDistinct := fun m c h => hsim.tokens.modDistinct m c (hmodDrop m c h)
                    disjointOwners := fun t c m mc ht hm =>
                      hsim.tokens.disjointOwners t c m mc ht (hmodDrop m mc hm)
                    heldDrawn := fun o ho => by
                      obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (hheldDrop o ho)
                      exact ⟨x, hdrawsSub _ hx⟩
                    markDrawn := fun x inpX m hx hm => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                      · rw [Function.update_self, hg'Marks] at hm
                        have hm0 : m ∈ (gPre x).marks := by
                          rw [hgm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s m live hm0
                        exact ⟨x', hdrawsSub _ hx'⟩
                      · rw [Function.update_of_ne hne] at hm
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                        exact ⟨x', hdrawsSub _ hx'⟩
                    ctrDrawn := fun x =>
                      (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                    tokensLt := hsim.tokens.tokensLt
                    modTokensLt := fun m mc hm => hsim.tokens.modTokensLt m mc (hmodDrop m mc hm)
                    inputMarks := fun x inpX hx => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                      · obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks x s live
                        rw [Function.update_self, Function.update_self, hg'Marks]
                        refine ⟨?_, ?_, ?_⟩
                        · rw [hcpList, hgm] at hlen; simp only [List.length_cons] at hlen; omega
                        · intro pos tid m hcpP hmP
                          exact hses (pos + 2) tid m (by rw [hcpList]; exact hcpP) (by rw [hgm]; exact hmP)
                        · intro pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0
                          exact hmodM (pos + 2) cp0 mIn0 mOut0 (by rw [hcpList]; exact a1)
                            (by rw [hcpList]; exact a2) (by rw [hgm]; exact a3) (by rw [hgm]; exact a4)
                            mcp0 (hmodDrop cp0 mcp0 hm0)
                      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                        obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX hx'
                        exact ⟨h1, h2, fun pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0 =>
                          h3 pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 (hmodDrop cp0 mcp0 hm0)⟩
                    openMarkSessionDisjoint := fun x inpX pos m tid c hx hm hne htok => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                      · rw [Function.update_self, hg'Marks] at hm
                        rw [Function.update_self] at hne
                        exact hsim.tokens.openMarkSessionDisjoint x s (pos + 2) m tid c live
                          (by rw [hgm]; exact hm) (by rw [hcpList]; exact hne) htok
                      · rw [Function.update_of_ne hneX] at hm hne
                        exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c hx' hm hne htok
                    openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                      · rw [Function.update_self, hg'Marks] at hm
                        rw [Function.update_self]
                        simpa only [hcpList, List.getElem?_cons_succ] using
                          hsim.tokens.openMarkModDisjoint x s (pos + 2) m mId mc live
                            (by rw [hgm]; exact hm) (hmodDrop mId mc htok)
                      · rw [Function.update_of_ne hneX] at hm ⊢
                        exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm
                          (hmodDrop mId mc htok) } }
          · intro x; exact (hcpPost x).symm
          · intro x; rw [hrenEq]
            by_cases hxj : x = j
            · subst x; rw [Function.update_self, haccJ]; exact hsync'
            · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
          · intro x; unfold ModelEventSimM6
            by_cases hxj : x = j
            · subst x; simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput]
            · have hne' : ¬ (MultiProcess.Event.input? ⟨.rollbackModuleArtifact j cp, .Ok ()⟩ = some x) := by
                simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
              simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
          · refine
              { built := fun _ _ h => by cases h
                inspected := fun _ _ h => by cases h
                named := fun _ _ _ h => by cases h
                kept := fun x hx => by
                  by_cases hxj : x = j
                  · subst x
                    rcases hx with hne | hnoR
                    · exact absurd (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput]) hne
                    · exact absurd hisRoll hnoR
                  · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                otherInput := fun x hx => by
                  have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
                  exact hmsOther x hne
                restored := fun j0 iid hinp hroll0 => by
                  have hxj : iid = j := Option.some.inj (by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp.symm)
                  subst iid
                  obtain ⟨j1, hj1, hm1, hcp1⟩ := hmarks j 1 smOut (by rw [hgm]; rfl)
                  rw [hcpList] at hcp1
                  obtain ⟨M1, htr1⟩ := hcp1
                  have hroll1 : MultiProcess.RollsBackTo tr i j1 :=
                    ⟨_, hevAt, Or.inr ⟨j, cp, M1, Or.inl rfl, htr1⟩⟩
                  have hjEq : j0 = j1 := huniqRoll j0 j1 j hinp hroll0 hroll1
                  subst hjEq
                  rw [hmsJ, hmeanEq, hm1]
                declared := fun _ _ h => by cases h
                thawInherits := fun _ _ _ _ _ h => by cases h
                loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
          · intro x pos m hm
            by_cases hxj : x = j
            · subst x
              rw [Function.update_self, hg'Marks] at hm
              rw [Function.update_self]
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j (pos + 2) m (by rw [hgm]; exact hm)
              rw [hcpList] at hcpj0
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
            · rw [Function.update_of_ne hxj] at hm ⊢
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · intro fid fr hfr
            rw [hrenEq]
            obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
              hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.dropModToken,
                Layered.Host.SimpleStateM6.updateInput] using hfr)
            exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
          · intro x hx; rw [hrenEq]
            by_cases hxj : x = j
            · subst x
              rcases hx with hne | hnoR
              · exact absurd (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput]) hne
              · exact absurd hisRoll hnoR
            · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
          · intro _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step proof for `.beginModuleArtifact` (both `Ok mid` opening the paired
`(modInner, modOuter)` checkpoints and `Err` refusal across all three refusal exits / poisoned input). -/
private theorem dag_step_local_beginModule {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {arg : MultiProcess.AbiModuleArg}
    {ret : MultiProcess.CallReturn (.beginModuleArtifact j arg)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.beginModuleArtifact j arg, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.beginModuleArtifact j arg, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hlt : CpStackTokensLt pre cpStackPre) :
    DagStepPost F W ms ren k i tr ⟨.beginModuleArtifact j arg, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, ⟨rawMod, hat⟩⟩⟩
    dsimp only [Layered.Host.simpleArgsAtM6] at live
    rcases out with ⟨s', raw⟩
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      Layered.Host.simplePackM6] at run
    have hrun' := bodyRun_of_eval_nil run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    cases ret with
    | Err e =>
      cases raw with
      | Ok _ => simp [Layered.Host.simpleLeaveStateM6] at leave
      | Err e' =>
        simp only [Layered.Host.simpleLeaveStateM6] at leave
        split at leave
        · rename_i heq; subst heq
          have hpost : post = pre.updateInput j s' := (Option.some.inj leave).symm
          have herrCore : ∃ k' g',
              Model.KM.Inv k' ∧ QuotEqNameM6 k' ∧
              Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
              ModOuterBoundsArtifacts k' ∧
              AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k i j) ∧
              (k'.toK.entries = (kPre j).toK.entries ∨ k'.toK.entries = (kPre j).flushed.toK.entries) ∧
              ((kPre j).failed = true → k'.failed = true ∧ k'.toK.entries = (kPre j).toK.entries) ∧
              (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
                k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) ∧
              ArenasExtend s s' ∧
              (g'.marks = (gPre j).marks ∨ g'.marks = (gPre j).marks.map EnterViewProof.clearMarkDeps) ∧
              (if k'.failed then RepMFailed s' k' g' (ctrPre j) else RepM s' k' g' (ctrPre j)) := by
            have hl := hsim.liveInv j s live
            cases hf : (kPre j).failed with
            | true =>
              simp only [hf, ↓reduceIte] at hl
              have ⟨_, hs'Eq⟩ := begin_module_artifact_failed_twin hl.failed.1 hrun'
              rw [hs'Eq]
              exact ⟨kPre j, gPre j, (hsim.allModelInv j).1, (hsim.allModelInv j).2.1,
                (hsim.allModelInv j).2.2, hsim.modOuterBound j, hsync j,
                .inl rfl, fun _ => ⟨hf, rfl⟩, rfl, ArenasExtend.refl s, .inl rfl,
                by simpa only [hf, ↓reduceIte] using hl⟩
            | false =>
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
              obtain ⟨M, hmod⟩ := denotesModuleArg_of_atABI hl hat
              obtain ⟨k', g', ctr', _, hExt, _, herr⟩ :=
                begin_module_artifact_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 hmod
                  (hsim.tokens.ctrDrawn j) replies hrun'
              obtain ⟨hctrEq, hgm, hstepK, hokRep, hfailRep⟩ := herr e rfl
              subst hctrEq
              have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
              have hrep' : if k'.failed then RepMFailed s' k' g' (ctrPre j) else RepM s' k' g' (ctrPre j) := by
                cases hkf : k'.failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · exact hokRep hkf
                · exact hfailRep hkf
              cases hstepK with
              | beginModuleRefusedBefore =>
                exact ⟨kPre j, g', hinv', (hsim.allModelInv j).2.1, (hsim.allModelInv j).2.2, hsim.modOuterBound j,
                  hsync j, .inl rfl, (fun h => nomatch h), rfl, hExt, hgm, hrep'⟩
              | beginModuleRefusedInFlush =>
                have hsyncF : AcceptedSyncM6 { kPre j with failed := true } (MultiProcess.settledDeclsState F W ms ren k i j) :=
                  ⟨(hsync j).declsEq, (hsync j).settledPrefix, (hsync j).settledLeChecked,
                    (hsync j).savedLen, (hsync j).savedAt⟩
                exact ⟨{ kPre j with failed := true }, g', hinv', (hsim.allModelInv j).2.1, (hsim.allModelInv j).2.2,
                  hsim.modOuterBound j, hsyncF, .inl rfl, (fun h => nomatch h),
                  rfl, hExt, hgm, hrep'⟩
              | beginModuleRefusedAfter _ _ =>
                have hquotFl : QuotEqNameM6 (kPre j).flushed := by
                  intro e0 he0
                  simp only [Model.KM.flushed, List.mem_map] at he0
                  obtain ⟨e1, he1, rfl⟩ := he0
                  exact (hsim.allModelInv j).2.1 e1 he1
                have htakeFl : (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
                    (kPre j).flushed.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) := by
                  rw [Model.KM.toK_flushed]
                  exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
                exact ⟨(kPre j).flushed, g', hinv', hquotFl, (hsim.allModelInv j).2.2.of_flushed,
                  hsim.modOuterBound j, acceptedSyncM6_of_flushed (hsync j), .inr rfl,
                  (fun h => nomatch h), htakeFl, hExt, hgm, hrep'⟩
          obtain ⟨k', g', hinv', hquot', hcert', hmodB', hsync', hentDisj, hfailPres, htakeEq, hExt, hgm, hrep'⟩ :=
            herrCore
          have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.beginModuleArtifact j arg, .Err e⟩ (cpStackPre x) = cpStackPre x := by
            intro x; unfold MultiProcess.cpStep; split <;> rfl
          have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
            intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, MultiProcess.stepOwn]
            by_cases h : ¬ (some j = some x) <;> simp [h]
          have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
            intro x hne; rw [hmsPost, hpost]
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
            cases hx : pre.inputs x with
            | none => rfl
            | some inpX => exact (hmsPre.1 x inpX hx).symm
          have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
            rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
          have hgMarkAt : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
              ∃ m0 : SavedMark, (gPre j).marks[pos]? = some m0 ∧ m.cp = m0.cp ∧ m.tokenId = m0.tokenId ∧
                meaningOfInput m.inpC = meaningOfInput m0.inpC := by
            intro pos m hm
            rcases hgm with hEq | hMap
            · rw [hEq] at hm; exact ⟨m, hm, rfl, rfl, rfl⟩
            · rw [hMap, List.getElem?_map] at hm
              cases h0 : (gPre j).marks[pos]? with
              | none => simp [h0] at hm
              | some m0 =>
                simp only [h0, Option.map_some, Option.some.injEq] at hm
                subst hm; exact ⟨m0, rfl, rfl, rfl, clearMarkDeps_meaning m0⟩
          have hgMarkLen : g'.marks.length = (gPre j).marks.length := by
            rcases hgm with hEq | hMap
            · rw [hEq]
            · rw [hMap, List.length_map]
          refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g', cpStackPre, ctrPre,
            fmPre, fmsPre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · subst hpost
            have hpreInp : ∀ x inpX, (pre.updateInput j s').inputs x = some inpX →
                (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
              intro x inpX hx
              simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
              by_cases hxj : x = j
              · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
              · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
            refine
              { freshInputs := fun x hx => by
                  have hfx := hsim.freshInputs x hx
                  have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
                  refine ⟨?_, ?_, ?_, hfx.2.2.2.1, hfx.2.2.2.2⟩
                  · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                liveInv := fun x inpX hx => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                  · simpa only [Function.update_self] using hrep'
                  · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
                allModelInv := fun x => by
                  by_cases hxj : x = j
                  · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
                  · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
                modOuterBound := fun x => by
                  by_cases hxj : x = j
                  · subst hxj; simpa only [Function.update_self] using hmodB'
                  · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
                frozenCert := hsim.frozenCert
                tokens :=
                  { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                    modOwnerInj := hsim.tokens.modOwnerInj
                    modDistinct := hsim.tokens.modDistinct
                    disjointOwners := hsim.tokens.disjointOwners
                    heldDrawn := fun o ho => by
                      obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
                    markDrawn := fun x inpX m hx hm => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                      · rw [Function.update_self] at hm
                        obtain ⟨pos, hpos⟩ := List.mem_iff_getElem?.mp hm
                        obtain ⟨m0, hm0, hcp0, _, _⟩ := hgMarkAt pos m hpos
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s m0 live (List.mem_of_getElem? hm0)
                        exact ⟨x', hcp0 ▸ hdrawsSub _ hx'⟩
                      · rw [Function.update_of_ne hne] at hm
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                        exact ⟨x', hdrawsSub _ hx'⟩
                    ctrDrawn := fun x =>
                      (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                    tokensLt := hsim.tokens.tokensLt
                    modTokensLt := hsim.tokens.modTokensLt
                    inputMarks := fun x inpX hx => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                      · rw [Function.update_self]
                        obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks x s live
                        refine ⟨by rw [hgMarkLen]; exact hlen, ?_, ?_⟩
                        · intro pos tid m hcpP hmP
                          obtain ⟨m0, hm0, hcp0, htid0, _⟩ := hgMarkAt pos m hmP
                          obtain ⟨htid, hcpEq0⟩ := hses pos tid m0 hcpP hm0
                          exact ⟨htid0.trans htid, fun cp0 h0 => (hcpEq0 cp0 h0).trans hcp0.symm⟩
                        · intro pos cp0 mIn mOut a1 a2 hmIn hmOut mcp0 hm0
                          obtain ⟨mIn0, hIn0, hcpIn0, _, _⟩ := hgMarkAt pos mIn hmIn
                          obtain ⟨mOut0, hOut0, hcpOut0, _, _⟩ := hgMarkAt (pos + 1) mOut hmOut
                          obtain ⟨he1, he2⟩ := hmodM pos cp0 mIn0 mOut0 a1 a2 hIn0 hOut0 mcp0 hm0
                          exact ⟨he1.trans hcpIn0.symm, he2.trans hcpOut0.symm⟩
                      · rw [Function.update_of_ne hne]; exact hsim.tokens.inputMarks x inpX hx'
                    openMarkSessionDisjoint := fun x inpX pos m tid cp0 hx hm hne htok => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                      · rw [Function.update_self] at hm
                        obtain ⟨m0, hm0, hcp0, _, _⟩ := hgMarkAt pos m hm
                        rw [hcp0]; exact hsim.tokens.openMarkSessionDisjoint x s pos m0 tid cp0 live hm0 hne htok
                      · rw [Function.update_of_ne hneX] at hm
                        exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid cp0 hx' hm hne htok
                    openMarkModDisjoint := fun x inpX pos m mId mcp0 hx hm htok => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                      · rw [Function.update_self] at hm
                        obtain ⟨m0, hm0, hcp0, _, _⟩ := hgMarkAt pos m hm
                        rw [hcp0]; exact hsim.tokens.openMarkModDisjoint x s pos m0 mId mcp0 live hm0 htok
                      · rw [Function.update_of_ne hneX] at hm
                        exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mcp0 hx' hm htok } }
          · intro x; exact (hcpEq x).symm
          · intro x; rw [hrenEq, haccEq x]
            by_cases hxj : x = j
            · subst x; simpa only [Function.update_self] using hsync'
            · simpa only [Function.update_of_ne hxj] using hsync x
          · intro x; unfold ModelEventSimM6
            by_cases hxj : x = j
            · subst x
              simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
                Function.update_self]
              exact ⟨hentDisj, hfailPres⟩
            · have hne' : ¬ (MultiProcess.Event.input? ⟨.beginModuleArtifact j arg, .Err e⟩ = some x) := by
                simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
              simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
          · refine
              { built := fun _ _ h => by cases h
                inspected := fun _ _ h => by cases h
                named := fun _ _ _ h => by cases h
                kept := fun x _ => by
                  by_cases hxj : x = j
                  · subst x; rw [hmsJ, hmsPre.1 j s live]; exact meaningOfInput_le_of_arenasExtend hExt
                  · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                otherInput := fun x hx => by
                  have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
                  exact hmsOther x hne
                restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                declared := fun _ _ h => by cases h
                thawInherits := fun _ _ _ _ _ h => by cases h
                loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
          · intro x pos m hm
            by_cases hxj : x = j
            · subst x; rw [Function.update_self] at hm
              obtain ⟨m0, hm0, _, _, hinp0⟩ := hgMarkAt pos m hm
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m0 hm0
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hinp0.trans hmj0, hcpj0⟩
            · rw [Function.update_of_ne hxj] at hm
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · intro fid fr hfr
            rw [hrenEq]
            obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
              hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
            exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
          · intro x _; rw [hrenEq, haccEq x]
            by_cases hxj : x = j
            · subst x; rw [Function.update_self]; exact ⟨le_rfl, htakeEq⟩
            · rw [Function.update_of_ne hxj]; exact ⟨le_rfl, rfl⟩
          · intro _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h
        · cases leave
    | Ok mid =>
      cases raw with
      | Err _ => simp [Layered.Host.simpleLeaveStateM6] at leave
      | Ok mcp =>
        simp only [Layered.Host.simpleLeaveStateM6] at leave
        split at leave
        · rename_i hmidEq; subst hmidEq
          have hpost : post = (pre.updateInput j s').allocModToken mcp := (Option.some.inj leave).symm
          have hnotFailed : (kPre j).failed = false := by
            have hl := hsim.liveInv j s live
            cases hf : (kPre j).failed with
            | false => rfl
            | true =>
              simp only [hf, ↓reduceIte] at hl
              have ⟨⟨e, he⟩, _⟩ := begin_module_artifact_failed_twin hl.failed.1 hrun'
              cases he
          have hrep : RepM s (kPre j) (gPre j) (ctrPre j) := by
            have hl := hsim.liveInv j s live
            simpa only [hnotFailed, Bool.false_eq_true, ↓reduceIte] using hl
          obtain ⟨M, hmod⟩ := denotesModuleArg_of_atABI hrep hat
          obtain ⟨k', g', ctr', _, hExt, hok, _⟩ :=
            begin_module_artifact_sim (blake3 := MultiProcess.blake3) hrep (hsim.allModelInv j).1 hmod
              (hsim.tokens.ctrDrawn j) replies hrun'
          obtain ⟨hfreshOut, hfreshIn, hltOwn, hinOut, hinIn, hctr'Eq,
            ⟨smIn, smOut, hg'Marks, hsmInCp, hsmOutCp, hExtOutF, hExtOutB, hExtInF, hExtInB⟩,
            hstepK, hrep'⟩ := hok mcp rfl
          have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
          cases hstepK with
          | beginModule hfail0 hroot0 hview0 hnoUn0 himp0 hmask0 hfl0 =>
            let kNew : Model.KM :=
              { (kPre j).flushed with
                marks := ⟨(kPre j).entries.length, (kPre j).artifacts.length, .modInner,
                            (kPre j).view, (kPre j).masked⟩ ::
                         ⟨(kPre j).entries.length, (kPre j).artifacts.length, .modOuter,
                            (kPre j).view, (kPre j).masked⟩ :: (kPre j).marks
                view := some ⟨M.index, Model.closureOf (kPre j) M, false⟩
                masked := Model.maskOf (kPre j).flushed M.partialAxioms }
            have hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) kNew :=
              (hsim.allModelInv j).2.2.of_flushed
            have hquot' : QuotEqNameM6 kNew := by
              intro e0 he0
              simp only [kNew, Model.KM.flushed, List.mem_map] at he0
              obtain ⟨e1, he1, rfl⟩ := he0
              exact (hsim.allModelInv j).2.1 e1 he1
            have hmodB' : ModOuterBoundsArtifacts kNew := by
              intro m hm hk p hp
              simp only [kNew, Model.KM.flushed, List.mem_cons] at hm hp
              rcases hm with rfl | rfl | hm0
              · cases hk
              · exact (hsim.allModelInv j).1.artifactsMono.2 p hp
              · exact hsim.modOuterBound j m hm0 hk p hp
            have hmeanOut : meaningOfInput smOut.inpC = ms k i j := by
              rw [hmsPre.1 j s live]
              exact meaningOfInput_eq_of_mutual_arenasExtend hExtOutB hExtOutF
            have hmeanIn : meaningOfInput smIn.inpC = ms k i j := by
              rw [hmsPre.1 j s live]
              exact meaningOfInput_eq_of_mutual_arenasExtend hExtInB hExtInF
            let cpJ' : List MultiProcess.OpenCheckpoint := .modInner pre.nextModToken :: .modOuter pre.nextModToken :: cpStackPre j
            have hcpPost : ∀ x, MultiProcess.cpStep x ⟨.beginModuleArtifact j arg, .Ok pre.nextModToken⟩ (cpStackPre x) =
                Function.update cpStackPre j cpJ' x := by
              intro x
              by_cases hxj : x = j
              · subst x; simp [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, cpJ']
              · have hne' : ¬ (MultiProcess.Event.input? ⟨.beginModuleArtifact j arg, .Ok pre.nextModToken⟩ = some x) := by
                  simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
            have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j =
                let st := (MultiProcess.settledDeclsState F W ms ren k i j).settle
                { st with saved := (.modInner pre.nextModToken, st.decls) ::
                    (.modOuter pre.nextModToken, st.decls) :: st.saved } := by
              conv_lhs => rw [MultiProcess.settledDeclsState]
              simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
                ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
            have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
                MultiProcess.settledDeclsState F W ms ren k i x := by
              intro x hne
              conv_lhs => rw [MultiProcess.settledDeclsState]
              simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
                ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
            have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
              intro x hne; rw [hmsPost, hpost]
              simp only [Layered.Host.SimpleStateM6.allocModToken, Layered.Host.SimpleStateM6.updateInput,
                MultiProcess.setFn, hne, ↓reduceIte]
              cases hx : pre.inputs x with
              | none => rfl
              | some inpX => exact (hmsPre.1 x inpX hx).symm
            have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
              rw [hmsPost, hpost]
              simp only [Layered.Host.SimpleStateM6.allocModToken, Layered.Host.SimpleStateM6.updateInput,
                MultiProcess.setFn, ↓reduceIte]
            have hsync' : AcceptedSyncM6 kNew (MultiProcess.settledDeclsState F W ms ren k (i + 1) j) := by
              rw [haccJ]
              have hs0 := hsync j
              have hallChecked : ∀ e ∈ kNew.toK.entries, e.checked = true := by
                intro e he
                simp only [kNew, Model.KM.toK, Model.KM.flushed, List.mem_map] at he
                obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := he; rfl
              have hcpNew : Model.checkedPrefix kNew.toK.entries = kNew.toK.entries :=
                Leap.Statement.takeWhile_eq_self_of_all hallChecked
              have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
                intro p hp
                simp only [MultiProcess.SettledState.settle, List.mem_map] at hp
                obtain ⟨_, _, rfl⟩ := hp; rfl
              have hsc : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
                  (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.length :=
                Leap.Statement.settledCount_of_all hallTrue
              have hdecls' : (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.map Prod.fst =
                  kNew.toK.entries.map (·.decl) := by
                simpa only [kNew, MultiProcess.SettledState.settle, Model.KM.toK, Model.KM.flushed,
                  List.map_map, Function.comp_def] using hs0.declsEq
              have hlenNew : (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.length =
                  kNew.toK.entries.length := by
                have := congrArg List.length hdecls'; simpa only [List.length_map] using this
              have hlenKNew : kNew.toK.entries.length = (kPre j).entries.length := by
                simp [kNew, Model.KM.toK, Model.KM.flushed]
              refine
                { declsEq := hdecls'
                  settledPrefix := fun idx p hp => by
                    rw [hsc]
                    exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
                      fun _ => hallTrue p (List.mem_of_getElem? hp)⟩
                  settledLeChecked := by rw [hsc, hcpNew, hlenNew]
                  savedLen := by simp [kNew, MultiProcess.SettledState.settle, hs0.savedLen]
                  savedAt := fun r hr => by
                    match r with
                    | 0 =>
                      refine ⟨trivial, ?_, hallTrue, ?_⟩
                      · change (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.map Prod.fst =
                            (kNew.toK.entries.take (kPre j).entries.length).map (·.decl)
                        rw [List.take_of_length_le (by rw [hlenKNew])]; exact hdecls'
                      · simp [kNew, hcpNew, hlenKNew]
                    | 1 =>
                      refine ⟨trivial, ?_, hallTrue, ?_⟩
                      · change (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.map Prod.fst =
                            (kNew.toK.entries.take (kPre j).entries.length).map (·.decl)
                        rw [List.take_of_length_le (by rw [hlenKNew])]; exact hdecls'
                      · simp [kNew, hcpNew, hlenKNew]
                    | r + 2 =>
                      have hr0 : r < (kPre j).marks.length := by
                        simp only [kNew, List.length_cons] at hr; omega
                      obtain ⟨htag, htake, htrue, hle⟩ := hs0.savedAt r hr0
                      have htakeFl : kNew.toK.entries.take ((kPre j).marks[r]'hr0).len =
                          (kPre j).toK.entries.take ((kPre j).marks[r]'hr0).len := by
                        change (kPre j).flushed.toK.entries.take _ = _
                        rw [Model.KM.toK_flushed]
                        exact Leap.Statement.flushed_take_of_le hle
                      refine ⟨htag, ?_, htrue, ?_⟩
                      · change ((MultiProcess.settledDeclsState F W ms ren k i j).saved[r]'(hs0.savedLen ▸ hr0)).2.map Prod.fst =
                            (kNew.toK.entries.take ((kPre j).marks[r]'hr0).len).map (·.decl)
                        rw [htakeFl]; exact htake
                      · rw [hcpNew, hlenKNew]
                        have := hle.trans (Leap.Statement.checkedPrefix_length_le _)
                        simpa only [kNew, List.getElem_cons_succ, Model.KM.toK, List.length_map] using this }
            have hnotHeldOut : ∀ o, heldOwnersSimple pre o → o ≠ mcp.publication.owner := by
              intro o ho heq; subst heq
              obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn mcp.publication.owner ho
              exact hfreshOut.2.1 (x, mcp.publication.owner) hx rfl
            have hnotHeldIn : ∀ o, heldOwnersSimple pre o → o ≠ mcp.module.owner := by
              intro o ho heq; subst heq
              obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn mcp.module.owner ho
              exact hfreshIn.2.1 (x, mcp.module.owner) hx rfl
            have hnotMarkOut : ∀ x inpX m, pre.inputs x = some inpX → m ∈ (gPre x).marks →
                mcp.publication.owner ≠ m.cp.owner := by
              intro x inpX m hx hm heq
              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx hm
              exact hfreshOut.2.1 (x', m.cp.owner) hx' heq.symm
            have hnotMarkIn : ∀ x inpX m, pre.inputs x = some inpX → m ∈ (gPre x).marks →
                mcp.module.owner ≠ m.cp.owner := by
              intro x inpX m hx hm heq
              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx hm
              exact hfreshIn.2.1 (x', m.cp.owner) hx' heq.symm
            have hownNe : mcp.publication.owner ≠ mcp.module.owner := fun heq => by
              rw [heq] at hltOwn; exact Nat.lt_irrefl _ hltOwn
            have hcpNoNew : ∀ x oc, oc ∈ cpStackPre x →
                oc ≠ .modInner pre.nextModToken ∧ oc ≠ .modOuter pre.nextModToken := by
              intro x oc hoc
              have hltOc := hlt x oc hoc
              constructor <;> (intro heq; subst heq; exact Nat.lt_irrefl _ hltOc)
            refine ⟨ren ⟨k, i⟩, Function.update kPre j kNew, Function.update gPre j g',
              Function.update cpStackPre j cpJ', Function.update ctrPre j ctr', fmPre, fmsPre,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · subst hpost
              have hpreInp : ∀ x inpX, ((pre.updateInput j s').allocModToken mcp).inputs x = some inpX →
                  (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
                intro x inpX hx
                simp only [Layered.Host.SimpleStateM6.allocModToken, Layered.Host.SimpleStateM6.updateInput,
                  MultiProcess.setFn] at hx
                by_cases hxj : x = j
                · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
                · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
              have hpreMod : ∀ m c, ((pre.updateInput j s').allocModToken mcp).modTokens m = some c →
                  (m = pre.nextModToken ∧ c = mcp) ∨ (m ≠ pre.nextModToken ∧ pre.modTokens m = some c) := by
                intro m c hm
                simp only [Layered.Host.SimpleStateM6.allocModToken, Layered.Host.SimpleStateM6.updateInput,
                  MultiProcess.setFn] at hm
                by_cases hmn : m = pre.nextModToken
                · subst hmn; simp only [↓reduceIte] at hm; exact .inl ⟨rfl, (Option.some.inj hm).symm⟩
                · simp only [hmn, ↓reduceIte] at hm; exact .inr ⟨hmn, hm⟩
              refine
                { freshInputs := fun x hx => by
                    have hfx := hsim.freshInputs x hx
                    have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · simp only [Layered.Host.SimpleStateM6.allocModToken, Layered.Host.SimpleStateM6.updateInput,
                        MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
                    · simpa only [Function.update_of_ne hne] using hfx.2.1
                    · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                    · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
                    · simpa only [Function.update_of_ne hne] using hfx.2.2.2.2
                  liveInv := fun x inpX hx => by
                    rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                    · simpa only [Function.update_self, kNew, Model.KM.flushed, hnotFailed,
                        Bool.false_eq_true, ↓reduceIte] using hrep'
                    · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
                  allModelInv := fun x => by
                    by_cases hxj : x = j
                    · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
                    · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
                  modOuterBound := fun x => by
                    by_cases hxj : x = j
                    · subst hxj; simpa only [Function.update_self] using hmodB'
                    · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
                  frozenCert := hsim.frozenCert
                  tokens :=
                    { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                      modOwnerInj := fun m₁ m₂ c₁ c₂ h1 h2 heq => by
                        rcases hpreMod m₁ c₁ h1 with ⟨rfl, rfl⟩ | ⟨_, h1'⟩
                        · rcases hpreMod m₂ c₂ h2 with ⟨rfl, rfl⟩ | ⟨_, h2'⟩
                          · rfl
                          · rcases heq with h | h | h
                            · exact absurd h.symm (hnotHeldOut _ (.inr ⟨m₂, c₂, h2', .inl rfl⟩))
                            · exact absurd h.symm (hnotHeldIn _ (.inr ⟨m₂, c₂, h2', .inr rfl⟩))
                            · exact absurd h.symm (hnotHeldOut _ (.inr ⟨m₂, c₂, h2', .inr rfl⟩))
                        · rcases hpreMod m₂ c₂ h2 with ⟨rfl, rfl⟩ | ⟨_, h2'⟩
                          · rcases heq with h | h | h
                            · exact absurd h (hnotHeldOut _ (.inr ⟨m₁, c₁, h1', .inl rfl⟩))
                            · exact absurd h (hnotHeldIn _ (.inr ⟨m₁, c₁, h1', .inr rfl⟩))
                            · exact absurd h (hnotHeldIn _ (.inr ⟨m₁, c₁, h1', .inl rfl⟩))
                          · exact hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ h1' h2' heq
                      modDistinct := fun m c hm => by
                        rcases hpreMod m c hm with ⟨rfl, rfl⟩ | ⟨_, hm'⟩
                        · exact hownNe
                        · exact hsim.tokens.modDistinct m c hm'
                      disjointOwners := fun t c m mc ht hm => by
                        rcases hpreMod m mc hm with ⟨rfl, rfl⟩ | ⟨_, hm'⟩
                        · exact ⟨hnotHeldOut _ (.inl ⟨t, c, ht, rfl⟩), hnotHeldIn _ (.inl ⟨t, c, ht, rfl⟩)⟩
                        · exact hsim.tokens.disjointOwners t c m mc ht hm'
                      heldDrawn := fun o ho => by
                        rcases ho with ⟨tid, c, ht, heq⟩ | ⟨m, mc, hm, heq⟩
                        · obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (.inl ⟨tid, c, ht, heq⟩)
                          exact ⟨x, hdrawsSub _ hx⟩
                        · rcases hpreMod m mc hm with ⟨rfl, rfl⟩ | ⟨_, hm'⟩
                          · rcases heq with rfl | rfl
                            · exact ⟨j, hinOut⟩
                            · exact ⟨j, hinIn⟩
                          · obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (.inr ⟨m, mc, hm', heq⟩)
                            exact ⟨x, hdrawsSub _ hx⟩
                      markDrawn := fun x inpX m hx hm => by
                        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                        · rw [Function.update_self, hg'Marks] at hm
                          rcases List.mem_cons.mp hm with rfl | hm1
                          · exact ⟨x, hsmInCp ▸ hinIn⟩
                          · rcases List.mem_cons.mp hm1 with rfl | hm2
                            · exact ⟨x, hsmOutCp ▸ hinOut⟩
                            · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm2
                              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s m0 live hm0
                              exact ⟨x', hdrawsSub _ hx'⟩
                        · rw [Function.update_of_ne hne] at hm
                          obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                          exact ⟨x', hdrawsSub _ hx'⟩
                      ctrDrawn := fun x => by
                        by_cases hxj : x = j
                        · subst x; rw [Function.update_self, hctr'Eq]
                          exact .inr ⟨mcp.module.owner, hinIn, le_rfl⟩
                        · rw [Function.update_of_ne hxj]
                          exact (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                      tokensLt := hsim.tokens.tokensLt
                      modTokensLt := fun m mc hm => by
                        simp only [Layered.Host.SimpleStateM6.allocModToken, Layered.Host.SimpleStateM6.updateInput]
                        rcases hpreMod m mc hm with ⟨rfl, rfl⟩ | ⟨_, hm'⟩
                        · exact Nat.lt_succ_self _
                        · exact Nat.lt_succ_of_lt (hsim.tokens.modTokensLt m mc hm')
                      inputMarks := fun x inpX hx => by
                        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                        · rw [Function.update_self, Function.update_self, hg'Marks]
                          obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks x s live
                          refine ⟨by simp [cpJ', hlen], ?_, ?_⟩
                          · intro pos tid m hcpP hmP
                            match pos with
                            | 0 => simp [cpJ'] at hcpP
                            | 1 => simp [cpJ'] at hcpP
                            | pos + 2 =>
                              simp only [cpJ', List.getElem?_cons_succ] at hcpP
                              simp only [List.getElem?_cons_succ, List.getElem?_map] at hmP
                              cases h0 : (gPre x).marks[pos]? with
                              | none => simp [h0] at hmP
                              | some m0 =>
                                simp only [h0, Option.map_some, Option.some.injEq] at hmP
                                subst hmP
                                exact hses pos tid m0 hcpP h0
                          · intro pos cp0 mIn0 mOut0 a1 a2 hmIn hmOut mcp0 hm0
                            match pos with
                            | 0 =>
                              simp only [cpJ', List.getElem?_cons_zero, Option.some.injEq,
                                MultiProcess.OpenCheckpoint.modInner.injEq] at a1
                              subst a1
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
                                Option.some.injEq] at hmIn hmOut
                              subst hmIn; subst hmOut
                              rcases hpreMod pre.nextModToken mcp0 hm0 with ⟨_, rfl⟩ | ⟨hne0, _⟩
                              · exact ⟨hsmInCp.symm, hsmOutCp.symm⟩
                              · exact absurd rfl hne0
                            | 1 => simp [cpJ'] at a1
                            | pos + 2 =>
                              simp only [cpJ', List.getElem?_cons_succ] at a1 a2
                              simp only [List.getElem?_cons_succ, List.getElem?_map] at hmIn hmOut
                              cases h0 : (gPre x).marks[pos]? with
                              | none => simp [h0] at hmIn
                              | some m0 =>
                                cases h1 : (gPre x).marks[pos + 1]? with
                                | none => simp [h1] at hmOut
                                | some m1 =>
                                  simp only [h0, h1, Option.map_some, Option.some.injEq] at hmIn hmOut
                                  subst hmIn; subst hmOut
                                  rcases hpreMod cp0 mcp0 hm0 with ⟨rfl, _⟩ | ⟨_, hm0'⟩
                                  · exact absurd rfl (hcpNoNew x (.modInner pre.nextModToken)
                                      (List.mem_of_getElem? a1)).1
                                  · exact hmodM pos cp0 m0 m1 a1 a2 h0 h1 mcp0 hm0'
                        · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                          obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX hx'
                          refine ⟨h1, h2, fun pos cp0 mIn0 mOut0 a1 a2 hmIn hmOut mcp0 hm0 => ?_⟩
                          rcases hpreMod cp0 mcp0 hm0 with ⟨rfl, _⟩ | ⟨_, hm0'⟩
                          · exact absurd rfl (hcpNoNew x (.modInner pre.nextModToken)
                              (List.mem_of_getElem? a1)).1
                          · exact h3 pos cp0 mIn0 mOut0 a1 a2 hmIn hmOut mcp0 hm0'
                      openMarkSessionDisjoint := fun x inpX pos m tid c hx hm hne htok => by
                        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                        · rw [Function.update_self, hg'Marks] at hm
                          rw [Function.update_self] at hne
                          match pos with
                          | 0 =>
                            simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
                            rw [hsmInCp]; exact hnotHeldIn _ (.inl ⟨tid, c, htok, rfl⟩)
                          | 1 =>
                            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                              Option.some.injEq] at hm; subst hm
                            rw [hsmOutCp]; exact hnotHeldOut _ (.inl ⟨tid, c, htok, rfl⟩)
                          | pos + 2 =>
                            simp only [List.getElem?_cons_succ, List.getElem?_map] at hm
                            simp only [cpJ', List.getElem?_cons_succ] at hne
                            cases h0 : (gPre x).marks[pos]? with
                            | none => simp [h0] at hm
                            | some m0 =>
                              simp only [h0, Option.map_some, Option.some.injEq] at hm; subst hm
                              exact hsim.tokens.openMarkSessionDisjoint x s pos m0 tid c live h0 hne htok
                        · rw [Function.update_of_ne hneX] at hm hne
                          exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c hx' hm hne htok
                      openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
                        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                        · rw [Function.update_self, hg'Marks] at hm
                          rw [Function.update_self]
                          match pos with
                          | 0 =>
                            simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
                            rw [hsmInCp]
                            rcases hpreMod mId mc htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                            · constructor
                              · intro hne; exact absurd rfl hne
                              · intro _; exact hownNe
                            · constructor
                              · intro _; exact hnotHeldIn _ (.inr ⟨mId, mc, htok', .inr rfl⟩)
                              · intro _; exact hnotHeldIn _ (.inr ⟨mId, mc, htok', .inl rfl⟩)
                          | 1 =>
                            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                              Option.some.injEq] at hm; subst hm
                            rw [hsmOutCp]
                            rcases hpreMod mId mc htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                            · constructor
                              · intro _; exact hownNe.symm
                              · intro hne; exact absurd rfl hne
                            · constructor
                              · intro _; exact hnotHeldOut _ (.inr ⟨mId, mc, htok', .inr rfl⟩)
                              · intro _; exact hnotHeldOut _ (.inr ⟨mId, mc, htok', .inl rfl⟩)
                          | pos + 2 =>
                            simp only [List.getElem?_cons_succ, List.getElem?_map] at hm
                            simp only [cpJ', List.getElem?_cons_succ]
                            cases h0 : (gPre x).marks[pos]? with
                            | none => simp [h0] at hm
                            | some m0 =>
                              simp only [h0, Option.map_some, Option.some.injEq] at hm; subst hm
                              rcases hpreMod mId mc htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                              · exact ⟨fun _ => hnotMarkIn x s m0 live (List.mem_of_getElem? h0),
                                       fun _ => hnotMarkOut x s m0 live (List.mem_of_getElem? h0)⟩
                              · exact hsim.tokens.openMarkModDisjoint x s pos m0 mId mc live h0 htok'
                        · rw [Function.update_of_ne hneX] at hm ⊢
                          rcases hpreMod mId mc htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                          · exact ⟨fun _ => hnotMarkIn x inpX m hx' (List.mem_of_getElem? hm),
                                   fun _ => hnotMarkOut x inpX m hx' (List.mem_of_getElem? hm)⟩
                          · exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm htok' } }
            · intro x; exact (hcpPost x).symm
            · intro x; rw [hrenEq]
              by_cases hxj : x = j
              · subst x; rw [Function.update_self]; exact hsync'
              · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
            · intro x; unfold ModelEventSimM6
              by_cases hxj : x = j
              · subst x
                simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
                  Function.update_self, kNew, Model.KM.flushed, Model.KM.toK, hnotFailed, and_self]
              · have hne' : ¬ (MultiProcess.Event.input? ⟨.beginModuleArtifact j arg, .Ok pre.nextModToken⟩ = some x) := by
                  simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
            · refine
                { built := fun _ _ h => by cases h
                  inspected := fun _ _ h => by cases h
                  named := fun _ _ _ h => by cases h
                  kept := fun x _ => by
                    by_cases hxj : x = j
                    · subst x; rw [hmsJ, hmsPre.1 j s live]; exact meaningOfInput_le_of_arenasExtend hExt
                    · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                  otherInput := fun x hx => by
                    have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
                    exact hmsOther x hne
                  restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                  declared := fun _ _ h => by cases h
                  thawInherits := fun _ _ _ _ _ h => by cases h
                  loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
            · intro x pos m hm
              by_cases hxj : x = j
              · subst x
                rw [Function.update_self, hg'Marks] at hm
                rw [Function.update_self]
                match pos with
                | 0 =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
                  exact ⟨i, Nat.lt_succ_self i, hmeanIn, ⟨arg, hevAt⟩⟩
                | 1 =>
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hm
                  subst hm
                  exact ⟨i, Nat.lt_succ_self i, hmeanOut, ⟨arg, hevAt⟩⟩
                | pos + 2 =>
                  simp only [List.getElem?_cons_succ, List.getElem?_map] at hm
                  simp only [cpJ', List.getElem?_cons_succ]
                  cases h0 : (gPre j).marks[pos]? with
                  | none => simp [h0] at hm
                  | some m0 =>
                    simp only [h0, Option.map_some, Option.some.injEq] at hm; subst hm
                    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m0 h0
                    exact ⟨j0, Nat.lt_succ_of_lt hj0, by rw [clearMarkDeps_meaning]; exact hmj0, hcpj0⟩
              · rw [Function.update_of_ne hxj] at hm ⊢
                obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
                exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
            · intro fid fr hfr
              rw [hrenEq]
              obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
                hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.allocModToken,
                  Layered.Host.SimpleStateM6.updateInput] using hfr)
              exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
            · intro x _; rw [hrenEq]
              by_cases hxj : x = j
              · subst x
                rw [Function.update_self, haccJ]
                have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
                  intro p hp
                  simp only [MultiProcess.SettledState.settle, List.mem_map] at hp
                  obtain ⟨_, _, rfl⟩ := hp; rfl
                have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
                    (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
                  rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
                have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
                    (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
                  List.Sublist.length_le (List.takeWhile_sublist _)
                refine ⟨hscPost ▸ hscLe, ?_⟩
                change (kPre j).toK.entries.take _ = (kPre j).flushed.toK.entries.take _
                rw [Model.KM.toK_flushed]
                exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
              · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
            · intro _ _ _ _ _ _ h; cases h
            · intro _ _ _ _ _ h; cases h
        · cases leave

/-- At an active module view bounded by paired `(modInner, modOuter)` checkpoints, the declarations
owned by `M.index` in `k.flushed.entries` are exactly `moduleDecls st cp` (the entries added after
`mOut.len`). -/
private theorem moduleDecls_eq_owner_filter {k : Model.KM} {st : MultiProcess.SettledState}
    {v : Model.View} {M : Model.ModuleArg} {mIn mOut : Model.Mark} {ms0 : List Model.Mark}
    {cp : MultiProcess.ModuleTokenId} {snapIn snapOut : List (Model.Decl × Bool)}
    {restSv : List (MultiProcess.OpenCheckpoint × List (Model.Decl × Bool))}
    (hinv : Model.KM.Inv k) (hmodB : ModOuterBoundsArtifacts k) (hsync : AcceptedSyncM6 k st)
    (hview : k.view = some v) (hvMod : v.module = M.index)
    (hkm : k.marks = mIn :: mOut :: ms0) (hmInK : mIn.kind = .modInner) (hmOutK : mOut.kind = .modOuter)
    (hstSaved : st.saved = (.modInner cp, snapIn) :: (.modOuter cp, snapOut) :: restSv) :
    (k.flushed.entries.filter (·.owner == some M.index)).map (·.decl) = MultiProcess.moduleDecls st cp := by
  have hmOutView : mOut.view = none := by
    cases hv : mOut.view with
    | none => rfl
    | some _ =>
      have hmv := hinv.marksView 1 mOut (by rw [hkm]; rfl) (by simp [hv])
      have hmInMem : mIn ∈ k.marks.take 1 := by rw [hkm]; simp
      have hses := (hmv.2 mIn hmInMem).1
      rw [hmInK] at hses; cases hses
  obtain ⟨_, hsv1Decls, _, hmOutLe⟩ := hsync.savedAt 1 (by rw [hkm]; simp)
  have hsv1Eq : st.saved[1]'(hsync.savedLen ▸ (by rw [hkm]; simp)) = (.modOuter cp, snapOut) := by
    simp [hstSaved]
  have hmk1Eq : k.marks[1]'(by rw [hkm]; simp) = mOut := by simp [hkm]
  rw [hsv1Eq] at hsv1Decls
  rw [hmk1Eq] at hsv1Decls hmOutLe
  have hmOutLeLen : mOut.len ≤ k.entries.length := by
    have := hmOutLe.trans (Leap.Statement.checkedPrefix_length_le _)
    simpa only [Model.KM.toK, List.length_map] using this
  have hsnapLen : snapOut.length = mOut.len := by
    have := congrArg List.length hsv1Decls
    simp only [Model.KM.toK, List.length_map, List.length_take] at this
    omega
  have hmodDecls : MultiProcess.moduleDecls st cp = (k.entries.drop mOut.len).map (·.decl) := by
    simp only [MultiProcess.moduleDecls, hstSaved, and_self, ↓reduceIte, hsnapLen]
    have hdecls : st.decls.map Prod.fst = k.entries.map (·.decl) := by
      simpa only [Model.KM.toK, List.map_map, Function.comp_def] using hsync.declsEq
    change (st.decls.drop mOut.len).map Prod.fst = (k.entries.drop mOut.len).map (·.decl)
    rw [List.map_drop, hdecls, ← List.map_drop]
  have hflMap : (k.flushed.entries.filter (·.owner == some M.index)).map (·.decl) =
      (k.entries.filter (·.owner == some M.index)).map (·.decl) := by
    simp only [Model.KM.flushed, List.filter_map, List.map_map]
    induction k.entries with
    | nil => rfl
    | cons e es ih =>
      simp only [List.filter_cons]
      by_cases ho : (e.owner == some M.index) = true
      · simp [ho]; exact ih
      · simp [ho]; exact ih
  rw [hmodDecls, hflMap]
  have htakeEmpty : (k.entries.take mOut.len).filter (·.owner == some M.index) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hbeq
    have heOwn : e.owner = some M.index := by simpa only [beq_iff_eq] using hbeq
    have hmvOK := (hinv.marksViewOK mOut (by rw [hkm]; simp)).2 e he M.index heOwn
    rcases hmvOK with ⟨p, hpAt, hp1⟩ | hmvSome
    · have hpArt : p ∈ k.artifacts := List.mem_of_mem_drop hpAt
      have hvOK := hinv.viewOK
      rw [hview] at hvOK
      have hpNe : p.1 ≠ v.module := by
        have hdrop0 : k.artifactsAt k.artifacts.length = k.artifacts := by
          simp [Model.KM.artifactsAt]
        exact hvOK.2.2.1 p (hdrop0.symm ▸ hpArt)
      exact hpNe (hp1.trans hvMod.symm)
    · rw [hmOutView] at hmvSome; cases hmvSome
  have hdropAll : (k.entries.drop mOut.len).filter (·.owner == some M.index) = k.entries.drop mOut.len := by
    rw [List.filter_eq_self]
    intro e he
    rw [beq_iff_eq]
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he
    have hget : k.entries[mOut.len + idx]? = some e := by
      simpa only [List.getElem?_drop] using hidx
    have heMem : e ∈ k.entries := List.mem_of_getElem? hget
    have hnoUn : Model.NoUnowned k := hinv.viewOwned (by rw [hview]; rfl)
    obtain ⟨o, ho⟩ : ∃ o, e.owner = some o := Option.isSome_iff_exists.mp (hnoUn e heMem)
    rcases hinv.ownersClosed e heMem o ho with hArt | hViewOwn
    · obtain ⟨art, hart⟩ := Option.isSome_iff_exists.mp hArt
      obtain ⟨ts, hpMem⟩ := Model.KM.artifactOf_some hart
      have hle : ts ≤ mOut.len := hmodB mOut (by rw [hkm]; simp) hmOutK (o, ts, art) hpMem
      exact absurd ho ((hinv.artifactRows (o, ts, art) hpMem).2 (mOut.len + idx) e (by dsimp only; omega) hget)
    · rw [hview, Option.map_some, Option.some.injEq, hvMod] at hViewOwn
      rw [ho, hViewOwn]
  have hsplit : k.entries = k.entries.take mOut.len ++ k.entries.drop mOut.len :=
    (List.take_append_drop mOut.len k.entries).symm
  conv_lhs => rw [hsplit, List.filter_append, htakeEmpty, hdropAll, List.nil_append]

private theorem hostSim_commit_unowned
    {emitted : List (List UInt8)} {pre : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {j : InputId} {s : parse.Input} {cp : MultiProcess.ModuleTokenId}
    (hsim : HostSimM6 emitted pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (live : pre.inputs j = some s)
    (hdrawsSub : ∀ q, q ∈ draws → q ∈ draws')
    (hmodDrop : ∀ m c, ((pre.updateInput j s).dropModToken cp).modTokens m = some c →
        pre.modTokens m = some c)
    (hheldDrop : ∀ o, heldOwnersSimple ((pre.updateInput j s).dropModToken cp) o →
        heldOwnersSimple pre o) :
    HostSimM6 emitted ((pre.updateInput j s).dropModToken cp) draws'
      kPre gPre cpStackPre ctrPre fmPre fmsPre := by
  have hpreInp : ∀ x inpX, ((pre.updateInput j s).dropModToken cp).inputs x = some inpX →
      pre.inputs x = some inpX := by
    intro x inpX hx
    simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
      MultiProcess.setFn] at hx
    by_cases hxj : x = j
    · subst hxj; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact live
    · simp only [hxj, ↓reduceIte] at hx; exact hx
  refine
    { freshInputs := fun x hx => by
        have hfx := hsim.freshInputs x hx
        have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
        refine ⟨?_, hfx.2.1, hfx.2.2.1, hfx.2.2.2.1, hfx.2.2.2.2⟩
        simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
          MultiProcess.setFn, hne, ↓reduceIte]
        exact hfx.1
      liveInv := fun x inpX hx => hsim.liveInv x inpX (hpreInp x inpX hx)
      allModelInv := hsim.allModelInv
      modOuterBound := hsim.modOuterBound
      frozenCert := hsim.frozenCert
      tokens :=
        { tokenOwnerInj := hsim.tokens.tokenOwnerInj
          modOwnerInj := fun m₁ m₂ c₁ c₂ h1 h2 =>
            hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ (hmodDrop m₁ c₁ h1) (hmodDrop m₂ c₂ h2)
          modDistinct := fun m c h => hsim.tokens.modDistinct m c (hmodDrop m c h)
          disjointOwners := fun t c m mc ht hm =>
            hsim.tokens.disjointOwners t c m mc ht (hmodDrop m mc hm)
          heldDrawn := fun o ho => by
            obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (hheldDrop o ho)
            exact ⟨x, hdrawsSub _ hx⟩
          markDrawn := fun x inpX m hx hm => by
            obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m (hpreInp x inpX hx) hm
            exact ⟨x', hdrawsSub _ hx'⟩
          ctrDrawn := fun x =>
            (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
          tokensLt := hsim.tokens.tokensLt
          modTokensLt := fun m mc hm => hsim.tokens.modTokensLt m mc (hmodDrop m mc hm)
          inputMarks := fun x inpX hx => by
            obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX (hpreInp x inpX hx)
            exact ⟨h1, h2, fun pos cp0 mIn mOut a1 a2 a3 a4 mcp0 hm =>
              h3 pos cp0 mIn mOut a1 a2 a3 a4 mcp0 (hmodDrop cp0 mcp0 hm)⟩
          openMarkSessionDisjoint := fun x inpX pos m tid c hx =>
            hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c (hpreInp x inpX hx)
          openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok =>
            hsim.tokens.openMarkModDisjoint x inpX pos m mId mc (hpreInp x inpX hx) hm
              (hmodDrop mId mc htok) } }

private theorem hostSim_commit_rollback
    {emitted : List (List UInt8)} {pre : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {j : InputId} {s s' : parse.Input} {cp : MultiProcess.ModuleTokenId}
    (hsim : HostSimM6 emitted pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (live : pre.inputs j = some s)
    (hdrawsSub : ∀ q, q ∈ draws → q ∈ draws')
    (hmodDrop : ∀ m c, ((pre.updateInput j s').dropModToken cp).modTokens m = some c →
        pre.modTokens m = some c)
    (hheldDrop : ∀ o, heldOwnersSimple ((pre.updateInput j s').dropModToken cp) o →
        heldOwnersSimple pre o)
    {kFinal : Model.KM} {g' : RepGhost} {cpRest : List MultiProcess.OpenCheckpoint}
    {smIn smOut : SavedMark} {srest0 : List SavedMark}
    (hgm : (gPre j).marks = smIn :: smOut :: srest0)
    (hcpList : cpStackPre j = .modInner cp :: .modOuter cp :: cpRest)
    (hgMarkAt : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
      ∃ m0 : SavedMark, srest0[pos]? = some m0 ∧ m.cp = m0.cp ∧ m.tokenId = m0.tokenId ∧
        meaningOfInput m.inpC = meaningOfInput m0.inpC)
    (hgMarkLen : g'.marks.length = srest0.length)
    (hrep' : if kFinal.failed then RepMFailed s' kFinal g' (ctrPre j) else RepM s' kFinal g' (ctrPre j))
    (hinv' : Model.KM.Inv kFinal) (hquot' : QuotEqNameM6 kFinal)
    (hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) kFinal)
    (hmodB' : ModOuterBoundsArtifacts kFinal) :
    HostSimM6 emitted ((pre.updateInput j s').dropModToken cp) draws'
      (Function.update kPre j kFinal) (Function.update gPre j g')
      (Function.update cpStackPre j cpRest) ctrPre fmPre fmsPre := by
  have hpreInp : ∀ x inpX, ((pre.updateInput j s').dropModToken cp).inputs x = some inpX →
      (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
    intro x inpX hx
    simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
      MultiProcess.setFn] at hx
    by_cases hxj : x = j
    · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
    · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
  refine
    { freshInputs := fun x hx => by
        have hfx := hsim.freshInputs x hx
        have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
        refine ⟨?_, ?_, ?_, ?_, hfx.2.2.2.2⟩
        · simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
            MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
        · simpa only [Function.update_of_ne hne] using hfx.2.1
        · simpa only [Function.update_of_ne hne] using hfx.2.2.1
        · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
      liveInv := fun x inpX hx => by
        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
        · simpa only [Function.update_self] using hrep'
        · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
      allModelInv := fun x => by
        by_cases hxj : x = j
        · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
        · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
      modOuterBound := fun x => by
        by_cases hxj : x = j
        · subst hxj; simpa only [Function.update_self] using hmodB'
        · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
      frozenCert := hsim.frozenCert
      tokens :=
        { tokenOwnerInj := hsim.tokens.tokenOwnerInj
          modOwnerInj := fun m₁ m₂ c₁ c₂ h1 h2 =>
            hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ (hmodDrop m₁ c₁ h1) (hmodDrop m₂ c₂ h2)
          modDistinct := fun m c h => hsim.tokens.modDistinct m c (hmodDrop m c h)
          disjointOwners := fun t c m mc ht hm =>
            hsim.tokens.disjointOwners t c m mc ht (hmodDrop m mc hm)
          heldDrawn := fun o ho => by
            obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (hheldDrop o ho)
            exact ⟨x, hdrawsSub _ hx⟩
          markDrawn := fun x inpX m hx hm => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
            · rw [Function.update_self] at hm
              obtain ⟨pos, hpos⟩ := List.mem_iff_getElem?.mp hm
              obtain ⟨m0, hm0, hcpEq0, _, _⟩ := hgMarkAt pos m hpos
              have hmIn : m0 ∈ (gPre x).marks := by
                rw [hgm]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hm0))
              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s m0 live hmIn
              rw [hcpEq0]; exact ⟨x', hdrawsSub _ hx'⟩
            · rw [Function.update_of_ne hne] at hm
              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
              exact ⟨x', hdrawsSub _ hx'⟩
          ctrDrawn := fun x =>
            (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
          tokensLt := hsim.tokens.tokensLt
          modTokensLt := fun m mc hm => hsim.tokens.modTokensLt m mc (hmodDrop m mc hm)
          inputMarks := fun x inpX hx => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
            · obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks x s live
              rw [Function.update_self, Function.update_self]
              refine ⟨?_, ?_, ?_⟩
              · rw [hgMarkLen]; rw [hcpList, hgm] at hlen
                simp only [List.length_cons] at hlen; omega
              · intro pos tid m hcpP hmP
                obtain ⟨m0, hm0, hcpEq0, htid0, _⟩ := hgMarkAt pos m hmP
                have ⟨h1, h2⟩ := hses (pos + 2) tid m0 (by rw [hcpList]; exact hcpP)
                  (by rw [hgm]; exact hm0)
                exact ⟨htid0.trans h1, fun c hc => (h2 c hc).trans hcpEq0.symm⟩
              · intro pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0
                obtain ⟨mIn1, h3, hcpIn, _, _⟩ := hgMarkAt pos mIn0 a3
                obtain ⟨mOut1, h4, hcpOut, _, _⟩ := hgMarkAt (pos + 1) mOut0 a4
                have ⟨h1, h2⟩ := hmodM (pos + 2) cp0 mIn1 mOut1 (by rw [hcpList]; exact a1)
                  (by rw [hcpList]; exact a2) (by rw [hgm]; exact h3) (by rw [hgm]; exact h4)
                  mcp0 (hmodDrop cp0 mcp0 hm0)
                exact ⟨h1.trans hcpIn.symm, h2.trans hcpOut.symm⟩
            · rw [Function.update_of_ne hne, Function.update_of_ne hne]
              obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX hx'
              exact ⟨h1, h2, fun pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0 =>
                h3 pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 (hmodDrop cp0 mcp0 hm0)⟩
          openMarkSessionDisjoint := fun x inpX pos m tid c hx hm hne htok => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
            · rw [Function.update_self] at hm hne
              obtain ⟨m0, hm0, hcpEq0, _, _⟩ := hgMarkAt pos m hm
              rw [hcpEq0]
              exact hsim.tokens.openMarkSessionDisjoint x s (pos + 2) m0 tid c live
                (by rw [hgm]; exact hm0) (by rw [hcpList]; exact hne) htok
            · rw [Function.update_of_ne hneX] at hm hne
              exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c hx' hm hne htok
          openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
            · rw [Function.update_self] at hm ⊢
              obtain ⟨m0, hm0, hcpEq0, _, _⟩ := hgMarkAt pos m hm
              rw [hcpEq0]
              simpa only [hcpList, List.getElem?_cons_succ] using
                hsim.tokens.openMarkModDisjoint x s (pos + 2) m0 mId mc live
                  (by rw [hgm]; exact hm0) (hmodDrop mId mc htok)
            · rw [Function.update_of_ne hneX] at hm ⊢
              exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm
                (hmodDrop mId mc htok) } }

private theorem stepReadable_commit_rollback
    {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {k i : Nat} {tr : MultiProcess.Transcript}
    {j : InputId} {cp : MultiProcess.ModuleTokenId} {arg : MultiProcess.AbiModuleArg} {prov : Model.Provenance}
    {e : error_ast.Error error.Diagnostic}
    {gPre : InputId → RepGhost} {cpStackPre : InputId → List MultiProcess.OpenCheckpoint}
    {smIn smOut : SavedMark} {srest : List SavedMark} {cpRest : List MultiProcess.OpenCheckpoint}
    {s' : parse.Input}
    (hevAt : tr[i]? = some ⟨.commitModuleArtifact j cp arg prov, .Err e⟩)
    (howns : MultiProcess.OwnsModule tr i j cp) (hisRoll : MultiProcess.IsRollbackAt tr i)
    (hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x)
    (hmsJ : ms k (i + 1) j = meaningOfInput s')
    (hmeanEq : meaningOfInput s' = meaningOfInput smOut.inpC)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hgm : (gPre j).marks = smIn :: smOut :: srest)
    (hcpList : cpStackPre j = .modInner cp :: .modOuter cp :: cpRest)
    (huniqRoll : ∀ j₁ j₂ iid, (⟨.commitModuleArtifact j cp arg prov, .Err e⟩ : MultiProcess.Event).input? = some iid →
      MultiProcess.RollsBackTo tr i j₁ → MultiProcess.RollsBackTo tr i j₂ → j₁ = j₂) :
    StepReadableM6 F W ms k i tr ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ := by
  refine
    { built := fun _ _ h => by cases h
      inspected := fun _ _ h => by cases h
      named := fun _ _ _ h => by cases h
      kept := fun x hx => by
        by_cases hxj : x = j
        · subst x
          rcases hx with hne | hnoR
          · exact absurd (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput]) hne
          · exact absurd hisRoll hnoR
        · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
      otherInput := fun x hx => by
        have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
        exact hmsOther x hne
      restored := fun j0 iid hinp hroll0 => by
        have hxj : iid = j := Option.some.inj
          (by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp.symm)
        subst iid
        obtain ⟨j1, hj1, hm1, hcp1⟩ := hmarks j 1 smOut (by rw [hgm]; rfl)
        rw [hcpList] at hcp1
        obtain ⟨M1, htr1⟩ := hcp1
        have hroll1 : MultiProcess.RollsBackTo tr i j1 :=
          ⟨_, hevAt, Or.inr ⟨j, cp, M1, Or.inr ⟨arg, prov, e, rfl, howns⟩, htr1⟩⟩
        have hjEq : j0 = j1 := huniqRoll j0 j1 j hinp hroll0 hroll1
        subst hjEq
        rw [hmsJ, hmeanEq, hm1]
      declared := fun _ _ h => by cases h
      thawInherits := fun _ _ _ _ _ h => by cases h
      loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }

private theorem marksMatch_commit_rollback
    {tr : MultiProcess.Transcript} {ms : Nat → InputId → HandleInterp} {i : Nat}
    {j : InputId} {cp : MultiProcess.ModuleTokenId} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {g' : RepGhost} {cpRest : List MultiProcess.OpenCheckpoint}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    (hmarks : MarksMatchTranscriptM6 tr ms gPre cpStackPre i)
    (hgm : (gPre j).marks = smIn :: smOut :: srest)
    (hcpList : cpStackPre j = .modInner cp :: .modOuter cp :: cpRest)
    (hgMarkAt : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
      ∃ m0 : SavedMark, srest[pos]? = some m0 ∧ meaningOfInput m.inpC = meaningOfInput m0.inpC) :
    MarksMatchTranscriptM6 tr ms (Function.update gPre j g')
      (Function.update cpStackPre j cpRest) (i + 1) := by
  intro x pos m hm
  by_cases hxj : x = j
  · subst x
    rw [Function.update_self] at hm ⊢
    obtain ⟨m0, hm0, hmean0⟩ := hgMarkAt pos m hm
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j (pos + 2) m0 (by rw [hgm]; exact hm0)
    rw [hcpList] at hcpj0
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmean0.trans hmj0, hcpj0⟩
  · rw [Function.update_of_ne hxj] at hm ⊢
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩

/-- Simple-host single-step proof for `.commitModuleArtifact` (`Ok (bytes, hash)` publishing a
certified `CertSection`, unowned `Err` leaving state untouched, and owned `Err` rolling back
both `(modInner, modOuter)` checkpoints). -/
private theorem dag_step_local_commitModule {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {cp : MultiProcess.ModuleTokenId}
    {arg : MultiProcess.AbiModuleArg} {prov : Model.Provenance}
    {ret : MultiProcess.CallReturn (.commitModuleArtifact j cp arg prov)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.commitModuleArtifact j cp arg prov, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.commitModuleArtifact j cp arg prov, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = MultiProcess.cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (huniqRoll : ∀ j₁ j₂ iid, (⟨.commitModuleArtifact j cp arg prov, ret⟩ : MultiProcess.Event).input? = some iid →
      MultiProcess.RollsBackTo tr i j₁ → MultiProcess.RollsBackTo tr i j₂ → j₁ = j₂) :
    DagStepPost F W ms ren k i tr ⟨.commitModuleArtifact j cp arg prov, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published hargs run replies _ leave =>
    rcases args with ⟨⟨s, mcp, ⟨rawMod, hat⟩⟩⟩
    obtain ⟨live, hmodTok⟩ := hargs
    rcases out with ⟨s', raw⟩
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
        s mcp rawMod (MultiProcess.abiProvenance prov)) used List.nil (raw, s') := by
      dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hkind : s.transaction = some mcp.module.owner →
        ∃ mIn mOut ms0 smIn smOut srest,
          (kPre j).marks = mIn :: mOut :: ms0 ∧ (gPre j).marks = smIn :: smOut :: srest ∧
          mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication := by
      intro htx
      obtain ⟨mIn, mOut, ms0, smIn, smOut, srest, _, hkm, hgm, _, hmInK, hmOutK, h1, h2⟩ :=
        mod_tx_owner_implies_top_pair hFk hsim (hsync j) (hcp j) live hmodTok htx
      exact ⟨mIn, mOut, ms0, smIn, smOut, srest, hkm, hgm, hmInK, hmOutK, h1, h2⟩
    have hMEx : ∃ M : Model.ModuleArg, (kPre j).failed = false → DenotesModuleArg s rawMod M := by
      cases hf : (kPre j).failed with
      | true => exact ⟨⟨0, "", arg.toolchain, [], [], true, []⟩, fun h => by cases h⟩
      | false =>
        have hl := hsim.liveInv j s live
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨M, hmod⟩ := denotesModuleArg_of_atABI hl hat
        exact ⟨M, fun _ => hmod⟩
    obtain ⟨M, hmod⟩ := hMEx
    have hboot : (kPre j).failed = false → MultiProcess.abiProvenance prov ≠ .StockBootstrap →
        ∀ h ∈ s.views.installed_blocks.val.flatMap (·.val),
          ∀ d, (gPre j).rows h = some d → NotBootstrapInductiveDecl d := by
      intro hnf _ h _ d hd ⟨hkindAx, np, ni, cs, all, nst, rec, refl, hid⟩
      have hl := hsim.liveInv j s live
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hl
      have hok := hl.identityOK h d hd
      rw [hid] at hok
      obtain ⟨_, _, _, _, _, hkindInd, _⟩ := hok
      rw [hkindAx] at hkindInd; cases hkindInd
    obtain ⟨k', g', hok, herr⟩ := commit_encodes (hsim.liveInv j s live) (hsim.allModelInv j).1
      (hsim.allModelInv j).2.1 replies hmod hkind hboot hrun'
    have hmodDrop : ∀ m c, ((pre.updateInput j s').dropModToken cp).modTokens m = some c →
        pre.modTokens m = some c := by
      intro m c hm
      simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
        MultiProcess.setFn] at hm
      by_cases hmc : m = cp
      · simp [hmc] at hm
      · simp only [hmc, ↓reduceIte] at hm; exact hm
    have hheldDrop : ∀ o, heldOwnersSimple ((pre.updateInput j s').dropModToken cp) o →
        heldOwnersSimple pre o := by
      intro o ho
      rcases ho with ⟨tid, c, ht, heq⟩ | ⟨m, mc, hm, heq⟩
      · exact .inl ⟨tid, c, ht, heq⟩
      · exact .inr ⟨m, mc, hmodDrop m mc hm, heq⟩
    cases ret with
    | Ok res =>
      rcases res with ⟨bytes, digest⟩
      cases raw with
      | Err _ => simp [Layered.Host.simpleLeaveStateM6] at leave
      | Ok sec =>
        simp only [Layered.Host.simpleLeaveStateM6] at leave
        split at leave
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := heq
          have hpost : post = (pre.updateInput j s').dropModToken cp := (Option.some.inj leave).symm
          obtain ⟨htx, ⟨smIn0, smOut0, srest0, hgMarks0, hg'Marks⟩, σ, hsec, henc, hblake, hstepK, hExt, hrep'⟩ :=
            hok sec rfl
          obtain ⟨mIn, mOut, ms0, smIn, smOut, srest, cpRest, hkm, hgm, hcpList, hmInK, hmOutK, _, _⟩ :=
            mod_tx_owner_implies_top_pair hFk hsim (hsync j) (hcp j) live hmodTok htx
          have hsrestEq : srest0 = srest := by
            rw [hgm] at hgMarks0
            cases List.cons.inj hgMarks0
            rename_i htl
            exact (List.cons.inj htl).2.symm
          rw [hsrestEq] at hg'Marks
          have hmemEmit : MultiProcess.bytesOfU8List sec.bytes.val ∈ MultiProcess.emittedSections F := by
            refine List.mem_flatMap.mpr ⟨tr, List.mem_of_getElem? hFk, ?_⟩
            exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hevAt, rfl⟩
          have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
          have hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' :=
            Model.ArtifactsCertified.of_localStep hnc (hsim.allModelInv j).1 (hsim.allModelInv j).2.2
              hstepK (fun _ _ _ h => by cases h) (fun _ _ _ _ _ ho => by cases ho; exact hmemEmit)
          cases hstepK with
          | commitModule hfail hkv hvMod hvClo hFlushOK hkm2 _ _ _ _ _ _ =>
            rw [hkm] at hkm2
            obtain ⟨_, htl⟩ := List.cons.inj hkm2
            obtain ⟨rfl, rfl⟩ := List.cons.inj htl
            have hnotRootW : (kPre j).isRoot = false := by
              cases hr : (kPre j).isRoot with
              | false => rfl
              | true =>
                have hses := (hsim.allModelInv j).1.rootNoModMarks hr mIn (by rw [hkm]; simp)
                rw [hmInK] at hses; cases hses
            have hmOutView : mOut.view = none := by
              cases hv : mOut.view with
              | none => rfl
              | some _ =>
                have hmv := (hsim.allModelInv j).1.marksView 1 mOut (by rw [hkm]; rfl) (by simp [hv])
                have hses := (hmv.2 mIn (by rw [hkm]; simp)).1
                rw [hmInK] at hses; cases hses
            have hquot' : QuotEqNameM6 { (kPre j).flushed with
                marks := ms0, view := mOut.view, masked := mOut.masked,
                artifacts := (M.index, (kPre j).entries.length,
                  ⟨M.name, MultiProcess.digestOfArray sec.hash, M.toolchain, MultiProcess.provenanceOfRaw (MultiProcess.abiProvenance prov),
                    M.imports.map Prod.fst,
                    Model.rowNamesOf ((kPre j).flushed.entries.filter (·.owner == some M.index))⟩) ::
                  (kPre j).artifacts } := by
              intro e he
              simp only [Model.KM.flushed, List.mem_map] at he
              obtain ⟨e0, he0, rfl⟩ := he
              exact (hsim.allModelInv j).2.1 e0 he0
            have hmodB' : ModOuterBoundsArtifacts { (kPre j).flushed with
                marks := ms0, view := mOut.view, masked := mOut.masked,
                artifacts := (M.index, (kPre j).entries.length,
                  ⟨M.name, MultiProcess.digestOfArray sec.hash, M.toolchain, MultiProcess.provenanceOfRaw (MultiProcess.abiProvenance prov),
                    M.imports.map Prod.fst,
                    Model.rowNamesOf ((kPre j).flushed.entries.filter (·.owner == some M.index))⟩) ::
                  (kPre j).artifacts } := by
              intro m hm hk
              have hses := hinv'.modMarksNeedView (by simp only [hmOutView]) m hm
              rw [hses] at hk; cases hk
            have hcpPost : ∀ x, MultiProcess.cpStep x
                ⟨.commitModuleArtifact j cp arg prov, .Ok (MultiProcess.bytesOfU8List sec.bytes.val, MultiProcess.digestOfArray sec.hash)⟩
                (cpStackPre x) = Function.update cpStackPre j cpRest x := by
              intro x
              by_cases hxj : x = j
              · subst x
                simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
                  hcpList, Function.update_self, and_self]
              · have hne' : ¬ (MultiProcess.Event.input?
                    ⟨.commitModuleArtifact j cp arg prov, .Ok (MultiProcess.bytesOfU8List sec.bytes.val, MultiProcess.digestOfArray sec.hash)⟩ = some x) := by
                  simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
            have hsavedMap : (MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst =
                .modInner cp :: .modOuter cp :: cpRest := by
              rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp j, hcpList]
            cases hstSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
            | nil => rw [hstSaved] at hsavedMap; cases hsavedMap
            | cons sv0 restSv1 =>
              cases restSv1 with
              | nil => simp [hstSaved] at hsavedMap
              | cons sv1 restSv =>
                rw [hstSaved] at hsavedMap
                simp only [List.map_cons, List.cons.injEq] at hsavedMap
                obtain ⟨hsv0Fst, hsv1Fst, hrestSvMap⟩ := hsavedMap
                rcases sv0 with ⟨a0, snapIn⟩; rcases sv1 with ⟨a1, snapOut⟩
                dsimp only at hsv0Fst hsv1Fst
                subst hsv0Fst; subst hsv1Fst
                have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j =
                    { (MultiProcess.settledDeclsState F W ms ren k i j).settle with saved := restSv } := by
                  conv_lhs => rw [MultiProcess.settledDeclsState]
                  simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
                    ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn, hstSaved, and_self]
                have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
                    MultiProcess.settledDeclsState F W ms ren k i x := by
                  intro x hne
                  conv_lhs => rw [MultiProcess.settledDeclsState]
                  simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
                    ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
                let kFinal : Model.KM := { (kPre j).flushed with
                  marks := ms0, view := mOut.view, masked := mOut.masked,
                  artifacts := (M.index, (kPre j).entries.length,
                    ⟨M.name, MultiProcess.digestOfArray sec.hash, M.toolchain, MultiProcess.provenanceOfRaw (MultiProcess.abiProvenance prov),
                      M.imports.map Prod.fst,
                      Model.rowNamesOf ((kPre j).flushed.entries.filter (·.owner == some M.index))⟩) ::
                    (kPre j).artifacts }
                have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
                  intro p hp
                  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; rfl
                have hallChecked : ∀ e ∈ kFinal.toK.entries, e.checked = true := by
                  intro e he
                  simp only [kFinal, Model.KM.toK, Model.KM.flushed, List.mem_map] at he
                  obtain ⟨e0, ⟨e1, _, rfl⟩, rfl⟩ := he; rfl
                have hcpK' : Model.checkedPrefix kFinal.toK.entries = kFinal.toK.entries :=
                  Leap.Statement.takeWhile_eq_self_of_all hallChecked
                have hscSettle : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
                    (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.length :=
                  Leap.Statement.settledCount_of_all hallTrue
                have hsync' : AcceptedSyncM6 kFinal
                    { (MultiProcess.settledDeclsState F W ms ren k i j).settle with saved := restSv } := by
                  have hs0 := hsync j
                  have hdecls' : (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.map Prod.fst =
                      kFinal.toK.entries.map (·.decl) := by
                    simpa only [MultiProcess.SettledState.settle, kFinal, Model.KM.toK, Model.KM.flushed,
                      List.map_map, Function.comp_def] using hs0.declsEq
                  have hlenEq : (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.length =
                      kFinal.toK.entries.length := by
                    have := congrArg List.length hdecls'; simpa only [List.length_map] using this
                  have hlenRest : restSv.length = ms0.length := by
                    have := hs0.savedLen; rw [hstSaved, hkm] at this
                    simp only [List.length_cons] at this; omega
                  refine
                    { declsEq := hdecls'
                      settledPrefix := fun idx p hp => by
                        rw [hscSettle]
                        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
                          fun _ => hallTrue p (List.mem_of_getElem? hp)⟩
                      settledLeChecked := by rw [hscSettle, hcpK', hlenEq]
                      savedLen := hlenRest
                      savedAt := fun r hr => by
                        have hr0 : r < ms0.length := by simpa only [kFinal] using hr
                        have hr2 : r + 2 < (kPre j).marks.length := by
                          rw [hkm]; simp only [List.length_cons]; omega
                        obtain ⟨htag, htake, htrue, hle⟩ := hs0.savedAt (r + 2) hr2
                        have hmkR : (kPre j).marks[r + 2]'hr2 = ms0[r]'hr0 := by simp [hkm]
                        have hsvR : (MultiProcess.settledDeclsState F W ms ren k i j).saved[r + 2]'(hs0.savedLen ▸ hr2) =
                            restSv[r]'(hlenRest ▸ hr0) := by simp [hstSaved]
                        rw [hmkR] at htag htake hle
                        rw [hsvR] at htag htake htrue
                        have htakeFl : kFinal.toK.entries.take (ms0[r]'hr0).len =
                            (kPre j).toK.entries.take (ms0[r]'hr0).len := by
                          change (kPre j).flushed.toK.entries.take (ms0[r]'hr0).len = _
                          rw [Model.KM.toK_flushed]
                          exact Leap.Statement.flushed_take_of_le hle
                        refine ⟨htag, ?_, htrue, ?_⟩
                        · rw [htakeFl]; exact htake
                        · rw [hcpK']
                          have hleLen := hle.trans (Leap.Statement.checkedPrefix_length_le _)
                          simpa only [kFinal, Model.KM.toK, Model.KM.flushed, List.length_map] using hleLen }
                have hcertSec : CertSection (MultiProcess.emittedSections F) (kPre j)
                    (MultiProcess.settledDeclsState F W ms ren k i j) cp (MultiProcess.bytesOfU8List sec.bytes.val) (MultiProcess.digestOfArray sec.hash) := by
                  refine
                    { mem := hmemEmit
                      hashEq := hblake
                      flushOK := hFlushOK
                      invW := (hsim.allModelInv j).1
                      notRootW := hnotRootW
                      quotW := (hsim.allModelInv j).2.1
                      certW := (hsim.allModelInv j).2.2
                      witness := ⟨M, σ, ?_, hsec, henc, ?_⟩ }
                  · intro o
                    simpa only [Model.closureOfAt, hkv, hvMod, beq_self_eq_true, ↓reduceIte] using hvClo o
                  · exact moduleDecls_eq_owner_filter (hsim.allModelInv j).1 (hsim.modOuterBound j)
                      (hsync j) hkv hvMod hkm hmInK hmOutK hstSaved
                have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
                  intro x hne; rw [hmsPost, hpost]
                  simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                    MultiProcess.setFn, hne, ↓reduceIte]
                  cases hx : pre.inputs x with
                  | none => rfl
                  | some inpX => exact (hmsPre.1 x inpX hx).symm
                have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
                  rw [hmsPost, hpost]
                  simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                    MultiProcess.setFn, ↓reduceIte]
                have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
                  intro j0 ⟨ev', hev', h⟩
                  rw [hevAt] at hev'; cases Option.some.inj hev'
                  rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
                refine ⟨ren ⟨k, i⟩, Function.update kPre j kFinal, Function.update gPre j g',
                  Function.update cpStackPre j cpRest, ctrPre, fmPre, fmsPre,
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · subst hpost
                  have hpreInp : ∀ x inpX, ((pre.updateInput j s').dropModToken cp).inputs x = some inpX →
                      (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
                    intro x inpX hx
                    simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                      MultiProcess.setFn] at hx
                    by_cases hxj : x = j
                    · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
                    · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
                  refine
                    { freshInputs := fun x hx => by
                        have hfx := hsim.freshInputs x hx
                        have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
                        refine ⟨?_, ?_, ?_, ?_, hfx.2.2.2.2⟩
                        · simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
                            MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
                        · simpa only [Function.update_of_ne hne] using hfx.2.1
                        · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                        · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
                      liveInv := fun x inpX hx => by
                        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                        · simpa only [Function.update_self, kFinal, Model.KM.flushed, hfail,
                            Bool.false_eq_true, ↓reduceIte] using hrep'
                        · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
                      allModelInv := fun x => by
                        by_cases hxj : x = j
                        · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
                        · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
                      modOuterBound := fun x => by
                        by_cases hxj : x = j
                        · subst hxj; simpa only [Function.update_self] using hmodB'
                        · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
                      frozenCert := hsim.frozenCert
                      tokens :=
                        { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                          modOwnerInj := fun m₁ m₂ c₁ c₂ h1 h2 =>
                            hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ (hmodDrop m₁ c₁ h1) (hmodDrop m₂ c₂ h2)
                          modDistinct := fun m c h => hsim.tokens.modDistinct m c (hmodDrop m c h)
                          disjointOwners := fun t c m mc ht hm =>
                            hsim.tokens.disjointOwners t c m mc ht (hmodDrop m mc hm)
                          heldDrawn := fun o ho => by
                            obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (hheldDrop o ho)
                            exact ⟨x, hdrawsSub _ hx⟩
                          markDrawn := fun x inpX m hx hm => by
                            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                            · rw [Function.update_self, hg'Marks, List.mem_map] at hm
                              obtain ⟨m0, hm0, rfl⟩ := hm
                              have hmIn : m0 ∈ (gPre x).marks := by
                                rw [hgm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0)
                              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s m0 live hmIn
                              exact ⟨x', hdrawsSub _ hx'⟩
                            · rw [Function.update_of_ne hne] at hm
                              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                              exact ⟨x', hdrawsSub _ hx'⟩
                          ctrDrawn := fun x =>
                            (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                          tokensLt := hsim.tokens.tokensLt
                          modTokensLt := fun m mc hm => hsim.tokens.modTokensLt m mc (hmodDrop m mc hm)
                          inputMarks := fun x inpX hx => by
                            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                            · obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks x s live
                              rw [Function.update_self, Function.update_self, hg'Marks]
                              refine ⟨?_, ?_, ?_⟩
                              · rw [hcpList, hgm] at hlen; simp only [List.length_cons, List.length_map] at hlen ⊢; omega
                              · intro pos tid m hcpP hmP
                                rw [List.getElem?_map] at hmP
                                cases h0 : srest[pos]? with
                                | none => simp [h0] at hmP
                                | some m0 =>
                                  simp only [h0, Option.map_some, Option.some.injEq] at hmP
                                  subst hmP
                                  exact hses (pos + 2) tid m0 (by rw [hcpList]; exact hcpP) (by rw [hgm]; exact h0)
                              · intro pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0
                                rw [List.getElem?_map] at a3 a4
                                cases h3 : srest[pos]? with
                                | none => simp [h3] at a3
                                | some mIn1 =>
                                  cases h4 : srest[pos + 1]? with
                                  | none => simp [h4] at a4
                                  | some mOut1 =>
                                    simp only [h3, Option.map_some, Option.some.injEq] at a3
                                    simp only [h4, Option.map_some, Option.some.injEq] at a4
                                    subst a3; subst a4
                                    exact hmodM (pos + 2) cp0 mIn1 mOut1 (by rw [hcpList]; exact a1)
                                      (by rw [hcpList]; exact a2) (by rw [hgm]; exact h3) (by rw [hgm]; exact h4)
                                      mcp0 (hmodDrop cp0 mcp0 hm0)
                            · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                              obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX hx'
                              exact ⟨h1, h2, fun pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0 =>
                                h3 pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 (hmodDrop cp0 mcp0 hm0)⟩
                          openMarkSessionDisjoint := fun x inpX pos m tid c hx hm hne htok => by
                            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                            · rw [Function.update_self, hg'Marks, List.getElem?_map] at hm
                              rw [Function.update_self] at hne
                              cases h0 : srest[pos]? with
                              | none => simp [h0] at hm
                              | some m0 =>
                                simp only [h0, Option.map_some, Option.some.injEq] at hm
                                subst hm
                                exact hsim.tokens.openMarkSessionDisjoint x s (pos + 2) m0 tid c live
                                  (by rw [hgm]; exact h0) (by rw [hcpList]; exact hne) htok
                            · rw [Function.update_of_ne hneX] at hm hne
                              exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c hx' hm hne htok
                          openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
                            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                            · rw [Function.update_self, hg'Marks, List.getElem?_map] at hm
                              rw [Function.update_self]
                              cases h0 : srest[pos]? with
                              | none => simp [h0] at hm
                              | some m0 =>
                                simp only [h0, Option.map_some, Option.some.injEq] at hm
                                subst hm
                                simpa only [hcpList, List.getElem?_cons_succ, EnterViewProof.clearMarkDeps] using
                                  hsim.tokens.openMarkModDisjoint x s (pos + 2) m0 mId mc live
                                    (by rw [hgm]; exact h0) (hmodDrop mId mc htok)
                            · rw [Function.update_of_ne hneX] at hm ⊢
                              exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm
                                (hmodDrop mId mc htok) } }
                · intro x; exact (hcpPost x).symm
                · intro x; rw [hrenEq]
                  by_cases hxj : x = j
                  · subst x; rw [Function.update_self, haccJ]; exact hsync'
                  · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
                · intro x; unfold ModelEventSimM6
                  by_cases hxj : x = j
                  · subst x
                    simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, kFinal, Model.KM.flushed, Model.KM.toK, hfail, hblake]
                  · have hne' : ¬ (MultiProcess.Event.input?
                        ⟨.commitModuleArtifact j cp arg prov, .Ok (MultiProcess.bytesOfU8List sec.bytes.val, MultiProcess.digestOfArray sec.hash)⟩ = some x) := by
                      simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                    simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
                · refine
                    { built := fun _ _ h => by cases h
                      inspected := fun _ _ h => by cases h
                      named := fun _ _ _ h => by cases h
                      kept := fun x _ => by
                        by_cases hxj : x = j
                        · subst x; rw [hmsJ, hmsPre.1 j s live]; exact meaningOfInput_le_of_arenasExtend hExt
                        · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                      otherInput := fun x hx => by
                        have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
                        exact hmsOther x hne
                      restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                      declared := fun _ _ h => by cases h
                      thawInherits := fun _ _ _ _ _ h => by cases h
                      loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
                · intro x pos m hm
                  by_cases hxj : x = j
                  · subst x
                    rw [Function.update_self, hg'Marks, List.getElem?_map] at hm
                    rw [Function.update_self]
                    cases h0 : srest[pos]? with
                    | none => simp [h0] at hm
                    | some m0 =>
                      simp only [h0, Option.map_some, Option.some.injEq] at hm
                      subst hm
                      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j (pos + 2) m0 (by rw [hgm]; exact h0)
                      rw [hcpList] at hcpj0
                      exact ⟨j0, Nat.lt_succ_of_lt hj0, (clearMarkDeps_meaning m0).trans hmj0, hcpj0⟩
                  · rw [Function.update_of_ne hxj] at hm ⊢
                    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
                    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
                · intro fid fr hfr
                  rw [hrenEq]
                  obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
                    hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.dropModToken,
                      Layered.Host.SimpleStateM6.updateInput] using hfr)
                  exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
                · intro x _; rw [hrenEq]
                  by_cases hxj : x = j
                  · subst x
                    rw [Function.update_self, haccJ]
                    refine ⟨?_, ?_⟩
                    · change settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
                          settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls
                      rw [hscSettle]
                      have hle := (hsync j).settledLeChecked.trans (Leap.Statement.checkedPrefix_length_le _)
                      have hlen : (MultiProcess.settledDeclsState F W ms ren k i j).decls.length = (kPre j).toK.entries.length := by
                        have := congrArg List.length (hsync j).declsEq; simpa only [List.length_map] using this
                      simpa only [MultiProcess.SettledState.settle, List.length_map, hlen] using hle
                    · change (kPre j).toK.entries.take _ = (kPre j).flushed.toK.entries.take _
                      rw [Model.KM.toK_flushed]
                      exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
                  · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
                · intro iidJ cpJ argJ provJ bsJ hJ hevEq
                  have hcallEq : MultiProcess.Call.commitModuleArtifact j cp arg prov =
                      MultiProcess.Call.commitModuleArtifact iidJ cpJ argJ provJ := congrArg MultiProcess.Event.call hevEq
                  have hretEq : (⟨.commitModuleArtifact j cp arg prov,
                      .Ok (MultiProcess.bytesOfU8List sec.bytes.val, MultiProcess.digestOfArray sec.hash)⟩ : MultiProcess.Event) =
                      ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bsJ, hJ)⟩ := hevEq
                  cases hcallEq
                  have hretInj : (core.result.Result.Ok (MultiProcess.bytesOfU8List sec.bytes.val, MultiProcess.digestOfArray sec.hash) :
                      MultiProcess.CallReturn (.commitModuleArtifact j cp arg prov)) = .Ok (bsJ, hJ) := by
                    simpa using hretEq
                  cases core.result.Result.Ok.inj hretInj
                  exact hcertSec
                · intro _ _ _ _ _ h; cases h
        · cases leave
    | Err e =>
      cases raw with
      | Ok _ => simp [Layered.Host.simpleLeaveStateM6] at leave
      | Err e' =>
        simp only [Layered.Host.simpleLeaveStateM6] at leave
        split at leave
        · rename_i heq; subst heq
          have hpost : post = (pre.updateInput j s').dropModToken cp := (Option.some.inj leave).symm
          have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
            intro x hne; rw [hmsPost, hpost]
            simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
              MultiProcess.setFn, hne, ↓reduceIte]
            cases hx : pre.inputs x with
            | none => rfl
            | some inpX => exact (hmsPre.1 x inpX hx).symm
          have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
            rw [hmsPost, hpost]
            simp only [Layered.Host.SimpleStateM6.dropModToken, Layered.Host.SimpleStateM6.updateInput,
              MultiProcess.setFn, ↓reduceIte]
          rcases herr e rfl with
            ⟨hunown, rfl, rfl, hs'Eq, _, _⟩ |
            ⟨_, htx, ⟨mIn0, mOut0, ms00, hkm0, _, _, hk'Eq⟩,
              ⟨smIn0, smOut0, srest0, hgMarks0, hg'Marks, hExtF, hExtB⟩, hstepK, hrep'⟩
          · -- Unowned refusal: `¬ OwnsModule tr i j cp`, state unchanged
            subst s'
            have hnotOwns : ¬ MultiProcess.OwnsModule tr i j cp := by
              rintro ⟨rest, howns⟩
              rw [← hcp j] at howns
              obtain ⟨hlen, _, hmodM⟩ := hsim.tokens.inputMarks j s live
              have hmRep : RepMarksM s (kPre j) (gPre j) (ctrPre j) := by
                have hl := hsim.liveInv j s live
                cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
                · exact hl.marks
                · exact hl.marks
              cases hgm : (gPre j).marks with
              | nil => rw [howns, hgm] at hlen; cases hlen
              | cons smIn r1 =>
                cases r1 with
                | nil => rw [howns, hgm] at hlen; cases hlen
                | cons smOut srest =>
                  have ⟨hsmInEq, _⟩ := hmodM 0 cp smIn smOut (by rw [howns]; rfl) (by rw [howns]; rfl)
                    (by rw [hgm]; rfl) (by rw [hgm]; rfl) mcp hmodTok
                  have htxEq : s.transaction = some mcp.module.owner := by
                    rw [hmRep.transaction, hgm]; simp [hsmInEq]
                  rcases hunown with hrootTrue | htxNe
                  · have hkmLen : (kPre j).marks.length = (gPre j).marks.length := hmRep.model.lenEq.symm
                    cases hkm : (kPre j).marks with
                    | nil => rw [hkm, hgm] at hkmLen; cases hkmLen
                    | cons mIn ms1 =>
                      have hrootEq : smIn.inpC.root = (kPre j).isRoot :=
                        (hmRep.markViews 0 smIn mIn (by rw [hgm]; rfl) (by rw [hkm]; rfl)).2.rootEq
                      have hsRootEq : (kPre j).isRoot = true := by
                        rw [← hrootEq, (hmRep.constant smIn (by rw [hgm]; simp)).2.1, hrootTrue]
                      have hmInSes : mIn.kind = .session :=
                        (hsim.allModelInv j).1.rootNoModMarks hsRootEq mIn (by rw [hkm]; simp)
                      have hsavedMap : (MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst =
                          .modInner cp :: .modOuter cp :: rest := by
                        rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp j, howns]
                      cases hstSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
                      | nil => rw [hstSaved] at hsavedMap; cases hsavedMap
                      | cons sv0 _ =>
                        rw [hstSaved] at hsavedMap
                        have hfst : sv0.1 = .modInner cp := (List.cons.inj hsavedMap).1
                        have htag := ((hsync j).savedAt 0 (by rw [hkm]; simp)).1
                        have hsv0Eq : (MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'((hsync j).savedLen ▸ (by rw [hkm]; simp)) = sv0 := by
                          simp [hstSaved]
                        have hmk0Eq : (kPre j).marks[0]'(by rw [hkm]; simp) = mIn := by simp [hkm]
                        rw [hsv0Eq, hmk0Eq, hfst, hmInSes] at htag
                        cases htag
                  · exact htxNe htxEq
            have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ (cpStackPre x) =
                cpStackPre x := by
              intro x
              by_cases hxj : x = j
              · subst x
                simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
                cases hcpL : cpStackPre j with
                | nil => rfl
                | cons o1 r1 =>
                  cases o1 with
                  | session _ | modOuter _ => rfl
                  | modInner a =>
                    cases r1 with
                    | nil => rfl
                    | cons o2 rest =>
                      cases o2 with
                      | session _ | modInner _ => rfl
                      | modOuter b =>
                        dsimp only
                        split
                        · rename_i hab; obtain ⟨rfl, rfl⟩ := hab
                          exact (hnotOwns ⟨rest, (hcp j) ▸ hcpL⟩).elim
                        · rfl
              · have hne' : ¬ (MultiProcess.Event.input? ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ = some x) := by
                  simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte]
            have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
              intro x
              conv_lhs => rw [MultiProcess.settledDeclsState]
              simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput]
              by_cases hxj : x = j
              · subst x
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
                cases hstS : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
                | nil => rfl
                | cons p1 r1 =>
                  rcases p1 with ⟨o1, _⟩
                  cases o1 with
                  | session _ | modOuter _ => rfl
                  | modInner a =>
                    cases r1 with
                    | nil => rfl
                    | cons p2 rest =>
                      rcases p2 with ⟨o2, _⟩
                      cases o2 with
                      | session _ | modInner _ => rfl
                      | modOuter b =>
                        dsimp only
                        split
                        · rename_i hab; obtain ⟨rfl, rfl⟩ := hab
                          have hsavedMap := acceptedDagState_saved F W ms ren k i j tr hFk
                          rw [hstS] at hsavedMap
                          exact (hnotOwns ⟨rest.map Prod.fst, hsavedMap.symm⟩).elim
                        · rfl
              · have hne' : ¬ (some j = some x) := fun h => hxj (Option.some.inj h).symm
                simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
            have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
              intro j0 ⟨ev', hev', h⟩
              rw [hevAt] at hev'; cases Option.some.inj hev'
              rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, howns⟩, _⟩
              · cases h
              · cases h
              · cases h; exact hnotOwns howns
            refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · subst hpost
              exact hostSim_commit_unowned hsim live hdrawsSub hmodDrop hheldDrop
            · intro x; exact (hcpEq x).symm
            · intro x; rw [hrenEq, haccEq x]; exact hsync x
            · intro x; unfold ModelEventSimM6
              by_cases hxj : x = j
              · subst x
                simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, hnotOwns]
              · have hne' : ¬ (MultiProcess.Event.input? ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ = some x) := by
                  simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
            · refine
                { built := fun _ _ h => by cases h
                  inspected := fun _ _ h => by cases h
                  named := fun _ _ _ h => by cases h
                  kept := fun x _ => by
                    by_cases hxj : x = j
                    · subst x; rw [hmsJ, hmsPre.1 j s live]; exact HandleInterp.le_refl _
                    · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                  otherInput := fun x hx => by
                    have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
                    exact hmsOther x hne
                  restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                  declared := fun _ _ h => by cases h
                  thawInherits := fun _ _ _ _ _ h => by cases h
                  loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
            · intro x pos m hm
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
            · intro fid fr hfr
              rw [hrenEq]
              obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
                hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.dropModToken,
                  Layered.Host.SimpleStateM6.updateInput] using hfr)
              exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
            · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
            · intro _ _ _ _ _ _ h; cases h
            · intro _ _ _ _ _ h; cases h
          · -- Owned refusal: double rollback of `(modInner, modOuter)`
            obtain ⟨mIn, mOut, ms0, smIn, smOut, srest, cpRest, hkm, hgm, hcpList, hmInK, hmOutK, _, _⟩ :=
              mod_tx_owner_implies_top_pair hFk hsim (hsync j) (hcp j) live hmodTok htx
            have hsmEq : smOut0 = smOut ∧ srest0 = srest := by
              rw [hgm] at hgMarks0
              exact List.cons.inj (List.cons.inj hgMarks0).2.symm
            obtain ⟨rfl, rfl⟩ := hsmEq
            have hkmEq : mOut0 = mOut ∧ ms00 = ms0 := by
              rw [hkm] at hkm0
              exact List.cons.inj (List.cons.inj hkm0).2.symm
            obtain ⟨rfl, rfl⟩ := hkmEq
            have howns : MultiProcess.OwnsModule tr i j cp := ⟨cpRest, (hcp j) ▸ hcpList⟩
            have hisRoll : MultiProcess.IsRollbackAt tr i :=
              ⟨_, hevAt, Or.inr (Or.inr ⟨j, cp, arg, prov, e, rfl, howns⟩)⟩
            have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
            subst hk'Eq
            let kFinal : Model.KM :=
                { kPre j with
                  entries := (kPre j).entries.take mOut0.len
                  marks := ms00
                  artifacts := (kPre j).artifactsAt mOut0.artLen
                  failed := false
                  view := mOut0.view
                  masked := mOut0.masked }
            have hquot' : QuotEqNameM6 kFinal := fun e0 he0 =>
              (hsim.allModelInv j).2.1 e0 (List.mem_of_mem_take he0)
            have hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) kFinal :=
              (hsim.allModelInv j).2.2.of_truncate (hsim.allModelInv j).1
                (by rw [hkm]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hmodB' : ModOuterBoundsArtifacts kFinal := by
              intro m hm hk p hp
              have hm0 : m ∈ (kPre j).marks := by
                rw [hkm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
              exact hsim.modOuterBound j m hm0 hk p (List.mem_of_mem_drop hp)
            have hmeanEq : meaningOfInput s' = meaningOfInput smOut0.inpC :=
              meaningOfInput_eq_of_mutual_arenasExtend hExtB hExtF
            have hgMarkAt : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
                ∃ m0 : SavedMark, srest0[pos]? = some m0 ∧ m.cp = m0.cp ∧ m.tokenId = m0.tokenId ∧
                  meaningOfInput m.inpC = meaningOfInput m0.inpC := by
              intro pos m hm
              rcases hg'Marks with hEq | hMap
              · rw [hEq] at hm; exact ⟨m, hm, rfl, rfl, rfl⟩
              · rw [hMap, List.getElem?_map] at hm
                cases h0 : srest0[pos]? with
                | none => simp [h0] at hm
                | some m0 =>
                  simp only [h0, Option.map_some, Option.some.injEq] at hm
                  subst hm; exact ⟨m0, rfl, rfl, rfl, clearMarkDeps_meaning m0⟩
            have hgMarkLen : g'.marks.length = srest0.length := by
              rcases hg'Marks with hEq | hMap
              · rw [hEq]
              · rw [hMap, List.length_map]
            have hcpPost : ∀ x, MultiProcess.cpStep x ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ (cpStackPre x) =
                Function.update cpStackPre j cpRest x := by
              intro x
              by_cases hxj : x = j
              · subst x
                simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
                  hcpList, Function.update_self, and_self]
              · have hne' : ¬ (MultiProcess.Event.input? ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ = some x) := by
                  simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
            have hsavedMap : (MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst =
                .modInner cp :: .modOuter cp :: cpRest := by
              rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp j, hcpList]
            cases hstSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
            | nil => rw [hstSaved] at hsavedMap; cases hsavedMap
            | cons sv0 restSv1 =>
              cases restSv1 with
              | nil => simp [hstSaved] at hsavedMap
              | cons sv1 restSv =>
                rw [hstSaved] at hsavedMap
                simp only [List.map_cons, List.cons.injEq] at hsavedMap
                obtain ⟨hsv0Fst, hsv1Fst, _⟩ := hsavedMap
                have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = ⟨sv1.2, restSv⟩ := by
                  conv_lhs => rw [MultiProcess.settledDeclsState]
                  simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
                    ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn, hstSaved]
                  rcases sv0 with ⟨a0, b0⟩; rcases sv1 with ⟨a1, b1⟩
                  dsimp only at hsv0Fst hsv1Fst
                  rw [hsv0Fst, hsv1Fst]; simp
                have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
                    MultiProcess.settledDeclsState F W ms ren k i x := by
                  intro x hne
                  conv_lhs => rw [MultiProcess.settledDeclsState]
                  simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
                    ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
                have hsync' : AcceptedSyncM6 kFinal ⟨sv1.2, restSv⟩ := by
                  have hdesc : ((kPre j).marks.map (·.len)).Pairwise (· ≥ ·) := by
                    have hl := hsim.liveInv j s live
                    cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
                    · exact hl.marks.model.markDesc
                    · exact hl.marks.model.markDesc
                  exact acceptedSyncM6_of_modRollback (hsync j) hkm hdesc hstSaved
                refine ⟨ren ⟨k, i⟩, Function.update kPre j kFinal, Function.update gPre j g',
                  Function.update cpStackPre j cpRest, ctrPre, fmPre, fmsPre,
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · subst hpost
                  exact hostSim_commit_rollback hsim live hdrawsSub hmodDrop hheldDrop hgm hcpList
                    hgMarkAt hgMarkLen (by simpa only [kFinal, Bool.false_eq_true, ↓reduceIte] using hrep')
                    hinv' hquot' hcert' hmodB'
                · intro x; exact (hcpPost x).symm
                · intro x; rw [hrenEq]
                  by_cases hxj : x = j
                  · subst x; rw [Function.update_self, haccJ]; exact hsync'
                  · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
                · intro x; unfold ModelEventSimM6
                  by_cases hxj : x = j
                  · subst x
                    simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
                      howns]
                  · have hne' : ¬ (MultiProcess.Event.input? ⟨.commitModuleArtifact j cp arg prov, .Err e⟩ = some x) := by
                      simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
                    simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
                · exact stepReadable_commit_rollback hevAt howns hisRoll hmsOther hmsJ hmeanEq
                    hmarks hgm hcpList huniqRoll
                · apply marksMatch_commit_rollback hmarks hgm hcpList
                  intro pos m hm
                  obtain ⟨m0, hm0, _, _, hmean0⟩ := hgMarkAt pos m hm
                  exact ⟨m0, hm0, hmean0⟩
                · intro fid fr hfr
                  rw [hrenEq]
                  obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
                    hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.dropModToken,
                      Layered.Host.SimpleStateM6.updateInput] using hfr)
                  exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
                · intro x hx; rw [hrenEq]
                  by_cases hxj : x = j
                  · subst x
                    rcases hx with hne | hnoR
                    · exact absurd (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput]) hne
                    · exact absurd hisRoll hnoR
                  · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
                · intro _ _ _ _ _ _ h; cases h
                · intro _ _ _ _ _ h; cases h
        · cases leave

/-- `QuotEqNameM6` is preserved by `Model.KM.flushed`. -/
private theorem quotEqNameM6_of_flushed {k : Model.KM} (h : QuotEqNameM6 k) :
    QuotEqNameM6 k.flushed := by
  intro e he
  simp only [Model.KM.flushed, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  exact h e0 he0

/-- `AcceptedSyncM6` lifts from `(k, st)` to `(k.flushed, st.settle)`. -/
private theorem acceptedSyncM6_of_settle {k : Model.KM} {st : MultiProcess.SettledState}
    (hsync : AcceptedSyncM6 k st) :
    AcceptedSyncM6 k.flushed st.settle := by
  have hallTrue : ∀ p ∈ st.settle.decls, p.2 = true := by
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hallChecked : ∀ e ∈ k.flushed.toK.entries, e.checked = true := by
    intro e he
    simp only [Model.KM.toK, Model.KM.flushed, List.mem_map] at he
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := he; rfl
  have hcpK' : Model.checkedPrefix k.flushed.toK.entries = k.flushed.toK.entries :=
    Leap.Statement.takeWhile_eq_self_of_all hallChecked
  have hsc : settledCount st.settle.decls = st.settle.decls.length :=
    Leap.Statement.settledCount_of_all hallTrue
  have hdecls : st.settle.decls.map Prod.fst = k.flushed.toK.entries.map (·.decl) := by
    simpa only [MultiProcess.SettledState.settle, Model.KM.toK, Model.KM.flushed,
      List.map_map, Function.comp_def] using hsync.declsEq
  have hlenEq : st.settle.decls.length = k.flushed.toK.entries.length := by
    have := congrArg List.length hdecls; simpa only [List.length_map] using this
  refine
    { declsEq := hdecls
      settledPrefix := fun _ p hp => by
        rw [hsc]
        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
          fun _ => hallTrue p (List.mem_of_getElem? hp)⟩
      settledLeChecked := by rw [hsc, hcpK', hlenEq]
      savedLen := hsync.savedLen
      savedAt := fun r hr => by
        have hr0 : r < k.marks.length := by simpa only [Model.KM.flushed] using hr
        obtain ⟨htag, htake, htrue, hle⟩ := hsync.savedAt r hr0
        have htakeFl : k.flushed.toK.entries.take (k.marks[r]'hr0).len =
            k.toK.entries.take (k.marks[r]'hr0).len := by
          rw [Model.KM.toK_flushed]
          exact Leap.Statement.flushed_take_of_le hle
        refine ⟨htag, ?_, htrue, ?_⟩
        · change (st.saved[r]'(hsync.savedLen ▸ hr0)).2.map Prod.fst =
              (k.flushed.toK.entries.take (k.marks[r]'hr0).len).map (·.decl)
          rw [htakeFl]; exact htake
        · change (k.marks[r]'hr0).len ≤ (Model.checkedPrefix k.flushed.toK.entries).length
          rw [hcpK']
          have hleLen := hle.trans (Leap.Statement.checkedPrefix_length_le _)
          simpa only [Model.KM.toK, Model.KM.flushed, List.length_map] using hleLen }

/-- Project a session `Model.KM.Step` on `flush`, `query`, `checkpoint`, or `commit` down to `Model.Step` on `k.toK`. -/
private theorem kmStep_toK_session {k k' : Model.KM} {c : Model.Call} {o : Model.MOutcome}
    {o' : Model.Outcome}
    (ho : match o with | .ok => o' = .ok | .err => o' = .err | .answer a => o' = .answer a | _ => False)
    (hstep : Model.KM.Step MultiProcess.blake3 k (.session c) o k')
    (hc : c = .flush ∨ (∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) :
    Model.Step k.toK c o' k'.toK := by
  cases hstep with
  | other => rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | declareIdentical => rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | declareNow => rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | declareDeferred => rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | declareRefused => rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | flush hnf hf =>
    subst ho; rw [Model.KM.toK_flushed]; exact .flush hnf hf
  | flushRefused =>
    subst ho; exact .flushRefused
  | query hnf hf hans =>
    subst ho; rw [Model.KM.toK_flushed] at hans ⊢; exact .query hnf hf hans
  | checkpoint hnf hf =>
    subst ho
    have htoK : ({ k.flushed with
        marks := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks } : Model.KM).toK =
        { k.toK.flushed with marks := k.toK.entries.length :: k.toK.marks } := by
      simp [Model.KM.toK, Model.KM.flushed, Model.K.flushed]
    rw [htoK]; exact .checkpoint hnf hf
  | @commit m ms hnf hf hm _ _ =>
    subst ho
    have htoK : ({ k.flushed with marks := ms } : Model.KM).toK =
        { k.toK.flushed with marks := ms.map (·.len) } := by
      simp [Model.KM.toK, Model.KM.flushed, Model.K.flushed]
    rw [htoK]
    exact .commit (m := m.len) hnf hf (by simp [Model.KM.toK, hm])
  | rollback => rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | sessionRefusedBefore h =>
    subst ho
    rcases h with ⟨d, rfl⟩ | ⟨q, rfl⟩ | rfl | rfl | rfl
    · rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
    · exact .refusedBefore (.query q) (.inl ⟨q, rfl⟩)
    · exact .refusedBefore .checkpoint (.inr (.inl rfl))
    · exact .refusedBefore .commit (.inr (.inr rfl))
    · rcases hc with h | ⟨_, h⟩ | h | h <;> cases h
  | sessionRefusedInFlush h =>
    subst ho
    rcases h with ⟨q, rfl⟩ | rfl | rfl
    · exact .refusedInFlush (.query q) (.inl ⟨q, rfl⟩)
    · exact .refusedInFlush .checkpoint (.inr (.inl rfl))
    · exact .refusedInFlush .commit (.inr (.inr rfl))
  | sessionRefusedAfter h hnf hf =>
    subst ho
    rw [Model.KM.toK_flushed]
    rcases h with ⟨q, rfl⟩ | rfl
    · exact .refusedAfter (.query q) (.inl ⟨q, rfl⟩) hnf hf
    · exact .refusedAfter .checkpoint (.inr rfl) hnf hf

/-- An in-place input update preserves host token ownership when each saved mark keeps its
checkpoint and token identifier at the same stack position. -/
private theorem hostSimM6_updateInput_markTokens
    {emitted : List (List UInt8)} {pre : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {j : InputId} {s s' : parse.Input} {k' : Model.KM} {g' : RepGhost}
    (hsim : HostSimM6 emitted pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (live : pre.inputs j = some s)
    (hdrawsSub : ∀ q, q ∈ draws → q ∈ draws')
    (hmarkLen : g'.marks.length = (gPre j).marks.length)
    (hmark : ∀ (pos : Nat) (m : SavedMark), g'.marks[pos]? = some m →
      ∃ old : SavedMark, (gPre j).marks[pos]? = some old ∧ m.cp = old.cp ∧ m.tokenId = old.tokenId)
    (hrep' : if k'.failed then RepMFailed s' k' g' (ctrPre j) else RepM s' k' g' (ctrPre j))
    (hinv' : Model.KM.Inv k') (hquot' : QuotEqNameM6 k')
    (hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) k')
    (hmodB' : ModOuterBoundsArtifacts k') :
    HostSimM6 emitted (pre.updateInput j s') draws'
      (Function.update kPre j k') (Function.update gPre j g') cpStackPre ctrPre fmPre fmsPre := by
  have hpreInp : ∀ x inpX, (pre.updateInput j s').inputs x = some inpX →
      (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
    intro x inpX hx
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
    by_cases hxj : x = j
    · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
    · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
  refine
    { freshInputs := fun x hx => by
        have hfx := hsim.freshInputs x hx
        have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
        refine ⟨?_, ?_, ?_, hfx.2.2.2.1, hfx.2.2.2.2⟩
        · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
        · simpa only [Function.update_of_ne hne] using hfx.2.1
        · simpa only [Function.update_of_ne hne] using hfx.2.2.1
      liveInv := fun x inpX hx => by
        rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
        · simpa only [Function.update_self] using hrep'
        · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
      allModelInv := fun x => by
        by_cases hxj : x = j
        · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
        · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
      modOuterBound := fun x => by
        by_cases hxj : x = j
        · subst hxj; simpa only [Function.update_self] using hmodB'
        · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
      frozenCert := hsim.frozenCert
      tokens :=
        { tokenOwnerInj := hsim.tokens.tokenOwnerInj
          modOwnerInj := hsim.tokens.modOwnerInj
          modDistinct := hsim.tokens.modDistinct
          disjointOwners := hsim.tokens.disjointOwners
          heldDrawn := fun o ho => by obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
          markDrawn := fun x inpX m hx hm => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
            · rw [Function.update_self] at hm
              obtain ⟨pos, atPos⟩ := List.mem_iff_getElem?.mp hm
              obtain ⟨old, oldAtPos, cp, _⟩ := hmark pos m atPos
              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s old live (List.mem_of_getElem? oldAtPos)
              exact ⟨x', cp.symm ▸ hdrawsSub _ hx'⟩
            · rw [Function.update_of_ne hne] at hm
              obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
              exact ⟨x', hdrawsSub _ hx'⟩
          ctrDrawn := fun x =>
            (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
          tokensLt := hsim.tokens.tokensLt
          modTokensLt := hsim.tokens.modTokensLt
          inputMarks := fun x inpX hx => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
            · rw [Function.update_self]
              obtain ⟨len, sessions, modules⟩ := hsim.tokens.inputMarks x s live
              refine ⟨len.trans hmarkLen.symm, ?_, ?_⟩
              · intro pos tid m hpos hm
                obtain ⟨old, oldAtPos, cp, token⟩ := hmark pos m hm
                obtain ⟨ht, hc⟩ := sessions pos tid old hpos oldAtPos
                exact ⟨token.trans ht, fun c hc' => (hc c hc').trans cp.symm⟩
              · intro pos id inner outer hp ho hi hm mc hmc
                obtain ⟨oldInner, hi', cpIn, _⟩ := hmark pos inner hi
                obtain ⟨oldOuter, ho', cpOut, _⟩ := hmark (pos + 1) outer hm
                obtain ⟨hci, hco⟩ := modules pos id oldInner oldOuter hp ho hi' ho' mc hmc
                exact ⟨hci.trans cpIn.symm, hco.trans cpOut.symm⟩
            · rw [Function.update_of_ne hne]; exact hsim.tokens.inputMarks x inpX hx'
          openMarkSessionDisjoint := fun x inpX pos m tid cp hx hm hne htok => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
            · rw [Function.update_self] at hm
              obtain ⟨old, oldAtPos, cpEq, _⟩ := hmark pos m hm
              rw [cpEq]
              exact hsim.tokens.openMarkSessionDisjoint x s pos old tid cp live oldAtPos hne htok
            · rw [Function.update_of_ne hneX] at hm
              exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid cp hx' hm hne htok
          openMarkModDisjoint := fun x inpX pos m mId mcp hx hm htok => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
            · rw [Function.update_self] at hm
              obtain ⟨old, oldAtPos, cpEq, _⟩ := hmark pos m hm
              rw [cpEq]
              exact hsim.tokens.openMarkModDisjoint x s pos old mId mcp live oldAtPos htok
            · rw [Function.update_of_ne hneX] at hm
              exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mcp hx' hm htok } }

private theorem hostSimM6_updateInput_sameMarks
    {emitted : List (List UInt8)} {pre : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {j : InputId} {s s' : parse.Input} {k' : Model.KM} {g' : RepGhost}
    (hsim : HostSimM6 emitted pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (live : pre.inputs j = some s)
    (hdrawsSub : ∀ q, q ∈ draws → q ∈ draws')
    (hgm : g'.marks = (gPre j).marks)
    (hrep' : if k'.failed then RepMFailed s' k' g' (ctrPre j) else RepM s' k' g' (ctrPre j))
    (hinv' : Model.KM.Inv k') (hquot' : QuotEqNameM6 k')
    (hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) k')
    (hmodB' : ModOuterBoundsArtifacts k') :
    HostSimM6 emitted (pre.updateInput j s') draws'
      (Function.update kPre j k') (Function.update gPre j g') cpStackPre ctrPre fmPre fmsPre :=
  hostSimM6_updateInput_markTokens hsim live hdrawsSub (congrArg List.length hgm)
    (fun _ m atPos => ⟨m, hgm ▸ atPos, rfl, rfl⟩) hrep' hinv' hquot' hcert' hmodB'

/-- Updating the ghost `tokenId` of the head `SavedMark` preserves `RepM`, since `RepMarksM`
does not inspect `SavedMark.tokenId`. -/
private theorem repM_set_head_tokenId {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {m : SavedMark} {ms : List SavedMark} (tid : TokenId)
    (hgm : g.marks = m :: ms) (hrep : RepM s k g ctr) :
    RepM s k { g with marks := { m with tokenId := tid } :: ms } ctr := by
  let m' : SavedMark := { m with tokenId := tid }
  have hrevMap : ∀ {α : Type} (f : SavedMark → α), f m' = f m →
      (m' :: ms).reverse.map f = g.marks.reverse.map f := by
    intro α f hf; rw [hgm]; simp [hf]
  have hmap : ∀ {α : Type} (f : SavedMark → α), f m' = f m →
      (m' :: ms).map f = g.marks.map f := by
    intro α f hf; rw [hgm]; simp [hf]
  have hmem : ∀ x ∈ m' :: ms, x = m' ∨ x ∈ g.marks := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | htl
    · exact .inl rfl
    · exact .inr (hgm ▸ List.mem_cons_of_mem _ htl)
  have hmMem : m ∈ g.marks := hgm ▸ List.mem_cons_self
  have hget : ∀ pos x, (m' :: ms)[pos]? = some x →
      (pos = 0 ∧ x = m') ∨ (0 < pos ∧ g.marks[pos]? = some x) := by
    intro pos x hx
    cases pos with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; exact .inl ⟨rfl, hx.symm⟩
    | succ p => exact .inr ⟨Nat.zero_lt_succ p, by rw [hgm]; exact hx⟩
  have hm0 : g.marks[0]? = some m := by rw [hgm]; rfl
  have hlen : (m' :: ms).length = g.marks.length := by rw [hgm]; rfl
  have hvmj : ∀ {K V : Type} [DecidableEq K] (field : parse.views.ModuleViews → storage.Map K V),
      ViewMapJournaled field s.views g.marks → ViewMapJournaled field s.views (m' :: ms) := by
    intro K V _ field hv
    refine ⟨?_, ?_⟩
    · simpa only [hrevMap (fun x => mapSnap (field x.inpC.views)) rfl] using hv.1
    · intro x hx; rcases hmem x hx with rfl | hx'; exact hv.2 m hmMem; exact hv.2 x hx'
  have hm1 := hrep.marks
  refine { hrep with
    caches := { hrep.caches with }
    jobs := { hrep.jobs with model := { hrep.jobs.model with } }
    marks := ?_ }
  exact
    { mark := fun pos x hx => by
        rcases hget pos x hx with ⟨rfl, rfl⟩ | ⟨_, hx'⟩
        · have h0 := hm1.mark 0 m hm0; rw [hlen]; exact { h0 with }
        · have hp := hm1.mark pos x hx'; rw [hlen]; exact hp
      readers := by rw [hlen]; exact hm1.readers
      transaction := by rw [hm1.transaction, hgm]; rfl
      parents := fun pos x hx => by
        rcases hget pos x hx with ⟨rfl, rfl⟩ | ⟨hpos, hx'⟩
        · have h0 := hm1.parents 0 m hm0; rw [hgm] at h0; exact h0
        · cases pos with
          | zero => cases hpos
          | succ p =>
            have hp := hm1.parents (p + 1) x hx'; rw [hgm] at hp; exact hp
      owners := ⟨by rw [hmap (·.cp.owner) rfl]; exact hm1.owners.1,
        fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.owners.2 m hmMem; exact hm1.owners.2 x hx'⟩
      journaled := by rw [hrevMap (·.e0) rfl]; exact hm1.journaled
      modules := hvmj (·.modules) hm1.modules
      ordinals := hvmj (·.ordinals_by_name) hm1.ordinals
      artifacts := hvmj (·.artifacts) hm1.artifacts
      copies := hvmj (·.copies) hm1.copies
      copyOf := hvmj (·.copy_of) hm1.copyOf
      ownerUndo :=
        ⟨by rw [hrevMap (fun x => ModuleCodec.ownerSnapshot x.inpC.views.owners) rfl]; exact hm1.ownerUndo.1,
         fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.ownerUndo.2.1 m hmMem; exact hm1.ownerUndo.2.1 x hx',
         fun h => by cases h⟩
      repeatedWF := hm1.repeatedWF
      parentsIdentitiesWF := hm1.parentsIdentitiesWF
      viewChain := by rw [hrevMap (·.inpC.views) rfl]; exact hm1.viewChain
      chain := by rw [hrevMap (·.inpC.t) rfl]; exact hm1.chain
      nameChain := by rw [hrevMap (·.inpC.env) rfl]; exact hm1.nameChain
      depUndo := fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.depUndo m hmMem; exact hm1.depUndo x hx'
      outermost := fun h => by cases h
      depUndoDesc := by rw [hmap (·.cp.dependency_undo.val) rfl]; exact hm1.depUndoDesc
      outermostUndo := fun x hx => by
        cases ms with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hx; subst hx
          exact hm1.outermostUndo m (by rw [hgm]; rfl)
        | cons y ys =>
          have hlast : (m' :: y :: ys).getLast? = (y :: ys).getLast? := by simp
          rw [hlast] at hx
          exact hm1.outermostUndo x (by rw [hgm]; simpa using hx)
      constant := fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.constant m hmMem; exact hm1.constant x hx'
      natives := fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.natives m hmMem; exact hm1.natives x hx'
      savedBaseLen := fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.savedBaseLen m hmMem; exact hm1.savedBaseLen x hx'
      savedPackedHints := fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.savedPackedHints m hmMem; exact hm1.savedPackedHints x hx'
      savedBaseImage := fun x hx => by rcases hmem x hx with rfl | hx'; exact hm1.savedBaseImage m hmMem; exact hm1.savedBaseImage x hx'
      model :=
        { lenEq := hlen.trans hm1.model.lenEq
          markBounds := hm1.model.markBounds
          markDesc := hm1.model.markDesc
          markArtBounds := hm1.model.markArtBounds
          markArtDesc := hm1.model.markArtDesc
          markIdentity := fun pos hpos => by
            cases pos with
            | zero =>
              have h0 := hm1.model.markIdentity 0 (hlen ▸ hpos)
              simpa only [hgm, List.getElem_cons_zero] using h0
            | succ p =>
              have hp := hm1.model.markIdentity (p + 1) (hlen ▸ hpos)
              simpa only [hgm, List.getElem_cons_succ] using hp
          markChecked := fun pos hpos => hm1.model.markChecked pos (hlen ▸ hpos) }
      markViews := fun pos x mk hx hmk => by
        rcases hget pos x hx with ⟨rfl, rfl⟩ | ⟨_, hx'⟩
        · exact hm1.markViews 0 m mk hm0 hmk
        · exact hm1.markViews pos x mk hx' hmk
      rootView := fun pos x mk hx hmk hv => by
        rcases hget pos x hx with ⟨rfl, rfl⟩ | ⟨_, hx'⟩
        · exact hm1.rootView 0 m mk hm0 hmk hv
        · exact hm1.rootView pos x mk hx' hmk hv }

/-- Simple-host single-step proof for `.session (.flush j)` (both `Ok ()` and `Err`). -/
private theorem dag_step_local_session_flush {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId}
    {ret : MultiProcess.CallReturn (.session (.flush j))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.flush j), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.flush j), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.flush j), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used List.nil (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.flush j), ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    have hcore : ∃ k',
        Model.KM.Step MultiProcess.blake3 (kPre j) (.session .flush) (match ret with | .Ok _ => .ok | .Err _ => .err) k' ∧
        ArenasExtend s out ∧
        QuotEqNameM6 k' ∧
        Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
        ModOuterBoundsArtifacts k' ∧
        (if k'.failed then RepMFailed out k' (gPre j) (ctrPre j) else RepM out k' (gPre j) (ctrPre j)) ∧
        (ret = .Ok () → k' = (kPre j).flushed) ∧
        (∀ e, ret = .Err e → k' = { kPre j with failed := true }) := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed with
      | true =>
        simp only [hf, ↓reduceIte] at hl
        have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.Input.flush s).eval
            (Leap.Host.Twin.Body.Kernel.parse.Input.flush s).entry used = .ok ((ret, out), []) := by
          simpa only [BodyRun, List.append_nil] using hrun'
        obtain ⟨err, hretEq, houtEq⟩ := failedFlushRun hl.failed.1 hrun0
        rw [hretEq, houtEq]
        have hkF : ({ kPre j with failed := true } : Model.KM) = kPre j := by
          cases hkj : kPre j; simp only [hkj] at hf; subst hf; rfl
        exact ⟨kPre j, hkF ▸ .flushRefused, ArenasExtend.refl s, (hsim.allModelInv j).2.1,
          (hsim.allModelInv j).2.2, hsim.modOuterBound j, by simpa only [hf, ↓reduceIte] using hl,
          (fun h => by cases h), fun _ _ => hkF.symm⟩
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k', hstepK, hExt, hok, herr⟩ :=
          flush_repM_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 replies hrun'
        cases ret with
        | Ok u =>
          cases u
          obtain ⟨rfl, _, _, hrep'⟩ := hok rfl
          exact ⟨(kPre j).flushed, hstepK, hExt, quotEqNameM6_of_flushed (hsim.allModelInv j).2.1,
            (hsim.allModelInv j).2.2.of_flushed, hsim.modOuterBound j,
            by simpa only [Model.KM.flushed, hf, Bool.false_eq_true, ↓reduceIte] using hrep',
            (fun _ => rfl), (fun _ h => by cases h)⟩
        | Err e =>
          obtain ⟨rfl, hfail'⟩ := herr e rfl
          exact ⟨{ kPre j with failed := true }, hstepK, hExt, (hsim.allModelInv j).2.1,
            (hsim.allModelInv j).2.2, hsim.modOuterBound j, by simpa only [↓reduceIte] using hfail',
            (fun h => by cases h), fun _ _ => rfl⟩
    obtain ⟨k', hstepK, hExt, hquot', hcert', hmodB', hrep', hokK, herrK⟩ := hcore
    have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
    have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
        MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
        ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
    have hsyncJ : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k (i + 1) j) ∧
        (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
          settledCount (MultiProcess.settledDeclsState F W ms ren k (i + 1) j).decls ∧
        (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
          k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls)) := by
      cases ret with
      | Ok u =>
        cases u
        have hk'Eq := hokK rfl; subst hk'Eq
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = (MultiProcess.settledDeclsState F W ms ren k i j).settle := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        rw [haccJ]
        have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
          intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
        have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
          rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
        have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
          List.Sublist.length_le (List.takeWhile_sublist _)
        refine ⟨acceptedSyncM6_of_settle (hsync j), hscPost ▸ hscLe, ?_⟩
        rw [Model.KM.toK_flushed]
        exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
      | Err e =>
        have hk'Eq := herrK e rfl; subst hk'Eq
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        rw [haccJ]
        exact ⟨⟨(hsync j).declsEq, (hsync j).settledPrefix, (hsync j).settledLeChecked,
          (hsync j).savedLen, (hsync j).savedAt⟩, le_rfl, rfl⟩
    refine ⟨ren ⟨k, i⟩, Function.update kPre j k', gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      simpa only [Function.update_eq_self] using
        hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl hrep' hinv' hquot' hcert' hmodB'
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq]
      by_cases hxj : x = j
      · subst x; rw [Function.update_self]; exact hsyncJ.1
      · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false,
          ↓reduceIte, Function.update_self]
        refine ⟨[], [], ?_⟩
        cases ret with
        | Ok u =>
          cases u
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
          exact kmStep_toK_session rfl hstepK (.inl rfl)
        | Err e =>
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
          exact kmStep_toK_session rfl hstepK (.inl rfl)
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.flush j), ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
    · refine
        { built := fun _ _ h => by cases h; trivial
          inspected := fun _ _ h => by cases h; trivial
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by
            by_cases hxj : x = j
            · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
            · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
          otherInput := fun x hx => by
            have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
            exact hmsOther x hne
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq]
      by_cases hxj : x = j
      · subst x; rw [Function.update_self]; exact hsyncJ.2
      · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step proof for `.session (.declare j raw)` (both `Ok ()` and `Err`).
Connects the live DAG dispatcher directly to `declare_repM_runP` and `failedDeclareRun`. -/
private theorem dag_step_local_session_declare {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {raw : declaration.Declaration}
    {ret : MultiProcess.CallReturn (.session (.declare j raw))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.declare j raw), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.declare j raw), ret⟩ post draws')
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.declare j raw), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun0 : (Leap.Host.Twin.Body.Kernel.declaration.Input.declare s raw).eval
        (Leap.Host.Twin.Body.Kernel.declaration.Input.declare s raw).entry used = .ok ((ret, out), []) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.declare j raw), ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    have hcore : ∃ k' g',
        g'.marks = (gPre j).marks ∧
        ArenasExtend s out ∧
        Model.KM.Inv k' ∧
        QuotEqNameM6 k' ∧
        Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
        ModOuterBoundsArtifacts k' ∧
        (if k'.failed then RepMFailed out k' g' (ctrPre j) else RepM out k' g' (ctrPre j)) ∧
        (ret = .Ok () → ∃ d, DenotesDeclaration s raw d ∧
          Model.KM.Step MultiProcess.blake3 (kPre j) (.session (.declare d)) .ok k') ∧
        (∀ e, ret = .Err e → k' = kPre j ∨ k' = { kPre j with failed := true }) := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed with
      | true =>
        simp only [hf, ↓reduceIte] at hl
        obtain ⟨⟨err, hretEq⟩, houtEq⟩ := failedDeclareRun hl.failed.1 hrun0
        rw [hretEq, houtEq]
        exact ⟨kPre j, gPre j, rfl, ArenasExtend.refl s, (hsim.allModelInv j).1, (hsim.allModelInv j).2.1,
          (hsim.allModelInv j).2.2, hsim.modOuterBound j, by simpa only [hf, ↓reduceIte] using hl,
          (fun h => by cases h), fun _ _ => .inl rfl⟩
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k', g', hmarksEq, hExt, hok, herr⟩ :=
          declare_repM_runP (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 (hsim.allModelInv j).2.1
            (Leap.Host.PureRun.SimpleReplies.allLegal replies) (Leap.Host.PureRun.bodyAt_of hrun0)
        cases ret with
        | Ok u =>
          cases u
          obtain ⟨d, hden, hquot', _, hstepK, hrep'⟩ := hok rfl
          have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
          have hcert' := Model.ArtifactsCertified.of_localStep hnc (hsim.allModelInv j).1
            (hsim.allModelInv j).2.2 hstepK (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          have hmodB' : ModOuterBoundsArtifacts k' := by
            cases hstepK <;> exact hsim.modOuterBound j
          exact ⟨k', g', hmarksEq, hExt, hinv', hquot', hcert', hmodB',
            by simpa only [hrep'.notFailed.2, Bool.false_eq_true, ↓reduceIte] using hrep',
            (fun _ => ⟨d, hden, hstepK⟩), (fun _ h => by cases h)⟩
        | Err e =>
          obtain ⟨⟨d, hstepK⟩, hokF, hfailF⟩ := herr e rfl
          have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
          have hcert' := Model.ArtifactsCertified.of_localStep hnc (hsim.allModelInv j).1
            (hsim.allModelInv j).2.2 hstepK (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          have hmodB' : ModOuterBoundsArtifacts k' := by
            cases hkf : k'.failed with
            | false => rw [(hokF hkf).1]; exact hsim.modOuterBound j
            | true => rw [(hfailF hkf).1]; exact hsim.modOuterBound j
          have hquot' : QuotEqNameM6 k' := by
            cases hkf : k'.failed with
            | false => rw [(hokF hkf).1]; exact (hsim.allModelInv j).2.1
            | true => rw [(hfailF hkf).1]; exact (hsim.allModelInv j).2.1
          have hrep' : if k'.failed then RepMFailed out k' g' (ctrPre j) else RepM out k' g' (ctrPre j) := by
            cases hkf : k'.failed with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (hokF hkf).2
            | true => simp only [↓reduceIte]; exact (hfailF hkf).2
          have hor : k' = kPre j ∨ k' = { kPre j with failed := true } := by
            cases hkf : k'.failed with
            | false => exact .inl (hokF hkf).1
            | true => exact .inr (hfailF hkf).1
          exact ⟨k', g', hmarksEq, hExt, hinv', hquot', hcert', hmodB', hrep',
            (fun h => by cases h), fun _ _ => hor⟩
    obtain ⟨k', g', hmarksEq, hExt, hinv', hquot', hcert', hmodB', hrep', hokK, herrK⟩ := hcore
    have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
        MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
        ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
    have hmodelJ : ModelEventSimM6 tr ms k i j ⟨.session (.declare j raw), ret⟩ (kPre j) k' := by
      unfold ModelEventSimM6
      simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases ret with
      | Ok u =>
        cases u
        obtain ⟨d, hden, hstepK⟩ := hokK rfl
        exact ⟨d, by rw [hmsPre.1 j s hlive]; exact meaningOfInput_readDecl_iff.mpr hden, hstepK⟩
      | Err e => exact herrK e rfl
    have hsyncJ : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k (i + 1) j) ∧
        (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
          settledCount (MultiProcess.settledDeclsState F W ms ren k (i + 1) j).decls ∧
        (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
          k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls)) := by
      have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j =
          MultiProcess.stepOwn (ms k i j) ⟨.session (.declare j raw), ret⟩ (MultiProcess.settledDeclsState F W ms ren k i j) := by
        conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
          ne_eq, not_true_eq_false, ↓reduceIte]
      rw [haccJ]
      cases ret with
      | Ok u =>
        cases u
        refine ⟨acceptedSyncM6_declare_ok (hsim.allModelInv j).1 (hsync j) hmodelJ, ?_⟩
        obtain ⟨d, hden, hstepK⟩ := hokK rfl
        have hread : (ms k i j).readDecl raw = some d := by
          rw [hmsPre.1 j s hlive]; exact meaningOfInput_readDecl_iff.mpr hden
        have hnames : ((MultiProcess.settledDeclsState F W ms ren k i j).decls.flatMap fun p => Decl.primaryNames p.1) =
            (kPre j).toK.entries.flatMap (fun e => Decl.primaryNames e.decl) := by
          simpa [List.flatMap_map] using congrArg (List.flatMap Decl.primaryNames) (hsync j).declsEq
        have hlenCut : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤ (kPre j).toK.entries.length :=
          (hsync j).settledLeChecked.trans (Leap.Statement.checkedPrefix_length_le _)
        cases hstepK with
        | declareIdentical _ identical =>
          have hpres := allPresent_of_effectiveIdentical (hsim.allModelInv j).1 identical
          simp only [MultiProcess.stepOwn, hread, hnames, hpres, ↓reduceIte, le_rfl, and_self]
        | declareNow _ _ rows _ _ _ | declareDeferred _ _ rows _ =>
          have habs := not_allPresent_of_rowsOf (Leap.Statement.inv_entries (hsim.allModelInv j).1.base) rows
          simp only [MultiProcess.stepOwn, hread, hnames, habs, Bool.false_eq_true, ↓reduceIte]
          rw [settledCount_append_false]
          refine ⟨le_rfl, ?_⟩
          simp only [Model.KM.toK, List.map_append, List.map_cons, List.map_nil]
          exact (List.take_append_of_le_length hlenCut).symm
      | Err e =>
        simp only [MultiProcess.stepOwn]
        rcases herrK e rfl with rfl | rfl
        · exact ⟨hsync j, le_rfl, rfl⟩
        · exact ⟨⟨(hsync j).declsEq, (hsync j).settledPrefix, (hsync j).settledLeChecked,
            (hsync j).savedLen, (hsync j).savedAt⟩, le_rfl, rfl⟩
    refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g', cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      exact hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub hmarksEq hrep' hinv' hquot' hcert' hmodB'
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq]
      by_cases hxj : x = j
      · subst x; rw [Function.update_self]; exact hsyncJ.1
      · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
    · intro x
      by_cases hxj : x = j
      · subst x; rw [Function.update_self]; exact hmodelJ
      · unfold ModelEventSimM6
        have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.declare j raw), ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
    · refine
        { built := fun _ _ h => by cases h; trivial
          inspected := fun _ _ h => by cases h; trivial
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by
            by_cases hxj : x = j
            · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
            · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
          otherInput := fun x hx => by
            have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
            exact hmsOther x hne
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun iid0 raw0 h => by
            cases h
            obtain ⟨d, hden, _⟩ := hokK rfl
            rw [hmsPre.1 j s hlive, meaningOfInput_readDecl_iff.mpr hden]
            rfl
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      by_cases hxj : x = j
      · subst x; rw [Function.update_self, hmarksEq] at hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
      · rw [Function.update_of_ne hxj] at hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq]
      by_cases hxj : x = j
      · subst x; rw [Function.update_self]; exact hsyncJ.2
      · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Ownership of a live session token `tid` implies the top mark on `kPre j`, `gPre j`,
and `cpStackPre j` is that `.session tid` checkpoint. -/
private theorem session_tx_owner_implies_top {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {pre : Layered.Host.SimpleStateM6} {draws : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {j : InputId} {s : parse.Input} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hFk : F[k]? = some tr)
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hsync : AcceptedSyncM6 (kPre j) (MultiProcess.settledDeclsState F W ms ren k i j))
    (hcp : cpStackPre j = MultiProcess.cpStackAt tr i j)
    (live : pre.inputs j = some s) (htok : pre.tokens tid = some cp)
    (htx : s.transaction = some cp.owner) :
    ∃ m ms0 sm srest cpRest,
      (kPre j).marks = m :: ms0 ∧
      (gPre j).marks = sm :: srest ∧
      cpStackPre j = .session tid :: cpRest ∧
      m.kind = .session ∧ sm.cp = cp := by
  have hm : RepMarksM s (kPre j) (gPre j) (ctrPre j) := by
    have hl := hsim.liveInv j s live
    cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
    · exact hl.marks
    · exact hl.marks
  have hhead : (gPre j).marks.head?.map (·.cp.owner) = some cp.owner :=
    hm.transaction.symm.trans htx
  cases hgm : (gPre j).marks with
  | nil => rw [hgm] at hhead; cases hhead
  | cons sm srest =>
    rw [hgm] at hhead
    have hownEq : sm.cp.owner = cp.owner := Option.some.inj hhead
    have htopCp : (cpStackPre j)[0]? = some (.session tid) := by
      by_contra hne
      exact hsim.tokens.openMarkSessionDisjoint j s 0 sm tid cp live (by rw [hgm]; rfl) hne htok hownEq.symm
    cases hcpList : cpStackPre j with
    | nil => rw [hcpList] at htopCp; cases htopCp
    | cons top cpRest =>
      rw [hcpList] at htopCp
      have htopEq : top = .session tid := Option.some.inj htopCp
      subst htopEq
      have hlenK : (kPre j).marks.length = srest.length + 1 := by
        have := hm.model.lenEq; rw [hgm] at this; simp only [List.length_cons] at this; exact this.symm
      cases hkm : (kPre j).marks with
      | nil => rw [hkm] at hlenK; simp at hlenK
      | cons m ms0 =>
        have hmKind : m.kind = .session := by
          have hlenSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved.length = (kPre j).marks.length :=
            hsync.savedLen
          have h0 := (hsync.savedAt 0 (by rw [hkm]; simp)).1
          have hsv0 : (MultiProcess.settledDeclsState F W ms ren k i j).saved[0]? =
              some ((MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'(by rw [hlenSaved, hkm]; simp)) :=
            List.getElem?_eq_getElem _
          have hmap0 : ((MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst)[0]? =
              some ((MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'(by rw [hlenSaved, hkm]; simp)).1 := by
            rw [List.getElem?_map, hsv0]; rfl
          rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp, hcpList] at hmap0
          have htag : ((MultiProcess.settledDeclsState F W ms ren k i j).saved[0]'(by rw [hlenSaved, hkm]; simp)).1 =
              .session tid := Option.some.inj hmap0.symm
          have hmk0 : ((kPre j).marks[0]'(by rw [hkm]; simp)).kind = m.kind := by simp [hkm]
          rw [htag, hmk0] at h0
          cases hmk : m.kind <;> simp [hmk] at h0 ⊢
        have hsmCp : cp = sm.cp :=
          ((hsim.tokens.inputMarks j s live).2.1 0 tid sm (by rw [hcpList]; rfl) (by rw [hgm]; rfl)).2 cp htok
        exact ⟨m, ms0, sm, srest, cpRest, rfl, rfl, rfl, hmKind, hsmCp.symm⟩

/-- `AcceptedSyncM6` preservation on a session `commitCp .Ok ()` (settle + pop top session mark). -/
private theorem acceptedSyncM6_of_sessionCommit {k : Model.KM} {m : Model.Mark} {ms : List Model.Mark}
    {st : MultiProcess.SettledState} {tid : TokenId} {snap : List (Model.Decl × Bool)}
    {restSv : List (MultiProcess.OpenCheckpoint × List (Model.Decl × Bool))}
    (hs : AcceptedSyncM6 k st) (hkm : k.marks = m :: ms)
    (hsaved : st.saved = (.session tid, snap) :: restSv) :
    AcceptedSyncM6 { k.flushed with marks := ms } { st.settle with saved := restSv } := by
  have hset := acceptedSyncM6_of_settle hs
  refine ⟨hset.declsEq, hset.settledPrefix, hset.settledLeChecked, ?_, ?_⟩
  · have hlen := hset.savedLen
    simpa only [MultiProcess.SettledState.settle, hsaved, Model.KM.flushed, hkm, List.length_cons,
      Nat.add_right_cancel_iff] using hlen
  · intro r hr
    have hlt : r + 1 < ({ k.flushed with marks := k.marks } : Model.KM).marks.length := by
      simpa only [hkm, List.length_cons] using Nat.succ_lt_succ hr
    have hsat := hset.savedAt (r + 1) (by simpa only [Model.KM.flushed] using hlt)
    simpa only [MultiProcess.SettledState.settle, hsaved, Model.KM.flushed, Model.KM.toK, hkm, List.getElem_cons_succ] using hsat

/-- Simple-host single-step proof for `.session (.inspect j op)` (all 11 `InspectOp` constructors,
healthy or poisoned). -/
private theorem dag_step_local_session_inspect {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {op : InspectOp}
    {ret : MultiProcess.CallReturn (.session (.inspect j op))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.inspect j op), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.inspect j op), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.inspect j op), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre := by
      cases out
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.inspect j op), ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
      intro x; rw [hmsPost, hpost]; dsimp only
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    have hpacked : RepPacked s (gPre j).rows := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      · exact hl.packed
      · exact hl.packed
    have hda : DenotationArenasOK s := ⟨hpacked.keys.keys, hpacked.terms.phys, hpacked.termNames⟩
    have hlegal := Leap.Host.PureRun.SimpleReplies.allLegal replies
    refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      exact
        { freshInputs := hsim.freshInputs
          liveInv := hsim.liveInv
          allModelInv := hsim.allModelInv
          modOuterBound := hsim.modOuterBound
          frozenCert := hsim.frozenCert
          tokens :=
            { tokenOwnerInj := hsim.tokens.tokenOwnerInj
              modOwnerInj := hsim.tokens.modOwnerInj
              modDistinct := hsim.tokens.modDistinct
              disjointOwners := hsim.tokens.disjointOwners
              heldDrawn := fun o ho => let ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm =>
                let ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx hm; ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := hsim.tokens.tokensLt
              modTokensLt := hsim.tokens.modTokensLt
              inputMarks := hsim.tokens.inputMarks
              openMarkSessionDisjoint := hsim.tokens.openMarkSessionDisjoint
              openMarkModDisjoint := hsim.tokens.openMarkModDisjoint } }
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
        cases op with
        | getDecl rawName =>
          cases ret with
          | Err e => exact ⟨[], [], by simp [ModelEventSim, Call.targetInput]⟩
          | Ok rawRow =>
            have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.get_decl s rawName).eval
                (Leap.Host.Twin.Body.Kernel.parse.Input.get_decl s rawName).entry used =
                .ok (.Ok rawRow, []) := by
              simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
                Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
                Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
            have hop : parse.Input.get_decl s rawName = .ok (.Ok rawRow) :=
              Leap.Host.Transfer.parse.Input.get_decl_src
                (fun fm hf => (hpacked.declsFlat.flatOK fm hf).1) hpacked.keys.keys.tables.1 hlegal hrun'
            have hhit : (gPre j).rows rawName = some rawRow :=
              (env_get_rows hpacked.envRows rawName rawRow).mp hop
            rw [hmsEq j, hmsPre.1 j s hlive]
            refine ⟨trivial, ?_⟩
            have hl := hsim.liveInv j s hlive
            cases hf : (kPre j).failed with
            | false =>
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
              obtain ⟨row, hmem, hden⟩ := hl.views.effectiveBackward rawName rawRow hhit
              have hdn : DenotesName s rawName row.name :=
                hpacked.envRows.names rawName rawRow hhit ▸ hden.name
              refine ⟨row.name, eraseQuotMetaRow row, meaningOfInput_name_iff.mpr hdn,
                meaningOfInput_readRow_of_denotes hden, rfl, ?_, fun _ => ⟨row, hmem, rfl⟩⟩
              intro r hr hrnm
              obtain ⟨h, raw', hraw', hden'⟩ := hl.views.effectiveForward r hr
              have hdh : DenotesName s h row.name := by
                rw [← hrnm, ← hpacked.envRows.names h raw' hraw']; exact hden'.name
              rw [DenotesName.inj hpacked.keys.keys hdh hdn, hhit] at hraw'
              cases Option.some.inj hraw'
              exact Option.some.inj ((meaningOfInput_readRow_of_denotes hden).symm.trans
                (meaningOfInput_readRow_of_denotes hden'))
            | true =>
              simp only [hf, ↓reduceIte] at hl
              obtain ⟨row, hden⟩ := denotesRow_total_of_arenas hda hpacked.envNames hpacked.envHandles
                hpacked.quotValid hhit
              have hdn : DenotesName s rawName row.name :=
                hpacked.envRows.names rawName rawRow hhit ▸ hden.name
              refine ⟨row.name, eraseQuotMetaRow row, meaningOfInput_name_iff.mpr hdn,
                meaningOfInput_readRow_of_denotes hden, rfl, ?_, fun h => by cases h⟩
              intro r hr hrnm
              obtain ⟨h, raw', hraw', hden'⟩ := hl.effectiveForward r hr
              have hdh : DenotesName s h row.name := by
                rw [← hrnm, ← hpacked.envRows.names h raw' hraw']; exact hden'.name
              rw [DenotesName.inj hpacked.keys.keys hdh hdn, hhit] at hraw'
              cases Option.some.inj hraw'
              exact Option.some.inj ((meaningOfInput_readRow_of_denotes hden).symm.trans
                (meaningOfInput_readRow_of_denotes hden'))
        | nameKey _ | nameText _ | nameCount | getLevel _ | getNode _ | termCounts
        | visibleConstant _ | declared _ | repeated _ | viewGeneration =>
          exact ⟨[], [], by simp [ModelEventSim, Call.targetInput]⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.inspect j op), ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
    · refine
        { built := fun _ _ h => by cases h; trivial
          inspected := fun _ _ h => by
            cases h
            cases op with
            | nameKey n =>
              have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.name_key s n).eval
                  (Leap.Host.Twin.Body.Kernel.parse.Input.name_key s n).entry used = .ok (ret, []) := by
                simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
                  Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
                  Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
              have hop : parse.Input.name_key s n = .ok ret :=
                Leap.Host.Transfer.parse.Input.name_key_src hpacked.keys.keys.tables.2.1 hlegal hrun'
              change env.Environment.name_key s.env n = .ok ret at hop
              unfold env.Environment.name_key at hop
              obtain ⟨i1, hi1, hop⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hop
              have hi1Eq : i1 = UScalar.cast .Usize n := (Result.ok_injective hi1).symm
              subst hi1Eq
              have hcell := arenaCell_of_index (α := env.NameKey) hop
              rw [Layered.Terms.cast_usize_val] at hcell
              have hlt : n.val < arenaLen s.env.name_keys :=
                hpacked.keys.keys.tables.2.1.some_lt hcell
              obtain ⟨nm, hdn⟩ := denotesName_total_of_wf hpacked.keys.keys hlt
              simp only [InspectionAgrees, hmsEq j, hmsPre.1 j s hlive]
              refine ⟨nm, meaningOfInput_readNameKey_iff.mpr ?_, meaningOfInput_name_iff.mpr hdn⟩
              cases hdn with
              | root hc => rw [hcell] at hc; cases hc; rfl
              | str hc hs hp' => rw [hcell] at hc; cases hc; exact ⟨_, _, hp', hs, rfl⟩
              | num hc hp' => rw [hcell] at hc; cases hc; exact ⟨_, hp', rfl⟩
            | getLevel l =>
              have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.get_level s l).eval
                  (Leap.Host.Twin.Body.Kernel.parse.Input.get_level s l).entry used = .ok (ret, []) := by
                simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
                  Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
                  Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
              have hop : parse.Input.get_level s l = .ok ret :=
                Leap.Host.Transfer.parse.Input.get_level_src hpacked.terms.phys.levels.mem hlegal hrun'
              obtain ⟨i1, hi1, hop⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hop
              have hi1Eq : i1 = UScalar.cast .Usize l := (Result.ok_injective hi1).symm
              subst hi1Eq
              have hcell := arenaCell_of_index (α := level_ast.Univ) hop
              rw [Layered.Terms.cast_usize_val] at hcell
              obtain ⟨lv, hdl⟩ := denotesLevel_total_of_arenas hda (hpacked.terms.phys.levels.mem.some_lt hcell)
              simp only [InspectionAgrees, hmsEq j, hmsPre.1 j s hlive]
              refine ⟨lv, meaningOfInput_readUniv_iff.mpr ?_, meaningOfInput_level_iff.mpr hdl⟩
              cases hdl with
              | zero hc => rw [hcell] at hc; cases hc; rfl
              | param hc hn => rw [hcell] at hc; cases hc; exact ⟨_, hn, rfl⟩
              | succ hc ha => rw [hcell] at hc; cases hc; exact ⟨_, ha, rfl⟩
              | max hc ha hb => rw [hcell] at hc; cases hc; exact ⟨_, _, ha, hb, rfl⟩
              | imax hc ha hb => rw [hcell] at hc; cases hc; exact ⟨_, _, ha, hb, rfl⟩
            | getNode e =>
              have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.get_node s e).eval
                  (Leap.Host.Twin.Body.Kernel.parse.Input.get_node s e).entry used = .ok (ret, []) := by
                simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
                  Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
                  Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
              have hts := hpacked.terms.phys.store.terms.store
              have hop : parse.Input.get_node s e = .ok ret :=
                Leap.Host.Transfer.parse.Input.get_node_src
                  (fun st hst => by
                    cases Result.ok_injective hst
                    exact ⟨hts.packed, hts.extra, hts.level_args, hts.nats, hts.strs⟩)
                  hlegal hrun'
              obtain ⟨sc1, hsc1, hop⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hop
              have hsc1Eq : sc1 = s.t.scope := (Result.ok_injective hsc1).symm
              subst hsc1Eq
              have hcell := Layered.Check.termCell_of_unpack_ok hpacked.terms.phys.store.terms hop
              obtain ⟨tm, hdt⟩ := denotesTerm_total_of_arenas hda (Leap.Refinement.Terms.termCell_some_lt hts.packed hcell)
              simp only [InspectionAgrees, hmsEq j, hmsPre.1 j s hlive]
              refine ⟨tm, meaningOfInput_readNode_iff.mpr ?_, meaningOfInput_term_iff.mpr hdt⟩
              cases hdt with
              | bound hc => rw [hcell] at hc; cases hc; rfl
              | free hc => rw [hcell] at hc; cases hc; rfl
              | sort hc hl => rw [hcell] at hc; cases hc; exact ⟨_, hl, rfl⟩
              | const hc hn hls => rw [hcell] at hc; cases hc; exact ⟨_, _, hn, hls, rfl⟩
              | app hc hf' ha => rw [hcell] at hc; cases hc; exact ⟨_, _, hf', ha, rfl⟩
              | lam hc hd hb => rw [hcell] at hc; cases hc; exact ⟨_, _, hd, hb, rfl⟩
              | pi hc hd hb => rw [hcell] at hc; cases hc; exact ⟨_, _, hd, hb, rfl⟩
              | letE hc hty hv hb => rw [hcell] at hc; cases hc; exact ⟨_, _, _, hty, hv, hb, rfl⟩
              | proj hc hn ha => rw [hcell] at hc; cases hc; exact ⟨_, _, hn, ha, rfl⟩
              | natLit hc => rw [hcell] at hc; cases hc; rfl
              | strLit hc => rw [hcell] at hc; cases hc; rfl
            | getDecl _ | nameText _ | nameCount | termCounts | visibleConstant _
            | declared _ | repeated _ | viewGeneration => simp only [InspectionAgrees]
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
          otherInput := fun x _ => hmsEq x
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr (hpost ▸ hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Shared post-step assembly for session builder calls (`strName`, `numName`, `level`, `node`),
which preserve `kPre`, `gPre`, `cpStackPre`, and extend `s` to `out`. -/
private theorem dag_step_local_session_builder_finish {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {c : Call} {ret : CallReturn c}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {s out : parse.Input}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session c, ret⟩)
    (htgt : Call.targetInput c = some j)
    (hbCall : (∃ pfx str, c = .mkStrName j pfx str) ∨ (∃ pfx num, c = .mkNumName j pfx num) ∨
      (∃ u, c = .level j u) ∨ (∃ e, c = .node j e))
    (hlive : pre.inputs j = some s) (hpost : post = pre.updateInput j out)
    (hdrawsSub : ∀ q, q ∈ draws → q ∈ draws')
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hExt : ArenasExtend s out)
    (hrep' : if (kPre j).failed then RepMFailed out (kPre j) (gPre j) (ctrPre j)
      else RepM out (kPre j) (gPre j) (ctrPre j))
    (hbuilt : BuilderAgrees (ms k i) ⟨c, ret⟩ (ms k (i + 1))) :
    DagStepPost F W ms ren k i tr ⟨.session c, ret⟩ post draws' kPre cpStackPre := by
  have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
  have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session c, ret⟩ (cpStackPre x) = cpStackPre x := by
    intro x
    rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (unfold MultiProcess.cpStep; split <;> rfl)
  have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
    intro x hne; rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hmsJ : ms k (i + 1) j = meaningOfInput out := by
    rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
  have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
    rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn];
       by_cases h : ¬ (some j = some x) <;> simp [h])
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h)
  refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hpost
    simpa only [Function.update_eq_self] using
      hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl hrep'
        (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
  · intro x; exact (hcpEq x).symm
  · intro x; rw [hrenEq, haccEq x]; exact hsync x
  · intro x; unfold ModelEventSimM6
    rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (split
       · rfl
       · exact ⟨[], [], by simp [ModelEventSim, Call.targetInput]⟩)
  · refine
      { built := fun _ _ h => by cases h; exact hbuilt
        inspected := fun _ _ h => by
          cases h
          rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
        named := fun _ _ _ h => by
          rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
        kept := fun x _ => by
          by_cases hxj : x = j
          · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
          · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
        otherInput := fun x hx => by
          have hne : x ≠ j := fun heq => hx (by
            rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
          exact hmsOther x hne
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by
          rcases hbCall with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
      hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step proof for `.session (.strName j pfx text)` (healthy or poisoned). -/
private theorem dag_step_local_session_strName {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {pfx : U32} {text : String}
    {ret : MultiProcess.CallReturn (.session (.mkStrName j pfx text))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.mkStrName j pfx text), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.mkStrName j pfx text), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.mkStrName j pfx text), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published hargs run replies _ leave =>
    rcases args with ⟨⟨s, hsize⟩⟩
    have hlive : pre.inputs j = some s := by
      simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
      cases hinp : pre.inputs j with
      | none => simp [hinp] at hargs
      | some inp =>
        simp only [hinp, dite_eq_left hsize] at hargs
        have hEq : inp = s := congrArg Subtype.val (Option.some.inj hargs)
        rw [hEq]
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hpacked : RepPacked s (gPre j).rows := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      · exact hl.packed
      · exact hl.packed
    have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.str_name s pfx (utf8Slice text hsize)).eval
        (Leap.Host.Twin.Body.Kernel.parse.Input.str_name s pfx (utf8Slice text hsize)).entry used =
        .ok ((ret, out), []) := by
      simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
        Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
        Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
    have hop : parse.Input.str_name s pfx (utf8Slice text hsize) = .ok (ret, out) :=
      Leap.Host.Transfer.parse.Input.str_name_src hpacked.keys.keys.tables.1.base
        hpacked.keys.keys.tables.2.1.base
        (fun fm hf => (hpacked.nameInternFlat.flatOK fm hf).1)
        (fun fm hf => (hpacked.nameMapFlat.flatOK fm hf).1)
        (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    unfold parse.Input.str_name at hop
    obtain ⟨⟨i0, ev'⟩, hsn, hop⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hop)
    have hutf := abi_strToUTF8_eq text hsize
    obtain ⟨hrep', hExt⟩ := DisplayNameProof.repM_decoder_names_step
      (s' := { s with env := ev' }) (hsim.liveInv j s hlive) rfl
      (.str (.refl s.env) (.decoded hutf) hsn) (Layered.Check.ModuleCodec.str_name_decl_frame hsn)
    obtain ⟨_, _, hcell, _⟩ := str_name_tables hpacked.keys.keys.tables hpacked.compactNone hsn
    obtain ⟨_, _, hint⟩ := str_name_intern hpacked.compactNone hsn
    obtain ⟨hshape, -, -⟩ := intern_name_shape hpacked.keys.keys.tables hint
    have hpacked' : RepPacked { s with env := ev' } (gPre j).rows := by
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep'
      · exact hrep'.packed
      · exact hrep'.packed
    have hpfxLt : pfx.val < arenaLen s.env.name_keys := by
      have hlt' := hpacked'.keys.keys.strParent _ _ _ hcell
      rcases hshape _ _ hcell with hold | ⟨hi0, -, -, -⟩
      · exact Nat.lt_trans hlt' (hpacked.keys.keys.tables.2.1.some_lt hold)
      · exact hi0 ▸ hlt'
    obtain ⟨p, hpfx⟩ := denotesName_total_of_wf hpacked.keys.keys hpfxLt
    have hden' : DenotesName { s with env := ev' } i0 (.str p text) :=
      .str hcell hutf (hpfx.mono hExt)
    have hbuilt : BuilderAgrees (ms k i) ⟨.mkStrName j pfx text, i0⟩ (ms k (i + 1)) := by
      dsimp only [BuilderAgrees]
      rw [hmsPre.1 j s hlive, hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
      exact ⟨p, meaningOfInput_name_iff.mpr hpfx, meaningOfInput_name_iff.mpr hden'⟩
    exact dag_step_local_session_builder_finish hFk hevAt rfl (.inl ⟨pfx, text, rfl⟩)
      hlive hpost (simpleReplies_draws_sub replies) hsim hmsPre hmsPost hsync hmarks hfrozens
      hExt hrep' hbuilt

/-- Simple-host single-step proof for `.session (.numName j pfx num)` (healthy or poisoned). -/
private theorem dag_step_local_session_numName {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {pfx : U32} {num : num_bigint.biguint.BigUint}
    {ret : MultiProcess.CallReturn (.session (.mkNumName j pfx num))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.mkNumName j pfx num), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.mkNumName j pfx num), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.mkNumName j pfx num), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hpacked : RepPacked s (gPre j).rows := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      · exact hl.packed
      · exact hl.packed
    have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.num_name s pfx num).eval
        (Leap.Host.Twin.Body.Kernel.parse.Input.num_name s pfx num).entry used =
        .ok ((ret, out), []) := by
      simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
        Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
        Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
    have hop : parse.Input.num_name s pfx num = .ok (ret, out) :=
      Leap.Host.Transfer.parse.Input.num_name_src hpacked.keys.keys.tables.1.base
        hpacked.keys.keys.tables.2.1.base
        (fun fm hf => (hpacked.nameInternFlat.flatOK fm hf).1)
        (fun fm hf => (hpacked.nameMapFlat.flatOK fm hf).1)
        (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    obtain ⟨⟨i0, ev'⟩, hnn, hop⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hop)
    obtain ⟨hrep', hExt⟩ := DisplayNameProof.repM_decoder_names_step
      (s' := { s with env := ev' }) (hsim.liveInv j s hlive) rfl
      (.num hnn) (Layered.Check.ModuleCodec.num_name_decl_frame hnn)
    obtain ⟨_, _, hcell, _⟩ := num_name_tables hpacked.keys.keys.tables hpacked.compactNone hnn
    obtain ⟨_, _, hint⟩ := num_name_intern hpacked.compactNone hnn
    obtain ⟨hshape, -, -⟩ := intern_name_shape hpacked.keys.keys.tables hint
    have hpacked' : RepPacked { s with env := ev' } (gPre j).rows := by
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep'
      · exact hrep'.packed
      · exact hrep'.packed
    have hpfxLt : pfx.val < arenaLen s.env.name_keys := by
      have hlt' := hpacked'.keys.keys.numParent _ _ _ hcell
      rcases hshape _ _ hcell with hold | ⟨hi0, -, -, -⟩
      · exact Nat.lt_trans hlt' (hpacked.keys.keys.tables.2.1.some_lt hold)
      · exact hi0 ▸ hlt'
    obtain ⟨p, hpfx⟩ := denotesName_total_of_wf hpacked.keys.keys hpfxLt
    have hden' : DenotesName { s with env := ev' } i0 (.num p num.val) :=
      .num hcell (hpfx.mono hExt)
    have hbuilt : BuilderAgrees (ms k i) ⟨.mkNumName j pfx num, i0⟩ (ms k (i + 1)) := by
      dsimp only [BuilderAgrees]
      rw [hmsPre.1 j s hlive, hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
      exact ⟨p, meaningOfInput_name_iff.mpr hpfx, meaningOfInput_name_iff.mpr hden'⟩
    exact dag_step_local_session_builder_finish hFk hevAt rfl (.inr (.inl ⟨pfx, num, rfl⟩))
      hlive hpost (simpleReplies_draws_sub replies) hsim hmsPre hmsPost hsync hmarks hfrozens
      hExt hrep' hbuilt

/-- Pure term-arena growth (`s' = { s with t := t' }`) preserves both `RepM` and `RepMFailed`. -/
private theorem repM_of_terms_growth {s : parse.Input} {t' : term.Terms}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix s.t t')
    (hkept : TermsBackingKept s.t t') (hbases : Layered.Session.TermsFlatBasesKept s.t t')
    (hutf8 : StrsUtf8 s.t → StrsUtf8 t') (htn : TermNamesIn t' s.env.names) :
    ArenasExtend s { s with t := t' } ∧
    (if k.failed then RepMFailed { s with t := t' } k g ctr else RepM { s with t := t' } k g ctr) := by
  let s' : parse.Input := { s with t := t' }
  have hp : RepPacked s g.rows := by
    cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
    · exact hrep.packed
    · exact hrep.packed
  have hm : RepMarksM s k g ctr := by
    cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
    · exact hrep.marks
    · exact hrep.marks
  have orig := hp.terms.phys
  have grow : ArenasExtend s s' := arenasExtend_terms_of_prefix orig ht' hpre
  have pf : BlockPackedFrame s s' := BlockPackedFrame.of_terms_growth orig ht' hpre hkept hbases hutf8
  have core' : RepStoreCore s' g.rows :=
    hp.storeCore.of_terms_growth ht' htn hpre hkept hbases.2.2.2.2.2.2.2.2
  have hpacked' : RepPacked s' g.rows :=
    RepPacked.of_blockPackedFrame hp core' pf ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmarks' : RepMarksM s' k g ctr := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpackH, hbaseL, _⟩ := hkept
    refine {
      hm with
      chain := ?_
      savedBaseLen := fun m hmem => hbaseL.trans (hm.savedBaseLen m hmem)
      savedPackedHints := fun m hmem => hpackH.trans (hm.savedPackedHints m hmem)
      savedBaseImage := fun m hmem img himg =>
        (hm.savedBaseImage m hmem img himg).of_blockPackedFrame pf }
    obtain ⟨h1, _, h3⟩ := List.pairwise_append.mp hm.chain
    refine List.pairwise_append.mpr ⟨h1, List.pairwise_singleton .., fun x hx y hy => ?_⟩
    cases List.mem_singleton.mp hy
    exact (h3 x hx s.t (List.mem_singleton_self _)).trans hpre
  refine ⟨grow, ?_⟩
  cases hf : k.failed with
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep ⊢
    have hviews' : RepViews s' k g.rows :=
      hrep.views.tables_grow grow rfl rfl rfl rfl (fun _ _ h => h) hp.envRows.names le_rfl
        (arenaLen_le_of_extends orig.levels.mem ht'.levels.mem grow.2.2.2.1)
    obtain ⟨hcaches', hjobs'⟩ := term_growth_caches_jobs hrep.live orig ht' hrep.caches hrep.jobs grow
    exact ⟨hrep.notFailed, hpacked', hrep.partialShape,
      hrep.live.grow grow.2.2.1 orig.levels.mem ht'.levels.mem grow.2.2.2.1,
      hviews', hmarks', hcaches', hjobs', hrep.identityOK.of_arenasExtend grow, hrep.prefixSafeRowRefs⟩
  | true =>
    simp only [hf, ↓reduceIte] at hrep ⊢
    refine
      { failed := hrep.failed
        packed := hpacked'
        effectiveForward := fun r hr => by
          obtain ⟨h, raw, hgr, hden⟩ := hrep.effectiveForward r hr
          exact ⟨h, raw, hgr, hden.mono grow⟩
        routingBounds := hrep.routingBounds
        marks := hmarks'
        caches := ⟨HolderOK.grow hrep.caches.baseHolder grow.2.2.1 grow.2.2.2.1
          (IndexExtends.refl _) (IndexExtends.refl _) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩),
          hrep.caches.constant⟩
        localFlatNone := hrep.localFlatNone
        closuresFlatOK := hrep.closuresFlatOK }

/-- Simple-host single-step proof for `.session (.level j u)` (healthy or poisoned). -/
private theorem dag_step_local_session_level {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {u : level_ast.Univ}
    {ret : MultiProcess.CallReturn (.session (.level j u))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.level j u), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.level j u), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.level j u), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hpacked : RepPacked s (gPre j).rows := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      · exact hl.packed
      · exact hl.packed
    have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.level s u).eval
        (Leap.Host.Twin.Body.Kernel.parse.Input.level s u).entry used = .ok ((ret, out), []) := by
      simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
        Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
        Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
    have hop : parse.Input.level s u = .ok (ret, out) :=
      Leap.Host.Transfer.parse.Input.level_src hpacked.terms.phys.levels.mem
        (fun fm hf => (hpacked.levelMapFlat.flatOK fm hf).1)
        (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    have hda : DenotationArenasOK s := ⟨hpacked.keys.keys, hpacked.terms.phys, hpacked.termNames⟩
    obtain ⟨hu, htl, hshape⟩ := input_level_univNamesIn hda hop
    obtain ⟨ht', htn', hpre, _⟩ :=
      terms_level_phys_frame hpacked.terms.phys hpacked.termNames hu htl
    obtain ⟨hscopeEq, hkept⟩ := terms_level_backing htl
    have hmapFlat : out.t.u.map.base.flat = s.t.u.map.base.flat := by
      have htl0 := htl
      unfold term.Terms.level at htl0
      obtain ⟨⟨_, u'⟩, hmade, htl0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok htl0
      have hu' : out.t.u = u' := congrArg (·.2.u) (Result.ok_injective htl0).symm
      rw [hu']
      exact Layered.Session.universes_level_flat hmade
    have hbases : Layered.Session.TermsFlatBasesKept s.t out.t :=
      ⟨by rw [hscopeEq], by rw [hscopeEq], by rw [hscopeEq], by rw [hscopeEq],
       by rw [hscopeEq], by rw [hscopeEq], by rw [hscopeEq],
       congrArg (·.flat) (Layered.Check.term_level_arena_growth htl).levels.base,
       hmapFlat⟩
    obtain ⟨hExt0, hrep0⟩ := repM_of_terms_growth (hsim.liveInv j s hlive) ht' hpre hkept hbases
      (fun h => by unfold StrsUtf8 at h ⊢; rwa [hscopeEq]) htn'
    have hExt : ArenasExtend s out := hshape.symm ▸ hExt0
    have hrep' : if (kPre j).failed then RepMFailed out (kPre j) (gPre j) (ctrPre j)
        else RepM out (kPre j) (gPre j) (ctrPre j) := hshape.symm ▸ hrep0
    have hbuilt : BuilderAgrees (ms k i) ⟨.level j u, ret⟩ (ms k (i + 1)) := by
      dsimp only [BuilderAgrees]
      rw [hmsPre.1 j s hlive, hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
      exact terms_level_builder_agrees hda hExt hu htl
    exact dag_step_local_session_builder_finish hFk hevAt rfl (.inr (.inr (.inl ⟨u, rfl⟩)))
      hlive hpost (simpleReplies_draws_sub replies) hsim hmsPre hmsPost hsync hmarks hfrozens
      hExt hrep' hbuilt

/-- Simple-host single-step proof for `.session (.node j nd)` (healthy or poisoned). -/
private theorem dag_step_local_session_node {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {nd : expr_ast.Node}
    {ret : MultiProcess.CallReturn (.session (.node j nd))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.node j nd), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.node j nd), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.node j nd), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hpacked : RepPacked s (gPre j).rows := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      · exact hl.packed
      · exact hl.packed
    have hrun' : (Leap.Host.Twin.Body.Kernel.parse.Input.node s nd).eval
        (Leap.Host.Twin.Body.Kernel.parse.Input.node s nd).entry used = .ok ((ret, out), []) := by
      simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
        Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
        Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
    have hop : parse.Input.node s nd = .ok (ret, out) :=
      Leap.Host.Transfer.parse.Input.node_src hpacked.terms.phys.store.terms.store
        hpacked.terms.phys.levels.mem
        (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    have hda : DenotationArenasOK s := ⟨hpacked.keys.keys, hpacked.terms.phys, hpacked.termNames⟩
    obtain ⟨hnd, htn, hshape⟩ := input_node_nodeNamesIn hda hop
    obtain ⟨ht', hpre, hkept, hbases, hutf8, htermNames, _⟩ :=
      terms_node_storage_frame hpacked.terms.phys htn
    obtain ⟨hExt0, hrep0⟩ := repM_of_terms_growth (hsim.liveInv j s hlive) ht' hpre hkept hbases
      hutf8 (htermNames hpacked.termNames hnd)
    have hExt : ArenasExtend s out := hshape.symm ▸ hExt0
    have hrep' : if (kPre j).failed then RepMFailed out (kPre j) (gPre j) (ctrPre j)
        else RepM out (kPre j) (gPre j) (ctrPre j) := hshape.symm ▸ hrep0
    have hbuilt : BuilderAgrees (ms k i) ⟨.node j nd, ret⟩ (ms k (i + 1)) := by
      dsimp only [BuilderAgrees]
      rw [hmsPre.1 j s hlive, hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
      exact terms_node_builder_agrees hda hExt hnd htn
    exact dag_step_local_session_builder_finish hFk hevAt rfl (.inr (.inr (.inr ⟨nd, rfl⟩)))
      hlive hpost (simpleReplies_draws_sub replies) hsim hmsPre hmsPost hsync hmarks hfrozens
      hExt hrep' hbuilt

/-- `AcceptedSyncM6` after popping the top session checkpoint by truncating to `m.len`. -/
private theorem acceptedSyncM6_of_sessionRollback {k : Model.KM} {st : MultiProcess.SettledState}
    {m : Model.Mark} {ms0 : List Model.Mark}
    {sv0 : MultiProcess.OpenCheckpoint × List (Model.Decl × Bool)} {restSv : List (MultiProcess.OpenCheckpoint × List (Model.Decl × Bool))}
    (hsync : AcceptedSyncM6 k st)
    (hkm : k.marks = m :: ms0)
    (hdesc : (k.marks.map (·.len)).Pairwise (· ≥ ·))
    (hstSaved : st.saved = sv0 :: restSv) :
    AcceptedSyncM6
      { k with
        entries := k.entries.take m.len
        marks := ms0
        artifacts := k.artifactsAt m.artLen
        failed := false
        view := m.view
        masked := m.masked }
      ⟨sv0.2, restSv⟩ := by
  let k' : Model.KM :=
    { k with
      entries := k.entries.take m.len
      marks := ms0
      artifacts := k.artifactsAt m.artLen
      failed := false
      view := m.view
      masked := m.masked }
  obtain ⟨_, hsv0Decls, hsv0True, hmLe⟩ := hsync.savedAt 0 (by rw [hkm]; simp)
  have hsv0Eq : st.saved[0]'(hsync.savedLen ▸ (by rw [hkm]; simp)) = sv0 := by simp [hstSaved]
  have hmk0Eq : k.marks[0]'(by rw [hkm]; simp) = m := by simp [hkm]
  rw [hsv0Eq] at hsv0Decls hsv0True
  rw [hmk0Eq] at hsv0Decls hmLe
  have hcpK' : Model.checkedPrefix k'.toK.entries = k'.toK.entries := by
    simpa only [k', Model.KM.toK, List.map_take] using Leap.Statement.checkedPrefix_take hmLe
  have hsc : settledCount sv0.2 = sv0.2.length := Leap.Statement.settledCount_of_all hsv0True
  have hdecls' : sv0.2.map Prod.fst = k'.toK.entries.map (·.decl) := by
    simpa only [k', Model.KM.toK, List.map_take] using hsv0Decls
  have hlenSv0 : sv0.2.length = k'.toK.entries.length := by
    have := congrArg List.length hdecls'; simpa only [List.length_map] using this
  have hlenRest : restSv.length = ms0.length := by
    have := hsync.savedLen; rw [hstSaved, hkm] at this; simp only [List.length_cons] at this; omega
  have hmarksDesc : ∀ r (hr : r < ms0.length), (ms0[r]'hr).len ≤ m.len := by
    intro r hr
    rw [hkm] at hdesc
    exact (List.pairwise_cons.mp hdesc).1 _ (List.mem_map_of_mem (List.getElem_mem hr))
  refine
    { declsEq := hdecls'
      settledPrefix := fun idx p hp => by
        rw [hsc]
        exact ⟨fun _ => (List.getElem?_eq_some_iff.mp hp).1,
          fun _ => hsv0True p (List.mem_of_getElem? hp)⟩
      settledLeChecked := by rw [hsc, hcpK', hlenSv0]
      savedLen := hlenRest
      savedAt := fun r hr => by
        have hr0 : r < ms0.length := by simpa only [k'] using hr
        have hr1 : r + 1 < k.marks.length := by rw [hkm]; simp only [List.length_cons]; omega
        obtain ⟨htag, htake, htrue, _⟩ := hsync.savedAt (r + 1) hr1
        have hleR : (ms0[r]'hr0).len ≤ m.len := hmarksDesc r hr0
        have hmkR : k.marks[r + 1]'hr1 = ms0[r]'hr0 := by simp [hkm]
        have hsvR : st.saved[r + 1]'(hsync.savedLen ▸ hr1) = restSv[r]'(hlenRest ▸ hr0) := by
          simp [hstSaved]
        rw [hmkR] at htag htake
        rw [hsvR] at htag htake htrue
        have htakeK' : k'.toK.entries.take (ms0[r]'hr0).len = k.toK.entries.take (ms0[r]'hr0).len := by
          simp only [k', Model.KM.toK, ← List.map_take, List.take_take, Nat.min_eq_left hleR]
        have hmLeLen : m.len ≤ k.entries.length := by
          have := hmLe.trans (Leap.Statement.checkedPrefix_length_le _)
          simpa only [Model.KM.toK, List.length_map] using this
        refine ⟨htag, ?_, htrue, ?_⟩
        · rw [htakeK']; exact htake
        · rw [hcpK']
          simp only [k', Model.KM.toK, List.length_map, List.length_take]
          omega }

/-- Dropping a session checkpoint token preserves `HostSimM6` (every token invariant is monotone
under removing an entry from `tokens`). -/
private theorem hostSimM6_dropToken {emitted : List (List UInt8)}
    {st : Layered.Host.SimpleStateM6} {draws : Draws}
    {k : InputId → Model.KM} {g : InputId → RepGhost}
    {cpStack : InputId → List MultiProcess.OpenCheckpoint} {ctr : InputId → Nat}
    {fm : MultiProcess.FrozenId → Model.FrozenK} {fms : MultiProcess.FrozenId → HandleInterp}
    (tid : TokenId)
    (hsim : HostSimM6 emitted st draws k g cpStack ctr fm fms) :
    HostSimM6 emitted (st.withSession (st.toSession.dropToken tid)) draws k g cpStack ctr fm fms := by
  have htok : ∀ t c, (st.withSession (st.toSession.dropToken tid)).tokens t = some c →
      st.tokens t = some c := by
    intro t c ht
    dsimp only [Layered.Host.SimpleStateM6.withSession, Layered.Host.SimpleStateM6.toSession,
      SimpleState.dropToken] at ht
    by_cases h : t = tid
    · simp [h] at ht
    · simpa [h] using ht
  exact
    { freshInputs := hsim.freshInputs
      liveInv := hsim.liveInv
      allModelInv := hsim.allModelInv
      modOuterBound := hsim.modOuterBound
      frozenCert := hsim.frozenCert
      tokens :=
        { tokenOwnerInj := fun t₁ t₂ c₁ c₂ h1 h2 heq =>
            hsim.tokens.tokenOwnerInj t₁ t₂ c₁ c₂ (htok t₁ c₁ h1) (htok t₂ c₂ h2) heq
          modOwnerInj := hsim.tokens.modOwnerInj
          modDistinct := hsim.tokens.modDistinct
          disjointOwners := fun t c m mc ht hm =>
            hsim.tokens.disjointOwners t c m mc (htok t c ht) hm
          heldDrawn := fun o ho => by
            rcases ho with ⟨t, c, ht, heq⟩ | ⟨m, mc, hm, heq⟩
            · exact hsim.tokens.heldDrawn o (.inl ⟨t, c, htok t c ht, heq⟩)
            · exact hsim.tokens.heldDrawn o (.inr ⟨m, mc, hm, heq⟩)
          markDrawn := hsim.tokens.markDrawn
          ctrDrawn := hsim.tokens.ctrDrawn
          tokensLt := fun t c ht => hsim.tokens.tokensLt t c (htok t c ht)
          modTokensLt := hsim.tokens.modTokensLt
          inputMarks := fun iid inp hinp => by
            obtain ⟨hlen, hses, hmod⟩ := hsim.tokens.inputMarks iid inp hinp
            exact ⟨hlen, fun pos t0 m hcpP hmP =>
              ⟨(hses pos t0 m hcpP hmP).1, fun c hc => (hses pos t0 m hcpP hmP).2 c (htok t0 c hc)⟩,
              hmod⟩
          openMarkSessionDisjoint := fun iid inp pos m t0 c hinp hm hne ht =>
            hsim.tokens.openMarkSessionDisjoint iid inp pos m t0 c hinp hm hne (htok t0 c ht)
          openMarkModDisjoint := hsim.tokens.openMarkModDisjoint } }

/-- Simple-host single-step proof for `.session (.rollbackCp j tid)` (both `Ok ()` on idle or
active views and `Err` unowned refusal, healthy or poisoned). -/
private theorem dag_step_local_session_rollbackCp {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {tid : TokenId}
    {ret : MultiProcess.CallReturn (.session (.rollbackCheckpoint j tid))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.rollbackCheckpoint j tid), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.rollbackCheckpoint j tid), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = MultiProcess.cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (huniqRoll : ∀ j₁ j₂ iid, (⟨.session (.rollbackCheckpoint j tid), ret⟩ : MultiProcess.Event).input? = some iid →
      MultiProcess.RollsBackTo tr i j₁ → MultiProcess.RollsBackTo tr i j₂ → j₁ = j₂) :
    DagStepPost F W ms ren k i tr ⟨.session (.rollbackCheckpoint j tid), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published hargs run replies _ leave =>
    rcases args with ⟨⟨s, cp⟩⟩
    have ⟨hlive, htok⟩ : pre.inputs j = some s ∧ pre.tokens tid = some cp := by
      simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
      cases hinp : pre.inputs j with
      | none => simp [hinp] at hargs
      | some inp =>
        simp only [hinp] at hargs
        cases hcp0 : pre.tokens tid with
        | none => simp [hcp0] at hargs
        | some cp0 =>
          simp only [hcp0] at hargs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hargs)
          exact ⟨rfl, rfl⟩
    have hpost : post = (pre.updateInput j out).withSession ((pre.updateInput j out).toSession.dropToken tid) := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hpostInp : post.inputs = (pre.updateInput j out).inputs := by rw [hpost]; rfl
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s cp)
        used List.nil (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne; rw [hmsPost, hpostInp]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpostInp]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hkind : s.transaction = some cp.owner →
        ∃ m ms0 sm srest, (kPre j).marks = m :: ms0 ∧ (gPre j).marks = sm :: srest ∧
          m.kind = .session ∧ sm.cp = cp := by
      intro htx
      obtain ⟨m, ms0, sm, srest, _, hkm, hgm, _, hmK, hsmCp⟩ :=
        session_tx_owner_implies_top hFk hsim (hsync j) (hcp j) hlive htok htx
      exact ⟨m, ms0, sm, srest, hkm, hgm, hmK, hsmCp⟩
    have hcall : parse.transaction.Input.rollback s cp = .ok (ret, out) :=
      rollback_session_twin_src (hsim.liveInv j s hlive) hkind
        (by rw [List.append_nil]; exact Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
    cases ret with
    | Err e =>
      obtain ⟨_, _, _, herr⟩ := rollback_repM_sim (blake3 := MultiProcess.blake3)
        (hsim.liveInv j s hlive) (hsim.allModelInv j).1 hkind hcall
      obtain ⟨_, houtEq⟩ := herr e rfl
      have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.rollbackCheckpoint j tid), .Err e⟩ (cpStackPre x) = cpStackPre x := by
        intro x; unfold MultiProcess.cpStep; split <;> rfl
      have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
        intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn]
        by_cases h : ¬ (some j = some x) <;> simp [h]
      have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
        intro j0 ⟨ev', hev', h⟩
        rw [hevAt] at hev'; cases Option.some.inj hev'
        rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
      refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpost, houtEq]
        exact hostSimM6_dropToken tid (by
          simpa only [Function.update_eq_self] using
            hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl (hsim.liveInv j s hlive)
              (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j))
      · intro x; exact (hcpEq x).symm
      · intro x; rw [hrenEq, haccEq x]; exact hsync x
      · intro x; unfold ModelEventSimM6
        by_cases hxj : x = j
        · subst x
          simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
          exact ⟨[], [], by
            simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
            exact Model.Step.rollbackRefused⟩
        · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.rollbackCheckpoint j tid), .Err e⟩ = some x) := by
            simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
          simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
      · refine
          { built := fun _ _ h => by cases h; trivial
            inspected := fun _ _ h => by cases h; trivial
            named := fun _ _ _ h => by cases h
            kept := fun x _ => by
              by_cases hxj : x = j
              · subst x; rw [hmsJ, houtEq, hmsPre.1 j s hlive]; exact HandleInterp.le_refl _
              · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
            otherInput := fun x hx => by
              have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
              exact hmsOther x hne
            restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
            declared := fun _ _ h => by cases h
            thawInherits := fun _ _ _ _ _ h => by cases h
            loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
      · intro x pos m0 hm0
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m0 hm0
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
      · intro fid fr hfr
        rw [hrenEq]
        obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
          hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.withSession,
            Layered.Host.SimpleStateM6.updateInput] using hfr)
        exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
      · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
      · intro _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
    | Ok u =>
      cases u
      have htx : s.transaction = some cp.owner :=
        (ModuleRollbackProof.rollback_ok_iff_owner hcall).mp rfl
      obtain ⟨m, ms0, sm, srest, cpRest, hkm, hgm, hcpList, hmK, hsmCp⟩ :=
        session_tx_owner_implies_top hFk hsim (hsync j) (hcp j) hlive htok htx
      have hrep_g : if (kPre j).failed then RepMFailed s (kPre j) ⟨(gPre j).rows, sm :: srest⟩ (ctrPre j)
          else RepM s (kPre j) ⟨(gPre j).rows, sm :: srest⟩ (ctrPre j) := by
        have hl := hsim.liveInv j s hlive
        cases hgp : gPre j; rw [hgp] at hgm; dsimp only at hgm; subst hgm
        simpa only [hgp] using hl
      have hmarks0 : RepMarksM s (kPre j) ⟨(gPre j).rows, sm :: srest⟩ (ctrPre j) := by
        cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep_g
        · exact hrep_g.marks
        · exact hrep_g.marks
      have hcallSm : parse.transaction.Input.rollback s sm.cp = .ok (.Ok (), out) := hsmCp.symm ▸ hcall
      obtain ⟨rows', hrep', hExtFwd, hExtBwd, _⟩ := rollback_session_exact (blake3 := MultiProcess.blake3)
        hrep_g (hsim.allModelInv j).1 hkm hmK
        (fun m0 hm0 => hmarks0.owners.2 m0 (List.mem_cons_of_mem _ hm0)) hcallSm
      let k' : Model.KM := ModuleRollbackProof.rollbackModel (kPre j) m ms0
      let g' : RepGhost := ⟨rows', srest⟩
      have hstepK : Model.KM.Step MultiProcess.blake3 (kPre j) (.session .rollback) .ok k' :=
        Model.KM.Step.rollback hkm hmK
      have hinv' : Model.KM.Inv k' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
      have hquot' : QuotEqNameM6 k' := fun e he =>
        (hsim.allModelInv j).2.1 e (List.mem_of_mem_take he)
      have hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' :=
        (hsim.allModelInv j).2.2.of_truncate (hsim.allModelInv j).1
          (by rw [hkm]; exact List.mem_cons_self ..)
      have hmodB' : ModOuterBoundsArtifacts k' := by
        intro m0 hm0 hk p hp0
        have hmIn : m0 ∈ (kPre j).marks := by rw [hkm]; exact List.mem_cons_of_mem _ hm0
        have hpIn : p ∈ (kPre j).artifacts := List.mem_of_mem_drop hp0
        exact hsim.modOuterBound j m0 hmIn hk p hpIn
      have hmeanEq : meaningOfInput out = meaningOfInput sm.inpC :=
        meaningOfInput_eq_of_mutual_arenasExtend hExtBwd hExtFwd
      have hcpPost : ∀ x, MultiProcess.cpStep x ⟨.session (.rollbackCheckpoint j tid), .Ok ()⟩ (cpStackPre x) =
          Function.update cpStackPre j cpRest x := by
        intro x
        by_cases hxj : x = j
        · subst x
          simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq,
            not_true_eq_false, ↓reduceIte, hcpList, Function.update_self]
        · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.rollbackCheckpoint j tid), .Ok ()⟩ = some x) := by
            simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
          simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
      have hsavedMap : (MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst =
          .session tid :: cpRest := by
        rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp j, hcpList]
      cases hstSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
      | nil => rw [hstSaved] at hsavedMap; cases hsavedMap
      | cons sv0 restSv =>
        rw [hstSaved] at hsavedMap
        simp only [List.map_cons, List.cons.injEq] at hsavedMap
        obtain ⟨hsv0Fst, _⟩ := hsavedMap
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = ⟨sv0.2, restSv⟩ := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn, hstSaved]
          rcases sv0 with ⟨a0, b0⟩
          dsimp only at hsv0Fst
          rw [hsv0Fst]; simp
        have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
            MultiProcess.settledDeclsState F W ms ren k i x := by
          intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
        have hsync' : AcceptedSyncM6 k' ⟨sv0.2, restSv⟩ :=
          acceptedSyncM6_of_sessionRollback (hsync j) hkm hmarks0.model.markDesc hstSaved
        have hisRoll : MultiProcess.IsRollbackAt tr i :=
          ⟨_, hevAt, Or.inl ⟨j, tid, rfl⟩⟩
        refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g',
          Function.update cpStackPre j cpRest, ctrPre, fmPre, fmsPre,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpost]
          apply hostSimM6_dropToken tid
          have hpreInp : ∀ x inpX, (pre.updateInput j out).inputs x = some inpX →
              (x = j ∧ inpX = out) ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte] at hx; exact Or.inl ⟨rfl, (Option.some.inj hx).symm⟩
            · simp only [hxj, ↓reduceIte] at hx; exact Or.inr ⟨hxj, hx⟩
          exact
            { freshInputs := fun x hx => by
                have hfx := hsim.freshInputs x hx
                have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at hlive; cases hlive
                refine ⟨?_, ?_, ?_, ?_, hfx.2.2.2.2⟩
                · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
                · simpa only [Function.update_of_ne hne] using hfx.2.1
                · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
              liveInv := fun x inpX hx => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · simp only [Function.update_self, show k'.failed = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  exact hrep'
                · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
              allModelInv := fun x => by
                by_cases hxj : x = j
                · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
                · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
              modOuterBound := fun x => by
                by_cases hxj : x = j
                · subst hxj; simpa only [Function.update_self] using hmodB'
                · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
              frozenCert := hsim.frozenCert
              tokens :=
                { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                  modOwnerInj := hsim.tokens.modOwnerInj
                  modDistinct := hsim.tokens.modDistinct
                  disjointOwners := hsim.tokens.disjointOwners
                  heldDrawn := fun o ho => let ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; ⟨x, hdrawsSub _ hx⟩
                  markDrawn := fun x inpX m0 hx hm0 => by
                    rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
                    · subst x; rw [Function.update_self] at hm0
                      obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn j s m0 hlive
                        (by rw [hgm]; exact List.mem_cons_of_mem _ hm0)
                      exact ⟨x', hdrawsSub _ hx'⟩
                    · rw [Function.update_of_ne hne] at hm0
                      obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m0 hx' hm0
                      exact ⟨x', hdrawsSub _ hx'⟩
                  ctrDrawn := fun x =>
                    (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                  tokensLt := hsim.tokens.tokensLt
                  modTokensLt := hsim.tokens.modTokensLt
                  inputMarks := fun x inpX hx => by
                    rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
                    · subst x; obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks j s hlive
                      rw [Function.update_self, Function.update_self]
                      refine ⟨?_, ?_, ?_⟩
                      · simp only [g', hcpList, hgm, List.length_cons] at hlen ⊢; omega
                      · intro pos tid0 m0 hcpP hmP
                        exact hses (pos + 1) tid0 m0 (by rw [hcpList]; exact hcpP) (by rw [hgm]; exact hmP)
                      · intro pos cp0 mIn0 mOut0 a1 a2 a3 a4
                        exact hmodM (pos + 1) cp0 mIn0 mOut0 (by rw [hcpList]; exact a1)
                          (by rw [hcpList]; exact a2) (by rw [hgm]; exact a3) (by rw [hgm]; exact a4)
                    · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                      exact hsim.tokens.inputMarks x inpX hx'
                  openMarkSessionDisjoint := fun x inpX pos m0 tid0 c0 hx hm0 hne htok0 => by
                    rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hneX, hx'⟩
                    · subst x; rw [Function.update_self] at hm0 hne
                      exact hsim.tokens.openMarkSessionDisjoint j s (pos + 1) m0 tid0 c0 hlive
                        (by rw [hgm]; exact hm0) (by rw [hcpList]; exact hne) htok0
                    · rw [Function.update_of_ne hneX] at hm0 hne
                      exact hsim.tokens.openMarkSessionDisjoint x inpX pos m0 tid0 c0 hx' hm0 hne htok0
                  openMarkModDisjoint := fun x inpX pos m0 mId mc hx hm0 htok0 => by
                    rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hneX, hx'⟩
                    · subst x; rw [Function.update_self] at hm0 ⊢
                      simpa only [hcpList, List.getElem?_cons_succ] using
                        hsim.tokens.openMarkModDisjoint j s (pos + 1) m0 mId mc hlive
                          (by rw [hgm]; exact hm0) htok0
                    · rw [Function.update_of_ne hneX] at hm0 ⊢
                      exact hsim.tokens.openMarkModDisjoint x inpX pos m0 mId mc hx' hm0 htok0 } }
        · intro x; exact (hcpPost x).symm
        · intro x; rw [hrenEq]
          by_cases hxj : x = j
          · subst x; rw [Function.update_self, haccJ]; exact hsync'
          · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
        · intro x; unfold ModelEventSimM6
          by_cases hxj : x = j
          · subst x
            simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false,
              ↓reduceIte, Function.update_self]
            exact ⟨[tid], [], by
              simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
              refine ⟨[], rfl, ?_, rfl⟩
              have hmkToK : (kPre j).toK.marks = m.len :: ms0.map (·.len) := by
                simp only [Model.KM.toK, hkm, List.map_cons]
              simpa only [k', ModuleRollbackProof.rollbackModel, Model.KM.toK, List.map_take] using
                Model.Step.rollback hmkToK⟩
          · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.rollbackCheckpoint j tid), .Ok ()⟩ = some x) := by
              simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
            simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
        · refine
            { built := fun _ _ h => by cases h; trivial
              inspected := fun _ _ h => by cases h; trivial
              named := fun _ _ _ h => by cases h
              kept := fun x hx => by
                by_cases hxj : x = j
                · subst x
                  rcases hx with hne | hnoR
                  · exact absurd (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput]) hne
                  · exact absurd hisRoll hnoR
                · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
              otherInput := fun x hx => by
                have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
                exact hmsOther x hne
              restored := fun j0 iid hinp hroll0 => by
                have hxj : iid = j := Option.some.inj (by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp.symm)
                subst iid
                obtain ⟨jCp, hjCp, hmjCp, htrCp⟩ := hmarks j 0 sm (by rw [hgm]; rfl)
                rw [hcpList] at htrCp
                have hrollCp : MultiProcess.RollsBackTo tr i jCp :=
                  ⟨⟨.session (.rollbackCheckpoint j tid), .Ok ()⟩, hevAt,
                    Or.inl ⟨j, tid, rfl, htrCp⟩⟩
                have hjEq : j0 = jCp := huniqRoll j0 jCp j (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput]) hroll0 hrollCp
                subst hjEq
                rw [hmsJ, hmeanEq, hmjCp]
              declared := fun _ _ h => by cases h
              thawInherits := fun _ _ _ _ _ h => by cases h
              loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
        · intro x pos m0 hm0
          by_cases hxj : x = j
          · subst x; rw [Function.update_self] at hm0 ⊢
            obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j (pos + 1) m0 (by rw [hgm]; exact hm0)
            rw [hcpList] at hcpj0
            exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · rw [Function.update_of_ne hxj] at hm0 ⊢
            obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m0 hm0
            exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
        · intro fid fr hfr
          rw [hrenEq]
          obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
            hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.withSession,
              Layered.Host.SimpleStateM6.updateInput] using hfr)
          exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
        · intro x hx; rw [hrenEq]
          by_cases hxj : x = j
          · subst x
            rcases hx with hne | hnoR
            · exact absurd (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput]) hne
            · exact absurd hisRoll hnoR
          · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
        · intro _ _ _ _ _ _ h; cases h
        · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step proof for `.session (.commitCp j tid)` (both `Ok ()` and `Err`,
healthy or poisoned). -/
private theorem dag_step_local_session_commitCp {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {tid : TokenId}
    {ret : MultiProcess.CallReturn (.session (.commitCheckpoint j tid))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.commitCheckpoint j tid), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.commitCheckpoint j tid), ret⟩ post draws')
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = MultiProcess.cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.commitCheckpoint j tid), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published hargs run replies _ leave =>
    rcases args with ⟨⟨s, cp⟩⟩
    have ⟨hlive, htok⟩ : pre.inputs j = some s ∧ pre.tokens tid = some cp := by
      simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
      cases hinp : pre.inputs j with
      | none => simp [hinp] at hargs
      | some inp =>
        simp only [hinp] at hargs
        cases hcp0 : pre.tokens tid with
        | none => simp [hcp0] at hargs
        | some cp0 =>
          simp only [hcp0] at hargs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hargs)
          exact ⟨rfl, rfl⟩
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp)
        used List.nil (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    have hkind : s.transaction = some cp.owner →
        ∃ m ms0 sm srest, (kPre j).marks = m :: ms0 ∧ (gPre j).marks = sm :: srest ∧
          m.kind = .session ∧ sm.cp = cp := by
      intro htx
      obtain ⟨m, ms0, sm, srest, _, hkm, hgm, _, hmK, hsmCp⟩ :=
        session_tx_owner_implies_top hFk hsim (hsync j) (hcp j) hlive htok htx
      exact ⟨m, ms0, sm, srest, hkm, hgm, hmK, hsmCp⟩
    have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
        MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
        ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
    have hl := hsim.liveInv j s hlive
    cases hf : (kPre j).failed with
    | true =>
      simp only [hf, ↓reduceIte] at hl
      obtain ⟨⟨err, hretEq⟩, houtEq⟩ := failedCommitCheckpointRun hl.failed.1 hrun'
      subst hretEq
      have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.commitCheckpoint j tid), .Err err⟩ (cpStackPre x) = cpStackPre x := by
        intro x; unfold MultiProcess.cpStep; split <;> rfl
      have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
        conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
          ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
      have hstepK : Model.KM.Step MultiProcess.blake3 (kPre j) (.session .commit) .err (kPre j) :=
        .sessionRefusedBefore (.inr (.inr (.inr (.inl rfl))))
      refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hpost; rw [houtEq]
        simpa only [Function.update_eq_self] using
          hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl
            (by simpa only [hf, ↓reduceIte] using hl)
            (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
      · intro x; exact (hcpEq x).symm
      · intro x; rw [hrenEq]
        by_cases hxj : x = j
        · subst x; rw [haccJ]; exact hsync j
        · rw [haccOther x hxj]; exact hsync x
      · intro x; unfold ModelEventSimM6
        by_cases hxj : x = j
        · subst x
          simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
          exact ⟨[], [], by
            simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
            exact kmStep_toK_session rfl hstepK (.inr (.inr (.inr rfl)))⟩
        · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.commitCheckpoint j tid), .Err err⟩ = some x) := by
            simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
          simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
      · refine
          { built := fun _ _ h => by cases h; trivial
            inspected := fun _ _ h => by cases h; trivial
            named := fun _ _ _ h => by cases h
            kept := fun x _ => by
              by_cases hxj : x = j
              · subst x; rw [hmsJ, houtEq, hmsPre.1 j s hlive]; exact HandleInterp.le_refl _
              · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
            otherInput := fun x hx => by
              have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
              exact hmsOther x hne
            restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
            declared := fun _ _ h => by cases h
            thawInherits := fun _ _ _ _ _ h => by cases h
            loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
      · intro x pos m hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
      · intro fid fr hfr
        rw [hrenEq]
        obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
          hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
        exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
      · intro x _; rw [hrenEq]
        by_cases hxj : x = j
        · subst x; rw [haccJ]; exact ⟨le_rfl, rfl⟩
        · rw [haccOther x hxj]; exact ⟨le_rfl, rfl⟩
      · intro _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨k', g', hExt, hok, herr⟩ :=
        commit_checkpoint_repM_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 replies hkind hrun'
      cases ret with
      | Err err =>
        obtain ⟨hmarksEq, hstepK, hokF, hfailF⟩ := herr err rfl
        have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
        have hcert' := Model.ArtifactsCertified.of_localStep hnc (hsim.allModelInv j).1
          (hsim.allModelInv j).2.2 hstepK (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
        have hquot' : QuotEqNameM6 k' := by
          cases hkf : k'.failed with
          | false => rw [(hokF hkf).1]; exact (hsim.allModelInv j).2.1
          | true => rw [(hfailF hkf).1]; exact (hsim.allModelInv j).2.1
        have hmodB' : ModOuterBoundsArtifacts k' := by
          cases hkf : k'.failed with
          | false => rw [(hokF hkf).1]; exact hsim.modOuterBound j
          | true => rw [(hfailF hkf).1]; exact hsim.modOuterBound j
        have hrep' : if k'.failed then RepMFailed out k' g' (ctrPre j) else RepM out k' g' (ctrPre j) := by
          cases hkf : k'.failed with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (hokF hkf).2
          | true => simp only [↓reduceIte]; exact (hfailF hkf).2
        have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.commitCheckpoint j tid), .Err err⟩ (cpStackPre x) = cpStackPre x := by
          intro x; unfold MultiProcess.cpStep; split <;> rfl
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        have hsyncJ : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k i j) ∧
            (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
              k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) := by
          cases hkf : k'.failed with
          | false => rw [(hokF hkf).1]; exact ⟨hsync j, rfl⟩
          | true =>
            rw [(hfailF hkf).1]
            exact ⟨⟨(hsync j).declsEq, (hsync j).settledPrefix, (hsync j).settledLeChecked,
              (hsync j).savedLen, (hsync j).savedAt⟩, rfl⟩
        refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g', cpStackPre, ctrPre, fmPre, fmsPre,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · subst hpost
          exact hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub hmarksEq hrep' hinv' hquot' hcert' hmodB'
        · intro x; exact (hcpEq x).symm
        · intro x; rw [hrenEq]
          by_cases hxj : x = j
          · subst x; rw [Function.update_self, haccJ]; exact hsyncJ.1
          · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
        · intro x; unfold ModelEventSimM6
          by_cases hxj : x = j
          · subst x
            simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false,
              ↓reduceIte, Function.update_self]
            exact ⟨[], [], by
              simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact kmStep_toK_session rfl hstepK (.inr (.inr (.inr rfl)))⟩
          · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.commitCheckpoint j tid), .Err err⟩ = some x) := by
              simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
            simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
        · refine
            { built := fun _ _ h => by cases h; trivial
              inspected := fun _ _ h => by cases h; trivial
              named := fun _ _ _ h => by cases h
              kept := fun x _ => by
                by_cases hxj : x = j
                · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
                · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
              otherInput := fun x hx => by
                have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
                exact hmsOther x hne
              restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
              declared := fun _ _ h => by cases h
              thawInherits := fun _ _ _ _ _ h => by cases h
              loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
        · intro x pos m hm
          by_cases hxj : x = j
          · subst x; rw [Function.update_self, hmarksEq] at hm
            obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m hm
            exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · rw [Function.update_of_ne hxj] at hm
            obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
            exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
        · intro fid fr hfr
          rw [hrenEq]
          obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
            hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
          exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
        · intro x _; rw [hrenEq]
          by_cases hxj : x = j
          · subst x; rw [Function.update_self, haccJ]; exact ⟨le_rfl, hsyncJ.2⟩
          · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
        · intro _ _ _ _ _ _ h; cases h
        · intro _ _ _ _ _ h; cases h
      | Ok u =>
        cases u
        obtain ⟨htx, hmarksTail, hk'Eq, hstepK, hrep'⟩ := hok rfl
        obtain ⟨m, ms0, sm, srest, cpRest, hkm, hgm, hcpList, _, _⟩ :=
          session_tx_owner_implies_top hFk hsim (hsync j) (hcp j) hlive htok htx
        have hk'Exact : k' = { (kPre j).flushed with marks := ms0 } := by
          rw [hk'Eq, hkm]; rfl
        have hg'Marks : g'.marks = srest := by rw [hmarksTail, hgm]; rfl
        have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
        have hquot' : QuotEqNameM6 k' := by
          rw [hk'Exact]; exact quotEqNameM6_of_flushed (hsim.allModelInv j).2.1
        have hcert' := Model.ArtifactsCertified.of_localStep hnc (hsim.allModelInv j).1
          (hsim.allModelInv j).2.2 hstepK (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
        have hmodB' : ModOuterBoundsArtifacts k' := by
          intro mk hmk hkindMk p hp
          rw [hk'Exact] at hmk hp
          exact hsim.modOuterBound j mk (by rw [hkm]; exact List.mem_cons_of_mem _ hmk) hkindMk p hp
        have hcpPost : ∀ x, MultiProcess.cpStep x ⟨.session (.commitCheckpoint j tid), .Ok ()⟩ (cpStackPre x) =
            Function.update cpStackPre j cpRest x := by
          intro x
          by_cases hxj : x = j
          · subst x
            simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
              ne_eq, not_true_eq_false, ↓reduceIte, hcpList, Function.update_self]
          · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.commitCheckpoint j tid), .Ok ()⟩ = some x) := by
              simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
            simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
        have hsavedMap : (MultiProcess.settledDeclsState F W ms ren k i j).saved.map Prod.fst = .session tid :: cpRest := by
          rw [acceptedDagState_saved F W ms ren k i j tr hFk, ← hcp j, hcpList]
        cases hstSaved : (MultiProcess.settledDeclsState F W ms ren k i j).saved with
        | nil => rw [hstSaved] at hsavedMap; cases hsavedMap
        | cons sv0 restSv =>
          rw [hstSaved] at hsavedMap
          simp only [List.map_cons, List.cons.injEq] at hsavedMap
          obtain ⟨hsv0Fst, _⟩ := hsavedMap
          rcases sv0 with ⟨a0, snap⟩
          dsimp only at hsv0Fst; subst hsv0Fst
          have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j =
              { (MultiProcess.settledDeclsState F W ms ren k i j).settle with saved := restSv } := by
            conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
              ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn, hstSaved]
          have hsyncJ : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k (i + 1) j) := by
            rw [hk'Exact, haccJ]
            exact acceptedSyncM6_of_sessionCommit (hsync j) hkm hstSaved
          have hpreInp : ∀ x inpX, (pre.updateInput j out).inputs x = some inpX →
              (x = j ∧ inpX = out) ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
            · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
          refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g',
            Function.update cpStackPre j cpRest, ctrPre, fmPre, fmsPre,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · subst hpost
            refine
              { freshInputs := fun x hx => by
                  have hfx := hsim.freshInputs x hx
                  have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at hlive; cases hlive
                  refine ⟨?_, ?_, ?_, ?_, hfx.2.2.2.2⟩
                  · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
                liveInv := fun x inpX hx => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                  · rw [Function.update_self, Function.update_self]
                    simpa only [hrep'.notFailed.2, Bool.false_eq_true, ↓reduceIte] using hrep'
                  · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                    exact hsim.liveInv x inpX hx'
                allModelInv := fun x => by
                  by_cases hxj : x = j
                  · subst x; rw [Function.update_self]; exact ⟨hinv', hquot', hcert'⟩
                  · rw [Function.update_of_ne hxj]; exact hsim.allModelInv x
                modOuterBound := fun x => by
                  by_cases hxj : x = j
                  · subst x; rw [Function.update_self]; exact hmodB'
                  · rw [Function.update_of_ne hxj]; exact hsim.modOuterBound x
                frozenCert := hsim.frozenCert
                tokens :=
                  { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                    modOwnerInj := hsim.tokens.modOwnerInj
                    modDistinct := hsim.tokens.modDistinct
                    disjointOwners := hsim.tokens.disjointOwners
                    heldDrawn := fun o ho => let ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; ⟨x, hdrawsSub _ hx⟩
                    markDrawn := fun x inpX m0 hx hm0 => by
                      rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
                      · subst x; rw [Function.update_self, hg'Marks] at hm0
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn j s m0 hlive
                          (by rw [hgm]; exact List.mem_cons_of_mem _ hm0)
                        exact ⟨x', hdrawsSub _ hx'⟩
                      · rw [Function.update_of_ne hne] at hm0
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m0 hx' hm0
                        exact ⟨x', hdrawsSub _ hx'⟩
                    ctrDrawn := fun x =>
                      (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                    tokensLt := hsim.tokens.tokensLt
                    modTokensLt := hsim.tokens.modTokensLt
                    inputMarks := fun x inpX hx => by
                      rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hne, hx'⟩
                      · subst x; rw [Function.update_self, Function.update_self, hg'Marks]
                        obtain ⟨hlen, hses, hmod⟩ := hsim.tokens.inputMarks j s hlive
                        rw [hcpList, hgm] at hlen hses hmod
                        refine ⟨by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen,
                          fun pos t0 m0 hc0 hm0 => hses (pos + 1) t0 m0 hc0 hm0,
                          fun pos c0 mIn mOut hc0 hc1 hm0 hm1 => hmod (pos + 1) c0 mIn mOut hc0 hc1 hm0 hm1⟩
                      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                        exact hsim.tokens.inputMarks x inpX hx'
                    openMarkSessionDisjoint := fun x inpX pos m0 t0 c0 hx hm0 hne htok0 => by
                      rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hneX, hx'⟩
                      · subst x; rw [Function.update_self, hg'Marks] at hm0
                        rw [Function.update_self] at hne
                        exact hsim.tokens.openMarkSessionDisjoint j s (pos + 1) m0 t0 c0 hlive
                          (by rw [hgm]; exact hm0) (by rw [hcpList]; exact hne) htok0
                      · rw [Function.update_of_ne hneX] at hm0 hne
                        exact hsim.tokens.openMarkSessionDisjoint x inpX pos m0 t0 c0 hx' hm0 hne htok0
                    openMarkModDisjoint := fun x inpX pos m0 mId mc hx hm0 htok0 => by
                      rcases hpreInp x inpX hx with ⟨hxj, rfl⟩ | ⟨hneX, hx'⟩
                      · subst x; rw [Function.update_self, hg'Marks] at hm0
                        rw [Function.update_self]
                        simpa only [hcpList, List.getElem?_cons_succ] using hsim.tokens.openMarkModDisjoint j s (pos + 1) m0 mId mc hlive
                          (by rw [hgm]; exact hm0) htok0
                      · rw [Function.update_of_ne hneX] at hm0 ⊢
                        exact hsim.tokens.openMarkModDisjoint x inpX pos m0 mId mc hx' hm0 htok0 } }
          · intro x; exact (hcpPost x).symm
          · intro x; rw [hrenEq]
            by_cases hxj : x = j
            · subst x; rw [Function.update_self]; exact hsyncJ
            · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
          · intro x; unfold ModelEventSimM6
            by_cases hxj : x = j
            · subst x
              simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false,
                ↓reduceIte, Function.update_self]
              exact ⟨[tid], [], by
                simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
                exact ⟨[], rfl, kmStep_toK_session rfl hstepK (.inr (.inr (.inr rfl))), rfl⟩⟩
            · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.commitCheckpoint j tid), .Ok ()⟩ = some x) := by
                simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
              simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
          · refine
              { built := fun _ _ h => by cases h; trivial
                inspected := fun _ _ h => by cases h; trivial
                named := fun _ _ _ h => by cases h
                kept := fun x _ => by
                  by_cases hxj : x = j
                  · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
                  · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                otherInput := fun x hx => by
                  have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
                  exact hmsOther x hne
                restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                declared := fun _ _ h => by cases h
                thawInherits := fun _ _ _ _ _ h => by cases h
                loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
          · intro x pos m0 hm0
            by_cases hxj : x = j
            · subst x; rw [Function.update_self, hg'Marks] at hm0
              rw [Function.update_self]
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j (pos + 1) m0 (by rw [hgm]; exact hm0)
              rw [hcpList] at hcpj0
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
            · rw [Function.update_of_ne hxj] at hm0 ⊢
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m0 hm0
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · intro fid fr hfr
            rw [hrenEq]
            obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
              hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
            exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
          · intro x _; rw [hrenEq]
            by_cases hxj : x = j
            · subst x
              rw [Function.update_self, hk'Exact, haccJ]
              have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
                intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
              have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
                  (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
                rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
              have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
                  (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
                List.Sublist.length_le (List.takeWhile_sublist _)
              refine ⟨hscPost ▸ hscLe, ?_⟩
              have htoK : ({ (kPre j).flushed with marks := ms0 } : Model.KM).toK.entries =
                  (kPre j).flushed.toK.entries := rfl
              rw [htoK, Model.KM.toK_flushed]
              exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
            · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
          · intro _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h
private theorem dag_step_local_session_query_finish {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {c : Call} {ret : CallReturn c}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {s out : parse.Input} {k' : Model.KM}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session c, ret⟩)
    (htgt : Call.targetInput c = some j)
    (hqCall : (∃ ps e n, c = .whnfUnder j ps e n) ∨ (∃ ps e n, c = .inferUnder j ps e n) ∨
      (∃ ps a b n, c = .defEqUnder j ps a b n))
    (hlive : pre.inputs j = some s) (hpost : post = pre.updateInput j out)
    (hdrawsSub : ∀ q, q ∈ draws → q ∈ draws')
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hExt : ArenasExtend s out)
    (hinv' : Model.KM.Inv k') (hquot' : QuotEqNameM6 k')
    (hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k')
    (hmodB' : ModOuterBoundsArtifacts k')
    (hrep' : if k'.failed then RepMFailed out k' (gPre j) (ctrPre j) else RepM out k' (gPre j) (ctrPre j))
    (hsyncJ : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k (i + 1) j))
    (hmonoJ : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
        settledCount (MultiProcess.settledDeclsState F W ms ren k (i + 1) j).decls ∧
      (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
        k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls))
    (hmesJ : ModelEventSim (ms k) j i ⟨c, ret⟩ (kPre j).toK k'.toK ([] : List TokenId) ([] : List TokenId)) :
    DagStepPost F W ms ren k i tr ⟨.session c, ret⟩ post draws' kPre cpStackPre := by
  have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
  have hinpEq : MultiProcess.Event.input? ⟨.session c, ret⟩ = some j := by
    rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session c, ret⟩ (cpStackPre x) = cpStackPre x := by
    intro x; rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      (unfold MultiProcess.cpStep; split <;> rfl)
  have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
      MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt, hinpEq, ne_eq, Option.some.injEq, hne.symm,
      not_false_eq_true, ↓reduceIte]
  have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
    intro x hne; rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hmsJ : ms k (i + 1) j = meaningOfInput out := by
    rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      (rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h)
  refine ⟨ren ⟨k, i⟩, Function.update kPre j k', gPre, cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hpost
    simpa only [Function.update_eq_self] using
      hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl hrep' hinv' hquot' hcert' hmodB'
  · intro x; exact (hcpEq x).symm
  · intro x; rw [hrenEq]
    by_cases hxj : x = j
    · subst x; rw [Function.update_self]; exact hsyncJ
    · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
  · intro x; unfold ModelEventSimM6
    by_cases hxj : x = j
    · subst x
      rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        (simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq,
          not_true_eq_false, ↓reduceIte, Function.update_self];
         exact ⟨[], [], hmesJ⟩)
    · have hne' : ¬ (MultiProcess.Event.input? ⟨.session c, ret⟩ = some x) := by
        rw [hinpEq]; exact fun h => hxj (Option.some.inj h).symm
      simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
  · refine
      { built := fun _ _ h => by rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> (cases h; trivial)
        inspected := fun _ _ h => by rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> (cases h; trivial)
        named := fun _ _ _ h => by rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h
        kept := fun x _ => by
          by_cases hxj : x = j
          · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
          · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
        otherInput := fun x hx => by
          have hne : x ≠ j := fun heq => hx (by rw [hinpEq, heq])
          exact hmsOther x hne
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h
        thawInherits := fun _ _ _ _ _ h => by rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by
          rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
            (rcases h with h | h <;> cases h) }
  · intro x pos m hm
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
      hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _; rw [hrenEq]
    by_cases hxj : x = j
    · subst x; rw [Function.update_self]; exact hmonoJ
    · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h
  · intro _ _ _ _ _ h; rcases hqCall with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h

/-- Derive `k'` properties for a query refusal step `Model.KM.Step blake3M6 k (.session (.query q)) .err k'`. -/
private theorem query_err_km_props {emitted : List (List UInt8)} {k k' : Model.KM}
    {st : MultiProcess.SettledState} {q : Model.Query}
    (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hcert : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) k)
    (hmodB : ModOuterBoundsArtifacts k) (hsync : AcceptedSyncM6 k st)
    (hstep : Model.KM.Step MultiProcess.blake3 k (.session (.query q)) .err k') :
    Model.KM.Inv k' ∧ QuotEqNameM6 k' ∧
      Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 emitted) k' ∧
      ModOuterBoundsArtifacts k' ∧ AcceptedSyncM6 k' st ∧
      k.toK.entries.take (settledCount st.decls) = k'.toK.entries.take (settledCount st.decls) := by
  have hinv' := Model.KM.inv_step hinv hstep
  cases hstep with
  | sessionRefusedBefore =>
    exact ⟨hinv', hquot, hcert, hmodB, hsync, rfl⟩
  | sessionRefusedInFlush =>
    exact ⟨hinv', hquot, hcert, hmodB,
      ⟨hsync.declsEq, hsync.settledPrefix, hsync.settledLeChecked, hsync.savedLen, hsync.savedAt⟩, rfl⟩
  | sessionRefusedAfter =>
    refine ⟨hinv', quotEqNameM6_of_flushed hquot, hcert.of_flushed, hmodB,
      acceptedSyncM6_of_flushed hsync, ?_⟩
    rw [Model.KM.toK_flushed]
    exact (Leap.Statement.flushed_take_of_le hsync.settledLeChecked).symm

/-- Resolve the input handle from `simpleArgsAtM6` for a query call (`whnfUnder`/`inferUnder`/`defEqUnder`). -/
private theorem queryArgs_live {pre : Layered.Host.SimpleStateM6} {j : InputId}
    {ps : List U32} {s : parse.Input} {hp : ps.length ≤ Usize.max}
    (h : (pre.inputs j).bind (fun x => if ht : ps.length ≤ Usize.max
      then some (⟨x, ht⟩ : Subtype (fun _ : parse.Input => ps.length ≤ Usize.max)) else none) = some ⟨s, hp⟩) :
    pre.inputs j = some s := by
  obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp h
  simp only [dite_eq_left hp, Option.some.injEq, Subtype.mk.injEq] at he
  simpa only [he] using hx

/-- Simple-host single-step proof for `.session (.whnfUnder j ps e n)`. -/
private theorem dag_step_local_session_whnf {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {ps : List U32} {e : U32} {n : Usize}
    {ret : MultiProcess.CallReturn (.session (.whnfUnder j ps e n))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.whnfUnder j ps e n), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.whnfUnder j ps e n), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.whnfUnder j ps e n), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, hp⟩⟩
    have hlive : pre.inputs j = some s := queryArgs_live live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s (u32Vec ps hp) e n)
        used List.nil (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hl := hsim.liveInv j s hlive
    cases hf : (kPre j).failed with
    | true =>
      simp only [hf, ↓reduceIte] at hl
      have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s (u32Vec ps hp) e n).eval
          (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s (u32Vec ps hp) e n).entry used =
          .ok ((ret, out), []) := by simpa only [BodyRun, List.append_nil] using hrun'
      obtain ⟨err, hretEq, houtEq⟩ := failedQueryEntryRun hl.failed.1 hrun0 (fun _ => rfl)
      cases ret with
      | Ok _ => cases hretEq
      | Err err' =>
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inl ⟨ps, e, n, rfl⟩) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens (houtEq ▸ ArenasExtend.refl s) (hsim.allModelInv j).1
          (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
          (by rw [houtEq]; simpa only [hf, ↓reduceIte] using hl) (haccJ ▸ hsync j) (by rw [haccJ]; exact ⟨le_rfl, rfl⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact modelQueryRefused (kPre j).toK)
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨k', hExt, hok, herr⟩ :=
        whnf_under_repM_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 replies hrun'
      cases ret with
      | Ok res =>
        obtain ⟨psM, tm, resTm, hps, _, htm, hresTm, hstepK, hrep'⟩ := hok res rfl
        have hk'Eq : k' = (kPre j).flushed := by cases hstepK; rfl
        have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = (MultiProcess.settledDeclsState F W ms ren k i j).settle := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
          intro p hp0; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp0; rfl
        have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
          rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
        have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
          List.Sublist.length_le (List.takeWhile_sublist _)
        have htakeFl : (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
            k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) := by
          rw [hk'Eq, Model.KM.toK_flushed]
          exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inl ⟨ps, e, n, rfl⟩) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens hExt hinv'
          (hk'Eq ▸ quotEqNameM6_of_flushed (hsim.allModelInv j).2.1)
          (hk'Eq ▸ (hsim.allModelInv j).2.2.of_flushed)
          (hk'Eq ▸ hsim.modOuterBound j)
          (by simpa only [hk'Eq, Model.KM.flushed, hf, Bool.false_eq_true, ↓reduceIte] using hrep')
          (by rw [haccJ, hk'Eq]; exact acceptedSyncM6_of_settle (hsync j))
          (by rw [haccJ]; exact ⟨hscPost ▸ hscLe, htakeFl⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact ⟨psM, tm, resTm, hmsJ ▸ readQueryParams (by simpa [u32Vec] using hps),
                hmsJ ▸ meaningOfInput_term_iff.2 htm, hmsJ ▸ meaningOfInput_term_iff.2 hresTm,
                kmStep_toK_session rfl hstepK (.inr (.inl ⟨_, rfl⟩))⟩)
      | Err err =>
        obtain ⟨⟨q, hstepK⟩, hokRep, hfailRep⟩ := herr err rfl
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        obtain ⟨hinv', hquot', hcert', hmodB', hsync', htake'⟩ :=
          query_err_km_props (hsim.allModelInv j).1 (hsim.allModelInv j).2.1
            (hsim.allModelInv j).2.2 (hsim.modOuterBound j) (hsync j) hstepK
        have hrep' : if k'.failed then RepMFailed out k' (gPre j) (ctrPre j) else RepM out k' (gPre j) (ctrPre j) := by
          cases hkf : k'.failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hokRep hkf
          · exact hfailRep hkf
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inl ⟨ps, e, n, rfl⟩) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens hExt hinv' hquot' hcert' hmodB' hrep'
          (haccJ ▸ hsync') (by rw [haccJ]; exact ⟨le_rfl, htake'⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact ⟨q, kmStep_toK_session rfl hstepK (.inr (.inl ⟨q, rfl⟩))⟩)

/-- Simple-host single-step proof for `.session (.inferUnder j ps e n)`. -/
private theorem dag_step_local_session_infer {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {ps : List U32} {e : U32} {n : Usize}
    {ret : MultiProcess.CallReturn (.session (.inferUnder j ps e n))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.inferUnder j ps e n), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.inferUnder j ps e n), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.inferUnder j ps e n), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, hp⟩⟩
    have hlive : pre.inputs j = some s := queryArgs_live live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s (u32Vec ps hp) e n)
        used List.nil (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hl := hsim.liveInv j s hlive
    cases hf : (kPre j).failed with
    | true =>
      simp only [hf, ↓reduceIte] at hl
      have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s (u32Vec ps hp) e n).eval
          (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s (u32Vec ps hp) e n).entry used =
          .ok ((ret, out), []) := by simpa only [BodyRun, List.append_nil] using hrun'
      obtain ⟨err, hretEq, houtEq⟩ := failedQueryEntryRun hl.failed.1 hrun0 (fun _ => rfl)
      cases ret with
      | Ok _ => cases hretEq
      | Err err' =>
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inr (.inl ⟨ps, e, n, rfl⟩)) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens (houtEq ▸ ArenasExtend.refl s) (hsim.allModelInv j).1
          (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
          (by rw [houtEq]; simpa only [hf, ↓reduceIte] using hl) (haccJ ▸ hsync j) (by rw [haccJ]; exact ⟨le_rfl, rfl⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact modelQueryRefused (kPre j).toK)
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨k', hExt, hok, herr⟩ :=
        infer_under_repM_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 replies hrun'
      cases ret with
      | Ok res =>
        obtain ⟨psM, tm, resTm, hps, _, htm, hresTm, hstepK, hrep'⟩ := hok res rfl
        have hk'Eq : k' = (kPre j).flushed := by cases hstepK; rfl
        have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = (MultiProcess.settledDeclsState F W ms ren k i j).settle := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
          intro p hp0; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp0; rfl
        have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
          rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
        have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
          List.Sublist.length_le (List.takeWhile_sublist _)
        have htakeFl : (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
            k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) := by
          rw [hk'Eq, Model.KM.toK_flushed]
          exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inr (.inl ⟨ps, e, n, rfl⟩)) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens hExt hinv'
          (hk'Eq ▸ quotEqNameM6_of_flushed (hsim.allModelInv j).2.1)
          (hk'Eq ▸ (hsim.allModelInv j).2.2.of_flushed)
          (hk'Eq ▸ hsim.modOuterBound j)
          (by simpa only [hk'Eq, Model.KM.flushed, hf, Bool.false_eq_true, ↓reduceIte] using hrep')
          (by rw [haccJ, hk'Eq]; exact acceptedSyncM6_of_settle (hsync j))
          (by rw [haccJ]; exact ⟨hscPost ▸ hscLe, htakeFl⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact ⟨psM, tm, resTm, hmsJ ▸ readQueryParams (by simpa [u32Vec] using hps),
                hmsJ ▸ meaningOfInput_term_iff.2 htm, hmsJ ▸ meaningOfInput_term_iff.2 hresTm,
                kmStep_toK_session rfl hstepK (.inr (.inl ⟨_, rfl⟩))⟩)
      | Err err =>
        obtain ⟨⟨q, hstepK⟩, hokRep, hfailRep⟩ := herr err rfl
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        obtain ⟨hinv', hquot', hcert', hmodB', hsync', htake'⟩ :=
          query_err_km_props (hsim.allModelInv j).1 (hsim.allModelInv j).2.1
            (hsim.allModelInv j).2.2 (hsim.modOuterBound j) (hsync j) hstepK
        have hrep' : if k'.failed then RepMFailed out k' (gPre j) (ctrPre j) else RepM out k' (gPre j) (ctrPre j) := by
          cases hkf : k'.failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hokRep hkf
          · exact hfailRep hkf
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inr (.inl ⟨ps, e, n, rfl⟩)) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens hExt hinv' hquot' hcert' hmodB' hrep'
          (haccJ ▸ hsync') (by rw [haccJ]; exact ⟨le_rfl, htake'⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact ⟨q, kmStep_toK_session rfl hstepK (.inr (.inl ⟨q, rfl⟩))⟩)

/-- Simple-host single-step proof for `.session (.defEqUnder j ps a b n)`. -/
private theorem dag_step_local_session_defEq {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {ps : List U32} {a b : U32} {n : Usize}
    {ret : MultiProcess.CallReturn (.session (.defEqUnder j ps a b n))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.defEqUnder j ps a b n), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.defEqUnder j ps a b n), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.defEqUnder j ps a b n), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, hp⟩⟩
    have hlive : pre.inputs j = some s := queryArgs_live live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s (u32Vec ps hp) a b n)
        used List.nil (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hl := hsim.liveInv j s hlive
    cases hf : (kPre j).failed with
    | true =>
      simp only [hf, ↓reduceIte] at hl
      have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s (u32Vec ps hp) a b n).eval
          (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s (u32Vec ps hp) a b n).entry used =
          .ok ((ret, out), []) := by simpa only [BodyRun, List.append_nil] using hrun'
      obtain ⟨err, hretEq, houtEq⟩ := failedQueryEntryRun hl.failed.1 hrun0 (fun _ => rfl)
      cases ret with
      | Ok _ => cases hretEq
      | Err err' =>
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inr (.inr ⟨ps, a, b, n, rfl⟩)) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens (houtEq ▸ ArenasExtend.refl s) (hsim.allModelInv j).1
          (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
          (by rw [houtEq]; simpa only [hf, ↓reduceIte] using hl) (haccJ ▸ hsync j) (by rw [haccJ]; exact ⟨le_rfl, rfl⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact modelQueryRefused (kPre j).toK)
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨k', hExt, hok, herr⟩ :=
        is_def_eq_under_repM_sim (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1 replies hrun'
      cases ret with
      | Ok eqFlag =>
        obtain ⟨psM, ta, tb, hps, _, hta, htb, hstepK, hrep'⟩ := hok eqFlag rfl
        have hk'Eq : k' = (kPre j).flushed := by cases hstepK; rfl
        have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = (MultiProcess.settledDeclsState F W ms ren k i j).settle := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
          intro p hp0; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp0; rfl
        have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
          rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
        have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
            (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
          List.Sublist.length_le (List.takeWhile_sublist _)
        have htakeFl : (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
            k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) := by
          rw [hk'Eq, Model.KM.toK_flushed]
          exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inr (.inr ⟨ps, a, b, n, rfl⟩)) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens hExt hinv'
          (hk'Eq ▸ quotEqNameM6_of_flushed (hsim.allModelInv j).2.1)
          (hk'Eq ▸ (hsim.allModelInv j).2.2.of_flushed)
          (hk'Eq ▸ hsim.modOuterBound j)
          (by simpa only [hk'Eq, Model.KM.flushed, hf, Bool.false_eq_true, ↓reduceIte] using hrep')
          (by rw [haccJ, hk'Eq]; exact acceptedSyncM6_of_settle (hsync j))
          (by rw [haccJ]; exact ⟨hscPost ▸ hscLe, htakeFl⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact ⟨psM, ta, tb, hmsJ ▸ readQueryParams (by simpa [u32Vec] using hps),
                hmsJ ▸ meaningOfInput_term_iff.2 hta, hmsJ ▸ meaningOfInput_term_iff.2 htb,
                kmStep_toK_session rfl hstepK (.inr (.inl ⟨_, rfl⟩))⟩)
      | Err err =>
        obtain ⟨⟨q, hstepK⟩, hokRep, hfailRep⟩ := herr err rfl
        have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
          conv_lhs => rw [MultiProcess.settledDeclsState]
          simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
            ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
        obtain ⟨hinv', hquot', hcert', hmodB', hsync', htake'⟩ :=
          query_err_km_props (hsim.allModelInv j).1 (hsim.allModelInv j).2.1
            (hsim.allModelInv j).2.2 (hsim.modOuterBound j) (hsync j) hstepK
        have hrep' : if k'.failed then RepMFailed out k' (gPre j) (ctrPre j) else RepM out k' (gPre j) (ctrPre j) := by
          cases hkf : k'.failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hokRep hkf
          · exact hfailRep hkf
        exact dag_step_local_session_query_finish hFk hevAt rfl (.inr (.inr ⟨ps, a, b, n, rfl⟩)) hlive hpost hdrawsSub
          hsim hmsPre hmsPost hsync hmarks hfrozens hExt hinv' hquot' hcert' hmodB' hrep'
          (haccJ ▸ hsync') (by rw [haccJ]; exact ⟨le_rfl, htake'⟩)
          (by simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact ⟨q, kmStep_toK_session rfl hstepK (.inr (.inl ⟨q, rfl⟩))⟩)

/-- Simple-host single-step proof for `.session (.checkpoint j)` (both `Ok tid` and `Err`). -/
private theorem dag_step_local_session_checkpoint {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId}
    {ret : MultiProcess.CallReturn (.session (.checkpoint j))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.checkpoint j), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.checkpoint j), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hlt : CpStackTokensLt pre cpStackPre) :
    DagStepPost F W ms ren k i tr ⟨.session (.checkpoint j), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    rcases out with ⟨s', raw⟩
    have hlive : pre.inputs j = some s := live
    have hrun' : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s)
        used List.nil (raw, s') := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Occurrence.BodyImplementation.implementation,
        Leap.Host.Implementation.core, Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6,
        simplePack, SimpleOutput] at run
      simpa only [BodyRun, List.append_nil] using run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    cases ret with
    | Err e =>
      cases raw with
      | Ok _ => simp [Layered.Host.simpleLeaveStateM6, simpleLeaveState] at leave
      | Err e' =>
        simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_eq_some_iff] at leave
        obtain ⟨sPost, hsPost, hwith⟩ := leave
        split at hsPost
        · rename_i heq; subst e'
          have hpost : post = pre.updateInput j s' := by
            have hsEq := (Option.some.inj hsPost).symm; subst hsEq; exact hwith.symm
          have herrCore : ∃ k',
              Model.KM.Step MultiProcess.blake3 (kPre j) (.session .checkpoint) .err k' ∧
              ArenasExtend s s' ∧
              Model.KM.Inv k' ∧ QuotEqNameM6 k' ∧
              Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' ∧
              ModOuterBoundsArtifacts k' ∧
              AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k i j) ∧
              (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
                k'.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) ∧
              (if k'.failed then RepMFailed s' k' (gPre j) (ctrPre j) else RepM s' k' (gPre j) (ctrPre j)) := by
            have hl := hsim.liveInv j s hlive
            cases hf : (kPre j).failed with
            | true =>
              simp only [hf, ↓reduceIte] at hl
              have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s).eval
                  (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s).entry used =
                  .ok ((.Err e, s'), []) := by simpa only [BodyRun, List.append_nil] using hrun'
              simp only [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint] at hrun0
              obtain ⟨⟨r1, s1⟩, _, hfl, hcont⟩ := Leap.Host.PureRun.body_bind_ok hrun0
              obtain ⟨_, hr1, hs1⟩ := failedFlushRun hl.failed.1 hfl
              rw [hr1, hs1] at hcont; dsimp only at hcont
              obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok hcont
              obtain ⟨_, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective hout)
              rw [← hs'Eq]
              exact ⟨kPre j, .sessionRefusedBefore (.inr (.inr (.inl rfl))), ArenasExtend.refl s,
                (hsim.allModelInv j).1, (hsim.allModelInv j).2.1, (hsim.allModelInv j).2.2,
                hsim.modOuterBound j, hsync j, rfl, by simpa only [hf, ↓reduceIte] using hl⟩
            | false =>
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
              obtain ⟨k', g', ctr', _, hExt, _, hgRows, _, herr⟩ :=
                checkpoint_repM_sim_strong (blake3 := MultiProcess.blake3) hl (hsim.allModelInv j).1
                  (hsim.tokens.ctrDrawn j) replies hrun'
              obtain ⟨hctrEq, hgm, hstepK, hokRep, hfailRep⟩ := herr e rfl
              subst hctrEq
              have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
              have hgEq : g' = gPre j := by
                cases h1 : g'; cases h2 : gPre j
                simp only [h1, h2] at hgRows hgm
                exact congrArg₂ RepGhost.mk hgRows hgm
              -- note: `g'.rows = (gPre j).rows` and `g'.marks = (gPre j).marks`
              have hrep' : if k'.failed then RepMFailed s' k' (gPre j) (ctrPre j) else RepM s' k' (gPre j) (ctrPre j) := by
                rw [← hgEq]; cases hkf : k'.failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · exact hokRep hkf
                · exact hfailRep hkf
              cases hstepK with
              | sessionRefusedBefore =>
                exact ⟨kPre j, .sessionRefusedBefore (.inr (.inr (.inl rfl))), hExt, hinv',
                  (hsim.allModelInv j).2.1, (hsim.allModelInv j).2.2, hsim.modOuterBound j,
                  hsync j, rfl, hrep'⟩
              | sessionRefusedInFlush =>
                exact ⟨{ kPre j with failed := true }, .sessionRefusedInFlush (.inr (.inl rfl)), hExt, hinv',
                  (hsim.allModelInv j).2.1, (hsim.allModelInv j).2.2, hsim.modOuterBound j,
                  ⟨(hsync j).declsEq, (hsync j).settledPrefix, (hsync j).settledLeChecked,
                    (hsync j).savedLen, (hsync j).savedAt⟩, rfl, hrep'⟩
              | sessionRefusedAfter _ hnf hfOK =>
                refine ⟨(kPre j).flushed, .sessionRefusedAfter (.inr rfl) hnf hfOK, hExt, hinv',
                  quotEqNameM6_of_flushed (hsim.allModelInv j).2.1, (hsim.allModelInv j).2.2.of_flushed,
                  hsim.modOuterBound j, acceptedSyncM6_of_flushed (hsync j), ?_, hrep'⟩
                rw [Model.KM.toK_flushed]
                exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
          obtain ⟨k', hstepK, hExt, hinv', hquot', hcert', hmodB', hsync', htake', hrep'⟩ := herrCore
          have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.checkpoint j), .Err e⟩ (cpStackPre x) = cpStackPre x := by
            intro x; unfold MultiProcess.cpStep; split <;> rfl
          have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
            intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn]
            by_cases h : ¬ (some j = some x) <;> simp [h]
          have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
            intro x hne; rw [hmsPost, hpost]
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
            cases hx : pre.inputs x with
            | none => rfl
            | some inpX => exact (hmsPre.1 x inpX hx).symm
          have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
            rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
          refine ⟨ren ⟨k, i⟩, Function.update kPre j k', gPre, cpStackPre, ctrPre, fmPre, fmsPre,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · subst hpost
            simpa only [Function.update_eq_self] using
              hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl hrep' hinv' hquot' hcert' hmodB'
          · intro x; exact (hcpEq x).symm
          · intro x; rw [hrenEq, haccEq x]
            by_cases hxj : x = j
            · subst x; rw [Function.update_self]; exact hsync'
            · rw [Function.update_of_ne hxj]; exact hsync x
          · intro x; unfold ModelEventSimM6
            by_cases hxj : x = j
            · subst x
              simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false,
                ↓reduceIte, Function.update_self]
              refine ⟨[], [], ?_⟩
              simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
              exact kmStep_toK_session rfl hstepK (.inr (.inr (.inl rfl)))
            · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.checkpoint j), .Err e⟩ = some x) := by
                simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
              simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
          · refine
              { built := fun _ _ h => by cases h; trivial
                inspected := fun _ _ h => by cases h; trivial
                named := fun _ _ _ h => by cases h
                kept := fun x _ => by
                  by_cases hxj : x = j
                  · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
                  · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                otherInput := fun x hx => by
                  have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
                  exact hmsOther x hne
                restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                declared := fun _ _ h => by cases h
                thawInherits := fun _ _ _ _ _ h => by cases h
                loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
          · intro x pos m hm
            obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
            exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · intro fid fr hfr
            rw [hrenEq]
            obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
              hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
            exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
          · intro x _; rw [hrenEq, haccEq x]
            by_cases hxj : x = j
            · subst x; rw [Function.update_self]; exact ⟨le_rfl, htake'⟩
            · rw [Function.update_of_ne hxj]; exact ⟨le_rfl, rfl⟩
          · intro _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h
        · cases hsPost
    | Ok tid =>
      cases raw with
      | Err _ => simp [Layered.Host.simpleLeaveStateM6, simpleLeaveState] at leave
      | Ok cp =>
        simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_eq_some_iff] at leave
        obtain ⟨sPost, hsPost, hwith⟩ := leave
        split at hsPost
        · rename_i htidEq; subst htidEq
          have hpost : post = pre.withSession ((pre.toSession.updateInput j s').allocToken cp) := by
            have hsEq := (Option.some.inj hsPost).symm; subst hsEq; exact hwith.symm
          have hnotFailed : (kPre j).failed = false := by
            have hl := hsim.liveInv j s hlive
            cases hf : (kPre j).failed with
            | false => rfl
            | true =>
              simp only [hf, ↓reduceIte] at hl
              have hrun0 : (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s).eval
                  (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s).entry used =
                  .ok ((.Ok cp, s'), []) := by simpa only [BodyRun, List.append_nil] using hrun'
              simp only [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint] at hrun0
              obtain ⟨⟨r1, s1⟩, _, hfl, hcont⟩ := Leap.Host.PureRun.body_bind_ok hrun0
              obtain ⟨_, hr1, hs1⟩ := failedFlushRun hl.failed.1 hfl
              subst hr1; subst hs1; dsimp only at hcont
              obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok hcont
              obtain ⟨hbad, _⟩ := Prod.mk.inj (Result.ok_injective hout)
              cases hbad
          have hrep : RepM s (kPre j) (gPre j) (ctrPre j) := by
            have hl := hsim.liveInv j s hlive
            simpa only [hnotFailed, Bool.false_eq_true, ↓reduceIte] using hl
          obtain ⟨k', g'0, ctr', _, hExt, _, _, hok, _⟩ :=
            checkpoint_repM_sim_strong (blake3 := MultiProcess.blake3) hrep (hsim.allModelInv j).1
              (hsim.tokens.ctrDrawn j) replies hrun'
          obtain ⟨hfresh, hinDraws, hctr'Eq, hExtBack, _, ⟨m0, hg'0Marks, hm0Cp, _, _, hs'Eq⟩,
            hk'Eq, _, hstepK, hrep'0⟩ := hok cp rfl
          let newTid : TokenId := (pre.nextTokenEvent, 0)
          let mNew : SavedMark := { m0 with tokenId := newTid }
          let g' : RepGhost := { g'0 with marks := mNew :: (gPre j).marks }
          have hrep' : RepM s' k' g' ctr' := repM_set_head_tokenId newTid hg'0Marks hrep'0
          have hinv' := Model.KM.inv_step (hsim.allModelInv j).1 hstepK
          have hquot' : QuotEqNameM6 k' := by
            rw [hk'Eq]; exact quotEqNameM6_of_flushed (hsim.allModelInv j).2.1
          have hcert' : Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) k' := by
            rw [hk'Eq]; exact (hsim.allModelInv j).2.2.of_flushed
          have hmodB' : ModOuterBoundsArtifacts k' := by
            intro mk hmk hkind
            rw [hk'Eq] at hmk
            rcases List.mem_cons.mp hmk with rfl | htl
            · cases hkind
            · simpa only [hk'Eq, Model.KM.flushed] using hsim.modOuterBound j mk htl hkind
          let cpJ' : List MultiProcess.OpenCheckpoint := .session newTid :: cpStackPre j
          have hcpPost : ∀ x, MultiProcess.cpStep x ⟨.session (.checkpoint j), .Ok newTid⟩ (cpStackPre x) =
              Function.update cpStackPre j cpJ' x := by
            intro x
            by_cases hxj : x = j
            · subst x
              simp only [MultiProcess.cpStep, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq,
                not_true_eq_false, ↓reduceIte, Function.update_self, cpJ']
            · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.checkpoint j), .Ok newTid⟩ = some x) := by
                simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
              simp only [MultiProcess.cpStep, ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
          have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j =
              { (MultiProcess.settledDeclsState F W ms ren k i j).settle with
                saved := (.session newTid, (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls) ::
                  (MultiProcess.settledDeclsState F W ms ren k i j).settle.saved } := by
            conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
              ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn, newTid, Layered.Host.SimpleStateM6.toSession]
          have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
              MultiProcess.settledDeclsState F W ms ren k i x := by
            intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
            simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput,
              ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
          have hsync' : AcceptedSyncM6 k' (MultiProcess.settledDeclsState F W ms ren k (i + 1) j) := by
            have hsSet := acceptedSyncM6_of_settle (hsync j)
            have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
              intro p hp0; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp0; rfl
            have hallChecked : ∀ e ∈ (kPre j).flushed.toK.entries, e.checked = true := by
              intro e he
              simp only [Model.KM.toK, Model.KM.flushed, List.mem_map] at he
              obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := he; rfl
            have hcpFl : Model.checkedPrefix (kPre j).flushed.toK.entries = (kPre j).flushed.toK.entries :=
              Leap.Statement.takeWhile_eq_self_of_all hallChecked
            rw [haccJ, hk'Eq]
            refine
              { declsEq := hsSet.declsEq
                settledPrefix := hsSet.settledPrefix
                settledLeChecked := hsSet.settledLeChecked
                savedLen := congrArg Nat.succ hsSet.savedLen
                savedAt := fun r hr => by
                  cases r with
                  | zero =>
                    refine ⟨trivial, ?_, hallTrue, ?_⟩
                    · change (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls.map Prod.fst =
                          ((kPre j).flushed.toK.entries.take (kPre j).entries.length).map (·.decl)
                      have htakeAll : (kPre j).flushed.toK.entries.take (kPre j).entries.length =
                          (kPre j).flushed.toK.entries :=
                        List.take_of_length_le (by simp [Model.KM.toK, Model.KM.flushed])
                      rw [htakeAll]; exact hsSet.declsEq
                    · change (kPre j).entries.length ≤ (Model.checkedPrefix (kPre j).flushed.toK.entries).length
                      rw [hcpFl]; simp [Model.KM.toK, Model.KM.flushed]
                  | succ r' =>
                    have hr' : r' < (kPre j).marks.length := by simp only [List.length_cons] at hr; omega
                    exact hsSet.savedAt r' hr' }
          have hnotHeld : ∀ o, heldOwnersSimple pre o → o ≠ cp.owner := by
            intro o ho heq; subst heq
            obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn cp.owner ho
            exact hfresh.2.1 (x, cp.owner) hx rfl
          have hnotMark : ∀ x inpX m, pre.inputs x = some inpX → m ∈ (gPre x).marks → m.cp.owner ≠ cp.owner := by
            intro x inpX m hx hm heq
            obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx hm
            exact hfresh.2.1 (x', m.cp.owner) hx' heq
          have hcpNoNew : ∀ x, .session newTid ∉ cpStackPre x := by
            intro x hmem
            obtain ⟨oid, hoid, heq⟩ := hlt x (.session newTid) hmem
            have h0 : pre.nextTokenEvent = oid := congrArg Prod.fst heq
            omega
          have hpreInp : ∀ x inpX, post.inputs x = some inpX →
              (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
            intro x inpX hx
            rw [hpost] at hx
            simp only [Layered.Host.SimpleStateM6.withSession, Layered.Host.SimpleStateM6.toSession,
              SimpleState.allocToken, SimpleState.updateInput] at hx
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
            · simp only [hxj, ↓reduceIte] at hx; exact .inr ⟨hxj, hx⟩
          have hpreTok : ∀ t c0, post.tokens t = some c0 →
              (t = newTid ∧ c0 = cp) ∨ (t ≠ newTid ∧ pre.tokens t = some c0) := by
            intro t c0 ht
            rw [hpost] at ht
            simp only [Layered.Host.SimpleStateM6.withSession, Layered.Host.SimpleStateM6.toSession,
              SimpleState.allocToken, SimpleState.updateInput] at ht
            by_cases htn : t = newTid
            · subst htn; simp only [newTid, ↓reduceIte, Option.some.injEq] at ht; exact .inl ⟨rfl, ht.symm⟩
            · simp only [newTid] at htn; simp only [htn, ↓reduceIte] at ht; exact .inr ⟨by simpa only [newTid] using htn, ht⟩
          have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
            intro x hne; rw [hmsPost, hpost]
            simp only [Layered.Host.SimpleStateM6.withSession, Layered.Host.SimpleStateM6.toSession,
              SimpleState.allocToken, SimpleState.updateInput, hne, ↓reduceIte]
            cases hx : pre.inputs x with
            | none => rfl
            | some inpX => exact (hmsPre.1 x inpX hx).symm
          have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
            rw [hmsPost, hpost]
            simp only [Layered.Host.SimpleStateM6.withSession, Layered.Host.SimpleStateM6.toSession,
              SimpleState.allocToken, SimpleState.updateInput, ↓reduceIte]
          have hmeanM : meaningOfInput mNew.inpC = ms k i j := by
            have h0 : meaningOfInput s' = meaningOfInput s :=
              meaningOfInput_eq_of_mutual_arenasExtend hExtBack hExt
            rw [hmsPre.1 j s hlive]
            simpa only [mNew, hs'Eq] using h0
          refine ⟨ren ⟨k, i⟩, Function.update kPre j k', Function.update gPre j g',
            Function.update cpStackPre j cpJ', Function.update ctrPre j ctr', fmPre, fmsPre,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine
              { freshInputs := fun x hx => by
                  have hfx := hsim.freshInputs x (by simpa only [hpost, Layered.Host.SimpleStateM6.withSession,
                    Layered.Host.SimpleStateM6.toSession, SimpleState.allocToken, SimpleState.updateInput] using hx)
                  have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at hlive; cases hlive
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · rw [hpost]
                    simp only [Layered.Host.SimpleStateM6.withSession, Layered.Host.SimpleStateM6.toSession,
                      SimpleState.allocToken, SimpleState.updateInput, hne, ↓reduceIte]; exact hfx.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.2.1
                  · simpa only [Function.update_of_ne hne] using hfx.2.2.2.2
                liveInv := fun x inpX hx => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                  · simpa only [Function.update_self, hk'Eq, Model.KM.flushed, hnotFailed,
                      Bool.false_eq_true, ↓reduceIte] using hrep'
                  · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
                allModelInv := fun x => by
                  by_cases hxj : x = j
                  · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
                  · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
                modOuterBound := fun x => by
                  by_cases hxj : x = j
                  · subst hxj; simpa only [Function.update_self] using hmodB'
                  · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
                frozenCert := by
                  simpa only [hpost, Layered.Host.SimpleStateM6.withSession,
                    Layered.Host.SimpleStateM6.toSession, SimpleState.allocToken, SimpleState.updateInput]
                    using hsim.frozenCert
                tokens :=
                  { tokenOwnerInj := fun t₁ t₂ c₁ c₂ h1 h2 heq => by
                      rcases hpreTok t₁ c₁ h1 with ⟨rfl, rfl⟩ | ⟨_, h1'⟩
                      · rcases hpreTok t₂ c₂ h2 with ⟨rfl, rfl⟩ | ⟨_, h2'⟩
                        · rfl
                        · exact absurd heq.symm (hnotHeld _ (.inl ⟨t₂, c₂, h2', rfl⟩))
                      · rcases hpreTok t₂ c₂ h2 with ⟨rfl, rfl⟩ | ⟨_, h2'⟩
                        · exact absurd heq (hnotHeld _ (.inl ⟨t₁, c₁, h1', rfl⟩))
                        · exact hsim.tokens.tokenOwnerInj t₁ t₂ c₁ c₂ h1' h2' heq
                    modOwnerInj := by
                      simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hsim.tokens.modOwnerInj
                    modDistinct := by
                      simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hsim.tokens.modDistinct
                    disjointOwners := fun t c m mc ht hm => by
                      have hm' : pre.modTokens m = some mc := by
                        simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hm
                      rcases hpreTok t c ht with ⟨rfl, rfl⟩ | ⟨_, ht'⟩
                      · exact ⟨(hnotHeld _ (.inr ⟨m, mc, hm', .inl rfl⟩)).symm,
                               (hnotHeld _ (.inr ⟨m, mc, hm', .inr rfl⟩)).symm⟩
                      · exact hsim.tokens.disjointOwners t c m mc ht' hm'
                    heldDrawn := fun o ho => by
                      rcases ho with ⟨t, c, ht, heq⟩ | ⟨m, mc, hm, heq⟩
                      · rcases hpreTok t c ht with ⟨rfl, rfl⟩ | ⟨_, ht'⟩
                        · exact ⟨j, heq ▸ hinDraws⟩
                        · obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (.inl ⟨t, c, ht', heq⟩)
                          exact ⟨x, hdrawsSub _ hx⟩
                      · have hm' : pre.modTokens m = some mc := by
                          simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hm
                        obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o (.inr ⟨m, mc, hm', heq⟩)
                        exact ⟨x, hdrawsSub _ hx⟩
                    markDrawn := fun x inpX m hx hm => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                      · rw [Function.update_self] at hm
                        rcases List.mem_cons.mp hm with rfl | hm'
                        · exact ⟨x, hm0Cp ▸ hinDraws⟩
                        · obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x s m hlive hm'
                          exact ⟨x', hdrawsSub _ hx'⟩
                      · rw [Function.update_of_ne hne] at hm
                        obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                        exact ⟨x', hdrawsSub _ hx'⟩
                    ctrDrawn := fun x => by
                      by_cases hxj : x = j
                      · subst x; rw [Function.update_self, hctr'Eq]
                        exact .inr ⟨cp.owner, hinDraws, le_rfl⟩
                      · rw [Function.update_of_ne hxj]
                        exact (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                    tokensLt := fun t c ht => by
                      have hnext : post.nextTokenEvent = pre.nextTokenEvent + 1 := by
                        rw [hpost]; rfl
                      rw [hnext]
                      rcases hpreTok t c ht with ⟨rfl, rfl⟩ | ⟨_, ht'⟩
                      · exact ⟨pre.nextTokenEvent, Nat.lt_succ_self _, rfl⟩
                      · obtain ⟨oid, hoid, heq⟩ := hsim.tokens.tokensLt t c ht'
                        exact ⟨oid, Nat.lt_succ_of_lt hoid, heq⟩
                    modTokensLt := by
                      simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hsim.tokens.modTokensLt
                    inputMarks := fun x inpX hx => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                      · rw [Function.update_self, Function.update_self]
                        obtain ⟨hlen, hses, hmodM⟩ := hsim.tokens.inputMarks x s hlive
                        refine ⟨by simp [cpJ', g', hlen], ?_, ?_⟩
                        · intro pos t0 m hcpP hmP
                          cases pos with
                          | zero =>
                            simp only [cpJ', List.getElem?_cons_zero, Option.some.injEq,
                              MultiProcess.OpenCheckpoint.session.injEq] at hcpP
                            simp only [g', List.getElem?_cons_zero, Option.some.injEq] at hmP
                            subst hcpP; subst hmP
                            refine ⟨rfl, fun c hc => ?_⟩
                            rcases hpreTok newTid c hc with ⟨_, rfl⟩ | ⟨hne0, _⟩
                            · exact hm0Cp.symm
                            · exact absurd rfl hne0
                          | succ p =>
                            simp only [cpJ', List.getElem?_cons_succ] at hcpP
                            simp only [g', List.getElem?_cons_succ] at hmP
                            have ⟨h1, h2⟩ := hses p t0 m hcpP hmP
                            refine ⟨h1, fun c hc => ?_⟩
                            rcases hpreTok t0 c hc with ⟨rfl, _⟩ | ⟨_, hc'⟩
                            · exact absurd (List.mem_of_getElem? hcpP) (hcpNoNew x)
                            · exact h2 c hc'
                        · intro pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0
                          have hm0' : pre.modTokens cp0 = some mcp0 := by
                            simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hm0
                          cases pos with
                          | zero => simp [cpJ'] at a1
                          | succ p => exact hmodM p cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0'
                      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
                        obtain ⟨h1, h2, h3⟩ := hsim.tokens.inputMarks x inpX hx'
                        refine ⟨h1, fun pos t0 m hcpP hmP => ?_, fun pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0 hm0 =>
                          h3 pos cp0 mIn0 mOut0 a1 a2 a3 a4 mcp0
                            (by simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using hm0)⟩
                        have ⟨ht1, ht2⟩ := h2 pos t0 m hcpP hmP
                        refine ⟨ht1, fun c hc => ?_⟩
                        rcases hpreTok t0 c hc with ⟨rfl, _⟩ | ⟨_, hc'⟩
                        · exact absurd (List.mem_of_getElem? hcpP) (hcpNoNew x)
                        · exact ht2 c hc'
                    openMarkSessionDisjoint := fun x inpX pos m t0 c hx hm hne htok => by
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                      · rw [Function.update_self] at hm hne
                        cases pos with
                        | zero =>
                          simp only [g', List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
                          rcases hpreTok t0 c htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                          · exact absurd rfl hne
                          · rw [show mNew.cp = cp from hm0Cp]
                            exact hnotHeld _ (.inl ⟨t0, c, htok', rfl⟩)
                        | succ p =>
                          simp only [g', List.getElem?_cons_succ] at hm
                          simp only [cpJ', List.getElem?_cons_succ] at hne
                          rcases hpreTok t0 c htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                          · exact (hnotMark x s m hlive (List.mem_of_getElem? hm)).symm
                          · exact hsim.tokens.openMarkSessionDisjoint x s p m t0 c hlive hm hne htok'
                      · rw [Function.update_of_ne hneX] at hm hne
                        rcases hpreTok t0 c htok with ⟨rfl, rfl⟩ | ⟨_, htok'⟩
                        · exact (hnotMark x inpX m hx' (List.mem_of_getElem? hm)).symm
                        · exact hsim.tokens.openMarkSessionDisjoint x inpX pos m t0 c hx' hm hne htok'
                    openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
                      have htok' : pre.modTokens mId = some mc := by
                        simpa only [hpost, Layered.Host.SimpleStateM6.withSession] using htok
                      rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                      · rw [Function.update_self] at hm ⊢
                        cases pos with
                        | zero =>
                          simp only [g', List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
                          exact ⟨fun _ => by rw [show mNew.cp = cp from hm0Cp]; exact hnotHeld _ (.inr ⟨mId, mc, htok', .inr rfl⟩),
                                 fun _ => by rw [show mNew.cp = cp from hm0Cp]; exact hnotHeld _ (.inr ⟨mId, mc, htok', .inl rfl⟩)⟩
                        | succ p =>
                          simp only [g', List.getElem?_cons_succ] at hm
                          exact hsim.tokens.openMarkModDisjoint x s p m mId mc hlive hm htok'
                      · rw [Function.update_of_ne hneX] at hm ⊢
                        exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm htok' } }
          · intro x; exact (hcpPost x).symm
          · intro x; rw [hrenEq]
            by_cases hxj : x = j
            · subst x; rw [Function.update_self]; exact hsync'
            · rw [Function.update_of_ne hxj, haccOther x hxj]; exact hsync x
          · intro x; unfold ModelEventSimM6
            by_cases hxj : x = j
            · subst x
              simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false,
                ↓reduceIte, Function.update_self]
              refine ⟨[], [newTid], ?_⟩
              simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
              exact ⟨kmStep_toK_session rfl hstepK (.inr (.inr (.inl rfl))), rfl⟩
            · simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, Option.some.injEq,
                Ne.symm hxj, not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
          · refine
              { built := fun _ _ h => by cases h; trivial
                inspected := fun _ _ h => by cases h; trivial
                named := fun _ _ _ h => by cases h
                kept := fun x _ => by
                  by_cases hxj : x = j
                  · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
                  · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
                otherInput := fun x hx => by
                  have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
                  exact hmsOther x hne
                restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
                declared := fun _ _ h => by cases h
                thawInherits := fun _ _ _ _ _ h => by cases h
                loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
          · intro x pos m hm
            by_cases hxj : x = j
            · subst x
              rw [Function.update_self] at hm ⊢
              cases pos with
              | zero =>
                simp only [g', List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
                exact ⟨i, Nat.lt_succ_self i, hmeanM, hevAt⟩
              | succ p =>
                simp only [g', List.getElem?_cons_succ] at hm
                simp only [cpJ', List.getElem?_cons_succ]
                obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j p m hm
                exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
            · rw [Function.update_of_ne hxj] at hm ⊢
              obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
              exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
          · intro fid fr hfr
            rw [hrenEq]
            obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
              hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.withSession,
                Layered.Host.SimpleStateM6.toSession, SimpleState.allocToken, SimpleState.updateInput] using hfr)
            exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
          · intro x _; rw [hrenEq]
            by_cases hxj : x = j
            · subst x
              rw [Function.update_self, haccJ, hk'Eq]
              have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
                intro p hp0; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp0; rfl
              have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
                  (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
                rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
              have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
                  (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
                List.Sublist.length_le (List.takeWhile_sublist _)
              refine ⟨hscPost ▸ hscLe, ?_⟩
              change (kPre j).toK.entries.take _ = (kPre j).flushed.toK.entries.take _
              rw [Model.KM.toK_flushed]
              exact (Leap.Statement.flushed_take_of_le (hsync j).settledLeChecked).symm
            · rw [Function.update_of_ne hxj, haccOther x hxj]; exact ⟨le_rfl, rfl⟩
          · intro _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h
        · cases hsPost

/-- Updating `large_checking_release` alone preserves `RepM` and `RepMFailed`. -/
private theorem repM_with_large_checking_release {s : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} (b : Bool)
    (h : if k.failed then RepMFailed s k g ctr else RepM s k g ctr) :
    if k.failed then RepMFailed { s with large_checking_release := b } k g ctr
    else RepM { s with large_checking_release := b } k g ctr := by
  let s' : parse.Input := { s with large_checking_release := b }
  have hfeq : RepFieldsEq s s' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  have hstep : RepStep s s' := ⟨hfeq, fun _ hl => ⟨hl.cached, hl.memo⟩, Or.inl, id⟩
  have hgrow : ArenasExtend s s' := ArenasExtend.refl s
  have hpack : ∀ {rows}, RepPacked s rows → RepPacked s' rows := by
    intro rows hp
    refine { hp with bounded := { hp.bounded with }, baseCoherence := ?_ }
    obtain ⟨img, paired, base⟩ := hp.baseCoherence
    refine ⟨img, paired, fun image equal => ?_⟩
    obtain ⟨w⟩ := base image equal
    exact ⟨{ w with }⟩
  have hmarks : RepMarksM s k g ctr → RepMarksM s' k g ctr := fun hm => { hm with }
  cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact
      { notFailed := h.notFailed
        packed := hpack h.packed
        partialShape := h.partialShape
        live := h.live
        views := RepViews.tables_grow h.views hgrow rfl rfl rfl rfl (fun _ _ hg => hg)
          h.packed.envRows.names le_rfl le_rfl
        marks := hmarks h.marks
        caches := h.caches.of_repStep hstep
        jobs := h.jobs.of_repFields hfeq
        identityOK := h.identityOK.of_arenasExtend hgrow
        prefixSafeRowRefs := h.prefixSafeRowRefs }
  · exact
      { failed := h.failed
        packed := hpack h.packed
        effectiveForward := fun r hr => by
          obtain ⟨hd, raw, hrow, hden⟩ := h.effectiveForward r hr
          exact ⟨hd, raw, hrow, hden.mono hgrow⟩
        routingBounds := h.routingBounds
        marks := hmarks h.marks
        caches := { h.caches with }
        localFlatNone := h.localFlatNone
        closuresFlatOK := h.closuresFlatOK }

/-- Simple-host single-step proof for `.session (.takeRelease j)` (takes `large_checking_release`
flag only; leaves all arenas, marks, views, and model state unchanged). -/
private theorem dag_step_local_session_takeRelease {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId}
    {ret : MultiProcess.CallReturn (.session (.takeRelease j))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.takeRelease j), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.takeRelease j), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.takeRelease j), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hcall : parse.Input.take_large_checking_release s = .ok (ret, out) := by
      dsimp only [pureM6Program, pureM6Impl, pureSessionImpl, Leap.Host.Implementation.lift,
        Leap.Host.Implementation.core, sessionSourceCall, Layered.Host.simplePackM6,
        Layered.Host.SimpleOutputM6, simplePack, SimpleOutput, Leap.Host.liftCore] at run
      obtain ⟨res, hres, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      have hEq := (Prod.mk.inj (Result.ok_injective hr)).1
      simpa only [hEq] using hres
    unfold parse.Input.take_large_checking_release at hcall
    obtain ⟨⟨_, b1⟩, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
    subst houtEq
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.takeRelease j), ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
      intro x; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn]
      by_cases hxj : x = j
      · subst x; simp only [↓reduceIte]
        exact (meaningOfInput_eq_of_mutual_arenasExtend (s₀ := { s with large_checking_release := b1 })
          (s := s) (ArenasExtend.refl s) (ArenasExtend.refl s)).trans (hmsPre.1 j s hlive).symm
      · simp only [hxj, ↓reduceIte]
        cases hx : pre.inputs x with
        | none => rfl
        | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      simpa only [Function.update_eq_self] using
        hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl
          (repM_with_large_checking_release b1 (hsim.liveInv j s hlive))
          (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
        exact ⟨[], [], by simp [ModelEventSim, Call.targetInput]⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.takeRelease j), ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
    · refine
        { built := fun _ _ h => by cases h; trivial
          inspected := fun _ _ h => by cases h; trivial
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
          otherInput := fun x _ => hmsEq x
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Releasing checking memory leaves the accepted state and handle meaning unchanged. -/
private theorem dag_step_local_session_releaseMem {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId}
    {ret : MultiProcess.CallReturn (.session (.releaseCheckingMemory j))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.releaseCheckingMemory j), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.releaseCheckingMemory j), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.releaseCheckingMemory j), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have hrun : Leap.Host.PureRun.bodyAt (Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory s)
        used = .ok (ret, out) := by
      apply Leap.Host.PureRun.bodyAt_of (rest := ([] : Cursor pureSignature))
      simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
        Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
        Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
    obtain ⟨g', hrep', grow, back, markLen, markAt⟩ :=
      repM_release_checking_memoryP (hsim.liveInv j s hlive)
        (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.releaseCheckingMemory j), ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
      intro x; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn]
      by_cases hxj : x = j
      · subst x; simp only [↓reduceIte]
        exact (meaningOfInput_eq_of_mutual_arenasExtend back grow).trans (hmsPre.1 j s hlive).symm
      · simp only [hxj, ↓reduceIte]
        cases hx : pre.inputs x with
        | none => rfl
        | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    refine ⟨ren ⟨k, i⟩, kPre, Function.update gPre j g', cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      simpa only [Function.update_eq_self] using
        hostSimM6_updateInput_markTokens hsim hlive hdrawsSub markLen
          (fun pos m hm => by
            obtain ⟨old, hOld, cp, token, _⟩ := markAt pos m hm
            exact ⟨old, hOld, cp, token⟩)
          hrep' (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2
          (hsim.modOuterBound j)
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
        cases ret <;> exact ⟨[], [], by simp [ModelEventSim, Call.targetInput]⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.releaseCheckingMemory j), ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
    · refine
        { built := fun _ _ h => by cases h; trivial
          inspected := fun _ _ h => by cases h; trivial
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
          otherInput := fun x _ => hmsEq x
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      by_cases hxj : x = j
      · subst x
        rw [Function.update_self] at hm
        obtain ⟨old, hOld, _, _, readOld, readNew⟩ := markAt pos m hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos old hOld
        exact ⟨j0, Nat.lt_succ_of_lt hj0,
          (meaningOfInput_eq_of_mutual_arenasExtend readOld readNew).trans hmj0, hcpj0⟩
      · rw [Function.update_of_ne hxj] at hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Visibility registration preserves the installed environment, ghost state and checkpoints. -/
private theorem dag_step_local_registerUnexposedDefs {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {idx : U32} {names : List U32}
    {ret : MultiProcess.CallReturn (.registerUnexposedDefs j idx names)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.registerUnexposedDefs j idx names, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.registerUnexposedDefs j idx names, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.registerUnexposedDefs j idx names, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨⟨s, hn⟩⟩
    dsimp only [Layered.Host.simpleArgsAtM6] at live
    have hpost : post = pre.updateInput j out := (Option.some.inj leave).symm
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      Layered.Host.simplePackM6] at run
    obtain ⟨grow, back, hrep'⟩ := register_unexposed_defs_twin_sim (hsim.liveInv j s live) run
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.registerUnexposedDefs j idx names, ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
      intro x; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn]
      by_cases hxj : x = j
      · subst x; simp only [↓reduceIte]
        exact (meaningOfInput_eq_of_mutual_arenasExtend back grow).trans (hmsPre.1 j s live).symm
      · simp only [hxj, ↓reduceIte]
        cases hx : pre.inputs x with
        | none => rfl
        | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      simpa only [Function.update_eq_self] using
        hostSimM6_updateInput_sameMarks (g' := gPre j) hsim live hdrawsSub rfl
          hrep' (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2
          (hsim.modOuterBound j)
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
        exact ⟨trivial, id⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.registerUnexposedDefs j idx names, ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
    · refine
        { built := fun _ _ h => by cases h
          inspected := fun _ _ h => by cases h
          named := fun _ _ _ h => by cases h
          kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
          otherInput := fun x _ => hmsEq x
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step proof for `.session (.viewOp j op)` (`declaration_name` and
`display_name`, healthy or poisoned). -/
private theorem dag_step_local_session_viewOp {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {op : ViewCallOp}
    {ret : MultiProcess.CallReturn (.session (.viewOp j op))}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.session (.viewOp j op), ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.session (.viewOp j op), ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.session (.viewOp j op), ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used out staged published live run replies _ leave =>
    rcases args with ⟨s⟩
    have hlive : pre.inputs j = some s := live
    have hpost : post = pre.updateInput j out := by
      simp only [Layered.Host.simpleLeaveStateM6, simpleLeaveState, Option.map_some, Option.some.injEq] at leave
      exact leave.symm
    have ⟨hpacked, hclosFlat⟩ : RepPacked s (gPre j).rows ∧
        Leap.Refinement.Terms.FlatBaseOK alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord
          s.views.closures := by
      have hl := hsim.liveInv j s hlive
      cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hl
      · exact ⟨hl.packed, hl.views.viewsBases.2⟩
      · exact ⟨hl.packed, hl.closuresFlatOK⟩
    have ⟨hrep', hExt, hretBd⟩ :
        (if (kPre j).failed then RepMFailed out (kPre j) (gPre j) (ctrPre j)
          else RepM out (kPre j) (gPre j) (ctrPre j)) ∧
        ArenasExtend s out ∧
        ((MultiProcess.viewCallOpOperand op).val < arenaLen s.env.names → ret.val < arenaLen out.env.names) := by
      cases op with
      | declarationName n =>
        have hrun' : (Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name s n).eval
            (Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name s n).entry used =
            .ok ((ret, out), []) := by
          simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
            Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
            Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
        have hop : parse.views.Input.declaration_name s n = .ok (ret, out) :=
          Leap.Host.Transfer.parse.views.Input.declaration_name_src
            (fun fm hf => (hpacked.declsFlat.flatOK fm hf).1)
            (fun _ _ => hclosFlat)
            hpacked.keys.keys.tables.1.base
            hpacked.keys.keys.tables.2.1.base
            (fun fm hf => (hpacked.nameInternFlat.flatOK fm hf).1)
            (fun fm hf => (hpacked.nameMapFlat.flatOK fm hf).1)
            (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
        obtain ⟨hr', he', -⟩ := declaration_name_repM_sim (hsim.liveInv j s hlive) (hsim.allModelInv j).1 hop
        exact ⟨hr', he', fun hn => declaration_name_ret_bound (hsim.liveInv j s hlive) hn hop⟩
      | displayName n =>
        have hrun' : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name s n).eval
            (Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name s n).entry used =
            .ok ((ret, out), []) := by
          simpa only [pureM6Program, pureM6Impl, pureSessionImpl,
            Leap.Host.Occurrence.BodyImplementation.implementation, Leap.Host.Implementation.core,
            Layered.Host.simplePackM6, Layered.Host.SimpleOutputM6, simplePack, SimpleOutput] using run
        have hop : parse.views.Input.display_name s n = .ok (ret, out) :=
          Leap.Host.Transfer.parse.views.Input.display_name_src
            hpacked.keys.keys.tables.1.base
            hpacked.keys.keys.tables.2.1.base
            (fun fm hf => (hpacked.nameInternFlat.flatOK fm hf).1)
            (fun fm hf => (hpacked.nameMapFlat.flatOK fm hf).1)
            (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
        obtain ⟨hr', he'⟩ := display_name_repM_sim (hsim.liveInv j s hlive) hop
        exact ⟨hr', he', fun hn => display_name_ret_bound (hsim.liveInv j s hlive) hn hop⟩
    have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.session (.viewOp j op), ret⟩ (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep; split <;> rfl
    have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x; conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, MultiProcess.stepOwn]
      by_cases h : ¬ (some j = some x) <;> simp [h]
    have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
      intro x hne; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hmsJ : ms k (i + 1) j = meaningOfInput out := by
      rw [hmsPost, hpost]; simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
    refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      simpa only [Function.update_eq_self] using
        hostSimM6_updateInput_sameMarks hsim hlive hdrawsSub rfl hrep'
          (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2 (hsim.modOuterBound j)
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq, haccEq x]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxj : x = j
      · subst x
        simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
        exact ⟨[], [], by simp [ModelEventSim, Call.targetInput]⟩
      · have hne' : ¬ (MultiProcess.Event.input? ⟨.session (.viewOp j op), ret⟩ = some x) := by
          simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, Ne.symm hxj]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
    · refine
        { built := fun _ _ h => by cases h; trivial
          inspected := fun _ _ h => by cases h; trivial
          named := fun iid' op' n' hev hpre => by
            cases hev
            rw [hmsPre.1 j s hlive] at hpre
            obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hpre
            have hden := meaningOfInput_name_iff.mp hnm
            have hn : (MultiProcess.viewCallOpOperand op).val < arenaLen s.env.names :=
              display_parent_bound hpacked.keys.keys hden
            have hretLt : ret.val < arenaLen out.env.names := hretBd hn
            have hpacked' : RepPacked out (gPre j).rows := by
              cases hf : (kPre j).failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep'
              · exact hrep'.packed
              · exact hrep'.packed
            obtain ⟨nm', hden'⟩ := denotesName_total_of_wf hpacked'.keys.keys
              (by rwa [← hpacked'.keys.keys.tables.2.2.1])
            rw [hmsJ, meaningOfInput_name_iff.mpr hden']
            rfl
          kept := fun x _ => by
            by_cases hxj : x = j
            · subst x; rw [hmsJ, hmsPre.1 j s hlive]; exact meaningOfInput_le_of_arenasExtend hExt
            · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
          otherInput := fun x hx => by
            have hne : x ≠ j := fun heq => hx (by
              simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, heq])
            exact hmsOther x hne
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases h
          thawInherits := fun _ _ _ _ _ h => by cases h
          loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
    · intro x pos m hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid fr hfr
      rw [hrenEq]
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ :=
        hfrozens fid fr (by simpa only [hpost, Layered.Host.SimpleStateM6.updateInput] using hfr)
      exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
    · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

open Layered.Host in
/-- The simple-host freeze step gives the generated run and the corresponding handle update. -/
private theorem freeze_step_run {relied : Prop} {iid : InputId} {pre post : SimpleStateM6}
    {ret : MultiProcess.CallReturn (.freeze iid)} {draws draws' : Draws}
    (step : SimpleStepM6 pureM6Program relied draws pre ⟨.freeze iid, ret⟩ post draws') :
    ∃ s raw used rs',
      pre.inputs iid = some s ∧
      SimpleReplies pureClosures (some iid) ⟨draws, [], none, none⟩ used rs' ∧
      rs'.draws = draws' ∧
      BodyRun (Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze s) used List.nil raw ∧
      (match raw with
        | .Ok fr => ret = .Ok pre.nextFrozenId ∧ post = (pre.dropInput iid).allocFrozen fr
        | .Err (err, s') => ret = .Err err ∧ post = pre.updateInput iid s') := by
  classical
  cases step with
  | intro args used out staged published input run replies _ leave =>
    change core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen)
      (core.io.error.Error × parse.Input) at out
    have body : BodyRun (Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze args.down) used List.nil out := by
      change (Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze args.down).eval
        (Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze args.down).entry (used ++ []) = .ok (out, [])
      rw [List.append_nil]
      exact run
    refine ⟨args.down, out, used, ⟨draws', [], staged, published⟩, input, replies, rfl, body, ?_⟩
    cases ret with
    | Ok fid =>
      cases out with
      | Err refusal => simp [simpleLeaveStateM6] at leave
      | Ok fr =>
        simp only [simpleLeaveStateM6] at leave
        split at leave
        · exact ⟨congrArg core.result.Result.Ok (by assumption), (Option.some.inj leave).symm⟩
        · cases leave
    | Err err =>
      cases out with
      | Ok fr => simp [simpleLeaveStateM6] at leave
      | Err refusal =>
        rcases refusal with ⟨err', s'⟩
        simp only [simpleLeaveStateM6] at leave
        split at leave
        · exact ⟨congrArg core.result.Result.Err (by assumption), (Option.some.inj leave).symm⟩
        · cases leave
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall

private theorem dag_step_local_freeze_ok {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {iid : InputId}
    {pre : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {inp : parse.Input} {frozen : alloc.sync.Arc snapshot.thaw.Frozen}
    (hevAt : tr[i]? = some ⟨.freeze iid, .Ok pre.nextFrozenId⟩)
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun x => match ((pre.dropInput iid).allocFrozen frozen).inputs x with
      | some inp => meaningOfInput inp | none => ms k i x)
    (hsync : ∀ x, AcceptedSyncM6 (kPre x) (MultiProcess.settledDeclsState F W ms ren k i x))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (live : pre.inputs iid = some inp)
    (hrenEq : (fun s : Model.EventPos => if s = ⟨k, i⟩ then ren ⟨k, i⟩ else ren s) = ren)
    (hdrawsSub : ∀ p, p ∈ draws → p ∈ draws')
    (hcpFreeze : ∀ x, MultiProcess.cpStep x ⟨.freeze iid, .Ok pre.nextFrozenId⟩ (cpStackPre x) = cpStackPre x)
    (haccFreeze : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x)
    (hnoRollTo : ∀ j, ¬ MultiProcess.RollsBackTo tr i j)
    (ready : (kPre iid).failed = false) (quiet : (kPre iid).Quiescent)
    (physical : RepFrozen frozen (kPre iid) inp) :
    DagStepPost F W ms ren k i tr ⟨.freeze iid, .Ok pre.nextFrozenId⟩
      ((pre.dropInput iid).allocFrozen frozen) draws' kPre cpStackPre := by
  classical
  have hrepIid : RepM inp (kPre iid) (gPre iid) (ctrPre iid) := by
    have hl := hsim.liveInv iid inp live
    simpa [ready] using hl
  have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
    intro x
    rw [hmsPost]
    simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput,
      MultiProcess.setFn]
    by_cases hxi : x = iid
    · subst hxi; simp
    · simp only [hxi, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
  refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre,
    Function.update fmPre pre.nextFrozenId (kPre iid),
    Function.update fmsPre pre.nextFrozenId (ms k i iid), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { freshInputs := fun x hx => by
          have hfx := hsim.freshInputs x hx
          refine ⟨?_, hfx.2.1, hfx.2.2.1, hfx.2.2.2.1, hfx.2.2.2.2⟩
          simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput,
            MultiProcess.setFn]
          split
          · rfl
          · exact hfx.1
        liveInv := fun x inpX hx => by
          simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput,
            MultiProcess.setFn] at hx
          split at hx
          · cases hx
          · exact hsim.liveInv x inpX hx
        allModelInv := hsim.allModelInv
        modOuterBound := hsim.modOuterBound
        frozenCert := fun fid fr hfr => by
          simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput,
            MultiProcess.setFn] at hfr
          by_cases hfid : fid = pre.nextFrozenId
          · subst hfid
            simp only [↓reduceIte, Option.some.injEq] at hfr
            subst hfr
            refine ⟨Nat.lt_succ_self _, ?_⟩
            simp only [Function.update_self]
            exact ⟨quiet, (hsim.allModelInv iid).1, (hsim.allModelInv iid).2.1,
              (hsim.allModelInv iid).2.2, ⟨inp, gPre iid, ctrPre iid, hrepIid,
                (hmsPre.1 iid inp live).symm, physical⟩⟩
          · simp only [hfid, ↓reduceIte] at hfr
            obtain ⟨hltF, hcertF⟩ := hsim.frozenCert fid fr hfr
            refine ⟨Nat.lt_succ_of_lt hltF, ?_⟩
            simpa only [Function.update_of_ne hfid] using hcertF
        tokens := by
          have ht := hsim.tokens
          have hdrop : ∀ x inpX, ((pre.dropInput iid).allocFrozen frozen).inputs x = some inpX →
              pre.inputs x = some inpX := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput,
              MultiProcess.setFn] at hx
            split at hx
            · cases hx
            · exact hx
          exact
            { tokenOwnerInj := ht.tokenOwnerInj
              modOwnerInj := ht.modOwnerInj
              modDistinct := ht.modDistinct
              disjointOwners := ht.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := ht.heldDrawn o ho
                exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                obtain ⟨x', hx'⟩ := ht.markDrawn x inpX m (hdrop x inpX hx) hm
                exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (ht.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := ht.tokensLt
              modTokensLt := ht.modTokensLt
              inputMarks := fun x inpX hx => ht.inputMarks x inpX (hdrop x inpX hx)
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx =>
                ht.openMarkSessionDisjoint x inpX pos m tid cp (hdrop x inpX hx)
              openMarkModDisjoint := fun x inpX pos m mId mcp hx =>
                ht.openMarkModDisjoint x inpX pos m mId mcp (hdrop x inpX hx) } }
  · intro x; exact (hcpFreeze x).symm
  · intro x; rw [hrenEq, haccFreeze x]; exact hsync x
  · intro x; unfold ModelEventSimM6; split <;> rfl
  · refine
      { built := fun _ _ h => by cases h
        inspected := fun _ _ h => by cases h
        named := fun _ _ _ h => by cases h
        kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
        otherInput := fun x _ => hmsEq x
        restored := fun j _ _ h => (hnoRollTo j h).elim
        declared := fun _ _ h => by cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    obtain ⟨j, hj, hmj, hcpj⟩ := hmarks x pos m hm
    exact ⟨j, Nat.lt_succ_of_lt hj, hmj, hcpj⟩
  · intro fid fr hfr
    rw [hrenEq]
    simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput,
      MultiProcess.setFn] at hfr
    by_cases hfid : fid = pre.nextFrozenId
    · subst hfid
      simp only [↓reduceIte, Option.some.injEq] at hfr
      exact ⟨i, Nat.lt_succ_self i, iid, hevAt, Function.update_self ..,
        by simpa only [Function.update_self] using hsync iid⟩
    · simp only [hfid, ↓reduceIte] at hfr
      obtain ⟨j, hj, iidF, hevj, hfmsj, hsyncj⟩ := hfrozens fid fr hfr
      exact ⟨j, Nat.lt_succ_of_lt hj, iidF, hevj,
        by simpa only [Function.update_of_ne hfid] using hfmsj,
        by simpa only [Function.update_of_ne hfid] using hsyncj⟩
  · intro x _; rw [hrenEq, haccFreeze x]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

private theorem dag_step_local_freeze_err {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {iid : InputId}
    {pre : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    {inp returned : parse.Input} {err : core.io.error.Error}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun x => match (pre.updateInput iid returned).inputs x with
      | some inp => meaningOfInput inp | none => ms k i x)
    (hsync : ∀ x, AcceptedSyncM6 (kPre x) (MultiProcess.settledDeclsState F W ms ren k i x))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (live : pre.inputs iid = some inp)
    (hrenEq : (fun s : Model.EventPos => if s = ⟨k, i⟩ then ren ⟨k, i⟩ else ren s) = ren)
    (hdrawsSub : ∀ p, p ∈ draws → p ∈ draws')
    (hcpFreeze : ∀ x, MultiProcess.cpStep x ⟨.freeze iid, .Err err⟩ (cpStackPre x) = cpStackPre x)
    (haccFreeze : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x)
    (hnoRollTo : ∀ j, ¬ MultiProcess.RollsBackTo tr i j)
    (physical : if (kPre iid).failed then RepMFailed returned (kPre iid) (gPre iid) (ctrPre iid)
      else RepM returned (kPre iid) (gPre iid) (ctrPre iid))
    (grows : ArenasExtend inp returned) (readsBack : ArenasExtend returned inp) :
    DagStepPost F W ms ren k i tr ⟨.freeze iid, .Err err⟩
      (pre.updateInput iid returned) draws' kPre cpStackPre := by
  classical
  have hmeanRet : meaningOfInput returned = meaningOfInput inp :=
    (meaningOfInput_eq_of_mutual_arenasExtend grows readsBack).symm
  have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
    intro x
    rw [hmsPost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn]
    by_cases hxi : x = iid
    · simp only [hxi, ↓reduceIte, hmeanRet]
      exact (hmsPre.1 iid inp live).symm
    · simp only [hxi, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
  refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { freshInputs := fun x hx => by
          have hfx := hsim.freshInputs x hx
          have hne : x ≠ iid := by
            intro heq; subst heq; rw [hfx.1] at live; cases live
          refine ⟨?_, hfx.2.1, hfx.2.2.1, hfx.2.2.2.1, hfx.2.2.2.2⟩
          simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
          exact hfx.1
        liveInv := fun x inpX hx => by
          simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
          by_cases hxi : x = iid
          · subst hxi
            simp only [↓reduceIte, Option.some.injEq] at hx
            subst hx
            exact physical
          · simp only [hxi, ↓reduceIte] at hx
            exact hsim.liveInv x inpX hx
        allModelInv := hsim.allModelInv
        modOuterBound := hsim.modOuterBound
        frozenCert := hsim.frozenCert
        tokens := by
          have ht := hsim.tokens
          have hpreInp : ∀ x inpX, (pre.updateInput iid returned).inputs x = some inpX →
              ∃ inp0, pre.inputs x = some inp0 := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
            by_cases hxi : x = iid
            · subst hxi; exact ⟨inp, live⟩
            · simp only [hxi, ↓reduceIte] at hx; exact ⟨inpX, hx⟩
          exact
            { tokenOwnerInj := ht.tokenOwnerInj
              modOwnerInj := ht.modOwnerInj
              modDistinct := ht.modDistinct
              disjointOwners := ht.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := ht.heldDrawn o ho
                exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                obtain ⟨x', hx'⟩ := ht.markDrawn x inp0 m h0 hm
                exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (ht.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := ht.tokensLt
              modTokensLt := ht.modTokensLt
              inputMarks := fun x inpX hx => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                exact ht.inputMarks x inp0 h0
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                exact ht.openMarkSessionDisjoint x inp0 pos m tid cp h0
              openMarkModDisjoint := fun x inpX pos m mId mcp hx => by
                obtain ⟨inp0, h0⟩ := hpreInp x inpX hx
                exact ht.openMarkModDisjoint x inp0 pos m mId mcp h0 } }
  · intro x; exact (hcpFreeze x).symm
  · intro x; rw [hrenEq, haccFreeze x]; exact hsync x
  · intro x; unfold ModelEventSimM6; split
    · rfl
    · exact ⟨Or.inl rfl, fun hf => ⟨hf, rfl⟩⟩
  · refine
      { built := fun _ _ h => by cases h
        inspected := fun _ _ h => by cases h
        named := fun _ _ _ h => by cases h
        kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
        otherInput := fun x _ => hmsEq x
        restored := fun j _ _ h => (hnoRollTo j h).elim
        declared := fun _ _ h => by cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    obtain ⟨j, hj, hmj, hcpj⟩ := hmarks x pos m hm
    exact ⟨j, Nat.lt_succ_of_lt hj, hmj, hcpj⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨j, hj, iidF, hevj, hfmsj, hsyncj⟩ := hfrozens fid fr hfr
    exact ⟨j, Nat.lt_succ_of_lt hj, iidF, hevj, hfmsj, hsyncj⟩
  · intro x _; rw [hrenEq, haccFreeze x]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

private theorem dag_step_local_freeze {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {iid : InputId} {ret : MultiProcess.CallReturn (.freeze iid)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.freeze iid, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.freeze iid, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun x => match post.inputs x with
      | some inp => meaningOfInput inp | none => ms k i x)
    (hsync : ∀ x, AcceptedSyncM6 (kPre x) (MultiProcess.settledDeclsState F W ms ren k i x))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.freeze iid, ret⟩ post draws' kPre cpStackPre := by
  classical
  obtain ⟨inp, raw, _, _, live, replies, postDraws, run, leave⟩ := freeze_step_run hstep
  have result := freeze_sim (hsim.liveInv iid inp live) (hsim.allModelInv iid).1 replies run
  have hrenEq : (fun s : Model.EventPos => if s = ⟨k, i⟩ then ren ⟨k, i⟩ else ren s) = ren := by
    funext s; split <;> simp_all
  have hdrawsSub : ∀ p, p ∈ draws → p ∈ draws' := by
    intro p hp
    rw [← postDraws]
    exact simpleReplies_draws_sub replies p hp
  have hcpFreeze : ∀ x, MultiProcess.cpStep x ⟨.freeze iid, ret⟩ (cpStackPre x) = cpStackPre x := by
    intro x; unfold MultiProcess.cpStep; split <;> rfl
  have haccFreeze : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
      MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt]
    split
    · rfl
    · cases ret <;> rfl
  have hnoRollTo : ∀ j, ¬ MultiProcess.RollsBackTo tr i j := by
    intro j ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  cases raw with
  | Ok frozen =>
    obtain ⟨ready, quiet, physical⟩ := result.1 frozen rfl
    obtain ⟨rfl, rfl⟩ := leave
    exact dag_step_local_freeze_ok hevAt hsim hmsPre hmsPost hsync hmarks hfrozens
      live hrenEq hdrawsSub hcpFreeze haccFreeze hnoRollTo ready quiet physical
  | Err refusal =>
    rcases refusal with ⟨err, returned⟩
    obtain ⟨physical, grows, readsBack⟩ := result.2 err returned rfl
    obtain ⟨rfl, rfl⟩ := leave
    exact dag_step_local_freeze_err hsim hmsPre hmsPost hsync hmarks hfrozens
      live hrenEq hdrawsSub hcpFreeze haccFreeze hnoRollTo physical grows readsBack

private theorem km_flushed_eq_of_allChecked {k : Model.KM} (hc : Model.AllChecked k) :
    k.flushed = k := by
  cases k with
  | mk entries marks artifacts view isRoot nativeNames failed =>
    simp only [Model.KM.flushed]
    congr 1
    have hmap : entries.map (fun e => { e with checked := true }) = entries.map id := by
      apply List.map_congr_left
      intro e he
      have hchk := hc e he
      cases e with
      | mk te o imp => cases te; simp_all
    simpa only [List.map_id] using hmap

private theorem dag_step_local_writeBootstrap_common {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {path : String}
    {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {ret : MultiProcess.CallReturn (.writeBootstrap j path secs tc)}
    {pre : Layered.Host.SimpleStateM6} {draws : Draws}
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.writeBootstrap j path secs tc, ret⟩)
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match pre.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hok : ∀ bytes, ret = .Ok bytes →
      (kPre j).failed = false ∧ Model.AllChecked (kPre j) ∧
      (MultiProcess.UsedSnapshotWrite W k i →
        CertSnapshot (MultiProcess.emittedSections F) (kPre j) (ms k i j)
          (MultiProcess.settledDeclsState F W ms ren k i j) bytes secs tc)) :
    DagStepPost F W ms ren k i tr ⟨.writeBootstrap j path secs tc, ret⟩ pre draws kPre cpStackPre := by
  classical
  have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
  have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.writeBootstrap j path secs tc, ret⟩ (cpStackPre x) = cpStackPre x := by
    intro x; unfold MultiProcess.cpStep; split <;> rfl
  have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
    intro x; rw [hmsPost]; dsimp only
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
      MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x hne; conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
      ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
  have hsyncJ : AcceptedSyncM6 (kPre j) (MultiProcess.settledDeclsState F W ms ren k (i + 1) j) ∧
      settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
        settledCount (MultiProcess.settledDeclsState F W ms ren k (i + 1) j).decls := by
    cases ret with
    | Err e =>
      have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = MultiProcess.settledDeclsState F W ms ren k i j := by
        conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
          ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
      rw [haccJ]; exact ⟨hsync j, le_rfl⟩
    | Ok bytes =>
      obtain ⟨_, hallChk, _⟩ := hok bytes rfl
      have hfl := km_flushed_eq_of_allChecked hallChk
      have haccJ : MultiProcess.settledDeclsState F W ms ren k (i + 1) j = (MultiProcess.settledDeclsState F W ms ren k i j).settle := by
        conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
          ne_eq, not_true_eq_false, ↓reduceIte, MultiProcess.stepOwn]
      rw [haccJ]
      have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls, p.2 = true := by
        intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      have hscPost : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls =
          (MultiProcess.settledDeclsState F W ms ren k i j).decls.length := by
        rw [Leap.Statement.settledCount_of_all hallTrue]; simp [MultiProcess.SettledState.settle]
      have hscLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
          (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
        List.Sublist.length_le (List.takeWhile_sublist _)
      exact ⟨hfl ▸ acceptedSyncM6_of_settle (hsync j), hscPost ▸ hscLe⟩
  refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
    hsim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact (hcpEq x).symm
  · intro x; rw [hrenEq]
    by_cases hxj : x = j
    · subst x; exact hsyncJ.1
    · rw [haccOther x hxj]; exact hsync x
  · intro x; unfold ModelEventSimM6
    by_cases hxj : x = j
    · subst x
      simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
      cases ret with
      | Err _ => trivial
      | Ok bytes =>
        obtain ⟨hkf, hallChk, _⟩ := hok bytes rfl
        have hfl := km_flushed_eq_of_allChecked hallChk
        exact ⟨hkf, hkf, by rw [hfl]⟩
    · simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, Option.some.injEq,
        Ne.symm hxj, not_false_eq_true, ↓reduceIte]
  · refine
      { built := fun _ _ h => by cases h
        inspected := fun _ _ h => by cases h
        named := fun _ _ _ h => by cases h
        kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
        otherInput := fun x _ => hmsEq x
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr hfr
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _; rw [hrenEq]
    by_cases hxj : x = j
    · subst x; exact ⟨hsyncJ.2, rfl⟩
    · rw [haccOther x hxj]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro iidJ pathJ secsJ tcJ bytesJ heq hrel
    cases heq
    exact (hok bytesJ rfl).2.2 hrel

private theorem dag_step_local_writeBootstrap {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {j : InputId} {path : String}
    {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {ret : MultiProcess.CallReturn (.writeBootstrap j path secs tc)}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.writeBootstrap j path secs tc, ret⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.writeBootstrap j path secs tc, ret⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.writeBootstrap j path secs tc, ret⟩ post draws' kPre cpStackPre := by
  classical
  cases hstep with
  | writeBootstrapUnrelied iid' path' secs' tc' hcall hunrel _ hokPre hpost hdraws =>
    cases hcall
    subst hpost; subst hdraws
    refine dag_step_local_writeBootstrap_common hFk hevAt hsim hmsPre hmsPost hsync hmarks hfrozens ?_
    intro bytes hret
    subst hret
    have hnotRel : ¬ MultiProcess.UsedSnapshotWrite W k i := by
      rcases hunrel with h | h
      · exact h
      · simp [MultiProcess.Event.published] at h
    obtain ⟨inp, hlive, htf, hjobs⟩ := hokPre (by simp [MultiProcess.Event.published])
    have hl := hsim.liveInv j inp hlive
    cases hkf : (kPre j).failed with
    | true =>
      have hfail : RepMFailed inp (kPre j) (gPre j) (ctrPre j) := by simpa only [hkf, ↓reduceIte] using hl
      rw [hfail.failed.1] at htf; cases htf
    | false =>
      have hrep : RepM inp (kPre j) (gPre j) (ctrPre j) := by
        simpa only [hkf, Bool.false_eq_true, ↓reduceIte] using hl
      have hallChk : Model.AllChecked (kPre j) := by
        intro e mem
        exact hrep.jobs.model.all_checked_of_empty hjobs _ (List.mem_map.mpr ⟨e, mem, rfl⟩)
      exact ⟨rfl, hallChk, fun hrel => (hnotRel hrel).elim⟩
  | intro args used out staged published live run replies hpub leave =>
    rcases args with ⟨⟨s, ⟨hsecs⟩⟩⟩
    dsimp only [Layered.Host.simpleArgsAtM6] at live
    dsimp only [pureM6Program, pureM6Impl, Leap.Host.Occurrence.BodyImplementation.implementation,
      Layered.Host.simplePackM6] at run
    have hdraws : draws' = draws :=
      Layered.Stateful.WriteBootstrap.write_bootstrap_noDraws replies run
    subst hdraws
    cases ret with
    | Err err =>
      cases out with
      | Ok _ => simp [Layered.Host.simpleLeaveStateM6] at leave
      | Err err' =>
        simp only [Layered.Host.simpleLeaveStateM6] at leave
        split at leave
        · have hpost : post = pre := (Option.some.inj leave).symm
          subst hpost
          exact dag_step_local_writeBootstrap_common hFk hevAt hsim hmsPre hmsPost hsync hmarks hfrozens
            (fun _ h => by cases h)
        · cases leave
    | Ok bytes =>
      cases out with
      | Err _ => simp [Layered.Host.simpleLeaveStateM6] at leave
      | Ok u =>
        cases u
        simp only [Layered.Host.simpleLeaveStateM6, Option.some.injEq] at leave
        have hpost : post = pre := leave.symm
        subst hpost
        obtain ⟨hkf, hquiet, hnoUn, hsecsM, hrep, hwb⟩ :=
          Layered.Stateful.WriteBootstrap.write_bootstrap_cert_ok
            (hsim.liveInv j s live) (hsim.allModelInv j).1 replies run
        refine dag_step_local_writeBootstrap_common hFk hevAt hsim hmsPre hmsPost hsync hmarks hfrozens ?_
        intro bytes' hret
        cases hret
        refine ⟨hkf, hquiet.2.2.2.2, fun hrel => ?_⟩
        exact ⟨hquiet, hnoUn, hsecsM, (hsim.allModelInv j).1, (hsim.allModelInv j).2.1,
          (hsim.allModelInv j).2.2, hsync j,
          ⟨s, gPre j, ctrPre j, hrep, (hmsPre.1 j s live).symm, hwb bytes (hpub hrel)⟩⟩

private theorem dag_step_local_pool_noInput {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {ev : MultiProcess.Event}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ev)
    (hpool : (∃ nm ret, ev = ⟨.checkerPool nm, ret⟩) ∨ (∃ pid ret, ev = ⟨.cloneCheckers pid, ret⟩))
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre ev post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
  classical
  have hstepInfo : (∃ ch, post = pre.allocPool ch) ∧ (∀ q, q ∈ draws → q ∈ draws') := by
    cases hstep with
    | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ =>
      rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hcall
    | intro args used out staged published input run replies _ leave =>
      have hsub : ∀ q, q ∈ draws → q ∈ draws' := fun q hq => simpleReplies_draws_sub replies q hq
      rcases hpool with ⟨nm, ret, rfl⟩ | ⟨pid, ret, rfl⟩
      · simp only [Layered.Host.simpleLeaveStateM6] at leave
        by_cases hr : ret = pre.nextPoolId <;> simp [hr] at leave
        exact ⟨⟨out, leave.symm⟩, hsub⟩
      · simp only [Layered.Host.simpleLeaveStateM6] at leave
        by_cases hr : ret = pre.nextPoolId <;> simp [hr] at leave
        exact ⟨⟨out, leave.symm⟩, hsub⟩
  obtain ⟨⟨ch, hpost⟩, hdrawsSub⟩ := hstepInfo
  have hrenEq : (fun site : Model.EventPos => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; split <;> simp_all
  have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
    intro x
    rw [hmsPost, hpost]
    dsimp only [Layered.Host.SimpleStateM6.allocPool]
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hinpNone : ev.input? = none := by
    rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt, hinpNone, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hpost
    exact
      { freshInputs := hsim.freshInputs
        liveInv := hsim.liveInv
        allModelInv := hsim.allModelInv
        modOuterBound := hsim.modOuterBound
        frozenCert := hsim.frozenCert
        tokens :=
          { tokenOwnerInj := hsim.tokens.tokenOwnerInj
            modOwnerInj := hsim.tokens.modOwnerInj
            modDistinct := hsim.tokens.modDistinct
            disjointOwners := hsim.tokens.disjointOwners
            heldDrawn := fun o ho => by obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
            markDrawn := fun x inpX m hx hm => by obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx hm; exact ⟨x', hdrawsSub _ hx'⟩
            ctrDrawn := fun x => (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
            tokensLt := hsim.tokens.tokensLt
            modTokensLt := hsim.tokens.modTokensLt
            inputMarks := hsim.tokens.inputMarks
            openMarkSessionDisjoint := hsim.tokens.openMarkSessionDisjoint
            openMarkModDisjoint := hsim.tokens.openMarkModDisjoint } }
  · intro x; unfold MultiProcess.cpStep; simp only [hinpNone, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
  · intro x; rw [hrenEq, haccEq x]; exact hsync x
  · intro x; unfold ModelEventSimM6; simp only [hinpNone, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
  · refine
      { built := fun _ _ h => by rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        inspected := fun _ _ h => by rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        named := fun _ _ _ h => by rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
        otherInput := fun x _ => hmsEq x
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        thawInherits := fun _ _ _ _ _ h => by rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by
          rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases h with h | h <;> cases h }
  · intro x pos m hm
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr
      (by simpa only [hpost, Layered.Host.SimpleStateM6.allocPool] using hfr)
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  · intro _ _ _ _ _ h; rcases hpool with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h

/-- Updating `checkers` alone preserves `RepM` and `RepMFailed`. -/
private theorem repM_with_checkers {s : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} (ch : parse.checkers.Checkers)
    (h : if k.failed then RepMFailed s k g ctr else RepM s k g ctr) :
    if k.failed then RepMFailed { s with checkers := ch } k g ctr
    else RepM { s with checkers := ch } k g ctr := by
  let s' : parse.Input := { s with checkers := ch }
  have hfeq : RepFieldsEq s s' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  have hstep : RepStep s s' := ⟨hfeq, fun _ hl => ⟨hl.cached, hl.memo⟩, Or.inl, id⟩
  have hgrow : ArenasExtend s s' := ArenasExtend.refl s
  have hpack : ∀ {rows}, RepPacked s rows → RepPacked s' rows := by
    intro rows hp
    refine { hp with bounded := { hp.bounded with }, baseCoherence := ?_ }
    obtain ⟨img, paired, base⟩ := hp.baseCoherence
    refine ⟨img, paired, fun image equal => ?_⟩
    obtain ⟨w⟩ := base image equal
    exact ⟨{ w with }⟩
  have hmarks : RepMarksM s k g ctr → RepMarksM s' k g ctr := fun hm => { hm with }
  cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact
      { notFailed := h.notFailed
        packed := hpack h.packed
        partialShape := h.partialShape
        live := h.live
        views := RepViews.tables_grow h.views hgrow rfl rfl rfl rfl (fun _ _ hg => hg)
          h.packed.envRows.names le_rfl le_rfl
        marks := hmarks h.marks
        caches := h.caches.of_repStep hstep
        jobs := h.jobs.of_repFields hfeq
        identityOK := h.identityOK.of_arenasExtend hgrow
        prefixSafeRowRefs := h.prefixSafeRowRefs }
  · exact
      { failed := h.failed
        packed := hpack h.packed
        effectiveForward := fun r hr => by
          obtain ⟨hd, raw, hrow, hden⟩ := h.effectiveForward r hr
          exact ⟨hd, raw, hrow, hden.mono hgrow⟩
        routingBounds := h.routingBounds
        marks := hmarks h.marks
        caches := { h.caches with }
        localFlatNone := h.localFlatNone
        closuresFlatOK := h.closuresFlatOK }

private theorem dag_step_local_bindCheckers {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {iid : InputId} {pid : MultiProcess.PoolId}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ⟨.bindCheckers iid pid, ()⟩)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre
      ⟨.bindCheckers iid pid, ()⟩ post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid' => match post.inputs iid' with
      | some inp => meaningOfInput inp | none => ms k i iid')
    (hsync : ∀ iid', AcceptedSyncM6 (kPre iid') (MultiProcess.settledDeclsState F W ms ren k i iid'))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i) :
    DagStepPost F W ms ren k i tr ⟨.bindCheckers iid pid, ()⟩ post draws' kPre cpStackPre := by
  classical
  have hstepInfo : ∃ (inp : parse.Input) (ch : parse.checkers.Checkers),
      pre.inputs iid = some inp ∧
      post = (pre.updateInput iid { inp with checkers := ch }).dropPool pid ∧
      (∀ q, q ∈ draws → q ∈ draws') := by
    cases hstep with
    | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
    | intro args used out staged published input run replies _ leave =>
      have hsub : ∀ q, q ∈ draws → q ∈ draws' := fun q hq => simpleReplies_draws_sub replies q hq
      simp only [Layered.Host.simpleArgsAtM6] at input
      have hlive : pre.inputs iid = some args.down.1 := input.1
      have hout : out = { args.down.1 with checkers := args.down.2 } := by
        simp only [pureM6Program, pureM6Impl, Leap.Host.Implementation.lift, Leap.Host.liftCore,
          parse.Input.bind_checkers, Layered.Host.simplePackM6, Std.bind_ok] at run
        exact (congrArg Prod.fst (Result.ok_injective run)).symm
      simp only [Layered.Host.simpleLeaveStateM6] at leave
      have hpost : post = (pre.updateInput iid { args.down.1 with checkers := args.down.2 }).dropPool pid := by
        rw [← hout]; exact (Option.some.inj leave).symm
      exact ⟨args.down.1, args.down.2, hlive, hpost, hsub⟩
  obtain ⟨inp, ch, hlive, hpost, hdrawsSub⟩ := hstepInfo
  let inp' : parse.Input := { inp with checkers := ch }
  have hrenEq : (fun site : Model.EventPos => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
    funext site; split <;> simp_all
  have hmsEq : ∀ x, ms k (i + 1) x = ms k i x := by
    intro x
    rw [hmsPost, hpost]
    dsimp only [Layered.Host.SimpleStateM6.dropPool, Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn]
    by_cases hxi : x = iid
    · subst hxi
      simp only [↓reduceIte]
      exact (meaningOfInput_eq_of_mutual_arenasExtend (s₀ := inp') (s := inp)
        (ArenasExtend.refl _) (ArenasExtend.refl _)).trans (hmsPre.1 x inp hlive).symm
    · simp only [hxi, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
  have haccEq : ∀ x, MultiProcess.settledDeclsState F W ms ren k (i + 1) x = MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt]
    split <;> rfl
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  have hupdSim : HostSimM6 (MultiProcess.emittedSections F) (pre.updateInput iid inp') draws'
      (Function.update kPre iid (kPre iid)) (Function.update gPre iid (gPre iid))
      cpStackPre ctrPre fmPre fmsPre := by
    have hall := hsim.allModelInv iid
    exact hostSimM6_updateInput_markTokens hsim hlive hdrawsSub rfl
      (fun pos m hm => ⟨m, hm, rfl, rfl⟩)
      (repM_with_checkers ch (hsim.liveInv iid inp hlive)) hall.1 hall.2.1 hall.2.2 (hsim.modOuterBound iid)
  have hupdSim' : HostSimM6 (MultiProcess.emittedSections F) post draws'
      kPre gPre cpStackPre ctrPre fmPre fmsPre := by
    rw [Function.update_eq_self, Function.update_eq_self] at hupdSim
    subst hpost
    exact
      { freshInputs := hupdSim.freshInputs
        liveInv := hupdSim.liveInv
        allModelInv := hupdSim.allModelInv
        modOuterBound := hupdSim.modOuterBound
        frozenCert := hupdSim.frozenCert
        tokens :=
          { tokenOwnerInj := hupdSim.tokens.tokenOwnerInj
            modOwnerInj := hupdSim.tokens.modOwnerInj
            modDistinct := hupdSim.tokens.modDistinct
            disjointOwners := hupdSim.tokens.disjointOwners
            heldDrawn := hupdSim.tokens.heldDrawn
            markDrawn := hupdSim.tokens.markDrawn
            ctrDrawn := hupdSim.tokens.ctrDrawn
            tokensLt := hupdSim.tokens.tokensLt
            modTokensLt := hupdSim.tokens.modTokensLt
            inputMarks := hupdSim.tokens.inputMarks
            openMarkSessionDisjoint := hupdSim.tokens.openMarkSessionDisjoint
            openMarkModDisjoint := hupdSim.tokens.openMarkModDisjoint } }
  refine ⟨ren ⟨k, i⟩, kPre, gPre, cpStackPre, ctrPre, fmPre, fmsPre,
    hupdSim', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; unfold MultiProcess.cpStep; split <;> rfl
  · intro x; rw [hrenEq, haccEq x]; exact hsync x
  · intro x; unfold ModelEventSimM6; split <;> rfl
  · refine
      { built := fun _ _ h => by cases h
        inspected := fun _ _ h => by cases h
        named := fun _ _ _ h => by cases h
        kept := fun x _ => by rw [hmsEq x]; exact HandleInterp.le_refl _
        otherInput := fun x _ => hmsEq x
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
    exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hrenEq]
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr
      (by simpa only [hpost, Layered.Host.SimpleStateM6.dropPool, Layered.Host.SimpleStateM6.updateInput] using hfr)
    exact ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, hsyncF⟩
  · intro x _; rw [hrenEq, haccEq x]; exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step leaf for local (non-import, non-bootstrap-load, non-thaw) M6 calls
over `SimpleStepM6 pureM6Program (ReliedWrite W k i)`. -/
theorem dag_step_local_simple {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : MultiProcess.Transcript} {ev : MultiProcess.Event}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (_laws : StdLibraryLaws)
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ev)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre ev post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = MultiProcess.cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (_hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    (hlocal :
      (∀ j arg bs h p, ev ≠ ⟨.importModuleArtifact j arg bs h, .Ok p⟩) ∧
      (∀ bs secs tc th j, ev ≠ ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩) ∧
      (∀ bs secs tc th j, ev ≠ ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩) ∧
      (∀ fid th j, ev ≠ ⟨.thaw fid th, j⟩))
    (huniqRoll : ∀ j₁ j₂ iid, ev.input? = some iid →
      MultiProcess.RollsBackTo tr i j₁ → MultiProcess.RollsBackTo tr i j₂ → j₁ = j₂)
    (hlt : CpStackTokensLt pre cpStackPre) :
    DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
  classical
  by_cases isFreeze : ∃ (iid : InputId) (ret : MultiProcess.CallReturn (.freeze iid)), ev = ⟨.freeze iid, ret⟩
  · obtain ⟨iid, ret, rfl⟩ := isFreeze
    exact dag_step_local_freeze hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
  · by_cases isImportErr : ∃ j arg bs h err, ev = ⟨.importModuleArtifact j arg bs h, .Err err⟩
    · obtain ⟨j, arg, bs, h, err, rfl⟩ := isImportErr
      exact dag_step_local_import_err hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isLoadErr : ∃ bs secs tc th err, ev = ⟨.loadBootstrapMapped bs secs tc th, .Err err⟩
    · obtain ⟨bs, secs, tc, th, err, rfl⟩ := isLoadErr
      exact dag_step_local_load_err (isRoot := false) hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isLoadRootErr : ∃ bs secs tc th err, ev = ⟨.loadBootstrapMappedRoot bs secs tc th, .Err err⟩
    · obtain ⟨bs, secs, tc, th, err, rfl⟩ := isLoadRootErr
      exact dag_step_local_load_err (isRoot := true) hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isNewRoot : ∃ th retId, ev = ⟨.newRoot th, retId⟩
    · obtain ⟨th, retId, rfl⟩ := isNewRoot
      exact dag_step_local_new true hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isNewInput : ∃ th retId, ev = ⟨.session (.newInput th), retId⟩
    · obtain ⟨th, retId, rfl⟩ := isNewInput
      exact dag_step_local_new false hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isFlush : ∃ j ret, ev = ⟨.session (.flush j), ret⟩
    · obtain ⟨j, ret, rfl⟩ := isFlush
      exact dag_step_local_session_flush hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isWhnf : ∃ j ps e n ret, ev = ⟨.session (.whnfUnder j ps e n), ret⟩
    · obtain ⟨j, ps, e, n, ret, rfl⟩ := isWhnf
      exact dag_step_local_session_whnf hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isInfer : ∃ j ps e n ret, ev = ⟨.session (.inferUnder j ps e n), ret⟩
    · obtain ⟨j, ps, e, n, ret, rfl⟩ := isInfer
      exact dag_step_local_session_infer hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isDefEq : ∃ j ps a b n ret, ev = ⟨.session (.defEqUnder j ps a b n), ret⟩
    · obtain ⟨j, ps, a, b, n, ret, rfl⟩ := isDefEq
      exact dag_step_local_session_defEq hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isCp : ∃ j ret, ev = ⟨.session (.checkpoint j), ret⟩
    · obtain ⟨j, ret, rfl⟩ := isCp
      exact dag_step_local_session_checkpoint hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens hlt
    by_cases isTakeRel : ∃ j ret, ev = ⟨.session (.takeRelease j), ret⟩
    · obtain ⟨j, ret, rfl⟩ := isTakeRel
      exact dag_step_local_session_takeRelease hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isNameNat : ∃ j idx nm ret, ev = ⟨.nameNativeModule j idx nm, ret⟩
    · obtain ⟨j, idx, nm, ret, rfl⟩ := isNameNat
      exact dag_step_local_nameNative hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isRegister : ∃ j idx names ret, ev = ⟨.registerUnexposedDefs j idx names, ret⟩
    · obtain ⟨j, idx, names, ret, rfl⟩ := isRegister
      exact dag_step_local_registerUnexposedDefs hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isRbMod : ∃ j cp ret, ev = ⟨.rollbackModuleArtifact j cp, ret⟩
    · obtain ⟨j, cp, ret, rfl⟩ := isRbMod
      exact dag_step_local_rollbackModule hFk hevAt hstep hsim hmsPre hmsPost hsync hcp hmarks hfrozens huniqRoll
    by_cases isBeginMod : ∃ j arg ret, ev = ⟨.beginModuleArtifact j arg, ret⟩
    · obtain ⟨j, arg, ret, rfl⟩ := isBeginMod
      exact dag_step_local_beginModule hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens hlt
    by_cases isCommitMod : ∃ j cp arg prov ret, ev = ⟨.commitModuleArtifact j cp arg prov, ret⟩
    · obtain ⟨j, cp, arg, prov, ret, rfl⟩ := isCommitMod
      exact dag_step_local_commitModule hFk hevAt hstep hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens huniqRoll
    by_cases isDeclare : ∃ j raw ret, ev = ⟨.session (.declare j raw), ret⟩
    · obtain ⟨j, raw, ret, rfl⟩ := isDeclare
      exact dag_step_local_session_declare hFk hevAt hstep hnc hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isInspect : ∃ j op ret, ev = ⟨.session (.inspect j op), ret⟩
    · obtain ⟨j, op, ret, rfl⟩ := isInspect
      exact dag_step_local_session_inspect hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isStrName : ∃ j pfx text ret, ev = ⟨.session (.mkStrName j pfx text), ret⟩
    · obtain ⟨j, pfx, text, ret, rfl⟩ := isStrName
      exact dag_step_local_session_strName hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isNumName : ∃ j pfx num ret, ev = ⟨.session (.mkNumName j pfx num), ret⟩
    · obtain ⟨j, pfx, num, ret, rfl⟩ := isNumName
      exact dag_step_local_session_numName hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isCommitCp : ∃ j tid ret, ev = ⟨.session (.commitCheckpoint j tid), ret⟩
    · obtain ⟨j, tid, ret, rfl⟩ := isCommitCp
      exact dag_step_local_session_commitCp hFk hevAt hstep hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens
    by_cases isLevel : ∃ j u ret, ev = ⟨.session (.level j u), ret⟩
    · obtain ⟨j, u, ret, rfl⟩ := isLevel
      exact dag_step_local_session_level hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isNode : ∃ j nd ret, ev = ⟨.session (.node j nd), ret⟩
    · obtain ⟨j, nd, ret, rfl⟩ := isNode
      exact dag_step_local_session_node hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isRbCp : ∃ j tid ret, ev = ⟨.session (.rollbackCheckpoint j tid), ret⟩
    · obtain ⟨j, tid, ret, rfl⟩ := isRbCp
      exact dag_step_local_session_rollbackCp hFk hevAt hstep hsim hmsPre hmsPost hsync hcp hmarks hfrozens huniqRoll
    by_cases isEnterRoot : ∃ j idx nm imports mask exposeAll exposed ret, ev = ⟨.enterRootView j idx nm imports mask exposeAll exposed, ret⟩
    · obtain ⟨j, idx, nm, imports, mask, exposeAll, exposed, ret, rfl⟩ := isEnterRoot
      exact dag_step_local_enterRootView hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isViewOp : ∃ j op ret, ev = ⟨.session (.viewOp j op), ret⟩
    · obtain ⟨j, op, ret, rfl⟩ := isViewOp
      exact dag_step_local_session_viewOp hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isReleaseMem : ∃ j ret, ev = ⟨.session (.releaseCheckingMemory j), ret⟩
    · obtain ⟨j, ret, rfl⟩ := isReleaseMem
      exact dag_step_local_session_releaseMem hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isWriteBoot : ∃ j path secs tc ret, ev = ⟨.writeBootstrap j path secs tc, ret⟩
    · obtain ⟨j, path, secs, tc, ret, rfl⟩ := isWriteBoot
      exact dag_step_local_writeBootstrap hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isPool : (∃ nm ret, ev = ⟨.checkerPool nm, ret⟩) ∨ (∃ pid ret, ev = ⟨.cloneCheckers pid, ret⟩)
    · exact dag_step_local_pool_noInput hFk hevAt isPool hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    by_cases isBind : ∃ j pid, ev = ⟨.bindCheckers j pid, ()⟩
    · obtain ⟨j, pid, rfl⟩ := isBind
      exact dag_step_local_bindCheckers hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens
    exfalso
    rcases ev with ⟨call, ret⟩
    cases call with
    | session c =>
      cases c with
      | newInput th => exact isNewInput ⟨th, ret, rfl⟩
      | mkStrName j pfx text => exact isStrName ⟨j, pfx, text, ret, rfl⟩
      | mkNumName j pfx num => exact isNumName ⟨j, pfx, num, ret, rfl⟩
      | level j u => exact isLevel ⟨j, u, ret, rfl⟩
      | node j nd => exact isNode ⟨j, nd, ret, rfl⟩
      | declare j raw => exact isDeclare ⟨j, raw, ret, rfl⟩
      | flush j => exact isFlush ⟨j, ret, rfl⟩
      | checkpoint j => exact isCp ⟨j, ret, rfl⟩
      | commitCheckpoint j tid => exact isCommitCp ⟨j, tid, ret, rfl⟩
      | rollbackCheckpoint j tid => exact isRbCp ⟨j, tid, ret, rfl⟩
      | whnfUnder j ps e n => exact isWhnf ⟨j, ps, e, n, ret, rfl⟩
      | inferUnder j ps e n => exact isInfer ⟨j, ps, e, n, ret, rfl⟩
      | defEqUnder j ps a b n => exact isDefEq ⟨j, ps, a, b, n, ret, rfl⟩
      | inspect j op => exact isInspect ⟨j, op, ret, rfl⟩
      | viewOp j op => exact isViewOp ⟨j, op, ret, rfl⟩
      | releaseCheckingMemory j => exact isReleaseMem ⟨j, ret, rfl⟩
      | takeRelease j => exact isTakeRel ⟨j, ret, rfl⟩
    | newRoot th => exact isNewRoot ⟨th, ret, rfl⟩
    | registerUnexposedDefs j idx names => exact isRegister ⟨j, idx, names, ret, rfl⟩
    | nameNativeModule j idx nm => exact isNameNat ⟨j, idx, nm, ret, rfl⟩
    | enterRootView j idx nm imports mask exposeAll exposed => exact isEnterRoot ⟨j, idx, nm, imports, mask, exposeAll, exposed, ret, rfl⟩
    | beginModuleArtifact j arg => exact isBeginMod ⟨j, arg, ret, rfl⟩
    | commitModuleArtifact j cp arg prov => exact isCommitMod ⟨j, cp, arg, prov, ret, rfl⟩
    | rollbackModuleArtifact j cp => exact isRbMod ⟨j, cp, ret, rfl⟩
    | importModuleArtifact j arg bs h =>
      cases ret with
      | Ok p => exact hlocal.1 j arg bs h p rfl
      | Err err => exact isImportErr ⟨j, arg, bs, h, err, rfl⟩
    | writeBootstrap j path secs tc => exact isWriteBoot ⟨j, path, secs, tc, ret, rfl⟩
    | loadBootstrapMapped bs secs tc th =>
      cases ret with
      | Ok j => exact hlocal.2.1 bs secs tc th j rfl
      | Err err => exact isLoadErr ⟨bs, secs, tc, th, err, rfl⟩
    | loadBootstrapMappedRoot bs secs tc th =>
      cases ret with
      | Ok j => exact hlocal.2.2.1 bs secs tc th j rfl
      | Err err => exact isLoadRootErr ⟨bs, secs, tc, th, err, rfl⟩
    | freeze iid => exact isFreeze ⟨iid, ret, rfl⟩
    | thaw fid th => exact hlocal.2.2.2 fid th ret rfl
    | checkerPool nm => exact isPool (.inl ⟨nm, ret, rfl⟩)
    | cloneCheckers pid => exact isPool (.inr ⟨pid, ret, rfl⟩)
    | bindCheckers j pid => exact isBind ⟨j, pid, rfl⟩

/-- Simple-host single-step leaf for an `Ok` `importModuleArtifact` event (wrapping `dag_step_import`
and `W.importMatch` on `SimpleStepM6 pureM6Program`). -/
theorem dag_step_import_simple {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : MultiProcess.Transcript} {ev : MultiProcess.Event}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ev)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre ev post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    {j : InputId} {arg : MultiProcess.AbiModuleArg} {bs : List UInt8} {h : Model.Digest} {p : Model.Provenance}
    (hev : ev = ⟨.importModuleArtifact j arg bs h, .Ok p⟩) :
    DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
  classical
  subst hev
  obtain ⟨s, rawMod, hbs, s', rp, used, rs', live, hat, replies, postDraws, run, hp, hpost⟩ :=
    import_step_run hstep
  obtain ⟨htf, hinact, _⟩ := import_ok_guards replies run
  have hnotFailed : (kPre j).failed = false := by
    have hl := hsim.liveInv j s live
    cases hf : (kPre j).failed with
    | false => rfl
    | true =>
      simp only [hf, ↓reduceIte] at hl
      rw [hl.failed.1] at htf
      cases htf
  have hrep : RepM s (kPre j) (gPre j) (ctrPre j) := by
    have hl := hsim.liveInv j s live
    simpa only [hnotFailed, Bool.false_eq_true, ↓reduceIte] using hl
  have hviewNone : (kPre j).view = none := hrep.views.viewMatch.1.mp hinact
  obtain ⟨M, hmod⟩ := denotesModuleArg_of_atABI hrep hat
  obtain ⟨src, trJ, iidJ, cpJ, argJ, provJ, hsrc, hFsrc, hevSrc⟩ :=
    W.importMatch k i tr j arg bs h p hFk hevAt
  have hlt : W.lt src ⟨k, i⟩ := W.acyclic ⟨k, i⟩ src (Or.inl hsrc)
  have hevSrc' : trJ[src.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ,
      .Ok (MultiProcess.bytesOfU8List (MultiProcess.abiBytes bs hbs).val, MultiProcess.digestOfArray (MultiProcess.abiDigest h))⟩ : MultiProcess.Event) := by
    simpa only [bytesOfU8List_abiBytes, digestOfArray_abiDigest] using hevSrc
  obtain ⟨φ, MW, σ, k', g', hk', hdecls, hinv', hquot', hcert', hgrow, hmarks', hrep'⟩ :=
    dag_step_import hnc hreg hlt hFsrc hevSrc'
      hrep (hsim.allModelInv j).1 (hsim.allModelInv j).2.1 (hsim.allModelInv j).2.2
      hmod (hsim.tokens.ctrDrawn j) replies run
  have hk'Failed : k'.failed = false := by
    rw [hk']; exact hnotFailed
  have hk'Inactive : k'.view = none := by
    rw [hk']; exact hviewNone
  have hmodOuterK' : ModOuterBoundsArtifacts k' := by
    intro m hm hkind
    have hms := hinv'.modMarksNeedView hk'Inactive m hm
    rw [hms] at hkind
    cases hkind
  have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := by
    intro q hq
    rw [← postDraws]
    exact simpleReplies_draws_sub replies q hq
  let ren' : Model.EventPos → Model.Renaming := fun site => if site = ⟨k, i⟩ then φ else ren site
  have hrenLt : ∀ t, W.lt t ⟨k, i⟩ → ren' t = ren t := by
    intro t ht
    have hne : t ≠ ⟨k, i⟩ := fun heq => Nat.lt_irrefl _ (heq ▸ ht)
    simp only [ren', hne, ↓reduceIte]
  have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
    intro j0 ⟨ev', hev', h⟩
    rw [hevAt] at hev'; cases Option.some.inj hev'
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
  have hcpImp : ∀ x, MultiProcess.cpStep x ⟨.importModuleArtifact j arg bs h, .Ok p⟩ (cpStackPre x) = cpStackPre x := by
    intro x; unfold MultiProcess.cpStep; split <;> rfl
  have hmeanLe : meaningOfInput s ≤ meaningOfInput s' := meaningOfInput_le_of_arenasExtend hgrow
  have hmsOther : ∀ x, x ≠ j → ms k (i + 1) x = ms k i x := by
    intro x hne
    rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]
    cases hx : pre.inputs x with
    | none => rfl
    | some inpX => exact (hmsPre.1 x inpX hx).symm
  have hmsJ : ms k (i + 1) j = meaningOfInput s' := by
    rw [hmsPost, hpost]
    simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, ↓reduceIte]
  have haccOther : ∀ x, x ≠ j → MultiProcess.settledDeclsState F W ms ren' k (i + 1) x =
      MultiProcess.settledDeclsState F W ms ren k i x := by
    intro x hne
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
      ne_eq, Option.some.injEq, hne.symm, not_false_eq_true, ↓reduceIte]
    exact acceptedDagState_congr_lt ⟨k, i⟩ x hrenLt
  have haccJ : MultiProcess.settledDeclsState F W ms ren' k (i + 1) j =
      let st := MultiProcess.settledDeclsState F W ms ren k i j
      let srcSt := MultiProcess.settledDeclsState F W ms ren src.run src.step iidJ
      { st.settle with decls := st.settle.decls ++ (MultiProcess.moduleDecls srcSt cpJ).map fun d => (d.rename φ, true) } := by
    conv_lhs => rw [MultiProcess.settledDeclsState]
    simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, MultiProcess.Call.targetInput,
      ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · rename_i t ht
      rw [hsrc] at ht; cases Option.some.inj ht
      split
      · rename_i iidW cpW argW provW bytesW hashW hget
        rw [hFsrc, Option.bind_some, hevSrc] at hget
        cases hget
        rw [acceptedDagState_congr_lt ⟨k, i⟩ j hrenLt,
          acceptedDagState_congr_lt src iidJ fun u hu => hrenLt u (Nat.lt_trans hu hlt)]
        simp only [ren', ↓reduceIte]
      · rename_i hne
        have hget : (F[src.run]?).bind (·[src.step]?) =
            some ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bs, h)⟩ := by
          rw [hFsrc, Option.bind_some, hevSrc]
        exact absurd hget (hne iidJ cpJ argJ provJ (bs, h))
    · rename_i hnone
      rw [hsrc] at hnone; cases hnone
  refine ⟨φ, Function.update kPre j k', Function.update gPre j g', cpStackPre, ctrPre, fmPre, fmsPre,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hpost
    refine
      { freshInputs := fun x hx => by
          have hfx := hsim.freshInputs x hx
          have hne : x ≠ j := by intro heq; subst heq; rw [hfx.1] at live; cases live
          refine ⟨?_, ?_, ?_, hfx.2.2.2.1, hfx.2.2.2.2⟩
          · simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
          · simpa only [Function.update_of_ne hne] using hfx.2.1
          · simpa only [Function.update_of_ne hne] using hfx.2.2.1
        liveInv := fun x inpX hx => by
          simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
          by_cases hxj : x = j
          · subst hxj
            simp only [↓reduceIte, Option.some.injEq] at hx
            subst hx
            simp only [Function.update_self, hk'Failed, Bool.false_eq_true, ↓reduceIte]
            exact hrep'
          · simp only [hxj, ↓reduceIte] at hx
            simpa only [Function.update_of_ne hxj] using hsim.liveInv x inpX hx
        allModelInv := fun x => by
          by_cases hxj : x = j
          · subst hxj; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
          · simpa only [Function.update_of_ne hxj] using hsim.allModelInv x
        modOuterBound := fun x => by
          by_cases hxj : x = j
          · subst hxj; simpa only [Function.update_self] using hmodOuterK'
          · simpa only [Function.update_of_ne hxj] using hsim.modOuterBound x
        frozenCert := hsim.frozenCert
        tokens := by
          have ht := hsim.tokens
          have hmarksMap : ∀ (pos : Nat), (g'.marks)[pos]? = ((gPre j).marks[pos]?).map EnterViewProof.clearMarkDeps := by
            intro pos; rw [hmarks', List.getElem?_map]
          have hpreInp : ∀ x inpX, (pre.updateInput j s').inputs x = some inpX →
              (x = j ∧ inpX = s') ∨ (x ≠ j ∧ pre.inputs x = some inpX) := by
            intro x inpX hx
            simp only [Layered.Host.SimpleStateM6.updateInput, MultiProcess.setFn] at hx
            by_cases hxj : x = j
            · subst hxj; simp only [↓reduceIte] at hx; exact Or.inl ⟨rfl, (Option.some.inj hx).symm⟩
            · simp only [hxj, ↓reduceIte] at hx; exact Or.inr ⟨hxj, hx⟩
          exact
            { tokenOwnerInj := ht.tokenOwnerInj
              modOwnerInj := ht.modOwnerInj
              modDistinct := ht.modDistinct
              disjointOwners := ht.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := ht.heldDrawn o ho
                exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self, hmarks'] at hm
                  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
                  obtain ⟨x', hx'⟩ := ht.markDrawn x s m0 live hm0
                  exact ⟨x', hdrawsSub _ hx'⟩
                · rw [Function.update_of_ne hne] at hm
                  obtain ⟨x', hx'⟩ := ht.markDrawn x inpX m hx' hm
                  exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x =>
                (ht.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := ht.tokensLt
              modTokensLt := ht.modTokensLt
              inputMarks := fun x inpX hx => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self]
                  obtain ⟨hlen, hses, hmodM⟩ := ht.inputMarks x s live
                  refine ⟨by rw [hmarks', List.length_map]; exact hlen, ?_, ?_⟩
                  · intro pos tid m hcpP hmP
                    rw [hmarksMap] at hmP
                    cases h0 : (gPre x).marks[pos]? with
                    | none => simp [h0] at hmP
                    | some m0 =>
                      simp only [h0, Option.map_some, Option.some.injEq] at hmP
                      subst hmP
                      exact hses pos tid m0 hcpP h0
                  · intro pos cp mIn mOut hIn hOut hmIn hmOut
                    rw [hmarksMap] at hmIn hmOut
                    cases h0 : (gPre x).marks[pos]? with
                    | none => simp [h0] at hmIn
                    | some m0 =>
                      cases h1 : (gPre x).marks[pos + 1]? with
                      | none => simp [h1] at hmOut
                      | some m1 =>
                        simp only [h0, h1, Option.map_some, Option.some.injEq] at hmIn hmOut
                        subst hmIn; subst hmOut
                        exact hmodM pos cp m0 m1 hIn hOut h0 h1
                · rw [Function.update_of_ne hne]
                  exact ht.inputMarks x inpX hx'
              openMarkSessionDisjoint := fun x inpX pos m tid cp hx hm hne htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self, hmarksMap] at hm
                  cases h0 : (gPre x).marks[pos]? with
                  | none => simp [h0] at hm
                  | some m0 =>
                    simp only [h0, Option.map_some, Option.some.injEq] at hm
                    subst hm
                    exact ht.openMarkSessionDisjoint x s pos m0 tid cp live h0 hne htok
                · rw [Function.update_of_ne hneX] at hm
                  exact ht.openMarkSessionDisjoint x inpX pos m tid cp hx' hm hne htok
              openMarkModDisjoint := fun x inpX pos m mId mcp hx hm htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self, hmarksMap] at hm
                  cases h0 : (gPre x).marks[pos]? with
                  | none => simp [h0] at hm
                  | some m0 =>
                    simp only [h0, Option.map_some, Option.some.injEq] at hm
                    subst hm
                    exact ht.openMarkModDisjoint x s pos m0 mId mcp live h0 htok
                · rw [Function.update_of_ne hneX] at hm
                  exact ht.openMarkModDisjoint x inpX pos m mId mcp hx' hm htok } }
  · intro x; exact (hcpImp x).symm
  · intro x
    by_cases hxj : x = j
    · subst x
      rw [Function.update_self, haccJ]
      have hnewChecked : ∀ e ∈ ((kAt src.run src.step iidJ).flushed.entries.filter
          (·.owner == some MW.index)).map (Model.MEntry.renameForImport φ M.index), e.checked = true := by
        intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
      have hdecls' := acceptedSyncM6_of_import (hsync j) hk' hnewChecked hdecls
      simpa only [List.map_map, Function.comp_def] using hdecls'
    · rw [Function.update_of_ne hxj, haccOther x hxj]
      exact hsync x
  · intro x
    unfold ModelEventSimM6
    by_cases hxj : x = j
    · subst x
      simp only [MultiProcess.Event.input?, MultiProcess.Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
        Function.update_self, hnotFailed, hk', Model.KM.flushed, Model.KM.toK, List.map_append]
      exact ⟨trivial, trivial, _, rfl⟩
    · have hne' : ¬ (MultiProcess.Event.input? ⟨.importModuleArtifact j arg bs h, .Ok p⟩ = some x) := by
        simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Ne.symm hxj]
      simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxj]
  · refine
      { built := fun _ _ h => by cases h
        inspected := fun _ _ h => by cases h
        named := fun _ _ _ h => by cases h
        kept := fun x _ => by
          by_cases hxj : x = j
          · subst x
            rw [hmsJ, hmsPre.1 j s live]
            exact hmeanLe
          · rw [hmsOther x hxj]; exact HandleInterp.le_refl _
        otherInput := fun x hx => by
          have hne : x ≠ j := fun heq => hx (by simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput, heq])
          exact hmsOther x hne
        restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
        declared := fun _ _ h => by cases h
        thawInherits := fun _ _ _ _ _ h => by cases h
        loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
  · intro x pos m hm
    by_cases hxj : x = j
    · subst x
      rw [Function.update_self, hmarks', List.getElem?_map] at hm
      cases h0 : (gPre j).marks[pos]? with
      | none => simp [h0] at hm
      | some m0 =>
        simp only [h0, Option.map_some, Option.some.injEq] at hm
        subst hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks j pos m0 h0
        exact ⟨j0, Nat.lt_succ_of_lt hj0, by rw [clearMarkDeps_meaning]; exact hmj0, hcpj0⟩
    · rw [Function.update_of_ne hxj] at hm
      obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
      exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
  · intro fid fr hfr
    rw [hpost] at hfr
    obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr hfr
    have hltF : W.lt ⟨k, jF⟩ ⟨k, i⟩ := W.runMono k jF i hjF
    refine ⟨jF, Nat.lt_succ_of_lt hjF, iidF, hevF, hfmsF, ?_⟩
    rw [acceptedDagState_congr_lt ⟨k, jF⟩ iidF fun u hu => hrenLt u (Nat.lt_trans hu hltF)]
    exact hsyncF
  · intro x _
    by_cases hxj : x = j
    · subst x
      rw [Function.update_self, haccJ]
      have hallTrue : ∀ p ∈ (MultiProcess.settledDeclsState F W ms ren k i j).settle.decls ++
          (MultiProcess.moduleDecls (MultiProcess.settledDeclsState F W ms ren src.run src.step iidJ) cpJ).map fun d => (d.rename φ, true),
          p.2 = true := by
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
      have hscPreLe : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤
          (MultiProcess.settledDeclsState F W ms ren k i j).decls.length :=
        List.Sublist.length_le (List.takeWhile_sublist _)
      have hscPost : settledCount ((MultiProcess.settledDeclsState F W ms ren k i j).settle.decls ++
          (MultiProcess.moduleDecls (MultiProcess.settledDeclsState F W ms ren src.run src.step iidJ) cpJ).map fun d => (d.rename φ, true)) =
          ((MultiProcess.settledDeclsState F W ms ren k i j).settle.decls ++
            (MultiProcess.moduleDecls (MultiProcess.settledDeclsState F W ms ren src.run src.step iidJ) cpJ).map fun d => (d.rename φ, true)).length :=
        Leap.Statement.settledCount_of_all hallTrue
      refine ⟨?_, ?_⟩
      · rw [hscPost, List.length_append]
        simp only [MultiProcess.SettledState.settle, List.length_map]
        exact hscPreLe.trans (Nat.le_add_right _ _)
      · have hleCP := (hsync j).settledLeChecked
        have hleK : settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls ≤ (kPre j).entries.length := by
          have := hleCP.trans (Leap.Statement.checkedPrefix_length_le _)
          simpa only [Model.KM.toK, List.length_map] using this
        have htakeFl : (kPre j).flushed.toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) =
            (kPre j).toK.entries.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i j).decls) := by
          rw [Model.KM.toK_flushed]
          exact Leap.Statement.flushed_take_of_le hleCP
        have happ : k'.toK.entries = (kPre j).flushed.toK.entries ++
            (((kAt src.run src.step iidJ).flushed.entries.filter (·.owner == some MW.index)).map
              (Model.MEntry.renameForImport φ M.index)).map (·.toEntry) := by
          rw [hk']; simp [Model.KM.toK, Model.KM.flushed]
        rw [happ, List.take_append_of_le_length (by simpa only [Model.KM.toK, Model.KM.flushed, List.length_map] using hleK),
          htakeFl]
    · rw [Function.update_of_ne hxj, haccOther x hxj]
      exact ⟨le_rfl, rfl⟩
  · intro _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

/-- Simple-host single-step leaf for an `Ok` `loadBootstrapMapped{,Root}` event (wrapping
`dag_step_loadBootstrap` and `W.snapshotMatch` on `SimpleStepM6 pureM6Program`). -/
theorem dag_step_loadBootstrap_simple {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : MultiProcess.Transcript} {ev : MultiProcess.Event}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (laws : StdLibraryLaws)
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ev)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre ev post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    {bs : List UInt8} {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {th : NonZeroUsize} {j : InputId}
    (hev : ev = ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩ ∨
      ev = ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩) :
    DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
  classical
  have hmain (isRoot : Bool)
      (hevEq : ev = if isRoot then ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩
                    else ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩) :
      DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
    have hevOr : ev = ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩ ∨
        ev = ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩ := by
      cases isRoot <;> simp [hevEq]
    have hIsLoad : ev.IsOkLoad := by
      cases isRoot <;> simp [hevEq, MultiProcess.Event.IsOkLoad]
    have hstepCore : ∃ (backing : MultiProcess.Backing) (hback : BackingBytes backing bs)
        (hsecsL : secs.length ≤ Usize.max) (used : Cursor pureSignature) (s' : parse.Input),
        j = pre.nextInputId ∧
        post = pre.allocInput s' ∧
        Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures none) used ∧
        (∀ q, q ∈ draws → q ∈ draws') ∧
        ((if isRoot then Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root
          else Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped)
          backing (MultiProcess.abiSections secs hsecsL) (MultiProcess.abiDigest tc) th).eval
          ((if isRoot then Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root
            else Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped)
          backing (MultiProcess.abiSections secs hsecsL) (MultiProcess.abiDigest tc) th).entry used = .ok (.Ok s', []) := by
      subst hevEq
      cases isRoot with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases hstep with
        | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
        | intro args used rawRet staged published _ run replies _ leave =>
          simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at leave
          cases rawRet with
          | Err _ => cases leave
          | Ok s' =>
            by_cases hjEq : j = pre.nextInputId
            · simp only [hjEq, ↓reduceIte, Option.some.injEq] at leave
              exact ⟨args.1.val, args.1.property, args.2.down, used, s', hjEq,
                leave.symm, Leap.Host.PureRun.SimpleReplies.allLegal replies,
                simpleReplies_draws_sub replies, run⟩
            · simp [hjEq] at leave
      | true =>
        simp only [↓reduceIte] at hstep ⊢
        cases hstep with
        | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
        | intro args used rawRet staged published _ run replies _ leave =>
          simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at leave
          cases rawRet with
          | Err _ => cases leave
          | Ok s' =>
            by_cases hjEq : j = pre.nextInputId
            · simp only [hjEq, ↓reduceIte, Option.some.injEq] at leave
              exact ⟨args.1.val, args.1.property, args.2.down, used, s', hjEq,
                leave.symm, Leap.Host.PureRun.SimpleReplies.allLegal replies,
                simpleReplies_draws_sub replies, run⟩
            · simp [hjEq] at leave
    obtain ⟨backing, hback, hsecsL, used, s', hjEq, hpost, hlegal, hdrawsSub, hrun'⟩ := hstepCore
    subst hjEq
    obtain ⟨src, trJ, iidJ, pathJ, secsW, tcW, hsrc, hFsrc, hevSrc⟩ :=
      W.snapshotMatch k i tr ev bs secs tc th pre.nextInputId hFk hevAt hevOr
    have hlt : W.lt src ⟨k, i⟩ := W.acyclic ⟨k, i⟩ src (.inr hsrc)
    have hrel : MultiProcess.UsedSnapshotWrite W src.run src.step := ⟨⟨k, i⟩, tr, ev, hsrc, hFk, hevAt, hIsLoad⟩
    obtain ⟨_, _, g', hqW, hsyncW, hmean', hinv', hquot', hcert', hrep'⟩ :=
      dag_step_loadBootstrap laws isRoot hreg hlt hFsrc hevSrc hrel hback hsecsL hlegal hrun'
    let kNew := (kAt src.run src.step iidJ).loadBootstrap isRoot
    have hmodB' : ModOuterBoundsArtifacts kNew := by
      intro m hm; simp [kNew, Model.KM.loadBootstrap] at hm
    have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
      funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
    have ⟨hfreshInp, hfreshK, hfreshG, hfreshCp, _⟩ := hsim.freshInputs pre.nextInputId le_rfl
    have hevInp : MultiProcess.Event.input? ev = some pre.nextInputId := by
      cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hevEq; rw [hevEq]; rfl)
    have hcpEq : ∀ x, MultiProcess.cpStep x ev (cpStackPre x) = cpStackPre x := by
      intro x; unfold MultiProcess.cpStep
      by_cases hxn : x = pre.nextInputId
      · subst x; rw [hevInp, hfreshCp]
        cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hevEq; rw [hevEq]; simp)
      · have hne' : ¬ (MultiProcess.Event.input? ev = some x) := by
          rw [hevInp]; simp [Ne.symm hxn]
        simp [hne']
    have haccNew : MultiProcess.settledDeclsState F W ms ren k (i + 1) pre.nextInputId =
        (MultiProcess.settledDeclsState F W ms ren src.run src.step iidJ).inherit := by
      conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, hevInp, ne_eq, not_true_eq_false, ↓reduceIte]
      cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hevEq; rw [hevEq]; dsimp only; rw [hsrc]; dsimp only; rw [hFsrc, Option.bind_some, hevSrc])
    have haccOther : ∀ x, x ≠ pre.nextInputId → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
        MultiProcess.settledDeclsState F W ms ren k i x := by
      intro x hne
      conv_lhs => rw [MultiProcess.settledDeclsState]
      simp only [hFk, Option.bind_some, hevAt, hevInp, ne_eq, Option.some.injEq,
        hne.symm, not_false_eq_true, ↓reduceIte]
    have hmsNew : ms k (i + 1) pre.nextInputId = meaningOfInput s' := by
      rw [hmsPost, hpost]; simp [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn]
    have hmsOther : ∀ x, x ≠ pre.nextInputId → ms k (i + 1) x = ms k i x := by
      intro x hne; rw [hmsPost, hpost]
      simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, hne, ↓reduceIte]
      cases hx : pre.inputs x with
      | none => rfl
      | some inpX => exact (hmsPre.1 x inpX hx).symm
    have hbaseS' : (meaningOfInput s').name 0#u32 = some .anonymous ∧
        (meaningOfInput s').level 0#u32 = some .zero :=
      meaningOfInput_base_packed hrep'.packed
    have hdefLe : defaultMeaning ≤ meaningOfInput s' := by
      refine ⟨fun n nm hn => ?_, fun l u hl => ?_, fun e t he => ?_⟩
      · simp only [defaultMeaning] at hn
        split at hn
        · rename_i h0; subst h0; cases Option.some.inj hn; exact hbaseS'.1
        · cases hn
      · simp only [defaultMeaning] at hl
        split at hl
        · rename_i h0; subst h0; cases Option.some.inj hl; exact hbaseS'.2
        · cases hl
      · simp [defaultMeaning] at he
    have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
      intro j0 ⟨ev', hev', h⟩
      rw [hevAt] at hev'; cases Option.some.inj hev'
      cases isRoot <;> rw [hevEq] at h <;>
        (rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h)
    have hg'Marks : g'.marks = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hrep'.marks.model.lenEq]; simp [Model.KM.loadBootstrap])
    have hsyncNew : AcceptedSyncM6 kNew (MultiProcess.settledDeclsState F W ms ren src.run src.step iidJ).inherit :=
      acceptedSyncM6_of_loadBootstrap isRoot hqW hsyncW
    have hscPreNew : settledCount (MultiProcess.settledDeclsState F W ms ren k i pre.nextInputId).decls = 0 := by
      have hlen := congrArg List.length (hsync pre.nextInputId).declsEq
      rw [hfreshK] at hlen
      simp only [Model.KM.init, Model.KM.toK, List.length_map, List.length_nil] at hlen
      have hnil : (MultiProcess.settledDeclsState F W ms ren k i pre.nextInputId).decls = [] :=
        List.eq_nil_of_length_eq_zero hlen
      simp [hnil, settledCount]
    refine ⟨ren ⟨k, i⟩, Function.update kPre pre.nextInputId kNew,
      Function.update gPre pre.nextInputId g', cpStackPre, Function.update ctrPre pre.nextInputId 0,
      fmPre, fmsPre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hpost
      have hpreInp : ∀ x inpX, (pre.allocInput s').inputs x = some inpX →
          (x = pre.nextInputId ∧ inpX = s') ∨ (x ≠ pre.nextInputId ∧ pre.inputs x = some inpX) := by
        intro x inpX hx
        simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn] at hx
        by_cases hxn : x = pre.nextInputId
        · subst x; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
        · simp only [hxn, ↓reduceIte] at hx; exact .inr ⟨hxn, hx⟩
      refine
        { freshInputs := fun x hx => by
            simp only [Layered.Host.SimpleStateM6.allocInput] at hx
            have hne : x ≠ pre.nextInputId := Nat.ne_of_gt hx
            have hfx := hsim.freshInputs x (Nat.le_of_succ_le hx)
            refine ⟨?_, ?_, ?_, hfx.2.2.2.1, ?_⟩
            · simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
            · simpa only [Function.update_of_ne hne] using hfx.2.1
            · simpa only [Function.update_of_ne hne] using hfx.2.2.1
            · simpa only [Function.update_of_ne hne] using hfx.2.2.2.2
          liveInv := fun x inpX hx => by
            rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
            · simpa only [Function.update_self, kNew, Model.KM.loadBootstrap, hqW.1, Bool.false_eq_true, ↓reduceIte]
                using hrep'
            · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
          allModelInv := fun x => by
            by_cases hxn : x = pre.nextInputId
            · subst x; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
            · simpa only [Function.update_of_ne hxn] using hsim.allModelInv x
          modOuterBound := fun x => by
            by_cases hxn : x = pre.nextInputId
            · subst x; simpa only [Function.update_self] using hmodB'
            · simpa only [Function.update_of_ne hxn] using hsim.modOuterBound x
          frozenCert := hsim.frozenCert
          tokens :=
            { tokenOwnerInj := hsim.tokens.tokenOwnerInj
              modOwnerInj := hsim.tokens.modOwnerInj
              modDistinct := hsim.tokens.modDistinct
              disjointOwners := hsim.tokens.disjointOwners
              heldDrawn := fun o ho => by
                obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
              markDrawn := fun x inpX m hx hm => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self, hg'Marks] at hm; cases hm
                · rw [Function.update_of_ne hne] at hm
                  obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                  exact ⟨x', hdrawsSub _ hx'⟩
              ctrDrawn := fun x => by
                by_cases hxn : x = pre.nextInputId
                · subst x; rw [Function.update_self]; exact .inl rfl
                · rw [Function.update_of_ne hxn]
                  exact (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
              tokensLt := hsim.tokens.tokensLt
              modTokensLt := hsim.tokens.modTokensLt
              inputMarks := fun x inpX hx => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                · rw [Function.update_self, hg'Marks, hfreshCp]
                  exact ⟨rfl, (fun _ _ _ h _ => by cases h), (fun _ _ _ _ h _ _ _ => by cases h)⟩
                · rw [Function.update_of_ne hne]; exact hsim.tokens.inputMarks x inpX hx'
              openMarkSessionDisjoint := fun x inpX pos m tid c hx hm hne htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self, hg'Marks] at hm; simp at hm
                · rw [Function.update_of_ne hneX] at hm
                  exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c hx' hm hne htok
              openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
                rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                · rw [Function.update_self, hg'Marks] at hm; simp at hm
                · rw [Function.update_of_ne hneX] at hm
                  exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm htok } }
    · intro x; exact (hcpEq x).symm
    · intro x; rw [hrenEq]
      by_cases hxn : x = pre.nextInputId
      · subst x; rw [Function.update_self, haccNew]; exact hsyncNew
      · rw [Function.update_of_ne hxn, haccOther x hxn]; exact hsync x
    · intro x; unfold ModelEventSimM6
      by_cases hxn : x = pre.nextInputId
      · subst x; rw [hevInp]
        cases isRoot <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hevEq; rw [hevEq]; simp)
      · have hne' : ¬ (MultiProcess.Event.input? ev = some x) := by
          rw [hevInp]; simp [Ne.symm hxn]
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxn]
    · refine
        { built := fun _ _ h => by cases isRoot <;> rw [hevEq] at h <;> cases h
          inspected := fun _ _ h => by cases isRoot <;> rw [hevEq] at h <;> cases h
          named := fun _ _ _ h => by cases isRoot <;> rw [hevEq] at h <;> cases h
          kept := fun x _ => by
            by_cases hxn : x = pre.nextInputId
            · subst x; rw [hmsNew, hmsPre.2.1 pre.nextInputId le_rfl]; exact hdefLe
            · rw [hmsOther x hxn]; exact HandleInterp.le_refl _
          otherInput := fun x hx => by
            have hne : x ≠ pre.nextInputId := fun heq => hx (by rw [hevInp, heq])
            exact hmsOther x hne
          restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
          declared := fun _ _ h => by cases isRoot <;> rw [hevEq] at h <;> cases h
          thawInherits := fun _ _ _ _ _ h => by cases isRoot <;> rw [hevEq] at h <;> cases h
          loadInherits := fun bytes0 secsL0 secsW0 tcL0 tcW0 th0 iid' t0 trJ0 iidJ0 pathJ0 hev0 hsrc0 hFt0 hevT0 => by
            have hiid' : iid' = pre.nextInputId := by
              cases isRoot <;> rw [hevEq] at hev0 <;> (rcases hev0 with h | h <;> cases h; rfl)
            subst hiid'
            have ht0 : t0 = src := Option.some.inj (hsrc0.symm.trans hsrc)
            subst ht0
            have htr0 : trJ0 = trJ := Option.some.inj (hFt0.symm.trans hFsrc)
            subst htr0
            have heq := Option.some.inj (hevT0.symm.trans hevSrc)
            cases heq
            rw [hmsNew, hmean'] }
    · intro x pos m hm
      by_cases hxn : x = pre.nextInputId
      · subst x; rw [Function.update_self, hg'Marks] at hm; simp at hm
      · rw [Function.update_of_ne hxn] at hm
        obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
        exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
    · intro fid0 fr0 hfr0
      rw [hrenEq]
      obtain ⟨j0, hj0, iid0, hev0, hfms0, hsync0⟩ :=
        hfrozens fid0 fr0 (by simpa only [hpost, Layered.Host.SimpleStateM6.allocInput] using hfr0)
      exact ⟨j0, Nat.lt_succ_of_lt hj0, iid0, hev0, hfms0, hsync0⟩
    · intro x _; rw [hrenEq]
      by_cases hxn : x = pre.nextInputId
      · subst x; rw [hscPreNew]; exact ⟨Nat.zero_le _, rfl⟩
      · rw [Function.update_of_ne hxn, haccOther x hxn]; exact ⟨le_rfl, rfl⟩
    · intro _ _ _ _ _ _ h; cases isRoot <;> rw [hevEq] at h <;> cases h
    · intro _ _ _ _ _ h; cases isRoot <;> rw [hevEq] at h <;> cases h
  rcases hev with h | h
  · exact hmain false h
  · exact hmain true h

/-- Simple-host single-step leaf for a `thaw` event (wrapping `thaw_body_to_src`, `dag_step_thaw`,
and `FrozensMatchTranscriptM6` on `SimpleStepM6 pureM6Program`). -/
theorem dag_step_thaw_simple {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {ev : MultiProcess.Event}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ev)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre ev post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    {fid : MultiProcess.FrozenId} {th : NonZeroUsize} {j : InputId}
    (hev : ev = ⟨.thaw fid th, j⟩)
    (huniqF : ∀ j₁ j₂ iidF₁ iidF₂, j₁ < i → j₂ < i →
      tr[j₁]? = some (⟨.freeze iidF₁, .Ok fid⟩ : MultiProcess.Event) →
      tr[j₂]? = some (⟨.freeze iidF₂, .Ok fid⟩ : MultiProcess.Event) → j₁ = j₂ ∧ iidF₁ = iidF₂) :
    DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
  classical
  subst hev
  cases hstep with
  | writeBootstrapUnrelied _ _ _ _ hcall _ _ _ _ _ => cases hcall
  | intro args used s' staged published hfrLive run replies _ leave =>
    simp only [Layered.Host.simpleLeaveStateM6] at leave
    split at leave
    · rename_i hjEq; subst hjEq
      have hpost : post = pre.allocInput s' := (Option.some.inj leave).symm
      let fr : alloc.sync.Arc snapshot.thaw.Frozen := args.down
      have hrun' : (Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw' fr th).eval
          (Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw' fr th).entry used = .ok (s', []) := run
      obtain ⟨jF, hjF, iidF, hevF, hfmsF, hsyncF⟩ := hfrozens fid fr hfrLive
      obtain ⟨_, hcertF⟩ := hsim.frozenCert fid fr hfrLive
      obtain ⟨sF, gF, ctrF, hrepF, hmeanF, hfrF⟩ := hcertF.witness
      obtain ⟨frOut, hfrOut, hcall⟩ := thaw_body_to_src hfrF (Leap.Host.PureRun.SimpleReplies.allLegal replies) hrun'
      let hcertOut : CertFrozen (MultiProcess.emittedSections F) (fmPre fid) (fmsPre fid) frOut :=
        { hcertF with witness := ⟨sF, gF, ctrF, hrepF, hmeanF, hfrOut⟩ }
      obtain ⟨g', hqF, hmean', hinv', hquot', hcert', hrep'⟩ :=
        dag_step_thaw hcertOut hcall
      have hmodB' : ModOuterBoundsArtifacts (fmPre fid).thaw := by
        intro m hm; simp [Model.KM.thaw, hqF.2.2.1] at hm
      have hdrawsSub : ∀ q, q ∈ draws → q ∈ draws' := simpleReplies_draws_sub replies
      have hrenEq : (fun site => if site = ⟨k, i⟩ then ren ⟨k, i⟩ else ren site) = ren := by
        funext site; by_cases h : site = ⟨k, i⟩ <;> simp [h]
      have hfs : MultiProcess.freezeSite tr i fid = some (jF, iidF) :=
        freezeSite_eq_some_of_uniq hjF hevF huniqF
      have ⟨hfreshInp, hfreshK, hfreshG, hfreshCp, _⟩ := hsim.freshInputs pre.nextInputId le_rfl
      have hcpEq : ∀ x, MultiProcess.cpStep x ⟨.thaw fid th, pre.nextInputId⟩ (cpStackPre x) = cpStackPre x := by
        intro x; unfold MultiProcess.cpStep
        by_cases hxn : x = pre.nextInputId
        · subst x; simp [MultiProcess.Event.input?, hfreshCp]
        · have hne' : ¬ (MultiProcess.Event.input? ⟨.thaw fid th, pre.nextInputId⟩ = some x) := by
            simp [MultiProcess.Event.input?, Ne.symm hxn]
          simp [hne']
      have haccNew : MultiProcess.settledDeclsState F W ms ren k (i + 1) pre.nextInputId =
          (MultiProcess.settledDeclsState F W ms ren k jF iidF).inherit := by
        conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, ne_eq, not_true_eq_false, ↓reduceIte]
        split
        · rename_i j0 iid0 hbind
          rw [hFk, Option.bind_some, hfs] at hbind
          cases Option.some.inj hbind
          rfl
        · rename_i hnone
          rw [hFk, Option.bind_some, hfs] at hnone; cases hnone
      have haccOther : ∀ x, x ≠ pre.nextInputId → MultiProcess.settledDeclsState F W ms ren k (i + 1) x =
          MultiProcess.settledDeclsState F W ms ren k i x := by
        intro x hne
        conv_lhs => rw [MultiProcess.settledDeclsState]
        simp only [hFk, Option.bind_some, hevAt, MultiProcess.Event.input?, ne_eq, Option.some.injEq,
          hne.symm, not_false_eq_true, ↓reduceIte]
      have hmsNew : ms k (i + 1) pre.nextInputId = meaningOfInput s' := by
        rw [hmsPost, hpost]; simp [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn]
      have hmsOther : ∀ x, x ≠ pre.nextInputId → ms k (i + 1) x = ms k i x := by
        intro x hne; rw [hmsPost, hpost]
        simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, hne, ↓reduceIte]
        cases hx : pre.inputs x with
        | none => rfl
        | some inpX => exact (hmsPre.1 x inpX hx).symm
      have hbaseS' : (meaningOfInput s').name 0#u32 = some .anonymous ∧
          (meaningOfInput s').level 0#u32 = some .zero :=
        meaningOfInput_base_packed hrep'.packed
      have hdefLe : defaultMeaning ≤ meaningOfInput s' := by
        refine ⟨fun n nm hn => ?_, fun l u hl => ?_, fun e t he => ?_⟩
        · simp only [defaultMeaning] at hn
          split at hn
          · rename_i h0; subst h0; cases Option.some.inj hn; exact hbaseS'.1
          · cases hn
        · simp only [defaultMeaning] at hl
          split at hl
          · rename_i h0; subst h0; cases Option.some.inj hl; exact hbaseS'.2
          · cases hl
        · simp [defaultMeaning] at he
      have hnoRollTo : ∀ j0, ¬ MultiProcess.RollsBackTo tr i j0 := by
        intro j0 ⟨ev', hev', h⟩
        rw [hevAt] at hev'; cases Option.some.inj hev'
        rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h | ⟨_, _, _, h, _⟩, _⟩ <;> cases h
      have hg'Marks : g'.marks = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hrep'.marks.model.lenEq]; simp [Model.KM.thaw, hqF.2.2.1])
      have hsyncNew : AcceptedSyncM6 (fmPre fid).thaw (MultiProcess.settledDeclsState F W ms ren k jF iidF).inherit :=
        acceptedSyncM6_of_thaw hqF hsyncF
      have hscPreNew : settledCount (MultiProcess.settledDeclsState F W ms ren k i pre.nextInputId).decls = 0 := by
        have hlen := congrArg List.length (hsync pre.nextInputId).declsEq
        rw [hfreshK] at hlen
        simp only [Model.KM.init, Model.KM.toK, List.length_map, List.length_nil] at hlen
        have hnil : (MultiProcess.settledDeclsState F W ms ren k i pre.nextInputId).decls = [] :=
          List.eq_nil_of_length_eq_zero hlen
        simp [hnil, settledCount]
      refine ⟨ren ⟨k, i⟩, Function.update kPre pre.nextInputId (fmPre fid).thaw,
        Function.update gPre pre.nextInputId g', cpStackPre, Function.update ctrPre pre.nextInputId 0,
        fmPre, fmsPre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · subst hpost
        have hpreInp : ∀ x inpX, (pre.allocInput s').inputs x = some inpX →
            (x = pre.nextInputId ∧ inpX = s') ∨ (x ≠ pre.nextInputId ∧ pre.inputs x = some inpX) := by
          intro x inpX hx
          simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn] at hx
          by_cases hxn : x = pre.nextInputId
          · subst x; simp only [↓reduceIte] at hx; exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
          · simp only [hxn, ↓reduceIte] at hx; exact .inr ⟨hxn, hx⟩
        refine
          { freshInputs := fun x hx => by
              simp only [Layered.Host.SimpleStateM6.allocInput] at hx
              have hne : x ≠ pre.nextInputId := Nat.ne_of_gt hx
              have hfx := hsim.freshInputs x (Nat.le_of_succ_le hx)
              refine ⟨?_, ?_, ?_, hfx.2.2.2.1, ?_⟩
              · simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn, hne, ↓reduceIte]; exact hfx.1
              · simpa only [Function.update_of_ne hne] using hfx.2.1
              · simpa only [Function.update_of_ne hne] using hfx.2.2.1
              · simpa only [Function.update_of_ne hne] using hfx.2.2.2.2
            liveInv := fun x inpX hx => by
              rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
              · simpa only [Function.update_self, Model.KM.thaw, hqF.1, Bool.false_eq_true, ↓reduceIte] using hrep'
              · simpa only [Function.update_of_ne hne] using hsim.liveInv x inpX hx'
            allModelInv := fun x => by
              by_cases hxn : x = pre.nextInputId
              · subst x; simpa only [Function.update_self] using ⟨hinv', hquot', hcert'⟩
              · simpa only [Function.update_of_ne hxn] using hsim.allModelInv x
            modOuterBound := fun x => by
              by_cases hxn : x = pre.nextInputId
              · subst x; simpa only [Function.update_self] using hmodB'
              · simpa only [Function.update_of_ne hxn] using hsim.modOuterBound x
            frozenCert := hsim.frozenCert
            tokens :=
              { tokenOwnerInj := hsim.tokens.tokenOwnerInj
                modOwnerInj := hsim.tokens.modOwnerInj
                modDistinct := hsim.tokens.modDistinct
                disjointOwners := hsim.tokens.disjointOwners
                heldDrawn := fun o ho => by
                  obtain ⟨x, hx⟩ := hsim.tokens.heldDrawn o ho; exact ⟨x, hdrawsSub _ hx⟩
                markDrawn := fun x inpX m hx hm => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                  · rw [Function.update_self, hg'Marks] at hm; cases hm
                  · rw [Function.update_of_ne hne] at hm
                    obtain ⟨x', hx'⟩ := hsim.tokens.markDrawn x inpX m hx' hm
                    exact ⟨x', hdrawsSub _ hx'⟩
                ctrDrawn := fun x => by
                  by_cases hxn : x = pre.nextInputId
                  · subst x; rw [Function.update_self]; exact .inl rfl
                  · rw [Function.update_of_ne hxn]
                    exact (hsim.tokens.ctrDrawn x).imp id fun ⟨v, hv, hle⟩ => ⟨v, hdrawsSub _ hv, hle⟩
                tokensLt := hsim.tokens.tokensLt
                modTokensLt := hsim.tokens.modTokensLt
                inputMarks := fun x inpX hx => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hne, hx'⟩
                  · rw [Function.update_self, hg'Marks, hfreshCp]
                    exact ⟨rfl, (fun _ _ _ h _ => by cases h), (fun _ _ _ _ h _ _ _ => by cases h)⟩
                  · rw [Function.update_of_ne hne]; exact hsim.tokens.inputMarks x inpX hx'
                openMarkSessionDisjoint := fun x inpX pos m tid c hx hm hne htok => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                  · rw [Function.update_self, hg'Marks] at hm; simp at hm
                  · rw [Function.update_of_ne hneX] at hm
                    exact hsim.tokens.openMarkSessionDisjoint x inpX pos m tid c hx' hm hne htok
                openMarkModDisjoint := fun x inpX pos m mId mc hx hm htok => by
                  rcases hpreInp x inpX hx with ⟨rfl, rfl⟩ | ⟨hneX, hx'⟩
                  · rw [Function.update_self, hg'Marks] at hm; simp at hm
                  · rw [Function.update_of_ne hneX] at hm
                    exact hsim.tokens.openMarkModDisjoint x inpX pos m mId mc hx' hm htok } }
      · intro x; exact (hcpEq x).symm
      · intro x; rw [hrenEq]
        by_cases hxn : x = pre.nextInputId
        · subst x; rw [Function.update_self, haccNew]; exact hsyncNew
        · rw [Function.update_of_ne hxn, haccOther x hxn]; exact hsync x
      · intro x; unfold ModelEventSimM6
        by_cases hxn : x = pre.nextInputId
        · subst x; simp [MultiProcess.Event.input?]
        · have hne' : ¬ (MultiProcess.Event.input? ⟨.thaw fid th, pre.nextInputId⟩ = some x) := by
            simp [MultiProcess.Event.input?, Ne.symm hxn]
          simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte, Function.update_of_ne hxn]
      · refine
          { built := fun _ _ h => by cases h
            inspected := fun _ _ h => by cases h
            named := fun _ _ _ h => by cases h
            kept := fun x _ => by
              by_cases hxn : x = pre.nextInputId
              · subst x; rw [hmsNew, hmsPre.2.1 pre.nextInputId le_rfl]; exact hdefLe
              · rw [hmsOther x hxn]; exact HandleInterp.le_refl _
            otherInput := fun x hx => by
              have hne : x ≠ pre.nextInputId := fun heq => hx (by simp [MultiProcess.Event.input?, heq])
              exact hmsOther x hne
            restored := fun j0 _ _ h => (hnoRollTo j0 h).elim
            declared := fun _ _ h => by cases h
            thawInherits := fun j0 fid0 th0 iidF0 iid' hev0 hj0 htr0 => by
              cases hev0
              obtain ⟨rfl, rfl⟩ := huniqF j0 jF iidF0 iidF hj0 hjF htr0 hevF
              rw [hmsNew, hmean', hfmsF]
            loadInherits := fun _ _ _ _ _ _ _ _ _ _ _ h => by rcases h with h | h <;> cases h }
      · intro x pos m hm
        by_cases hxn : x = pre.nextInputId
        · subst x; rw [Function.update_self, hg'Marks] at hm; simp at hm
        · rw [Function.update_of_ne hxn] at hm
          obtain ⟨j0, hj0, hmj0, hcpj0⟩ := hmarks x pos m hm
          exact ⟨j0, Nat.lt_succ_of_lt hj0, hmj0, hcpj0⟩
      · intro fid0 fr0 hfr0
        rw [hrenEq]
        obtain ⟨j0, hj0, iid0, hev0, hfms0, hsync0⟩ :=
          hfrozens fid0 fr0 (by simpa only [hpost, Layered.Host.SimpleStateM6.allocInput] using hfr0)
        exact ⟨j0, Nat.lt_succ_of_lt hj0, iid0, hev0, hfms0, hsync0⟩
      · intro x _; rw [hrenEq]
        by_cases hxn : x = pre.nextInputId
        · subst x; rw [hscPreNew]; exact ⟨Nat.zero_le _, rfl⟩
        · rw [Function.update_of_ne hxn, haccOther x hxn]; exact ⟨le_rfl, rfl⟩
      · intro _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
    · cases leave

/-- Exhaustive single-step simple-host M6 dispatcher: splits any step `⟨k, i⟩` into the four
simple-host leaves (`dag_step_{import,loadBootstrap,thaw,local}_simple`). -/
theorem dag_step_simple {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM}
    {k i : Nat} {tr : MultiProcess.Transcript} {ev : MultiProcess.Event}
    {pre post : Layered.Host.SimpleStateM6} {draws draws' : Draws}
    (laws : StdLibraryLaws)
    (hFk : F[k]? = some tr) (hevAt : tr[i]? = some ev)
    (hstep : Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k i) draws pre ev post draws')
    {kPre : InputId → Model.KM} {gPre : InputId → RepGhost}
    {cpStackPre : InputId → List MultiProcess.OpenCheckpoint} {ctrPre : InputId → Nat}
    {fmPre : MultiProcess.FrozenId → Model.FrozenK} {fmsPre : MultiProcess.FrozenId → HandleInterp}
    (hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F))
    (hsim : HostSimM6 (MultiProcess.emittedSections F) pre draws kPre gPre cpStackPre ctrPre fmPre fmsPre)
    (hmsPre : MeaningMatchesStateM6 pre (ms k i))
    (hmsPost : ms k (i + 1) = fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => ms k i iid)
    (hsync : ∀ iid, AcceptedSyncM6 (kPre iid) (MultiProcess.settledDeclsState F W ms ren k i iid))
    (hcp : ∀ iid, cpStackPre iid = MultiProcess.cpStackAt tr i iid)
    (hmarks : MarksMatchTranscriptM6 tr (ms k) gPre cpStackPre i)
    (hfrozens : FrozensMatchTranscriptM6 F W ms ren k tr pre fmPre fmsPre i)
    (hreg : CertReg F W ms ren kAt ⟨k, i⟩)
    (huniqF : ∀ fid j₁ j₂ iidF₁ iidF₂, j₁ < i → j₂ < i →
      tr[j₁]? = some (⟨.freeze iidF₁, .Ok fid⟩ : MultiProcess.Event) →
      tr[j₂]? = some (⟨.freeze iidF₂, .Ok fid⟩ : MultiProcess.Event) → j₁ = j₂ ∧ iidF₁ = iidF₂)
    (huniqRoll : ∀ j₁ j₂ iid, ev.input? = some iid →
      MultiProcess.RollsBackTo tr i j₁ → MultiProcess.RollsBackTo tr i j₂ → j₁ = j₂)
    (hlt : CpStackTokensLt pre cpStackPre) :
    DagStepPost F W ms ren k i tr ev post draws' kPre cpStackPre := by
  by_cases himp : ∃ j arg bs h p, ev = ⟨.importModuleArtifact j arg bs h, .Ok p⟩
  · obtain ⟨j, arg, bs, h, p, hev⟩ := himp
    exact dag_step_import_simple hFk hevAt hstep hnc hsim hmsPre hmsPost hsync hmarks hfrozens hreg hev
  by_cases hlb : ∃ bs secs tc th j,
      ev = ⟨.loadBootstrapMapped bs secs tc th, .Ok j⟩ ∨
      ev = ⟨.loadBootstrapMappedRoot bs secs tc th, .Ok j⟩
  · obtain ⟨bs, secs, tc, th, j, hev⟩ := hlb
    exact dag_step_loadBootstrap_simple laws hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens hreg hev
  by_cases hth : ∃ fid th j, ev = ⟨.thaw fid th, j⟩
  · obtain ⟨fid, th, j, hev⟩ := hth
    exact dag_step_thaw_simple hFk hevAt hstep hsim hmsPre hmsPost hsync hmarks hfrozens hev
      (huniqF fid)
  exact dag_step_local_simple laws hFk hevAt hstep hnc hsim hmsPre hmsPost hsync hcp hmarks hfrozens hreg
    ⟨fun j arg bs h p hev => himp ⟨j, arg, bs, h, p, hev⟩,
     fun bs secs tc th j hev => hlb ⟨bs, secs, tc, th, j, .inl hev⟩,
     fun bs secs tc th j hev => hlb ⟨bs, secs, tc, th, j, .inr hev⟩,
     fun fid th j hev => hth ⟨fid, th, j, hev⟩⟩
    huniqRoll hlt

private theorem acceptedDagState_succ_congr {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren₁ ren₂ : Model.EventPos → Model.Renaming}
    {k i : Nat} {iid : InputId}
    (hcur : ren₁ ⟨k, i⟩ = ren₂ ⟨k, i⟩)
    (hlt : ∀ t, W.lt t ⟨k, i⟩ → ren₁ t = ren₂ t) :
    MultiProcess.settledDeclsState F W ms ren₁ k (i + 1) iid =
      MultiProcess.settledDeclsState F W ms ren₂ k (i + 1) iid := by
  have ihStep : MultiProcess.settledDeclsState F W ms ren₁ k i iid = MultiProcess.settledDeclsState F W ms ren₂ k i iid :=
    acceptedDagState_congr_lt ⟨k, i⟩ iid hlt
  rw [MultiProcess.settledDeclsState, MultiProcess.settledDeclsState]
  cases hget : (F[k]?).bind (·[i]?) with
  | none => exact ihStep
  | some ev =>
    dsimp only
    by_cases hinp : ev.input? ≠ some iid
    · rw [ite_eq_left_iff.mpr (fun h => absurd hinp h),
          ite_eq_left_iff.mpr (fun h => absurd hinp h)]
      exact ihStep
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hinp),
          ite_eq_right_iff.mpr (fun h => absurd h hinp)]
      rcases ev with ⟨c, ret⟩
      match c, ret with
      | .thaw fid th, r =>
        dsimp only
        split
        · rename_i j iidF hfr
          have hltJ : j < i := by
            cases hfk : F[k]? with
            | none => simp [hfk] at hfr
            | some tr => simp [hfk] at hfr; exact freezeSite_lt hfr
          have ihJ := acceptedDagState_congr_lt ⟨k, j⟩ iidF (F := F) (W := W) (ms := ms)
            fun t ht => hlt t (Nat.lt_trans ht (W.runMono k j i hltJ))
          rw [ihJ]
        · rfl
      | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW _ _ _ _ _
            have ihT := acceptedDagState_congr_lt t iidW (F := F) (W := W) (ms := ms)
              fun t' ht' => hlt t' (Nat.lt_trans ht' (W.acyclic ⟨k, i⟩ t (.inr hsrc)))
            rw [ihT]
          · rfl
        · rfl
      | .importModuleArtifact .., .Ok _ =>
        dsimp only
        split
        · rename_i t hsrc
          split
          · rename_i iidW cp _ _ _ _
            have ihT := acceptedDagState_congr_lt t iidW (F := F) (W := W) (ms := ms)
              fun t' ht' => hlt t' (Nat.lt_trans ht' (W.acyclic ⟨k, i⟩ t (.inl hsrc)))
            rw [ihStep, ihT, hcur]
          · exact ihStep
        · exact ihStep
      | .session (.newInput _), _ | .session (.mkStrName ..), _ | .session (.mkNumName ..), _
      | .session (.level ..), _ | .session (.node ..), _ | .session (.declare ..), _
      | .session (.flush _), _ | .session (.checkpoint _), _ | .session (.commitCheckpoint ..), _
      | .session (.rollbackCheckpoint ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
      | .session (.defEqUnder ..), _ | .session (.inspect ..), _ | .session (.viewOp ..), _
      | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _
      | .newRoot _, _ | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _
      | .beginModuleArtifact .., _ | .commitModuleArtifact .., _
      | .rollbackModuleArtifact .., _ | .importModuleArtifact .., .Err _
      | .writeBootstrap .., _ | .loadBootstrapMapped .., .Err _
      | .loadBootstrapMappedRoot .., .Err _ | .freeze _, _
      | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
        dsimp only; rw [ihStep]

private theorem maxRankOf (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F) :
    ∃ R : Nat, ∀ k tr, F[k]? = some tr → ∀ i < tr.length, W.rank ⟨k, i⟩ < R := by
  have hrun : ∀ (k n : Nat), ∃ R : Nat, ∀ i < n, W.rank ⟨k, i⟩ < R := by
    intro k n
    induction n with
    | zero => exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨max R (W.rank ⟨k, n⟩ + 1), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact Nat.lt_of_lt_of_le (hR i hlt) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hfam : ∀ m : Nat, ∃ R : Nat, ∀ k < m, ∀ tr, F[k]? = some tr →
      ∀ i < tr.length, W.rank ⟨k, i⟩ < R := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨R₁, hR₁⟩ := ih
      cases hFm : F[m]? with
      | none =>
        refine ⟨R₁, fun k hk tr hFk i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hR₁ k hlt tr hFk i hi
        · rw [hFm] at hFk; cases hFk
      | some trM =>
        obtain ⟨R₂, hR₂⟩ := hrun m trM.length
        refine ⟨max R₁ R₂, fun k hk tr hFk i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact Nat.lt_of_lt_of_le (hR₁ k hlt tr hFk i hi) (Nat.le_max_left _ _)
        · rw [hFm] at hFk; cases hFk
          exact Nat.lt_of_lt_of_le (hR₂ i hi) (Nat.le_max_right _ _)
  obtain ⟨R, hR⟩ := hfam F.length
  exact ⟨R, fun k tr hFk => hR k (List.getElem?_eq_some_iff.mp hFk).1 tr hFk⟩

private theorem hostSimM6_empty (emitted : List (List UInt8)) :
    HostSimM6 emitted Layered.Host.SimpleStateM6.empty ([] : Draws) (fun _ => Model.KM.init false)
      (fun _ => ⟨fun _ => none, []⟩) (fun _ => []) (fun _ => 0)
      (fun _ => Model.KM.init false) (fun _ => defaultMeaning) where
  freshInputs := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  liveInv := fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
  allModelInv := fun _ =>
    ⟨Model.KM.inv_init false, QuotEqNameM6.init false,
     Model.ArtifactsCertified.of_init (Model.secOfHashFrom MultiProcess.blake3 emitted) false⟩
  modOuterBound := fun _ _ hm => by simp [Model.KM.init] at hm
  frozenCert := fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
  tokens :=
    { tokenOwnerInj := fun _ _ _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      modOwnerInj := fun _ _ _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      modDistinct := fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      disjointOwners := fun _ _ _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      heldDrawn := fun _ h => by
        rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [Layered.Host.SimpleStateM6.empty] at h
      markDrawn := fun _ _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      ctrDrawn := fun _ => .inl rfl
      tokensLt := fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      modTokensLt := fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      inputMarks := fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      openMarkSessionDisjoint := fun _ _ _ _ _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h
      openMarkModDisjoint := fun _ _ _ _ _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h }

private theorem hostSimM6_afterCallerOps {emitted : List (List UInt8)}
    {st pre : Layered.Host.SimpleStateM6} {draws : Draws}
    {k : InputId → Model.KM} {g : InputId → RepGhost}
    {cpStack : InputId → List MultiProcess.OpenCheckpoint} {ctr : InputId → Nat}
    {fm : MultiProcess.FrozenId → Model.FrozenK} {fms : MultiProcess.FrozenId → HandleInterp}
    (hdrops : st.AfterCallerOps pre)
    (hsim : HostSimM6 emitted st draws k g cpStack ctr fm fms) :
    HostSimM6 emitted pre draws k g cpStack ctr fm fms := by
  obtain ⟨hnI, hnT, hnM, hnF, _hnP, hIn, hTk, hMt, hFr, _hPl⟩ := hdrops
  refine
    { freshInputs := fun iid hle => by
        have hf := hsim.freshInputs iid (hnI ▸ hle)
        refine ⟨?_, hf.2⟩
        cases hp : pre.inputs iid with
        | none => rfl
        | some inp => exact absurd (hIn iid inp hp) (by rw [hf.1]; exact fun h => nomatch h)
      liveInv := fun iid inp h => hsim.liveInv iid inp (hIn iid inp h)
      allModelInv := hsim.allModelInv
      modOuterBound := hsim.modOuterBound
      frozenCert := fun fid fr h => by
        rw [hnF]; exact hsim.frozenCert fid fr (hFr fid fr h)
      tokens :=
        { tokenOwnerInj := fun t₁ t₂ c₁ c₂ h₁ h₂ =>
            hsim.tokens.tokenOwnerInj t₁ t₂ c₁ c₂ (hTk _ _ h₁) (hTk _ _ h₂)
          modOwnerInj := fun m₁ m₂ c₁ c₂ h₁ h₂ =>
            hsim.tokens.modOwnerInj m₁ m₂ c₁ c₂ (hMt _ _ h₁) (hMt _ _ h₂)
          modDistinct := fun m c h => hsim.tokens.modDistinct m c (hMt _ _ h)
          disjointOwners := fun t c m mc h₁ h₂ =>
            hsim.tokens.disjointOwners t c m mc (hTk _ _ h₁) (hMt _ _ h₂)
          heldDrawn := fun o ho => hsim.tokens.heldDrawn o <| by
            rcases ho with ⟨tid, cp, h, ho⟩ | ⟨m, mcp, h, ho⟩
            · exact .inl ⟨tid, cp, hTk _ _ h, ho⟩
            · exact .inr ⟨m, mcp, hMt _ _ h, ho⟩
          markDrawn := fun iid inp m hi hm => hsim.tokens.markDrawn iid inp m (hIn _ _ hi) hm
          ctrDrawn := hsim.tokens.ctrDrawn
          tokensLt := fun tid cp h => by rw [hnT]; exact hsim.tokens.tokensLt tid cp (hTk _ _ h)
          modTokensLt := fun m mcp h => by rw [hnM]; exact hsim.tokens.modTokensLt m mcp (hMt _ _ h)
          inputMarks := fun iid inp h => by
            obtain ⟨hlen, hses, hmod⟩ := hsim.tokens.inputMarks iid inp (hIn _ _ h)
            exact ⟨hlen, fun pos tid m h1 h2 => ⟨(hses pos tid m h1 h2).1, fun cp hcp =>
              (hses pos tid m h1 h2).2 cp (hTk _ _ hcp)⟩,
              fun pos cp mIn mOut h1 h2 h3 h4 mcp hmcp =>
                hmod pos cp mIn mOut h1 h2 h3 h4 mcp (hMt _ _ hmcp)⟩
          openMarkSessionDisjoint := fun iid inp pos m tid cp h1 h2 h3 h4 =>
            hsim.tokens.openMarkSessionDisjoint iid inp pos m tid cp (hIn _ _ h1) h2 h3 (hTk _ _ h4)
          openMarkModDisjoint := fun iid inp pos m mId mcp h1 h2 h3 =>
            hsim.tokens.openMarkModDisjoint iid inp pos m mId mcp (hIn _ _ h1) h2 (hMt _ _ h3) } }

private theorem meaningMatchesStateM6_afterCallerOps {st pre : Layered.Host.SimpleStateM6}
    {m : InputId → HandleInterp} (hdrops : st.AfterCallerOps pre)
    (hms : MeaningMatchesStateM6 st m) :
    MeaningMatchesStateM6 pre m :=
  ⟨fun iid inp h => hms.1 iid inp (hdrops.2.2.2.2.2.1 iid inp h),
   fun iid hle => hms.2.1 iid (hdrops.1 ▸ hle),
   hms.2.2⟩

private theorem frozensMatchTranscriptM6_afterCallerOps {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {ren : Model.EventPos → Model.Renaming}
    {k i : Nat} {tr : MultiProcess.Transcript} {st pre : Layered.Host.SimpleStateM6}
    {fm : MultiProcess.FrozenId → Model.FrozenK} {fms : MultiProcess.FrozenId → HandleInterp}
    (hdrops : st.AfterCallerOps pre)
    (hf : FrozensMatchTranscriptM6 F W ms ren k tr st fm fms i) :
    FrozensMatchTranscriptM6 F W ms ren k tr pre fm fms i :=
  fun fid fr h => hf fid fr (hdrops.2.2.2.2.2.2.2.2.1 fid fr h)

private theorem acceptedSyncM6_init :
    AcceptedSyncM6 (Model.KM.init false) ⟨[], []⟩ where
  declsEq := rfl
  settledPrefix := fun _ _ h => by simp at h
  settledLeChecked := Nat.zero_le _
  savedLen := rfl
  savedAt := fun _ hr => absurd hr (Nat.not_lt_zero _)

private theorem simpleStepM6_nextInputId_le {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {ev : MultiProcess.Event}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre ev post draws') :
    pre.nextInputId ≤ post.nextInputId := by
  rcases hstep with ⟨args, q, out, staged', published, _, _, _, _, hleave⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
  swap; · exact le_rfl
  rcases ev with ⟨c, ret⟩
  cases c with
  | session sc =>
    simp only [Layered.Host.simpleLeaveStateM6, Option.map_eq_some_iff] at hleave
    obtain ⟨s', hs', rfl⟩ := hleave
    cases sc with
    | newInput _ =>
      simp only [simpleLeaveState] at hs'
      by_cases hr : ret = pre.toSession.nextInputId <;> simp [hr] at hs'
      rw [← hs']; exact Nat.le_succ _
    | checkpoint _ =>
      simp only [simpleLeaveState] at hs'
      rcases out with ⟨inp', raw⟩
      cases raw <;> cases ret <;> simp at hs'
      · rw [← hs'.2]; exact le_rfl
      · rw [← hs'.2]; exact le_rfl
    | _ =>
      simp only [simpleLeaveState] at hs'
      rw [← Option.some.inj hs']; exact le_rfl
  | newRoot _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact Nat.le_succ _
  | thaw _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact Nat.le_succ _
  | nameNativeModule _ _ _ | registerUnexposedDefs _ _ _ | enterRootView _ _ _ _ _ _ _ | rollbackModuleArtifact _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rw [← Option.some.inj hleave]; exact le_rfl
  | beginModuleArtifact _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | commitModuleArtifact _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | importModuleArtifact _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | writeBootstrap _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave]
    · rw [← hleave.2]
  | loadBootstrapMapped _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact Nat.le_succ _
    · rw [← hleave.2]
  | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact Nat.le_succ _
    · rw [← hleave.2]
  | freeze _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact le_rfl
    · rw [← hleave.2]; exact le_rfl
  | checkerPool _ | cloneCheckers _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextPoolId <;> simp [hr] at hleave
    rw [← hleave]; exact le_rfl
  | bindCheckers _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rw [← Option.some.inj hleave]; exact le_rfl

private theorem simpleStepM6_alloc_nextInputId {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {ev : MultiProcess.Event}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre ev post draws')
    (ha : IsAllocEventM6 ev) :
    ev.input? = some pre.nextInputId ∧ post.nextInputId = pre.nextInputId + 1 := by
  rcases hstep with ⟨args, q, out, staged', published, _, _, _, _, hleave⟩ | ⟨_, _, _, _, hcall, _, _, _, _, _⟩
  swap; · rcases ev with ⟨c, ret⟩; dsimp only at hcall; subst hcall; simp [IsAllocEventM6] at ha
  rcases ev with ⟨c, ret⟩
  cases c with
  | session sc =>
    cases sc with
    | newInput _ =>
      simp only [Layered.Host.simpleLeaveStateM6, Option.map_eq_some_iff, simpleLeaveState] at hleave
      obtain ⟨s', hs', rfl⟩ := hleave
      by_cases hr : ret = pre.toSession.nextInputId <;> simp [hr] at hs'
      rw [← hs']; exact ⟨by simp [MultiProcess.Event.input?, hr, Layered.Host.SimpleStateM6.toSession], rfl⟩
    | _ => simp [IsAllocEventM6] at ha
  | newRoot _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact ⟨by simp [MultiProcess.Event.input?, hr], rfl⟩
  | thaw _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact ⟨by simp [MultiProcess.Event.input?, hr], rfl⟩
  | loadBootstrapMapped _ _ _ _ =>
    cases ret with
    | Err _ => simp [IsAllocEventM6] at ha
    | Ok j =>
      simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at hleave
      cases out with
      | Err _ => cases hleave
      | Ok inp' =>
        by_cases hr : j = pre.nextInputId <;> simp [hr] at hleave
        rw [← hleave]; exact ⟨by simp [MultiProcess.Event.input?, hr], rfl⟩
  | loadBootstrapMappedRoot _ _ _ _ =>
    cases ret with
    | Err _ => simp [IsAllocEventM6] at ha
    | Ok j =>
      simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at hleave
      cases out with
      | Err _ => cases hleave
      | Ok inp' =>
        by_cases hr : j = pre.nextInputId <;> simp [hr] at hleave
        rw [← hleave]; exact ⟨by simp [MultiProcess.Event.input?, hr], rfl⟩
  | _ => simp [IsAllocEventM6] at ha

private theorem simpleStepM6_input_lt_post {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {ev : MultiProcess.Event}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre ev post draws')
    (hpreLt : ∀ j inp, pre.inputs j = some inp → j < pre.nextInputId)
    {iid : InputId} (hinp : ev.input? = some iid) :
    iid < post.nextInputId := by
  by_cases ha : IsAllocEventM6 ev
  · obtain ⟨h1, h2⟩ := simpleStepM6_alloc_nextInputId hstep ha
    have hEq : iid = pre.nextInputId := Option.some.inj (hinp.symm.trans h1)
    rw [hEq, h2]; exact Nat.lt_succ_self _
  · have hle := simpleStepM6_nextInputId_le hstep
    cases hstep with
    | writeBootstrapUnrelied iid' _ _ _ hcall _ hne _ hpost _ =>
      rcases ev with ⟨c, ret⟩; dsimp only at hcall; subst hcall; rw [hpost]
      have hi : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp
      subst hi
      cases hpi : pre.inputs iid' with
      | none => exact absurd hpi hne
      | some inp => exact hpreLt iid' inp hpi
    | intro args q out staged' published hargs _ _ _ _ =>
    rcases ev with ⟨c, ret⟩
    have hlive : ∃ inp, pre.inputs iid = some inp := by
      cases c with
      | session sc =>
        cases sc with
        | newInput _ => exact absurd trivial ha
        | mkStrName i _ s =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | whnfUnder i ps _ _ =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | inferUnder i ps _ _ =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | defEqUnder i ps _ _ _ =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | commitCheckpoint i t =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | rollbackCheckpoint i t =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
          cases hpi : pre.inputs i with | none => simp [hpi] at hargs | some inp => exact ⟨inp, rfl⟩
        | mkNumName i _ _ | level i _ | node i _ | declare i _ | flush i
        | checkpoint i | inspect i _ | viewOp i _ | releaseCheckingMemory i | takeRelease i =>
          have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hi; exact ⟨_, hargs⟩
      | newRoot _ => exact absurd trivial ha
      | thaw _ _ => exact absurd trivial ha
      | loadBootstrapMapped _ _ _ _ =>
        cases ret with | Ok _ => exact absurd trivial ha | Err _ => simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput] at hinp
      | loadBootstrapMappedRoot _ _ _ _ =>
        cases ret with | Ok _ => exact absurd trivial ha | Err _ => simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput] at hinp
      | nameNativeModule i _ _ | registerUnexposedDefs i _ _ | enterRootView i _ _ _ _ _ _ | beginModuleArtifact i _
      | importModuleArtifact i _ _ _ | writeBootstrap i _ _ _ | freeze i =>
        have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp
        subst hi; exact ⟨_, hargs⟩
      | commitModuleArtifact i _ _ _ | rollbackModuleArtifact i _ =>
        have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp
        subst hi; exact ⟨_, hargs.1⟩
      | checkerPool _ | cloneCheckers _ =>
        simp [MultiProcess.Event.input?, MultiProcess.Call.targetInput] at hinp
      | bindCheckers i _ =>
        have hi : i = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp
        subst hi; exact ⟨_, hargs.1⟩
    obtain ⟨inp, hpi⟩ := hlive
    exact Nat.lt_of_lt_of_le (hpreLt iid inp hpi) hle

private theorem simpleStepM6_inputs_lt_post {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {ev : MultiProcess.Event}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre ev post draws')
    (hpreLt : ∀ j inp, pre.inputs j = some inp → j < pre.nextInputId) :
    ∀ j inp, post.inputs j = some inp → j < post.nextInputId := by
  have hle := simpleStepM6_nextInputId_le hstep
  rcases hstep with ⟨args, q, out, staged', published, hargs, _, _, _, hleave⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
  swap; · exact hpreLt
  intro j inp hj
  have hupdLive : ∀ (i : InputId) (x : parse.Input) (old : parse.Input),
      pre.inputs i = some old →
      post.inputs j = (if j = i then some x else pre.inputs j) →
      j < post.nextInputId := by
    intro i x old hold hset
    rw [hset] at hj
    by_cases hij : j = i
    · subst hij; exact Nat.lt_of_lt_of_le (hpreLt j old hold) hle
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hj
      exact Nat.lt_of_lt_of_le (hpreLt j inp hj) hle
  have halloc : ∀ (x : parse.Input), post = pre.allocInput x → j < post.nextInputId := by
    intro x hpost
    rw [hpost] at hj ⊢
    simp only [Layered.Host.SimpleStateM6.allocInput, MultiProcess.setFn] at hj ⊢
    by_cases hij : j = pre.nextInputId
    · rw [hij]; exact Nat.lt_succ_self _
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hj
      exact Nat.lt_of_lt_of_le (hpreLt j inp hj) (Nat.le_succ _)
  rcases ev with ⟨c, ret⟩
  cases c with
  | session sc =>
    simp only [Layered.Host.simpleLeaveStateM6, Option.map_eq_some_iff] at hleave
    obtain ⟨s', hs', hpost⟩ := hleave
    have hpostIn : post.inputs = s'.inputs := by rw [← hpost]; rfl
    have hpostNext : post.nextInputId = s'.nextInputId := by rw [← hpost]; rfl
    cases sc with
    | newInput _ =>
      simp only [simpleLeaveState] at hs'
      by_cases hr : ret = pre.toSession.nextInputId <;> simp [hr] at hs'
      rw [hpostIn, ← hs'] at hj
      rw [hpostNext, ← hs']
      simp only [SimpleState.allocInput, Layered.Host.SimpleStateM6.toSession] at hj ⊢
      by_cases hij : j = pre.nextInputId
      · rw [hij]; exact Nat.lt_succ_self _
      · simp [hij] at hj
        exact Nat.lt_of_lt_of_le (hpreLt j inp hj) (Nat.le_succ _)
    | inspect _ _ =>
      cases out
      simp only [simpleLeaveState] at hs'
      rw [hpostIn, ← Option.some.inj hs'] at hj
      rw [hpostNext, ← Option.some.inj hs']
      exact hpreLt j inp hj
    | checkpoint i =>
      simp only [simpleLeaveState] at hs'
      rcases out with ⟨inp', raw⟩
      cases raw <;> cases ret <;> simp at hs'
      · exact hupdLive i inp' args.down hargs (by rw [hpostIn, ← hs'.2]; rfl)
      · exact hupdLive i inp' args.down hargs (by rw [hpostIn, ← hs'.2]; rfl)
    | mkStrName i _ _ | whnfUnder i _ _ _ | inferUnder i _ _ _ | defEqUnder i _ _ _ _
    | commitCheckpoint i _ | rollbackCheckpoint i _ =>
      simp only [simpleLeaveState] at hs'
      have hsEq := Option.some.inj hs'
      simp only [Layered.Host.simpleArgsAtM6, simpleArgsAt, Layered.Host.SimpleStateM6.toSession] at hargs
      cases hpi : pre.inputs i with
      | none => simp [hpi] at hargs
      | some old => exact hupdLive i out old hpi (by rw [hpostIn, ← hsEq]; rfl)
    | mkNumName i _ _ | level i _ | node i _ | declare i _ | flush i
    | viewOp i _ | releaseCheckingMemory i | takeRelease i =>
      simp only [simpleLeaveState] at hs'
      exact hupdLive i out args.down hargs (by rw [hpostIn, ← Option.some.inj hs']; rfl)
  | newRoot _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    exact halloc out hleave.symm
  | thaw _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    exact halloc out hleave.symm
  | nameNativeModule i _ _ | registerUnexposedDefs i _ _ | enterRootView i _ _ _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    exact hupdLive i out args.down.val hargs (by rw [← Option.some.inj hleave]; rfl)
  | beginModuleArtifact i _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
  | commitModuleArtifact i _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · exact hupdLive i inp' args.down.1 hargs.1 (by rw [← hleave.2.2]; rfl)
    · exact hupdLive i inp' args.down.1 hargs.1 (by rw [← hleave.2]; rfl)
  | rollbackModuleArtifact i _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    exact hupdLive i out args.down.1 hargs.1 (by rw [← Option.some.inj hleave]; rfl)
  | importModuleArtifact i _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
    · exact hupdLive i inp' args.down.1 hargs (by rw [← hleave.2]; rfl)
  | writeBootstrap _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave] at hj ⊢; exact hpreLt j inp hj
    · rw [← hleave.2] at hj ⊢; exact hpreLt j inp hj
  | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · exact halloc _ hleave.2.symm
    · rw [← hleave.2] at hj ⊢; exact hpreLt j inp hj
  | freeze i =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2] at hj ⊢
      simp only [Layered.Host.SimpleStateM6.allocFrozen, Layered.Host.SimpleStateM6.dropInput, MultiProcess.setFn] at hj ⊢
      by_cases hij : j = i
      · simp [hij] at hj
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hj; exact hpreLt j inp hj
    · exact hupdLive i _ args.down hargs (by rw [← hleave.2]; rfl)
  | checkerPool _ | cloneCheckers _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextPoolId <;> simp [hr] at hleave
    rw [← hleave] at hj ⊢; exact hpreLt j inp hj
  | bindCheckers i _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    exact hupdLive i out args.down.1 hargs.1 (by rw [← Option.some.inj hleave]; rfl)

/-- Unfold a `SimpleStepsM6` chain into an indexed sequence of post-states and draw logs
(freezing at the terminal state for indices beyond the transcript length). -/
private theorem simpleStepsM6_trace {relied : Nat → Prop} {i₀ : Nat}
    {st₀ : Layered.Host.SimpleStateM6} {dr₀ : Draws} {rest : MultiProcess.Transcript}
    (hsteps : Layered.Host.SimpleStepsM6 pureM6Program relied i₀ st₀ dr₀ rest) :
    ∃ (st : Nat → Layered.Host.SimpleStateM6) (dr : Nat → Draws),
      st 0 = st₀ ∧ dr 0 = dr₀ ∧
      (∀ t (ht : t < rest.length),
        ∃ pre : Layered.Host.SimpleStateM6,
          (st t).AfterCallerOps pre ∧
          Layered.Host.SimpleStepM6 pureM6Program (relied (i₀ + t)) (dr t) pre (rest[t]'ht)
            (st (t + 1)) (dr (t + 1))) ∧
      (∀ t, rest.length ≤ t → st t = st rest.length) := by
  induction hsteps with
  | @nil i st dr =>
    exact ⟨fun _ => st, fun _ => dr, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | @cons i st pre post dr dr' ev rest hdrops hstep htail ih =>
    obtain ⟨stT, drT, hst0, hdr0, hstepT, hfreezeT⟩ := ih
    refine ⟨fun t => match t with | 0 => st | t' + 1 => stT t',
            fun t => match t with | 0 => dr | t' + 1 => drT t',
            rfl, rfl, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        refine ⟨pre, hdrops, ?_⟩
        simpa [hst0, hdr0] using hstep
      | succ t' =>
        have ht' : t' < rest.length := Nat.lt_of_succ_lt_succ ht
        have hidx : i + (t' + 1) = (i + 1) + t' := by omega
        simpa [hidx] using hstepT t' ht'
    · intro t ht
      cases t with
      | zero => simp at ht
      | succ t' =>
        have ht' : rest.length ≤ t' := Nat.le_of_succ_le_succ ht
        simpa using hfreezeT t' ht'

private theorem simpleTrace_nextInputId_mono {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    {a c : Nat} (hac : a ≤ c) (hc : c ≤ tr.length) :
    (st a).nextInputId ≤ (st c).nextInputId := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ c hac ih =>
    have hk : c < tr.length := by omega
    obtain ⟨pre, hdrops, hstep⟩ := hstepAt c hk
    exact (ih (by omega)).trans (hdrops.1 ▸ simpleStepM6_nextInputId_le hstep)

private theorem simpleTrace_inputs_lt {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hst0 : st 0 = Layered.Host.SimpleStateM6.empty)
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    (n : Nat) (hn : n ≤ tr.length) :
    ∀ j inp, (st n).inputs j = some inp → j < (st n).nextInputId := by
  induction n with
  | zero => intro j inp h; rw [hst0] at h; simp [Layered.Host.SimpleStateM6.empty] at h
  | succ n ih =>
    have hn' : n < tr.length := by omega
    obtain ⟨pre, hdrops, hstep⟩ := hstepAt n hn'
    refine simpleStepM6_inputs_lt_post hstep fun j inp hj => ?_
    rw [hdrops.1]
    exact ih (by omega) j inp (hdrops.2.2.2.2.2.1 j inp hj)

private theorem simpleTrace_no_alloc_after_use {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hst0 : st 0 = Layered.Host.SimpleStateM6.empty)
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1))) :
    ∀ (iid : InputId) (j₁ j₂ : Nat) (ev₁ ev₂ : MultiProcess.Event), j₁ < j₂ →
      tr[j₁]? = some ev₁ → tr[j₂]? = some ev₂ →
      ev₁.input? = some iid → ev₂.input? = some iid → ¬ IsAllocEventM6 ev₂ := by
  intro iid j₁ j₂ ev₁ ev₂ hlt h₁ h₂ hinp₁ hinp₂ halloc
  obtain ⟨hj₁, rfl⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hj₂, rfl⟩ := List.getElem?_eq_some_iff.mp h₂
  obtain ⟨pre₁, hdrops₁, hstep₁⟩ := hstepAt j₁ hj₁
  obtain ⟨pre₂, hdrops₂, hstep₂⟩ := hstepAt j₂ hj₂
  have hlt1 : iid < (st (j₁ + 1)).nextInputId :=
    simpleStepM6_input_lt_post hstep₁ (fun j inp hj => by
      rw [hdrops₁.1]
      exact simpleTrace_inputs_lt hst0 hstepAt j₁ (by omega) j inp (hdrops₁.2.2.2.2.2.1 j inp hj)) hinp₁
  have hmono := simpleTrace_nextInputId_mono hstepAt (a := j₁ + 1) (c := j₂) hlt (by omega)
  obtain ⟨hallocInp, _⟩ := simpleStepM6_alloc_nextInputId hstep₂ halloc
  have hEq : iid = pre₂.nextInputId := Option.some.inj (hinp₂.symm.trans hallocInp)
  exact Nat.lt_irrefl _ (hEq ▸ Nat.lt_of_lt_of_le hlt1 (hdrops₂.1.symm ▸ hmono))

private theorem simpleStepM6_counters_le {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {ev : MultiProcess.Event}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre ev post draws') :
    pre.nextTokenEvent ≤ post.nextTokenEvent ∧
    pre.nextModToken ≤ post.nextModToken ∧
    pre.nextFrozenId ≤ post.nextFrozenId := by
  rcases hstep with ⟨args, q, out, staged', published, _, _, _, _, hleave⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
  swap; · exact ⟨le_rfl, le_rfl, le_rfl⟩
  rcases ev with ⟨c, ret⟩
  cases c with
  | session sc =>
    simp only [Layered.Host.simpleLeaveStateM6, Option.map_eq_some_iff] at hleave
    obtain ⟨s', hs', rfl⟩ := hleave
    cases sc with
    | newInput _ =>
      simp only [simpleLeaveState] at hs'
      by_cases hr : ret = pre.toSession.nextInputId <;> simp [hr] at hs'
      rw [← hs']; exact ⟨le_rfl, le_rfl, le_rfl⟩
    | checkpoint _ =>
      simp only [simpleLeaveState] at hs'
      rcases out with ⟨inp', raw⟩
      cases raw <;> cases ret <;> simp at hs'
      · rw [← hs'.2]; exact ⟨Nat.le_succ _, le_rfl, le_rfl⟩
      · rw [← hs'.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    | _ =>
      simp only [simpleLeaveState] at hs'
      rw [← Option.some.inj hs']; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | newRoot _ | thaw _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextInputId <;> simp [hr] at hleave
    rw [← hleave]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | nameNativeModule _ _ _ | registerUnexposedDefs _ _ _ | enterRootView _ _ _ _ _ _ _ | rollbackModuleArtifact _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rw [← Option.some.inj hleave]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | beginModuleArtifact _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2]; exact ⟨le_rfl, Nat.le_succ _, le_rfl⟩
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | commitModuleArtifact _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | importModuleArtifact _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp at hleave
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | writeBootstrap _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6, Layered.Host.simpleLoadLeaveState] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | freeze _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    cases ret <;> cases out <;> simp at hleave
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, Nat.le_succ _⟩
    · rw [← hleave.2]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | checkerPool _ | cloneCheckers _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    by_cases hr : ret = pre.nextPoolId <;> simp [hr] at hleave
    rw [← hleave]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | bindCheckers _ _ =>
    simp only [Layered.Host.simpleLeaveStateM6] at hleave
    rw [← Option.some.inj hleave]; exact ⟨le_rfl, le_rfl, le_rfl⟩

private theorem simpleTrace_counters_mono {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    {a c : Nat} (hac : a ≤ c) (hc : c ≤ tr.length) :
    (st a).nextTokenEvent ≤ (st c).nextTokenEvent ∧
    (st a).nextModToken ≤ (st c).nextModToken ∧
    (st a).nextFrozenId ≤ (st c).nextFrozenId := by
  induction c, hac using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ c hac ih =>
    have hk : c < tr.length := by omega
    obtain ⟨pre, hdrops, hstep⟩ := hstepAt c hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨s1, s2, s3⟩ := simpleStepM6_counters_le hstep
    exact ⟨h1.trans (hdrops.2.1 ▸ s1), h2.trans (hdrops.2.2.1 ▸ s2), h3.trans (hdrops.2.2.2.1 ▸ s3)⟩

private theorem simpleStepM6_freeze_ok {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {iid : InputId} {fid : MultiProcess.FrozenId}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre ⟨.freeze iid, .Ok fid⟩ post draws') :
    fid = pre.nextFrozenId ∧ post.nextFrozenId = pre.nextFrozenId + 1 := by
  rcases hstep with ⟨args, q, out, staged', published, _, _, _, _, hleave⟩ | ⟨_, _, _, _, hcall, _, _, _, _, _⟩
  swap; · cases hcall
  simp only [Layered.Host.simpleLeaveStateM6] at hleave
  cases out with
  | Ok fr =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hleave
    exact ⟨hleave.1, by rw [← hleave.2]; rfl⟩
  | Err _ => cases hleave

private theorem simpleStepM6_checkpoint_ok {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {iid : InputId} {tid : TokenId}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre
      ⟨.session (.checkpoint iid), .Ok tid⟩ post draws') :
    tid = (pre.nextTokenEvent, 0) ∧ post.nextTokenEvent = pre.nextTokenEvent + 1 := by
  rcases hstep with ⟨args, q, out, staged', published, _, _, _, _, hleave⟩ | ⟨_, _, _, _, hcall, _, _, _, _, _⟩
  swap; · cases hcall
  simp only [Layered.Host.simpleLeaveStateM6, Option.map_eq_some_iff] at hleave
  obtain ⟨s', hs', rfl⟩ := hleave
  rcases out with ⟨inp', raw⟩
  cases raw with
  | Ok cp =>
    simp only [simpleLeaveState, Option.ite_none_right_eq_some, Option.some.injEq] at hs'
    exact ⟨hs'.1, by rw [← hs'.2]; rfl⟩
  | Err _ => simp [simpleLeaveState] at hs'

private theorem simpleStepM6_beginMod_ok {relied : Prop} {draws draws' : Draws}
    {pre post : Layered.Host.SimpleStateM6} {iid : InputId} {arg : MultiProcess.AbiModuleArg} {cp : MultiProcess.ModuleTokenId}
    (hstep : Layered.Host.SimpleStepM6 pureM6Program relied draws pre
      ⟨.beginModuleArtifact iid arg, .Ok cp⟩ post draws') :
    cp = pre.nextModToken ∧ post.nextModToken = pre.nextModToken + 1 := by
  rcases hstep with ⟨args, q, out, staged', published, _, _, _, _, hleave⟩ | ⟨_, _, _, _, hcall, _, _, _, _, _⟩
  swap; · cases hcall
  simp only [Layered.Host.simpleLeaveStateM6] at hleave
  rcases out with ⟨inp', raw⟩
  cases raw with
  | Ok mcp =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hleave
    exact ⟨hleave.1, by rw [← hleave.2]; rfl⟩
  | Err _ => cases hleave

private theorem simpleTrace_freeze_unique {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    {fid : MultiProcess.FrozenId} {j₁ j₂ : Nat} {iid₁ iid₂ : InputId}
    (h₁ : tr[j₁]? = some (⟨.freeze iid₁, .Ok fid⟩ : MultiProcess.Event))
    (h₂ : tr[j₂]? = some (⟨.freeze iid₂, .Ok fid⟩ : MultiProcess.Event)) :
    j₁ = j₂ ∧ iid₁ = iid₂ := by
  have hlt_absurd : ∀ {a b : Nat} {ia ib : InputId}, a < b →
      tr[a]? = some (⟨.freeze ia, .Ok fid⟩ : MultiProcess.Event) →
      tr[b]? = some (⟨.freeze ib, .Ok fid⟩ : MultiProcess.Event) → False := by
    intro a b ia ib hab ha hb
    obtain ⟨haLen, haEq⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hbLen, hbEq⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨preA, hdropsA, hstepA⟩ := hstepAt a haLen
    obtain ⟨preB, hdropsB, hstepB⟩ := hstepAt b hbLen
    rw [haEq] at hstepA; rw [hbEq] at hstepB
    obtain ⟨hfA, hnextA⟩ := simpleStepM6_freeze_ok hstepA
    obtain ⟨hfB, _⟩ := simpleStepM6_freeze_ok hstepB
    have hmono := (simpleTrace_counters_mono hstepAt (a := a + 1) (c := b) hab (by omega)).2.2
    rw [hnextA, ← hdropsB.2.2.2.1] at hmono
    have hEqF : preA.nextFrozenId = preB.nextFrozenId := hfA.symm.trans hfB
    rw [hEqF] at hmono
    exact Nat.not_succ_le_self _ hmono
  have hj : j₁ = j₂ := by
    rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exact absurd (hlt_absurd hlt h₁ h₂) id
    · exact heq
    · exact absurd (hlt_absurd hgt h₂ h₁) id
  subst hj
  have hev := Option.some.inj (h₁.symm.trans h₂)
  have hcall : (⟨.freeze iid₁, .Ok fid⟩ : MultiProcess.Event).call = (⟨.freeze iid₂, .Ok fid⟩ : MultiProcess.Event).call :=
    congrArg MultiProcess.Event.call hev
  exact ⟨rfl, by cases hcall; rfl⟩

private theorem simpleTrace_rollback_unique {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    {i j₁ j₂ : Nat}
    (h₁ : MultiProcess.RollsBackTo tr i j₁) (h₂ : MultiProcess.RollsBackTo tr i j₂) : j₁ = j₂ := by
  obtain ⟨ev₁, hev₁, hbody₁⟩ := h₁
  obtain ⟨ev₂, hev₂, hbody₂⟩ := h₂
  obtain rfl : ev₁ = ev₂ := Option.some.inj (hev₁.symm.trans hev₂)
  rcases hbody₁ with ⟨iid₁, tid₁, rfl, hcp₁⟩ | ⟨iid₁, cp₁, M₁, hmod₁, hbeg₁⟩
  · rcases hbody₂ with ⟨iid₂, tid₂, heq, hcp₂⟩ | ⟨iid₂, cp₂, M₂, hmod₂, _⟩
    · have hcall := congrArg MultiProcess.Event.call heq
      cases hcall
      have hlt_absurd : ∀ {a b : Nat}, a < b →
          tr[a]? = some (⟨.session (.checkpoint iid₁), .Ok tid₁⟩ : MultiProcess.Event) →
          tr[b]? = some (⟨.session (.checkpoint iid₁), .Ok tid₁⟩ : MultiProcess.Event) → False := by
        intro a b hab ha hb
        obtain ⟨haLen, haEq⟩ := List.getElem?_eq_some_iff.mp ha
        obtain ⟨hbLen, hbEq⟩ := List.getElem?_eq_some_iff.mp hb
        obtain ⟨preA, _, hstepA⟩ := hstepAt a haLen
        obtain ⟨preB, hdropsB, hstepB⟩ := hstepAt b hbLen
        rw [haEq] at hstepA; rw [hbEq] at hstepB
        obtain ⟨htA, hnextA⟩ := simpleStepM6_checkpoint_ok hstepA
        obtain ⟨htB, _⟩ := simpleStepM6_checkpoint_ok hstepB
        have hmono := (simpleTrace_counters_mono hstepAt (a := a + 1) (c := b) hab (by omega)).1
        rw [hnextA, ← hdropsB.2.1] at hmono
        have hEqT : preA.nextTokenEvent = preB.nextTokenEvent :=
          congrArg Prod.fst (htA.symm.trans htB)
        omega
      rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · exact absurd (hlt_absurd hlt hcp₁ hcp₂) id
      · exact heq
      · exact absurd (hlt_absurd hgt hcp₂ hcp₁) id
    · rcases hmod₂ with h | ⟨_, _, _, h, _⟩ <;> cases congrArg MultiProcess.Event.call h
  · rcases hbody₂ with ⟨_, _, heq, _⟩ | ⟨iid₂, cp₂, M₂, hmod₂, hbeg₂⟩
    · rcases hmod₁ with h | ⟨_, _, _, h, _⟩ <;> cases congrArg MultiProcess.Event.call (h.symm.trans heq)
    · have hcpEq : cp₁ = cp₂ := by
        rcases hmod₁ with h1 | ⟨_, _, _, h1, _⟩ <;> rcases hmod₂ with h2 | ⟨_, _, _, h2, _⟩ <;>
          have hc := congrArg MultiProcess.Event.call (h1.symm.trans h2) <;> cases hc <;> rfl
      subst hcpEq
      have hlt_absurd : ∀ {a b : Nat} {ia ib : InputId} {Ma Mb : MultiProcess.AbiModuleArg}, a < b →
          tr[a]? = some (⟨.beginModuleArtifact ia Ma, .Ok cp₁⟩ : MultiProcess.Event) →
          tr[b]? = some (⟨.beginModuleArtifact ib Mb, .Ok cp₁⟩ : MultiProcess.Event) → False := by
        intro a b ia ib Ma Mb hab ha hb
        obtain ⟨haLen, haEq⟩ := List.getElem?_eq_some_iff.mp ha
        obtain ⟨hbLen, hbEq⟩ := List.getElem?_eq_some_iff.mp hb
        obtain ⟨preA, _, hstepA⟩ := hstepAt a haLen
        obtain ⟨preB, hdropsB, hstepB⟩ := hstepAt b hbLen
        rw [haEq] at hstepA; rw [hbEq] at hstepB
        obtain ⟨hcA, hnextA⟩ := simpleStepM6_beginMod_ok hstepA
        obtain ⟨hcB, _⟩ := simpleStepM6_beginMod_ok hstepB
        have hmono := (simpleTrace_counters_mono hstepAt (a := a + 1) (c := b) hab (by omega)).2.1
        rw [hnextA, ← hdropsB.2.2.1] at hmono
        have hEqM : preA.nextModToken = preB.nextModToken := hcA.symm.trans hcB
        rw [hEqM] at hmono
        exact Nat.not_succ_le_self _ hmono
      rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · exact absurd (hlt_absurd hlt hbeg₁ hbeg₂) id
      · exact heq
      · exact absurd (hlt_absurd hgt hbeg₂ hbeg₁) id

private theorem simpleTrace_cpStackTokensLt {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
    (hstepAt : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    (n : Nat) (hn : n ≤ tr.length) :
    CpStackTokensLt (st n) (MultiProcess.cpStackAt tr n) := by
  induction n with
  | zero =>
    intro iid oc hoc
    simp [MultiProcess.cpStackAt] at hoc
  | succ n ih =>
    have hn' : n < tr.length := by omega
    obtain ⟨pre, hdrops, hstep⟩ := hstepAt n hn'
    obtain ⟨hleT, hleM, _⟩ := simpleStepM6_counters_le hstep
    have hprev := ih (by omega)
    have hltOfPrev : ∀ iid oc, oc ∈ MultiProcess.cpStackAt tr n iid →
        match oc with
        | .session tid => ∃ oid, oid < (st (n + 1)).nextTokenEvent ∧ tid = (oid, 0)
        | .modOuter m | .modInner m => m < (st (n + 1)).nextModToken := by
      intro iid oc hoc
      have h0 := hprev iid oc hoc
      cases oc with
      | session tid =>
        obtain ⟨oid, hlt, rfl⟩ := h0
        exact ⟨oid, Nat.lt_of_lt_of_le hlt (hdrops.2.1 ▸ hleT), rfl⟩
      | modOuter m => exact Nat.lt_of_lt_of_le h0 (hdrops.2.2.1 ▸ hleM)
      | modInner m => exact Nat.lt_of_lt_of_le h0 (hdrops.2.2.1 ▸ hleM)
    intro iid oc hoc
    rw [cpStackAt_succ, List.getElem?_eq_getElem hn'] at hoc
    dsimp only at hoc
    have hstepEv : Layered.Host.SimpleStepM6 pureM6Program (relied n) (dr n) pre (tr[n]'hn')
        (st (n + 1)) (dr (n + 1)) := hstep
    generalize hev : tr[n]'hn' = ev at hoc hstepEv
    unfold MultiProcess.cpStep at hoc
    split at hoc
    · exact hltOfPrev iid oc hoc
    · rcases ev with ⟨c, ret⟩
      dsimp only at hoc
      cases c with
      | session sc =>
        cases sc with
        | checkpoint j =>
          cases ret with
          | Ok tid =>
            simp only [List.mem_cons] at hoc
            rcases hoc with rfl | htail
            · obtain ⟨htid, hnext⟩ := simpleStepM6_checkpoint_ok hstepEv
              exact ⟨pre.nextTokenEvent, by omega, htid⟩
            · exact hltOfPrev iid oc htail
          | Err _ => exact hltOfPrev iid oc hoc
        | commitCheckpoint _ tid | rollbackCheckpoint _ tid =>
          cases ret with
          | Ok _ =>
            cases hst : MultiProcess.cpStackAt tr n iid with
            | nil => simp [hst] at hoc
            | cons hd tl =>
              rw [hst] at hoc
              cases hd with
              | session t =>
                dsimp only at hoc
                split at hoc
                · exact hltOfPrev iid oc (by rw [hst]; exact List.mem_cons_of_mem _ hoc)
                · exact hltOfPrev iid oc (by rw [hst]; exact hoc)
              | _ => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
          | Err _ => exact hltOfPrev iid oc hoc
        | _ => exact hltOfPrev iid oc hoc
      | beginModuleArtifact j arg =>
        cases ret with
        | Ok cp =>
          simp only [List.mem_cons] at hoc
          rcases hoc with rfl | rfl | htail
          · obtain ⟨hcp, hnext⟩ := simpleStepM6_beginMod_ok hstepEv; rw [hcp, hnext]; exact Nat.lt_succ_self _
          · obtain ⟨hcp, hnext⟩ := simpleStepM6_beginMod_ok hstepEv; rw [hcp, hnext]; exact Nat.lt_succ_self _
          · exact hltOfPrev iid oc htail
        | Err _ => exact hltOfPrev iid oc hoc
      | commitModuleArtifact _ cp _ _ =>
        cases hst : MultiProcess.cpStackAt tr n iid with
        | nil => simp [hst] at hoc
        | cons hd tl =>
          rw [hst] at hoc
          cases hd with
          | modInner a =>
            cases tl with
            | nil => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
            | cons hd2 tl2 =>
              cases hd2 with
              | modOuter b =>
                dsimp only at hoc
                split at hoc
                · exact hltOfPrev iid oc (by rw [hst]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hoc))
                · exact hltOfPrev iid oc (by rw [hst]; exact hoc)
              | _ => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
          | _ => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
      | rollbackModuleArtifact _ cp =>
        cases ret with
        | Ok _ =>
          cases hst : MultiProcess.cpStackAt tr n iid with
          | nil => simp [hst] at hoc
          | cons hd tl =>
            rw [hst] at hoc
            cases hd with
            | modInner a =>
              cases tl with
              | nil => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
              | cons hd2 tl2 =>
                cases hd2 with
                | modOuter b =>
                  dsimp only at hoc
                  split at hoc
                  · exact hltOfPrev iid oc (by rw [hst]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hoc))
                  · exact hltOfPrev iid oc (by rw [hst]; exact hoc)
                | _ => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
            | _ => exact hltOfPrev iid oc (by rw [hst]; exact hoc)
        | Err _ => exact hltOfPrev iid oc hoc
      | thaw _ _ => simp at hoc
      | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ =>
        cases ret with
        | Ok _ => simp at hoc
        | Err _ => exact hltOfPrev iid oc hoc
      | _ => exact hltOfPrev iid oc hoc

private theorem meaningMatchesStateM6_step {emitted : List (List UInt8)}
    {st post : Layered.Host.SimpleStateM6} {draws' : Draws} {mPre : InputId → HandleInterp}
    {k' : InputId → Model.KM} {g' : InputId → RepGhost}
    {cpStack' : InputId → List MultiProcess.OpenCheckpoint} {ctr' : InputId → Nat}
    {fm' : MultiProcess.FrozenId → Model.FrozenK} {fms' : MultiProcess.FrozenId → HandleInterp}
    (hms : MeaningMatchesStateM6 st mPre)
    (hnext : st.nextInputId ≤ post.nextInputId)
    (hsim : HostSimM6 emitted post draws' k' g' cpStack' ctr' fm' fms') :
    MeaningMatchesStateM6 post (fun iid => match post.inputs iid with
      | some inp => meaningOfInput inp | none => mPre iid) := by
  refine ⟨fun iid inp hinp => by simp [hinp],
    fun iid hle => by
      have hnone := (hsim.freshInputs iid hle).1
      simp only [hnone]
      exact hms.2.1 iid (hnext.trans hle),
    fun iid => ?_⟩
  cases hinp : post.inputs iid with
  | none =>
    simp only [hinp]; exact hms.2.2 iid
  | some inp =>
    simp only [hinp]
    have hlive := hsim.liveInv iid inp hinp
    cases hf : (k' iid).failed with
    | true =>
      simp only [hf, ↓reduceIte] at hlive
      exact meaningOfInput_base_packed hlive.packed
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hlive
      exact meaningOfInput_base_packed hlive.packed

private structure DagStepWitness where
  renAt : Model.Renaming
  kP : InputId → Model.KM
  gP : InputId → RepGhost
  cpP : InputId → List MultiProcess.OpenCheckpoint
  ctrP : InputId → Nat
  fmP : MultiProcess.FrozenId → Model.FrozenK
  fmsP : MultiProcess.FrozenId → HandleInterp

private def DagStepWitness.default : DagStepWitness where
  renAt := Model.Renaming.id
  kP := fun _ => Model.KM.init false
  gP := fun _ => ⟨fun _ => none, []⟩
  cpP := fun _ => []
  ctrP := fun _ => 0
  fmP := fun _ => Model.KM.init false
  fmsP := fun _ => defaultMeaning

private def kAtOf (kPost : Model.EventPos → InputId → Model.KM) (r j : Nat) (iid : InputId) :
    Model.KM :=
  match j with
  | 0 => Model.KM.init false
  | j' + 1 => kPost ⟨r, j'⟩ iid

/-- Per-site simulation invariant up to rank `R` used inside `dag_trace_sim`. -/
private def DagSiteOK (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F)
    (stOf : Nat → Nat → Layered.Host.SimpleStateM6) (drOf : Nat → Nat → Draws)
    (ms : Nat → Nat → InputId → HandleInterp)
    (ren : Model.EventPos → Model.Renaming)
    (kPost : Model.EventPos → InputId → Model.KM)
    (gPost : Model.EventPos → InputId → RepGhost)
    (cpStackPost : Model.EventPos → InputId → List MultiProcess.OpenCheckpoint)
    (ctrPost : Model.EventPos → InputId → Nat)
    (fmPost : Model.EventPos → MultiProcess.FrozenId → Model.FrozenK)
    (fmsPost : Model.EventPos → MultiProcess.FrozenId → HandleInterp)
    (k i : Nat) (tr : MultiProcess.Transcript) (hi : i < tr.length) : Prop :=
  let ev := tr[i]'hi
  let kPre := kAtOf kPost k i
  HostSimM6 (MultiProcess.emittedSections F) (stOf k (i + 1)) (drOf k (i + 1)) (kPost ⟨k, i⟩) (gPost ⟨k, i⟩)
    (cpStackPost ⟨k, i⟩) (ctrPost ⟨k, i⟩) (fmPost ⟨k, i⟩) (fmsPost ⟨k, i⟩) ∧
  (∀ iid, cpStackPost ⟨k, i⟩ iid = MultiProcess.cpStackAt tr (i + 1) iid) ∧
  (∀ iid, AcceptedSyncM6 (kPost ⟨k, i⟩ iid) (MultiProcess.settledDeclsState F W ms ren k (i + 1) iid)) ∧
  (∀ iid, ModelEventSimM6 tr ms k i iid ev (kPre iid) (kPost ⟨k, i⟩ iid)) ∧
  StepReadableM6 F W ms k i tr ev ∧
  MarksMatchTranscriptM6 tr (ms k) (gPost ⟨k, i⟩) (cpStackPost ⟨k, i⟩) (i + 1) ∧
  FrozensMatchTranscriptM6 F W ms ren k tr (stOf k (i + 1)) (fmPost ⟨k, i⟩) (fmsPost ⟨k, i⟩) (i + 1) ∧
  (∀ iid, (ev.input? ≠ some iid ∨ ¬ MultiProcess.IsRollbackAt tr i) →
    let sc := settledCount (MultiProcess.settledDeclsState F W ms ren k i iid).decls
    sc ≤ settledCount (MultiProcess.settledDeclsState F W ms ren k (i + 1) iid).decls ∧
    (kPre iid).toK.entries.take sc = (kPost ⟨k, i⟩ iid).toK.entries.take sc) ∧
  (∀ iidJ cpJ argJ provJ bytes h,
    ev = ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, h)⟩ →
    CertSection (MultiProcess.emittedSections F) (kPre iidJ)
      (MultiProcess.settledDeclsState F W ms ren k i iidJ) cpJ bytes h) ∧
  (∀ iidJ pathJ secs tc bytes,
    ev = ⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ →
    MultiProcess.UsedSnapshotWrite W k i →
    CertSnapshot (MultiProcess.emittedSections F) (kPre iidJ) (ms k i iidJ)
      (MultiProcess.settledDeclsState F W ms ren k i iidJ) bytes secs tc) ∧
  MeaningMatchesStateM6 (stOf k (i + 1)) (ms k (i + 1))

private theorem dagSiteOK_congr {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {stOf : Nat → Nat → Layered.Host.SimpleStateM6} {drOf : Nat → Nat → Draws}
    {ms : Nat → Nat → InputId → HandleInterp}
    {ren₁ ren₂ : Model.EventPos → Model.Renaming}
    {kPost₁ kPost₂ : Model.EventPos → InputId → Model.KM}
    {gPost₁ gPost₂ : Model.EventPos → InputId → RepGhost}
    {cpStackPost₁ cpStackPost₂ : Model.EventPos → InputId → List MultiProcess.OpenCheckpoint}
    {ctrPost₁ ctrPost₂ : Model.EventPos → InputId → Nat}
    {fmPost₁ fmPost₂ : Model.EventPos → MultiProcess.FrozenId → Model.FrozenK}
    {fmsPost₁ fmsPost₂ : Model.EventPos → MultiProcess.FrozenId → HandleInterp}
    {k i : Nat} {tr : MultiProcess.Transcript} {hi : i < tr.length}
    (hrenCur : ren₁ ⟨k, i⟩ = ren₂ ⟨k, i⟩)
    (hrenLt : ∀ t, W.lt t ⟨k, i⟩ → ren₁ t = ren₂ t)
    (hkPre : kAtOf kPost₁ k i = kAtOf kPost₂ k i)
    (hkPost : kPost₁ ⟨k, i⟩ = kPost₂ ⟨k, i⟩)
    (hgPost : gPost₁ ⟨k, i⟩ = gPost₂ ⟨k, i⟩)
    (hcpPost : cpStackPost₁ ⟨k, i⟩ = cpStackPost₂ ⟨k, i⟩)
    (hctrPost : ctrPost₁ ⟨k, i⟩ = ctrPost₂ ⟨k, i⟩)
    (hfmPost : fmPost₁ ⟨k, i⟩ = fmPost₂ ⟨k, i⟩)
    (hfmsPost : fmsPost₁ ⟨k, i⟩ = fmsPost₂ ⟨k, i⟩)
    (h : DagSiteOK F W stOf drOf ms ren₁ kPost₁ gPost₁ cpStackPost₁ ctrPost₁ fmPost₁ fmsPost₁ k i tr hi) :
    DagSiteOK F W stOf drOf ms ren₂ kPost₂ gPost₂ cpStackPost₂ ctrPost₂ fmPost₂ fmsPost₂ k i tr hi := by
  have haccI : ∀ iid, MultiProcess.settledDeclsState F W ms ren₁ k i iid = MultiProcess.settledDeclsState F W ms ren₂ k i iid :=
    fun iid => acceptedDagState_congr_lt ⟨k, i⟩ iid hrenLt
  have haccS : ∀ iid, MultiProcess.settledDeclsState F W ms ren₁ k (i + 1) iid = MultiProcess.settledDeclsState F W ms ren₂ k (i + 1) iid :=
    fun iid => acceptedDagState_succ_congr hrenCur hrenLt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5, ?_, ?_, ?_, ?_, ?_, h11⟩
  · rwa [← hkPost, ← hgPost, ← hcpPost, ← hctrPost, ← hfmPost, ← hfmsPost]
  · intro iid; rw [← hcpPost]; exact h2 iid
  · intro iid; rw [← hkPost, ← haccS iid]; exact h3 iid
  · intro iid; rw [← hkPre, ← hkPost]; exact h4 iid
  · rwa [← hgPost, ← hcpPost]
  · intro fid fr hfr
    obtain ⟨j, hj, iidF, htrJ, hfmsJ, hsyncJ⟩ := h7 fid fr hfr
    have haccJ : MultiProcess.settledDeclsState F W ms ren₁ k j iidF = MultiProcess.settledDeclsState F W ms ren₂ k j iidF := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hltJ | rfl
      · exact acceptedDagState_congr_lt ⟨k, j⟩ iidF fun t ht =>
          hrenLt t (Nat.lt_trans ht (W.runMono k j i hltJ))
      · exact haccI iidF
    refine ⟨j, hj, iidF, htrJ, ?_, ?_⟩
    · rw [← hfmsPost]; exact hfmsJ
    · rw [← hfmPost, ← haccJ]; exact hsyncJ
  · intro iid hcond; rw [← hkPre, ← hkPost, ← haccI iid, ← haccS iid]; exact h8 iid hcond
  · intro iidJ cpJ argJ provJ bytes hh heq; rw [← hkPre, ← haccI iidJ]; exact h9 iidJ cpJ argJ provJ bytes hh heq
  · intro iidJ pathJ secs tc bytes heq hrel; rw [← hkPre, ← haccI iidJ]; exact h10 iidJ pathJ secs tc bytes heq hrel

/-- Strong-induction DAG trace simulation along `W.rank` (up to `maxRankOf F W`) over
`SimpleSystem.RunsOf pureM6Program F W`: either `F` exhibits an explicit BLAKE3 collision,
or there exist handle meanings `ms`, import renamings `importRen`, and per-site `KM` states
satisfying `ReadableDag` and `DagTraceSimAt` on every process in `F`. -/
theorem dag_trace_sim {F : List MultiProcess.Transcript} (W : MultiProcess.ArtifactProvenance F)
    (laws : StdLibraryLaws)
    (hruns : Layered.Host.SimpleSystem.RunsOf pureM6Program F W) :
    MultiProcess.HasBlake3Collision F ∨
    ∃ (ms : Nat → Nat → InputId → HandleInterp)
      (importRen : Model.EventPos → Model.Renaming)
      (kAt : Nat → Nat → InputId → Model.KM),
      MultiProcess.ValidFamilyInterp F W ms ∧
      ∀ (k : Nat) (tr : MultiProcess.Transcript), F[k]? = some tr → DagTraceSimAt F W ms importRen kAt k tr := by
  by_cases hnc : Model.NoHashCollision MultiProcess.blake3 (MultiProcess.emittedSections F)
  · right
    have hrunOpt : ∀ k : Nat, ∃ p : (Nat → Layered.Host.SimpleStateM6) × (Nat → Draws),
        ∀ tr, F[k]? = some tr →
          p.1 0 = Layered.Host.SimpleStateM6.empty ∧
          p.2 0 = [] ∧
          (∀ t (ht : t < tr.length),
            ∃ pre : Layered.Host.SimpleStateM6,
              (p.1 t).AfterCallerOps pre ∧
              Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k t) (p.2 t) pre (tr[t]'ht)
                (p.1 (t + 1)) (p.2 (t + 1))) ∧
          (∀ t, tr.length ≤ t → p.1 t = p.1 tr.length) := by
      intro k
      cases hFk : F[k]? with
      | none => exact ⟨(fun _ => Layered.Host.SimpleStateM6.empty, fun _ => []), fun _ h => by cases h⟩
      | some tr =>
        obtain ⟨st, dr, h0, hd0, hst, hfr⟩ := simpleStepsM6_trace (hruns k tr hFk)
        exact ⟨(st, dr), fun tr' h' => by
          obtain rfl : tr = tr' := Option.some.inj h'
          refine ⟨h0, hd0, fun t ht => ?_, hfr⟩
          simpa using hst t ht⟩
    let stOf : Nat → Nat → Layered.Host.SimpleStateM6 := fun k => (Classical.choose (hrunOpt k)).1
    let drOf : Nat → Nat → Draws := fun k => (Classical.choose (hrunOpt k)).2
    have hrunSpec : ∀ k tr, F[k]? = some tr →
        stOf k 0 = Layered.Host.SimpleStateM6.empty ∧
        drOf k 0 = [] ∧
        (∀ t (ht : t < tr.length),
          ∃ pre : Layered.Host.SimpleStateM6,
            (stOf k t).AfterCallerOps pre ∧
            Layered.Host.SimpleStepM6 pureM6Program (MultiProcess.UsedSnapshotWrite W k t) (drOf k t) pre (tr[t]'ht)
              (stOf k (t + 1)) (drOf k (t + 1))) ∧
        (∀ t, tr.length ≤ t → stOf k t = stOf k tr.length) :=
      fun k tr hFk => Classical.choose_spec (hrunOpt k) tr hFk
    let ms : Nat → Nat → InputId → HandleInterp :=
      fun k i iid => meaningAtM6 (stOf k) i iid
    have hms0 : ∀ k tr, F[k]? = some tr → MeaningMatchesStateM6 (stOf k 0) (ms k 0) := by
      intro k tr hFk
      rw [(hrunSpec k tr hFk).1]
      exact ⟨fun _ _ h => by simp [Layered.Host.SimpleStateM6.empty] at h, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    have hmsStepEq : ∀ k i,
        ms k (i + 1) = fun iid => match (stOf k (i + 1)).inputs iid with
          | some inp => meaningOfInput inp | none => ms k i iid := by
      intro k i; funext iid; rfl
    -- Rank induction up to `R`: construct step witnesses for every site with `W.rank ⟨k, i⟩ < R`.
    have hrankInd : ∀ R : Nat,
        ∃ (ren : Model.EventPos → Model.Renaming)
          (kPost : Model.EventPos → InputId → Model.KM)
          (gPost : Model.EventPos → InputId → RepGhost)
          (cpStackPost : Model.EventPos → InputId → List MultiProcess.OpenCheckpoint)
          (ctrPost : Model.EventPos → InputId → Nat)
          (fmPost : Model.EventPos → MultiProcess.FrozenId → Model.FrozenK)
          (fmsPost : Model.EventPos → MultiProcess.FrozenId → HandleInterp),
          ∀ k tr, F[k]? = some tr → ∀ i (hi : i < tr.length),
            W.rank ⟨k, i⟩ < R →
            DagSiteOK F W stOf drOf ms ren kPost gPost cpStackPost ctrPost fmPost fmsPost k i tr hi := by
      intro R
      induction R with
      | zero =>
        exact ⟨fun _ => Model.Renaming.id, fun _ _ => Model.KM.init false,
          fun _ _ => ⟨fun _ => none, []⟩, fun _ _ => [], fun _ _ => 0,
          fun _ _ => Model.KM.init false, fun _ _ => defaultMeaning,
          fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
      | succ R ih =>
        obtain ⟨ren, kPost, gPost, cpStackPost, ctrPost, fmPost, fmsPost, hOK⟩ := ih
        have hstepAt : ∀ s : Model.EventPos,
            ∃ w : DagStepWitness,
              ∀ tr (hFk : F[s.run]? = some tr) (hi : s.step < tr.length),
                W.rank s = R →
                let renS := fun x => if x = s then w.renAt else ren x
                let kPostS := fun x => if x = s then w.kP else kPost x
                let gPostS := fun x => if x = s then w.gP else gPost x
                let cpPostS := fun x => if x = s then w.cpP else cpStackPost x
                let ctrPostS := fun x => if x = s then w.ctrP else ctrPost x
                let fmPostS := fun x => if x = s then w.fmP else fmPost x
                let fmsPostS := fun x => if x = s then w.fmsP else fmsPost x
                DagSiteOK F W stOf drOf ms renS kPostS gPostS cpPostS ctrPostS fmPostS fmsPostS
                  s.run s.step tr hi := by
          intro s
          by_cases hR : W.rank s = R
          · cases hFk : F[s.run]? with
            | none =>
              exact ⟨DagStepWitness.default, fun _ h => by cases h⟩
            | some tr =>
              by_cases hi : s.step < tr.length
              · obtain ⟨hst0, hdr0, hstepS, _⟩ := hrunSpec s.run tr hFk
                obtain ⟨pre, hdrops, hstep⟩ := hstepS s.step hi
                -- Assemble `CertReg` at `s` from `hOK` on all strictly lower-ranked sites.
                have hreg : CertReg F W ms ren (kAtOf kPost) s := by
                  refine ⟨?_, ?_⟩
                  · intro t trJ iidJ cpJ argJ provJ bytes hh hlt hFt hevT
                    have hltR : W.rank t < R := by rw [← hR]; exact hlt
                    have htLen : t.step < trJ.length := (List.getElem?_eq_some_iff.mp hevT).1
                    have hT := hOK t.run trJ hFt t.step htLen hltR
                    have hevEq : trJ[t.step]'htLen = ⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hh)⟩ :=
                      Option.some.inj ((List.getElem?_eq_getElem htLen).symm.trans hevT)
                    exact hT.2.2.2.2.2.2.2.2.1 iidJ cpJ argJ provJ bytes hh hevEq
                  · intro t trJ iidJ pathJ secs tc bytes hlt hFt hevT hrel
                    have hltR : W.rank t < R := by rw [← hR]; exact hlt
                    have htLen : t.step < trJ.length := (List.getElem?_eq_some_iff.mp hevT).1
                    have hT := hOK t.run trJ hFt t.step htLen hltR
                    have hevEq : trJ[t.step]'htLen = ⟨.writeBootstrap iidJ pathJ secs tc, .Ok bytes⟩ :=
                      Option.some.inj ((List.getElem?_eq_getElem htLen).symm.trans hevT)
                    exact hT.2.2.2.2.2.2.2.2.2.1 iidJ pathJ secs tc bytes hevEq hrel
                -- Assemble pre-state invariants at `(s.run, s.step)` (either `0` or from `s.step - 1`).
                have hpre : ∃ (gPre : InputId → RepGhost) (cpPre : InputId → List MultiProcess.OpenCheckpoint)
                    (ctrPre : InputId → Nat) (fmPre : MultiProcess.FrozenId → Model.FrozenK)
                    (fmsPre : MultiProcess.FrozenId → HandleInterp),
                    HostSimM6 (MultiProcess.emittedSections F) (stOf s.run s.step) (drOf s.run s.step)
                      (kAtOf kPost s.run s.step) gPre cpPre ctrPre fmPre fmsPre ∧
                    MeaningMatchesStateM6 (stOf s.run s.step) (ms s.run s.step) ∧
                    (∀ iid, AcceptedSyncM6 (kAtOf kPost s.run s.step iid)
                      (MultiProcess.settledDeclsState F W ms ren s.run s.step iid)) ∧
                    (∀ iid, cpPre iid = MultiProcess.cpStackAt tr s.step iid) ∧
                    MarksMatchTranscriptM6 tr (ms s.run) gPre cpPre s.step ∧
                    FrozensMatchTranscriptM6 F W ms ren s.run tr
                      (stOf s.run s.step) fmPre fmsPre s.step := by
                  rcases s with ⟨k, i⟩
                  cases i with
                  | zero =>
                    refine ⟨fun _ => ⟨fun _ => none, []⟩, fun _ => [], fun _ => 0,
                      fun _ => Model.KM.init false, fun _ => defaultMeaning,
                      by rw [hst0, hdr0]; exact hostSimM6_empty _, hms0 k tr hFk, fun _ => ?_,
                      fun _ => rfl, fun _ _ _ hm => by simp at hm,
                      fun _ _ hf => by rw [hst0] at hf; simp [Layered.Host.SimpleStateM6.empty] at hf⟩
                    rw [MultiProcess.settledDeclsState]; exact acceptedSyncM6_init
                  | succ i' =>
                    have hltPrev : W.rank ⟨k, i'⟩ < R := by
                      rw [← hR]; exact W.rankStep k i'
                    have hprev := hOK k tr hFk i' (Nat.lt_of_succ_lt hi) hltPrev
                    exact ⟨gPost ⟨k, i'⟩, cpStackPost ⟨k, i'⟩, ctrPost ⟨k, i'⟩,
                      fmPost ⟨k, i'⟩, fmsPost ⟨k, i'⟩,
                      hprev.1, hprev.2.2.2.2.2.2.2.2.2.2, hprev.2.2.1, hprev.2.1,
                      hprev.2.2.2.2.2.1, hprev.2.2.2.2.2.2.1⟩
                obtain ⟨gPre, cpPre, ctrPre, fmPre, fmsPre, hsimSt, hmsSt, hsyncPre, hcpPre, hmkPre, hfrSt⟩ := hpre
                have hsimPre := hostSimM6_afterCallerOps hdrops hsimSt
                have hmsPre := meaningMatchesStateM6_afterCallerOps hdrops hmsSt
                have hfrPre := frozensMatchTranscriptM6_afterCallerOps hdrops hfrSt
                have huniqF : ∀ fid j₁ j₂ iidF₁ iidF₂, j₁ < s.step → j₂ < s.step →
                    tr[j₁]? = some (⟨.freeze iidF₁, .Ok fid⟩ : MultiProcess.Event) →
                    tr[j₂]? = some (⟨.freeze iidF₂, .Ok fid⟩ : MultiProcess.Event) → j₁ = j₂ ∧ iidF₁ = iidF₂ :=
                  fun _ _ _ _ _ _ _ h₁ h₂ => simpleTrace_freeze_unique hstepS h₁ h₂
                have huniqRoll : ∀ j₁ j₂ iid, (tr[s.step]'hi).input? = some iid →
                    MultiProcess.RollsBackTo tr s.step j₁ → MultiProcess.RollsBackTo tr s.step j₂ → j₁ = j₂ :=
                  fun _ _ _ _ h₁ h₂ => simpleTrace_rollback_unique hstepS h₁ h₂
                have hltPre : CpStackTokensLt pre cpPre := by
                  intro iid oc hoc
                  rw [hcpPre iid] at hoc
                  have h0 := simpleTrace_cpStackTokensLt hstepS s.step (Nat.le_of_lt hi) iid oc hoc
                  cases oc with
                  | session tid =>
                    obtain ⟨oid, hlt, rfl⟩ := h0
                    exact ⟨oid, hdrops.2.1 ▸ hlt, rfl⟩
                  | modOuter m => exact hdrops.2.2.1 ▸ h0
                  | modInner m => exact hdrops.2.2.1 ▸ h0
                obtain ⟨renAt, kP, gP, cpP, ctrP, fmP, fmsP,
                    hsimP, hcpP, hsyncP, hmesP, hreadP, hmkP, hfrP, hsettleP, hsecP, hsnapP⟩ :=
                  dag_step_simple laws hFk (List.getElem?_eq_getElem hi) hstep hnc hsimPre hmsPre
                    (hmsStepEq s.run s.step) hsyncPre hcpPre hmkPre hfrPre hreg huniqF huniqRoll hltPre
                have hnextLe : pre.nextInputId ≤ (stOf s.run (s.step + 1)).nextInputId :=
                  simpleStepM6_nextInputId_le hstep
                have hmsP : MeaningMatchesStateM6 (stOf s.run (s.step + 1)) (ms s.run (s.step + 1)) := by
                  rw [hmsStepEq s.run s.step]
                  exact meaningMatchesStateM6_step hmsPre hnextLe hsimP
                have hcpStackS : ∀ iid, cpP iid = MultiProcess.cpStackAt tr (s.step + 1) iid := by
                  intro iid
                  rw [hcpP iid, hcpPre iid, cpStackAt_succ, List.getElem?_eq_getElem hi]
                refine ⟨⟨renAt, kP, gP, cpP, ctrP, fmP, fmsP⟩, fun tr' hFk' hi' _ => ?_⟩
                obtain rfl : tr = tr' := Option.some.inj hFk'
                have hkPreEq : kAtOf (fun x => if x = s then kP else kPost x) s.run s.step =
                    kAtOf kPost s.run s.step := by
                  rcases s with ⟨k, i⟩
                  cases i with
                  | zero => rfl
                  | succ i' =>
                    have hne : (⟨k, i'⟩ : Model.EventPos) ≠ ⟨k, i' + 1⟩ := by
                      intro h; have := congrArg Model.EventPos.step h; exact Nat.ne_of_lt (Nat.lt_succ_self i') this
                    funext iid
                    simp [kAtOf, hne]
                have haccIEq : ∀ iid,
                    MultiProcess.settledDeclsState F W ms (fun x => if x = s then renAt else ren x) s.run s.step iid =
                    MultiProcess.settledDeclsState F W ms ren s.run s.step iid := by
                  intro iid
                  refine acceptedDagState_congr_lt s iid fun t hlt => ?_
                  have hne : t ≠ s := fun h => by subst h; exact Nat.lt_irrefl _ hlt
                  simp [hne]
                have hrenEqS : (fun x => if x = s then renAt else ren x) =
                    (fun x => if x = ⟨s.run, s.step⟩ then renAt else ren x) := by
                  cases s; rfl
                refine ⟨by simpa using hsimP, by simpa using hcpStackS, by simpa [hrenEqS] using hsyncP,
                  ?_, hreadP, by simpa using hmkP, by simpa [hrenEqS] using hfrP, ?_, ?_, ?_, hmsP⟩
                · intro iid; simp only [ite_true, hkPreEq]; exact hmesP iid
                · intro iid hcond
                  simp only [ite_true, hkPreEq, haccIEq iid, hrenEqS]
                  exact hsettleP iid hcond
                · intro iidJ cpJ argJ provJ bytes hh heq
                  rw [hkPreEq, haccIEq iidJ]; exact hsecP iidJ cpJ argJ provJ bytes hh heq
                · intro iidJ pathJ secs tc bytes heq hrel
                  rw [hkPreEq, haccIEq iidJ]; exact hsnapP iidJ pathJ secs tc bytes heq hrel
              · exact ⟨DagStepWitness.default, fun tr' hFk' hi' _ => by
                  obtain rfl : tr = tr' := Option.some.inj hFk'
                  exact absurd hi' hi⟩
          · exact ⟨DagStepWitness.default, fun _ _ _ hR' => absurd hR' hR⟩
        -- Stitch the new rank-`R` layer on top of the `< R` functions using a single `pick`.
        let pick : Model.EventPos → DagStepWitness := fun s => Classical.choose (hstepAt s)
        let ren' : Model.EventPos → Model.Renaming := fun s =>
          if W.rank s < R then ren s else if W.rank s = R then (pick s).renAt else Model.Renaming.id
        let kPost' : Model.EventPos → InputId → Model.KM := fun s =>
          if W.rank s < R then kPost s else if W.rank s = R then (pick s).kP else fun _ => Model.KM.init false
        let gPost' : Model.EventPos → InputId → RepGhost := fun s =>
          if W.rank s < R then gPost s else if W.rank s = R then (pick s).gP else fun _ => ⟨fun _ => none, []⟩
        let cpPost' : Model.EventPos → InputId → List MultiProcess.OpenCheckpoint := fun s =>
          if W.rank s < R then cpStackPost s else if W.rank s = R then (pick s).cpP else fun _ => []
        let ctrPost' : Model.EventPos → InputId → Nat := fun s =>
          if W.rank s < R then ctrPost s else if W.rank s = R then (pick s).ctrP else fun _ => 0
        let fmPost' : Model.EventPos → MultiProcess.FrozenId → Model.FrozenK := fun s =>
          if W.rank s < R then fmPost s else if W.rank s = R then (pick s).fmP else fun _ => Model.KM.init false
        let fmsPost' : Model.EventPos → MultiProcess.FrozenId → HandleInterp := fun s =>
          if W.rank s < R then fmsPost s else if W.rank s = R then (pick s).fmsP else fun _ => defaultMeaning
        refine ⟨ren', kPost', gPost', cpPost', ctrPost', fmPost', fmsPost', ?_⟩
        intro k tr hFk i hi hltSucc
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hltSucc) with hlt | hEq
        · refine dagSiteOK_congr
            (by simp only [ren', hlt, ↓reduceIte])
            (fun t ht => by simp only [ren', Nat.lt_trans ht hlt, ↓reduceIte])
            ?_
            (by simp only [kPost', hlt, ↓reduceIte]) (by simp only [gPost', hlt, ↓reduceIte])
            (by simp only [cpPost', hlt, ↓reduceIte]) (by simp only [ctrPost', hlt, ↓reduceIte])
            (by simp only [fmPost', hlt, ↓reduceIte]) (by simp only [fmsPost', hlt, ↓reduceIte])
            (hOK k tr hFk i hi hlt)
          cases i with
          | zero => rfl
          | succ i' =>
            have hlt' : W.rank ⟨k, i'⟩ < R := Nat.lt_trans (W.rankStep k i') hlt
            funext iid; simp only [kAtOf, kPost', hlt', ↓reduceIte]
        · have hspec := Classical.choose_spec (hstepAt ⟨k, i⟩) tr hFk hi hEq
          refine dagSiteOK_congr
            (by simp only [ren', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (fun t ht => by
              have htR : W.rank t < R := hEq ▸ ht
              have hne : t ≠ ⟨k, i⟩ := fun h => by subst h; exact Nat.lt_irrefl _ ht
              simp only [ren', htR, hne, ↓reduceIte])
            ?_
            (by simp only [kPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [gPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [cpPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [ctrPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [fmPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            (by simp only [fmsPost', hEq, Nat.lt_irrefl, ↓reduceIte, pick])
            hspec
          cases i with
          | zero => rfl
          | succ i' =>
            have hlt' : W.rank ⟨k, i'⟩ < R := hEq ▸ W.rankStep k i'
            have hne : (⟨k, i'⟩ : Model.EventPos) ≠ ⟨k, i' + 1⟩ := by
              intro h; have := congrArg Model.EventPos.step h; exact Nat.ne_of_lt (Nat.lt_succ_self i') this
            funext iid; simp only [kAtOf, kPost', hlt', hne, ↓reduceIte]
    obtain ⟨Rmax, hRmax⟩ := maxRankOf F W
    obtain ⟨ren, kPost, gPost, cpStackPost, ctrPost, fmPost, fmsPost, hOK⟩ := hrankInd Rmax
    have hSiteAll : ∀ k tr, F[k]? = some tr → ∀ i (hi : i < tr.length),
        DagSiteOK F W stOf drOf ms ren kPost gPost cpStackPost ctrPost fmPost fmsPost k i tr hi :=
      fun k tr hFk i hi => hOK k tr hFk i hi (hRmax k tr hFk i hi)
    refine ⟨ms, ren, kAtOf kPost, ?_, ?_⟩
    · -- `ReadableDag F W ms`
      refine ⟨?_, ?_, ?_⟩
      · intro k tr hFk
        obtain ⟨hst0, _, _, hfr⟩ := hrunSpec k tr hFk
        have hmsLe : ∀ i ≤ tr.length, MeaningMatchesStateM6 (stOf k i) (ms k i) := by
          intro i hi
          cases i with
          | zero => exact hms0 k tr hFk
          | succ i' => exact (hSiteAll k tr hFk i' (Nat.lt_of_succ_le hi)).2.2.2.2.2.2.2.2.2.2
        have hbase : ∀ i iid, (ms k i iid).name 0#u32 = some .anonymous ∧
            (ms k i iid).level 0#u32 = some .zero := by
          intro i iid
          by_cases hi : i ≤ tr.length
          · exact (hmsLe i hi).2.2 iid
          · have hgt : tr.length ≤ i := by omega
            clear hi
            induction i, hgt using Nat.le_induction with
            | base => exact (hmsLe tr.length le_rfl).2.2 iid
            | succ m hm ih =>
              have hstEq : stOf k (m + 1) = stOf k tr.length := hfr (m + 1) (by omega)
              cases hinp : (stOf k tr.length).inputs iid with
              | none =>
                simp only [ms, meaningAtM6, hstEq, hinp]; exact ih
              | some inp =>
                simp only [ms, meaningAtM6, hstEq, hinp]
                rw [← (hmsLe tr.length le_rfl).1 iid inp hinp]
                exact (hmsLe tr.length le_rfl).2.2 iid
        have hstepAtI : ∀ i ev, tr[i]? = some ev →
            ∃ hi : i < tr.length, ev = tr[i]'hi ∧ StepReadableM6 F W ms k i tr ev := by
          intro i ev hev
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hev
          exact ⟨hi, rfl, (hSiteAll k tr hFk i hi).2.2.2.2.1⟩
        exact ⟨hbase,
          fun i c r hev => (hstepAtI i _ hev).2.2.built c r rfl,
          fun i c r hev => (hstepAtI i _ hev).2.2.inspected c r rfl,
          fun i iid op n hev hop => (hstepAtI i _ hev).2.2.named iid op n rfl hop,
          fun i ev iid hev hno => (hstepAtI i ev hev).2.2.kept iid hno,
          fun i ev iid hev hne => (hstepAtI i ev hev).2.2.otherInput iid hne,
          fun i j ev iid hev hinp hroll => (hstepAtI i ev hev).2.2.restored j iid hinp hroll,
          fun i iid raw hev => (hstepAtI i _ hev).2.2.declared iid raw rfl⟩
      · intro k i j tr fid threads iidF iid' hFk hj hfr hth
        obtain ⟨hi, hEq⟩ := List.getElem?_eq_some_iff.mp hth
        exact (hSiteAll k tr hFk i hi).2.2.2.2.1.thawInherits j fid threads iidF iid' hEq hj hfr
      · intro k i trK ev bytes secsL secsW tcL tcW threads iid' t trJ iidJ pathJ
          hFk hev hlb hsrc hFt hwb
        obtain ⟨hi, hEq⟩ := List.getElem?_eq_some_iff.mp hev
        exact (hSiteAll k trK hFk i hi).2.2.2.2.1.loadInherits bytes secsL secsW tcL tcW threads iid'
          t trJ iidJ pathJ (hEq ▸ hlb) hsrc hFt hwb
    · -- `DagTraceSimAt F W ms ren (kAtOf kPost) k tr`
      intro k tr hFk
      obtain ⟨hst0, _, hstepS, _⟩ := hrunSpec k tr hFk
      refine ⟨fun _ => rfl, simpleTrace_no_alloc_after_use hst0 hstepS, ?_⟩
      intro i iid hi
      have hModelAndSync : Model.KM.Inv (kAtOf kPost k i iid) ∧
          QuotEqNameM6 (kAtOf kPost k i iid) ∧
          Model.ArtifactsCertified (Model.secOfHashFrom MultiProcess.blake3 (MultiProcess.emittedSections F)) (kAtOf kPost k i iid) ∧
          AcceptedSyncM6 (kAtOf kPost k i iid) (MultiProcess.settledDeclsState F W ms ren k i iid) := by
        cases i with
        | zero =>
          refine ⟨Model.KM.inv_init false, QuotEqNameM6.init false,
            Model.ArtifactsCertified.of_init _ false, ?_⟩
          rw [MultiProcess.settledDeclsState]; exact acceptedSyncM6_init
        | succ i' =>
          have hS := hSiteAll k tr hFk i' (by omega)
          obtain ⟨hI, hQ, hC⟩ := hS.1.allModelInv iid
          exact ⟨hI, hQ, hC, hS.2.2.1 iid⟩
      refine ⟨hModelAndSync.1, hModelAndSync.2.1, hModelAndSync.2.2.1, hModelAndSync.2.2.2, ?_, ?_⟩
      · intro ev hev
        obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hev
        exact (hSiteAll k tr hFk i hi').2.2.2.1 iid
      · intro i₀ hle hnr
        clear hModelAndSync
        induction i, hle using Nat.le_induction with
        | base => exact ⟨le_rfl, rfl⟩
        | succ t hlt ih =>
          have htLen : t < tr.length := by omega
          obtain ⟨hscale, htakeEq⟩ := ih (by omega)
            (fun kk ev hk1 hk2 => hnr kk ev hk1 (by omega))
          have hevT : tr[t]? = some (tr[t]'htLen) := List.getElem?_eq_getElem htLen
          have hcond : (tr[t]'htLen).input? ≠ some iid ∨ ¬ MultiProcess.IsRollbackAt tr t := by
            by_cases hinp : (tr[t]'htLen).input? = some iid
            · exact .inr (hnr t _ hlt (Nat.lt_succ_self t) hevT hinp)
            · exact .inl hinp
          obtain ⟨hstepSc, hstepTake⟩ := (hSiteAll k tr hFk t htLen).2.2.2.2.2.2.2.1 iid hcond
          refine ⟨hscale.trans hstepSc, ?_⟩
          have hTakeComp := congrArg (List.take (settledCount (MultiProcess.settledDeclsState F W ms ren k i₀ iid).decls)) hstepTake
          simp only [List.take_take, Nat.min_eq_left hscale] at hTakeComp
          exact htakeEq.trans hTakeComp
  · exact .inl ((hasBlake3CollisionM6_iff_not_noHashCollision F).mpr hnc)

/-! ### 6. M6d per-part consistency & top-level `kernel_sound_multi_process_assembled` -/

private theorem canonicalQuotTypeAt_fam_mem {qk : Model.QuotKind} {fam mkName eqName : Model.Name}
    {ps : List Model.Name} (hne : qk ≠ .type) (hlen : ps.length = Model.quotArity qk) :
    fam ∈ (Model.canonicalQuotTypeAt qk fam mkName eqName ps).mentions := by
  cases qk with
  | type => exact absurd rfl hne
  | ctor =>
    match ps, hlen with
    | [u], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | lift =>
    match ps, hlen with
    | [u, v], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | ind =>
    match ps, hlen with
    | [u], _ => simp [Model.canonicalQuotTypeAt, Model.Term.mentions]

private theorem decl_is_quot_type_of_row {before : List Model.Entry} {d : Model.Decl}
    {rs : List Model.Row} {r : Model.Row} {fam eqName : Model.Name}
    (hrows : Model.RowsOf before d rs) (hr : r ∈ rs)
    (hk : r.kind = .quotient .type fam eqName) :
    ∃ s, d = .quotient s .type := by
  cases d with
  | quotient s qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
    simp only [Model.Kind.quotient.injEq] at hk
    exact ⟨s, by rw [hk.1]⟩
  | «inductive» np types =>
    dsimp only [Model.RowsOf] at hrows
    exact absurd hk (Model.BlockRows.not_quotient hrows r hr .type fam eqName)
  | «axiom» s u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | definition s v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | «theorem» s v =>
    obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | «opaque» s v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hr; simp at hr; subst hr; cases hk
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    cases hk

private theorem decl_is_ind_type_of_former {es : List Model.Entry}
    (h : Model.Inv ⟨es, List.nil, false⟩)
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {k : Nat} (hk_lt : k < es.length) {r : Model.Row}
    (hrE : r ∈ (es[k]).rows) (hrL : r ∈ Model.logical es)
    {np ni nst : Nat} {ctors all : List Model.Name} {rec refl : Bool} {res idx : Model.ULevel}
    (hkind : r.kind = .former np ni ctors rec refl nst all res idx) :
    ∃ ps types t, (es[k]).decl = .inductive ps types ∧ t ∈ types ∧ t.sig.name = r.name := by
  have hrows := h.rows k _ (List.getElem?_eq_getElem hk_lt)
  have hsafe_r : r.unsafeFlag = false ∧ r.partialFlag = false := by
    have hf := (List.mem_filter.mp hrL).2
    revert hf; cases r.unsafeFlag <;> cases r.partialFlag <;> simp
  have hsafe_e : Decl.safe (es[k]).decl = true :=
    Leap.Statement.entry_safe_of_safe_row hrows hrE hsafe_r
  have hmem_d : (es[k]).decl ∈ es.map (·.decl) := List.mem_map_of_mem (List.getElem_mem hk_lt)
  have hkindOK := hR.kinds _ hmem_d hsafe_e
  generalize hd : (es[k]).decl = d at hrows hsafe_e hkindOK
  cases d with
  | «inductive» ps types =>
    dsimp only [Model.RowsOf] at hrows
    have hnonrec : ∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T := by
      intro _ _ _ _ _ _ _ heq; rw [hkind] at heq; cases heq
    obtain ⟨t, ht, hname⟩ := Model.BlockRows.nonRec_primary hrows r hrE hnonrec
    rcases hname with hname | ⟨c, hc, hname⟩
    · exact ⟨ps, types, t, rfl, ht, hname.symm⟩
    · exfalso
      obtain ⟨ι, η, hs, _, _, htypes, _⟩ := hkindOK
      obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨_, _, _, hclen, hctors⟩ := htypes ⟨ti, hti⟩
      obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
      have hcoord := (hctors ⟨ci, hci⟩).1
      change P.ρ.coord (types[ti].ctors[ci]).sig.name = some (.ctor η _ _) at hcoord
      rw [← hname] at hcoord
      obtain ⟨_, _, _, hctor⟩ := P.denotes.ctorKind r (hP ▸ hrL) η _ _ hcoord
      rw [hkind] at hctor; cases hctor
  | «axiom» s u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | definition s v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | «theorem» s v =>
    obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | «opaque» s v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
    · obtain ⟨_, _, _, _, hrs⟩ := hrows; rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | quotient s qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hrE; simp at hrE; subst hrE; cases hkind
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hrE
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrE
    cases hkind

private theorem owner_mem_of_nonInd_ref_m6 {es : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    (hdep : MultiProcess.DependencyClosed (es.map (·.decl)) ds')
    (hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl))
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {j k : Nat} (hj : j < es.length) (hk : k < es.length)
    (hds₀ : (es[j]).decl ∈ ds') (hsafe₀ : Decl.safe (es[j]).decl = true)
    (hnotInd : ∀ np types, (es[j]).decl ≠ .inductive np types)
    {x row : Model.Row} (hxE : x ∈ (es[j]).rows) (hrowE : row ∈ (es[k]).rows)
    (hrowL : row ∈ Model.logical es) (hn : row.name ∈ x.refs) :
    (es[k]).decl ∈ ds' := by
  have hrows := h.rows j _ (List.getElem?_eq_getElem hj)
  have hment : row.name ∈ (es[j]).decl.mentions → (es[k]).decl ∈ ds' :=
    fun hm => Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds₀ hsafe₀ hk hrowE hm
  have hkind_eq : ∀ qk fam eqName, x.kind = .quotient qk fam eqName → MultiProcess.IsEqName eqName :=
    fun qk fam eqName hqk => hquotEq _ (List.getElem_mem hj) x hxE qk fam eqName hqk
  generalize hd : (es[j]).decl = d at hrows hsafe₀ hnotInd hds₀ hment
  simp only [Model.Row.refs, List.mem_append] at hn
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      exact hment (by simpa [Model.Decl.mentions, Model.Kind.refs] using hn)
    · simp [Decl.safe] at hsafe₀
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      exact hment (by simpa [Model.Decl.mentions, Model.Kind.refs] using hn)
    · simp [Decl.safe] at hsafe₀
    · simp [Decl.safe] at hsafe₀
  | «theorem» sig v =>
    obtain ⟨_, _, _, hrs⟩ := hrows
    rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
    simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
    exact hment (by simp [Model.Decl.mentions, hn])
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
      simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
      exact hment (by simp [Model.Decl.mentions, hn])
    · simp [Decl.safe] at hsafe₀
  | quotient sig qk =>
    obtain ⟨fam, mkName, eqName, hlen, _, _, _, hcanEq, _, htypeFam, hnonType, _, hsigTy, hrs⟩ := hrows
    rw [hrs] at hxE; simp only [List.mem_singleton] at hxE; subst hxE
    rcases hn with hty | href
    · exact hment (by simpa [Model.Decl.mentions] using hty)
    · simp only [Model.Kind.refs, List.mem_cons, List.not_mem_nil, or_false] at href
      rcases href with hfam | heqName
      · by_cases hqt : qk = .type
        · have hfameq : fam = sig.name := htypeFam hqt
          have heqkj : k = j := Leap.Statement.entry_eq_of_shared_name h hk hj
            (List.mem_map_of_mem hrowE)
            (List.mem_map.mpr ⟨_, by rw [hrs]; exact List.mem_singleton_self _, by simp [hfam, hfameq]⟩)
          subst heqkj; rw [hd]; exact hds₀
        · have hfamMem : fam ∈ sig.type.mentions := by
            rw [hsigTy]; exact canonicalQuotTypeAt_fam_mem hqt hlen
          exact hment (by simpa [Model.Decl.mentions, hfam] using hfamMem)
      · have hexQT : ∃ s, Model.Decl.quotient s .type ∈ ds' := by
          by_cases hqt : qk = .type
          · subst hqt; exact ⟨sig, hds₀⟩
          · obtain ⟨⟨rQ, hrQ, hrQn, hrQk⟩, _⟩ := hnonType hqt
            obtain ⟨hrQa, _⟩ := List.mem_filter.mp hrQ
            obtain ⟨EQ, hEQ, hrQE⟩ := List.mem_flatMap.mp hrQa
            obtain ⟨kQ, hkQ, rfl⟩ := List.getElem_of_mem hEQ
            have hkQ' : kQ < j ∧ kQ < es.length := by simp only [List.length_take] at hkQ; omega
            rw [List.getElem_take] at hrQE
            have hfamMem : fam ∈ sig.type.mentions := by
              rw [hsigTy]; exact canonicalQuotTypeAt_fam_mem hqt hlen
            have hdsQ : (es[kQ]).decl ∈ ds' :=
              Leap.Statement.owner_mem_of_mention h hdep.1 hsubm (hd ▸ hds₀) (hd ▸ hsafe₀) hkQ'.2 hrQE
                (by rw [hd, hrQn]; simpa [Model.Decl.mentions] using hfamMem)
            obtain ⟨sQ, hsQ⟩ := decl_is_quot_type_of_row (h.rows kQ _ (List.getElem?_eq_getElem hkQ'.2)) hrQE hrQk
            exact ⟨sQ, hsQ ▸ hdsQ⟩
        obtain ⟨rEq, rRefl, hrEqL, _, hrEqName, _, ⟨rec_, refl_, res_, idx_, hrEqKind⟩, _, _, _, _⟩ := hcanEq
        have hrEqAll : rEq ∈ Model.allRows es := by
          obtain ⟨ha, _⟩ := List.mem_filter.mp hrEqL
          obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp ha
          exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
        have hrowAll : row ∈ Model.allRows es :=
          List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, hrowE⟩
        have hrowEq : rEq = row :=
          List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrEqAll hrowAll
            (hrEqName.trans heqName.symm)
        subst hrowEq
        obtain ⟨ps, types, t, hind_k, ht_mem, ht_name⟩ :=
          decl_is_ind_type_of_former h hP hR hk hrowE hrowL hrEqKind
        have hisEq : MultiProcess.IsEqName t.sig.name := by
          rw [ht_name, hrEqName]
          exact hkind_eq qk fam eqName rfl
        exact hdep.2 hexQT (es[k]).decl (List.mem_map_of_mem (List.getElem_mem hk))
          ⟨ps, types, t, hind_k, ht_mem, hisEq⟩
  | «inductive» np types => exact absurd rfl (hnotInd np types)
  | mutualDefs defs sf => simp [Decl.safe] at hsafe₀

private theorem coneStep_unpack_row_m6 {es : List Model.Entry} {n : Nat} {row : Model.Row}
    (hrow : row ∈ Model.logical (es.take n)) :
    ∃ (k : Nat) (hk : k < n ∧ k < es.length),
      row ∈ (es[k]'hk.2).rows ∧
      (row.unsafeFlag = false ∧ row.partialFlag = false) ∧
      row ∈ Model.logical es := by
  obtain ⟨hra, hrs⟩ := List.mem_filter.mp hrow
  obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
  have hk' : k < n ∧ k < es.length := by simp only [List.length_take] at hk; omega
  rw [List.getElem_take] at hrowE
  have hrsafe : row.unsafeFlag = false ∧ row.partialFlag = false := by
    revert hrs; cases row.unsafeFlag <;> cases row.partialFlag <;> simp
  have hrowL : row ∈ Model.logical es :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem hk'.2, hrowE⟩, hrs⟩
  exact ⟨k, hk', hrowE, hrsafe, hrowL⟩

private theorem coneStep_unpack_safe_m6 {es esSafe : List Model.Entry} {ds' : List Model.Decl}
    {idx : Fin esSafe.length → Fin es.length}
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (hmap : esSafe.map (·.decl) = ds'.filter Decl.safe)
    {r : Fin esSafe.length} {x : Model.Row}
    (hxS : x ∈ Model.logical (esSafe.take r.val)) :
    ∃ (R₀ : Fin esSafe.length),
      R₀ < r ∧
      x ∈ (es[(idx R₀).val]).rows ∧
      (es[(idx R₀).val]).decl ∈ ds' ∧
      Decl.safe (es[(idx R₀).val]).decl = true := by
  obtain ⟨r₀, hr₀', hxE₀, -, -⟩ := coneStep_unpack_row_m6 hxS
  let R₀ : Fin esSafe.length := ⟨r₀, hr₀'.2⟩
  have he₀ : esSafe[r₀] = es[(idx R₀).val] := heq R₀
  have hxE : x ∈ (es[(idx R₀).val]).rows := he₀ ▸ hxE₀
  have hdecl₀ : (es[(idx R₀).val]).decl ∈ ds'.filter Decl.safe := by
    rw [← hmap, ← he₀]; exact List.mem_map_of_mem (List.getElem_mem _)
  exact ⟨R₀, hr₀'.1, hxE, (List.mem_filter.mp hdecl₀).1, (List.mem_filter.mp hdecl₀).2⟩

private theorem coneStep_ind_ref_in_safe_m6 {es esSafe : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩)
    (hdep : DependencyClosed (es.map (·.decl)) ds')
    (hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl))
    (idx : Fin esSafe.length → Fin es.length)
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (r R₀ : Fin esSafe.length) (hR₀ : R₀ < r)
    (hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
      let e₀ := esSafe[r₀]
      ∀ row ∈ Model.cone e₀.spelled (es.take (idx r₀).val) e₀.decl e₀.rows,
        row ∈ Model.logical (esSafe.take r₀.val))
    {k : Nat} (hk : k < es.length) {row x : Model.Row}
    (hrowE : row ∈ (es[k]).rows) (hxE : x ∈ (es[(idx R₀).val]).rows)
    (hds₀ : (es[(idx R₀).val]).decl ∈ ds') (hsafe₀ : Decl.safe (es[(idx R₀).val]).decl = true)
    (finish : (es[k]).decl ∈ ds' → row ∈ Model.logical (esSafe.take r.val))
    {np types}
    (hd : (es[(idx R₀).val]).decl = .inductive np types)
    (hn : row.name ∈ x.refs) :
    row ∈ Model.logical (esSafe.take r.val) := by
  have hi₀ : (idx R₀).val < es.length := (idx R₀).isLt
  rcases Leap.Statement.blockRows_refs_closed (b := ⟨np, types⟩) h (List.getElem?_eq_getElem hi₀) hd hsafe₀
      x hxE row.name hn with h1 | h2 | h3 | ⟨row', hrow', hrn'⟩
  · have := Leap.Statement.entry_eq_of_shared_name h hk hi₀ (List.mem_map_of_mem hrowE) h1
    subst this; exact finish hds₀
  · exact finish (Leap.Statement.owner_mem_of_mention h hdep hsubm hds₀ hsafe₀ hk hrowE h2)
  · exact finish (Leap.Statement.owner_mem_of_spelled h hdep hk hrowE
      (h.spelled _ _ (List.getElem?_eq_getElem hi₀) h3))
  · have hcone := hprev R₀ hR₀ row' (by rw [heq R₀]; exact Model.cone_nil_subset row' hrow')
    have hrow'a : row' ∈ Model.allRows es := by
      have := (Model.cone_sublist _ _ _ _).subset hrow'
      obtain ⟨hh, -⟩ := List.mem_filter.mp this
      obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
      exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
    have hrowa : row ∈ Model.allRows es := List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, hrowE⟩
    have := List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrow'a hrowa hrn'
    subst this
    obtain ⟨hh, hsafe'⟩ := List.mem_filter.mp hcone
    obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨E', List.take_subset_take_left _ (Nat.le_of_lt hR₀) hE', hx'⟩, hsafe'⟩

private theorem coneStep_indSiblings_in_safe_m6 {es esSafe : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩)
    (idx : Fin esSafe.length → Fin es.length)
    (r R₀ : Fin esSafe.length)
    {k : Nat} (hk : k < es.length) {row x : Model.Row}
    (hrowE : row ∈ (es[k]).rows) (hxE : x ∈ (es[(idx R₀).val]).rows)
    (hds₀ : (es[(idx R₀).val]).decl ∈ ds')
    (finish : (es[k]).decl ∈ ds' → row ∈ Model.logical (esSafe.take r.val))
    (hn : row.name ∈ Model.indBlockSiblings (es.take (idx r).val) x.name) :
    row ∈ Model.logical (esSafe.take r.val) := by
  have hi₀ : (idx R₀).val < es.length := (idx R₀).isLt
  simp only [Model.indBlockSiblings, List.mem_flatMap] at hn
  obtain ⟨E', hE', hnE'⟩ := hn
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hE'
  have hp' : p < es.length := by simp only [List.length_take] at hp; omega
  rw [List.getElem_take] at hnE'
  split at hnE'
  · split at hnE'
    · rename_i hany
      obtain ⟨y, hy, hyn⟩ := List.any_eq_true.mp hany
      have hpx : p = (idx R₀).val := Leap.Statement.entry_eq_of_shared_name h hp' hi₀
        (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hyn⟩) (List.mem_map_of_mem hxE)
      subst hpx
      have := Leap.Statement.entry_eq_of_shared_name h hk hi₀ (List.mem_map_of_mem hrowE) hnE'
      subst this; exact finish hds₀
    · cases hnE'
  · cases hnE'

private theorem coneStep_closed_in_safe_m6 {es esSafe : List Model.Entry} {ds' : List Model.Decl}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    (hdep : MultiProcess.DependencyClosed (es.map (·.decl)) ds') (hsub : ds'.Sublist (es.map (·.decl)))
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    (idx : Fin esSafe.length → Fin es.length) (hmono : StrictMono idx)
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (hmap : esSafe.map (·.decl) = ds'.filter Decl.safe)
    (r : Fin esSafe.length)
    (hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
      let e₀ := esSafe[r₀]
      ∀ row ∈ Model.cone e₀.spelled (es.take (idx r₀).val) e₀.decl e₀.rows,
        row ∈ Model.logical (esSafe.take r₀.val))
    {cur : List Model.Name}
    (hcur : ∀ row ∈ Model.logical (es.take (idx r).val),
      row.name ∈ cur → row ∈ Model.logical (esSafe.take r.val)) :
    ∀ row ∈ Model.logical (es.take (idx r).val),
      row.name ∈ Model.coneStep (es.take (idx r).val) (Model.logical (es.take (idx r).val)) cur →
      row ∈ Model.logical (esSafe.take r.val) := by
  intro row hrow hstep
  have hsubm : ∀ d ∈ ds', d ∈ es.map (·.decl) := fun d hd => hsub.subset hd
  obtain ⟨k, hk', hrowE, hrsafe, hrowL⟩ := coneStep_unpack_row_m6 hrow
  have finish : (es[k]).decl ∈ ds' → row ∈ Model.logical (esSafe.take r.val) :=
    Leap.Statement.mem_logical_safe_of_owner h idx hmono heq hmap hk'.2 hk'.1 hrowE hrsafe
  simp only [Model.coneStep, List.mem_append, List.mem_flatMap] at hstep
  rcases hstep with hc | ⟨x, hx, hxn⟩
  · exact hcur row hrow hc
  split at hxn
  swap
  · cases hxn
  rename_i hxc
  obtain ⟨R₀, hR₀, hxE, hds₀, hsafe₀⟩ :=
    coneStep_unpack_safe_m6 heq hmap (hcur x hx (List.contains_iff_mem.mp hxc))
  rcases List.mem_append.mp hxn with hn | hn
  · by_cases hind : ∃ np types, (es[(idx R₀).val]).decl = .inductive np types
    · obtain ⟨np, types, hd⟩ := hind
      exact coneStep_ind_ref_in_safe_m6 h hdep.1 hsubm idx heq r R₀ hR₀ hprev hk'.2 hrowE hxE hds₀ hsafe₀ finish hd hn
    · have hnot : ∀ np types, (es[(idx R₀).val]).decl ≠ .inductive np types :=
        fun np types hd => hind ⟨np, types, hd⟩
      exact finish (owner_mem_of_nonInd_ref_m6 h hquotEq hdep hsubm hP hR (idx R₀).isLt hk'.2 hds₀ hsafe₀ hnot hxE hrowE hrowL hn)
  · exact coneStep_indSiblings_in_safe_m6 h idx r R₀ hk'.2 hrowE hxE hds₀ finish hn

private theorem depClosedSublist_of_depClosed_m6 {es : List Model.Entry}
    (h : Model.Inv ⟨es, List.nil, false⟩) (hquotEq : QuotEqName es)
    {P : Model.Pred} (hP : P.rows = Model.logical es)
    (hR : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {ds' : List Model.Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : MultiProcess.DependencyClosed (es.map (·.decl)) ds') :
    ∃ (esSafe : List Model.Entry),
      Nonempty (Model.DepClosedSublist es esSafe) ∧
      esSafe.map (·.decl) = ds'.filter Decl.safe ∧
      ((∀ e ∈ es, e.checked = true) → ∀ e' ∈ esSafe, e'.checked = true) := by
  have hsub0 := hsub
  obtain ⟨es', hsub', rfl⟩ := List.sublist_map_iff.mp hsub
  have hsubm : ∀ d ∈ es'.map (·.decl), d ∈ es.map (·.decl) := fun d hd => hsub0.subset hd
  let esSafe := es'.filter (fun e => Decl.safe e.decl)
  have hsubS : esSafe.Sublist es := (List.filter_sublist).trans hsub'
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsubS
  have heq : ∀ r : Fin esSafe.length, esSafe[r] = es[f r] := fun r => by simpa using hf r
  have hmap : esSafe.map (·.decl) = (es'.map (·.decl)).filter Decl.safe := by
    simp [esSafe, List.filter_map, Function.comp_def]
  have hmono : StrictMono f := f.strictMono
  have main : ∀ n (hn : n < esSafe.length), ∀ row ∈ Model.cone (esSafe[n]).spelled
      (es.take (f ⟨n, hn⟩).val) (esSafe[n]).decl (esSafe[n]).rows,
      row ∈ Model.logical (esSafe.take n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let r : Fin esSafe.length := ⟨n, hn⟩
      let e := esSafe[n]
      let before := es.take (f r).val
      have hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
          let e₀ := esSafe[r₀]
          ∀ row ∈ Model.cone e₀.spelled (es.take (f r₀).val) e₀.decl e₀.rows,
            row ∈ Model.logical (esSafe.take r₀.val) :=
        fun r₀ hr₀ => ih r₀.val hr₀ r₀.isLt
      have iter : ∀ m (cur : List Model.Name), (∀ row ∈ Model.logical before, row.name ∈ cur →
          row ∈ Model.logical (esSafe.take n)) → ∀ row ∈ Model.logical before,
          row.name ∈ Model.coneIter before (Model.logical before) m cur → row ∈ Model.logical (esSafe.take n) := by
        intro m
        induction m with
        | zero => intro cur hcur; exact hcur
        | succ m ihm =>
          intro cur hcur
          exact ihm _ (coneStep_closed_in_safe_m6 h hquotEq hdep hsub0 hP hR f hmono heq hmap r hprev hcur)
      have he : e = es[(f r).val] := heq r
      have hfi : (f r).val < es.length := (f r).isLt
      have hdeclE : e.decl ∈ (es'.map (·.decl)).filter Decl.safe := by
        rw [← hmap]; exact List.mem_map_of_mem (List.getElem_mem hn)
      have hds : e.decl ∈ es'.map (·.decl) := (List.mem_filter.mp hdeclE).1
      have hsafeE : Decl.safe e.decl = true := (List.mem_filter.mp hdeclE).2
      have ownerOK : ∀ row ∈ Model.logical before,
          (∀ k (hk : k < es.length), row ∈ (es[k]).rows → k < (f r).val → (es[k]).decl ∈ es'.map (·.decl)) →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hown
        obtain ⟨k, hk', hrowE, hrsafe, -⟩ := coneStep_unpack_row_m6 hrow
        exact Leap.Statement.mem_logical_safe_of_owner h f hmono heq hmap hk'.2 hk'.1 hrowE hrsafe
          (hown k hk'.2 hrowE hk'.1)
      have seed0 : ∀ row ∈ Model.logical before, row.name ∈ e.decl.mentions ++ e.spelled →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hn'
        refine ownerOK row hrow fun k hk hrowE _ => ?_
        rcases List.mem_append.mp hn' with h1 | h2
        · exact Leap.Statement.owner_mem_of_mention h hdep.1 hsubm hds hsafeE hk hrowE h1
        · exact Leap.Statement.owner_mem_of_spelled h hdep.1 hk hrowE
            (h.spelled _ _ (List.getElem?_eq_getElem hfi) (by rw [← he]; exact h2))
      have hcone0 : ∀ row' ∈ Model.cone e.spelled before e.decl List.nil,
          row' ∈ Model.logical (esSafe.take n) := by
        intro row' h'
        obtain ⟨hL, hC⟩ := Model.mem_cone_iff.mp h'
        rw [← Model.coneIter_eq] at hC
        exact iter _ _ (fun row hrow hn' => seed0 row hrow (by simpa using hn')) row' hL hC
      have seed : ∀ row ∈ Model.logical before,
          row.name ∈ e.decl.mentions ++ e.spelled ++ e.rows.flatMap Model.Row.refs →
          row ∈ Model.logical (esSafe.take n) := by
        intro row hrow hn'
        rcases List.mem_append.mp hn' with h1 | h2
        · exact seed0 row hrow h1
        obtain ⟨x, hx, hxn⟩ := List.mem_flatMap.mp h2
        have hxE : x ∈ (es[(f r).val]).rows := he ▸ hx
        have hdE : Decl.safe (es[(f r).val]).decl = true := he ▸ hsafeE
        by_cases hind : ∃ np types, (es[(f r).val]).decl = .inductive np types
        · obtain ⟨np, types, hd⟩ := hind
          rcases Leap.Statement.blockRows_refs_closed (b := ⟨np, types⟩) h (List.getElem?_eq_getElem hfi) hd hdE
              x hxE row.name hxn with h1 | h2 | h3 | ⟨row', hrow', hrn'⟩
          · exfalso
            obtain ⟨hra, -⟩ := List.mem_filter.mp hrow
            obtain ⟨E, hE, hrowE⟩ := List.mem_flatMap.mp hra
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
            have hk' : k < (f r).val ∧ k < es.length := by simp only [before, List.length_take] at hk; omega
            rw [List.getElem_take] at hrowE
            have := Leap.Statement.entry_eq_of_shared_name h hk'.2 hfi (List.mem_map_of_mem hrowE) h1
            omega
          · exact seed0 row hrow (List.mem_append_left _ (by rw [he]; exact h2))
          · exact seed0 row hrow (List.mem_append_right _ (by rw [he]; exact h3))
          · have h0 := hcone0 row' (by rw [he]; exact hrow')
            have hrow'a : row' ∈ Model.allRows es := by
              have := (Model.cone_sublist _ _ _ _).subset hrow'
              obtain ⟨hh, -⟩ := List.mem_filter.mp this
              obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
              exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
            have hrowa : row ∈ Model.allRows es := by
              obtain ⟨hh, -⟩ := List.mem_filter.mp hrow
              obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
              exact List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩
            have := List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup h) hrow'a hrowa hrn'
            subst this
            exact h0
        · have hnot : ∀ np types, (es[(f r).val]).decl ≠ .inductive np types :=
            fun np types hd => hind ⟨np, types, hd⟩
          have hrowL : row ∈ Model.logical es := by
            obtain ⟨hh, hrs⟩ := List.mem_filter.mp hrow
            obtain ⟨E', hE', hx'⟩ := List.mem_flatMap.mp hh
            exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨E', List.mem_of_mem_take hE', hx'⟩, hrs⟩
          refine ownerOK row hrow fun k hk hrowE _ => ?_
          exact owner_mem_of_nonInd_ref_m6 h hquotEq hdep hsubm hP hR hfi hk (he ▸ hds) hdE hnot hxE hrowE hrowL hxn
      intro row hrow
      obtain ⟨hL, hC⟩ := Model.mem_cone_iff.mp hrow
      rw [← Model.coneIter_eq] at hC
      exact iter _ _ seed row hL hC
  refine ⟨esSafe, ⟨⟨f, hmono, heq, fun r => main r.val r.isLt⟩⟩, hmap,
    fun hck e he => hck e (hsubS.subset he)⟩

/-- Clause 4 lifted to `DepClosedM6` for any prefix `k.toK.entries.take n` within
`Model.checkedPrefix k.toK.entries`: any `DepClosedM6` sublist `ds'` with `StandardAxioms ds'`
admits a consistent well-formed `Metalean.Env` realizing `ds'`. -/
theorem m6_depClosed_consistent_take {k : Model.KM} (hinv : Model.KM.Inv k)
    (hquotEq : QuotEqNameM6 k) {n : Nat}
    (hn : n ≤ (Model.checkedPrefix k.toK.entries).length)
    {ds' : List Model.Decl}
    (hsub : ds'.Sublist ((k.toK.entries.take n).map (·.decl)))
    (hdep : MultiProcess.DependencyClosed ((k.toK.entries.take n).map (·.decl)) ds')
    (hstd : StandardAxioms ds') :
    ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
      Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  let es := k.toK.entries.take n
  have hinv_full : Model.Inv ⟨k.toK.entries, List.nil, false⟩ :=
    ⟨hinv.base.rows, hinv.base.checks, hinv.base.spelled, hinv.base.refsInCone,
      ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  have h : Model.Inv ⟨es, List.nil, false⟩ := Leap.Statement.inv_take hinv_full n
  have hes_sub_cp : ∀ e ∈ es, e ∈ Model.checkedPrefix k.toK.entries := by
    intro e he
    have hpre : es = (Model.checkedPrefix k.toK.entries).take n := by
      have hcp := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (·.checked) (l := k.toK.entries))
      change Model.checkedPrefix k.toK.entries =
        k.toK.entries.take (Model.checkedPrefix k.toK.entries).length at hcp
      rw [hcp, List.take_take, Nat.min_eq_left hn]
    rw [hpre] at he
    exact List.mem_of_mem_take he
  have hck : ∀ e ∈ es, e.checked = true :=
    fun e he => Leap.Statement.pred_of_mem_takeWhile (hes_sub_cp e he)
  have hquotEs : QuotEqName es :=
    fun e he => hquotEq.toQuotEqName e (hes_sub_cp e he)
  have hsubAll : Model.DepClosedSublist es es :=
    { idx := id
      strictMono := strictMono_id
      entryEq := fun _ => rfl
      coneIn := fun _ _ hr => (Model.cone_sublist _ _ _ _).subset hr }
  obtain ⟨P_all, hP_all, hR_all⟩ := Leap.Statement.realizes_fold_depClosedSublist h hsubAll hck
  obtain ⟨esSafe, ⟨hsub'⟩, hmap, hck'⟩ := depClosedSublist_of_depClosed_m6 h hquotEs hP_all hR_all hsub hdep
  obtain ⟨P, hP, hR⟩ := Leap.Statement.realizes_fold_depClosedSublist h hsub' (hck' hck)
  have hinv' := Model.inv_of_depClosedSublist h hsub'
  refine ⟨P.ζ, P.E, Roles.ofModel P.ρ, P.wf, ?_, ?_⟩
  · rw [hmap] at hR
    refine Realizes.of_filter_safe hR fun d hd hflag s hs => ?_
    cases hc : P.ρ.coord s.name with
    | none => exact hc
    | some rc =>
      have hmem := (P.denotes.dom s.name).mp ⟨rc, hc⟩
      rw [hP] at hmem
      obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hmem
      obtain ⟨hra, hrs⟩ := List.mem_filter.mp hr
      obtain ⟨E, hE, hrE⟩ := List.mem_flatMap.mp hra
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
      have hrE' : r ∈ (es[(hsub'.idx ⟨j, hj⟩).val]).rows := by
        have h0 : esSafe[j] = es[(hsub'.idx ⟨j, hj⟩).val] := hsub'.entryEq ⟨j, hj⟩
        rw [← h0]; exact hrE
      have hr' : r ∈ Model.logical es :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hrE'⟩, hrs⟩
      exact absurd hrn (Leap.Statement.flagged_disjoint_logical h (hsub.subset hd) hflag s hs r hr')
  · have hcp : Model.checkedPrefix esSafe = esSafe := by
      unfold Model.checkedPrefix
      exact Leap.Statement.takeWhile_eq_self_of_all fun e he => hck' hck e he
    have hstd' : Model.StandardAxioms P := by
      refine Leap.Statement.standardAxioms_to_pred hinv' hP fun s hs => hstd s ?_
      rw [hmap] at hs
      exact (List.mem_filter.mp hs).1
    exact Model.K_consistent hinv' P (by rw [hcp]; exact hP) hstd'

/-- Clause 4 lifted to `DepClosedM6` for the full `Model.checkedPrefix k.toK.entries`. -/
theorem m6_depClosed_consistent {k : Model.KM} (hinv : Model.KM.Inv k)
    (hquotEq : QuotEqNameM6 k)
    {ds' : List Model.Decl}
    (hsub : ds'.Sublist ((Model.checkedPrefix k.toK.entries).map (·.decl)))
    (hdep : MultiProcess.DependencyClosed ((Model.checkedPrefix k.toK.entries).map (·.decl)) ds')
    (hstd : StandardAxioms ds') :
    ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
      Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  have htake : Model.checkedPrefix k.toK.entries =
      k.toK.entries.take (Model.checkedPrefix k.toK.entries).length := by
    have hcp := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (·.checked) (l := k.toK.entries))
    exact hcp
  rw [htake] at hsub hdep
  exact m6_depClosed_consistent_take hinv hquotEq (Nat.le_refl _) hsub hdep hstd

/-! ### Canonical `Pred` chain as a function of the settled entries prefix -/

private noncomputable def canonChain : (n : Nat) → (es : List Model.Entry) →
    es.length = n → Model.Inv ⟨es, List.nil, false⟩ → (∀ e ∈ es, e.checked = true) →
    { ch : List Model.Pred // Leap.Statement.ChainOK es ch ∧ ch.length = n + 1 }
  | 0, [], _, _, _ =>
      ⟨[Model.Pred.seed], Leap.Statement.predChain_init.chainOK, rfl⟩
  | 0, _ :: _, hlen, _, _ => absurd hlen (by simp)
  | n + 1, es, hlen, hinv, hck =>
      let init := es.take n
      have hinit_len : init.length = n := by simp [init, hlen]
      have hinit_inv : Model.Inv ⟨init, List.nil, false⟩ := Leap.Statement.inv_take hinv n
      have hinit_ck : ∀ e ∈ init, e.checked = true := fun e he => hck e (List.mem_of_mem_take he)
      let prev := canonChain n init hinit_len hinit_inv hinit_ck
      have hprev_es : Leap.Statement.ChainOK es prev.1 := prev.2.1.congr fun r hr => by
        have hrle : r ≤ n := by have := prev.2.2; omega
        simp [init, List.take_take, Nat.min_eq_left hrle]
      have hnlt : n < es.length := by omega
      have hex : ∃ P', Leap.Statement.ChainOK es (prev.1 ++ [P']) :=
        hprev_es.extend prev.2.2 hnlt hinv
          (hinv.checks n _ (List.getElem?_eq_getElem hnlt) (hck _ (List.getElem_mem hnlt)))
      ⟨prev.1 ++ [Classical.choose hex], Classical.choose_spec hex, by simp [prev.2.2]⟩

private theorem canonChain_congr {n₁ n₂ : Nat} {es₁ es₂ : List Model.Entry}
    (hn : n₁ = n₂) (hes : es₁ = es₂)
    (hl₁ : es₁.length = n₁) (hl₂ : es₂.length = n₂)
    (hi₁ : Model.Inv ⟨es₁, List.nil, false⟩) (hi₂ : Model.Inv ⟨es₂, List.nil, false⟩)
    (hc₁ : ∀ e ∈ es₁, e.checked = true) (hc₂ : ∀ e ∈ es₂, e.checked = true) :
    (canonChain n₁ es₁ hl₁ hi₁ hc₁).1 = (canonChain n₂ es₂ hl₂ hi₂ hc₂).1 := by
  subst hn; subst hes; rfl

private theorem canonChain_take :
    ∀ {n : Nat} {es : List Model.Entry} (hlen : es.length = n)
      (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true)
      {m : Nat} (hm : m ≤ n),
      (canonChain n es hlen hinv hck).1.take (m + 1) =
        (canonChain m (es.take m) (by simp [hlen, hm]) (Leap.Statement.inv_take hinv m)
          (fun e he => hck e (List.mem_of_mem_take he))).1 := by
  intro n
  induction n with
  | zero =>
    intro es hlen hinv hck m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    cases es with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro es hlen hinv hck m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      change ((canonChain n (es.take n) _ _ _).1 ++ [_]).take (m + 1) = _
      have hlenPrev : (canonChain n (es.take n) (by simp [hlen]) (Leap.Statement.inv_take hinv n)
          (fun e he => hck e (List.mem_of_mem_take he))).1.length = n + 1 :=
        (canonChain n _ _ _ _).2.2
      rw [List.take_append_of_le_length (by omega)]
      have hih := ih (es := es.take n) (by simp [hlen]) (Leap.Statement.inv_take hinv n)
        (fun e he => hck e (List.mem_of_mem_take he)) hmn
      have htk : (es.take n).take m = es.take m := by rw [List.take_take, Nat.min_eq_left hmn]
      exact hih.trans (canonChain_congr rfl htk _ _ _ _ _ _)
    · have htake_self : es.take (n + 1) = es := List.take_of_length_le (by omega)
      have hch_len := (canonChain (n + 1) es hlen hinv hck).2.2
      rw [List.take_of_length_le (by omega)]
      exact canonChain_congr rfl htake_self.symm _ _ _ _ _ _

private theorem chainOK_extends_le {es : List Model.Entry} {ch : List Model.Pred}
    (hc : Leap.Statement.ChainOK es ch) {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (hr₂ : r₂ < ch.length) :
    EnvExtends (ch[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).E
      (Roles.ofModel (ch[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).ρ)
      (ch[r₂]'hr₂).E (Roles.ofModel (ch[r₂]'hr₂).ρ) := by
  induction r₂, hle using Nat.le_induction with
  | base => exact EnvExtends.refl _ _
  | succ r₂ hle ih =>
    exact EnvExtends.trans (ih (Nat.lt_of_succ_lt hr₂)) (hc.extendsStep r₂ hr₂)

private noncomputable def canonPred (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) : Model.Pred :=
  (canonChain es.length es rfl hinv hck).1[es.length]'(by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)

private theorem canonPred_rows (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) :
    (canonPred es hinv hck).rows = Model.logical es := by
  have h := (canonChain es.length es rfl hinv hck).2.1.rowsAt es.length
    (by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)
  simpa [canonPred, List.take_length] using h

private theorem canonPred_provenance (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) :
    (canonPred es hinv hck).Provenance :=
  (canonChain es.length es rfl hinv hck).2.1.provenanceAt es.length
    (by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)

private theorem canonPred_realizes (es : List Model.Entry)
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true) :
    Realizes (canonPred es hinv hck).E (Roles.ofModel (canonPred es hinv hck).ρ)
      (es.map (·.decl)) := by
  have h := (canonChain es.length es rfl hinv hck).2.1.realizesAt es.length
    (by rw [(canonChain es.length es rfl hinv hck).2.2]; omega)
  simpa [canonPred, List.take_length] using h

private theorem canonPred_extends_take {es : List Model.Entry}
    (hinv : Model.Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true)
    {m : Nat} (hm : m ≤ es.length) :
    EnvExtends
      (canonPred (es.take m) (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he))).E
      (Roles.ofModel (canonPred (es.take m) (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he))).ρ)
      (canonPred es hinv hck).E (Roles.ofModel (canonPred es hinv hck).ρ) := by
  let ch := (canonChain es.length es rfl hinv hck).1
  have hch_len : ch.length = es.length + 1 := (canonChain es.length es rfl hinv hck).2.2
  have hlt : es.length < ch.length := by omega
  have hmlt : m < ch.length := by omega
  have htake_ch := canonChain_take rfl hinv hck hm
  have hlen_tk : (es.take m).length = m := by simp [hm]
  have hpred_eq :
      canonPred (es.take m) (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he)) = ch[m]'hmlt := by
    have hchm : (canonChain (es.take m).length (es.take m) rfl (Leap.Statement.inv_take hinv m)
        (fun e he => hck e (List.mem_of_mem_take he))).1 = ch.take (m + 1) := by
      exact (canonChain_congr hlen_tk rfl _ _ _ _ _ _).trans htake_ch.symm
    have hidx : (ch.take (m + 1))[m]'(by simp [hch_len]; omega) = ch[m]'hmlt :=
      List.getElem_take
    unfold canonPred
    have h1 :
        (canonChain (es.take m).length (es.take m) rfl (Leap.Statement.inv_take hinv m)
          (fun e he => hck e (List.mem_of_mem_take he))).1[(es.take m).length]'(by
            rw [(canonChain _ _ _ _ _).2.2]; omega) =
        (ch.take (m + 1))[m]'(by simp [hch_len]; omega) := by
      have hget : ∀ (l₁ l₂ : List Model.Pred) (a b : Nat) (ha : a < l₁.length) (hb : b < l₂.length),
          l₁ = l₂ → a = b → l₁[a]'ha = l₂[b]'hb := by
        intro _ _ _ _ _ _ rfl rfl; rfl
      exact hget _ _ _ _ _ _ hchm hlen_tk
    exact h1.trans hidx
  rw [hpred_eq]
  exact chainOK_extends_le (canonChain es.length es rfl hinv hck).2.1 hm hlt

private theorem canonPred_congr {es₁ es₂ : List Model.Entry} (heq : es₁ = es₂)
    (hinv₁ : Model.Inv ⟨es₁, List.nil, false⟩) (hck₁ : ∀ e ∈ es₁, e.checked = true)
    (hinv₂ : Model.Inv ⟨es₂, List.nil, false⟩) (hck₂ : ∀ e ∈ es₂, e.checked = true) :
    canonPred es₁ hinv₁ hck₁ = canonPred es₂ hinv₂ hck₂ := by
  subst heq
  rfl

private theorem filter_snd_eq_take_of_prefix {α : Type} :
    ∀ (l : List (α × Bool)) (n : Nat),
      (∀ (j : Nat) (p : α × Bool), l[j]? = some p → (p.2 = true ↔ j < n)) →
      l.filter (·.2) = l.take n
  | [], _, _ => by simp
  | a :: t, 0, h => by
    have ha : a.2 = false := by
      cases hb : a.2 with
      | false => rfl
      | true => exact absurd ((h 0 a rfl).mp hb) (Nat.not_lt_zero _)
    have ht : t.filter (·.2) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hget : (a :: t)[j + 1]? = some t[j] := by simp [hj]
      intro ht2
      exact absurd ((h (j + 1) _ hget).mp ht2) (Nat.not_lt_zero _)
    simp [ha, ht]
  | a :: t, n + 1, h => by
    have ha : a.2 = true := (h 0 a rfl).mpr (Nat.zero_lt_succ n)
    have ht := filter_snd_eq_take_of_prefix t n fun j p hj =>
      (h (j + 1) p (by simpa using hj)).trans ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩
    simp [ha, ht]

private theorem AcceptedSyncM6.accepted_eq {k : Model.KM} {st : MultiProcess.SettledState}
    (hs : AcceptedSyncM6 k st) :
    (st.decls.filter (·.2)).map Prod.fst =
      (k.toK.entries.take (settledCount st.decls)).map (·.decl) := by
  rw [filter_snd_eq_take_of_prefix st.decls (settledCount st.decls) hs.settledPrefix,
    List.map_take, hs.declsEq, ← List.map_take]

private theorem modelEventSimM6_allRows {tr : MultiProcess.Transcript} {ms : Nat → Nat → InputId → HandleInterp}
    {runIdx i : Nat} {iid : InputId}
    {ev : MultiProcess.Event} {k k' : Model.KM}
    (hsim : ModelEventSimM6 tr ms runIdx i iid ev k k')
    (hnr : ¬ MultiProcess.IsRollbackAt tr i) (hna : ¬ IsAllocEventM6 ev)
    (hev : tr[i]? = some ev) :
    ∀ r ∈ Model.allRows k.toK.entries, r ∈ Model.allRows k'.toK.entries := by
  unfold ModelEventSimM6 at hsim
  by_cases hinp : ev.input? ≠ some iid
  · rw [ite_eq_left hinp] at hsim; subst hsim; exact fun _ h => h
  · rw [ite_eq_right hinp] at hsim
    push Not at hinp
    rcases ev with ⟨c, ret⟩
    match c, ret with
    | .session (.declare iid' d), .Err e =>
      rcases hsim with rfl | rfl <;> exact fun _ h => h
    | .session (.declare iid' d), .Ok u =>
      cases u
      obtain ⟨_, _, stepped⟩ := hsim
      cases stepped with
      | declareIdentical => exact fun _ mem => mem
      | declareNow | declareDeferred =>
        intro r mem
        exact List.mem_flatMap.mpr (by
          obtain ⟨e, inEntries, inRows⟩ := List.mem_flatMap.mp mem
          refine ⟨e, ?_, inRows⟩
          simp only [Model.KM.toK, List.map_append] at inEntries ⊢
          exact List.mem_append_left _ inEntries)
    | .session (.newInput _), _ =>
      exact absurd trivial hna
    | .session (.rollbackCheckpoint iid' tid), .Err _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_allRows hs (fun ⟨_, h⟩ => by cases h)
    | .session (.rollbackCheckpoint iid' tid), .Ok () =>
      exact absurd ⟨_, hev, .inl ⟨iid', tid, rfl⟩⟩ hnr
    | .session (.inspect _ (.getDecl _)), .Ok _ =>
      rw [hsim.1]; exact fun _ h => h
    | .session (.mkStrName ..), _ | .session (.mkNumName ..), _ | .session (.level ..), _
    | .session (.node ..), _ | .session (.flush _), _ | .session (.checkpoint _), _
    | .session (.commitCheckpoint ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
    | .session (.defEqUnder ..), _ | .session (.inspect _ (.getDecl _)), .Err _
    | .session (.inspect _ (.nameKey _)), _ | .session (.inspect _ (.nameText _)), _
    | .session (.inspect _ .nameCount), _ | .session (.inspect _ (.getLevel _)), _
    | .session (.inspect _ (.getNode _)), _ | .session (.inspect _ .termCounts), _
    | .session (.inspect _ (.visibleConstant _)), _ | .session (.inspect _ (.declared _)), _
    | .session (.inspect _ (.repeated _)), _ | .session (.inspect _ .viewGeneration), _
    | .session (.viewOp ..), _
    | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_allRows hs (fun ⟨_, h⟩ => by cases h)
    | .newRoot _, _ | .thaw _ _, _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _
    | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
      subst hsim; exact fun _ h => h
    | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _ =>
      rw [hsim.1]; exact fun _ h => h
    | .beginModuleArtifact .., .Ok _ =>
      rw [hsim.2.2, Model.allRows_flushed]; exact fun _ h => h
    | .beginModuleArtifact .., .Err _ =>
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, Model.allRows_flushed]; exact fun _ h => h
    | .commitModuleArtifact iid' cp M prov, .Ok (bytes, hash) =>
      rw [hsim.2.2.2, Model.allRows_flushed]; exact fun _ h => h
    | .commitModuleArtifact iid' cp M prov, .Err e =>
      have hiid : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp
      subst hiid
      have hnoOwn : ¬ MultiProcess.OwnsModule tr i iid' cp :=
        fun ho => hnr ⟨_, hev, .inr (.inr ⟨iid', cp, M, prov, e, rfl, ho⟩)⟩
      dsimp only at hsim
      rw [ite_eq_right hnoOwn] at hsim
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, Model.allRows_flushed]; exact fun _ h => h
    | .rollbackModuleArtifact iid' cp, .Ok () =>
      exact absurd ⟨_, hev, .inr (.inl ⟨iid', cp, rfl⟩)⟩ hnr
    | .rollbackModuleArtifact iid' cp, .Err _ =>
      rw [hsim.1]; exact fun _ h => h
    | .importModuleArtifact .., .Ok _ =>
      obtain ⟨_, _, new, hnew⟩ := hsim
      intro r hr
      rw [hnew, Model.allRows, List.flatMap_append]
      exact List.mem_append_left _ (by rw [← Model.allRows, Model.allRows_flushed]; exact hr)
    | .importModuleArtifact .., .Err _ =>
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, Model.allRows_flushed]; exact fun _ h => h
    | .writeBootstrap .., .Ok _ =>
      rw [hsim.2.2, Model.allRows_flushed]; exact fun _ h => h
    | .writeBootstrap .., .Err _ =>
      subst hsim; exact fun _ h => h
    | .freeze _, .Ok _ =>
      subst hsim; exact fun _ h => h
    | .freeze _, .Err _ =>
      rcases hsim.1 with h | h
      · rw [h]; exact fun _ h => h
      · rw [h, Model.allRows_flushed]; exact fun _ h => h

private theorem modelEventSimM6_failed_frozen {tr : MultiProcess.Transcript} {ms : Nat → Nat → InputId → HandleInterp}
    {runIdx i : Nat} {iid : InputId}
    {ev : MultiProcess.Event} {k k' : Model.KM}
    (hsim : ModelEventSimM6 tr ms runIdx i iid ev k k')
    (hnr : ¬ MultiProcess.IsRollbackAt tr i) (hna : ¬ IsAllocEventM6 ev)
    (hev : tr[i]? = some ev) (hf : k.failed = true) :
    k'.failed = true ∧ k'.toK.entries = k.toK.entries := by
  unfold ModelEventSimM6 at hsim
  by_cases hinp : ev.input? ≠ some iid
  · rw [ite_eq_left hinp] at hsim; subst hsim; exact ⟨hf, rfl⟩
  · rw [ite_eq_right hinp] at hsim
    push Not at hinp
    rcases ev with ⟨c, ret⟩
    match c, ret with
    | .session (.declare iid' d), .Err _ =>
      rcases hsim with rfl | rfl <;> exact ⟨by simp [hf], rfl⟩
    | .session (.declare iid' d), .Ok () =>
      obtain ⟨_, _, stepped⟩ := hsim
      cases stepped with
      | declareIdentical live | declareNow live | declareDeferred live =>
        cases hf.symm.trans live
    | .session (.newInput _), _ =>
      exact absurd trivial hna
    | .session (.rollbackCheckpoint iid' tid), .Err _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_failed_frozen hs (fun ⟨_, h⟩ => by cases h) hf
    | .session (.rollbackCheckpoint iid' tid), .Ok () =>
      exact absurd ⟨_, hev, .inl ⟨iid', tid, rfl⟩⟩ hnr
    | .session (.inspect _ (.getDecl _)), .Ok _ =>
      rw [hsim.1]; exact ⟨hf, rfl⟩
    | .session (.mkStrName ..), _ | .session (.mkNumName ..), _ | .session (.level ..), _
    | .session (.node ..), _ | .session (.flush _), _ | .session (.checkpoint _), _
    | .session (.commitCheckpoint ..), _ | .session (.whnfUnder ..), _ | .session (.inferUnder ..), _
    | .session (.defEqUnder ..), _ | .session (.inspect _ (.getDecl _)), .Err _
    | .session (.inspect _ (.nameKey _)), _ | .session (.inspect _ (.nameText _)), _
    | .session (.inspect _ .nameCount), _ | .session (.inspect _ (.getLevel _)), _
    | .session (.inspect _ (.getNode _)), _ | .session (.inspect _ .termCounts), _
    | .session (.inspect _ (.visibleConstant _)), _ | .session (.inspect _ (.declared _)), _
    | .session (.inspect _ (.repeated _)), _ | .session (.inspect _ .viewGeneration), _
    | .session (.viewOp ..), _
    | .session (.releaseCheckingMemory _), _ | .session (.takeRelease _), _ =>
      obtain ⟨tids, tids', hs⟩ := hsim
      exact Leap.Statement.modelEventSim_failed_frozen hs (fun ⟨_, h⟩ => by cases h) hf
    | .newRoot _, _ | .thaw _ _, _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Ok _ | .loadBootstrapMappedRoot .., .Ok _ =>
      exact absurd trivial hna
    | .loadBootstrapMapped .., .Err _ | .loadBootstrapMappedRoot .., .Err _
    | .checkerPool _, _ | .cloneCheckers _, _ | .bindCheckers .., _ =>
      subst hsim; exact ⟨hf, rfl⟩
    | .nameNativeModule .., _ | .registerUnexposedDefs .., _ | .enterRootView .., _ =>
      exact ⟨hsim.2 hf, hsim.1⟩
    | .beginModuleArtifact .., .Ok _ =>
      rw [hf] at hsim; cases hsim.1
    | .beginModuleArtifact .., .Err _ =>
      exact hsim.2 hf
    | .commitModuleArtifact iid' cp M prov, .Ok (bytes, hash) =>
      rw [hf] at hsim; cases hsim.2.1
    | .commitModuleArtifact iid' cp M prov, .Err e =>
      have hiid : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput] using hinp
      subst hiid
      have hnoOwn : ¬ MultiProcess.OwnsModule tr i iid' cp :=
        fun ho => hnr ⟨_, hev, .inr (.inr ⟨iid', cp, M, prov, e, rfl, ho⟩)⟩
      dsimp only at hsim
      rw [ite_eq_right hnoOwn] at hsim
      exact hsim.2 hf
    | .rollbackModuleArtifact iid' cp, .Ok () =>
      exact absurd ⟨_, hev, .inr (.inl ⟨iid', cp, rfl⟩)⟩ hnr
    | .rollbackModuleArtifact iid' cp, .Err _ =>
      exact ⟨hsim.2 hf, hsim.1⟩
    | .importModuleArtifact .., .Ok _ =>
      rw [hf] at hsim; cases hsim.1
    | .importModuleArtifact .., .Err _ =>
      exact hsim.2 hf
    | .writeBootstrap .., .Ok _ =>
      rw [hf] at hsim; cases hsim.1
    | .writeBootstrap .., .Err _ =>
      subst hsim; exact ⟨hf, rfl⟩
    | .freeze _, .Ok _ =>
      subst hsim; exact ⟨hf, rfl⟩
    | .freeze _, .Err _ =>
      exact hsim.2 hf

private theorem allRows_subset_of_noRollback_m6 {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {importRen : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : MultiProcess.Transcript}
    (hsim : DagTraceSimAt F W ms importRen kAt k tr)
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    {evJ : MultiProcess.Event} (hevJ : tr[j]? = some evJ) (hinpJ : evJ.input? = some iid)
    (hno : MultiProcess.NoRollbackBetween tr iid (j + 1) i) :
    ∀ r ∈ Model.allRows (kAt k (j + 1) iid).toK.entries,
      r ∈ Model.allRows (kAt k i iid).toK.entries := by
  induction i, hji using Nat.le_induction with
  | base => exact fun _ h => h
  | succ t hjt ih =>
    intro r hr
    have ht : t < tr.length := by omega
    have ih' := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega)) r hr
    have hevt : tr[t]? = some tr[t] := List.getElem?_eq_getElem ht
    have hstep := (hsim.2.2 t iid (by omega)).2.2.2.2.1 tr[t] hevt
    by_cases hinpt : tr[t].input? = some iid
    · have hnr : ¬ MultiProcess.IsRollbackAt tr t := hno t tr[t] hjt (by omega) hevt hinpt
      have hna : ¬ IsAllocEventM6 tr[t] := hsim.2.1 iid j t evJ tr[t] (by omega) hevJ hevt hinpJ hinpt
      exact modelEventSimM6_allRows hstep hnr hna hevt r ih'
    · unfold ModelEventSimM6 at hstep
      rw [ite_eq_left hinpt] at hstep
      rw [hstep]
      exact ih'

private theorem entries_frozen_of_noRollback_m6 {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {importRen : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : MultiProcess.Transcript}
    (hsim : DagTraceSimAt F W ms importRen kAt k tr)
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    {evJ : MultiProcess.Event} (hevJ : tr[j]? = some evJ) (hinpJ : evJ.input? = some iid)
    (hno : MultiProcess.NoRollbackBetween tr iid (j + 1) i) (hf : (kAt k (j + 1) iid).failed = true) :
    (kAt k i iid).failed = true ∧ (kAt k i iid).toK.entries = (kAt k (j + 1) iid).toK.entries := by
  induction i, hji using Nat.le_induction with
  | base => exact ⟨hf, rfl⟩
  | succ t hjt ih =>
    have ht : t < tr.length := by omega
    obtain ⟨hf', he'⟩ := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega))
    have hevt : tr[t]? = some tr[t] := List.getElem?_eq_getElem ht
    have hstep := (hsim.2.2 t iid (by omega)).2.2.2.2.1 tr[t] hevt
    by_cases hinpt : tr[t].input? = some iid
    · have hnr : ¬ MultiProcess.IsRollbackAt tr t := hno t tr[t] hjt (by omega) hevt hinpt
      have hna : ¬ IsAllocEventM6 tr[t] := hsim.2.1 iid j t evJ tr[t] (by omega) hevJ hevt hinpJ hinpt
      obtain ⟨hf'', he''⟩ := modelEventSimM6_failed_frozen hstep hnr hna hevt hf'
      exact ⟨hf'', he''.trans he'⟩
    · unfold ModelEventSimM6 at hstep
      rw [ite_eq_left hinpt] at hstep
      rw [hstep]
      exact ⟨hf', he'⟩

/-- A model trajectory that simulates process `k`'s transcript gives its soundness. -/
theorem soundDagTranscript_of_traceSim {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {importRen : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : MultiProcess.Transcript}
    (hk : F[k]? = some tr)
    (hsim : DagTraceSimAt F W ms importRen kAt k tr) : MultiProcess.SoundProcessTranscript F W ms importRen k tr := by
  let scAt : Nat → InputId → Nat := fun i iid =>
    settledCount (MultiProcess.settledDeclsState F W ms importRen k i iid).decls
  let esAt : Nat → InputId → List Model.Entry := fun i iid =>
    (kAt k i iid).toK.entries.take (scAt i iid)
  have hinvFull : ∀ i, i ≤ tr.length → ∀ iid,
      Model.Inv ⟨(kAt k i iid).toK.entries, List.nil, false⟩ := fun i hi iid =>
    let hI := (hsim.2.2 i iid hi).1
    ⟨hI.base.rows, hI.base.checks, hI.base.spelled, hI.base.refsInCone,
      ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  have hinvAt : ∀ i, i ≤ tr.length → ∀ iid, Model.Inv ⟨esAt i iid, List.nil, false⟩ :=
    fun i hi iid => Leap.Statement.inv_take (hinvFull i hi iid) (scAt i iid)
  have hckAt : ∀ i, i ≤ tr.length → ∀ iid, ∀ e ∈ esAt i iid, e.checked = true := by
    intro i hi iid e he
    have hle := (hsim.2.2 i iid hi).2.2.2.1.settledLeChecked
    dsimp only [esAt] at he
    rw [← Leap.Statement.checkedPrefix_take hle] at he
    exact Leap.Statement.pred_of_mem_takeWhile he
  let P : (i : Nat) → i ≤ tr.length → InputId → Model.Pred := fun i hi iid =>
    canonPred (esAt i iid) (hinvAt i hi iid) (hckAt i hi iid)
  refine ⟨fun i hi iid => ⟨(P i hi iid).ζ, (P i hi iid).E, Roles.ofModel (P i hi iid).ρ⟩,
    ?_, ?_, ?_⟩
  · intro i hi iid
    obtain ⟨hI, hQ, -, hSync, -, -⟩ := hsim.2.2 i iid hi
    have hacc : MultiProcess.settledDecls F W ms importRen k i iid = (esAt i iid).map (·.decl) :=
      hSync.accepted_eq
    refine ⟨(P i hi iid).wf, ?_, ?_, ?_⟩
    · change Realizes (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
        (MultiProcess.settledDecls F W ms importRen k i iid)
      rw [hacc]
      exact canonPred_realizes (esAt i iid) (hinvAt i hi iid) (hckAt i hi iid)
    · intro j ev hji hev hinp hsince
      change MultiProcess.InspectAnswerHolds (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
        (MultiProcess.settledDecls F W ms importRen k i iid) (ms k (j + 1) iid) ev
      rcases ev with ⟨c, ret⟩
      cases c with
      | session sc =>
        cases sc with
        | inspect iid' op =>
          cases op with
          | getDecl rawName =>
            cases ret with
            | Err _ => exact trivial
            | Ok rawRow =>
              have hiid : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
              subst hiid
              have hstepJ := (hsim.2.2 j iid' (by omega)).2.2.2.2.1 _ hev
              have hinvJ := (hsim.2.2 j iid' (by omega)).1
              simp only [ModelEventSimM6, MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput, ne_eq,
                not_true_eq_false, ↓reduceIte] at hstepJ
              obtain ⟨hkeq, nm, row, hnm, hread, hname, hin, hex⟩ := hstepJ
              have hmaskName : ∀ (masked : List Model.MaskedDef) (r : Model.Row),
                  (Model.maskRow masked r).name = r.name := by
                intro masked r; unfold Model.maskRow; split <;> rfl
              have hstableMask : ∀ r ∈ Model.allRows (kAt k i iid').toK.entries,
                  r.name = nm → row = eraseQuotMetaRow (Model.maskRow (kAt k j iid').masked r) := by
                cases hf : (kAt k j iid').failed
                · obtain ⟨r_eff, hr_eff, hn_eff⟩ := hex hf
                  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr_eff
                  have hn₀ : r₀.name = nm := by rw [← hmaskName _ r₀]; exact hn_eff
                  have hr₀i : r₀ ∈ Model.allRows (kAt k i iid').toK.entries :=
                    allRows_subset_of_noRollback_m6 hsim hji hi hev hinp hsince r₀
                      (by rw [hkeq]; exact hr₀)
                  intro r hr hn
                  obtain rfl : r = r₀ :=
                    List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup (hinvFull i hi iid'))
                      hr hr₀i (hn.trans hn₀.symm)
                  exact hin (Model.maskRow (kAt k j iid').masked r)
                    (List.mem_map_of_mem hr₀) hn_eff
                · have hf1 : (kAt k (j + 1) iid').failed = true := by
                    rw [hkeq]; exact hf
                  have hfr := (entries_frozen_of_noRollback_m6 hsim hji hi hev hinp hsince hf1).2
                  intro r hr hn
                  rw [hfr, hkeq] at hr
                  exact hin (Model.maskRow (kAt k j iid').masked r)
                    (List.mem_map_of_mem hr) (by rw [hmaskName]; exact hn)
              have hmaskedPart : ∀ r ∈ Model.allRows (kAt k i iid').toK.entries,
                  ∀ m ∈ (kAt k j iid').masked, m.actualName = r.name → r.partialFlag = true := by
                intro r hr m hm hmn
                have hvo := hinvJ.viewOK
                cases hv : (kAt k j iid').view with
                | none => rw [hv] at hvo; simp [Model.ViewOK] at hvo; rw [hvo] at hm; cases hm
                | some v =>
                  rw [hv] at hvo
                  obtain ⟨r₁, hfind, -, hpart, -⟩ := hvo.2.2.2.2 m hm
                  simp only [Model.findRow, List.take_length] at hfind
                  have hr₁j : r₁ ∈ Model.allRows (kAt k j iid').toK.entries :=
                    List.mem_of_find?_eq_some hfind
                  have hr₁n : r₁.name = m.actualName := by
                    simpa using List.find?_some hfind
                  have hr₁i : r₁ ∈ Model.allRows (kAt k i iid').toK.entries :=
                    allRows_subset_of_noRollback_m6 hsim hji hi hev hinp hsince r₁
                      (by rw [hkeq]; exact hr₁j)
                  obtain rfl : r = r₁ :=
                    List.inj_on_of_nodup_map (Leap.Statement.allRows_names_nodup (hinvFull i hi iid'))
                      hr hr₁i (hmn.symm.trans hr₁n.symm)
                  exact hpart
              change InspectAnswerHolds (P i hi iid').E (Roles.ofModel (P i hi iid').ρ)
                (MultiProcess.settledDecls F W ms importRen k i iid') (ms k (j + 1) iid')
                ⟨.inspect iid' (.getDecl rawName), .Ok rawRow⟩
              rw [hacc]
              refine ⟨nm, row, hnm, hread, hname, fun rc hrc => ?_, ?_⟩
              · obtain ⟨row', hrow', rfl⟩ :=
                  List.mem_map.mp (((P i hi iid').denotes.dom nm).mp ⟨rc, hrc⟩)
                have hP := canonPred_rows (esAt i iid') (hinvAt i hi iid') (hckAt i hi iid')
                have hrow'F := hrow'
                rw [hP] at hrow'F
                simp only [Model.logical, List.mem_filter, List.mem_flatMap] at hrow'F
                obtain ⟨⟨e, he, hre⟩, hsafe⟩ := hrow'F
                have hall : row' ∈ Model.allRows (kAt k i iid').toK.entries :=
                  List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take he, hre⟩
                have hrowEq : row = eraseQuotMetaRow row' := by
                  rw [hstableMask row' hall rfl, Model.maskRow_eq_of_safe (hmaskedPart row' hall) hsafe]
                rw [hrowEq]
                exact Leap.Statement.rowMatchesE_eraseQuotMetaRow
                  (Leap.Statement.rowMatchesE_of_pred (Leap.Statement.inv_take (hinvFull i hi iid') (scAt i iid'))
                    hP (canonPred_provenance (esAt i iid') (hinvAt i hi iid') (hckAt i hi iid'))
                    (canonPred_realizes (esAt i iid') (hinvAt i hi iid') (hckAt i hi iid'))
                    hrow' hrc)
              · rintro ⟨d, hd, hflag, hnmd⟩
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
                have he' : e ∈ (kAt k i iid').toK.entries := List.mem_of_mem_take he
                obtain ⟨idxE, hidxE, hei⟩ := List.getElem_of_mem he'
                have hrowsE : Model.RowsOf ((kAt k i iid').toK.entries.take idxE) e.decl e.rows :=
                  (hinvFull i hi iid').rows idxE _ (hei ▸ List.getElem?_eq_getElem hidxE)
                obtain ⟨row', hrow', hname'⟩ :=
                  List.mem_map.mp (Leap.Statement.primaryNames_subset_rowsOf hrowsE nm hnmd)
                have hall : row' ∈ Model.allRows (kAt k i iid').toK.entries :=
                  List.mem_flatMap.mpr ⟨e, he', hrow'⟩
                have hfl : row'.unsafeFlag = true ∨ row'.partialFlag = true :=
                  Leap.Statement.flagged_row_of_rowsOf hrowsE hflag row' hrow'
                rw [hstableMask row' hall hname']
                unfold Model.maskRow
                split
                · left; rfl
                · exact hfl
          | _ => exact trivial
        | _ => exact trivial
      | _ => exact trivial
    · intro ds' hsub hdep hax
      rw [hacc] at hsub hdep
      obtain ⟨ζ', E', ρ', hwf', hreal', hcon'⟩ :=
        m6_depClosed_consistent_take hI hQ hSync.settledLeChecked hsub hdep hax
      exact ⟨⟨ζ', E', ρ'⟩, hwf', hreal', hcon'⟩
  · intro j hj ev iid hev hinp
    change MultiProcess.CallAnswerHolds (P (j + 1) hj iid).E (Roles.ofModel (P (j + 1) hj iid).ρ)
      (ms k (j + 1) iid) ev
    have hstepJ := (hsim.2.2 j iid (by omega)).2.2.2.2.1 ev hev
    have hSync1 := (hsim.2.2 (j + 1) iid hj).2.2.2.1
    have hProws1 : (P (j + 1) hj iid).rows = Model.logical (esAt (j + 1) iid) :=
      canonPred_rows (esAt (j + 1) iid) (hinvAt (j + 1) hj iid) (hckAt (j + 1) hj iid)
    have hrows_full : (∀ p ∈ (MultiProcess.settledDeclsState F W ms importRen k (j + 1) iid).decls, p.2 = true) →
        (P (j + 1) hj iid).rows = Model.logical (kAt k (j + 1) iid).toK.entries := by
      intro hall
      have hsc_len : scAt (j + 1) iid = (kAt k (j + 1) iid).toK.entries.length := by
        dsimp only [scAt]
        rw [Leap.Statement.settledCount_of_all hall]
        have hlen := congrArg List.length hSync1.declsEq
        simpa using hlen
      rw [hProws1]
      dsimp only [esAt]
      rw [hsc_len, List.take_length]
    rcases ev with ⟨c, ret⟩
    cases c with
    | commitModuleArtifact iid' cp arg prov =>
      cases ret with
      | Err _ => exact trivial
      | Ok p =>
        rcases p with ⟨bytes, hash⟩
        simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
        exact hstepJ.1
    | session sc =>
      cases sc with
      | whnfUnder iid' rawPs e n =>
        cases ret with
        | Err _ => exact trivial
        | Ok res =>
          have hiid : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hiid
          simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
          obtain ⟨tids, tids', hsJ⟩ := hstepJ
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsJ
          obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hst, -⟩ := hsJ
          generalize hk1 : (kAt k j iid').toK = k1 at hst
          generalize hk2 : (kAt k (j + 1) iid').toK = k2 at hst
          cases hst with
          | query _ _ hAns =>
            have hall : ∀ p ∈ (MultiProcess.settledDeclsState F W ms importRen k (j + 1) iid').decls, p.2 = true := by
              rw [MultiProcess.settledDeclsState]
              simp only [hk, Option.bind_some, hev, hinp, ne_eq, not_true_eq_false, ↓reduceIte,
                MultiProcess.stepOwn, MultiProcess.SettledState.settle, List.mem_map]
              rintro _ ⟨⟨_, _⟩, -, rfl⟩; rfl
            have hrows' := hrows_full hall
            rw [hk2] at hrows'
            exact Leap.Statement.queryAnswerHolds_whnf_of_model (iid := iid') hrows' hps h₁ h₂ hAns
      | inferUnder iid' rawPs e n =>
        cases ret with
        | Err _ => exact trivial
        | Ok res =>
          have hiid : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
          subst hiid
          simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
          obtain ⟨tids, tids', hsJ⟩ := hstepJ
          simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsJ
          obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hst, -⟩ := hsJ
          generalize hk1 : (kAt k j iid').toK = k1 at hst
          generalize hk2 : (kAt k (j + 1) iid').toK = k2 at hst
          cases hst with
          | query _ _ hAns =>
            have hall : ∀ p ∈ (MultiProcess.settledDeclsState F W ms importRen k (j + 1) iid').decls, p.2 = true := by
              rw [MultiProcess.settledDeclsState]
              simp only [hk, Option.bind_some, hev, hinp, ne_eq, not_true_eq_false, ↓reduceIte,
                MultiProcess.stepOwn, MultiProcess.SettledState.settle, List.mem_map]
              rintro _ ⟨⟨_, _⟩, -, rfl⟩; rfl
            have hrows' := hrows_full hall
            rw [hk2] at hrows'
            exact Leap.Statement.queryAnswerHolds_infer_of_model (iid := iid') hrows' hps h₁ h₂ hAns
      | defEqUnder iid' rawPs a b n =>
        cases ret with
        | Err _ => exact trivial
        | Ok flag =>
          cases flag with
          | false => exact trivial
          | true =>
            have hiid : iid' = iid := by simpa [MultiProcess.Event.input?, MultiProcess.Call.targetInput, Call.targetInput] using hinp
            subst hiid
            simp only [ModelEventSimM6, hinp, ne_eq, not_true_eq_false, ↓reduceIte] at hstepJ
            obtain ⟨tids, tids', hsJ⟩ := hstepJ
            simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsJ
            obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hst, -⟩ := hsJ
            generalize hk1 : (kAt k j iid').toK = k1 at hst
            generalize hk2 : (kAt k (j + 1) iid').toK = k2 at hst
            cases hst with
            | query _ _ hAns =>
              have hall : ∀ p ∈ (MultiProcess.settledDeclsState F W ms importRen k (j + 1) iid').decls, p.2 = true := by
                rw [MultiProcess.settledDeclsState]
                simp only [hk, Option.bind_some, hev, hinp, ne_eq, not_true_eq_false, ↓reduceIte,
                  MultiProcess.stepOwn, MultiProcess.SettledState.settle, List.mem_map]
                rintro _ ⟨⟨_, _⟩, -, rfl⟩; rfl
              have hrows' := hrows_full hall
              rw [hk2] at hrows'
              exact Leap.Statement.queryAnswerHolds_defEq_of_model (iid := iid') hrows' hps h₁ h₂ hAns
      | _ => exact trivial
    | _ => exact trivial
  · intro i₀ i hi₀ hi iid hle hnr
    obtain ⟨hscale, htakeEq⟩ := (hsim.2.2 i iid hi).2.2.2.2.2 i₀ hle hnr
    have hSyncI := (hsim.2.2 i iid hi).2.2.2.1
    have hscI_le : scAt i iid ≤ (kAt k i iid).toK.entries.length :=
      hSyncI.settledLeChecked.trans (Leap.Statement.checkedPrefix_length_le _)
    have hsc0_le : scAt i₀ iid ≤ (esAt i iid).length := by
      dsimp only [esAt]; rw [List.length_take, Nat.min_eq_left hscI_le]; exact hscale
    have hprefix : (esAt i iid).take (scAt i₀ iid) = esAt i₀ iid := by
      dsimp only [esAt]
      rw [List.take_take, Nat.min_eq_left hscale]
      exact htakeEq.symm
    have hcongr :
        canonPred ((esAt i iid).take (scAt i₀ iid)) (Leap.Statement.inv_take (hinvAt i hi iid) (scAt i₀ iid))
          (fun e he => hckAt i hi iid e (List.mem_of_mem_take he)) =
        P i₀ hi₀ iid :=
      canonPred_congr hprefix _ _ _ _
    have hext := canonPred_extends_take (hinvAt i hi iid) (hckAt i hi iid) hsc0_le
    change EnvExtends (P i₀ hi₀ iid).E (Roles.ofModel (P i₀ hi₀ iid).ρ)
      (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
    rw [← hcongr]
    exact hext

/-- Whole-list consistency of one process transcript from its trace simulation: at every prefix and on every input
whose settled declarations use only the standard axioms, they are realized by a well-formed, consistent
environment (`Leap.Statement.consistent_of_whole`). -/
theorem consistentDag_of_traceSim {F : List MultiProcess.Transcript} {W : MultiProcess.ArtifactProvenance F}
    {ms : Nat → Nat → InputId → HandleInterp} {importRen : Model.EventPos → Model.Renaming}
    {kAt : Nat → Nat → InputId → Model.KM} {k : Nat} {tr : MultiProcess.Transcript}
    (hsim : DagTraceSimAt F W ms importRen kAt k tr) :
    ∀ (i : Nat), i ≤ tr.length → ∀ (iid : InputId),
      let ds := MultiProcess.settledDecls F W ms importRen k i iid
      StandardAxioms ds →
      ∃ e : InterpretedEnv,
        Metalean.EnvWF e.env ∧ Realizes e.env e.roles ds ∧ Consistent e.env ∧ HasSetModel e.env := by
  intro i hi iid
  dsimp only
  intro hax
  obtain ⟨hI, -, -, hSync, -, -⟩ := hsim.2.2 i iid hi
  have hinv : Model.Inv ⟨(kAt k i iid).toK.entries, List.nil, false⟩ :=
    ⟨hI.base.rows, hI.base.checks, hI.base.spelled, hI.base.refsInCone,
      ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  have hacc : MultiProcess.settledDecls F W ms importRen k i iid =
      ((kAt k i iid).toK.entries.take
        (settledCount (MultiProcess.settledDeclsState F W ms importRen k i iid).decls)).map (·.decl) :=
    hSync.accepted_eq
  rw [hacc] at hax ⊢
  obtain ⟨ζ, E, ρ, hwf, hreal, hcon, hmod⟩ :=
    Leap.Statement.consistent_of_whole (Leap.Statement.inv_take hinv _)
      (fun e he => by
        rw [← Leap.Statement.checkedPrefix_take hSync.settledLeChecked] at he
        exact Leap.Statement.pred_of_mem_takeWhile he)
      hax
  exact ⟨⟨ζ, E, ρ⟩, hwf, hreal, hcon, hmod⟩

/-- Layer (A) pure multi-process consistency: every wired family of simple-host runs of `pureM6Program` either
exhibits an explicit BLAKE3 collision or is consistent (`MultiProcess.ConsistentFamily`). -/
theorem pure_kernel_consistent_multi_process (lib : StdLibraryLaws)
    {F : List MultiProcess.Transcript} (W : MultiProcess.ArtifactProvenance F)
    (hruns : Layered.Host.SimpleSystem.RunsOf pureM6Program F W) :
    MultiProcess.ConsistentFamily F W := by
  rcases dag_trace_sim W lib hruns with hcoll | ⟨ms, importRen, kAt, hread, hsim⟩
  · exact .inl hcoll
  · exact .inr ⟨ms, importRen, hread, fun k tr hk => consistentDag_of_traceSim (hsim k tr hk)⟩

/-- Layer (A) pure multi-process soundness:
every wired family of simple-host runs of `pureM6Program` either exhibits an explicit BLAKE3 collision
or admits handle meanings and import renamings making every process transcript sound. -/
theorem pure_kernel_sound_multi_process (lib : StdLibraryLaws)
    {F : List MultiProcess.Transcript} (W : MultiProcess.ArtifactProvenance F)
    (hruns : Layered.Host.SimpleSystem.RunsOf pureM6Program F W) :
    MultiProcess.HasBlake3Collision F ∨
    ∃ (ms : Nat → Nat → InputId → HandleInterp)
      (importRen : Model.EventPos → Model.Renaming),
      MultiProcess.ValidFamilyInterp F W ms ∧
      ∀ (k : Nat) (tr : MultiProcess.Transcript), F[k]? = some tr → MultiProcess.SoundProcessTranscript F W ms importRen k tr := by
  rcases dag_trace_sim W lib hruns with hcoll | ⟨ms, importRen, kAt, hread, hsim⟩
  · exact .inl hcoll
  · exact .inr ⟨ms, importRen, hread, fun k tr hk => soundDagTranscript_of_traceSim hk (hsim k tr hk)⟩

/-- Layer (B) per-process fine-host refinement:
every concurrent M6 run of build `b` refines a simple-host run of `pureM6Program` under the same
`relied` write predicate (supplying `relied → published = ev.published`, page-cache / reference-count /
file reply rules, and draw freshness). -/
theorem runsM6_to_simpleHost {b : BuildIdentity}
    {relied : Nat → Prop} {tr : MultiProcess.Transcript}
    (hrun : MultiProcess.Runs b relied tr) :
    Layered.Host.SimpleHost.RunsM6Of pureM6Program relied tr := by
  obtain ⟨pref, ⟨σ, hconc⟩, rfl⟩ := hrun
  exact Layered.Host.M6Refinement.execToConcurrentM6_to_simpleHost hconc

/-- Family-level Layer (B) seam specializing `runsM6_to_simpleHost` at `relied := ReliedWrite W k`. -/
theorem runsM6_to_simpleSystem {b : BuildIdentity}
    {F : List MultiProcess.Transcript} (W : MultiProcess.ArtifactProvenance F)
    (hruns : ∀ (k : Nat) tr, F[k]? = some tr → MultiProcess.Runs b (MultiProcess.UsedSnapshotWrite W k) tr) :
    Layered.Host.SimpleSystem.RunsOf pureM6Program F W :=
  fun k tr hk => runsM6_to_simpleHost (hruns k tr hk)

/-- Assembled proof of the main multi-process soundness theorem (`Leap.Statement.MultiProcess.kernel_sound`),
composed from Layer (B) (`runsM6_to_simpleSystem`) and Layer (A) (`pure_kernel_sound_multi_process`). -/
theorem kernel_sound_multi_process_assembled (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    MultiProcess.KernelSoundConclusion b :=
  ⟨non_vacuous_of_host host, fun _ W hruns =>
    pure_kernel_sound_multi_process host.toStdLibraryLaws W (runsM6_to_simpleSystem W hruns)⟩

/-- Assembled proof of the multi-process consistency theorem (`Leap.Statement.MultiProcess.kernel_consistent`),
composed from Layer (B) (`runsM6_to_simpleSystem`) and Layer (A) (`pure_kernel_consistent_multi_process`). -/
theorem kernel_consistent_multi_process_assembled (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F),
      (∀ (k : Nat) tr, F[k]? = some tr → MultiProcess.Runs b (MultiProcess.UsedSnapshotWrite W k) tr) →
        MultiProcess.ConsistentFamily F W :=
  fun _ W hruns =>
    pure_kernel_consistent_multi_process host.toStdLibraryLaws W (runsM6_to_simpleSystem W hruns)

end Layered.Stateful
