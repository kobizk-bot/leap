import Layered.Stateful.DagTypes
import Layered.Stateful.DagHost
import Layered.Host.PureProgramM6
import LeapRefinement.Host.RunBridge
import LeapRefinement.Host.SessionRefinement
import LeapRefinement.Host.EntrySameHistories
import LeapRefinement.Host.EntryReadsWithin
import LeapRefinement.Host.FineReplies
import LeapRefinement.Host.SessionDraws
import LeapRefinement.Host.SessionCatch
import LeapRefinement.Host.RunReadsWithin
import LeapRefinement.Host.SessionPoolBody
import LeapRefinement.Host.SessionPoolHandles
import LeapRefinement.Host.SameCores
import LeapRefinement.Host.ReadsCores
import LeapRefinement.Host.SessionPagesABI
import LeapRefinement.Host.WriteBootstrapPublication

/-!
# Multi-process host refinement (`Layered.Host.M6Refinement`)

Layer (B) refinement for the multi-process M6 call surface:
connects `RunsM6 b relied tr` to `SimpleHost.RunsM6Of pureM6Program relied tr`
(`runsM6_to_simpleHost`, consumed by `DagSim.runsM6_to_simpleSystem` → `Leap.Statement.MultiProcess.kernel_sound`).

Components:
- Public-state, argument, writeback, leave-state, and caller-drop bridge (`HostStateM6.toSimple`,
  `hostObsM6_apply_afterCallerOps`, `m6ArgsAt_toSimple`, `m6LeaveState_toSimple`).
- Coarse M6 entry bodies (`m6CoarseBody`), `SameHistories` across all 13 `CallM6` arms
  (`m6Entry_sameHistories`), non-file and no-draw read-site bounds (`m6CoarseBody_nonFile`,
  `m6CoarseBody_noTarget_noDraw`, `writeBootstrap_noAtomicUpdate`),
  and the `write_bootstrap` quiescence guard (`writeBootstrap_ok_quiescent`).
- Replayed `ConcurrentRuntimeM6` states, activation history, realized coarse cursor, `FineRowOK`,
  mutex-cell monotonicity (`m6Handle_cells_ne`), and live-handle provenance (`M6LiveHandle`,
  `m6CheckersRun_replyOK`).
- Trace fold (`execToConcurrentM6_runsOf_of_steps`), unrelied/error `writeBootstrap` step
  (`SimpleStepM6.writeBootstrapUnrelied`), stateless reply rules (`fineOp_replyOK_stateless`),
  and the per-call lockstep cursor walk (`execToConcurrentM6_simpleStep`).
- Per-subsystem reply and balance obligations: handle balance (`m6_coarseEntry_handlesBalanced`),
  `catch_worker` (`m6_catchWorker_replyOK`), `handleWait` (`m6_handleWait_replyOK`), checkpoint
  draws (`m6_writeBootstrap_noDraws`, `m6_fineDraws_cursorFor`, `m6_callDraws_fresh`), page-cache
  reads (`m6_pagesGet_replyOK`), and relied bootstrap publication
  (`m6_writeBootstrap_relied_replies`).
-/

set_option autoImplicit false

namespace Layered.Host.M6Refinement

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Generated Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Layered.Host Layered.Stateful

/-! ### 1. Public-state, argument, writeback, leave-state, and caller-drop bridge -/

/-- Forget the internal `nextOwner` counter and thread limits of `HostStateM6`. -/
def _root_.Leap.Statement.MultiProcess.HostState.toSimple (st : MultiProcess.HostState) : SimpleStateM6 where
  inputs := st.inputs
  nextInputId := st.nextInputId
  tokens := st.tokens
  nextTokenEvent := st.nextTokenEvent
  modTokens := st.modTokens
  nextModToken := st.nextModToken
  frozens := st.frozens
  nextFrozenId := st.nextFrozenId
  pools := st.pools
  nextPoolId := st.nextPoolId

theorem hostStateM6_empty_toSimple : MultiProcess.HostState.empty.toSimple = SimpleStateM6.empty := rfl

/-- Applying caller drops and limit updates between M6 calls satisfies `SimpleStateM6.AfterCallerOps`. -/
theorem hostObsM6_apply_afterCallerOps (obs : MultiProcess.HostObs) (st : MultiProcess.HostState) :
    SimpleStateM6.AfterCallerOps st.toSimple (obs.apply st).toSimple := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i inp hi
    simp only [MultiProcess.HostState.toSimple, MultiProcess.HostObs.apply] at hi
    split at hi
    · cases hi
    · exact hi
  · intro t cp ht
    simp only [MultiProcess.HostState.toSimple, MultiProcess.HostObs.apply] at ht
    split at ht
    · cases ht
    · exact ht
  · intro m mcp hm
    simp only [MultiProcess.HostState.toSimple, MultiProcess.HostObs.apply] at hm
    split at hm
    · cases hm
    · exact hm
  · intro f fr hf
    simp only [MultiProcess.HostState.toSimple, MultiProcess.HostObs.apply] at hf
    split at hf
    · cases hf
    · exact hf
  · intro p ch hp
    simp only [MultiProcess.HostState.toSimple, MultiProcess.HostObs.apply] at hp
    split at hp
    · cases hp
    · exact hp

/-- `MappedBytes` coincides with `BackingBytes` by unfolding `Kernel.flat.mapped_bytes`. -/
theorem mappedBytes_to_backingBytes {backing : MultiProcess.Backing} {bytes : List UInt8}
    (h : MultiProcess.MappedBytes backing bytes) : BackingBytes backing bytes := by
  rcases h with ⟨s, hs, hb⟩
  exact ⟨s, hs, hb⟩

/-- Convert fine M6 entry arguments to simple-host M6 entry arguments. -/
def argsM6ToSimple : (c : MultiProcess.Call) → MultiProcess.Args c → SimpleArgsM6 c
  | .session c, a => PLift.up (SessionArgs.toSimple c a.down)
  | .newRoot _, _ => PUnit.unit
  | .nameNativeModule .., a => PLift.up a.down
  | .registerUnexposedDefs .., a => PLift.up a.down
  | .enterRootView .., a => PLift.up a.down
  | .beginModuleArtifact .., a => PLift.up a.down
  | .commitModuleArtifact .., a => PLift.up a.down
  | .rollbackModuleArtifact .., a => PLift.up a.down
  | .importModuleArtifact .., a => PLift.up a.down
  | .writeBootstrap .., a => PLift.up a.down
  | .loadBootstrapMapped .., a => (⟨a.1.val, mappedBytes_to_backingBytes a.1.property⟩, a.2)
  | .loadBootstrapMappedRoot .., a => (⟨a.1.val, mappedBytes_to_backingBytes a.1.property⟩, a.2)
  | .freeze _, a => PLift.up a.down
  | .thaw .., a => PLift.up a.down
  | .checkerPool _, _ => PUnit.unit
  | .cloneCheckers _, a => PLift.up a.down
  | .bindCheckers .., a => PLift.up a.down

/-- Convert fine M6 writebacks to simple-host M6 writebacks. -/
def writebackM6ToSimple : (c : MultiProcess.Call) → (a : MultiProcess.Args c) → (ret : MultiProcess.CallReturn c) →
    MultiProcess.Writeback c a ret → SimpleWritebackM6 c (argsM6ToSimple c a) ret
  | .session c, a, ret, w => SessionWriteback.toSimple c a.down ret w
  | .newRoot _, _, _, w => w
  | .nameNativeModule .., _, _, w => w
  | .registerUnexposedDefs .., _, _, w => w
  | .enterRootView .., _, _, w => w
  | .beginModuleArtifact .., _, _, w => w
  | .commitModuleArtifact .., _, _, w => w
  | .rollbackModuleArtifact .., _, _, w => w
  | .importModuleArtifact .., _, _, w => w
  | .writeBootstrap .., _, _, w => w
  | .loadBootstrapMapped .., _, _, w => w
  | .loadBootstrapMappedRoot .., _, _, w => w
  | .freeze _, _, _, w => w
  | .thaw .., _, _, w => w
  | .checkerPool _, _, _, w => w
  | .cloneCheckers _, _, _, w => w
  | .bindCheckers .., _, _, w => w

/-- Fine M6 argument resolution maps directly to `simpleArgsAtM6` on `st.toSimple`. -/
theorem m6ArgsAt_toSimple {st : MultiProcess.HostState} {c : MultiProcess.Call} {a : MultiProcess.Args c}
    (h : MultiProcess.argsAt st c a) : simpleArgsAtM6 st.toSimple c (argsM6ToSimple c a) := by
  cases c with
  | session sc =>
    cases sc <;>
      simp only [MultiProcess.argsAt, MultiProcess.sessionArgsAt, simpleArgsAtM6, simpleArgsAt,
        MultiProcess.HostState.toSimple, SimpleStateM6.toSession, argsM6ToSimple, SessionArgs.toSimple] at h ⊢ <;>
      exact h
  | _ => exact h

private theorem m6SessionLeaveState_toSimple {st st' : MultiProcess.HostState} {c : Call} {a : SessionArgs c}
    {ret : CallReturn c} {out : SessionWriteback c a ret}
    (h : MultiProcess.sessionLeaveState st c a ret out = some st') :
    (simpleLeaveState st.toSimple.toSession c (SessionArgs.toSimple c a) ret
      (SessionWriteback.toSimple c a ret out)).map st.toSimple.withSession = some st'.toSimple := by
  cases c with
  | inspect _ _ =>
    simp only [MultiProcess.sessionLeaveState] at h
    cases h
    rfl
  | _ =>
    simp only [MultiProcess.sessionLeaveState] at h
    repeat' split at h
    all_goals cases h
    all_goals simp_all [simpleLeaveState, MultiProcess.HostState.toSimple, MultiProcess.HostState.allocInput,
      MultiProcess.HostState.updateInput, MultiProcess.HostState.allocToken, MultiProcess.HostState.dropToken,
      SimpleStateM6.toSession, SimpleStateM6.withSession, SimpleState.allocInput,
      SimpleState.updateInput, SimpleState.allocToken, SimpleState.dropToken,
      SessionArgs.toSimple, SessionWriteback.toSimple]
    all_goals first | rfl | exact ⟨rfl, rfl⟩

/-- Fine M6 leave state updates `st.toSimple` identically to `simpleLeaveStateM6`. -/
theorem m6LeaveState_toSimple {st st' : MultiProcess.HostState} {c : MultiProcess.Call} {a : MultiProcess.Args c}
    {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (h : MultiProcess.leaveState st c a ret out = some st') :
    simpleLeaveStateM6 st.toSimple c (argsM6ToSimple c a) ret (writebackM6ToSimple c a ret out) =
      some st'.toSimple := by
  cases c with
  | session sc => exact m6SessionLeaveState_toSimple h
  | loadBootstrapMapped _ _ _ _ =>
    simp only [MultiProcess.leaveState, MultiProcess.loadLeaveState] at h
    cases ret <;> cases out <;> simp only at h <;> (try cases h)
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, MultiProcess.HostState.toSimple,
          MultiProcess.HostState.allocInput, SimpleStateM6.allocInput, writebackM6ToSimple]
      · cases h
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, writebackM6ToSimple]
      · cases h
  | loadBootstrapMappedRoot _ _ _ _ =>
    simp only [MultiProcess.leaveState, MultiProcess.loadLeaveState] at h
    cases ret <;> cases out <;> simp only at h <;> (try cases h)
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, MultiProcess.HostState.toSimple,
          MultiProcess.HostState.allocInput, SimpleStateM6.allocInput, writebackM6ToSimple]
      · cases h
    · split at h
      · cases h
        simp_all [simpleLeaveStateM6, simpleLoadLeaveState, writebackM6ToSimple]
      · cases h
  | checkerPool _ | cloneCheckers _ =>
    simp only [MultiProcess.leaveState] at h
    split at h
    · cases h
      simp_all [simpleLeaveStateM6, MultiProcess.HostState.toSimple, MultiProcess.HostState.allocPool,
        SimpleStateM6.allocPool, writebackM6ToSimple]
    · cases h
  | bindCheckers _ _ =>
    cases ret
    simp only [MultiProcess.leaveState] at h
    cases Option.some.inj h
    simp [simpleLeaveStateM6, MultiProcess.HostState.toSimple, MultiProcess.HostState.updateInput, MultiProcess.HostState.dropPool,
      SimpleStateM6.updateInput, SimpleStateM6.dropPool, writebackM6ToSimple]
  | _ =>
    simp only [MultiProcess.leaveState] at h
    repeat' split at h
    all_goals try cases h
    all_goals simp_all [simpleLeaveStateM6, MultiProcess.HostState.toSimple, MultiProcess.HostState.allocInput,
      MultiProcess.HostState.updateInput, MultiProcess.HostState.dropInput, MultiProcess.HostState.allocModToken,
      MultiProcess.HostState.dropModToken, MultiProcess.HostState.allocFrozen, SimpleStateM6.allocInput,
      SimpleStateM6.updateInput, SimpleStateM6.dropInput, SimpleStateM6.allocModToken,
      SimpleStateM6.dropModToken, SimpleStateM6.allocFrozen, argsM6ToSimple, writebackM6ToSimple]

/-! ### 2. Coarse M6 entries, `SameHistories`, `ReadsWithin`, and `writeBootstrap` quiescence -/

/-- The coarse (`pureSignature`) body for each M6 call arm. -/
noncomputable def m6CoarseBody (c : MultiProcess.Call) (args : MultiProcess.Args c) :
    Body pureSignature (MultiProcess.entryCode c args).Output :=
  match c, args with
  | .session c, args => (coarseEntry c args.down).body
  | .newRoot threads, _ => Leap.Host.Twin.Body.Kernel.parse.Input.new_root threads
  | .nameNativeModule _ idx nm, args =>
      Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module args.down.val idx
        (stringToStr nm args.down.property)
  | .registerUnexposedDefs _ idx names, args =>
      Leap.Host.Twin.Body.Kernel.parse.views.Input.register_unexposed_defs args.down.val idx
        (Leap.Statement.MultiProcess.abiSlice names args.down.property)
  | .enterRootView _ idx nm imports mask exposeAll exposed, args =>
      Leap.Host.Twin.Body.Kernel.parse.views.Input.enter_root_view args.down.val idx
        (stringToStr nm args.down.property.1)
        (Leap.Statement.MultiProcess.abiSlice imports args.down.property.2.1)
        (Leap.Statement.MultiProcess.abiSlice mask args.down.property.2.2.1) exposeAll (Leap.Statement.MultiProcess.abiSlice exposed args.down.property.2.2.2)
  | .beginModuleArtifact _ _, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact args.down.1 args.down.2.val
  | .commitModuleArtifact _ _ _ prov, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
        args.down.1 args.down.2.1 args.down.2.2.val (MultiProcess.abiProvenance prov)
  | .rollbackModuleArtifact _ _, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact args.down.1 args.down.2
  | .importModuleArtifact _ _ bytes hash, args =>
      Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
        args.down.1 args.down.2.1.val
        (Leap.Statement.MultiProcess.abiBytes bytes args.down.2.2.down)
        (Leap.Statement.MultiProcess.abiDigest hash)
  | .writeBootstrap _ path secs tc, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap args.down.1 (MultiProcess.pathOfString path)
        (MultiProcess.abiSections secs args.down.2.down) (Leap.Statement.MultiProcess.abiDigest tc)
  | .loadBootstrapMapped _ secs tc threads, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped args.1.val
        (MultiProcess.abiSections secs args.2.down) (Leap.Statement.MultiProcess.abiDigest tc) threads
  | .loadBootstrapMappedRoot _ secs tc threads, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root args.1.val
        (MultiProcess.abiSections secs args.2.down) (Leap.Statement.MultiProcess.abiDigest tc) threads
  | .freeze _, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze args.down
  | .thaw _ threads, args =>
      Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw' args.down threads
  | .checkerPool nm, _ =>
      Leap.Host.Twin.Body.Kernel.parse.checkers.pool nm
  | .cloneCheckers _, args =>
      Body.lift (parse.checkers.Checkers.Insts.CoreCloneClone.clone args.down)
  | .bindCheckers _ _, args =>
      Body.lift (parse.Input.bind_checkers args.down.1 args.down.2)

private theorem m6CoarseBody_pure_newRoot (threads : NonZeroUsize)
    (args : MultiProcess.Args (.newRoot threads)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.newRoot threads)) (out : MultiProcess.Writeback (.newRoot threads) args ret)
    (h : (m6CoarseBody (.newRoot threads) args).eval (m6CoarseBody (.newRoot threads) args).entry cs =
      .ok ((MultiProcess.entryCode (.newRoot threads) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.newRoot threads) (argsM6ToSimple (.newRoot threads) args) cs =
      .ok (simplePackM6 (.newRoot threads) (argsM6ToSimple (.newRoot threads) args) ret
        (writebackM6ToSimple (.newRoot threads) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_nameNativeModule (iid : InputId) (idx : U32) (nm : String)
    (args : MultiProcess.Args (.nameNativeModule iid idx nm)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.nameNativeModule iid idx nm)) (out : MultiProcess.Writeback (.nameNativeModule iid idx nm) args ret)
    (h : (m6CoarseBody (.nameNativeModule iid idx nm) args).eval (m6CoarseBody (.nameNativeModule iid idx nm) args).entry cs =
      .ok ((MultiProcess.entryCode (.nameNativeModule iid idx nm) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.nameNativeModule iid idx nm) (argsM6ToSimple (.nameNativeModule iid idx nm) args) cs =
      .ok (simplePackM6 (.nameNativeModule iid idx nm) (argsM6ToSimple (.nameNativeModule iid idx nm) args) ret
        (writebackM6ToSimple (.nameNativeModule iid idx nm) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_registerUnexposedDefs (iid : InputId) (idx : U32) (names : List U32)
    (args : MultiProcess.Args (.registerUnexposedDefs iid idx names)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.registerUnexposedDefs iid idx names)) (out : MultiProcess.Writeback (.registerUnexposedDefs iid idx names) args ret)
    (h : (m6CoarseBody (.registerUnexposedDefs iid idx names) args).eval (m6CoarseBody (.registerUnexposedDefs iid idx names) args).entry cs =
      .ok ((MultiProcess.entryCode (.registerUnexposedDefs iid idx names) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.registerUnexposedDefs iid idx names) (argsM6ToSimple (.registerUnexposedDefs iid idx names) args) cs =
      .ok (simplePackM6 (.registerUnexposedDefs iid idx names) (argsM6ToSimple (.registerUnexposedDefs iid idx names) args) ret
        (writebackM6ToSimple (.registerUnexposedDefs iid idx names) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_enterRootView (iid : InputId) (idx : U32) (nm : String) (imports : List U32) (mask : List (U32 × U32)) (exposeAll : Bool) (exposed : List U32)
    (args : MultiProcess.Args (.enterRootView iid idx nm imports mask exposeAll exposed)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.enterRootView iid idx nm imports mask exposeAll exposed)) (out : MultiProcess.Writeback (.enterRootView iid idx nm imports mask exposeAll exposed) args ret)
    (h : (m6CoarseBody (.enterRootView iid idx nm imports mask exposeAll exposed) args).eval (m6CoarseBody (.enterRootView iid idx nm imports mask exposeAll exposed) args).entry cs =
      .ok ((MultiProcess.entryCode (.enterRootView iid idx nm imports mask exposeAll exposed) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.enterRootView iid idx nm imports mask exposeAll exposed) (argsM6ToSimple (.enterRootView iid idx nm imports mask exposeAll exposed) args) cs =
      .ok (simplePackM6 (.enterRootView iid idx nm imports mask exposeAll exposed) (argsM6ToSimple (.enterRootView iid idx nm imports mask exposeAll exposed) args) ret
        (writebackM6ToSimple (.enterRootView iid idx nm imports mask exposeAll exposed) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_beginModuleArtifact (iid : InputId) (arg : MultiProcess.AbiModuleArg)
    (args : MultiProcess.Args (.beginModuleArtifact iid arg)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.beginModuleArtifact iid arg)) (out : MultiProcess.Writeback (.beginModuleArtifact iid arg) args ret)
    (h : (m6CoarseBody (.beginModuleArtifact iid arg) args).eval (m6CoarseBody (.beginModuleArtifact iid arg) args).entry cs =
      .ok ((MultiProcess.entryCode (.beginModuleArtifact iid arg) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.beginModuleArtifact iid arg) (argsM6ToSimple (.beginModuleArtifact iid arg) args) cs =
      .ok (simplePackM6 (.beginModuleArtifact iid arg) (argsM6ToSimple (.beginModuleArtifact iid arg) args) ret
        (writebackM6ToSimple (.beginModuleArtifact iid arg) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_commitModuleArtifact_source (iid : InputId) (cp : MultiProcess.ModuleTokenId) (arg : MultiProcess.AbiModuleArg)
    (args : MultiProcess.Args (.commitModuleArtifact iid cp arg .source)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.commitModuleArtifact iid cp arg .source)) (out : MultiProcess.Writeback (.commitModuleArtifact iid cp arg .source) args ret)
    (h : (m6CoarseBody (.commitModuleArtifact iid cp arg .source) args).eval (m6CoarseBody (.commitModuleArtifact iid cp arg .source) args).entry cs =
      .ok ((MultiProcess.entryCode (.commitModuleArtifact iid cp arg .source) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.commitModuleArtifact iid cp arg .source) (argsM6ToSimple (.commitModuleArtifact iid cp arg .source) args) cs =
      .ok (simplePackM6 (.commitModuleArtifact iid cp arg .source) (argsM6ToSimple (.commitModuleArtifact iid cp arg .source) args) ret
        (writebackM6ToSimple (.commitModuleArtifact iid cp arg .source) args ret out), List.nil) := by
  rcases args with ⟨⟨inp, mcp, rawMod⟩⟩
  rcases out with ⟨inp', raw⟩
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6, SimpleOutputM6,
    Leap.Statement.MultiProcess.abiProvenance] at h ⊢
  exact h

private theorem m6CoarseBody_pure_commitModuleArtifact_standIn (iid : InputId) (cp : MultiProcess.ModuleTokenId) (arg : MultiProcess.AbiModuleArg)
    (args : MultiProcess.Args (.commitModuleArtifact iid cp arg .standIn)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.commitModuleArtifact iid cp arg .standIn)) (out : MultiProcess.Writeback (.commitModuleArtifact iid cp arg .standIn) args ret)
    (h : (m6CoarseBody (.commitModuleArtifact iid cp arg .standIn) args).eval (m6CoarseBody (.commitModuleArtifact iid cp arg .standIn) args).entry cs =
      .ok ((MultiProcess.entryCode (.commitModuleArtifact iid cp arg .standIn) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.commitModuleArtifact iid cp arg .standIn) (argsM6ToSimple (.commitModuleArtifact iid cp arg .standIn) args) cs =
      .ok (simplePackM6 (.commitModuleArtifact iid cp arg .standIn) (argsM6ToSimple (.commitModuleArtifact iid cp arg .standIn) args) ret
        (writebackM6ToSimple (.commitModuleArtifact iid cp arg .standIn) args ret out), List.nil) := by
  rcases args with ⟨⟨inp, mcp, rawMod⟩⟩
  rcases out with ⟨inp', raw⟩
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6, SimpleOutputM6,
    Leap.Statement.MultiProcess.abiProvenance] at h ⊢
  exact h

private theorem m6CoarseBody_pure_commitModuleArtifact_stockBootstrap (iid : InputId) (cp : MultiProcess.ModuleTokenId) (arg : MultiProcess.AbiModuleArg)
    (args : MultiProcess.Args (.commitModuleArtifact iid cp arg .stockBootstrap)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.commitModuleArtifact iid cp arg .stockBootstrap)) (out : MultiProcess.Writeback (.commitModuleArtifact iid cp arg .stockBootstrap) args ret)
    (h : (m6CoarseBody (.commitModuleArtifact iid cp arg .stockBootstrap) args).eval (m6CoarseBody (.commitModuleArtifact iid cp arg .stockBootstrap) args).entry cs =
      .ok ((MultiProcess.entryCode (.commitModuleArtifact iid cp arg .stockBootstrap) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.commitModuleArtifact iid cp arg .stockBootstrap) (argsM6ToSimple (.commitModuleArtifact iid cp arg .stockBootstrap) args) cs =
      .ok (simplePackM6 (.commitModuleArtifact iid cp arg .stockBootstrap) (argsM6ToSimple (.commitModuleArtifact iid cp arg .stockBootstrap) args) ret
        (writebackM6ToSimple (.commitModuleArtifact iid cp arg .stockBootstrap) args ret out), List.nil) := by
  rcases args with ⟨⟨inp, mcp, rawMod⟩⟩
  rcases out with ⟨inp', raw⟩
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6, SimpleOutputM6,
    Leap.Statement.MultiProcess.abiProvenance] at h ⊢
  exact h

private theorem m6CoarseBody_pure_commitModuleArtifact (iid : InputId) (cp : MultiProcess.ModuleTokenId) (arg : MultiProcess.AbiModuleArg) (prov : Model.Provenance)
    (args : MultiProcess.Args (.commitModuleArtifact iid cp arg prov)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.commitModuleArtifact iid cp arg prov)) (out : MultiProcess.Writeback (.commitModuleArtifact iid cp arg prov) args ret)
    (h : (m6CoarseBody (.commitModuleArtifact iid cp arg prov) args).eval (m6CoarseBody (.commitModuleArtifact iid cp arg prov) args).entry cs =
      .ok ((MultiProcess.entryCode (.commitModuleArtifact iid cp arg prov) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.commitModuleArtifact iid cp arg prov) (argsM6ToSimple (.commitModuleArtifact iid cp arg prov) args) cs =
      .ok (simplePackM6 (.commitModuleArtifact iid cp arg prov) (argsM6ToSimple (.commitModuleArtifact iid cp arg prov) args) ret
        (writebackM6ToSimple (.commitModuleArtifact iid cp arg prov) args ret out), List.nil) := by
  cases prov with
  | source => exact m6CoarseBody_pure_commitModuleArtifact_source iid cp arg args cs ret out h
  | standIn => exact m6CoarseBody_pure_commitModuleArtifact_standIn iid cp arg args cs ret out h
  | stockBootstrap => exact m6CoarseBody_pure_commitModuleArtifact_stockBootstrap iid cp arg args cs ret out h

private theorem m6CoarseBody_pure_rollbackModuleArtifact (iid : InputId) (cp : MultiProcess.ModuleTokenId)
    (args : MultiProcess.Args (.rollbackModuleArtifact iid cp)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.rollbackModuleArtifact iid cp)) (out : MultiProcess.Writeback (.rollbackModuleArtifact iid cp) args ret)
    (h : (m6CoarseBody (.rollbackModuleArtifact iid cp) args).eval (m6CoarseBody (.rollbackModuleArtifact iid cp) args).entry cs =
      .ok ((MultiProcess.entryCode (.rollbackModuleArtifact iid cp) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.rollbackModuleArtifact iid cp) (argsM6ToSimple (.rollbackModuleArtifact iid cp) args) cs =
      .ok (simplePackM6 (.rollbackModuleArtifact iid cp) (argsM6ToSimple (.rollbackModuleArtifact iid cp) args) ret
        (writebackM6ToSimple (.rollbackModuleArtifact iid cp) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_importModuleArtifact (iid : InputId) (arg : MultiProcess.AbiModuleArg) (bytes : List UInt8) (hash : Model.Digest)
    (args : MultiProcess.Args (.importModuleArtifact iid arg bytes hash)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.importModuleArtifact iid arg bytes hash)) (out : MultiProcess.Writeback (.importModuleArtifact iid arg bytes hash) args ret)
    (h : (m6CoarseBody (.importModuleArtifact iid arg bytes hash) args).eval (m6CoarseBody (.importModuleArtifact iid arg bytes hash) args).entry cs =
      .ok ((MultiProcess.entryCode (.importModuleArtifact iid arg bytes hash) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.importModuleArtifact iid arg bytes hash) (argsM6ToSimple (.importModuleArtifact iid arg bytes hash) args) cs =
      .ok (simplePackM6 (.importModuleArtifact iid arg bytes hash) (argsM6ToSimple (.importModuleArtifact iid arg bytes hash) args) ret
        (writebackM6ToSimple (.importModuleArtifact iid arg bytes hash) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_writeBootstrap (iid : InputId) (path : String) (secs : List (U32 × Model.Digest)) (tc : Model.Digest)
    (args : MultiProcess.Args (.writeBootstrap iid path secs tc)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.writeBootstrap iid path secs tc)) (out : MultiProcess.Writeback (.writeBootstrap iid path secs tc) args ret)
    (h : (m6CoarseBody (.writeBootstrap iid path secs tc) args).eval (m6CoarseBody (.writeBootstrap iid path secs tc) args).entry cs =
      .ok ((MultiProcess.entryCode (.writeBootstrap iid path secs tc) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.writeBootstrap iid path secs tc) (argsM6ToSimple (.writeBootstrap iid path secs tc) args) cs =
      .ok (simplePackM6 (.writeBootstrap iid path secs tc) (argsM6ToSimple (.writeBootstrap iid path secs tc) args) ret
        (writebackM6ToSimple (.writeBootstrap iid path secs tc) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_loadBootstrapMapped (bytes : List UInt8) (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
    (args : MultiProcess.Args (.loadBootstrapMapped bytes secs tc threads)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.loadBootstrapMapped bytes secs tc threads)) (out : MultiProcess.Writeback (.loadBootstrapMapped bytes secs tc threads) args ret)
    (h : (m6CoarseBody (.loadBootstrapMapped bytes secs tc threads) args).eval (m6CoarseBody (.loadBootstrapMapped bytes secs tc threads) args).entry cs =
      .ok ((MultiProcess.entryCode (.loadBootstrapMapped bytes secs tc threads) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.loadBootstrapMapped bytes secs tc threads) (argsM6ToSimple (.loadBootstrapMapped bytes secs tc threads) args) cs =
      .ok (simplePackM6 (.loadBootstrapMapped bytes secs tc threads) (argsM6ToSimple (.loadBootstrapMapped bytes secs tc threads) args) ret
        (writebackM6ToSimple (.loadBootstrapMapped bytes secs tc threads) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_loadBootstrapMappedRoot (bytes : List UInt8) (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
    (args : MultiProcess.Args (.loadBootstrapMappedRoot bytes secs tc threads)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.loadBootstrapMappedRoot bytes secs tc threads)) (out : MultiProcess.Writeback (.loadBootstrapMappedRoot bytes secs tc threads) args ret)
    (h : (m6CoarseBody (.loadBootstrapMappedRoot bytes secs tc threads) args).eval (m6CoarseBody (.loadBootstrapMappedRoot bytes secs tc threads) args).entry cs =
      .ok ((MultiProcess.entryCode (.loadBootstrapMappedRoot bytes secs tc threads) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.loadBootstrapMappedRoot bytes secs tc threads) (argsM6ToSimple (.loadBootstrapMappedRoot bytes secs tc threads) args) cs =
      .ok (simplePackM6 (.loadBootstrapMappedRoot bytes secs tc threads) (argsM6ToSimple (.loadBootstrapMappedRoot bytes secs tc threads) args) ret
        (writebackM6ToSimple (.loadBootstrapMappedRoot bytes secs tc threads) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_freeze (iid : InputId)
    (args : MultiProcess.Args (.freeze iid)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.freeze iid)) (out : MultiProcess.Writeback (.freeze iid) args ret)
    (h : (m6CoarseBody (.freeze iid) args).eval (m6CoarseBody (.freeze iid) args).entry cs =
      .ok ((MultiProcess.entryCode (.freeze iid) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.freeze iid) (argsM6ToSimple (.freeze iid) args) cs =
      .ok (simplePackM6 (.freeze iid) (argsM6ToSimple (.freeze iid) args) ret
        (writebackM6ToSimple (.freeze iid) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_thaw (fid : MultiProcess.FrozenId) (threads : NonZeroUsize)
    (args : MultiProcess.Args (.thaw fid threads)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.thaw fid threads)) (out : MultiProcess.Writeback (.thaw fid threads) args ret)
    (h : (m6CoarseBody (.thaw fid threads) args).eval (m6CoarseBody (.thaw fid threads) args).entry cs =
      .ok ((MultiProcess.entryCode (.thaw fid threads) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.thaw fid threads) (argsM6ToSimple (.thaw fid threads) args) cs =
      .ok (simplePackM6 (.thaw fid threads) (argsM6ToSimple (.thaw fid threads) args) ret
        (writebackM6ToSimple (.thaw fid threads) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_checkerPool (nm : String)
    (args : MultiProcess.Args (.checkerPool nm)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.checkerPool nm)) (out : MultiProcess.Writeback (.checkerPool nm) args ret)
    (h : (m6CoarseBody (.checkerPool nm) args).eval (m6CoarseBody (.checkerPool nm) args).entry cs =
      .ok ((MultiProcess.entryCode (.checkerPool nm) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.checkerPool nm) (argsM6ToSimple (.checkerPool nm) args) cs =
      .ok (simplePackM6 (.checkerPool nm) (argsM6ToSimple (.checkerPool nm) args) ret
        (writebackM6ToSimple (.checkerPool nm) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, BodyImplementation.implementation,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  exact h

private theorem m6CoarseBody_pure_cloneCheckers (pid : MultiProcess.PoolId)
    (args : MultiProcess.Args (.cloneCheckers pid)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.cloneCheckers pid)) (out : MultiProcess.Writeback (.cloneCheckers pid) args ret)
    (h : (m6CoarseBody (.cloneCheckers pid) args).eval (m6CoarseBody (.cloneCheckers pid) args).entry cs =
      .ok ((MultiProcess.entryCode (.cloneCheckers pid) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.cloneCheckers pid) (argsM6ToSimple (.cloneCheckers pid) args) cs =
      .ok (simplePackM6 (.cloneCheckers pid) (argsM6ToSimple (.cloneCheckers pid) args) ret
        (writebackM6ToSimple (.cloneCheckers pid) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, Implementation.lift,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  rw [← Body.lift_eval]
  exact h

private theorem m6CoarseBody_pure_bindCheckers (iid : InputId) (pid : MultiProcess.PoolId)
    (args : MultiProcess.Args (.bindCheckers iid pid)) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn (.bindCheckers iid pid)) (out : MultiProcess.Writeback (.bindCheckers iid pid) args ret)
    (h : (m6CoarseBody (.bindCheckers iid pid) args).eval (m6CoarseBody (.bindCheckers iid pid) args).entry cs =
      .ok ((MultiProcess.entryCode (.bindCheckers iid pid) args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry (.bindCheckers iid pid) (argsM6ToSimple (.bindCheckers iid pid) args) cs =
      .ok (simplePackM6 (.bindCheckers iid pid) (argsM6ToSimple (.bindCheckers iid pid) args) ret
        (writebackM6ToSimple (.bindCheckers iid pid) args ret out), List.nil) := by
  dsimp only [pureM6Program, pureM6Impl, Implementation.lift,
    m6CoarseBody, MultiProcess.entryCode, argsM6ToSimple, writebackM6ToSimple, simplePackM6] at h ⊢
  rw [← Body.lift_eval]
  exact h

/-- Evaluating `m6CoarseBody` yields an evaluation of `pureM6Program.entry`. -/
theorem m6CoarseBody_pure (c : MultiProcess.Call) (args : MultiProcess.Args c) (cs : Cursor pureSignature)
    (ret : MultiProcess.CallReturn c) (out : MultiProcess.Writeback c args ret)
    (h : (m6CoarseBody c args).eval (m6CoarseBody c args).entry cs =
      .ok ((MultiProcess.entryCode c args).pack ⟨ret, out⟩, List.nil)) :
    pureM6Program.entry c (argsM6ToSimple c args) cs =
      .ok (simplePackM6 c (argsM6ToSimple c args) ret (writebackM6ToSimple c args ret out), List.nil) := by
  cases c with
  | session sc => exact (coarseEntry sc args.down).pure cs ret out h
  | newRoot threads => exact m6CoarseBody_pure_newRoot threads args cs ret out h
  | nameNativeModule iid idx nm => exact m6CoarseBody_pure_nameNativeModule iid idx nm args cs ret out h
  | registerUnexposedDefs iid idx names => exact m6CoarseBody_pure_registerUnexposedDefs iid idx names args cs ret out h
  | enterRootView iid idx nm imports mask exposeAll exposed => exact m6CoarseBody_pure_enterRootView iid idx nm imports mask exposeAll exposed args cs ret out h
  | beginModuleArtifact iid arg => exact m6CoarseBody_pure_beginModuleArtifact iid arg args cs ret out h
  | commitModuleArtifact iid cp arg prov => exact m6CoarseBody_pure_commitModuleArtifact iid cp arg prov args cs ret out h
  | rollbackModuleArtifact iid cp => exact m6CoarseBody_pure_rollbackModuleArtifact iid cp args cs ret out h
  | importModuleArtifact iid arg bytes hash => exact m6CoarseBody_pure_importModuleArtifact iid arg bytes hash args cs ret out h
  | writeBootstrap iid path secs tc => exact m6CoarseBody_pure_writeBootstrap iid path secs tc args cs ret out h
  | loadBootstrapMapped bytes secs tc threads => exact m6CoarseBody_pure_loadBootstrapMapped bytes secs tc threads args cs ret out h
  | loadBootstrapMappedRoot bytes secs tc threads => exact m6CoarseBody_pure_loadBootstrapMappedRoot bytes secs tc threads args cs ret out h
  | freeze iid => exact m6CoarseBody_pure_freeze iid args cs ret out h
  | thaw fid threads => exact m6CoarseBody_pure_thaw fid threads args cs ret out h
  | checkerPool nm => exact m6CoarseBody_pure_checkerPool nm args cs ret out h
  | cloneCheckers pid => exact m6CoarseBody_pure_cloneCheckers pid args cs ret out h
  | bindCheckers iid pid => exact m6CoarseBody_pure_bindCheckers iid pid args cs ret out h

/-- Every M6 entry body admits the same histories as its expanded coarse body. -/
theorem m6Entry_sameHistories (c : MultiProcess.Call) (args : MultiProcess.Args c) :
    Body.SameHistories (MultiProcess.entryCode c args).body ((m6CoarseBody c args).expand Twin.fineOp) := by
  cases c with
  | session sc => exact sessionEntry_sameHistories sc args.down
  | cloneCheckers _ =>
    dsimp only [MultiProcess.entryCode, m6CoarseBody]
    exact (Body.expand_lift _ Twin.fineOp).symm
  | bindCheckers _ _ =>
    dsimp only [MultiProcess.entryCode, m6CoarseBody]
    exact (Body.expand_lift _ Twin.fineOp).symm
  | _ => same_histories

/-- Pure sites reachable outside `writeBootstrap` (no file-staging or rename sites). -/
def m6NonFileSite : PureSite → Bool
  | .stagedCreate | .bufWriteAll | .bufStreamPosition | .bufSeek | .bufFlush
  | .bufIntoInner | .fileSyncAll | .fsRename | .fsRemoveFile => false
  | _ => true

/-- Every M6 entry other than `writeBootstrap` reads no file-staging or rename sites. -/
theorem m6CoarseBody_nonFile (c : MultiProcess.Call) (args : MultiProcess.Args c)
    (h : ∀ iid p secs tc, c ≠ .writeBootstrap iid p secs tc) :
    (m6CoarseBody c args).ReadsWithin (fun s => m6NonFileSite s = true) := by
  cases c with
  | session sc =>
    cases sc with
    | inspect _ op => cases op <;> reads_within
    | viewOp _ op => cases op <;> reads_within
    | _ => reads_within
  | writeBootstrap iid p secs tc => exact (h iid p secs tc rfl).elim
  | cloneCheckers _ =>
    dsimp only [m6CoarseBody]
    exact Body.ReadsWithin.lift _
  | bindCheckers _ _ =>
    dsimp only [m6CoarseBody]
    exact Body.ReadsWithin.lift _
  | _ => reads_within

/-- Every M6 entry with `CallM6.targetInput c = none` reads no `.nextCheckpoint` site. -/
theorem m6CoarseBody_noTarget_noDraw (c : MultiProcess.Call) (args : MultiProcess.Args c)
    (h : MultiProcess.Call.targetInput c = none) :
    (m6CoarseBody c args).ReadsWithin (fun (s : PureSite) => s ≠ .nextCheckpoint) := by
  cases c with
  | session sc =>
    cases sc with
    | newInput _ => reads_within
    | _ => simp only [MultiProcess.Call.targetInput, Leap.Statement.Call.targetInput] at h; cases h
  | newRoot _ => reads_within
  | loadBootstrapMapped _ _ _ _ => reads_within
  | loadBootstrapMappedRoot _ _ _ _ => reads_within
  | thaw _ _ => reads_within
  | checkerPool _ => reads_within
  | cloneCheckers _ =>
    dsimp only [m6CoarseBody]
    exact Body.ReadsWithin.lift _
  | _ => simp [MultiProcess.Call.targetInput] at h

/-- `write_bootstrap`'s fine body reads no `.atomicUpdate` site. -/
theorem writeBootstrap_noAtomicUpdate (inp : parse.Input) (dest : std.path.Path)
    (secs : Slice (Std.U32 × Array Std.U8 32#usize)) (tc : Array Std.U8 32#usize) :
    (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .atomicUpdate) := by
  reads_within

/-- Any returning `.Ok ()` run of `snapshot::write_bootstrap` passed `ensure_quiescent`,
establishing `inp.transaction_failed = false ∧ inp.jobs.val = []` even when the write is unrelied. -/
theorem writeBootstrap_ok_quiescent {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (Std.U32 × Array Std.U8 32#usize)} {tc : Array Std.U8 32#usize}
    {cs : Cursor pureSignature}
    (h : (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry cs =
      .ok (.Ok (), [])) :
    inp.transaction_failed = false ∧ inp.jobs.val = [] := by
  rw [Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap.eq_body] at h
  obtain ⟨r, hr, hcont⟩ := body_bind_lift_ok h
  cases r with
  | Err e =>
    dsimp only at hcont
    obtain ⟨heq, _⟩ := body_lift_ok hcont
    cases Result.ok_injective heq
  | Ok u =>
    unfold parse.Input.ensure_quiescent at hr
    obtain ⟨r0, _, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
    | Ok _ =>
      obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
      cases b with
      | false =>
        dsimp only at hr
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
      | true =>
        have hjobs : inp.jobs.val = [] := by
          simp [alloc.vec.Vec.is_empty, List.isEmpty_iff] at hb
          exact hb
        dsimp only at hr
        split at hr
        · split at hr
          · split at hr
            · split at hr
              · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
                cases Result.ok_injective hr
              · rename_i hnf
                exact ⟨Bool.eq_false_iff.mpr hnf, hjobs⟩
            · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
              cases Result.ok_injective hr
          · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            cases Result.ok_injective hr
        · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr

/-! ### 3. Replayed `ConcurrentRuntimeM6` states, realized coarse cursor, and `FineRowOK` -/

/-- The sequence of `Resources` along a `ConcurrentRuntimeM6`'s boundary replay. -/
noncomputable def m6States (σ : MultiProcess.ConcurrentRuntime) : Nat → Resources σ.code σ.p :=
  Classical.choose σ.replay.states

theorem m6States_zero (σ : MultiProcess.ConcurrentRuntime) : m6States σ 0 = σ.base :=
  (Classical.choose_spec σ.replay.states).1

theorem m6States_step (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length) :
    BoundaryStep (MultiProcess.publicOps σ.p) σ.atom (σ.log.take j) (m6States σ j) σ.log[j] (m6States σ (j + 1)) := by
  unfold m6States
  simpa using (Classical.choose_spec σ.replay.states).2 j hj

/-- Activation stack history along `σ.log.take j`. -/
theorem m6History (σ : MultiProcess.ConcurrentRuntime) : ∀ j, j ≤ σ.log.length →
    ActivationHistory (σ.log.take j) (m6States σ j).activations := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [List.take_zero, m6States_zero, σ.start.act]
    exact ActivationHistory.empty σ.code
  | succ j ih =>
    intro hj
    rw [List.take_succ_eq_append_getElem (by omega)]
    exact (ih (by omega)).step (m6States_step σ (by omega)).stack

/-- At a `leaveABI` label `σ.log[j]`, the returning activation's `.abi` frame sits on its lane stack. -/
theorem m6AbiMemAtLeave (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∃ anc f u drops, ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane := by
  have hstep := (m6States_step σ hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  change BracketStep σ.code owner _ _ (some (.leave c a ret out)) _ _ at hcur
  generalize (m6States σ j).activations.stack owner.lane = st at hcur
  generalize (m6States σ (j + 1)).activations.stack owner.lane = af at hcur
  generalize (m6States σ (j + 1)).activations.nextTicket = nx at hcur
  generalize hop : (some (.leave c a ret out) : Option (Bracket MultiProcess.abi σ.p)) = op at hcur
  cases hcur with
  | leave _ =>
    cases hop
    exact ⟨none, _, _, _, List.mem_singleton_self _⟩
  | _ => cases hop

/-- At a `leaveABI` label `σ.log[j]`, the pinned M6 entry code finished on `owner`'s binds before `j`. -/
theorem m6FinishedAtLeave (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    (MultiProcess.entryCode c a).body.finished (bindEvents owner (σ.log.take j))
      ((MultiProcess.entryCode c a).pack ⟨ret, out⟩) := by
  have step := (m6States_step σ hj).stack
  rw [hl] at step
  have h := step.finished_abi (m6History σ j (Nat.le_of_lt hj))
  unfold FinishedAt at h
  rw [σ.pinned.abi c a] at h
  simpa [Entry.events, Entry.resourceLeaf] using h

/-- Realized coarse cursor of a returning M6 call at `σ.log[j]`. -/
theorem m6CoarseCursor (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∃ cs, (m6CoarseBody c a).eval (m6CoarseBody c a).entry cs = .ok ((MultiProcess.entryCode c a).pack ⟨ret, out⟩, List.nil) ∧
      RealizedBy Twin.fineOp (cursorFor owner (σ.log.take j)) cs List.nil := by
  have hfin := (m6Entry_sameHistories c a).finished_iff.1 (m6FinishedAtLeave σ hj hl)
  have hev := Body.finished_eval hfin List.nil
  rw [List.append_nil] at hev
  rw [← bindEvents_replies]
  exact Body.expand_split hev

/-- Every fine reply in `cursorFor owner (σ.log.take j)` satisfies `FineRowOK`. -/
theorem m6Cursor_fineRowOK (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j ≤ σ.log.length)
    (owner : Activation σ.p) : AllReplies FineRowOK (cursorFor owner (σ.log.take j)) := by
  intro rep hmem
  unfold cursorFor at hmem
  obtain ⟨l, hlmem, hfilt⟩ := List.mem_filterMap.mp hmem
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp hlmem
  have hil : i < σ.log.length := by
    have : (σ.log.take j).length ≤ j := List.length_take_le j σ.log
    omega
  have hget : σ.log[i] = l := by
    rw [← hli, List.getElem_take]
  have hcells := (m6States_step σ hil).cells
  rw [hget] at hcells
  cases l with
  | mk act obs =>
    cases obs with
    | returnSite r =>
      by_cases heq : act = owner
      · simp [directReply, heq] at hfilt
        subst hfilt
        obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hcells
        obtain ⟨tls, -, hse⟩ := heff
        exact siteEffect_fineRowOK hse
      · simp [directReply, heq] at hfilt
    | _ => cases hfilt

/-! ### 4. M6 leave/enter positions, checkpoint draws, and `SimpleStepsM6` fold -/

/-- Whether a label is an M6 `leaveABI`. -/
def isLeaveM6 {p : Nat} : Option (Label MultiProcess.abi p) → Bool
  | some ⟨_, .leaveABI ..⟩ => true
  | _ => false

/-- Position in `σ.log` of the `k`-th `leaveABI` label. -/
def m6LeavePos (σ : MultiProcess.ConcurrentRuntime) (k : Nat) : Nat :=
  ((List.range σ.log.length).filter fun j => isLeaveM6 σ.log[j]?).getD k 0

/-- Position of the matching `enterABI` for the M6 call leaving at `j`. -/
def m6EnterPos (σ : MultiProcess.ConcurrentRuntime) (j : Nat) : Nat :=
  ((List.range j).filter fun e =>
    match σ.log[e]?, σ.log[j]? with
    | some l, some l' =>
      match l.observation, l'.observation with
      | .enterABI .., .leaveABI .. => decide (l.activation = l'.activation)
      | _, _ => false
    | _, _ => false).getLastD 0

/-- Successful checkpoint draws of the M6 call leaving at position `j`, in log order. -/
def m6CallDraws (σ : MultiProcess.ConcurrentRuntime) (j : Nat) : Draws :=
  match σ.log[j]? with
  | some ⟨owner, .leaveABI c _ _ _⟩ =>
    match MultiProcess.Call.targetInput c with
    | some iid =>
      ((σ.log.take j).drop (m6EnterPos σ j + 1)).filterMap fun l =>
        match l.drawEvent with
        | some (.returned rec) =>
            if rec.call.lane = owner.lane then rec.answer.map fun o => (iid, (⟨o.toBitVec⟩ : U64)) else none
        | _ => none
    | none => []
  | _ => []

/-- Draws of all M6 calls returning before the `k`-th, newest first. -/
def m6DrawsBefore (σ : MultiProcess.ConcurrentRuntime) : Nat → Draws
  | 0 => []
  | k + 1 => (m6CallDraws σ (m6LeavePos σ k)).reverse ++ m6DrawsBefore σ k

/-- `projectLeaveReturnsM6` splits additively over append. -/
private theorem projectLeaveReturnsM6_append {p : Nat} (xs ys : List (Label MultiProcess.abi p)) :
    MultiProcess.projectLeaveReturns (xs ++ ys) = MultiProcess.projectLeaveReturns xs ++ MultiProcess.projectLeaveReturns ys := by
  unfold MultiProcess.projectLeaveReturns
  exact List.filterMap_append

private theorem projectLeaveReturnsM6_length {p : Nat} (log : List (Label MultiProcess.abi p)) :
    (MultiProcess.projectLeaveReturns log).length = ((List.range log.length).filter fun j => isLeaveM6 log[j]?).length := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
    have hcongr : ((List.range l.length).filter fun j => isLeaveM6 (l ++ [x])[j]?) =
        ((List.range l.length).filter fun j => isLeaveM6 l[j]?) := by
      apply List.filter_congr
      intro j hj
      rw [List.getElem?_append_left (List.mem_range.mp hj)]
    rw [hcongr, List.length_append, ← ih, projectLeaveReturnsM6_append, List.length_append]
    congr 1
    simp only [List.filter_cons, List.filter_nil]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    obtain ⟨act, obs⟩ := x
    cases obs <;> rfl

/-- If `σ.log = pre ++ [l] ++ post` with `isLeaveM6 (some l) = true` and `(projectLeaveReturnsM6 pre).length = k`,
then `m6LeavePos σ k = pre.length`. -/
private theorem m6LeavePos_of_split (σ : MultiProcess.ConcurrentRuntime) {pre post : List (Label MultiProcess.abi σ.p)}
    {l : Label MultiProcess.abi σ.p} {k : Nat}
    (hsplit : σ.log = pre ++ l :: post) (hl : isLeaveM6 (some l) = true)
    (hk : (MultiProcess.projectLeaveReturns pre).length = k) :
    m6LeavePos σ k = pre.length := by
  unfold m6LeavePos
  have hlen : σ.log.length = pre.length + 1 + post.length := by
    rw [hsplit]; simp; omega
  have hrange : List.range σ.log.length =
      List.range pre.length ++ [pre.length] ++ (List.range post.length).map (· + (pre.length + 1)) := by
    rw [hlen, List.range_add, List.range_add, List.range_one]
    simp [List.append_assoc, Nat.add_comm]
  rw [hrange, List.filter_append, List.filter_append]
  have hpre_congr : ((List.range pre.length).filter fun j => isLeaveM6 σ.log[j]?) =
      ((List.range pre.length).filter fun j => isLeaveM6 pre[j]?) := by
    apply List.filter_congr
    intro j hj
    rw [hsplit, List.getElem?_append_left (List.mem_range.mp hj)]
  have hmid : ([pre.length].filter fun j => isLeaveM6 σ.log[j]?) = [pre.length] := by
    have hat : σ.log[pre.length]? = some l := by
      rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    simp [hat, hl]
  rw [hpre_congr, hmid]
  have hk_eq : ((List.range pre.length).filter fun j => isLeaveM6 pre[j]?).length = k := by
    rw [← projectLeaveReturnsM6_length, hk]
  have hlt : k < (((List.range pre.length).filter fun j => isLeaveM6 pre[j]?) ++ [pre.length] ++
      ((List.range post.length).map (· + (pre.length + 1))).filter fun j => isLeaveM6 σ.log[j]?).length := by
    simp [hk_eq]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left (by simp [hk_eq]),
    List.getElem_append_right (by omega)]
  simp [hk_eq]

/-- `endStateM6 (pref.take (k + 1)) = pref[k].post`. -/
private theorem endStateM6_take_succ {pref : List MultiProcess.CallEvent} {k : Nat} (hk : k < pref.length) :
    MultiProcess.endState (pref.take (k + 1)) = (pref[k]'hk).post := by
  unfold MultiProcess.endState
  rw [List.take_succ_eq_append_getElem hk, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

/-- Fold per-event `SimpleStepM6` proofs along `pref` into `SimpleHost.RunsM6Of pureM6Program relied`. -/
theorem execToConcurrentM6_runsOf_of_steps {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List MultiProcess.CallEvent} {σ : MultiProcess.ConcurrentRuntime}
    (hconc : MultiProcess.ExecToConcurrent b relied pref σ)
    (hstep : ∀ (k : Nat) (hk : k < pref.length),
      SimpleStepM6 pureM6Program (relied k)
        (m6DrawsBefore σ k) (pref[k]'hk).pre.toSimple
        ⟨(pref[k]'hk).call, (pref[k]'hk).ret⟩
        (pref[k]'hk).post.toSimple (m6DrawsBefore σ (k + 1))) :
    SimpleHost.RunsM6Of pureM6Program relied (pref.map fun ev => ⟨ev.call, ev.ret⟩) := by
  have suffix : ∀ m k, k + m = pref.length →
      SimpleStepsM6 pureM6Program relied k (MultiProcess.endState (pref.take k)).toSimple (m6DrawsBefore σ k)
        ((pref.map fun ev => (⟨ev.call, ev.ret⟩ : MultiProcess.Event)).drop k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [List.drop_of_length_le (by simp; omega)]
      exact .nil
    | succ m ih =>
      intro k hk
      have hlt : k < pref.length := by omega
      have hdrop : (pref.map fun ev => (⟨ev.call, ev.ret⟩ : MultiProcess.Event)).drop k =
          ⟨(pref[k]'hlt).call, (pref[k]'hlt).ret⟩ ::
          ((pref.map fun ev => (⟨ev.call, ev.ret⟩ : MultiProcess.Event)).drop (k + 1)) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hdrop]
      have hpre_eq : (pref[k]'hlt).pre = (pref[k]'hlt).hostObs.apply (MultiProcess.endState (pref.take k)) :=
        (hconc.2.2 k hlt).1
      have hops : SimpleStateM6.AfterCallerOps (MultiProcess.endState (pref.take k)).toSimple (pref[k]'hlt).pre.toSimple := by
        rw [hpre_eq]
        exact hostObsM6_apply_afterCallerOps _ _
      refine .cons hops (hstep k hlt) ?_
      have htail := ih (k + 1) (by omega)
      rwa [endStateM6_take_succ hlt] at htail
  have h0 := suffix pref.length 0 (by omega)
  simp only [List.take_zero, MultiProcess.endState, List.getLast?_nil, hostStateM6_empty_toSimple,
    m6DrawsBefore, List.drop_zero] at h0
  exact h0

/-! ### 5. Lockstep coarse/expanded stepping helpers (reused for M6 cursor walk) -/

private theorem m6StepsTo_split_head_read {σ : Signature} {α : Type} {b : Body σ α}
    {f f_end : b.Frame} {rep : ReplyAt σ} {rest : Cursor σ}
    (h : StepsTo b.step f (rep :: rest) f_end List.nil) :
    ∃ (f_r : b.Frame) (res : σ.Reply rep.site → b.Frame),
      StepsTo b.step f List.nil f_r List.nil ∧
      b.next f_r = .read rep.site rep.arg res ∧
      StepsTo b.step (res rep.val) rest f_end List.nil := by
  generalize hq : rep :: rest = q at h
  generalize hsuf : (List.nil : Cursor σ) = suf at h
  induction h with
  | refl _ _ => rw [← hsuf] at hq; cases hq
  | @step f g f_end q q' suf hst htail ih =>
    unfold Body.step at hst
    cases hnf : b.next f with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨f_r, res, hpre, hread, hrem⟩ := ih hq hsuf
      subst hsuf
      have h1 : StepsTo b.step f List.nil g List.nil := by
        refine .step ?_ (.refl _ _)
        unfold Body.step; simp [hnf, pureCore]
      exact ⟨f_r, res, h1.trans hpre, hread, hrem⟩
    | read k a res =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨t, hq_eq⟩ := (takeReply_ok_iff ..).1 htr
      rw [← hq] at hq_eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hq_eq
      subst hsuf
      exact ⟨f, res, .refl _ _, hnf, htail⟩
    | done _ =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst

private theorem m6StepsTo_lift_expand_pure {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} {f f' : b.Frame}
    (h : StepsTo b.step f List.nil f' List.nil) :
    StepsTo (b.expand op).step (.caller f) List.nil (.caller f') List.nil := by
  have aux : ∀ {f f' : b.Frame} {q suf : Cursor σ},
      StepsTo b.step f q f' suf → q = List.nil → suf = List.nil →
      StepsTo (b.expand op).step (.caller f) List.nil (.caller f') List.nil := by
    intro f f' q suf h
    induction h with
    | refl _ _ => intro _ _; exact .refl _ _
    | @step f g f' q q' suf hst htail ih =>
      intro hq hsuf; subst hq
      unfold Body.step at hst
      cases hnf : b.next f with
      | reduce next =>
        simp only [hnf, pureCore] at hst
        obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
        cases Sum.inr.inj hg; subst hqq'
        refine .step ?_ (ih rfl hsuf)
        unfold Body.step; simp [Body.expand, hnf, pureCore]
      | read k a res =>
        simp only [hnf, bindCore] at hst
        obtain ⟨⟨v, r'⟩, htr, _⟩ := bind_eq_ok hst
        obtain ⟨_, hcontra⟩ := (takeReply_ok_iff ..).1 htr
        cases hcontra
      | done _ =>
        simp only [hnf, pureCore] at hst
        cases (Prod.mk.inj (Result.ok_injective hst)).1
      | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst
  exact aux h rfl rfl

private theorem m6StepsTo_lift_expand_inOp {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {k : σ.Site} {arg : σ.Arg k} {res : σ.Reply k → b.Frame}
    {g₁ g₂ : (op k arg).Frame} {q suf : Cursor τ}
    (h : StepsTo (op k arg).step g₁ q g₂ suf) :
    StepsTo (b.expand op).step (.inOp k arg res g₁) q (.inOp k arg res g₂) suf := by
  induction h with
  | refl _ _ => exact .refl _ _
  | @step g₁ g_mid g₂ q q' suf hst htail ih =>
    unfold Body.step at hst
    cases hnf : (op k arg).next g₁ with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      refine .step ?_ ih
      unfold Body.step; simp [Body.expand, hnf, pureCore]
    | read k' a' res' =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      refine .step ?_ ih
      unfold Body.step; simp only [Body.expand, hnf, bindCore]
      rw [htr]; simp [pureCore]
    | done _ =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst

private theorem m6StepsTo_expand_op_done {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {k : σ.Site} {arg : σ.Arg k} {res : σ.Reply k → b.Frame}
    {pre : Cursor τ} {val : σ.Reply k}
    (hev : (op k arg).eval (op k arg).entry pre = .ok (val, List.nil)) :
    StepsTo (b.expand op).step (.inOp k arg res (op k arg).entry) pre (.caller (res val)) List.nil := by
  obtain ⟨g_done, hst, hdone⟩ := Body.eval_to_stepsTo (op k arg) _ _ _ _ hev
  have h1 := m6StepsTo_lift_expand_inOp (b := b) (op := op) (k := k) (arg := arg) (res := res) hst
  refine h1.trans (.step ?_ (.refl _ _))
  unfold Body.step; simp [Body.expand, hdone, pureCore]

/-! ### 6. Live worker-handle provenance (`M6LiveHandle`) and `.checkersRun` -/

/-- The mutex cell counter never decreases along a `ConcurrentRuntimeM6` replay. -/
theorem m6MutexNext_mono (σ : MultiProcess.ConcurrentRuntime) {i j : Nat} (hij : i ≤ j) (hj : j ≤ σ.log.length) :
    (m6States σ i).cells.stdMutexes.nextId ≤ (m6States σ j).cells.stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := (m6States_step σ (j := j) (by omega)).cells
    exact Nat.le_trans (ih (by omega)) (cellEffect_mutexNext_le heff)

private theorem cellStep_mutexNew_handle {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos : Nat} {s t : CellState p} {act : Activation p}
    {a : Arg (.mutexNew .handle)} {m : Reply (.mutexNew .handle)} {tk : Nat}
    (h : CellStep (A := A) atom pos s ⟨act, .returnSite ⟨.mutexNew .handle, a, m, tk⟩⟩ t) :
    m.cell = s.stdMutexes.nextId ∧ t.stdMutexes.nextId = s.stdMutexes.nextId + 1 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  obtain ⟨tls, -, hse⟩ := heff
  unfold SiteEffect at hse
  obtain ⟨hm, ht, -⟩ := hse
  refine ⟨by rw [hm], ?_⟩
  have := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
  simpa [StdMutexState.alloc, StdMutexState.set] using this

/-- Two pool handles created at different log positions in `σ` hold distinct mutex cells. -/
theorem m6Handle_cells_ne (σ : MultiProcess.ConcurrentRuntime) {i j : Nat} (hij : i < j)
    {act₁ act₂ : Activation σ.p} {a₁ a₂ : Arg (.mutexNew .handle)}
    {m₁ m₂ : Reply (.mutexNew .handle)} {tk₁ tk₂ : Nat}
    (h₁ : σ.log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .handle, a₁, m₁, tk₁⟩⟩)
    (h₂ : σ.log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .handle, a₂, m₂, tk₂⟩⟩) :
    m₁.cell ≠ m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := (m6States_step σ hi).cells
  rw [hl₁] at s₁
  have s₂ := (m6States_step σ hjl).cells
  rw [hl₂] at s₂
  obtain ⟨c₁, n₁⟩ := cellStep_mutexNew_handle s₁
  obtain ⟨c₂, -⟩ := cellStep_mutexNew_handle s₂
  have mono := m6MutexNext_mono σ (show i + 1 ≤ j by omega) (by omega)
  omega

/-- Provenance witness for a live worker handle `(h, work)` created by `owner`'s `.checkersRun`
inside `(m6CoarseBody c0 a0).expand Twin.fineOp`. -/
structure M6LiveHandle (σ : MultiProcess.ConcurrentRuntime) (owner : Activation σ.p) (c0 : MultiProcess.Call) (a0 : MultiProcess.Args c0)
    (h : WorkHandle) (work : parse.Work) where
  channelPos : Nat
  mutexPos : Nat
  channelPos_lt_mutexPos : channelPos < mutexPos
  mutexPos_lt_log : mutexPos < σ.log.length
  resultTx : std.sync.mpsc.Sender WorkerValue
  resultRx : std.sync.mpsc.Receiver WorkerValue
  channelTicket : Nat
  mutexTicket : Nat
  log_channelNew :
    σ.log[channelPos]'(by omega) =
      ⟨owner, .returnSite ⟨.channelNew .result, (), (resultTx, resultRx), channelTicket⟩⟩
  log_mutexNew :
    σ.log[mutexPos]'mutexPos_lt_log =
      ⟨owner, .returnSite ⟨.mutexNew .handle, resultRx, h, mutexTicket⟩⟩
  checkers : parse.checkers.Checkers
  cont : PureSite.Reply .checkersRun → (m6CoarseBody c0 a0).Frame
  stepsTo_checkersRun : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
    (.caller (m6CoarseBody c0 a0).entry)
    (cursorFor owner (σ.log.take channelPos))
    (.inOp .checkersRun (checkers, work) cont (Twin.fineOp .checkersRun (checkers, work)).entry) List.nil

/-- Construct an `M6LiveHandle` witness and advance `p_cur` at a `.checkersRun` returning `.Ok h`. -/
theorem m6CheckersRun_liveHandle (σ : MultiProcess.ConcurrentRuntime)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ σ.log.length)
    {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0}
    {c : parse.checkers.Checkers} {work : parse.Work}
    {res : PureSite.Reply .checkersRun → (m6CoarseBody c0 a0).Frame}
    (hsteps_cur : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
      (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur))
      (.inOp .checkersRun (c, work) res (Twin.fineOp .checkersRun (c, work)).entry) List.nil)
    {q mid : Cursor Generated.signature} {h : WorkHandle}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = .ok (.Ok h, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q) :
    ∃ (p_next : Nat) (lh : M6LiveHandle σ owner c0 a0 h work),
      p_cur ≤ lh.mutexPos ∧ lh.mutexPos < p_next ∧ p_next ≤ j ∧
      cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid := by
  obtain ⟨tx, rx, t_ch, q1, startRes, q2, rfl, hstart, hcases⟩ := checkersRun_fine hrun
  rcases hcases with ⟨_, _, hcontra, _⟩ | ⟨rfl, h', t_mx, rfl, hh⟩
  · cases hcontra
  cases hh
  obtain ⟨p_ch, hpch_ge, hpch_lt, hlog_ch, hcur_ch, hrem_ch⟩ := cursorFor_split_head owner σ.log hpj hj hcur
  obtain ⟨pre_st, hq1_eq, -⟩ := Body.eval_truncate _ hstart
  rw [hq1_eq] at hrem_ch
  obtain ⟨p_st, hpst_ge, hpst_le, -, hrem_st⟩ := cursorFor_advance owner σ.log pre_st (by omega) hj hrem_ch
  obtain ⟨p_mx, hpmx_ge, hpmx_lt, hlog_mx, -, hrem_mx⟩ := cursorFor_split_head owner σ.log hpst_le hj hrem_st
  refine ⟨p_mx + 1,
    ⟨p_ch, p_mx, by omega, by omega, tx, rx, t_ch, t_mx, hlog_ch, hlog_mx, c, res, by rw [hcur_ch]; exact hsteps_cur⟩,
    show p_cur ≤ p_mx by omega, Nat.lt_succ_self p_mx, by omega, hrem_mx⟩

/-- M6 `(B)` at `.checkersRun`: `ReplyOK.runOk` (handle freshness via `m6Handle_cells_ne`) and `ReplyOK.runErr`. -/
theorem m6CheckersRun_replyOK (σ : MultiProcess.ConcurrentRuntime)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ σ.log.length)
    {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0}
    {c : parse.checkers.Checkers} {work : parse.Work}
    {res : PureSite.Reply .checkersRun → (m6CoarseBody c0 a0).Frame}
    (hsteps_cur : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
      (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur))
      (.inOp .checkersRun (c, work) res (Twin.fineOp .checkersRun (c, work)).entry) List.nil)
    {q mid : Cursor Generated.signature} {ret : PureSite.Reply .checkersRun}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = .ok (ret, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    (own : Option InputId) (s : ReplyState)
    (hlives : ∀ hw ∈ s.handles, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) (tk : Nat) :
    match ret with
    | .Ok h =>
        ∃ (p_next : Nat) (lh : M6LiveHandle σ owner c0 a0 h work),
          p_cur ≤ p_next ∧ p_next ≤ j ∧ lh.mutexPos < p_next ∧
          cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid ∧
          ReplyOK pureM6Program.closures own s ⟨.checkersRun, (c, work), .Ok h, tk⟩
            { s with handles := (h, work) :: s.handles }
    | .Err e =>
        ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
          cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid ∧
          ReplyOK pureM6Program.closures own s ⟨.checkersRun, (c, work), .Err e, tk⟩ s := by
  cases ret with
  | Err e =>
    obtain ⟨pre, hq_eq, -⟩ := Body.eval_truncate _ hrun
    rw [hq_eq] at hcur
    obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner σ.log pre hpj hj hcur
    exact ⟨p_next, h1, h2, hrem, .runErr⟩
  | Ok h =>
    obtain ⟨p_next, lh, hpmx_ge, hpmx_lt, hpnext_le, hrem⟩ :=
      m6CheckersRun_liveHandle σ hpj hj hsteps_cur hrun hcur
    have hfresh : ∀ hw ∈ s.handles, hw.1 ≠ h := by
      intro hw hhw_mem hhw_eq
      obtain ⟨lh', hlh'_lt⟩ := hlives hw hhw_mem
      have hne := m6Handle_cells_ne σ (show lh'.mutexPos < lh.mutexPos by omega)
        (by rw [List.getElem?_eq_getElem lh'.mutexPos_lt_log]; exact congrArg some lh'.log_mutexNew)
        (by rw [List.getElem?_eq_getElem lh.mutexPos_lt_log]; exact congrArg some lh.log_mutexNew)
      exact hne (by rw [hhw_eq])
    exact ⟨p_next, lh, by omega, hpnext_le, hpmx_lt, hrem, .runOk hfresh⟩

/-! ### 7. M6 Layer (B) obligations: page reads, handle balance, catch, draws, and publication -/

/-! ### `PagesABI` instance for `m6ABI` -/

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private def m6HostStateOK (P : PagesPred) (st : MultiProcess.HostState) : Prop :=
  (∀ iid inp, st.inputs iid = some inp → InputOK P inp) ∧
  (∀ fid fr, st.frozens fid = some fr → FrozenOK P fr)

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6HostStateOK_empty (P : PagesPred) : m6HostStateOK P MultiProcess.HostState.empty :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6HostStateOK_mono {P Q : PagesPred} (h : PagesPred.Le P Q) {st : MultiProcess.HostState}
    (hs : m6HostStateOK P st) : m6HostStateOK Q st :=
  ⟨fun iid inp hi => InputOK.mono h (hs.1 iid inp hi),
   fun fid fr hf => FrozenOK.mono h (hs.2 fid fr hf)⟩

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private def m6ArgsOK (P : PagesPred) : (c : MultiProcess.Call) → MultiProcess.Args c → Prop
  | .session c, args => sessionArgsOK P c args.down
  | .newRoot _, _ => True
  | .nameNativeModule .., args => InputOK P args.down.val
  | .registerUnexposedDefs .., args => InputOK P args.down.val
  | .enterRootView .., args => InputOK P args.down.val
  | .beginModuleArtifact .., args => InputOK P args.down.1
  | .commitModuleArtifact .., args => InputOK P args.down.1
  | .rollbackModuleArtifact .., args => InputOK P args.down.1
  | .importModuleArtifact .., args => InputOK P args.down.1
  | .writeBootstrap .., args => InputOK P args.down.1
  | .loadBootstrapMapped .., _ => True
  | .loadBootstrapMappedRoot .., _ => True
  | .freeze _, args => InputOK P args.down
  | .thaw .., args => FrozenOK P args.down
  | .checkerPool _, _ => True
  | .cloneCheckers _, _ => True
  | .bindCheckers .., args => InputOK P args.down.1

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6ArgsOK_mono {P Q : PagesPred} (h : PagesPred.Le P Q)
    {c : MultiProcess.Call} {args : MultiProcess.Args c} (ha : m6ArgsOK P c args) :
    m6ArgsOK Q c args := by
  cases c with
  | session sc => exact sessionArgsOK_mono h ha
  | newRoot _ | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _
  | checkerPool _ | cloneCheckers _ => trivial
  | thaw _ _ => exact FrozenOK.mono h ha
  | _ => exact InputOK.mono h ha

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private def m6RetOK (P : PagesPred) :
    (c : MultiProcess.Call) → (args : MultiProcess.Args c) → (MultiProcess.entryCode c args).Output → Prop
  | .session c, args, v => sessionRetOK P c args.down v
  | .newRoot _, _, inp => InputOK P inp
  | .nameNativeModule .., _, p => InputOK P p.2
  | .registerUnexposedDefs .., _, p => InputOK P p.2
  | .enterRootView .., _, p => InputOK P p.2
  | .beginModuleArtifact .., _, p => InputOK P p.2
  | .commitModuleArtifact .., _, p => InputOK P p.2
  | .rollbackModuleArtifact .., _, p => InputOK P p.2
  | .importModuleArtifact .., _, p => InputOK P p.2
  | .writeBootstrap .., _, _ => True
  | .loadBootstrapMapped .., _, r => CoreResultOK (InputOK P) (fun _ => True) r
  | .loadBootstrapMappedRoot .., _, r => CoreResultOK (InputOK P) (fun _ => True) r
  | .freeze _, _, r => CoreResultOK (FrozenOK P) (ProdSndOK (InputOK P)) r
  | .thaw .., _, inp => InputOK P inp
  | .checkerPool _, _, _ => True
  | .cloneCheckers _, _, _ => True
  | .bindCheckers .., _, inp => InputOK P inp

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6Entry_relOK (P : PagesPred) (c : MultiProcess.Call) (args : MultiProcess.Args c)
    (ha : m6ArgsOK P c args) :
    Body.RelOK (A_coarse P) (R_coarse P) (m6RetOK P c args) (m6CoarseBody c args) := by
  cases c with
  | session sc => exact sessionEntry_relOK P sc args.down ha
  | newRoot threads =>
    exact Leap.Host.PagesRel.Body.Kernel.parse.Input.new_root P threads
  | nameNativeModule _ idx nm =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.name_native_module P
        args.down.val ha idx (stringToStr nm args.down.property))
  | registerUnexposedDefs _ idx names =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.register_unexposed_defs P
        args.down.val ha idx (Leap.Statement.MultiProcess.abiSlice names args.down.property))
  | enterRootView _ idx nm imports mask exposeAll exposed =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.enter_root_view P
        args.down.val ha idx (stringToStr nm args.down.property.1)
        (Leap.Statement.MultiProcess.abiSlice imports args.down.property.2.1)
        (Leap.Statement.MultiProcess.abiSlice mask args.down.property.2.2.1) exposeAll (Leap.Statement.MultiProcess.abiSlice exposed args.down.property.2.2.2))
  | beginModuleArtifact _ _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.artifact.Input.begin_module_artifact P
        args.down.1 ha args.down.2.val)
  | commitModuleArtifact _ _ _ prov =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.artifact.io.Input.commit_module_artifact P
        args.down.1 ha args.down.2.1 args.down.2.2.val (MultiProcess.abiProvenance prov))
  | rollbackModuleArtifact _ _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.artifact.Input.rollback_module_artifact P
        args.down.1 ha args.down.2)
  | importModuleArtifact _ _ bytes hash =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.artifact.io.Input.import_module_artifact P
        args.down.1 ha args.down.2.1.val
        (Leap.Statement.MultiProcess.abiBytes bytes args.down.2.2.down)
        (Leap.Statement.MultiProcess.abiDigest hash))
  | writeBootstrap _ path secs tc =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
      (Leap.Host.PagesRel.Body.Kernel.snapshot.write_bootstrap P
        args.down.1 ha (MultiProcess.pathOfString path)
        (MultiProcess.abiSections secs args.down.2.down) (Leap.Statement.MultiProcess.abiDigest tc))
  | loadBootstrapMapped _ secs tc threads =>
    exact Leap.Host.PagesRel.Body.Kernel.snapshot.load_bootstrap_mapped P
      args.1.val (MultiProcess.abiSections secs args.2.down) (Leap.Statement.MultiProcess.abiDigest tc) threads
  | loadBootstrapMappedRoot _ secs tc threads =>
    exact Leap.Host.PagesRel.Body.Kernel.snapshot.load_bootstrap_mapped_root P
      args.1.val (MultiProcess.abiSections secs args.2.down) (Leap.Statement.MultiProcess.abiDigest tc) threads
  | freeze _ =>
    exact Leap.Host.PagesRel.Body.Kernel.snapshot.thaw.freeze P args.down ha
  | thaw _ threads =>
    exact Leap.Host.PagesRel.Body.Kernel.snapshot.thaw.thaw' P args.down ha threads
  | checkerPool nm =>
    exact Leap.Host.PagesRel.Body.Kernel.parse.checkers.pool P nm
  | cloneCheckers _ =>
    dsimp only [m6CoarseBody]
    exact Body.RelOK.lift (fun _ _ => trivial)
  | bindCheckers _ _ =>
    dsimp only [m6CoarseBody]
    exact Body.RelOK.lift fun v hv => by
      unfold parse.Input.bind_checkers at hv
      cases Result.ok_injective hv
      exact ha

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6HostStateOK_updateInput {P : PagesPred} {st : MultiProcess.HostState}
    (hs : m6HostStateOK P st) {iid : InputId} {inp : parse.Input} (hi : InputOK P inp) :
    m6HostStateOK P (st.updateInput iid inp) := by
  refine ⟨fun j x hj => ?_, hs.2⟩
  unfold MultiProcess.HostState.updateInput MultiProcess.setFn at hj
  by_cases hje : j = iid
  · simp only [hje, ↓reduceIte] at hj; cases Option.some.inj hj; exact hi
  · simp only [hje, ↓reduceIte] at hj; exact hs.1 j x hj

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6HostStateOK_allocInput {P : PagesPred} {st : MultiProcess.HostState}
    (hs : m6HostStateOK P st) {inp : parse.Input} (hi : InputOK P inp) :
    m6HostStateOK P (st.allocInput inp) := by
  refine ⟨fun j x hj => ?_, hs.2⟩
  unfold MultiProcess.HostState.allocInput MultiProcess.setFn at hj
  by_cases hje : j = st.nextInputId
  · simp only [hje, ↓reduceIte] at hj; cases Option.some.inj hj; exact hi
  · simp only [hje, ↓reduceIte] at hj; exact hs.1 j x hj

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6HostStateOK_dropInput {P : PagesPred} {st : MultiProcess.HostState}
    (hs : m6HostStateOK P st) {iid : InputId} :
    m6HostStateOK P (st.dropInput iid) := by
  refine ⟨fun j x hj => ?_, hs.2⟩
  unfold MultiProcess.HostState.dropInput MultiProcess.setFn at hj
  by_cases hje : j = iid
  · simp only [hje, ↓reduceIte] at hj; cases hj
  · simp only [hje, ↓reduceIte] at hj; exact hs.1 j x hj

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6HostStateOK_allocFrozen {P : PagesPred} {st : MultiProcess.HostState}
    (hs : m6HostStateOK P st) {fr : alloc.sync.Arc snapshot.thaw.Frozen} (hf : FrozenOK P fr) :
    m6HostStateOK P (st.allocFrozen fr) := by
  refine ⟨hs.1, fun j x hj => ?_⟩
  unfold MultiProcess.HostState.allocFrozen MultiProcess.setFn at hj
  by_cases hje : j = st.nextFrozenId
  · simp only [hje, ↓reduceIte] at hj; cases Option.some.inj hj; exact hf
  · simp only [hje, ↓reduceIte] at hj; exact hs.2 j x hj

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6SessionEnter_ok (P : PagesPred) {st : MultiProcess.HostState} {c : Call} {args : SessionArgs c}
    (hs : m6HostStateOK P st) (hat : MultiProcess.sessionArgsAt st c = some args) :
    sessionArgsOK P c args := by
  cases c with
  | newInput _ => trivial
  | mkStrName iid _ s =>
    simp only [MultiProcess.sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, hsub⟩ := hat
    split at hsub
    · cases Option.some.inj hsub; exact hs.1 iid x hx
    · cases hsub
  | whnfUnder iid ps _ _ | inferUnder iid ps _ _ | defEqUnder iid ps _ _ _ =>
    simp only [MultiProcess.sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, hsub⟩ := hat
    split at hsub
    · cases Option.some.inj hsub; exact hs.1 iid x hx
    · cases hsub
  | commitCheckpoint iid _ | rollbackCheckpoint iid _ =>
    simp only [MultiProcess.sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, _, _, hpair⟩ := hat
    cases Option.some.inj hpair
    exact hs.1 iid x hx
  | mkNumName iid _ _ | level iid _ | node iid _ | declare iid _ | flush iid
  | checkpoint iid | releaseCheckingMemory iid | inspect iid _ | viewOp iid _ | takeRelease iid =>
    exact hs.1 iid args hat

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6Enter_ok (P : PagesPred) {st : MultiProcess.HostState} {c : MultiProcess.Call} {args : MultiProcess.Args c}
    (hs : m6HostStateOK P st) (hat : MultiProcess.argsAt st c args) :
    m6ArgsOK P c args := by
  cases c with
  | session sc => exact m6SessionEnter_ok P hs hat
  | newRoot _ | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ => trivial
  | nameNativeModule iid _ _ => exact hs.1 iid args.down.val hat
  | registerUnexposedDefs iid _ _ => exact hs.1 iid args.down.val hat
  | enterRootView iid _ _ _ _ _ _ => exact hs.1 iid args.down.val hat
  | beginModuleArtifact iid _ => exact hs.1 iid args.down.1 hat
  | importModuleArtifact iid _ _ _ => exact hs.1 iid args.down.1 hat
  | writeBootstrap iid _ _ _ => exact hs.1 iid args.down.1 hat
  | commitModuleArtifact iid _ _ _ => exact hs.1 iid args.down.1 hat.1
  | rollbackModuleArtifact iid _ => exact hs.1 iid args.down.1 hat.1
  | freeze iid => exact hs.1 iid args.down hat
  | thaw fid _ => exact hs.2 fid args.down hat
  | checkerPool _ | cloneCheckers _ => trivial
  | bindCheckers iid _ => exact hs.1 iid args.down.1 hat.1

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6SessionLeave_ok (P : PagesPred) {st st' : MultiProcess.HostState} {c : Call}
    {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    (hs : m6HostStateOK P st)
    (hret : sessionRetOK P c args ((sessionEntryCode c args).pack ⟨ret, out⟩))
    (hlv : MultiProcess.sessionLeaveState st c args ret out = some st') :
    m6HostStateOK P st' := by
  cases c with
  | newInput _ =>
    dsimp only [MultiProcess.sessionLeaveState] at hlv
    split at hlv
    · cases Option.some.inj hlv; exact m6HostStateOK_allocInput hs hret
    · cases hlv
  | inspect _ _ =>
    cases Option.some.inj hlv; exact hs
  | checkpoint iid =>
    cases ret with
    | Ok tid =>
      rcases out with ⟨inp', raw⟩
      cases raw with
      | Ok cp =>
        dsimp only [MultiProcess.sessionLeaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
      | Err _ => cases hlv
    | Err e₁ =>
      rcases out with ⟨inp', raw⟩
      cases raw with
      | Ok _ => cases hlv
      | Err e₂ =>
        dsimp only [MultiProcess.sessionLeaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
  | commitCheckpoint iid _ =>
    cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
  | rollbackCheckpoint iid _ =>
    cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
  | viewOp iid op =>
    cases op with
    | declarationName _ | displayName _ =>
      cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
  | mkStrName _ _ _ | mkNumName _ _ _ | level _ _ | node _ _ | declare _ _ | flush _
  | whnfUnder _ _ _ _ | inferUnder _ _ _ _ | defEqUnder _ _ _ _ _ | releaseCheckingMemory _ | takeRelease _ =>
    cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem loadLeaveState_ok (P : PagesPred) {st st' : MultiProcess.HostState}
    {ret : core.result.Result InputId MultiProcess.IoError}
    {raw : core.result.Result parse.Input MultiProcess.IoError}
    (hs : m6HostStateOK P st)
    (hret : CoreResultOK (InputOK P) (fun _ => True) raw)
    (hlv : MultiProcess.loadLeaveState st ret raw = some st') :
    m6HostStateOK P st' := by
  cases ret with
  | Ok j =>
    cases raw with
    | Ok inp' =>
      dsimp only [MultiProcess.loadLeaveState] at hlv
      split at hlv
      · cases Option.some.inj hlv; exact m6HostStateOK_allocInput hs hret
      · cases hlv
    | Err _ => cases hlv
  | Err e =>
    cases raw with
    | Ok _ => cases hlv
    | Err e' =>
      dsimp only [MultiProcess.loadLeaveState] at hlv
      split at hlv
      · cases Option.some.inj hlv; exact hs
      · cases hlv

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6Leave_ok (P : PagesPred) {st st' : MultiProcess.HostState} {c : MultiProcess.Call}
    {args : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c args ret}
    (hs : m6HostStateOK P st)
    (hret : m6RetOK P c args ((MultiProcess.entryCode c args).pack ⟨ret, out⟩))
    (hlv : MultiProcess.leaveState st c args ret out = some st') :
    m6HostStateOK P st' := by
  cases c with
  | session sc => exact m6SessionLeave_ok P hs hret hlv
  | newRoot _ | thaw _ _ =>
    dsimp only [MultiProcess.leaveState] at hlv
    split at hlv
    · cases Option.some.inj hlv; exact m6HostStateOK_allocInput hs hret
    · cases hlv
  | nameNativeModule _ _ _ | registerUnexposedDefs _ _ _ | enterRootView _ _ _ _ _ _ _ | rollbackModuleArtifact _ _ =>
    cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
  | beginModuleArtifact iid _ =>
    rcases out with ⟨inp', raw⟩
    cases ret with
    | Ok m =>
      cases raw with
      | Ok cp =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
      | Err _ => cases hlv
    | Err e =>
      cases raw with
      | Ok _ => cases hlv
      | Err e' =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
  | commitModuleArtifact iid cp _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret with
    | Ok r =>
      cases raw with
      | Ok sec =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
      | Err _ => cases hlv
    | Err e =>
      cases raw with
      | Ok _ => cases hlv
      | Err e' =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
  | importModuleArtifact iid _ _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret with
    | Ok p =>
      cases raw with
      | Ok rp =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
      | Err _ => cases hlv
    | Err e =>
      cases raw with
      | Ok _ => cases hlv
      | Err e' =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
  | writeBootstrap _ _ _ _ =>
    cases ret with
    | Ok _ =>
      cases out with
      | Ok u => cases u; cases Option.some.inj hlv; exact hs
      | Err _ => cases hlv
    | Err e =>
      cases out with
      | Ok _ => cases hlv
      | Err e' =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact hs
        · cases hlv
  | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ =>
    exact loadLeaveState_ok P hs hret hlv
  | freeze iid =>
    cases ret with
    | Ok fid =>
      cases out with
      | Ok fr =>
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv
          exact m6HostStateOK_allocFrozen (m6HostStateOK_dropInput hs) hret
        · cases hlv
      | Err _ => cases hlv
    | Err e =>
      cases out with
      | Ok _ => cases hlv
      | Err p =>
        rcases p with ⟨e', inp'⟩
        dsimp only [MultiProcess.leaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv; exact m6HostStateOK_updateInput hs hret
        · cases hlv
  | checkerPool _ | cloneCheckers _ =>
    dsimp only [MultiProcess.leaveState] at hlv
    split at hlv
    · cases Option.some.inj hlv; exact hs
    · cases hlv
  | bindCheckers _ _ =>
    cases ret
    cases Option.some.inj hlv
    exact m6HostStateOK_updateInput hs hret

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private theorem m6Drop_ok (P : PagesPred) {st : MultiProcess.HostState} {d : MultiProcess.Drop}
    (hs : m6HostStateOK P st) : m6HostStateOK P (MultiProcess.dropState st d) := by
  cases d with
  | input iid => exact m6HostStateOK_dropInput hs
  | token _ => exact hs
  | modToken _ => exact hs
  | pool _ => exact hs
  | frozen fid =>
    refine ⟨hs.1, fun j x hj => ?_⟩
    unfold MultiProcess.dropState MultiProcess.setFn at hj
    by_cases hje : j = fid
    · simp only [hje, ↓reduceIte] at hj; cases hj
    · simp only [hje, ↓reduceIte] at hj; exact hs.2 j x hj

open Leap.Host.PagesRel Leap.Host.PageCacheReplies Leap.Host.SessionPagesABI in
private noncomputable def m6PagesABI (p : Nat) :
    PagesABI MultiProcess.abi p (MultiProcess.publicOps p) MultiProcess.entryCode where
  StateOK := m6HostStateOK
  stateOK_mono := fun h hs => m6HostStateOK_mono h hs
  ArgsOK := m6ArgsOK
  argsOK_mono := fun h ha => m6ArgsOK_mono h ha
  RetOK := m6RetOK
  coarseBody := m6CoarseBody
  sameHistories := m6Entry_sameHistories
  relOK := m6Entry_relOK
  enter_ok P _ _ _ c args s t hs hent := by
    dsimp only [MultiProcess.publicOps] at hent
    split at hent
    · rename_i hat
      cases Option.some.inj hent
      exact ⟨hs, m6Enter_ok P hs hat⟩
    · cases hent
  leave_ok P _ _ c args ret out s t hs hret hlv :=
    m6Leave_ok P hs hret hlv
  drop_ok P _ _ d s t hs hd := by
    dsimp only [MultiProcess.publicOps] at hd
    cases d with
    | pool pid =>
      by_cases hpool : (s.pools pid).isSome
      · simp only [hpool, ↓reduceIte] at hd
        cases Option.some.inj hd; exact hs
      · simp only [hpool, Bool.false_eq_true, ↓reduceIte] at hd
        cases hd
    | _ =>
      cases Option.some.inj hd
      exact m6Drop_ok P hs

/-- Page-cache reply rule: at any realized `.pagesGet k` step
along any activation `owner` (ABI, caught closure, or worker thread) at log prefix
`σ.log.take p_start .. σ.log.take p_end`, the returned value satisfies
`ReplyOK pureM6Program.closures own s ⟨.pagesGet k, arg, reply, tk⟩ s`. -/
theorem m6_pagesGet_replyOK (σ : MultiProcess.ConcurrentRuntime) {p_start p_end : Nat}
    {owner : Activation σ.p} {k : PageRecordKind}
    {arg : PureSite.Arg (.pagesGet k)} {reply : PureSite.Reply (.pagesGet k)} {tk : Nat}
    {pre_op : Cursor Generated.signature}
    (hcur : cursorFor owner (σ.log.take p_end) = cursorFor owner (σ.log.take p_start) ++ pre_op)
    (hrun : (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op =
      .ok (reply, List.nil))
    (own : Option InputId) (s : ReplyState) :
    ReplyOK pureM6Program.closures own s ⟨.pagesGet k, arg, reply, tk⟩ s :=
  Leap.Host.PageCacheReplies.pagesGet_replyOK_of_replay (m6PagesABI σ.p) σ.start
    (m6HostStateOK_empty (Leap.Host.PagesRel.PagesValid Leap.Host.PagesRel.PageTags.empty))
    σ.pinned σ.replay hcur hrun own s

private theorem sessionEntry_noFileSite (c : Call) (args : SessionArgs c) :
    (sessionEntryCode c args).body.ReadsWithin
      (fun (s : Generated.Site) => Leap.Host.WriteBootstrapPublication.isFileGenSite s = false) := by
  cases c with
  | inspect _ op => cases op <;> reads_within
  | viewOp _ op => cases op <;> reads_within
  | _ => reads_within

private theorem threadEntry_noFileSite (start : ThreadStart) :
    (threadEntryCode (A := MultiProcess.abi) start).body.ReadsWithin
      (fun (s : Generated.Site) => Leap.Host.WriteBootstrapPublication.isFileGenSite s = false) := by
  reads_within

private theorem siteEntry_noFileSite (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := MultiProcess.abi) k a).body.ReadsWithin
      (fun (s : Generated.Site) => Leap.Host.WriteBootstrapPublication.isFileGenSite s = false) := by
  cases k with
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

private theorem m6NonWriteBootstrap_noFileSite (c : MultiProcess.Call) (args : MultiProcess.Args c)
    (h : ∀ iid p secs tc, c ≠ .writeBootstrap iid p secs tc) :
    (MultiProcess.entryCode c args).body.ReadsWithin
      (fun (s : Generated.Site) => Leap.Host.WriteBootstrapPublication.isFileGenSite s = false) := by
  cases c with
  | session sc => exact sessionEntry_noFileSite sc args.down
  | writeBootstrap iid p secs tc => exact (h iid p secs tc rfl).elim
  | _ => reads_within

private theorem m6Code_fileDisciplined (σ : MultiProcess.ConcurrentRuntime) :
    Leap.Host.WriteBootstrapPublication.FileDisciplinedCode σ.code := by
  constructor
  · intro e hnot
    cases e with
    | stagedDrop path => exact (hnot path rfl).elim
    | thread start =>
      rw [σ.pinned.thread]
      intro evs rep final hpref hfile
      exact Leap.Host.WriteBootstrapPublication.fileDisciplined_of_readsWithin
        (threadEntry_noFileSite start) hpref hfile
    | site k a =>
      rw [σ.pinned.site]
      intro evs rep final hpref hfile
      exact Leap.Host.WriteBootstrapPublication.fileDisciplined_of_readsWithin
        (siteEntry_noFileSite k a) hpref hfile
    | abi c args =>
      rw [σ.pinned.abi]
      intro evs rep final hpref hfile
      by_cases hwb : ∃ iid path secs tc, c = .writeBootstrap iid path secs tc
      · obtain ⟨iid, path, secs, tc, rfl⟩ := hwb
        exact (Leap.Host.WriteBootstrapPublication.write_bootstrap_gen_prefix hpref).1 hfile
      · exact Leap.Host.WriteBootstrapPublication.fileDisciplined_of_readsWithin
          (m6NonWriteBootstrap_noFileSite c args (fun iid path secs tc heq => hwb ⟨iid, path, secs, tc, heq⟩))
          hpref hfile
  · intro path
    rw [σ.pinned.stagedDrop]
    intro evs rep final hpref
    have hrem := ((stagedDropEntry_readsWithin (A := MultiProcess.abi) path).prefix hpref).2 rep (by simp)
    constructor <;> (intro h; rw [hrem] at h; cases h)

private theorem envFilePreservesStaging_to_envFilePreserves {code : CodeTable MultiProcess.abi} {p : Nat}
    {atom : AtomicExecution p} {src : List U8} {i : Nat}
    {history : List (Label MultiProcess.abi p)} {r : Resources code p}
    {steps : List (Label MultiProcess.abi p)} {rEnd : Resources code p}
    (h : MultiProcess.EnvFilePreservesStaging atom src i history r steps rEnd) :
    Leap.Host.WriteBootstrapPublication.EnvFilePreserves (MultiProcess.publicOps p) atom src i history r steps rEnd := by
  induction h with
  | nil history r => exact .nil history r
  | cons head pres _ ih => exact .cons head pres ih

private theorem bytesOfU8List_map_u8OfUInt8 (bs : List U8) :
    (MultiProcess.bytesOfU8List bs).map MultiProcess.u8OfUInt8 = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    refine congrArg₂ List.cons ?_ ih
    apply UScalar.eq_of_val_eq
    have hb : b.val < 256 := b.hBounds
    simp only [MultiProcess.u8OfUInt8, UScalar.ofNatCore_val_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]

/-- Relied `writeBootstrap` publication:
given the coarse evaluation `hcs`, fine realization `hreal`, and
`RenamedContentM6` for a relied `.Ok bytes` `writeBootstrap` call, its coarse cursor obeys
`SimpleReplies` from `⟨draws, [], none, none⟩` to a state with `published = some (bytes.map u8OfUInt8)`. -/
theorem m6_writeBootstrap_relied_replies (σ : MultiProcess.ConcurrentRuntime)
    {owner : Activation σ.p} {prior inner later : List (Label MultiProcess.abi σ.p)}
    {iid : InputId} {path : String} {secs : List (U32 × Model.Digest)} {tc : Model.Digest}
    {bytes : List UInt8}
    {args : MultiProcess.Args (.writeBootstrap iid path secs tc)}
    {out : MultiProcess.Writeback (.writeBootstrap iid path secs tc) args (.Ok bytes)}
    {cs : Cursor pureSignature} (draws : Draws)
    (hsplit : σ.log = prior ++ ⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩ ::
      (inner ++ ⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later))
    (hcs : (m6CoarseBody (.writeBootstrap iid path secs tc) args).eval
      (m6CoarseBody (.writeBootstrap iid path secs tc) args).entry cs =
      .ok ((MultiProcess.entryCode (.writeBootstrap iid path secs tc) args).pack ⟨.Ok bytes, out⟩, List.nil))
    (hreal : RealizedBy Twin.fineOp
      (cursorFor owner (σ.log.take (prior.length + 1 + inner.length))) cs List.nil)
    (hrenamed : MultiProcess.RenamedContent σ owner (prior ++ [⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩])
      inner (⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later)
      (MultiProcess.pathOfString path) bytes True) :
    ∃ staged',
      SimpleReplies pureM6Program.closures (some iid) ⟨draws, [], none, none⟩ cs
        ⟨draws, [], staged', some (bytes.map MultiProcess.u8OfUInt8)⟩ := by
  have hout : out = .Ok () := by
    have hlog_eq : σ.log = (prior ++ ⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩ :: inner) ++
        ⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later := by
      simpa [List.append_assoc] using hsplit
    have hrep := σ.replay
    rw [hlog_eq] at hrep
    obtain ⟨_, _, _, hstep, _⟩ := hrep.stepAt
    have hpub := hstep.publicEffect
    cases out with
    | Ok u => cases u; rfl
    | Err _ => simp [PublicStep, MultiProcess.publicOps, MultiProcess.leaveState] at hpub
  subst hout
  have htake : σ.log.take (prior.length + 1 + inner.length) =
      prior ++ ⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩ :: inner := by
    rw [hsplit]
    have h1 : prior ++ ⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩ ::
        (inner ++ ⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) (.Ok ())⟩ :: later) =
        (prior ++ ⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩ :: inner) ++
        (⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) (.Ok ())⟩ :: later) := by
      simp [List.append_assoc]
    rw [h1, List.take_left']
    simp [List.length_append]; omega
  rw [htake] at hreal
  obtain ⟨before, after, src, tRen, rRen, iRen, content, hinner_split, -, -, hpaths_ren, hinodes_ren, hbytes_eq, hstag⟩ := hrenamed
  obtain ⟨preOpen, mid, opts, fOpen, tOpen, r0, rPre, iSrc, hbefore_split, hcreate_new,
    hrep0, hpath_src0, henv_mid, hstep_ren, hrep_tail⟩ := hstag trivial
  have hbytes_map : bytes.map MultiProcess.u8OfUInt8 = content := by
    rw [hbytes_eq]
    exact bytesOfU8List_map_u8OfUInt8 content
  rw [hbytes_map]
  refine Leap.Host.WriteBootstrapPublication.writeBootstrap_relied_replies (A := MultiProcess.abi)
    (ops := MultiProcess.publicOps σ.p) (atom := σ.atom) (H0 := MultiProcess.HostState.empty)
    (closures := pureM6Program.closures) (own := some iid)
    (draws := draws) σ.start (m6Code_fileDisciplined σ) hcs hreal
    hinner_split hpaths_ren hinodes_ren hbefore_split hcreate_new
    hrep0 hpath_src0 (envFilePreservesStaging_to_envFilePreserves henv_mid) hstep_ren hrep_tail ?_
  intro k arg reply tk pre_op l1 seg' l2 hlog_seg hcur_seg hrun_seg s0
  have hlog_eq' : σ.log = l1 ++ seg' ++ l2 := hsplit.trans hlog_seg
  have htake1 : σ.log.take l1.length = l1 := by
    rw [hlog_eq', List.append_assoc, List.take_left]
  have htake2 : σ.log.take (l1.length + seg'.length) = l1 ++ seg' := by
    rw [hlog_eq', List.take_left']
    simp [List.length_append]
  have hcur_eq : cursorFor owner (σ.log.take (l1.length + seg'.length)) =
      cursorFor owner (σ.log.take l1.length) ++ pre_op := by
    rw [htake2, htake1, ← hcur_seg, Leap.Host.WriteBootstrapPublication.cursorFor_append_eq]
  exact m6_pagesGet_replyOK σ hcur_eq hrun_seg (some iid) s0

/-! #### 7a. M6 handle balance -/

/-- M6 counterpart of `coarseEntry_handlesBalanced` (`Host/SessionPoolHandles.lean`):
every non-`writeBootstrap` M6 coarse entry balances its worker-pool handles. -/
theorem m6_coarseEntry_handlesBalanced (c : MultiProcess.Call) (a : MultiProcess.Args c)
    (h : ∀ iid p secs tc, c ≠ .writeBootstrap iid p secs tc) :
    HandlesBalanced (m6CoarseBody c a) := by
  cases c with
  | session sc => exact coarseEntry_handlesBalanced sc a.down
  | writeBootstrap iid p secs tc => exact (h iid p secs tc rfl).elim
  | newRoot _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | nameNativeModule _ _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | registerUnexposedDefs _ _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | enterRootView _ _ _ _ _ _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | rollbackModuleArtifact _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | loadBootstrapMapped _ _ _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | loadBootstrapMappedRoot _ _ _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | freeze _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | thaw _ _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | checkerPool _ => exact HandlesBalanced.of_readsWithin (by reads_within)
  | cloneCheckers _ =>
    dsimp only [m6CoarseBody]
    exact HandlesBalanced.lift _
  | bindCheckers _ _ =>
    dsimp only [m6CoarseBody]
    exact HandlesBalanced.lift _
  | beginModuleArtifact _ _ =>
    dsimp only [m6CoarseBody]
    unfold Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
    repeat first
      | exact HandlesBalanced.lift _
      | exact checkpoint_balanced _
      | exact HandlesBalanced.of_readsWithin (by reads_within)
      | refine HandlesBalanced.bind ?_ (fun _ => ?_)
      | refine HandlesBalanced.result_cases (fun _ => ?_) (fun _ => ?_)
      | refine HandlesBalanced.dite (fun _ => ?_) (fun _ => ?_)
  | commitModuleArtifact _ _ _ _ =>
    dsimp only [m6CoarseBody]
    unfold Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_hashed_artifact.i39615072.LeapRefinement.Host.Twin.Bodies.L047_0
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
    repeat first
      | exact HandlesBalanced.lift _
      | exact commit_checkpoint_balanced _ _
      | exact HandlesBalanced.of_readsWithin (by reads_within)
      | refine HandlesBalanced.bind ?_ (fun _ => ?_)
      | refine HandlesBalanced.result_cases (fun _ => ?_) (fun _ => ?_)
      | refine HandlesBalanced.dite (fun _ => ?_) (fun _ => ?_)
  | importModuleArtifact _ _ _ _ =>
    dsimp only [m6CoarseBody]
    unfold Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L047_0
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
      Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
    repeat first
      | exact HandlesBalanced.lift _
      | exact checkpoint_balanced _
      | exact commit_checkpoint_balanced _ _
      | exact HandlesBalanced.of_readsWithin (by reads_within)
      | refine HandlesBalanced.bind ?_ (fun _ => ?_)
      | refine HandlesBalanced.result_cases (fun _ => ?_) (fun _ => ?_)
      | refine HandlesBalanced.dite (fun _ => ?_) (fun _ => ?_)

/-! #### 7b. M6 `catch_worker` reply rule -/

private theorem m6Finished_catchSite (σ : MultiProcess.ConcurrentRuntime) {p : Nat} (hp : p < σ.log.length)
    {owner : Activation σ.p} {site : Generated.Site} {a : Generated.Arg site} {v : Generated.Reply site} {t : Nat}
    (hl : σ.log[p] = ⟨owner, .returnSite ⟨site, a, v, t⟩⟩)
    (hnotInit : isOnceLockGetOrInit site = false)
    (hnotErr : isCatchErr ⟨site, a, v, t⟩ = false)
    (hri : returnInputs ⟨site, a, v, t⟩ = [])
    (hleaf : (Entry.site (A := MultiProcess.abi) site a).resourceLeaf = false) :
    (siteEntryCode (A := MultiProcess.abi) site a).body.eval (siteEntryCode (A := MultiProcess.abi) site a).body.entry
      (cursorFor ⟨owner.lane, ⟨t⟩⟩ (σ.log.take p)) =
      .ok ((siteEntryCode (A := MultiProcess.abi) site a).pack v, []) := by
  have hist := m6History σ p (Nat.le_of_lt hp)
  have step := (m6States_step σ hp).stack
  rw [hl] at step
  have one := step.current
  change BracketStep σ.code owner _ _ (some (.returnSite ⟨site, a, v, t⟩)) _ _ at one
  generalize hs : (m6States σ p).activations.stack owner.lane = stack at one
  generalize (m6States σ p).activations.nextTicket = n at one
  generalize (m6States σ (p + 1)).activations.nextTicket = n' at one
  generalize (m6States σ (p + 1)).activations.stack owner.lane = after at one
  cases one with
  | returnCatchErr hce _ =>
    rw [hnotErr] at hce; cases hce
  | returnOnceLockGetOrInit _ _ =>
    simp [isOnceLockGetOrInit] at hnotInit
  | returnSite _ _ done_ _ _ =>
    have frames := hist.frames owner.lane
    rw [hs] at frames
    cases frames with
    | cons _ _ pref _ =>
      unfold SuspendedAt at pref
      obtain ⟨f, hpre, hdone⟩ := done_
      have hfin : FinishedAt σ.code _ (.site site a) v (σ.log.take p) :=
        ⟨f, by rw [hri] at hpre; simpa using pref.append hpre, hdone⟩
      unfold FinishedAt at hfin
      simp only [Entry.events, hleaf, Bool.false_eq_true, ↓reduceIte] at hfin
      rw [σ.pinned.site site a] at hfin
      have hev := Body.finished_eval hfin List.nil
      rw [List.append_nil, bindEvents_replies] at hev
      exact hev

private theorem m6Finished_catchOk (σ : MultiProcess.ConcurrentRuntime) {p : Nat} (hp : p < σ.log.length)
    {owner : Activation σ.p} {k : CatchKind} {a : k.Arg} {val : k.OkVal} {out' : parse.Progress} {t : Nat}
    (hl : σ.log[p] = ⟨owner, .returnSite (catchReply k a (.Ok val, out') t)⟩) :
    (catchFineBody k a).eval (catchFineBody k a).entry (cursorFor ⟨owner.lane, ⟨t⟩⟩ (σ.log.take p)) =
      .ok ((val, out'), []) := by
  cases k with
  | workerCursor =>
    obtain ⟨s, o, f⟩ := a
    have hev := m6Finished_catchSite σ hp hl rfl rfl rfl rfl
    change (Body.bind (catchFineBody .workerCursor (s, o, f))
        (fun res => Body.lift (.ok (core.result.Result.Ok res.1, res.2)))).eval _ _ =
      .ok ((core.result.Result.Ok val, out'), []) at hev
    obtain ⟨⟨⟨val', out''⟩, mid⟩, h1, h2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hev)
    simp only [Body.lift_eval, liftCore, bind_ok] at h2
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨hok, rfl⟩ := Prod.mk.inj hpair
    cases hok
    exact h1
  | workerShared =>
    obtain ⟨s, o, f⟩ := a
    have hev := m6Finished_catchSite σ hp hl rfl rfl rfl rfl
    change (Body.bind (catchFineBody .workerShared (s, o, f))
        (fun res => Body.lift (.ok (core.result.Result.Ok res.1, res.2)))).eval _ _ =
      .ok ((core.result.Result.Ok val, out'), []) at hev
    obtain ⟨⟨⟨val', out''⟩, mid⟩, h1, h2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hev)
    simp only [Body.lift_eval, liftCore, bind_ok] at h2
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨hok, rfl⟩ := Prod.mk.inj hpair
    cases hok
    exact h1
  | recheck =>
    obtain ⟨s, o, f⟩ := a
    have hev := m6Finished_catchSite σ hp hl rfl rfl rfl rfl
    change (Body.bind (catchFineBody .recheck (s, o, f))
        (fun res => Body.lift (.ok (core.result.Result.Ok res.1, res.2)))).eval _ _ =
      .ok ((core.result.Result.Ok val, out'), []) at hev
    obtain ⟨⟨⟨val', out''⟩, mid⟩, h1, h2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hev)
    simp only [Body.lift_eval, liftCore, bind_ok] at h2
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨hok, rfl⟩ := Prod.mk.inj hpair
    cases hok
    exact h1

private theorem m6CatchOk_realized (σ : MultiProcess.ConcurrentRuntime) {p : Nat} (hp : p < σ.log.length)
    {owner : Activation σ.p} {k : CatchKind} {a : k.Arg} {val : k.OkVal} {out' : parse.Progress} {t : Nat}
    (hl : σ.log[p] = ⟨owner, .returnSite (catchReply k a (.Ok val, out') t)⟩) :
    ∃ cs, pureM6Program.closures.catchRun k a cs = .ok ((val, out'), []) ∧
      RealizedBy Twin.fineOp (cursorFor ⟨owner.lane, ⟨t⟩⟩ (σ.log.take p)) cs List.nil := by
  have hevFine := m6Finished_catchOk σ hp hl
  obtain ⟨f, hpref, hdone⟩ := Body.finished_of_eval hevFine
  have hshows : (catchFineBody k a).Shows (cursorEvents (cursorFor ⟨owner.lane, ⟨t⟩⟩ (σ.log.take p))) (.done (val, out')) :=
    ⟨f, hpref, .inl ⟨0, f, .refl f, by simp [hdone, Next.shown]⟩⟩
  obtain ⟨f', hpref', hobs⟩ := (catch_sameHistories k a _ _).1 hshows
  have hfin : Body.finished ((catchTwinBody k a).expand Twin.fineOp)
      (cursorEvents (cursorFor ⟨owner.lane, ⟨t⟩⟩ (σ.log.take p))) (val, out') := by
    rcases hobs with ⟨n, g, hred, hsh⟩ | ⟨hc, _⟩
    · refine ⟨g, by simpa using hpref'.append hred.toPrefix, ?_⟩
      cases hgn : ((catchTwinBody k a).expand Twin.fineOp).next g <;> simp [hgn, Next.shown] at hsh
      exact congrArg Next.done hsh
    · cases hc
  have hev := Body.finished_eval hfin List.nil
  rw [List.append_nil, cursorEvents_replies] at hev
  obtain ⟨cs, hcs, hreal⟩ := Body.expand_split hev
  rw [catchTwinBody_eq_catchRun] at hcs
  exact ⟨cs, hcs, hreal⟩

private theorem m6KeepsReplyState_of_catchCoarseSite {s : PureSite} (h : catchCoarseSite s = true)
    (hnpg : ∀ k', s ≠ .pagesGet k') : keepsReplyState s = true := by
  cases s with
  | pagesGet k' => exact absurd rfl (hnpg k')
  | _ => simp [catchCoarseSite, keepsReplyState] at h ⊢

/-- M6 counterpart of `Run.catchWorker_replyOK` (`Host/SessionCatch.lean`): a realized
`.catchWorker ck` step on a suffix of `owner`'s cursor up to `j` obeys `ReplyOK.catchOk`
or `ReplyOK.catchErr`, leaving `s` unchanged (delegating any `.pagesGet` inside the caught
closure to `m6_pagesGet_replyOK`). -/
theorem m6_catchWorker_replyOK (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j ≤ σ.log.length)
    {owner : Activation σ.p} {ck : CatchKind}
    {arg : PureSite.Arg (.catchWorker ck)} {reply : PureSite.Reply (.catchWorker ck)} {tk : Nat}
    {q mid : Cursor Generated.signature}
    (hrun : (Twin.fineOp (.catchWorker ck) arg).eval (Twin.fineOp (.catchWorker ck) arg).entry q =
      .ok (reply, mid))
    (hsuf : q <:+ cursorFor owner (σ.log.take j))
    (own : Option InputId) (s : ReplyState) :
    ReplyOK pureM6Program.closures own s ⟨.catchWorker ck, arg, reply, tk⟩ s := by
  obtain ⟨t', rfl⟩ := catchWorker_fine ck hrun
  obtain ⟨res, out'⟩ := reply
  cases res with
  | Err u =>
    cases u
    exact .catchErr
  | Ok val =>
    have hmem : catchReply ck arg (.Ok val, out') t' ∈ cursorFor owner (σ.log.take j) := by
      obtain ⟨u, hu⟩ := hsuf
      exact hu ▸ List.mem_append_right u List.mem_cons_self
    obtain ⟨lab, hlab_mem, hlab_eq⟩ := List.mem_filterMap.mp hmem
    obtain ⟨p, hp_take, rfl⟩ := List.getElem_of_mem hlab_mem
    have hp_lt_j : p < j := by simp only [List.length_take] at hp_take; omega
    have hp : p < σ.log.length := by omega
    have hlab_p : (σ.log.take j)[p] = σ.log[p] := List.getElem_take
    rw [hlab_p] at hlab_eq
    have hl : σ.log[p] = ⟨owner, .returnSite (catchReply ck arg (.Ok val, out') t')⟩ := by
      cases hlp : σ.log[p] with
      | mk act obs =>
        rw [hlp] at hlab_eq
        cases obs <;> simp only [directReply] at hlab_eq <;> try cases hlab_eq
        case returnSite rep =>
          split at hlab_eq
          · rename_i heq
            have hrep : rep = catchReply ck arg (.Ok val, out') t' := Option.some.inj hlab_eq
            rw [heq, hrep]
          · cases hlab_eq
    obtain ⟨cs, hcs, hreal⟩ := m6CatchOk_realized σ hp hl
    have hst := catchClosures_sites ck arg cs val out' hcs
    set child : Activation σ.p := ⟨owner.lane, ⟨t'⟩⟩
    have hrow := m6Cursor_fineRowOK σ (Nat.le_of_lt hp) child
    have hwalk : ∀ {q' rest' : Cursor Generated.signature} {cs' : Cursor pureSignature} {p_cur : Nat},
        RealizedBy Twin.fineOp q' cs' rest' →
        p_cur ≤ p →
        cursorFor child (σ.log.take p) = cursorFor child (σ.log.take p_cur) ++ q' →
        AllReplies (fun x : ReplyAt pureSignature => catchCoarseSite x.site = true) cs' →
        ∀ σ' : ReplyState, SimpleReplies pureM6Program.closures own σ' cs' σ' := by
      intro q' rest' cs' p_cur hrl
      induction hrl generalizing p_cur with
      | nil _ => intro _ _ _ σ'; exact .nil
      | @cons k' a' v' t'' q0 mid0 rest0 cs0 run0 tail0 ih =>
        intro hp_cur hcur0 hst0 σ'
        obtain ⟨pre0, hq0_eq, hrun0_pre⟩ := Body.eval_truncate _ run0
        obtain ⟨p_next, h1, h2, -, hrem⟩ :=
          cursorFor_advance child σ.log pre0 hp_cur (Nat.le_of_lt hp) (hq0_eq ▸ hcur0)
        have hcur_next : cursorFor child (σ.log.take p_next) = cursorFor child (σ.log.take p_cur) ++ pre0 := by
          have hEq : cursorFor child (σ.log.take p_next) ++ mid0 =
              (cursorFor child (σ.log.take p_cur) ++ pre0) ++ mid0 := by
            rw [← hrem, hcur0, hq0_eq, List.append_assoc]
          exact List.append_cancel_right hEq
        have hrok : ReplyOK pureM6Program.closures own σ' ⟨k', a', v', t''⟩ σ' := by
          cases k' with
          | pagesGet rk =>
            exact m6_pagesGet_replyOK σ hcur_next hrun0_pre own σ'
          | _ =>
            have hks : keepsReplyState _ = true :=
              m6KeepsReplyState_of_catchCoarseSite (hst0 _ List.mem_cons_self) (fun _ h => by cases h)
            have hrow0 : AllReplies FineRowOK pre0 := fun y hy =>
              hrow y (by rw [hcur0, hq0_eq]; exact List.mem_append_right _ (List.mem_append_left _ hy))
            exact fineOp_replyOK_stateless pureM6Program.closures own hks hrun0_pre hrow0 σ' t''
        exact .cons hrok (ih h2 hrem (fun y hy => hst0 y (List.mem_cons_of_mem _ hy)) σ')
    have hcur0 : cursorFor child (σ.log.take p) =
        cursorFor child (σ.log.take 0) ++ cursorFor child (σ.log.take p) := by
      simp [cursorFor]
    exact .catchOk (hwalk hreal (Nat.zero_le p) hcur0 hst s) hcs

/-! #### 7c. M6 checkpoint draws (`m6_writeBootstrap_noDraws`, `m6_fineDraws_cursorFor`, `m6_callDraws_fresh`) -/

/-- Instantiate the shared ABI-polymorphic `DrawTrace` on `ConcurrentRuntimeM6`. -/
@[reducible] private noncomputable def m6ToDrawTrace (σ : MultiProcess.ConcurrentRuntime) : DrawTrace MultiProcess.abi where
  p := σ.p
  code := σ.code
  log := σ.log
  activations := fun i => (m6States σ i).activations
  draws := fun i => (m6States σ i).cells.draws
  startAct := by rw [m6States_zero, σ.start.act]
  startDraws := by rw [m6States_zero, σ.start.draws]
  stepAct := fun i hi => (m6States_step σ hi).stack
  stepDraw := fun i hi => (m6States_step σ hi).cells.draw

private theorem openPublicM6_append {p : Nat} (xs ys : List (Label MultiProcess.abi p)) :
    MultiProcess.OpenPublic (xs ++ ys) = ys.foldl MultiProcess.openPublicStep (MultiProcess.OpenPublic xs) :=
  List.foldl_append

private theorem openPublicM6_mem_of_enter {p : Nat} {pre : List (Label MultiProcess.abi p)}
    {owner : Activation p} {c : MultiProcess.Call} {args : MultiProcess.Args c} :
    (owner, MultiProcess.receiverAccess c) ∈ MultiProcess.OpenPublic (pre ++ [⟨owner, .enterABI c args⟩]) := by
  rw [openPublicM6_append]
  simp [MultiProcess.openPublicStep]

private theorem openPublicM6_mem_preserved {p : Nat} {xs : List (Label MultiProcess.abi p)}
    {acc : List (Activation p × ReceiverAccess)} {owner : Activation p} {a : ReceiverAccess}
    (hmem : (owner, a) ∈ acc)
    (hno : ∀ l ∈ xs, l.activation = owner → l.isABI = false) :
    (owner, a) ∈ xs.foldl MultiProcess.openPublicStep acc := by
  induction xs generalizing acc with
  | nil => exact hmem
  | cons l ls ih =>
    apply ih _ (fun l' hl' => hno l' (List.mem_cons_of_mem _ hl'))
    have hl : l.activation = owner → l.isABI = false := hno l (List.mem_cons_self ..)
    cases hobs : l.observation with
    | enterABI c args =>
      simp only [MultiProcess.openPublicStep, hobs]
      exact List.mem_cons_of_mem _ hmem
    | leaveABI c args ret out =>
      simp only [MultiProcess.openPublicStep, hobs, List.mem_filter, decide_eq_true_eq]
      refine ⟨hmem, fun heq => ?_⟩
      have hfalse := hl heq.symm
      simp [Label.isABI, hobs] at hfalse
    | leaveUnwoundABI c args =>
      simp only [MultiProcess.openPublicStep, hobs, List.mem_filter, decide_eq_true_eq]
      refine ⟨hmem, fun heq => ?_⟩
      have hfalse := hl heq.symm
      simp [Label.isABI, hobs] at hfalse
    | _ =>
      simp only [MultiProcess.openPublicStep, hobs]
      exact hmem

private theorem m6Inner_no_owner_abi (σ : MultiProcess.ConcurrentRuntime)
    {owner : Activation σ.p} {prior inner later : List (Label MultiProcess.abi σ.p)}
    {c : MultiProcess.Call} {args : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c args ret}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later)) :
    ∀ l' ∈ inner, l'.activation = owner → l'.isABI = false := by
  have hLeavePref :
      (prior ++ ⟨owner, .enterABI c args⟩ :: inner) ++ [⟨owner, .leaveABI c args ret out⟩] <+: σ.log := by
    rw [hlog]; refine ⟨later, ?_⟩; simp [List.append_assoc]
  obtain ⟨_, prior', inner', heq, hno'⟩ := σ.bracketed.1 _ _ hLeavePref c args ret out rfl
  have hact0 : ActivationReplay (Activations.empty σ.code) σ.log (m6States σ σ.log.length).activations :=
    (m6ToDrawTrace σ).activationsReplay
  have hact := hlog ▸ hact0
  by_cases hlen : prior'.length ≤ prior.length
  · intro l' hl' hown
    have hmem : l' ∈ inner' := by
      have hdrop := congrArg (List.drop (prior'.length + 1)) heq
      have h1 : (prior' ++ ⟨owner, .enterABI c args⟩ :: inner').drop (prior'.length + 1) = inner' := by
        rw [show prior' ++ ⟨owner, .enterABI c args⟩ :: inner' =
          (prior' ++ [⟨owner, .enterABI c args⟩]) ++ inner' by simp,
          List.drop_append_of_le_length (by simp)]
        simp
      rw [h1] at hdrop
      rw [← hdrop]
      have h2 : inner = (prior ++ ⟨owner, .enterABI c args⟩ :: inner).drop (prior.length + 1) := by
        rw [show prior ++ ⟨owner, .enterABI c args⟩ :: inner =
          (prior ++ [⟨owner, .enterABI c args⟩]) ++ inner by simp,
          List.drop_append_of_le_length (by simp)]
        simp
      have hsub : List.drop (prior.length + 1) (prior ++ ⟨owner, .enterABI c args⟩ :: inner) <:+
          List.drop (prior'.length + 1) (prior ++ ⟨owner, .enterABI c args⟩ :: inner) := by
        set L := prior ++ ⟨owner, .enterABI c args⟩ :: inner
        refine ⟨(L.drop (prior'.length + 1)).take (prior.length - prior'.length), ?_⟩
        have htd := List.take_append_drop (prior.length - prior'.length) (L.drop (prior'.length + 1))
        rw [List.drop_drop, show prior'.length + 1 + (prior.length - prior'.length) = prior.length + 1 by omega] at htd
        exact htd
      exact hsub.subset (h2 ▸ hl')
    exact hno' l' hmem hown
  · exfalso
    have hgt : prior.length < prior'.length := Nat.lt_of_not_ge hlen
    have hat : (prior ++ ⟨owner, .enterABI c args⟩ :: inner)[prior'.length]? =
        some ⟨owner, .enterABI c args⟩ := by
      rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hidx : prior'.length - (prior.length + 1) < inner.length := by
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_cons] at hl
      omega
    have hmem : ⟨owner, .enterABI c args⟩ ∈ inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later := by
      have h1 : (prior ++ ⟨owner, .enterABI c args⟩ :: inner)[prior'.length]? =
          inner[prior'.length - (prior.length + 1)]? := by
        rw [List.getElem?_append_right (by omega),
          show prior'.length - prior.length = (prior'.length - (prior.length + 1)) + 1 by omega,
          List.getElem?_cons_succ]
      rw [h1] at hat
      exact List.mem_append_left _ (List.mem_of_getElem? hat)
    exact no_enter_same_owner_after hact _ hmem c args rfl

private theorem m6EnterPos_matches (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {act : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨act, .leaveABI c a ret out⟩) :
    m6EnterPos σ j < j ∧ σ.log[m6EnterPos σ j]? = some ⟨act, .enterABI c a⟩ ∧
      ∀ e, m6EnterPos σ j < e → e < j → ∀ l, σ.log[e]? = some l → l.activation = act → l.isABI = false := by
  have hpre : σ.log.take j ++ [σ.log[j]] <+: σ.log := by
    rw [← List.take_succ_eq_append_getElem hj]; exact List.take_prefix _ _
  obtain ⟨-, prior, inner, hsplit, hinner⟩ := σ.bracketed.1 _ _ hpre c a ret out (by rw [hl])
  rw [hl] at hsplit
  dsimp only at hsplit hinner
  have hlen : prior.length < j := by
    have := congrArg List.length hsplit
    simp at this
    have hj' : (σ.log.take j).length = j := by simp; omega
    omega
  have hat : ∀ e, e < j → σ.log[e]? = (σ.log.take j)[e]? := fun e he => by
    rw [List.getElem?_take]; simp [he]
  have henter : σ.log[prior.length]? = some ⟨act, .enterABI c a⟩ := by
    rw [hat _ hlen, hsplit]; simp
  have hbetween : ∀ e, prior.length < e → e < j → ∀ l, σ.log[e]? = some l → l.activation = act → l.isABI = false := by
    intro e h1 h2 l hle hact
    rw [hat _ h2, hsplit, List.getElem?_append_right (by omega)] at hle
    have hidx : e - prior.length = (e - prior.length - 1) + 1 := by omega
    rw [hidx, List.getElem?_cons_succ] at hle
    exact hinner l (List.mem_of_getElem? hle) (by rw [hl]; exact hact)
  set q : Nat → Bool := fun e =>
    match σ.log[e]?, σ.log[j]? with
    | some l, some l' =>
      match l.observation, l'.observation with
      | .enterABI .., .leaveABI .. => decide (l.activation = l'.activation)
      | _, _ => false
    | _, _ => false
  have hq0 : q prior.length = true := by
    simp only [q, henter, List.getElem?_eq_getElem hj, hl]; simp
  have hqgt : ∀ e, prior.length < e → e < j → q e = false := by
    intro e h1 h2
    simp only [q]
    cases hle : σ.log[e]? with
    | none => rfl
    | some l =>
      simp only [List.getElem?_eq_getElem hj, hl]
      obtain ⟨act', obs⟩ := l
      cases obs <;> try rfl
      simp only [decide_eq_false_iff_not]
      intro hact'
      have hfalse := hbetween e h1 h2 _ hle hact'
      simp [Label.isABI] at hfalse
  have hmem : prior.length ∈ (List.range j).filter q :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlen, hq0⟩
  have hne : (List.range j).filter q ≠ [] := List.ne_nil_of_mem hmem
  have hsorted : ((List.range j).filter q).Pairwise (· < ·) :=
    List.Pairwise.filter q (List.pairwise_lt_range)
  have hle_last : prior.length ≤ ((List.range j).filter q).getLastD 0 :=
    le_getLastD_of_mem hsorted hmem 0
  have hlast_mem := List.mem_filter.mp (getLastD_mem hne 0)
  have hlast_lt : ((List.range j).filter q).getLastD 0 < j := List.mem_range.mp hlast_mem.1
  have heq : ((List.range j).filter q).getLastD 0 = prior.length := by
    by_contra hne'
    have hgt : prior.length < ((List.range j).filter q).getLastD 0 := by omega
    have := hqgt _ hgt hlast_lt
    rw [hlast_mem.2] at this
    cases this
  have henter_eq : m6EnterPos σ j = prior.length := heq
  rw [henter_eq]
  exact ⟨hlen, henter, hbetween⟩

private theorem m6Log_split_call (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    σ.log = σ.log.take (m6EnterPos σ j) ++
      ⟨owner, .enterABI c a⟩ :: (((σ.log.take j).drop (m6EnterPos σ j + 1)) ++
      ⟨owner, .leaveABI c a ret out⟩ :: σ.log.drop (j + 1)) := by
  obtain ⟨hej, hen, -⟩ := m6EnterPos_matches σ hj hl
  have he : m6EnterPos σ j < σ.log.length := by omega
  have hle : σ.log[m6EnterPos σ j] = ⟨owner, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem he] at hen; exact Option.some.inj hen
  conv_lhs => rw [← List.take_append_drop j σ.log]
  rw [List.drop_eq_getElem_cons hj, hl]
  conv_lhs => rw [← List.take_append_drop (m6EnterPos σ j) (σ.log.take j)]
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hej)]
  have hlen_t : m6EnterPos σ j < (σ.log.take j).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlen_t, List.getElem_take, hle]
  simp [List.append_assoc]

private theorem m6No_enter_same_lane (σ : MultiProcess.ConcurrentRuntime)
    {owner : Activation σ.p} {prior inner later : List (Label MultiProcess.abi σ.p)}
    {c : MultiProcess.Call} {args : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c args ret}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    {l : Label MultiProcess.abi σ.p} (hl : l ∈ inner) {c' : MultiProcess.Call} {args' : MultiProcess.Args c'}
    (hobs : l.observation = .enterABI c' args') (hlane : l.activation.lane = owner.lane) : False := by
  have hno := m6Inner_no_owner_abi σ hlog
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hl
  have hxsNo : ∀ l' ∈ xs, l'.activation = owner → l'.isABI = false :=
    fun l' hl' => hno l' (List.mem_append_left _ hl')
  have hOwnerIn : (owner, MultiProcess.receiverAccess c) ∈ MultiProcess.OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: xs) := by
    rw [show prior ++ ⟨owner, .enterABI c args⟩ :: xs =
      (prior ++ [⟨owner, .enterABI c args⟩]) ++ xs by simp [List.append_assoc]]
    rw [openPublicM6_append]
    exact openPublicM6_mem_preserved openPublicM6_mem_of_enter hxsNo
  have hPref : (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] <+: σ.log := by
    rw [hlog]
    exact ⟨ys ++ ⟨owner, .leaveABI c args ret out⟩ :: later, by simp [List.append_assoc]⟩
  have hd := (σ.disjoint.1 _ l hPref c' args' hobs).1 owner.ticket (MultiProcess.receiverAccess c)
  rw [hlane] at hd
  exact hd hOwnerIn

private theorem m6No_enter_while_exclusive (σ : MultiProcess.ConcurrentRuntime)
    {owner : Activation σ.p} {prior inner later : List (Label MultiProcess.abi σ.p)}
    {c : MultiProcess.Call} {args : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c args ret}
    {iid : InputId}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : MultiProcess.receiverAccess c = .exclusive iid)
    {l : Label MultiProcess.abi σ.p} (hl : l ∈ inner) {c' : MultiProcess.Call} {args' : MultiProcess.Args c'}
    (hobs : l.observation = .enterABI c' args')
    (hacc' : MultiProcess.receiverAccess c' = .exclusive iid ∨ MultiProcess.receiverAccess c' = .shared iid) : False := by
  have hno := m6Inner_no_owner_abi σ hlog
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hl
  have hxsNo : ∀ l' ∈ xs, l'.activation = owner → l'.isABI = false :=
    fun l' hl' => hno l' (List.mem_append_left _ hl')
  have hOwnerIn : (owner, .exclusive iid) ∈ MultiProcess.OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: xs) := by
    rw [← hacc]
    rw [show prior ++ ⟨owner, .enterABI c args⟩ :: xs =
      (prior ++ [⟨owner, .enterABI c args⟩]) ++ xs by simp [List.append_assoc]]
    rw [openPublicM6_append]
    exact openPublicM6_mem_preserved openPublicM6_mem_of_enter hxsNo
  have hPref : (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] <+: σ.log := by
    rw [hlog]
    exact ⟨ys ++ ⟨owner, .leaveABI c args ret out⟩ :: later, by simp [List.append_assoc]⟩
  have hd := (σ.disjoint.1 _ l hPref c' args' hobs).2.1
  rcases hacc' with h1 | h2
  · rw [h1] at hd; exact (hd owner).1 hOwnerIn
  · rw [h2] at hd; exact hd owner hOwnerIn

private theorem m6SameLane_disjoint (σ : MultiProcess.ConcurrentRuntime) {j' j : Nat}
    (hjj : j' < j) (hj : j < σ.log.length)
    {owner' owner : Activation σ.p} {c' c : MultiProcess.Call} {a' : MultiProcess.Args c'} {a : MultiProcess.Args c}
    {ret' : MultiProcess.CallReturn c'} {ret : MultiProcess.CallReturn c} {out' : MultiProcess.Writeback c' a' ret'} {out : MultiProcess.Writeback c a ret}
    (hl' : σ.log[j'] = ⟨owner', .leaveABI c' a' ret' out'⟩)
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hlane : owner'.lane = owner.lane) : j' < m6EnterPos σ j := by
  have hj' : j' < σ.log.length := by omega
  obtain ⟨he'j', hen', hbet'⟩ := m6EnterPos_matches σ hj' hl'
  obtain ⟨hej, hen, hbet⟩ := m6EnterPos_matches σ hj hl
  by_contra hnot
  have hge : m6EnterPos σ j ≤ j' := Nat.le_of_not_lt hnot
  rcases Nat.lt_or_eq_of_le hge with hlt_ej' | heq_ej'
  · rcases Nat.lt_trichotomy (m6EnterPos σ j') (m6EnterPos σ j) with hlt | heq | hgt
    · have hsplit := m6Log_split_call σ hj' hl'
      have hmem : ⟨owner, .enterABI c a⟩ ∈ (σ.log.take j').drop (m6EnterPos σ j' + 1) := by
        have hidx : m6EnterPos σ j - (m6EnterPos σ j' + 1) < ((σ.log.take j').drop (m6EnterPos σ j' + 1)).length := by
          simp; omega
        have := List.getElem_mem hidx
        rw [List.getElem_drop, List.getElem_take] at this
        have hget : σ.log[m6EnterPos σ j]'(by omega) = ⟨owner, .enterABI c a⟩ := by
          rw [List.getElem?_eq_getElem (by omega)] at hen; exact Option.some.inj hen
        simpa [show m6EnterPos σ j' + 1 + (m6EnterPos σ j - (m6EnterPos σ j' + 1)) = m6EnterPos σ j by omega, hget] using this
      exact m6No_enter_same_lane σ hsplit hmem rfl hlane.symm
    · rw [heq] at hen'
      rw [hen] at hen'
      have hact : owner' = owner := congrArg Label.activation (Option.some.inj hen').symm
      have habi := hbet j' hlt_ej' hjj _ (by rw [List.getElem?_eq_getElem hj', hl']) hact
      simp [Label.isABI] at habi
    · have hsplit := m6Log_split_call σ hj hl
      have hmem : ⟨owner', .enterABI c' a'⟩ ∈ (σ.log.take j).drop (m6EnterPos σ j + 1) := by
        have hidx : m6EnterPos σ j' - (m6EnterPos σ j + 1) < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length := by
          simp; omega
        have := List.getElem_mem hidx
        rw [List.getElem_drop, List.getElem_take] at this
        have hget : σ.log[m6EnterPos σ j']'(by omega) = ⟨owner', .enterABI c' a'⟩ := by
          rw [List.getElem?_eq_getElem (by omega)] at hen'; exact Option.some.inj hen'
        simpa [show m6EnterPos σ j + 1 + (m6EnterPos σ j' - (m6EnterPos σ j + 1)) = m6EnterPos σ j' by omega, hget] using this
      exact m6No_enter_same_lane σ hsplit hmem rfl hlane
  · rw [heq_ej', List.getElem?_eq_getElem hj', hl'] at hen
    simp at hen

private theorem m6Exclusive_enter_lt (σ : MultiProcess.ConcurrentRuntime) {j' j : Nat}
    (hjj : j' < j) (hj : j < σ.log.length)
    {owner' owner : Activation σ.p} {c' c : MultiProcess.Call} {a' : MultiProcess.Args c'} {a : MultiProcess.Args c}
    {ret' : MultiProcess.CallReturn c'} {ret : MultiProcess.CallReturn c} {out' : MultiProcess.Writeback c' a' ret'} {out : MultiProcess.Writeback c a ret}
    (hl' : σ.log[j'] = ⟨owner', .leaveABI c' a' ret' out'⟩)
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    {iid : InputId} (hacc' : MultiProcess.receiverAccess c' = .exclusive iid) (hacc : MultiProcess.receiverAccess c = .exclusive iid) :
    m6EnterPos σ j' < m6EnterPos σ j := by
  have hj' : j' < σ.log.length := by omega
  obtain ⟨he'j', hen', -⟩ := m6EnterPos_matches σ hj' hl'
  obtain ⟨hej, hen, hbet⟩ := m6EnterPos_matches σ hj hl
  by_contra hnot
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hlt | heq
  · have hsplit := m6Log_split_call σ hj hl
    have hmem : ⟨owner', .enterABI c' a'⟩ ∈ (σ.log.take j).drop (m6EnterPos σ j + 1) := by
      have hidx : m6EnterPos σ j' - (m6EnterPos σ j + 1) < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length := by
        simp; omega
      have := List.getElem_mem hidx
      rw [List.getElem_drop, List.getElem_take] at this
      have hget : σ.log[m6EnterPos σ j']'(by omega) = ⟨owner', .enterABI c' a'⟩ := by
        rw [List.getElem?_eq_getElem (by omega)] at hen'; exact Option.some.inj hen'
      simpa [show m6EnterPos σ j + 1 + (m6EnterPos σ j' - (m6EnterPos σ j + 1)) = m6EnterPos σ j' by omega, hget] using this
    exact m6No_enter_while_exclusive σ hsplit hacc hmem rfl (.inl hacc')
  · rw [← heq] at hen'
    rw [hen] at hen'
    have hact : owner' = owner := congrArg Label.activation (Option.some.inj hen').symm
    have habi := hbet j' (by omega) hjj _ (by rw [List.getElem?_eq_getElem hj', hl']) hact
    simp [Label.isABI] at habi

private theorem m6SameInput_owner_lt (σ : MultiProcess.ConcurrentRuntime)
    {owner₁ : Activation σ.p} {prior inner later : List (Label MultiProcess.abi σ.p)}
    {c₁ : MultiProcess.Call} {args₁ : MultiProcess.Args c₁} {ret₁ : MultiProcess.CallReturn c₁} {out₁ : MultiProcess.Writeback c₁ args₁ ret₁}
    {iid : InputId}
    (hlog : σ.log = prior ++ ⟨owner₁, .enterABI c₁ args₁⟩ :: (inner ++ ⟨owner₁, .leaveABI c₁ args₁ ret₁ out₁⟩ :: later))
    (hacc₁ : MultiProcess.receiverAccess c₁ = .exclusive iid)
    {e₂ : Nat} {owner₂ : Activation σ.p} {c₂ : MultiProcess.Call} {args₂ : MultiProcess.Args c₂}
    (he₂ : σ.log[e₂]? = some ⟨owner₂, .enterABI c₂ args₂⟩) (hacc₂ : MultiProcess.receiverAccess c₂ = .exclusive iid)
    (hafter : prior.length < e₂)
    {d₁ : Nat} {rec₁ : DrawRecord σ.p} (hd₁ : (σ.log.map Label.drawEvent)[d₁]? = some (some (.returned rec₁)))
    (hin₁ : d₁ < prior.length + 1 + inner.length)
    {L₂ : Nat} {rec₂ : DrawRecord σ.p} (hL₂ : (σ.log.map Label.drawEvent)[L₂]? = some (some (.linearize rec₂)))
    (hpar₂ : rec₂.call.parent = owner₂.ticket)
    {a b' : UInt64} (ha : rec₁.answer = some a) (hb : rec₂.answer = some b') : a.toNat < b'.toNat := by
  have run := (m6ToDrawTrace σ).drawReplay
  obtain ⟨L₁, hL₁lt, hL₁⟩ := run.returned_has_linearization hd₁
  have hL₂gt := (m6ToDrawTrace σ).linearize_after_enter he₂ hL₂ hpar₂
  have hleave : prior.length + 1 + inner.length < e₂ := by
    by_contra hnot
    have hle : e₂ ≤ prior.length + 1 + inner.length := Nat.le_of_not_lt hnot
    rw [hlog] at he₂
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hk : e₂ - prior.length - 1 < inner.length := by omega
      have hget : (prior ++ ⟨owner₁, .enterABI c₁ args₁⟩ :: (inner ++ ⟨owner₁, .leaveABI c₁ args₁ ret₁ out₁⟩ :: later))[e₂]? =
          inner[e₂ - prior.length - 1]? := by
        rw [List.getElem?_append_right (by omega), show e₂ - prior.length = (e₂ - prior.length - 1) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_left hk]
        simp
      rw [hget] at he₂
      exact m6No_enter_while_exclusive σ hlog hacc₁ (List.mem_of_getElem? he₂) rfl (.inl hacc₂)
    · subst heq
      rw [List.getElem?_append_right (by omega), show prior.length + 1 + inner.length - prior.length =
        inner.length + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        Nat.sub_self, List.getElem?_cons_zero] at he₂
      simp at he₂
  exact run.linearize_owner_lt (by omega : L₁ < L₂) hL₁ hL₂ ha hb

private theorem m6Stack_tail_not_resourceLeaf (σ : MultiProcess.ConcurrentRuntime) :
    ∀ (i : Nat), i ≤ σ.log.length → ∀ lane top rest,
      (m6States σ i).activations.stack lane = top :: rest →
      ∀ fr ∈ rest, fr.entry.resourceLeaf = false := by
  intro i
  induction i with
  | zero =>
    intro _ lane top rest h
    rw [m6States_zero, σ.start.act] at h; cases h
  | succ i ih =>
    intro hi lane top rest h fr hfr
    have hstep := (m6States_step σ (j := i) (by omega)).stack
    by_cases hlane : lane = σ.log[i].activation.lane
    · subst hlane
      exact bracketStep_tail_not_resourceLeaf hstep.current (ih (by omega) _) top rest h fr hfr
    · rw [hstep.otherLanes lane hlane] at h
      exact ih (by omega) lane top rest h fr hfr

private theorem m6ReturnSite_prefix (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {rep : ReplyAt Generated.signature}
    (hl : σ.log[j] = ⟨owner, .returnSite rep⟩) :
    ∃ (ancestor : Option (Activation σ.p)) (e : Entry MultiProcess.abi) (f : (σ.code e).body.Frame)
      (g : CursorState (σ.code e).body.Frame) (u : Bool) (drops : List DropItem),
      e.resourceLeaf = false ∧
      ⟨owner, ancestor, e, .waiting f rep.ticket, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane ∧
      BodyPrefix (σ.code e).body (.running (σ.code e).body.entry)
        (e.events owner (σ.log.take j) ++ [.leave rep]) g := by
  have hstep := (m6States_step σ hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  have hhist := (m6History σ j (Nat.le_of_lt hj)).frames owner.lane
  have htail := m6Stack_tail_not_resourceLeaf σ j (Nat.le_of_lt hj) owner.lane
  obtain ⟨k, a, v, t⟩ := rep
  change BracketStep σ.code owner _ _ (some (.returnSite ⟨k, a, v, t⟩)) _ _ at hcur
  generalize hst : (m6States σ j).activations.stack owner.lane = stack at hcur hhist htail
  generalize (m6States σ (j + 1)).activations.nextTicket = next at hcur
  generalize (m6States σ (j + 1)).activations.stack owner.lane = after at hcur
  cases hcur with
  | returnSite _ _ _ resume _ =>
    have hleaf := htail _ _ rfl _ List.mem_cons_self
    have hsusp := stackHistory_second hhist
    exact ⟨_, _, _, _, _, _, hleaf, List.mem_cons_of_mem _ List.mem_cons_self, hsusp.append resume⟩
  | returnCatchErr _ resume =>
    have hleaf := htail _ _ rfl _ List.mem_cons_self
    have hsusp := stackHistory_second hhist
    exact ⟨_, _, _, _, _, _, hleaf, List.mem_cons_of_mem _ List.mem_cons_self, hsusp.append resume⟩
  | returnOnceLockGetOrInit _ resume =>
    have hleaf := htail _ _ rfl _ List.mem_cons_self
    have hsusp := stackHistory_second hhist
    exact ⟨_, _, _, _, _, _, hleaf, List.mem_cons_of_mem _ List.mem_cons_self, hsusp.append resume⟩

private theorem m6Stack_abi_span (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∀ d, m6EnterPos σ j < d → d ≤ j →
      ∃ (sites : List (Saved σ.code σ.p)) (f : CursorState (σ.code (.abi c a)).body.Frame)
        (u : Bool) (drops : List DropItem),
        (m6States σ d).activations.stack owner.lane = sites ++ [⟨owner, none, .abi c a, f, u, drops⟩] ∧
        ∀ fr ∈ sites, (∃ k arg, fr.entry = .site k arg) ∨ (∃ path, fr.entry = .stagedDrop path) := by
  obtain ⟨hej, hen, hbet⟩ := m6EnterPos_matches σ hj hl
  have he : m6EnterPos σ j < σ.log.length := by omega
  have hle : σ.log[m6EnterPos σ j] = ⟨owner, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem he] at hen; exact Option.some.inj hen
  have hbase : ∃ (sites : List (Saved σ.code σ.p)) (f : CursorState (σ.code (.abi c a)).body.Frame)
      (u : Bool) (drops : List DropItem),
      (m6States σ (m6EnterPos σ j + 1)).activations.stack owner.lane = sites ++ [⟨owner, none, .abi c a, f, u, drops⟩] ∧
      ∀ fr ∈ sites, (∃ k arg, fr.entry = .site k arg) ∨ (∃ path, fr.entry = .stagedDrop path) := by
    have hstep := (m6States_step σ he).stack
    rw [hle] at hstep
    have hcur := hstep.current
    change BracketStep σ.code owner _ _ (some (.enter c a)) _ _ at hcur
    generalize (m6States σ (m6EnterPos σ j)).activations.stack owner.lane = st at hcur
    generalize (m6States σ (m6EnterPos σ j + 1)).activations.nextTicket = nx at hcur
    generalize hst : (m6States σ (m6EnterPos σ j + 1)).activations.stack owner.lane = af at hcur
    cases hcur with
    | enter _ =>
      exact ⟨[], .running (σ.code (.abi c a)).body.entry, false, [], rfl, fun _ h => nomatch h⟩
  intro d hed hdj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show m6EnterPos σ j + 1 ≤ d by omega)
  induction m with
  | zero => exact hbase
  | succ m ih =>
    obtain ⟨sites, f, u, drops, hstack, hsites⟩ := ih (by omega) (by omega)
    set t := m6EnterPos σ j + 1 + m
    have ht_lt : t < σ.log.length := by omega
    have hstep := (m6States_step σ ht_lt).stack
    by_cases hlane : owner.lane = σ.log[t].activation.lane
    · have hnoLeave : (∀ c' a' ret' out', σ.log[t].bracket = some (.leave c' a' ret' out') →
          σ.log[t].activation ≠ owner) ∧
        (∀ c' a', σ.log[t].bracket = some (.leaveUnwoundABI c' a') →
          σ.log[t].activation ≠ owner) := by
        constructor
        · intro c' a' ret' out' hbr hact
          have habi := hbet t (by omega) (by omega) σ.log[t] (List.getElem?_eq_getElem ht_lt) hact
          generalize σ.log[t] = lab at hbr habi
          cases lab with
          | mk act' obs' => cases obs' <;> simp [Label.bracket, Label.isABI] at hbr habi
        · intro c' a' hbr hact
          have habi := hbet t (by omega) (by omega) σ.log[t] (List.getElem?_eq_getElem ht_lt) hact
          generalize σ.log[t] = lab at hbr habi
          cases lab with
          | mk act' obs' => cases obs' <;> simp [Label.bracket, Label.isABI] at hbr habi
      rw [show m6EnterPos σ j + 1 + (m + 1) = t + 1 by omega, hlane]
      exact bracketStep_abi_span hstep.current hnoLeave (hlane ▸ hstack) hsites
    · rw [show m6EnterPos σ j + 1 + (m + 1) = t + 1 by omega, hstep.otherLanes owner.lane hlane]
      exact ⟨sites, f, u, drops, hstack, hsites⟩

private theorem m6Entry_noAtomicUpdate_of_nonExclusive (c : MultiProcess.Call) (a : MultiProcess.Args c)
    (hno : ∀ iid, MultiProcess.receiverAccess c ≠ .exclusive iid) :
    (MultiProcess.entryCode c a).body.ReadsWithin (fun s : Generated.Site => s ≠ .atomicUpdate) := by
  cases c with
  | session sc =>
    exact sessionEntry_noAtomicUpdate_of_nonExclusive sc a.down (fun iid h => hno iid h)
  | newRoot _ => reads_within
  | writeBootstrap _ _ _ _ => exact writeBootstrap_noAtomicUpdate _ _ _ _
  | loadBootstrapMapped _ _ _ _ => reads_within
  | loadBootstrapMappedRoot _ _ _ _ => reads_within
  | thaw _ _ => reads_within
  | nameNativeModule iid _ _ => exact (hno iid rfl).elim
  | registerUnexposedDefs iid _ _ => exact (hno iid rfl).elim
  | enterRootView iid _ _ _ _ _ _ => exact (hno iid rfl).elim
  | beginModuleArtifact iid _ => exact (hno iid rfl).elim
  | commitModuleArtifact iid _ _ _ => exact (hno iid rfl).elim
  | rollbackModuleArtifact iid _ => exact (hno iid rfl).elim
  | importModuleArtifact iid _ _ _ => exact (hno iid rfl).elim
  | freeze iid => exact (hno iid rfl).elim
  | checkerPool _ => reads_within
  | cloneCheckers _ =>
    dsimp only [MultiProcess.entryCode]
    exact Body.ReadsWithin.lift _
  | bindCheckers iid _ => exact (hno iid rfl).elim

private theorem m6TargetInput_of_receiverAccess_exclusive {c : MultiProcess.Call} {iid : InputId}
    (h : MultiProcess.receiverAccess c = .exclusive iid) : MultiProcess.Call.targetInput c = some iid := by
  cases c with
  | session sc => exact targetInput_of_receiverAccess_exclusive h
  | _ => simp_all [MultiProcess.receiverAccess, MultiProcess.Call.targetInput]

private theorem m6DrawEvent_returned_label {p : Nat} {l : Label MultiProcess.abi p} {rec : DrawRecord p}
    (h : l.drawEvent = some (.returned rec)) :
    ∃ v, l = ⟨⟨rec.call.lane, rec.call.parent⟩, .returnSite ⟨.atomicUpdate, rec.call.arg, v, rec.call.ticket.serial⟩⟩ := by
  obtain ⟨v, hl, -⟩ := drawEvent_returned h
  exact ⟨v, hl⟩

private theorem m6DrawsByCaller (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    {d : Nat} {rec : DrawRecord σ.p} (hed : m6EnterPos σ j < d) (hdj : d < j)
    (hd_ret : (σ.log.map Label.drawEvent)[d]? = some (some (.returned rec)))
    (hlane : rec.call.lane = owner.lane) :
    rec.call.parent = owner.ticket ∧ ∃ iid, MultiProcess.receiverAccess c = .exclusive iid := by
  have hd : d < σ.log.length := by omega
  rw [List.getElem?_map, List.getElem?_eq_getElem hd, Option.map_some] at hd_ret
  obtain ⟨v, hld⟩ := m6DrawEvent_returned_label (Option.some.inj hd_ret)
  obtain ⟨ancestor, e, f, g, u, drops, hleaf, hmem, hpref⟩ := m6ReturnSite_prefix σ hd hld
  have hleave_mem : .leave ⟨.atomicUpdate, rec.call.arg, v, rec.call.ticket.serial⟩ ∈
      e.events ⟨rec.call.lane, rec.call.parent⟩ (σ.log.take d) ++
        [.leave ⟨.atomicUpdate, rec.call.arg, v, rec.call.ticket.serial⟩] :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨sites, f0, u0, drops0, hstack, hsites⟩ := m6Stack_abi_span σ hj hl d hed (Nat.le_of_lt hdj)
  rw [hlane, hstack] at hmem
  rcases List.mem_append.mp hmem with hsite_mem | hbot_mem
  · rcases hsites _ hsite_mem with ⟨k', arg', he_eq⟩ | ⟨path, he_eq⟩
    · subst he_eq
      have hne : k' ≠ .atomicUpdate := by
        intro hk
        subst hk
        simp [Entry.resourceLeaf, isResourceSite] at hleaf
      have hnoSite : (siteEntryCode (A := MultiProcess.abi) k' arg').body.ReadsWithin (fun s : Generated.Site => s ≠ .atomicUpdate) := by
        have hk0 := siteEntry_noAtomicUpdate k' arg' hne
        cases k' with
        | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
        | catchWorker_parse_Input_recheck_0 => rcases arg' with ⟨_, _, _⟩; exact hk0
        | onceLockGetOrInit _ _ => rcases arg' with ⟨_, _⟩; exact hk0
        | _ => exact hk0
      exact absurd rfl (readsWithin_of_eq_entry (σ.pinned.site k' arg') hpref hnoSite hleave_mem)
    · subst he_eq
      exact absurd rfl (readsWithin_of_eq_entry (σ.pinned.stagedDrop path) hpref
        (stagedDropEntry_noAtomicUpdate path) hleave_mem)
  · have hfr := List.mem_singleton.mp hbot_mem
    have hact_eq : (⟨owner.lane, rec.call.parent⟩ : Activation σ.p) = owner := congrArg Saved.activation hfr
    have hpar : rec.call.parent = owner.ticket := congrArg Activation.ticket hact_eq
    have he_eq : e = .abi c a := congrArg Saved.entry hfr
    subst he_eq
    refine ⟨hpar, ?_⟩
    by_contra hno
    have hno' : ∀ iid, MultiProcess.receiverAccess c ≠ .exclusive iid := fun iid h => hno ⟨iid, h⟩
    exact absurd rfl (readsWithin_of_eq_entry (σ.pinned.abi c a) hpref
      (m6Entry_noAtomicUpdate_of_nonExclusive c a hno') hleave_mem)

private theorem m6CallDraws_eq (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) {iid : InputId} (hti : MultiProcess.Call.targetInput c = some iid) :
    m6CallDraws σ j = ((σ.log.take j).drop (m6EnterPos σ j + 1)).filterMap (callDrawOf owner iid) := by
  unfold m6CallDraws
  rw [List.getElem?_eq_getElem hj, hl]
  dsimp only
  rw [hti]
  dsimp only
  apply filterMap_congr_of_mem
  intro l _
  unfold callDrawOf
  cases l.drawEvent with
  | none => rfl
  | some e => cases e <;> rfl

private theorem m6Span_getElem (σ : MultiProcess.ConcurrentRuntime) {j i : Nat} (hj : j ≤ σ.log.length)
    (hi : i < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length) :
    ((σ.log.take j).drop (m6EnterPos σ j + 1))[i] = σ.log[m6EnterPos σ j + 1 + i]'(by
      simp only [List.length_drop, List.length_take] at hi; omega) ∧ m6EnterPos σ j + 1 + i < j := by
  simp only [List.length_drop, List.length_take] at hi
  rw [List.getElem_drop, List.getElem_take]
  exact ⟨rfl, by omega⟩

private theorem m6CallDraw_at (σ : MultiProcess.ConcurrentRuntime) {j i : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {iid : InputId}
    (hi : i < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length) {x : InputId × U64}
    (hx : callDrawOf owner iid ((σ.log.take j).drop (m6EnterPos σ j + 1))[i] = some x) :
    ∃ rec o, m6EnterPos σ j < m6EnterPos σ j + 1 + i ∧ m6EnterPos σ j + 1 + i < j ∧
      (σ.log.map Label.drawEvent)[m6EnterPos σ j + 1 + i]? = some (some (.returned rec)) ∧
      rec.call.lane = owner.lane ∧ rec.answer = some o ∧ x = (iid, ⟨o.toBitVec⟩) := by
  obtain ⟨heq, hlt⟩ := m6Span_getElem σ (Nat.le_of_lt hj) hi
  rw [heq] at hx
  obtain ⟨rec, o, hev, hlane, ho, rfl⟩ := callDrawOf_some hx
  refine ⟨rec, o, by omega, hlt, ?_, hlane, ho, rfl⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hev]

private theorem m6ReturnSite_ticket_lt (σ : MultiProcess.ConcurrentRuntime) {p : Nat} (hp : p < σ.log.length)
    {owner : Activation σ.p} {rep : ReplyAt Generated.signature}
    (hl : σ.log[p] = ⟨owner, .returnSite rep⟩) :
    owner.ticket.serial < (m6States σ p).activations.nextTicket := by
  obtain ⟨_, _, _, _, _, _, _, hmem, _⟩ := m6ReturnSite_prefix σ hp hl
  exact ((m6ToDrawTrace σ).ticketsBelow p (Nat.le_of_lt hp) owner.lane _ hmem).1

private theorem m6CursorFor_eq_span (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    cursorFor owner (σ.log.take j) = cursorFor owner ((σ.log.take j).drop (m6EnterPos σ j + 1)) := by
  obtain ⟨hej, hen, -⟩ := m6EnterPos_matches σ hj hl
  have he : m6EnterPos σ j < σ.log.length := by omega
  have hle : σ.log[m6EnterPos σ j] = ⟨owner, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem he] at hen; exact Option.some.inj hen
  have hfresh : owner.ticket.serial = (m6States σ (m6EnterPos σ j)).activations.nextTicket := by
    have hs := (m6States_step σ he).stack
    rw [hle] at hs
    exact ActivationStep.enter_fresh hs
  conv_lhs => rw [← List.take_append_drop (m6EnterPos σ j + 1) (σ.log.take j)]
  rw [cursorFor, List.filterMap_append]
  have hnil : ((σ.log.take j).take (m6EnterPos σ j + 1)).filterMap (directReply owner) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro l hlmem
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hlmem
    simp only [List.length_take] at hp
    have hpj : p < j := by omega
    have hpl : p < σ.log.length := by omega
    rw [List.getElem_take, List.getElem_take]
    cases hobs : σ.log[p] with
    | mk act obs =>
      cases obs with
      | returnSite rep =>
        simp only [directReply]
        split
        · rename_i hact
          subst hact
          rcases Nat.lt_or_eq_of_le (show p ≤ m6EnterPos σ j by omega) with hlt | rfl
          · have hlt_tk := m6ReturnSite_ticket_lt σ hpl hobs
            have hmono := (m6ToDrawTrace σ).nextTicket_mono (Nat.le_of_lt hlt) (Nat.le_of_lt he)
            dsimp only [m6ToDrawTrace] at hmono; omega
          · rw [hle] at hobs; cases hobs
        · rfl
      | _ => rfl
  rw [hnil, List.nil_append]
  rfl

private theorem m6LeavePos_lt_len (σ : MultiProcess.ConcurrentRuntime) {k j : Nat} (hj : j < σ.log.length)
    (hjk : j = m6LeavePos σ k)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    k < ((List.range σ.log.length).filter fun idx => isLeaveM6 σ.log[idx]?).length := by
  by_contra hnot
  have hj0 : j = 0 := by
    rw [hjk, m6LeavePos, List.getD_eq_default _ _ (Nat.le_of_not_lt hnot)]
  subst hj0
  have hpre : ([] : List (Label MultiProcess.abi σ.p)) ++ [σ.log[0]] <+: σ.log := by
    refine ⟨σ.log.drop 1, ?_⟩
    rw [List.nil_append, List.singleton_append, ← List.drop_eq_getElem_cons hj, List.drop_zero]
  obtain ⟨hmem, -⟩ := σ.bracketed.1 [] σ.log[0] hpre c a ret out (by rw [hl])
  simp [MultiProcess.OpenPublic] at hmem

private theorem m6LeavePos_lt_of_lt (σ : MultiProcess.ConcurrentRuntime) {k' k : Nat} (hlt : k' < k)
    (hk : k < ((List.range σ.log.length).filter fun idx => isLeaveM6 σ.log[idx]?).length) :
    m6LeavePos σ k' < m6LeavePos σ k := by
  unfold m6LeavePos
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
  exact List.pairwise_iff_getElem.mp (List.Pairwise.filter _ List.pairwise_lt_range) k' k (by omega) hk hlt

private theorem m6LeavePos_isLeave (σ : MultiProcess.ConcurrentRuntime) {k : Nat}
    (hk : k < ((List.range σ.log.length).filter fun idx => isLeaveM6 σ.log[idx]?).length) :
    ∃ (h : m6LeavePos σ k < σ.log.length) (owner : Activation σ.p) (c : MultiProcess.Call) (a : MultiProcess.Args c)
      (ret : MultiProcess.CallReturn c) (out : MultiProcess.Writeback c a ret),
      σ.log[m6LeavePos σ k]'h = ⟨owner, .leaveABI c a ret out⟩ := by
  have hmem := List.mem_filter.mp (List.getElem_mem hk)
  have heq : m6LeavePos σ k = ((List.range σ.log.length).filter fun idx => isLeaveM6 σ.log[idx]?)[k]'hk :=
    List.getD_eq_getElem _ _ hk
  have hlt : m6LeavePos σ k < σ.log.length := heq ▸ List.mem_range.mp hmem.1
  have his : isLeaveM6 σ.log[m6LeavePos σ k]? = true := heq ▸ hmem.2
  rw [List.getElem?_eq_getElem hlt] at his
  generalize hlv : σ.log[m6LeavePos σ k]'hlt = l at his
  obtain ⟨owner, obs⟩ := l
  cases obs <;> simp [isLeaveM6] at his
  case leaveABI c a ret out => exact ⟨hlt, owner, c, a, ret, out, hlv⟩

private theorem m6Mem_drawsBefore (σ : MultiProcess.ConcurrentRuntime) {k : Nat} {p : InputId × U64} :
    p ∈ m6DrawsBefore σ k ↔ ∃ k' < k, p ∈ m6CallDraws σ (m6LeavePos σ k') := by
  induction k with
  | zero => simp [m6DrawsBefore]
  | succ k ih =>
    simp only [m6DrawsBefore, List.mem_append, List.mem_reverse, ih]
    constructor
    · rintro (h | ⟨k', hk', h⟩)
      · exact ⟨k, Nat.lt_succ_self k, h⟩
      · exact ⟨k', Nat.lt_succ_of_lt hk', h⟩
    · rintro ⟨k', hk', h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
      · exact .inr ⟨k', hlt, h⟩
      · exact .inl h

/-- A `writeBootstrap` call performs no `.atomicUpdate` (`writeBootstrap_noAtomicUpdate`),
so its `m6CallDraws` is empty. -/
theorem m6_writeBootstrap_noDraws (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {iid : InputId} {path : String} {secs : List (U32 × Model.Digest)}
    {tc : Model.Digest} {args : MultiProcess.Args (.writeBootstrap iid path secs tc)}
    {ret : MultiProcess.CallReturn (.writeBootstrap iid path secs tc)}
    {out : MultiProcess.Writeback (.writeBootstrap iid path secs tc) args ret}
    (hl : σ.log[j] = ⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args ret out⟩) :
    m6CallDraws σ j = [] := by
  rw [m6CallDraws_eq σ hj hl rfl, List.filterMap_eq_nil_iff]
  intro l hmem
  by_contra hne
  cases hx : callDrawOf owner iid l with
  | none => exact hne hx
  | some x =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨rec, o, hed, hdj, hd_ret, hlane, -, -⟩ := m6CallDraw_at σ hj hi hx
    obtain ⟨-, iid', hacc⟩ := m6DrawsByCaller σ hj hl hed hdj hd_ret hlane
    simp [MultiProcess.receiverAccess] at hacc

/-- M6 counterpart of `Run.fineDraws_cursorFor` (`Host/SessionDraws.lean`): the draws recorded in
`owner`'s fine cursor up to `leaveABI` equal `m6CallDraws σ j`. -/
theorem m6_fineDraws_cursorFor (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    {iid : InputId}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hti : MultiProcess.Call.targetInput c = some iid) :
    fineDraws iid (cursorFor owner (σ.log.take j)) = m6CallDraws σ j := by
  rw [m6CursorFor_eq_span σ hj hl, m6CallDraws_eq σ hj hl hti]
  unfold fineDraws cursorFor
  rw [List.filterMap_filterMap]
  apply filterMap_congr_of_mem
  intro l hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  obtain ⟨hget, hlt⟩ := m6Span_getElem σ (Nat.le_of_lt hj) hi
  rw [hget]
  set d := m6EnterPos σ j + 1 + i
  have hdl : d < σ.log.length := by omega
  generalize hld : σ.log[d] = lab
  obtain ⟨act, obs⟩ := lab
  cases obs with
  | returnSite rep =>
    obtain ⟨site, arg, ans, tk⟩ := rep
    cases site with
    | atomicUpdate =>
      simp only [directReply, callDrawOf, Label.drawEvent]
      by_cases hact : act = owner
      · subst hact
        simp only [↓reduceIte, Option.bind_some]
      · simp only [hact, ↓reduceIte, Option.bind_none]
        by_cases hlane : act.lane = owner.lane
        · exfalso
          have hd_ret : (σ.log.map Label.drawEvent)[d]? = some (some (.returned
              ⟨⟨act.lane, act.ticket, ⟨tk⟩, arg⟩, replyDraw ans⟩)) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hdl, hld]
            rfl
          obtain ⟨hpar, -⟩ := m6DrawsByCaller σ hj hl (by omega) hlt hd_ret hlane
          apply hact
          cases act; cases owner
          simp only at hlane hpar
          subst hlane; subst hpar; rfl
        · simp [hlane]
    | _ =>
      simp only [directReply, callDrawOf, Label.drawEvent]
      split <;> rfl
  | _ => rfl

/-- M6 counterpart of `Run.callDraws_fresh` (`Host/SessionDraws.lean`): every draw in `m6CallDraws`
at leave `k` is fresh against earlier draws of this call and all draws of calls returning before `k`. -/
theorem m6_callDraws_fresh (σ : MultiProcess.ConcurrentRuntime) {k : Nat}
    {j : Nat} (hj : j < σ.log.length) (hjk : j = m6LeavePos σ k)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c} {ret : MultiProcess.CallReturn c} {out : MultiProcess.Writeback c a ret}
    {iid : InputId}
    (hl : σ.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hti : MultiProcess.Call.targetInput c = some iid)
    {m : Nat} {o : U64} (hm : (m6CallDraws σ j)[m]? = some (iid, o)) :
    FreshDraw (((m6CallDraws σ j).take m).reverse ++ m6DrawsBefore σ k) iid o := by
  have hk := m6LeavePos_lt_len σ hj hjk hl
  have hcd := m6CallDraws_eq σ hj hl hti
  have hmlen : m < (m6CallDraws σ j).length := by
    by_contra hnot
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hm
    cases hm
  have hsplit_cd : m6CallDraws σ j = (m6CallDraws σ j).take m ++ (iid, o) :: (m6CallDraws σ j).drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop m (m6CallDraws σ j)]
    rw [List.drop_eq_getElem_cons hmlen]
    have hget : (m6CallDraws σ j)[m] = (iid, o) := by
      rw [List.getElem?_eq_getElem hmlen] at hm; exact Option.some.inj hm
    rw [hget]
  rw [hcd] at hsplit_cd
  obtain ⟨xs₁, lab, xs₂, hspan, has, hlab, -⟩ :=
    filterMap_split (callDrawOf owner iid) _ _ _ _ hsplit_cd
  have hlen_as : xs₁.length < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length := by
    rw [hspan]; simp
  have hlab_at : ((σ.log.take j).drop (m6EnterPos σ j + 1))[xs₁.length] = lab := by
    simp [hspan]
  rw [← hlab_at] at hlab
  obtain ⟨rec, o', hed, hdj, hd_ret, hlane, ho', hpair⟩ := m6CallDraw_at σ hj hlen_as hlab
  obtain ⟨-, rfl⟩ := Prod.mk.inj hpair
  set d := m6EnterPos σ j + 1 + xs₁.length
  obtain ⟨hpar, iid', hacc'⟩ := m6DrawsByCaller σ hj hl hed hdj hd_ret hlane
  have hiid_eq : iid' = iid := by
    have := m6TargetInput_of_receiverAccess_exclusive hacc'
    rw [hti] at this
    exact (Option.some.inj this).symm
  subst hiid_eq
  refine ⟨?_, ?_, ?_⟩
  · simpa [UScalar.val] using (m6ToDrawTrace σ).returned_owner_pos hd_ret ho'
  · intro p hp
    simp only [List.mem_append, List.mem_reverse] at hp
    rcases hp with hpre | hbef
    · rw [hcd, ← has] at hpre
      obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hpre
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
      have hi'_span : i' < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length := by
        rw [hspan]; simp; omega
      have hlab'_at : ((σ.log.take j).drop (m6EnterPos σ j + 1))[i'] = xs₁[i'] := by
        simp [hspan, hi']
      rw [← hlab'_at] at hcd'
      obtain ⟨rec', o'', -, -, hd'_ret, -, ho'', rfl⟩ := m6CallDraw_at σ hj hi'_span hcd'
      have hne := (m6ToDrawTrace σ).returned_owners_ne (show m6EnterPos σ j + 1 + i' ≠ d by omega) hd'_ret hd_ret ho'' ho'
      intro heq
      apply hne
      cases o''; cases o'; cases heq; rfl
    · obtain ⟨k', hk', hp'⟩ := (m6Mem_drawsBefore σ).mp hbef
      have hk'_tr : k' < ((List.range σ.log.length).filter fun idx => isLeaveM6 σ.log[idx]?).length := by omega
      set j' := m6LeavePos σ k'
      obtain ⟨hj', owner', c', a', ret', out', hl'⟩ := m6LeavePos_isLeave σ hk'_tr
      have hjj : j' < j := hjk ▸ m6LeavePos_lt_of_lt σ hk' hk
      cases hti' : MultiProcess.Call.targetInput c' with
      | none =>
        unfold m6CallDraws at hp'
        rw [List.getElem?_eq_getElem hj', hl'] at hp'
        simp [hti'] at hp'
      | some iid₁ =>
        rw [m6CallDraws_eq σ hj' hl' hti'] at hp'
        obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hp'
        obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
        obtain ⟨rec', o'', he'd', hd'j', hd'_ret, hlane', ho'', rfl⟩ := m6CallDraw_at σ hj' hi' hcd'
        have hdne : m6EnterPos σ j' + 1 + i' ≠ d := by
          intro hsame
          have hre : rec' = rec := by
            rw [hsame] at hd'_ret
            exact DrawEvent.returned.inj (Option.some.inj (Option.some.inj (hd'_ret.symm.trans hd_ret)))
          have hlane_eq : owner'.lane = owner.lane := by
            rw [← hlane', hre, hlane]
          have hdisj := m6SameLane_disjoint σ hjj hj hl' hl hlane_eq
          dsimp only [j', d] at hd'j' hdisj hsame
          omega
        have hne := (m6ToDrawTrace σ).returned_owners_ne hdne hd'_ret hd_ret ho'' ho'
        intro heq
        apply hne
        cases o''; cases o'; cases heq; rfl
  · intro p hp hp1
    simp only [List.mem_append, List.mem_reverse] at hp
    rcases hp with hpre | hbef
    · rw [hcd, ← has] at hpre
      obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hpre
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
      have hi'_span : i' < ((σ.log.take j).drop (m6EnterPos σ j + 1)).length := by
        rw [hspan]; simp; omega
      have hlab'_at : ((σ.log.take j).drop (m6EnterPos σ j + 1))[i'] = xs₁[i'] := by
        simp [hspan, hi']
      rw [← hlab'_at] at hcd'
      obtain ⟨rec', o'', he'd', hd'j', hd'_ret, hlane', ho'', rfl⟩ := m6CallDraw_at σ hj hi'_span hcd'
      obtain ⟨hpar', -⟩ := m6DrawsByCaller σ hj hl he'd' hd'j' hd'_ret hlane'
      obtain ⟨L₁, L₂, hL12, hL₁, hL₂⟩ :=
        (m6ToDrawTrace σ).ownerDraws_ordered (m6History σ) (show m6EnterPos σ j + 1 + i' < d by omega) (show d < σ.log.length by omega) hd'_ret hd_ret
          (hlane'.trans hlane.symm) (hpar'.trans hpar.symm)
      exact ((m6ToDrawTrace σ).drawReplay).linearize_owner_lt hL12 hL₁ hL₂ ho'' ho'
    · obtain ⟨k', hk', hp'⟩ := (m6Mem_drawsBefore σ).mp hbef
      have hk'_tr : k' < ((List.range σ.log.length).filter fun idx => isLeaveM6 σ.log[idx]?).length := by omega
      set j' := m6LeavePos σ k'
      obtain ⟨hj', owner', c', a', ret', out', hl'⟩ := m6LeavePos_isLeave σ hk'_tr
      have hjj : j' < j := hjk ▸ m6LeavePos_lt_of_lt σ hk' hk
      cases hti' : MultiProcess.Call.targetInput c' with
      | none =>
        unfold m6CallDraws at hp'
        rw [List.getElem?_eq_getElem hj', hl'] at hp'
        simp [hti'] at hp'
      | some iid₁ =>
        rw [m6CallDraws_eq σ hj' hl' hti'] at hp'
        obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hp'
        obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
        obtain ⟨rec', o'', he'd', hd'j', hd'_ret, hlane', ho'', rfl⟩ := m6CallDraw_at σ hj' hi' hcd'
        simp only at hp1
        subst hp1
        obtain ⟨-, iid₂, hacc₁⟩ := m6DrawsByCaller σ hj' hl' he'd' hd'j' hd'_ret hlane'
        have hiid2 : iid₂ = iid₁ := by
          have := m6TargetInput_of_receiverAccess_exclusive hacc₁
          rw [hti'] at this
          exact (Option.some.inj this).symm
        subst hiid2
        have he_lt := m6Exclusive_enter_lt σ hjj hj hl' hl hacc₁ hacc'
        obtain ⟨-, hen, -⟩ := m6EnterPos_matches σ hj hl
        obtain ⟨he'j', -, -⟩ := m6EnterPos_matches σ hj' hl'
        obtain ⟨L₂, -, hL₂⟩ := ((m6ToDrawTrace σ).drawReplay).returned_has_linearization hd_ret
        have hsplit' := m6Log_split_call σ hj' hl'
        have hlen_prior : (σ.log.take (m6EnterPos σ j')).length = m6EnterPos σ j' := by simp; omega
        have hlen_inner : ((σ.log.take j').drop (m6EnterPos σ j' + 1)).length = j' - (m6EnterPos σ j' + 1) := by
          simp; omega
        exact m6SameInput_owner_lt σ hsplit' hacc₁ hen hacc'
          (by rw [hlen_prior]; omega) hd'_ret (by rw [hlen_prior, hlen_inner]; omega) hL₂ hpar ho'' ho'

private theorem m6SiteEntry_readsWithin {P : Generated.Site → Prop}
    (h : ∀ k a, (siteEntryCode (A := sessionABI) k a).body.ReadsWithin P)
    (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := MultiProcess.abi) k a).body.ReadsWithin P := by
  have hk0 := h k a
  cases k with
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    rcases a with ⟨_, _, _⟩; exact hk0
  | onceLockGetOrInit _ _ =>
    rcases a with ⟨_, _⟩; exact hk0
  | _ => exact hk0

private theorem m6Entry_noHandleOrResultClone (c : MultiProcess.Call) (a : MultiProcess.Args c) :
    (MultiProcess.entryCode c a).body.ReadsWithin
      (fun (s : Generated.Site) =>
        s ≠ .mutexLock .handle ∧ s ≠ .mutexUnlock .handle ∧ s ≠ .senderClone .result) := by
  cases c with
  | session sc => exact sessionEntry_noHandleOrResultClone sc a.down
  | cloneCheckers _ =>
    dsimp only [MultiProcess.entryCode]
    exact Body.ReadsWithin.lift _
  | bindCheckers _ _ =>
    dsimp only [MultiProcess.entryCode]
    exact Body.ReadsWithin.lift _
  | _ => reads_within

private theorem m6Entry_noSendResult (c : MultiProcess.Call) (a : MultiProcess.Args c) :
    (MultiProcess.entryCode c a).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) := by
  cases c with
  | session sc => exact sessionEntry_noSendResult sc a.down
  | cloneCheckers _ =>
    dsimp only [MultiProcess.entryCode]
    exact Body.ReadsWithin.lift _
  | bindCheckers _ _ =>
    dsimp only [MultiProcess.entryCode]
    exact Body.ReadsWithin.lift _
  | _ => reads_within

private theorem m6ReturnSite_readsWithin (σ : MultiProcess.ConcurrentRuntime) {P : Generated.Site → Prop}
    (habi : ∀ c a, (MultiProcess.entryCode c a).body.ReadsWithin P)
    (hthr : ∀ start, (threadEntryCode (A := MultiProcess.abi) start).body.ReadsWithin P)
    (hsite : ∀ k a, (siteEntryCode (A := MultiProcess.abi) k a).body.ReadsWithin P)
    (hstaged : ∀ path, (stagedDropEntryCode (A := MultiProcess.abi) path).body.ReadsWithin P)
    {j : Nat} (hj : j < σ.log.length) {owner : Activation σ.p} {rep : ReplyAt Generated.signature}
    (hl : σ.log[j] = ⟨owner, .returnSite rep⟩) : P rep.site := by
  obtain ⟨_, e, _, _, _, _, _, _, hpref⟩ := m6ReturnSite_prefix σ hj hl
  have hmem : .leave rep ∈ e.events owner (σ.log.take j) ++ [.leave rep] :=
    List.mem_append_right _ List.mem_cons_self
  cases e with
  | abi c a => exact readsWithin_of_eq_entry (σ.pinned.abi c a) hpref (habi c a) hmem
  | thread start => exact readsWithin_of_eq_entry (σ.pinned.thread start) hpref (hthr start) hmem
  | site k a => exact readsWithin_of_eq_entry (σ.pinned.site k a) hpref (hsite k a) hmem
  | stagedDrop path => exact readsWithin_of_eq_entry (σ.pinned.stagedDrop path) hpref (hstaged path) hmem

@[reducible] private noncomputable def m6ToPoolCellTrace (σ : MultiProcess.ConcurrentRuntime) : PoolCellTrace MultiProcess.abi where
  p := σ.p
  atom := σ.atom
  log := σ.log
  cells j := (m6States σ j).cells
  step j hj := by
    have h := refStep_of_cellStep (m6States_step σ hj).cells
    rwa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h
  startHeap := by rw [m6States_zero]; exact σ.start.heap
  startMutexes := by rw [m6States_zero]; exact σ.start.stdMutexes
  noHandleMutexLock := fun {_} hj {_ _} hl => by
    have h := m6ReturnSite_readsWithin σ m6Entry_noHandleOrResultClone
      (fun start => threadEntry_noHandleOrResultClone start)
      (m6SiteEntry_readsWithin siteEntry_noHandleOrResultClone)
      (fun path => stagedDropEntry_noHandleOrResultClone path) hj hl
    exact ⟨h.1, h.2.1⟩
  noResultSenderClone := fun {_} hj {_ _} hl =>
    (m6ReturnSite_readsWithin σ m6Entry_noHandleOrResultClone
      (fun start => threadEntry_noHandleOrResultClone start)
      (m6SiteEntry_readsWithin siteEntry_noHandleOrResultClone)
      (fun path => stagedDropEntry_noHandleOrResultClone path) hj hl).2.2

private theorem m6SendTaskReplyOK (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j ≤ σ.log.length)
    (owner : Activation σ.p) : SendTaskReplyOK (cursorFor owner (σ.log.take j)) := by
  intro th task back tk hmem
  obtain ⟨l, hl_mem, hdr⟩ := List.mem_filterMap.mp hmem
  obtain ⟨i, hi_take, rfl⟩ := List.getElem_of_mem hl_mem
  have hi_lt : i < σ.log.length := by simp only [List.length_take] at hi_take; omega
  rw [List.getElem_take] at hdr
  have hstep := (m6States_step σ hi_lt).cells
  generalize hli : σ.log[i] = lab at hdr hstep
  obtain ⟨act, obs⟩ := lab
  cases obs <;> simp only [directReply, reduceCtorEq] at hdr
  case returnSite rep =>
    split at hdr
    · cases Option.some.inj hdr
      obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
      obtain ⟨tls, -, sent, h', hsend, hmatch, -⟩ := heff
      rcases sent with returned | _
      · cases hmatch
        unfold WorkerHeap.send at hsend
        obtain ⟨ch, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨c, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨⟨rep, c'⟩, hcs, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨upd, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨hrep, -⟩ := Prod.mk.inj (Option.some.inj hsend)
        subst hrep
        unfold Channel.send at hcs
        split at hcs
        · simp [Option.bind_eq_some_iff] at hcs
        · simp [Option.bind_eq_some_iff] at hcs
          exact (Except.error.inj (Prod.mk.inj hcs.2).1).symm
      · cases hmatch
    · cases hdr

private theorem m6Abi_entry_at_enter (σ : MultiProcess.ConcurrentRuntime) :
    ∀ (i : Nat) (hi : i ≤ σ.log.length),
      ∀ {owner : Activation σ.p} {anc : Option (Activation σ.p)} {c : MultiProcess.Call} {a : MultiProcess.Args c}
        {f : CursorState (σ.code (.abi c a)).body.Frame} {u : Bool} {drops : List DropItem},
        ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ (m6States σ i).activations.stack owner.lane →
        ∃ (e : Nat) (he : e < i), σ.log[e]'(Nat.lt_of_lt_of_le he hi) = ⟨owner, .enterABI c a⟩ := by
  intro i
  induction i with
  | zero =>
    intro _ owner anc c a f u drops hmem
    rw [m6States_zero, σ.start.act] at hmem
    cases hmem
  | succ i ih =>
    intro hi owner anc c a f u drops hmem
    have hstep := (m6States_step σ (j := i) (by omega)).stack
    by_cases hlane : owner.lane = σ.log[i].activation.lane
    · have hmem' : ⟨owner, anc, .abi c a, f, u, drops⟩ ∈
          (m6States σ (i + 1)).activations.stack σ.log[i].activation.lane :=
        hlane ▸ hmem
      rcases bracketStep_abi_mem hstep.current hmem' with ⟨hact, hbr⟩ | ⟨anc', f', u', drops', hprev⟩
      · refine ⟨i, Nat.lt_succ_self i, ?_⟩
        generalize hli : σ.log[i] = lab at hact hbr
        obtain ⟨act', obs'⟩ := lab
        cases obs' <;> simp only [Label.bracket, Option.some.injEq, reduceCtorEq] at hbr
        case enterABI c' a' =>
          cases hbr
          subst hact
          rfl
      · obtain ⟨e, he, hle⟩ := ih (by omega) (hlane.symm ▸ hprev)
        exact ⟨e, Nat.lt_succ_of_lt he, hle⟩
    · rw [hstep.otherLanes owner.lane hlane] at hmem
      obtain ⟨e, he, hle⟩ := ih (by omega) hmem
      exact ⟨e, Nat.lt_succ_of_lt he, hle⟩

private theorem m6EnterABI_nextTicket (σ : MultiProcess.ConcurrentRuntime) {e : Nat} (he : e < σ.log.length)
    {owner : Activation σ.p} {c : MultiProcess.Call} {a : MultiProcess.Args c}
    (hl : σ.log[e] = ⟨owner, .enterABI c a⟩) :
    owner.ticket.serial = (m6States σ e).activations.nextTicket ∧
    (m6States σ (e + 1)).activations.nextTicket = (m6States σ e).activations.nextTicket + 1 := by
  have hstep := (m6States_step σ he).stack
  rw [hl] at hstep
  have hcur := hstep.current
  change BracketStep σ.code owner _ _ (some (.enter c a)) _ _ at hcur
  generalize (m6States σ e).activations.stack owner.lane = st at hcur
  generalize (m6States σ (e + 1)).activations.stack owner.lane = af at hcur
  generalize hnx : (m6States σ (e + 1)).activations.nextTicket = next at hcur
  generalize hop : (some (.enter c a) : Option (Bracket MultiProcess.abi σ.p)) = op at hcur
  cases hcur with
  | enter hfr => cases hop; exact ⟨hfr, rfl⟩
  | _ => cases hop

private theorem m6Abi_entry_unique (σ : MultiProcess.ConcurrentRuntime) {i₁ i₂ : Nat}
    (hi₁ : i₁ ≤ σ.log.length) (hi₂ : i₂ ≤ σ.log.length)
    {owner : Activation σ.p} {anc₁ anc₂ : Option (Activation σ.p)} {c₁ c₂ : MultiProcess.Call}
    {a₁ : MultiProcess.Args c₁} {a₂ : MultiProcess.Args c₂}
    {f₁ : CursorState (σ.code (.abi c₁ a₁)).body.Frame} {f₂ : CursorState (σ.code (.abi c₂ a₂)).body.Frame}
    {u₁ u₂ : Bool} {d₁ d₂ : List DropItem}
    (hm₁ : ⟨owner, anc₁, .abi c₁ a₁, f₁, u₁, d₁⟩ ∈ (m6States σ i₁).activations.stack owner.lane)
    (hm₂ : ⟨owner, anc₂, .abi c₂ a₂, f₂, u₂, d₂⟩ ∈ (m6States σ i₂).activations.stack owner.lane) :
    c₁ = c₂ ∧ HEq a₁ a₂ := by
  obtain ⟨e₁, he₁, hle₁⟩ := m6Abi_entry_at_enter σ i₁ hi₁ hm₁
  obtain ⟨e₂, he₂, hle₂⟩ := m6Abi_entry_at_enter σ i₂ hi₂ hm₂
  obtain ⟨hfr₁, hnx₁⟩ := m6EnterABI_nextTicket σ (by omega) hle₁
  obtain ⟨hfr₂, hnx₂⟩ := m6EnterABI_nextTicket σ (by omega) hle₂
  have heq : e₁ = e₂ := by
    rcases Nat.lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · have := (m6ToDrawTrace σ).nextTicket_mono (show e₁ + 1 ≤ e₂ by omega) (show e₂ ≤ σ.log.length by omega); dsimp only [m6ToDrawTrace] at this; omega
    · rfl
    · have := (m6ToDrawTrace σ).nextTicket_mono (show e₂ + 1 ≤ e₁ by omega) (show e₁ ≤ σ.log.length by omega); dsimp only [m6ToDrawTrace] at this; omega
  subst heq
  rw [hle₁] at hle₂
  cases hle₂
  exact ⟨rfl, .rfl⟩

private theorem m6ReturnSite_shows_read (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {rep : ReplyAt Generated.signature}
    (hl : σ.log[j] = ⟨owner, .returnSite rep⟩) :
    ∃ (ancestor : Option (Activation σ.p)) (e : Entry MultiProcess.abi) (evs0 : List BindEvent)
      (f : (σ.code e).body.Frame) (res : Generated.Reply rep.site → (σ.code e).body.Frame)
      (u : Bool) (drops : List DropItem),
      e.resourceLeaf = false ∧
      ⟨owner, ancestor, e, .waiting f rep.ticket, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane ∧
      evs0.filterMap BindEvent.reply = cursorFor owner (σ.log.take j) ∧
      BodyPrefix (σ.code e).body (.running (σ.code e).body.entry) evs0 (.running f) ∧
      (σ.code e).body.next f = .read rep.site rep.arg res := by
  have hstep := (m6States_step σ hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  have hhist := (m6History σ j (Nat.le_of_lt hj)).frames owner.lane
  have htail := m6Stack_tail_not_resourceLeaf σ j (Nat.le_of_lt hj) owner.lane
  obtain ⟨k, a, v, t⟩ := rep
  change BracketStep σ.code owner _ _ (some (.returnSite ⟨k, a, v, t⟩)) _ _ at hcur
  generalize hst : (m6States σ j).activations.stack owner.lane = stack at hcur hhist htail
  generalize (m6States σ (j + 1)).activations.nextTicket = next at hcur
  generalize (m6States σ (j + 1)).activations.stack owner.lane = after at hcur
  have unpack : ∀ {ancestor e f g u drops} (hleaf : e.resourceLeaf = false)
      (hmem : ⟨owner, ancestor, e, .waiting f t, u, drops⟩ ∈ stack)
      (hsusp : SuspendedAt (Saved.mk (code := σ.code) owner ancestor e (.waiting f t) u drops) (σ.log.take j))
      (resume : BodyPrefix (σ.code e).body (.waiting f t) ([.leave ⟨k, a, v, t⟩]) g),
      ∃ evs0 res,
        evs0.filterMap BindEvent.reply = cursorFor owner (σ.log.take j) ∧
        BodyPrefix (σ.code e).body (.running (σ.code e).body.entry) evs0 (.running f) ∧
        (σ.code e).body.next f = .read k a res := by
    intro ancestor e f g u drops hleaf hmem hsusp resume
    have hev_eq : e.events owner (σ.log.take j) = bindEvents owner (σ.log.take j) := by
      simp [Entry.events, hleaf]
    unfold SuspendedAt at hsusp
    rw [hev_eq] at hsusp
    rcases BodyPrefix.waiting_split hsusp f t rfl with ⟨hc, -⟩ | ⟨evs0, k', a', res', hevs, hpref, hread⟩
    · cases hc
    have hka : k' = k ∧ HEq a' a := by
      cases resume with
      | leave atBind _ =>
        rw [hread] at atBind
        cases atBind
        exact ⟨rfl, .rfl⟩
    obtain ⟨rfl, ha'⟩ := hka
    cases eq_of_heq ha'
    have hrep : evs0.filterMap BindEvent.reply = cursorFor owner (σ.log.take j) := by
      have := congrArg (List.filterMap BindEvent.reply) hevs
      rw [bindEvents_replies, List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at this
      simpa [BindEvent.reply] using this.symm
    exact ⟨evs0, res', hrep, hpref, hread⟩
  cases hcur with
  | returnSite _ _ _ resume _ =>
    cases hhist with | cons _ _ _ parents => cases parents with | cons _ _ hsusp _ =>
    obtain ⟨evs0, res, hrep, hpref, hread⟩ := unpack (htail _ _ rfl _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) hsusp resume
    exact ⟨_, _, evs0, _, res, _, _, htail _ _ rfl _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      hrep, hpref, hread⟩
  | returnCatchErr _ resume =>
    cases hhist with | cons _ _ _ parents => cases parents with | cons _ _ hsusp _ =>
    obtain ⟨evs0, res, hrep, hpref, hread⟩ := unpack (htail _ _ rfl _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) hsusp resume
    exact ⟨_, _, evs0, _, res, _, _, htail _ _ rfl _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      hrep, hpref, hread⟩
  | returnOnceLockGetOrInit _ resume =>
    cases hhist with | cons _ _ _ parents => cases parents with | cons _ _ hsusp _ =>
    obtain ⟨evs0, res, hrep, hpref, hread⟩ := unpack (htail _ _ rfl _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) hsusp resume
    exact ⟨_, _, evs0, _, res, _, _, htail _ _ rfl _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      hrep, hpref, hread⟩

private theorem m6Abi_sendTask_origin (σ : MultiProcess.ConcurrentRuntime)
    {p_tsend : Nat} (hp : p_tsend < σ.log.length)
    {act : Activation σ.p} {th : std.sync.mpsc.Sender parse.checkers.Task}
    {work' : parse.Work} {tx : std.sync.mpsc.Sender WorkerValue} {tk_s : Nat}
    (hl : σ.log[p_tsend] = ⟨act, .returnSite ⟨.send .task, (th, .Check work' tx), .Ok (), tk_s⟩⟩) :
    ∃ (c1 : MultiProcess.Call) (a1 : MultiProcess.Args c1) (anc1 : Option (Activation σ.p))
      (f1 : CursorState (σ.code (.abi c1 a1)).body.Frame)
      (p_ch' : Nat) (_ : p_ch' < p_tsend)
      (rx' : std.sync.mpsc.Receiver WorkerValue) (t_ch' : Nat)
      (c' : parse.checkers.Checkers) (res' : PureSite.Reply .checkersRun → (m6CoarseBody c1 a1).Frame),
      ∃ u1 drops1, ⟨act, anc1, .abi c1 a1, f1, u1, drops1⟩ ∈ (m6States σ p_tsend).activations.stack act.lane ∧
      σ.log[p_ch']'(by omega) = ⟨act, .returnSite ⟨.channelNew .result, (), (tx, rx'), t_ch'⟩⟩ ∧
      StepsTo ((m6CoarseBody c1 a1).expand Twin.fineOp).step
        (.caller (m6CoarseBody c1 a1).entry)
        (cursorFor act (σ.log.take p_ch'))
        (.inOp .checkersRun (c', work') res' (Twin.fineOp .checkersRun (c', work')).entry) List.nil := by
  obtain ⟨anc, e, evs0, f, res, u, drops, _, hmem, hrep, hpref, hread⟩ := m6ReturnSite_shows_read σ hp hl
  cases e with
  | thread start =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.thread start) hpref hread
    have hst := BodyPrefix.to_stepsTo hpref' List.nil
    exact absurd rfl ((hst.readsWithin (threadEntry_noPoolCreateOrSendTask start) hread').2.2)
  | site k a =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.site k a) hpref hread
    have hst := BodyPrefix.to_stepsTo hpref' List.nil
    have hno := m6SiteEntry_readsWithin siteEntry_noPoolCreateOrSendTask k a
    exact absurd rfl ((hst.readsWithin hno hread').2.2)
  | stagedDrop path =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.stagedDrop path) hpref hread
    have hst := BodyPrefix.to_stepsTo hpref' List.nil
    exact absurd rfl ((hst.readsWithin (stagedDropEntry_noPoolCreateOrSendTask path) hread').2.2)
  | abi c1 a1 =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.abi c1 a1) hpref hread
    have hshows : (MultiProcess.entryCode c1 a1).body.Shows evs0 (.read (.send .task) (th, .Check work' tx)) :=
      ⟨f', hpref', .inl ⟨0, f', .refl f', by simp [hread', Next.shown]⟩⟩
    obtain ⟨f_exp, hpref_exp, hobs⟩ := (m6Entry_sameHistories c1 a1 evs0 _).1 hshows
    rcases hobs with ⟨n, g_exp, hred, hshown⟩ | ⟨hc, _⟩
    · have hst_exp : StepsTo ((m6CoarseBody c1 a1).expand Twin.fineOp).step
          (.caller (m6CoarseBody c1 a1).entry) (cursorFor act (σ.log.take p_tsend)) g_exp List.nil := by
        have h1 := BodyPrefix.to_stepsTo (hpref_exp.append hred.toPrefix) List.nil
        dsimp only [CursorState.frame] at h1
        change StepsTo ((m6CoarseBody c1 a1).expand Twin.fineOp).step
          (.caller (m6CoarseBody c1 a1).entry) _ g_exp List.nil at h1
        simpa [hrep] using h1
      have hread_exp : ∃ res_e, ((m6CoarseBody c1 a1).expand Twin.fineOp).next g_exp =
          .read (.send .task) (th, .Check work' tx) res_e := by
        change (((m6CoarseBody c1 a1).expand Twin.fineOp).next g_exp).shown = _ at hshown
        cases hgn : ((m6CoarseBody c1 a1).expand Twin.fineOp).next g_exp with
        | read k' a' r' =>
          rw [hgn] at hshown
          dsimp only [Next.shown] at hshown
          cases hshown
          exact ⟨r', rfl⟩
        | _ => rw [hgn] at hshown; simp [Next.shown] at hshown
      obtain ⟨res_e, hread_exp⟩ := hread_exp
      cases g_exp with
      | caller f_c =>
        simp only [Body.expand] at hread_exp
        cases hcn : (m6CoarseBody c1 a1).next f_c <;> simp [hcn] at hread_exp
      | inOp key arg res_k g_op =>
        obtain ⟨q_op, hpre_op, hop⟩ := StepsTo.of_expand_inOp hst_exp
        have hread_op : ∃ res_o, (Twin.fineOp key arg).next g_op = .read (.send .task) (th, .Check work' tx) res_o := by
          simp only [Body.expand] at hread_exp
          cases hgn : (Twin.fineOp key arg).next g_op with
          | read k' a' r' =>
            rw [hgn] at hread_exp
            cases hread_exp
            exact ⟨r', rfl⟩
          | _ => rw [hgn] at hread_exp; simp at hread_exp
        obtain ⟨res_o, hread_op⟩ := hread_op
        have hkey : key = .checkersRun := by
          by_contra hne
          exact absurd rfl (hop.readsWithin (fineOp_noSendTask key arg hne) hread_op)
        subst hkey
        obtain ⟨c', work''⟩ := arg
        have hq_suf : q_op <:+ cursorFor act (σ.log.take p_tsend) := hpre_op.suffix
        have hok_op : SendTaskReplyOK q_op := (m6SendTaskReplyOK σ (Nat.le_of_lt hp) act).of_suffix hq_suf
        obtain ⟨tx', rx', t_ch', q1, hq_eq, htask_eq⟩ := checkersRun_stepsTo_sendTask hok_op hop hread_op
        cases htask_eq
        obtain ⟨pre_ch, hcur_eq, hpre_steps⟩ := hpre_op.truncate
        rw [hq_eq] at hcur_eq
        have hcur_eq' : cursorFor act (σ.log.take p_tsend) =
            cursorFor act (σ.log.take 0) ++ (pre_ch ++ (⟨.channelNew .result, (), (tx, rx'), t_ch'⟩ :: q1)) := by
          simpa [cursorFor] using hcur_eq
        obtain ⟨p_mid, -, hp_mid_le, hcur_mid, hrem_mid⟩ :=
          cursorFor_advance act σ.log pre_ch (Nat.zero_le _) (Nat.le_of_lt hp) hcur_eq'
        obtain ⟨p_ch', -, hp_ch_lt, hlog_ch', hcur_ch', -⟩ :=
          cursorFor_split_head act σ.log hp_mid_le (Nat.le_of_lt hp) hrem_mid
        have hpre_eq : cursorFor act (σ.log.take p_ch') = pre_ch := by
          simpa [cursorFor] using hcur_ch'.trans hcur_mid
        refine ⟨c1, a1, anc, _, p_ch', hp_ch_lt, rx', t_ch', c', res_k, u, drops, hmem, hlog_ch', ?_⟩
        rw [hpre_eq]
        exact hpre_steps
    · cases hc

private theorem m6WorkRunCoarseSite_cases {s : PureSite} (h : workRunCoarseSite s = true) :
    keepsReplyState s = true ∨ (∃ k, s = .catchWorker k) ∨ (∃ k, s = .pagesGet k) := by
  cases s with
  | pagesGet k => exact .inr (.inr ⟨k, rfl⟩)
  | catchWorker k => exact .inr (.inl ⟨k, rfl⟩)
  | _ => exact .inl (by simp [workRunCoarseSite, keepsReplyState] at h ⊢)

private theorem m6WaitOk_workRun (σ : MultiProcess.ConcurrentRuntime)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ σ.log.length)
    {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0}
    (habi_owner : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {h : WorkHandle} {work : parse.Work}
    (lh : M6LiveHandle σ owner c0 a0 h work) (hlh_lt : lh.mutexPos < p_cur)
    {q mid : Cursor Generated.signature} {res : WorkerValue}
    (hrun : (Twin.fineOp .handleWait h).eval (Twin.fineOp .handleWait h).entry q = .ok (.Ok res, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q) :
    ∃ (cs_work : Cursor pureSignature) (reusable : Bool),
      pureM6Program.closures.workRun work cs_work = .ok ((res, reusable), []) ∧
      ∀ (ownerInput : Option InputId) (d : Draws),
        SimpleReplies pureM6Program.closures ownerInput ⟨d, List.nil, none, none⟩ cs_work ⟨d, List.nil, none, none⟩ := by
  obtain ⟨mxR, rx', t₁, t₂, rfl, hmxR⟩ := handleWait_fine hrun
  obtain ⟨p_mi, hmi_ge, hmi_lt, hlog_mi, -, hrem_mi⟩ := cursorFor_split_head owner σ.log hpj hj hcur
  obtain ⟨p_rv, hrv_ge, hrv_lt, hlog_rv, -, -⟩ := cursorFor_split_head owner σ.log (by omega) hj hrem_mi
  have hrx_eq : rx' = lh.resultRx := by
    have hpmi_lt : p_mi < σ.log.length := Nat.lt_of_lt_of_le hmi_lt hj
    have hmi_res := (m6ToPoolCellTrace σ).handleMutex_intoInner (show lh.mutexPos < p_mi by omega) hpmi_lt
      lh.log_mutexNew hlog_mi
    rcases hmxR with h1 | h1 <;> rcases hmi_res with h2 | h2 <;> rw [h1] at h2 <;> cases h2 <;> rfl
  subst hrx_eq
  have hch_lt_mx := lh.channelPos_lt_mutexPos
  have hprv_lt : p_rv < σ.log.length := Nat.lt_of_lt_of_le hrv_lt hj
  obtain ⟨p_send, hch_lt_send, hsend_lt_rv, thr, tk_s, hlog_send⟩ :=
    (m6ToPoolCellTrace σ).resultChannel_origin (show lh.channelPos < p_rv by omega) hprv_lt
      lh.log_channelNew hlog_rv
  have hp_send_lt : p_send < σ.log.length := by omega
  obtain ⟨_, e_thr, evs_thr, f_thr, res_thr, _, _, _, _, hrep_thr, hpref_thr, hread_thr⟩ :=
    m6ReturnSite_shows_read σ hp_send_lt hlog_send
  cases e_thr with
  | abi c_t a_t =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.abi c_t a_t) hpref_thr hread_thr
    exact absurd rfl ((BodyPrefix.to_stepsTo hpref' List.nil).readsWithin (m6Entry_noSendResult c_t a_t) hread')
  | site k_t a_t =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.site k_t a_t) hpref_thr hread_thr
    have hno := m6SiteEntry_readsWithin siteEntry_noSendResult k_t a_t
    exact absurd rfl ((BodyPrefix.to_stepsTo hpref' List.nil).readsWithin hno hread')
  | stagedDrop path =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.stagedDrop path) hpref_thr hread_thr
    exact absurd rfl ((BodyPrefix.to_stepsTo hpref' List.nil).readsWithin (stagedDropEntry_noSendResult path) hread')
  | thread start =>
    obtain ⟨f', res_f, hpref', hread'⟩ := stepsTo_of_eq_entry (σ.pinned.thread start) hpref_thr hread_thr
    have hst_thr : StepsTo (threadEntryCode (A := sessionABI) start).body.step
        (threadEntryCode (A := sessionABI) start).body.entry (cursorFor thr (σ.log.take p_send)) f' List.nil := by
      have h1 := BodyPrefix.to_stepsTo hpref' List.nil
      dsimp only [CursorState.frame, threadEntryCode] at h1 ⊢
      simpa [hrep_thr] using h1
    obtain ⟨queue, work', t_rv, reusable, u_w, pre_work, v_w, htrecv_mem, hthr_split, hwork_eval⟩ :=
      serveLoop_stepsTo_sendResult hst_thr hread'
    obtain ⟨l_tr, hl_tr_mem, hdr_tr⟩ := List.mem_filterMap.mp htrecv_mem
    obtain ⟨p_trecv, hp_trecv_take, rfl⟩ := List.getElem_of_mem hl_tr_mem
    have hp_trecv_lt : p_trecv < p_send := by simp only [List.length_take] at hp_trecv_take; omega
    rw [List.getElem_take] at hdr_tr
    have hlog_trecv : σ.log[p_trecv]'(by omega) =
        ⟨thr, .returnSite ⟨.recv .task, queue, .Ok (.Check work' lh.resultTx), t_rv⟩⟩ := by
      generalize hlb : σ.log[p_trecv]'(by omega) = lab at hdr_tr
      obtain ⟨act', obs'⟩ := lab
      cases obs' <;> simp only [directReply, reduceCtorEq] at hdr_tr
      case returnSite rep' =>
        split at hdr_tr
        · rename_i hact; cases Option.some.inj hdr_tr; subst hact; rfl
        · cases hdr_tr
    have hp_trecv_len : p_trecv < σ.log.length := by omega
    obtain ⟨p_tsend, htsend_lt, act, th, tk_ts, hlog_tsend⟩ :=
      (m6ToPoolCellTrace σ).taskChannel_origin hp_trecv_len hlog_trecv
    have hp_tsend_len : p_tsend < σ.log.length := by omega
    obtain ⟨c1, a1, anc1, f1, p_ch', hp_ch'_lt, rx'', t_ch', c', res_cr, u1, drops1, hmem1, hlog_ch', hsteps'⟩ :=
      m6Abi_sendTask_origin σ hp_tsend_len hlog_tsend
    have hp_ch'_len : p_ch' < σ.log.length := by omega
    have hlh_ch_len : lh.channelPos < σ.log.length := Nat.lt_trans lh.channelPos_lt_mutexPos lh.mutexPos_lt_log
    have hp_ch_eq : p_ch' = lh.channelPos :=
      (m6ToPoolCellTrace σ).channelNew_tx_unique hp_ch'_len hlh_ch_len hlog_ch' lh.log_channelNew rfl
    subst hp_ch_eq
    have hact_eq : act = owner := by
      have := hlog_ch'.symm.trans lh.log_channelNew
      exact congrArg Label.activation this
    subst act
    obtain ⟨anc0, f0, u0, drops0, hmem0⟩ := habi_owner
    obtain ⟨rfl, ha1⟩ := m6Abi_entry_unique σ (by omega) hj hmem1 hmem0
    cases eq_of_heq ha1
    have hnext_run : ∀ (cx : parse.checkers.Checkers) (wx : parse.Work)
        (resx : PureSite.Reply .checkersRun → (m6CoarseBody c1 a1).Frame),
        ∃ k a rfn, ((m6CoarseBody c1 a1).expand Twin.fineOp).next
          (.inOp .checkersRun (cx, wx) resx (Twin.fineOp .checkersRun (cx, wx)).entry) = .read k a rfn := by
      intro cx wx resx
      exact ⟨.channelNew .result, (), _, rfl⟩
    obtain ⟨k1, arg1, rf1, hn1⟩ := hnext_run c' work' res_cr
    obtain ⟨k2, arg2, rf2, hn2⟩ := hnext_run lh.checkers work lh.cont
    have hfr_eq := stepsTo_read_unique (pre := cursorFor owner (σ.log.take lh.channelPos)) (suf₁ := List.nil) (suf₂ := List.nil)
      (by simpa using hsteps') hn1 (by simpa using lh.stepsTo_checkersRun) hn2
    have hwork_eq : work' = work := by
      cases hfr_eq
      rfl
    subst work'
    have hfin := (workRun_sameHistories work).finished_iff.1 (Body.finished_of_eval hwork_eval)
    have hev := Body.finished_eval hfin List.nil
    rw [List.append_nil, cursorEvents_replies] at hev
    obtain ⟨cs_work, hcs_work, hreal_work⟩ := Body.expand_split hev
    have hpref_u : u_w ++ pre_work <+: cursorFor thr (σ.log.take p_send) := by
      refine ⟨v_w, ?_⟩
      simpa [List.append_assoc] using hthr_split.symm
    obtain ⟨p_work, hp_work_le, hcur_work⟩ := cursorFor_prefix_take thr (σ.log.take p_send) (u_w ++ pre_work) hpref_u
    have hp_work_le_send : p_work ≤ p_send := by
      simp only [List.length_take] at hp_work_le; omega
    have htake_work : (σ.log.take p_send).take p_work = σ.log.take p_work := by
      rw [List.take_take, Nat.min_eq_left hp_work_le_send]
    rw [htake_work] at hcur_work
    have hcur_work' : cursorFor thr (σ.log.take p_work) = cursorFor thr (σ.log.take 0) ++ (u_w ++ pre_work) := by
      simpa [cursorFor] using hcur_work
    obtain ⟨p_start_w, -, hp_start_le, -, hcur_start_w⟩ :=
      cursorFor_advance thr σ.log u_w (Nat.zero_le _) (by omega) hcur_work'
    have hreal_sites : AllReplies (fun x : ReplyAt pureSignature => workRunCoarseSite x.site = true) cs_work := by
      obtain ⟨pre_cs, hpre_cs_eq, hpre_cs⟩ := (twinWorkRun_sites work).eval_consumed hcs_work
      rw [List.append_nil] at hpre_cs_eq
      subst hpre_cs_eq
      exact hpre_cs
    have hrow_work : AllReplies FineRowOK (cursorFor thr (σ.log.take p_work)) :=
      m6Cursor_fineRowOK σ (by omega) thr
    refine ⟨cs_work, reusable, hcs_work, fun ownerInput d => ?_⟩
    have hwalk : ∀ {q' rest' : Cursor Generated.signature} {cs' : Cursor pureSignature} {p_w : Nat},
        RealizedBy Twin.fineOp q' cs' rest' →
        p_w ≤ p_work →
        cursorFor thr (σ.log.take p_work) = cursorFor thr (σ.log.take p_w) ++ q' →
        AllReplies (fun x : ReplyAt pureSignature => workRunCoarseSite x.site = true) cs' →
        ∀ σ' : ReplyState, SimpleReplies pureM6Program.closures ownerInput σ' cs' σ' := by
      intro q' rest' cs' p_w hrl
      induction hrl generalizing p_w with
      | nil _ => intro _ _ _ σ'; exact .nil
      | @cons k' a' v' t' q0 mid0 rest0 cs0 run0 tail0 ih =>
        intro hp_w hcur_w hs0 σ'
        obtain ⟨pre_op, hq0_eq, hrun_pre⟩ := Body.eval_truncate _ run0
        obtain ⟨p_mid_w, hp_le1, hp_le2, -, hrem_w⟩ :=
          cursorFor_advance thr σ.log pre_op hp_w (by omega) (hq0_eq ▸ hcur_w)
        have hcur_mid_w : cursorFor thr (σ.log.take p_mid_w) = cursorFor thr (σ.log.take p_w) ++ pre_op := by
          have hEq : cursorFor thr (σ.log.take p_mid_w) ++ mid0 =
              (cursorFor thr (σ.log.take p_w) ++ pre_op) ++ mid0 := by
            rw [← hrem_w, hcur_w, hq0_eq, List.append_assoc]
          exact List.append_cancel_right hEq
        have hrok : ReplyOK pureM6Program.closures ownerInput σ' ⟨k', a', v', t'⟩ σ' := by
          rcases m6WorkRunCoarseSite_cases (hs0 _ List.mem_cons_self) with hst | ⟨ck, rfl⟩ | ⟨pk, rfl⟩
          · have hrow0 : AllReplies FineRowOK q0 := fun y hy =>
              hrow_work y (hcur_w ▸ List.mem_append_right _ hy)
            exact fineOp_replyOK_stateless pureM6Program.closures ownerInput hst run0 hrow0 σ' t'
          · exact m6_catchWorker_replyOK σ (by omega) run0 ⟨cursorFor thr (σ.log.take p_w), hcur_w.symm⟩ ownerInput σ'
          · exact m6_pagesGet_replyOK σ hcur_mid_w hrun_pre ownerInput σ'
        exact .cons hrok (ih hp_le2 hrem_w (fun y hy => hs0 y (List.mem_cons_of_mem _ hy)) σ')
    exact hwalk hreal_work hp_start_le hcur_start_w hreal_sites ⟨d, List.nil, none, none⟩

/-- M6 counterpart of `Run.handleWait_replyOK` (`Host/SessionPoolBody.lean`): both `waitOk` and
`waitLost` at a realized `.handleWait` step whose handle `(h, work)` carries an `M6LiveHandle`
registered strictly before `p_cur`. -/
theorem m6_handleWait_replyOK (σ : MultiProcess.ConcurrentRuntime) {p_cur j : Nat}
    (hpj : p_cur ≤ j) (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {h : WorkHandle} {work : parse.Work}
    (lh : M6LiveHandle σ owner c0 a0 h work) (hlh_lt : lh.mutexPos < p_cur)
    {q mid : Cursor Generated.signature} {ret : PureSite.Reply .handleWait}
    (hrun : (Twin.fineOp .handleWait h).eval (Twin.fineOp .handleWait h).entry q = .ok (ret, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    (own : Option InputId) {s : ReplyState} {hs' : List (WorkHandle × parse.Work)}
    (hperm : List.Perm s.handles ((h, work) :: hs')) (tk : Nat) :
    ReplyOK pureM6Program.closures own s ⟨.handleWait, h, ret, tk⟩ { s with handles := hs' } := by
  cases ret with
  | Err e =>
    cases e
    exact .waitLost hperm
  | Ok res =>
    obtain ⟨cs_work, reusable, hwr, hsr⟩ :=
      m6WaitOk_workRun σ hpj (Nat.le_of_lt hj) habi lh hlh_lt hrun hcur
    exact .waitOk (σw := ⟨s.draws, List.nil, none, none⟩) hperm (hsr own s.draws) hwr

/-! ### 8. Per-step non-draw dispatch and cursor walk -/

/-- One non-draw, non-file coarse reply along a non-`writeBootstrap` M6 entry satisfies `ReplyOK`,
advancing the log prefix `p_cur → p_next`, the pool-handle list `hs → hs'`, and the live-handle
provenance invariant. -/
private theorem m6NonDraw_step (σ : MultiProcess.ConcurrentRuntime) {p_cur j : Nat} (hpj : p_cur ≤ j)
    (hj : j < σ.log.length) {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {key : PureSite} (hne : key ≠ .nextCheckpoint) (hsite : m6NonFileSite key = true)
    {arg : PureSite.Arg key} {reply : PureSite.Reply key} {tk : Nat}
    {res : PureSite.Reply key → (m6CoarseBody c0 a0).Frame}
    {q mid : Cursor Generated.signature}
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur))
      (.inOp key arg res (Twin.fineOp key arg).entry) List.nil)
    (hrun : (Twin.fineOp key arg).eval (Twin.fineOp key arg).entry q = .ok (reply, mid))
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    {hs hs' : List (WorkHandle × parse.Work)}
    (hps : PoolStep hs ⟨key, arg, reply, tk⟩ hs')
    (hlives : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur)
    (own : Option InputId) :
    ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
      cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid ∧
      (∀ hw ∈ hs', ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_next) ∧
      ∀ base, ReplyOK pureM6Program.closures own ⟨base, hs, none, none⟩ ⟨key, arg, reply, tk⟩
        ⟨base, hs', none, none⟩ := by
  obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ hrun
  obtain ⟨p_adv, h1, h2, -, hrem_adv⟩ :=
    cursorFor_advance owner σ.log pre_op hpj (Nat.le_of_lt hj) (hq_eq ▸ hcur)
  have hcur_adv : cursorFor owner (σ.log.take p_adv) = cursorFor owner (σ.log.take p_cur) ++ pre_op := by
    have hEq : cursorFor owner (σ.log.take p_adv) ++ mid =
        (cursorFor owner (σ.log.take p_cur) ++ pre_op) ++ mid := by
      rw [← hrem_adv, hcur, hq_eq, List.append_assoc]
    exact List.append_cancel_right hEq
  have hpre_ok : AllReplies FineRowOK pre_op := by
    have hall := m6Cursor_fineRowOK σ (Nat.le_of_lt hj) owner
    rw [hcur, hq_eq] at hall
    intro r hr
    exact hall r (List.mem_append_right _ (List.mem_append_left _ hr))
  cases hks : keepsReplyState key with
  | true =>
    have hhs : hs' = hs := by
      cases hps with
      | runOk => cases hks
      | runErr => cases hks
      | wait _ => cases hks
      | other _ => rfl
    subst hs'
    refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
      fineOp_replyOK_stateless pureM6Program.closures own hks hrun_pre hpre_ok ⟨base, hs, none, none⟩ tk⟩
    intro hw hhw
    obtain ⟨lh, hlt⟩ := hlives hw hhw
    exact ⟨lh, by omega⟩
  | false =>
    cases key with
    | nextCheckpoint => exact absurd rfl hne
    | stagedCreate | bufWriteAll | bufStreamPosition | bufSeek | bufFlush
    | bufIntoInner | fileSyncAll | fsRename | fsRemoveFile =>
      simp [m6NonFileSite] at hsite
    | pagesGet rk =>
      have hhs : hs' = hs := by cases hps; rfl
      subst hs'
      refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
        m6_pagesGet_replyOK σ hcur_adv hrun_pre own ⟨base, hs, none, none⟩⟩
      intro hw hhw
      obtain ⟨lh, hlt⟩ := hlives hw hhw
      exact ⟨lh, by omega⟩
    | catchWorker ck =>
      have hhs : hs' = hs := by cases hps; rfl
      subst hs'
      refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
        m6_catchWorker_replyOK σ (by omega) hrun_pre ⟨_, hcur_adv.symm⟩ own ⟨base, hs, none, none⟩⟩
      intro hw hhw
      obtain ⟨lh, hlt⟩ := hlives hw hhw
      exact ⟨lh, by omega⟩
    | checkersRun =>
      obtain ⟨c_ch, work⟩ := arg
      have hcr := m6CheckersRun_replyOK σ hpj (Nat.le_of_lt hj) hexp hrun hcur own ⟨[], hs, none, none⟩ hlives tk
      cases reply with
      | Ok h =>
        obtain ⟨p_next, lh, hp1, hp2, hpmx_lt, hrem, hrok⟩ := hcr
        have hhs : hs' = (h, work) :: hs := by
          cases hps with
          | runOk => rfl
          | other hnp => simp [noPoolSite] at hnp
        subst hhs
        have hfresh : ∀ p ∈ hs, p.1 ≠ h := by
          cases hrok with
          | runOk hf => exact hf
        refine ⟨p_next, hp1, hp2, hrem, ?_, fun base => .runOk hfresh⟩
        intro hw hhw
        rcases List.mem_cons.mp hhw with rfl | htail
        · exact ⟨lh, hpmx_lt⟩
        · obtain ⟨lh', hlt'⟩ := hlives hw htail
          exact ⟨lh', by omega⟩
      | Err e =>
        obtain ⟨p_next, hp1, hp2, hrem, -⟩ := hcr
        have hhs : hs' = hs := by
          cases hps with
          | runErr => rfl
          | other hnp => simp [noPoolSite] at hnp
        subst hhs
        refine ⟨p_next, hp1, hp2, hrem, ?_, fun base => .runErr⟩
        intro hw hhw
        obtain ⟨lh', hlt'⟩ := hlives hw hhw
        exact ⟨lh', by omega⟩
    | handleWait =>
      cases hps with
      | other hnp => simp [noPoolSite] at hnp
      | wait hperm =>
        obtain ⟨lh, hlh_lt⟩ := hlives _ (hperm.symm.subset List.mem_cons_self)
        refine ⟨p_adv, h1, h2, hrem_adv, ?_, fun base =>
          m6_handleWait_replyOK σ hpj hj habi lh hlh_lt hrun hcur own hperm tk⟩
        intro hw hhw
        obtain ⟨lh', hlt'⟩ := hlives hw (hperm.symm.subset (List.mem_cons_of_mem _ hhw))
        exact ⟨lh', by omega⟩
    | _ => simp [keepsReplyState] at hks

/-- Cursor walk for non-`writeBootstrap` calls with no target input (hence no `.nextCheckpoint` reads). -/
private theorem m6SimpleReplies_of_noTarget (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {q : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs List.nil)
    (hsites : AllReplies (fun x => m6NonFileSite x.site = true) cs)
    (hnodraw : AllReplies (fun (x : ReplyAt pureSignature) => x.site ≠ .nextCheckpoint) cs)
    (base : Draws)
    {p_cur : Nat} (hpj : p_cur ≤ j)
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    {f f_end : (m6CoarseBody c0 a0).Frame}
    (hcoarse : StepsTo (m6CoarseBody c0 a0).step f cs f_end List.nil)
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur)) (.caller f) List.nil)
    {hs : List (WorkHandle × parse.Work)} (hpool : PoolSteps hs cs List.nil)
    (hlives : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) :
    SimpleReplies pureM6Program.closures none ⟨base, hs, none, none⟩ cs ⟨base, List.nil, none, none⟩ := by
  generalize hrest : (List.nil : Cursor Generated.signature) = rest at hreal
  induction hreal generalizing p_cur f hs with
  | nil _ =>
    cases hpool
    exact .nil
  | @cons key arg reply tk q' mid rest' cs' run tail ih =>
    subst hrest
    obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ run
    obtain ⟨f_r, res, hpure, hread, hcoarse_next⟩ := m6StepsTo_split_head_read hcoarse
    have hexp_r : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur)) (.caller f_r) List.nil :=
      hexp.trans (m6StepsTo_lift_expand_pure hpure)
    have hexp_inOp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur))
        (.inOp key arg res (Twin.fineOp key arg).entry) List.nil := by
      refine hexp_r.trans (.step ?_ (.refl _ _))
      unfold Body.step; simp [Body.expand, hread, pureCore]
    cases hpool with
    | @cons _ hs₁ _ _ _ hps hpool_tail =>
      obtain ⟨p_next, _, h2, hrem, hlives_next, hrok⟩ :=
        m6NonDraw_step σ hpj hj habi (hnodraw _ List.mem_cons_self) (hsites _ List.mem_cons_self)
          hexp_inOp run hcur hps hlives none
      have hcur_next : cursorFor owner (σ.log.take p_next) = cursorFor owner (σ.log.take p_cur) ++ pre_op := by
        have hEq : cursorFor owner (σ.log.take p_next) ++ mid =
            (cursorFor owner (σ.log.take p_cur) ++ pre_op) ++ mid := by
          rw [← hrem, hcur, hq_eq, List.append_assoc]
        exact List.append_cancel_right hEq
      have hexp_next : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
          (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_next))
          (.caller (res reply)) List.nil := by
        rw [hcur_next]
        simpa using (hexp_inOp.append_right pre_op).trans (m6StepsTo_expand_op_done hrun_pre)
      exact .cons (hrok base)
        (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
          (fun y hy => hnodraw y (List.mem_cons_of_mem _ hy))
          h2 hrem hcoarse_next hexp_next hpool_tail hlives_next rfl)

/-- Cursor walk for non-`writeBootstrap` calls targeting input `iid` (tracking draws and pool handles). -/
private theorem m6SimpleReplies_of_draws (σ : MultiProcess.ConcurrentRuntime) {j : Nat} (hj : j < σ.log.length)
    {owner : Activation σ.p} {c0 : MultiProcess.Call} {a0 : MultiProcess.Args c0} {iid : InputId}
    (habi : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (m6States σ j).activations.stack owner.lane)
    {q : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs List.nil)
    (hsites : AllReplies (fun x => m6NonFileSite x.site = true) cs)
    (base : Draws) {draws : Draws} (hfd : fineDraws iid q = draws)
    (hfresh : ∀ m o, draws[m]? = some (iid, o) → FreshDraw ((draws.take m).reverse ++ base) iid o)
    {p_cur : Nat} (hpj : p_cur ≤ j)
    (hcur : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_cur) ++ q)
    {f f_end : (m6CoarseBody c0 a0).Frame}
    (hcoarse : StepsTo (m6CoarseBody c0 a0).step f cs f_end List.nil)
    (hexp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
      (cursorFor owner (σ.log.take p_cur)) (.caller f) List.nil)
    {hs : List (WorkHandle × parse.Work)} (hpool : PoolSteps hs cs List.nil)
    (hlives : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) :
    SimpleReplies pureM6Program.closures (some iid) ⟨base, hs, none, none⟩ cs
      ⟨draws.reverse ++ base, List.nil, none, none⟩ := by
  generalize hrest : (List.nil : Cursor Generated.signature) = rest at hreal
  induction hreal generalizing base draws p_cur f hs with
  | nil q' =>
    subst hrest
    cases hpool
    have hdnil : draws = List.nil := by simpa [fineDraws] using hfd.symm
    subst hdnil
    exact .nil
  | @cons key arg reply tk q' mid rest' cs' run tail ih =>
    subst hrest
    obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ run
    obtain ⟨f_r, res, hpure, hread, hcoarse_next⟩ := m6StepsTo_split_head_read hcoarse
    have hexp_r : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur)) (.caller f_r) List.nil :=
      hexp.trans (m6StepsTo_lift_expand_pure hpure)
    have hexp_inOp : StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step
        (.caller (m6CoarseBody c0 a0).entry) (cursorFor owner (σ.log.take p_cur))
        (.inOp key arg res (Twin.fineOp key arg).entry) List.nil := by
      refine hexp_r.trans (.step ?_ (.refl _ _))
      unfold Body.step; simp [Body.expand, hread, pureCore]
    have hexp_step : ∀ {p_next},
        cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take p_next) ++ mid →
        StepsTo ((m6CoarseBody c0 a0).expand Twin.fineOp).step (.caller (m6CoarseBody c0 a0).entry)
          (cursorFor owner (σ.log.take p_next)) (.caller (res reply)) List.nil := by
      intro p_next hrem
      have hcur_next : cursorFor owner (σ.log.take p_next) = cursorFor owner (σ.log.take p_cur) ++ pre_op := by
        have hEq : cursorFor owner (σ.log.take p_next) ++ mid =
            (cursorFor owner (σ.log.take p_cur) ++ pre_op) ++ mid := by
          rw [← hrem, hcur, hq_eq, List.append_assoc]
        exact List.append_cancel_right hEq
      rw [hcur_next]
      simpa using (hexp_inOp.append_right pre_op).trans (m6StepsTo_expand_op_done hrun_pre)
    cases hpool with
    | @cons _ hs₁ _ _ _ hps hpool_tail =>
      by_cases hk : key = .nextCheckpoint
      · subst hk
        have hhs_eq : hs₁ = hs := by
          cases hps with
          | other _ => rfl
        subst hs₁
        obtain ⟨ans, t', rfl, rfl⟩ := nextCheckpoint_fine run
        obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner σ.log pre_op hpj (Nat.le_of_lt hj) (hq_eq ▸ hcur)
        have hlives_next : ∀ hw ∈ hs, ∃ lh : M6LiveHandle σ owner c0 a0 hw.1 hw.2, lh.mutexPos < p_next := by
          intro hw hhw
          obtain ⟨lh, hlt⟩ := hlives hw hhw
          exact ⟨lh, by omega⟩
        cases hans : replyDraw ans with
        | none =>
          have hfd' : fineDraws iid mid = draws := by simpa [fineDraws, hans] using hfd
          refine .cons (by simpa [hans] using ReplyOK.drawNone)
            (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy)) base hfd' hfresh h2 hrem
              hcoarse_next (hexp_step hrem) hpool_tail hlives_next rfl)
        | some o' =>
          have hfd_cons : (iid, (⟨o'.toBitVec⟩ : U64)) :: fineDraws iid mid = draws := by
            simpa [fineDraws, hans] using hfd
          have h0 : FreshDraw base iid ⟨o'.toBitVec⟩ := by
            have := hfresh 0 ⟨o'.toBitVec⟩ (by rw [← hfd_cons]; rfl)
            simpa using this
          have hfresh_tail : ∀ m o, (fineDraws iid mid)[m]? = some (iid, o) →
              FreshDraw (((fineDraws iid mid).take m).reverse ++ ((iid, (⟨o'.toBitVec⟩ : U64)) :: base)) iid o := by
            intro m o hm
            have hsucc := hfresh (m + 1) o (by rw [← hfd_cons]; simpa using hm)
            rw [← hfd_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hsucc
            exact hsucc
          have hstep : ReplyOK pureM6Program.closures (some iid) ⟨base, hs, none, none⟩
              ⟨.nextCheckpoint, arg, some (⟨o'.toBitVec⟩ : U64), tk⟩
              ⟨(iid, (⟨o'.toBitVec⟩ : U64)) :: base, hs, none, none⟩ :=
            ReplyOK.drawSome rfl h0
          have htail := ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
            ((iid, (⟨o'.toBitVec⟩ : U64)) :: base) rfl hfresh_tail h2 hrem hcoarse_next
            (hexp_step hrem) hpool_tail hlives_next rfl
          rw [← hfd_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact .cons (by simpa [hans] using hstep) htail
      · have hfd' : fineDraws iid mid = draws := (fineOp_preserves_fineDraws hk run iid).symm.trans hfd
        obtain ⟨p_next, _, h2, hrem, hlives_next, hrok⟩ :=
          m6NonDraw_step σ hpj hj habi hk (hsites _ List.mem_cons_self)
            hexp_inOp run hcur hps hlives (some iid)
        exact .cons (hrok base)
          (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy)) base hfd' hfresh h2 hrem
            hcoarse_next (hexp_step hrem) hpool_tail hlives_next rfl)

/-! ### 9. Per-event M6 simple step and top-level `runsM6_to_simpleHost` -/

/-- Every event `pref[k]` of `ExecToConcurrentM6 b relied pref σ` is a `SimpleStepM6` of `pureM6Program`. -/
theorem execToConcurrentM6_simpleStep {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List MultiProcess.CallEvent} {σ : MultiProcess.ConcurrentRuntime}
    (hconc : MultiProcess.ExecToConcurrent b relied pref σ)
    {k : Nat} (hk : k < pref.length) :
    SimpleStepM6 pureM6Program (relied k)
      (m6DrawsBefore σ k) (pref[k]'hk).pre.toSimple
      ⟨(pref[k]'hk).call, (pref[k]'hk).ret⟩
      (pref[k]'hk).post.toSimple (m6DrawsBefore σ (k + 1)) := by
  have hk_ev := hconc.2.2 k hk
  dsimp only at hk_ev
  generalize pref[k]'hk = ev at hk_ev ⊢
  obtain ⟨_, owner, prior, inner, later, args, out, hsplit, hlen_k, hframe, hwb⟩ := hk_ev
  set j := prior.length + 1 + inner.length
  have hpre_eq : σ.log = (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner) ++
      ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later := by
    simpa [List.append_assoc] using hsplit
  have hj : j < σ.log.length := by
    rw [hpre_eq]; simp [j]; omega
  have hl : σ.log[j] = ⟨owner, .leaveABI ev.call args ev.ret out⟩ := by
    have hat : σ.log[j]? = some ⟨owner, .leaveABI ev.call args ev.ret out⟩ := by
      rw [hpre_eq, List.getElem?_append_right (by simp [j]; omega)]
      have : j - (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner).length = 0 := by simp [j]; omega
      rw [this]; rfl
    rw [List.getElem?_eq_getElem hj] at hat
    exact Option.some.inj hat
  have hjk : m6LeavePos σ k = j := by
    have := m6LeavePos_of_split σ hpre_eq rfl hlen_k
    simpa [j, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hdraws_succ : m6DrawsBefore σ (k + 1) = (m6CallDraws σ j).reverse ++ m6DrawsBefore σ k := by
    simp [m6DrawsBefore, hjk]
  obtain ⟨cs, hcs, hreal⟩ := m6CoarseCursor σ hj hl
  have hargs := m6ArgsAt_toSimple hframe.1
  have hpure := m6CoarseBody_pure ev.call args cs ev.ret out hcs
  have hleave := m6LeaveState_toSimple hframe.2
  by_cases hwbCall : ∃ iid path secs tc, ev.call = .writeBootstrap iid path secs tc
  · rcases hwbCall with ⟨iid, path, secs, tc, hcall⟩
    rcases ev with ⟨c, pre, ret, post, obs⟩
    dsimp only at hcall hargs hpure hleave hframe hcs hreal hl hwb hsplit
    subst hcall
    have hnodraw : m6CallDraws σ j = [] :=
      m6_writeBootstrap_noDraws (owner := owner) (iid := iid) (path := path) (secs := secs) (tc := tc)
        (args := args) (ret := ret) (out := out) σ hj hl
    rw [hdraws_succ, hnodraw, List.reverse_nil, List.nil_append]
    by_cases hrelOk : relied k ∧ ∃ bytes, ret = .Ok bytes
    · rcases hrelOk with ⟨hrel, bytes, rfl⟩
      have hrenamed := hwb iid path secs tc bytes rfl
      have hrenTrue : MultiProcess.RenamedContent σ owner
          (prior ++ [⟨owner, .enterABI (.writeBootstrap iid path secs tc) args⟩])
          inner (⟨owner, .leaveABI (.writeBootstrap iid path secs tc) args (.Ok bytes) out⟩ :: later)
          (MultiProcess.pathOfString path) bytes True := by
        obtain ⟨bef, aft, src, tk, r, i, cont, h1, h2, h3, h4, h5, h6, h7⟩ := hrenamed
        exact ⟨bef, aft, src, tk, r, i, cont, h1, h2, h3, h4, h5, h6, fun _ => h7 hrel⟩
      obtain ⟨staged', hreplies⟩ :=
        m6_writeBootstrap_relied_replies σ (m6DrawsBefore σ k) hsplit hcs hreal hrenTrue
      exact SimpleStepM6.intro (argsM6ToSimple _ args) cs (writebackM6ToSimple _ args _ out)
        staged' (some (bytes.map MultiProcess.u8OfUInt8)) hargs hpure hreplies (fun _ => rfl) hleave
    · have hcase : ¬ relied k ∨ (⟨.writeBootstrap iid path secs tc, ret⟩ : MultiProcess.Event).published = none := by
        cases ret with
        | Err _ => exact Or.inr rfl
        | Ok bytes =>
          exact Or.inl fun hr => hrelOk ⟨hr, bytes, rfl⟩
      have hlive : pre.toSimple.inputs iid ≠ none := by
        have hin : pre.inputs iid = some args.down.1 := hframe.1
        simp [MultiProcess.HostState.toSimple, hin]
      have hpostEq : post.toSimple = pre.toSimple := by
        have hl' := hframe.2
        simp only [MultiProcess.leaveState] at hl'
        cases ret <;> cases out <;> simp only at hl' <;> (try cases hl')
        · rfl
        · split at hl'
          · cases hl'; rfl
          · cases hl'
      refine SimpleStepM6.writeBootstrapUnrelied iid path secs tc rfl hcase hlive ?_ hpostEq rfl
      intro hpub
      cases ret with
      | Err _ => simp [MultiProcess.Event.published] at hpub
      | Ok bytes =>
        have houtOk : out = .Ok () := by
          have hl' := hframe.2
          simp only [MultiProcess.leaveState] at hl'
          cases out <;> simp at hl'
          rfl
        subst houtOk
        have hq := writeBootstrap_ok_quiescent hcs
        exact ⟨args.down.1, hframe.1, hq.1, hq.2⟩
  · have hneWB : ∀ iid path secs tc, ev.call ≠ .writeBootstrap iid path secs tc :=
      fun iid path secs tc h => hwbCall ⟨iid, path, secs, tc, h⟩
    have hsites : AllReplies (fun x => m6NonFileSite x.site = true) cs := by
      obtain ⟨pre_r, hpre_r_eq, hpre_r⟩ := (m6CoarseBody_nonFile ev.call args hneWB).eval_consumed hcs
      rw [List.append_nil] at hpre_r_eq; subst hpre_r_eq; exact hpre_r
    obtain ⟨pre_bal, hbal_eq, hpool⟩ := m6_coarseEntry_handlesBalanced ev.call args hneWB cs _ List.nil hcs
    rw [List.append_nil] at hbal_eq; subst hbal_eq
    have habi := m6AbiMemAtLeave σ hj hl
    obtain ⟨f_end, hcoarse, -⟩ := Body.eval_to_stepsTo (m6CoarseBody ev.call args) _ _ _ _ hcs
    have hcur0 : cursorFor owner (σ.log.take j) = cursorFor owner (σ.log.take 0) ++ cursorFor owner (σ.log.take j) := by
      simp [cursorFor]
    have hexp0 : StepsTo ((m6CoarseBody ev.call args).expand Twin.fineOp).step
        (.caller (m6CoarseBody ev.call args).entry) (cursorFor owner (σ.log.take 0))
        (.caller (m6CoarseBody ev.call args).entry) List.nil := by
      simp only [List.take_zero, cursorFor, List.filterMap_nil]
      exact .refl _ _
    have hlives0 : ∀ hw ∈ (List.nil : List (WorkHandle × parse.Work)),
        ∃ lh : M6LiveHandle σ owner ev.call args hw.1 hw.2, lh.mutexPos < 0 := fun _ h => by cases h
    have hpubNone : (⟨ev.call, ev.ret⟩ : MultiProcess.Event).published = none := by
      have : ∀ (c : MultiProcess.Call) (ret : MultiProcess.CallReturn c),
          (∀ iid path secs tc, c ≠ .writeBootstrap iid path secs tc) →
          (⟨c, ret⟩ : MultiProcess.Event).published = none := by
        intro c ret hne
        cases c <;> simp [MultiProcess.Event.published]
        case writeBootstrap iid path secs tc => exact (hne iid path secs tc rfl).elim
      exact this ev.call ev.ret hneWB
    refine SimpleStepM6.intro (argsM6ToSimple ev.call args) cs (writebackM6ToSimple ev.call args ev.ret out)
      none none hargs hpure ?_ (fun _ => hpubNone.symm) hleave
    rw [hdraws_succ]
    cases hti : MultiProcess.Call.targetInput ev.call with
    | none =>
      have hcd_nil : m6CallDraws σ j = [] := by
        unfold m6CallDraws
        rw [List.getElem?_eq_getElem hj, hl]
        simp [hti]
      rw [hcd_nil, List.reverse_nil, List.nil_append]
      have hnodraw : AllReplies (fun (x : ReplyAt pureSignature) => x.site ≠ .nextCheckpoint) cs := by
        obtain ⟨pre_d, hpre_d_eq, hpre_d⟩ := (m6CoarseBody_noTarget_noDraw ev.call args hti).eval_consumed hcs
        rw [List.append_nil] at hpre_d_eq; subst hpre_d_eq; exact hpre_d
      exact m6SimpleReplies_of_noTarget σ hj habi hreal hsites hnodraw (m6DrawsBefore σ k)
        (Nat.zero_le j) hcur0 hcoarse hexp0 hpool hlives0
    | some iid =>
      have hfd := m6_fineDraws_cursorFor σ hj hl hti
      refine m6SimpleReplies_of_draws σ hj habi hreal hsites (m6DrawsBefore σ k) hfd ?_
        (Nat.zero_le j) hcur0 hcoarse hexp0 hpool hlives0
      intro m o hm
      exact m6_callDraws_fresh σ hj hjk.symm hl hti hm

/-- Top-level M6 Layer (B) refinement:
every concurrent M6 execution `ExecToConcurrentM6 b relied pref σ` refines a simple-host run of
`pureM6Program` (`SimpleHost.RunsM6Of pureM6Program relied (pref.map fun ev => ⟨ev.call, ev.ret⟩)`). -/
theorem execToConcurrentM6_to_simpleHost {b : BuildIdentity} {relied : Nat → Prop}
    {pref : List MultiProcess.CallEvent} {σ : MultiProcess.ConcurrentRuntime}
    (hconc : MultiProcess.ExecToConcurrent b relied pref σ) :
    SimpleHost.RunsM6Of pureM6Program relied (pref.map fun ev => ⟨ev.call, ev.ret⟩) :=
  execToConcurrentM6_runsOf_of_steps hconc (fun _ hk => execToConcurrentM6_simpleStep hconc hk)

end Layered.Host.M6Refinement
