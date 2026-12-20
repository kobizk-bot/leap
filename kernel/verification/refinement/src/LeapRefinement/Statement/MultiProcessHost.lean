module

public import LeapRefinement.Statement.MultiProcessAPI
public import LeapRefinement.Host.ProcessStart
public import LeapRefinement.Host.SessionProgram
public import LeapRefinement.Host.Concurrent

/-!
# The concurrent host for the multi-process call surface

The multi-process calls as an ABI of the common process log: their entry arguments, returned
writebacks and entry code, the public handle-table operations, Rust's aliasing discipline at the
public boundary, the concurrent runtime of one process, and the execution predicate
`ExecToConcurrent` that ties a list of call events to its log.
-/

@[expose] public section

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence
open Leap.EndStatement (ReceiverAccess SessionArgs SessionWriteback sessionEntryCode)

namespace Leap.Statement.MultiProcess

/-! ### Paths and mapped bytes -/

/-- The path a `String` names: its UTF-8 bytes. -/
def pathOfString (s : String) : std.path.Path := ⟨s.toUTF8.data.toList.map u8OfUInt8⟩

/-- The bytes the kernel reads from a mapped `backing` are `bytes`. -/
def MappedBytes (backing : Backing) (bytes : List UInt8) : Prop :=
  ∃ s, Kernel.flat.mapped_bytes (⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ : _root_.flat.mapped.Mapped) = .ok s ∧ bytesOfU8List s.val = bytes

/-! ### The ABI -/

/-- A handle the caller drops between calls. -/
inductive Drop where
  | input (id : InputId)
  | token (id : TokenId)
  | modToken (id : ModuleTokenId)
  | frozen (id : FrozenId)
  | pool (id : PoolId)

/-- The operands a multi-process call resolves at entry, beyond those in its call tag. -/
def Args : Call → Type 1
  | .session c => ULift (SessionArgs c)
  | .newRoot _ => PUnit
  | .nameNativeModule _ _ nm => ULift (Subtype (fun _ : parse.Input => nm.toUTF8.size ≤ Usize.max))
  | .registerUnexposedDefs _ _ names => ULift (Subtype (fun _ : parse.Input => names.length ≤ Usize.max))
  | .enterRootView _ _ nm imports mask _ exposed => ULift (Subtype (fun _ : parse.Input =>
      nm.toUTF8.size ≤ Usize.max ∧ imports.length ≤ Usize.max ∧ mask.length ≤ Usize.max ∧ exposed.length ≤ Usize.max))
  | .beginModuleArtifact _ arg => ULift (parse.Input × Subtype arg.AtABI)
  | .commitModuleArtifact _ _ arg _ => ULift (parse.Input × parse.artifact.ModuleCheckpoint × Subtype arg.AtABI)
  | .rollbackModuleArtifact .. => ULift (parse.Input × parse.artifact.ModuleCheckpoint)
  | .importModuleArtifact _ arg bytes _ =>
      ULift (parse.Input × Subtype arg.AtABI × PLift (bytes.length ≤ Usize.max))
  | .writeBootstrap _ _ sections _ => ULift (parse.Input × PLift (sections.length ≤ Usize.max))
  | .loadBootstrapMapped bytes sections .. | .loadBootstrapMappedRoot bytes sections .. =>
      Subtype (fun backing : Backing => MappedBytes backing bytes) × PLift (sections.length ≤ Usize.max)
  | .freeze _ => ULift parse.Input
  | .thaw .. => ULift (alloc.sync.Arc snapshot.thaw.Frozen)
  | .checkerPool _ => PUnit
  | .cloneCheckers _ => ULift parse.checkers.Checkers
  | .bindCheckers _ _ => ULift (parse.Input × parse.checkers.Checkers)

/-- What a multi-process call hands back besides its return: the receiver it mutated and the
kernel's raw result where the return is derived from it. -/
def Writeback : (c : Call) → Args c → CallReturn c → Type
  | .session c, args, ret => SessionWriteback c args.down ret
  | .beginModuleArtifact .., _, _ => parse.Input × core.result.Result parse.artifact.ModuleCheckpoint KernelError
  | .commitModuleArtifact .., _, _ => parse.Input × core.result.Result parse.artifact.Section KernelError
  | .importModuleArtifact .., _, _ =>
      parse.Input × core.result.Result parse.artifact.manifest.Provenance KernelError
  | .writeBootstrap .., _, _ => core.result.Result Unit IoError
  | .loadBootstrapMapped .., _, _ | .loadBootstrapMappedRoot .., _, _ => core.result.Result parse.Input IoError
  | .freeze _, _, _ => core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen) (IoError × parse.Input)
  | .checkerPool _, _, _ | .cloneCheckers _, _, _ => parse.checkers.Checkers
  | .newRoot _, _, _ | .nameNativeModule .., _, _ | .registerUnexposedDefs .., _, _ | .enterRootView .., _, _ | .rollbackModuleArtifact .., _, _
  | .thaw .., _, _ | .bindCheckers .., _, _ => parse.Input

/-- Process-log ABI bundle for the multi-process kernel interface (`HostState`, `Drop`, `Call`,
`Args`, `CallReturn`, `Writeback`). -/
def abi : ABI := ⟨HostState, Drop, Call, Args, CallReturn, Writeback⟩

/-! ### Entry code -/

/-- The code each multi-process entry runs: the derived core of the kernel's entry function. -/
noncomputable def entryCode (c : Call) (args : Args c) : EntryCode (Entry.abi (A := abi) c args) := by
  cases c with
  | session c => exact ⟨(sessionEntryCode c args.down).Output, (sessionEntryCode c args.down).body, (sessionEntryCode c args.down).pack⟩
  | newRoot threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new_root threads) (Leap.Host.Generated.Body.Kernel.parse.Input.new_root.recovers threads)).body, fun p => p.2⟩
  | nameNativeModule _ idx nm => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.name_native_module args.down.val idx (stringToStr nm args.down.property)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.name_native_module.recovers args.down.val idx (stringToStr nm args.down.property))).body, fun p => (p.1, p.2)⟩
  | registerUnexposedDefs _ idx names => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.register_unexposed_defs args.down.val idx (abiSlice names args.down.property)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.register_unexposed_defs.recovers args.down.val idx (abiSlice names args.down.property))).body, fun p => (p.1, p.2)⟩
  | enterRootView _ idx nm imports mask exposeAll exposed => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.enter_root_view args.down.val idx (stringToStr nm args.down.property.1) (abiSlice imports args.down.property.2.1) (abiSlice mask args.down.property.2.2.1) exposeAll (abiSlice exposed args.down.property.2.2.2)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.enter_root_view.recovers args.down.val idx (stringToStr nm args.down.property.1) (abiSlice imports args.down.property.2.1) (abiSlice mask args.down.property.2.2.1) exposeAll (abiSlice exposed args.down.property.2.2.2))).body, fun p => (p.1, p.2)⟩
  | beginModuleArtifact _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.begin_module_artifact args.down.1 args.down.2.val) (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.begin_module_artifact.recovers args.down.1 args.down.2.val)).body, fun p => (p.2.2, p.2.1)⟩
  | commitModuleArtifact _ _ _ prov => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.commit_module_artifact args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov)) (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.commit_module_artifact.recovers args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov))).body, fun p => (p.2.2, p.2.1)⟩
  | rollbackModuleArtifact _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.rollback_module_artifact args.down.1 args.down.2) (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.rollback_module_artifact.recovers args.down.1 args.down.2)).body, fun p => (p.1, p.2)⟩
  | importModuleArtifact _ _ bytes hash => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.import_module_artifact args.down.1 args.down.2.1.val (abiBytes bytes args.down.2.2.down) (abiDigest hash)) (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.import_module_artifact.recovers args.down.1 args.down.2.1.val (abiBytes bytes args.down.2.2.down) (abiDigest hash))).body, fun p => (p.2.2, p.2.1)⟩
  | writeBootstrap _ path sections toolchain => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap args.down.1 (pathOfString path) (abiSections sections args.down.2.down) (abiDigest toolchain)) (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap.recovers args.down.1 (pathOfString path) (abiSections sections args.down.2.down) (abiDigest toolchain))).body, fun p => p.2⟩
  | loadBootstrapMapped _ sections toolchain threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped args.1.val (abiSections sections args.2.down) (abiDigest toolchain) threads) (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped.recovers args.1.val (abiSections sections args.2.down) (abiDigest toolchain) threads)).body, fun p => p.2⟩
  | loadBootstrapMappedRoot _ sections toolchain threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped_root args.1.val (abiSections sections args.2.down) (abiDigest toolchain) threads) (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped_root.recovers args.1.val (abiSections sections args.2.down) (abiDigest toolchain) threads)).body, fun p => p.2⟩
  | freeze _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.thaw.freeze args.down) (Leap.Host.Generated.Body.Kernel.snapshot.thaw.freeze.recovers args.down)).body, fun p => p.2⟩
  | thaw _ threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.thaw.thaw' args.down threads) (Leap.Host.Generated.Body.Kernel.snapshot.thaw.thaw'.recovers args.down threads)).body, fun p => p.2⟩
  | checkerPool nm => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.checkers.pool nm) (Leap.Host.Generated.Body.Kernel.parse.checkers.pool.recovers nm)).body, fun p => p.2⟩
  | cloneCheckers _ => exact ⟨_, Body.lift (parse.checkers.Checkers.Insts.CoreCloneClone.clone args.down), fun p => p.2⟩
  | bindCheckers _ _ => exact ⟨_, Body.lift (parse.Input.bind_checkers args.down.1 args.down.2), fun p => p.2⟩

/-! ### Public handle-table operations -/

/-- Resolve a session call's public handles at entry. -/
noncomputable def sessionArgsAt (st : HostState) : (c : Leap.Statement.Call) → Option (SessionArgs c)
  | .newInput _ => some ()
  | .mkStrName i _ s => do
    let x ← st.inputs i
    if h : s.toUTF8.size ≤ Usize.max then some ⟨x, h⟩ else none
  | .whnfUnder i ps _ _ | .inferUnder i ps _ _ | .defEqUnder i ps _ _ _ => do
    let x ← st.inputs i
    if h : ps.length ≤ Usize.max then some ⟨x, h⟩ else none
  | .commitCheckpoint i t | .rollbackCheckpoint i t => do
    let x ← st.inputs i
    let token ← st.tokens t
    some (x, token)
  | .mkNumName i .. | .level i .. | .node i .. | .declare i .. | .flush i
    | .checkpoint i | .inspect i .. | .viewOp i .. | .releaseCheckingMemory i | .takeRelease i => st.inputs i

/-- `args` are the operands the handles of `c` name in `st`. -/
def argsAt (st : HostState) : (c : Call) → Args c → Prop
  | .session c, args => sessionArgsAt st c = some args.down
  | .newRoot _, _ => True
  | .nameNativeModule i .., args => st.inputs i = some args.down.val
  | .registerUnexposedDefs i .., args => st.inputs i = some args.down.val
  | .enterRootView i .., args => st.inputs i = some args.down.val
  | .beginModuleArtifact i _, args => st.inputs i = some args.down.1
  | .importModuleArtifact i .., args => st.inputs i = some args.down.1
  | .writeBootstrap i .., args => st.inputs i = some args.down.1
  | .commitModuleArtifact i cp .., args => st.inputs i = some args.down.1 ∧ st.modTokens cp = some args.down.2.1
  | .rollbackModuleArtifact i cp, args => st.inputs i = some args.down.1 ∧ st.modTokens cp = some args.down.2
  | .loadBootstrapMapped .., _ => True
  | .loadBootstrapMappedRoot .., _ => True
  | .freeze i, args => st.inputs i = some args.down
  | .thaw fid _, args => st.frozens fid = some args.down
  | .checkerPool _, _ => True
  | .cloneCheckers pid, args => st.pools pid = some args.down
  | .bindCheckers iid pid, args => st.inputs iid = some args.down.1 ∧ st.pools pid = some args.down.2

open Classical in
/-- The session part of the leave state: the post state of a returning session call. -/
noncomputable def sessionLeaveState (st : HostState) (c : Leap.Statement.Call) (args : SessionArgs c) (ret : Leap.Statement.CallReturn c)
    (out : SessionWriteback c args ret) : Option HostState :=
  match c, args, ret, out with
  | .newInput _, _, retId, inp' => if retId = st.nextInputId then some (st.allocInput inp') else none
  | .inspect _ _, _, _, _ => some st
  | .checkpoint iid, _, .Ok tid, (inp', .Ok cp) =>
      if tid = (st.nextTokenEvent, 0) then some ((st.updateInput iid inp').allocToken cp) else none
  | .checkpoint iid, _, .Err e₁, (inp', .Err e₂) => if e₁ = e₂ then some (st.updateInput iid inp') else none
  | .checkpoint _, _, _, _ => none
  | .commitCheckpoint iid _, _, _, inp' => some (st.updateInput iid inp')
  | .rollbackCheckpoint iid tid, _, _, inp' => some ((st.updateInput iid inp').dropToken tid)
  | .mkStrName iid _ _, _, _, inp' | .mkNumName iid _ _, _, _, inp' | .level iid _, _, _, inp'
  | .node iid _, _, _, inp' | .declare iid _, _, _, inp' | .flush iid, _, _, inp'
  | .whnfUnder iid _ _ _, _, _, inp' | .inferUnder iid _ _ _, _, _, inp' | .defEqUnder iid _ _ _ _, _, _, inp'
  | .viewOp iid _, _, _, inp' | .releaseCheckingMemory iid, _, _, inp' | .takeRelease iid, _, _, inp' =>
      some (st.updateInput iid inp')

/-- The session part of the retained frame: the session handles resolve to `args`, and `post` is the leave state. -/
def RetainedSession (c : Leap.Statement.Call) (pre : HostState) (ret : Leap.Statement.CallReturn c) (post : HostState)
    (args : SessionArgs c) (out : SessionWriteback c args ret) : Prop :=
  sessionArgsAt pre c = some args ∧ sessionLeaveState pre c args ret out = some post

open Classical in
/-- The post state of a returning bootstrap load. -/
noncomputable def loadLeaveState (st : HostState) (ret : core.result.Result InputId IoError)
    (raw : core.result.Result parse.Input IoError) : Option HostState :=
  match ret, raw with
  | .Ok j, .Ok inp' => if j = st.nextInputId then some (st.allocInput inp') else none
  | .Err e, .Err e' => if e = e' then some st else none
  | _, _ => none

open Classical in
/-- The post state of a returning multi-process call, or `none` when its return disagrees with the
kernel's raw result. -/
noncomputable def leaveState (st : HostState) (c : Call) (args : Args c) (ret : CallReturn c)
    (out : Writeback c args ret) : Option HostState :=
  match c, args, ret, out with
  | .session c, args, ret, out => sessionLeaveState st c args.down ret out
  | .newRoot _, _, ret, inp' => if ret = st.nextInputId then some (st.allocInput inp') else none
  | .thaw .., _, ret, inp' => if ret = st.nextInputId then some (st.allocInput inp') else none
  | .nameNativeModule iid .., _, _, inp' => some (st.updateInput iid inp')
  | .registerUnexposedDefs iid .., _, _, inp' => some (st.updateInput iid inp')
  | .enterRootView iid .., _, _, inp' => some (st.updateInput iid inp')
  | .beginModuleArtifact iid _, _, ret, (inp', raw) =>
      match ret, raw with
      | .Ok m, .Ok cp => if m = st.nextModToken then some ((st.updateInput iid inp').allocModToken cp) else none
      | .Err e, .Err e' => if e = e' then some (st.updateInput iid inp') else none
      | _, _ => none
  | .commitModuleArtifact iid cp .., _, ret, (inp', raw) =>
      let post := (st.updateInput iid inp').dropModToken cp
      match ret, raw with
      | .Ok (bs, h), .Ok sec =>
          if bs = bytesOfU8List sec.bytes.val ∧ h = digestOfArray sec.hash then some post else none
      | .Err e, .Err e' => if e = e' then some post else none
      | _, _ => none
  | .rollbackModuleArtifact iid cp, _, _, inp' => some ((st.updateInput iid inp').dropModToken cp)
  | .importModuleArtifact iid .., _, ret, (inp', raw) =>
      match ret, raw with
      | .Ok p, .Ok rp => if p = provenanceOfRaw rp then some (st.updateInput iid inp') else none
      | .Err e, .Err e' => if e = e' then some (st.updateInput iid inp') else none
      | _, _ => none
  | .writeBootstrap .., _, ret, raw =>
      match ret, raw with
      | .Ok _, .Ok () => some st
      | .Err e, .Err e' => if e = e' then some st else none
      | _, _ => none
  | .loadBootstrapMapped .., _, ret, raw => loadLeaveState st ret raw
  | .loadBootstrapMappedRoot .., _, ret, raw => loadLeaveState st ret raw
  | .freeze iid, _, ret, raw =>
      match ret, raw with
      | .Ok fid, .Ok fr => if fid = st.nextFrozenId then some ((st.dropInput iid).allocFrozen fr) else none
      | .Err e, .Err (e', inp') => if e = e' then some (st.updateInput iid inp') else none
      | _, _ => none
  | .checkerPool _, _, retId, c =>
      if retId = st.nextPoolId then some (st.allocPool c) else none
  | .cloneCheckers _, _, retId, c =>
      if retId = st.nextPoolId then some (st.allocPool c) else none
  | .bindCheckers iid pid, _, (), inp' =>
      some ((st.updateInput iid inp').dropPool pid)

/-- The handle table after the caller drops a handle. -/
def dropState (st : HostState) : Drop → HostState
  | .input iid => st.dropInput iid
  | .token tid => st.dropToken tid
  | .modToken m => st.dropModToken m
  | .frozen fid => { st with frozens := setFn st.frozens fid none }
  | .pool pid => st.dropPool pid

open Classical in
/-- `PublicOps` for the multi-process ABI. Pool drops require a live entry; input/token/modToken/frozen
keep their unconditional drop semantics. -/
noncomputable def publicOps (p : Nat) : PublicOps abi p where
  enter _ _ _ c args st := if argsAt st c args then some st else none
  leave _ _ c args ret out st := leaveState st c args ret out
  drop _ _ d st :=
    match d with
    | .pool pid => if (st.pools pid).isSome then some (st.dropPool pid) else none
    | _ => some (dropState st d)

/-- A returning multi-process call's frame: its handles resolve to `args` in `pre`, and `post` is
its leave state. -/
def RetainedFrame (ev : CallEvent) (args : Args ev.call) (out : Writeback ev.call args ev.ret) : Prop :=
  argsAt ev.pre ev.call args ∧ leaveState ev.pre ev.call args ev.ret out = some ev.post

/-! ### Aliasing discipline at the public boundary -/

/-- Update the open public activations on one log label. -/
def openPublicStep {p : Nat} (openActs : List (Activation p × ReceiverAccess)) (l : Label abi p) :
    List (Activation p × ReceiverAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, receiverAccess c) :: openActs
  | .leaveABI _ _ _ _ | .leaveUnwoundABI _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- The public activations entered in `log` and not yet left, with the receiver each borrows. -/
def OpenPublic {p : Nat} (log : List (Label abi p)) : List (Activation p × ReceiverAccess) :=
  log.foldl openPublicStep ([] : List _)

/-- Update the open public activations' pool-handle access on one log label. -/
def openPublicPoolStep {p : Nat} (openActs : List (Activation p × PoolAccess)) (l : Label abi p) :
    List (Activation p × PoolAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, poolAccess c) :: openActs
  | .leaveABI _ _ _ _ | .leaveUnwoundABI _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- The public activations entered in `log` and not yet left, with the pool handle each borrows or moves. -/
def OpenPublicPool {p : Nat} (log : List (Label abi p)) : List (Activation p × PoolAccess) :=
  log.foldl openPublicPoolStep ([] : List _)

/-- Rust's aliasing discipline: at most one live public activation per lane; on each input and on
each pool handle either one exclusive borrow/move or any number of shared borrows; no caller drop
of a borrowed input or borrowed/moved pool handle. -/
def CallerBorrowing {p : Nat} (log : List (Label abi p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .enterABI c args →
      (∀ t' a', (⟨l.activation.lane, t'⟩, a') ∉ OpenPublic pre) ∧
      (match receiverAccess c with
      | .none => True
      | .shared id => ∀ act', (act', .exclusive id) ∉ OpenPublic pre
      | .exclusive id =>
          ∀ act', (act', .exclusive id) ∉ OpenPublic pre ∧ (act', .shared id) ∉ OpenPublic pre) ∧
      (match poolAccess c with
      | .none => True
      | .shared pid => ∀ act', (act', .exclusive pid) ∉ OpenPublicPool pre
      | .exclusive pid =>
          ∀ act', (act', .exclusive pid) ∉ OpenPublicPool pre ∧ (act', .shared pid) ∉ OpenPublicPool pre)) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ id, l.observation = .dropPublic (.input id) →
      ∀ act', (act', .exclusive id) ∉ OpenPublic pre ∧ (act', .shared id) ∉ OpenPublic pre) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ pid, l.observation = .dropPublic (.pool pid) →
      ∀ act', (act', .exclusive pid) ∉ OpenPublicPool pre ∧ (act', .shared pid) ∉ OpenPublicPool pre)

/-- Each return closes its own activation's entry on the same lane, with no public label of that
activation between them. -/
def CallReturnPairing {p : Nat} (log : List (Label abi p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args ret out, l.observation = .leaveABI c args ret out →
      (l.activation, receiverAccess c) ∈ OpenPublic pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      (l.activation, receiverAccess c) ∈ OpenPublic pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false)

/-! ### The runtime and the execution predicate -/

/-- The handles invalidated for later public calls if a multi-process call leaves unwound: its
receiver `Input` (if any) and its exclusively moved `PoolId` (for `bindCheckers`; shared
`cloneCheckers` borrows do not retire the pool handle on unwind). -/
def retiredOnUnwind (c : Call) : List Drop :=
  (match receiverAccess c with
   | .none => []
   | .shared iid | .exclusive iid => [.input iid]) ++
  (match poolAccess c with
   | .exclusive pid => [.pool pid]
   | _ => [])

/-- All `Input` and `PoolId` handles referenced by a multi-process call at entry. -/
def usesHandle (c : Call) : List Drop :=
  (match receiverAccess c with
   | .none => []
   | .shared iid | .exclusive iid => [.input iid]) ++
  (match poolAccess c with
   | .none => []
   | .shared pid | .exclusive pid => [.pool pid])

/-- Any `Input` receiver or exclusively moved `PoolId` of a multi-process call that left unwound
is not used by any later public call (`usesHandle`), and a retired `PoolId` is not subsequently
dropped via `dropPublic (.pool pid)`. Unwound `cloneCheckers` borrows retire nothing and remain
reusable; input-drop semantics are unchanged. -/
def NoReuseAfterUnwind {p : Nat} (log : List (Label abi p)) : Prop :=
  ∀ pre l post, log = pre ++ l :: post →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      ∀ h ∈ retiredOnUnwind c,
        ∀ l' ∈ post,
          (∀ c' args', l'.observation = .enterABI c' args' → h ∉ usesHandle c') ∧
          (∀ pid, h = .pool pid → l'.observation ≠ .dropPublic (.pool pid))

/-- One process's replayed log over the multi-process ABI, from a process start, running the
extracted code. -/
structure ConcurrentRuntime where
  p : Nat
  code : CodeTable abi
  atom : AtomicExecution p
  base : Resources code p
  now : Resources code p
  log : List (Label abi p)
  replay : BoundaryReplay (publicOps p) atom ([] : List _) base log now
  start : ProcessStart base HostState.empty
  pinned : CodePinned code entryCode
  disjoint : CallerBorrowing log
  bracketed : CallReturnPairing log
  noReuse : NoReuseAfterUnwind log

/-- The `(call, return)` pairs of `log`'s returns, in order. -/
def projectLeaveReturns {p : Nat} (log : List (Label abi p)) : List ((c : Call) × CallReturn c) :=
  log.filterMap fun l =>
    match l.observation with
    | .leaveABI c _ ret _ => some ⟨c, ret⟩
    | _ => none

/-- Along one realized `BoundaryReplay` segment from `(history, r)` through `steps` to `rEnd`,
every `envFile` observation preserves `paths src` and `inodes i`. -/
inductive EnvFilePreservesStaging {code : CodeTable abi} {p : Nat}
    (atom : AtomicExecution p) (src : List U8) (i : Nat) :
    List (Label abi p) → Resources code p → List (Label abi p) → Resources code p → Prop where
  | nil (history r) : EnvFilePreservesStaging atom src i history r ([] : List _) r
  | cons {history r l mid steps rEnd}
      (head : BoundaryStep (publicOps p) atom history r l mid)
      (pres : ∀ e, l.observation = .envFile e →
        mid.cells.files.paths src = r.cells.files.paths src ∧
        mid.cells.files.inodes i = r.cells.files.inodes i)
      (tail : EnvFilePreservesStaging atom src i (history ++ [l]) mid steps rEnd) :
      EnvFilePreservesStaging atom src i history r (l :: steps) rEnd

/-- Operating-system assumption that for a relied-on snapshot write, between exclusive creation
and rename, every external file operation neither changes the temporary file's contents nor
redirects its path. -/
def ExternalStagingUnmodified (σ : ConcurrentRuntime) (owner : Activation σ.p)
    (front before after rest : List (Label abi σ.p))
    (src : std.path.PathBuf) (dest : std.path.Path) (ticket : Nat) (r : Resources σ.code σ.p) : Prop :=
  ∃ (preOpen mid : List (Label abi σ.p)) (opts : std.fs.OpenOptions) (f : std.fs.File) (tOpen : Nat)
    (r₀ rPre : Resources σ.code σ.p) (iSrc : Nat),
    let openLabel : Label abi σ.p := ⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok f, tOpen⟩⟩
    let renameLabel : Label abi σ.p := ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩
    before = preOpen ++ openLabel :: mid ∧
    opts.createNewFlag = true ∧
    BoundaryReplay (publicOps σ.p) σ.atom ([] : List _) σ.base (front ++ preOpen ++ [openLabel]) r₀ ∧
    r₀.cells.files.paths src.bytes = some iSrc ∧
    EnvFilePreservesStaging σ.atom src.bytes iSrc (front ++ preOpen ++ [openLabel]) r₀ mid rPre ∧
    BoundaryStep (publicOps σ.p) σ.atom (front ++ before) rPre renameLabel r ∧
    BoundaryReplay (publicOps σ.p) σ.atom (front ++ before ++ [renameLabel]) r (after ++ rest) σ.now

/-- `bytes` is the content of the inode that `owner`'s last `fsRename` in `inner` bound to `dest`,
read in the files at that rename's return; `front` is the log before `inner` and `rest` is the log
after `inner`. When `relied` holds, the same `(before, after, src, ticket, r)` satisfies
`ExternalStagingUnmodified` along one realized replay to `σ.now`. -/
def RenamedContent (σ : ConcurrentRuntime) (owner : Activation σ.p)
    (front inner rest : List (Label abi σ.p))
    (dest : std.path.Path) (bytes : List UInt8) (relied : Prop) : Prop :=
  ∃ (before after : List (Label abi σ.p)) (src : std.path.PathBuf) (ticket : Nat) (r : Resources σ.code σ.p)
    (i : Nat) (content : List U8),
    inner = before ++ ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩ :: after ∧
    (∀ l ∈ after, l.activation = owner → ∀ reply, l.observation = .returnSite reply → reply.site ≠ .fsRename) ∧
    BoundaryReplay (publicOps σ.p) σ.atom ([] : List _) σ.base
      (front ++ before ++ [⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩]) r ∧
    r.cells.files.paths dest.bytes = some i ∧ r.cells.files.inodes i = some content ∧
    bytes = bytesOfU8List content ∧
    (relied → ExternalStagingUnmodified σ owner front before after rest src dest ticket r)

/-- The call events `pref` are the returns of `σ.log` in order: each one's pre state is the
previous post state after the caller's drops, its entry and return are a bracketed pair of one
activation in the log, its frame is retained, and an `Ok` `writeBootstrap` returns the content its
own rename bound to the destination (with external `envFile` noninterference on its staging file
from exclusive creation to rename whenever `relied k` holds). -/
def ExecToConcurrent (b : BuildIdentity) (relied : Nat → Prop) (pref : List CallEvent) (σ : ConcurrentRuntime) : Prop :=
  b.kernel = extractedImage ∧
  pref.map (fun ev => (⟨ev.call, ev.ret⟩ : (c : Call) × CallReturn c)) = projectLeaveReturns σ.log ∧
  ∀ (k : Nat) (hk : k < pref.length),
    let ev := pref[k]'hk
    ev.pre = ev.hostObs.apply (endState (pref.take k)) ∧
    ∃ (owner : Activation σ.p) (prior inner later : List (Label abi σ.p))
      (args : Args ev.call) (out : Writeback ev.call args ev.ret),
      σ.log = prior ++ ⟨owner, .enterABI ev.call args⟩ ::
        (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) ∧
      (projectLeaveReturns (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner)).length = k ∧
      RetainedFrame ev args out ∧
      ∀ iid path sections toolchain bytes, (⟨ev.call, ev.ret⟩ : Event) = ⟨.writeBootstrap iid path sections toolchain, .Ok bytes⟩ →
        RenamedContent σ owner (prior ++ [⟨owner, .enterABI ev.call args⟩]) inner
          (⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) (pathOfString path) bytes (relied k)

end Leap.Statement.MultiProcess
