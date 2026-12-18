import Layered.Stateful.DagTypes
import LeapRefinement.Host.ProcessStart
import LeapRefinement.Host.SessionProgram
import LeapRefinement.Host.Concurrent

/-!
# The concurrent host for the multi-process call surface (`Layered.Stateful.DagHost`)

The M6 calls as an ABI of the common process log: their entry arguments, returned writebacks and entry code, the
public handle-table operations, Rust's aliasing discipline at the public boundary, the concurrent runtime of one
process, and the execution predicate `ExecToConcurrentM6` that ties a list of call events to its log.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Occurrence

attribute [local instance] Classical.propDecidable

/-! ### Paths and mapped bytes -/

/-- The path a `String` names: its UTF-8 bytes. -/
def pathOfString (s : String) : std.path.Path := ⟨s.toUTF8.data.toList.map u8OfUInt8⟩

/-- The bytes the kernel reads from a mapped `backing` are `bytes`. -/
def MappedBytes (backing : Backing) (bytes : List UInt8) : Prop :=
  ∃ s, Kernel.flat.mapped_bytes (⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ : _root_.flat.mapped.Mapped) = .ok s ∧ bytesOfU8List s.val = bytes

/-! ### The ABI -/

/-- A handle the caller drops between calls. -/
inductive DropM6 where
  | input (id : InputId)
  | token (id : TokenId)
  | modToken (id : ModuleTokenId)
  | frozen (id : FrozenId)
  | pool (id : PoolId)

/-- The operands an M6 call resolves at entry, beyond those in its call tag. -/
def ArgsM6 : CallM6 → Type 1
  | .session c => ULift (SessionArgs c)
  | .newRoot _ => PUnit
  | .nameNativeModule _ _ nm => ULift (Subtype (fun _ : parse.Input => nm.toUTF8.size ≤ Usize.max))
  | .enterRootView _ _ nm imports mask => ULift (Subtype (fun _ : parse.Input =>
      nm.toUTF8.size ≤ Usize.max ∧ imports.length ≤ Usize.max ∧ mask.length ≤ Usize.max))
  | .beginModuleArtifact _ arg => ULift (parse.Input × Subtype arg.AtABI)
  | .commitModuleArtifact _ _ arg _ => ULift (parse.Input × parse.artifact.ModuleCheckpoint × Subtype arg.AtABI)
  | .rollbackModuleArtifact .. => ULift (parse.Input × parse.artifact.ModuleCheckpoint)
  | .importModuleArtifact _ arg bytes _ =>
      ULift (parse.Input × Subtype arg.AtABI × PLift (bytes.length ≤ Usize.max))
  | .writeBootstrap _ _ secs _ => ULift (parse.Input × PLift (secs.length ≤ Usize.max))
  | .loadBootstrapMapped bytes secs .. | .loadBootstrapMappedRoot bytes secs .. =>
      Subtype (fun backing : Backing => MappedBytes backing bytes) × PLift (secs.length ≤ Usize.max)
  | .freeze _ => ULift parse.Input
  | .thaw .. => ULift (alloc.sync.Arc snapshot.thaw.Frozen)
  | .checkerPool _ => PUnit
  | .cloneCheckers _ => ULift parse.checkers.Checkers
  | .bindCheckers _ _ => ULift (parse.Input × parse.checkers.Checkers)

/-- What an M6 call hands back besides its return: the receiver it mutated and the kernel's raw result where the
return is derived from it. -/
def WritebackM6 : (c : CallM6) → ArgsM6 c → CallReturnM6 c → Type
  | .session c, args, ret => SessionWriteback c args.down ret
  | .beginModuleArtifact .., _, _ => parse.Input × core.result.Result parse.artifact.ModuleCheckpoint KernelError
  | .commitModuleArtifact .., _, _ => parse.Input × core.result.Result parse.artifact.Section KernelError
  | .importModuleArtifact .., _, _ =>
      parse.Input × core.result.Result parse.artifact.manifest.Provenance KernelError
  | .writeBootstrap .., _, _ => core.result.Result Unit IoError
  | .loadBootstrapMapped .., _, _ | .loadBootstrapMappedRoot .., _, _ => core.result.Result parse.Input IoError
  | .freeze _, _, _ => core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen) (IoError × parse.Input)
  | .checkerPool _, _, _ | .cloneCheckers _, _, _ => parse.checkers.Checkers
  | .newRoot _, _, _ | .nameNativeModule .., _, _ | .enterRootView .., _, _ | .rollbackModuleArtifact .., _, _
  | .thaw .., _, _ | .bindCheckers .., _, _ => parse.Input

/-- Process-log ABI bundle for the multi-process kernel interface (`HostStateM6`, `DropM6`, `CallM6`, `ArgsM6`, `CallReturnM6`, `WritebackM6`). -/
def m6ABI : ABI := ⟨HostStateM6, DropM6, CallM6, ArgsM6, CallReturnM6, WritebackM6⟩

/-! ### Entry code -/

/-- The code each M6 entry runs: the derived core of the kernel's entry function. -/
noncomputable def m6EntryCode (c : CallM6) (args : ArgsM6 c) : EntryCode (Entry.abi (A := m6ABI) c args) := by
  cases c with
  | session c => exact ⟨(sessionEntryCode c args.down).Output, (sessionEntryCode c args.down).body, (sessionEntryCode c args.down).pack⟩
  | newRoot threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new_root threads) (Leap.Host.Generated.Body.Kernel.parse.Input.new_root.recovers threads)).body, fun p => p.2⟩
  | nameNativeModule _ idx nm => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.name_native_module args.down.val idx (stringToStr nm args.down.property)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.name_native_module.recovers args.down.val idx (stringToStr nm args.down.property))).body, fun p => (p.1, p.2)⟩
  | enterRootView _ idx nm imports mask => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.enter_root_view args.down.val idx (stringToStr nm args.down.property.1) (abiSlice imports args.down.property.2.1) (abiSlice mask args.down.property.2.2)) (Leap.Host.Generated.Body.Kernel.parse.views.Input.enter_root_view.recovers args.down.val idx (stringToStr nm args.down.property.1) (abiSlice imports args.down.property.2.1) (abiSlice mask args.down.property.2.2))).body, fun p => (p.1, p.2)⟩
  | beginModuleArtifact _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.begin_module_artifact args.down.1 args.down.2.val) (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.begin_module_artifact.recovers args.down.1 args.down.2.val)).body, fun p => (p.2.2, p.2.1)⟩
  | commitModuleArtifact _ _ _ prov => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.commit_module_artifact args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov)) (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.commit_module_artifact.recovers args.down.1 args.down.2.1 args.down.2.2.val (abiProvenance prov))).body, fun p => (p.2.2, p.2.1)⟩
  | rollbackModuleArtifact _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.rollback_module_artifact args.down.1 args.down.2) (Leap.Host.Generated.Body.Kernel.parse.artifact.Input.rollback_module_artifact.recovers args.down.1 args.down.2)).body, fun p => (p.1, p.2)⟩
  | importModuleArtifact _ _ bytes hash => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.import_module_artifact args.down.1 args.down.2.1.val (abiBytes bytes args.down.2.2.down) (abiDigest hash)) (Leap.Host.Generated.Body.Kernel.parse.artifact.io.Input.import_module_artifact.recovers args.down.1 args.down.2.1.val (abiBytes bytes args.down.2.2.down) (abiDigest hash))).body, fun p => (p.2.2, p.2.1)⟩
  | writeBootstrap _ path secs tc => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap args.down.1 (pathOfString path) (abiSections secs args.down.2.down) (abiDigest tc)) (Leap.Host.Generated.Body.Kernel.snapshot.write_bootstrap.recovers args.down.1 (pathOfString path) (abiSections secs args.down.2.down) (abiDigest tc))).body, fun p => p.2⟩
  | loadBootstrapMapped _ secs tc threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped args.1.val (abiSections secs args.2.down) (abiDigest tc) threads) (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped.recovers args.1.val (abiSections secs args.2.down) (abiDigest tc) threads)).body, fun p => p.2⟩
  | loadBootstrapMappedRoot _ secs tc threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped_root args.1.val (abiSections secs args.2.down) (abiDigest tc) threads) (Leap.Host.Generated.Body.Kernel.snapshot.load_bootstrap_mapped_root.recovers args.1.val (abiSections secs args.2.down) (abiDigest tc) threads)).body, fun p => p.2⟩
  | freeze _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.thaw.freeze args.down) (Leap.Host.Generated.Body.Kernel.snapshot.thaw.freeze.recovers args.down)).body, fun p => p.2⟩
  | thaw _ threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.snapshot.thaw.thaw' args.down threads) (Leap.Host.Generated.Body.Kernel.snapshot.thaw.thaw'.recovers args.down threads)).body, fun p => p.2⟩
  | checkerPool nm => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.checkers.pool nm) (Leap.Host.Generated.Body.Kernel.parse.checkers.pool.recovers nm)).body, fun p => p.2⟩
  | cloneCheckers _ => exact ⟨_, Body.lift (parse.checkers.Checkers.Insts.CoreCloneClone.clone args.down), fun p => p.2⟩
  | bindCheckers _ _ => exact ⟨_, Body.lift (parse.Input.bind_checkers args.down.1 args.down.2), fun p => p.2⟩

/-! ### Public handle-table operations -/

/-- Resolve a session call's public handles at entry. -/
noncomputable def sessionArgsAtM6 (st : HostStateM6) : (c : Call) → Option (SessionArgs c)
  | .newInput _ => some ()
  | .strName i _ s => do
    let x ← st.inputs i
    if h : s.toUTF8.size ≤ Usize.max then some ⟨x, h⟩ else none
  | .whnfUnder i ps _ _ | .inferUnder i ps _ _ | .defEqUnder i ps _ _ _ => do
    let x ← st.inputs i
    if h : ps.length ≤ Usize.max then some ⟨x, h⟩ else none
  | .commitCp i t | .rollbackCp i t => do
    let x ← st.inputs i
    let token ← st.tokens t
    some (x, token)
  | .numName i .. | .level i .. | .node i .. | .declare i .. | .flush i
    | .checkpoint i | .inspect i .. | .viewOp i .. | .releaseMem i | .takeRelease i => st.inputs i

/-- `args` are the operands the handles of `c` name in `st`. -/
def m6ArgsAt (st : HostStateM6) : (c : CallM6) → ArgsM6 c → Prop
  | .session c, args => sessionArgsAtM6 st c = some args.down
  | .newRoot _, _ => True
  | .nameNativeModule i .., args => st.inputs i = some args.down.val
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

/-- The session part of the leave state: the post state of a returning session call. -/
noncomputable def m6SessionLeaveState (st : HostStateM6) (c : Call) (args : SessionArgs c) (ret : CallReturn c)
    (out : SessionWriteback c args ret) : Option HostStateM6 :=
  match c, args, ret, out with
  | .newInput _, _, retId, inp' => if retId = st.nextInputId then some (st.allocInput inp') else none
  | .inspect _ _, _, _, _ => some st
  | .checkpoint iid, _, .Ok tid, (inp', .Ok cp) =>
      if tid = (st.nextTokenEvent, 0) then some ((st.updateInput iid inp').allocToken cp) else none
  | .checkpoint iid, _, .Err e₁, (inp', .Err e₂) => if e₁ = e₂ then some (st.updateInput iid inp') else none
  | .checkpoint _, _, _, _ => none
  | .commitCp iid _, _, _, inp' => some (st.updateInput iid inp')
  | .rollbackCp iid tid, _, _, inp' => some ((st.updateInput iid inp').dropToken tid)
  | .strName iid _ _, _, _, inp' | .numName iid _ _, _, _, inp' | .level iid _, _, _, inp'
  | .node iid _, _, _, inp' | .declare iid _, _, _, inp' | .flush iid, _, _, inp'
  | .whnfUnder iid _ _ _, _, _, inp' | .inferUnder iid _ _ _, _, _, inp' | .defEqUnder iid _ _ _ _, _, _, inp'
  | .viewOp iid _, _, _, inp' | .releaseMem iid, _, _, inp' | .takeRelease iid, _, _, inp' =>
      some (st.updateInput iid inp')

/-- The session part of the retained frame: the session handles resolve to `args`, and `post` is the leave state. -/
def RetainedSessionM6 (c : Call) (pre : HostStateM6) (ret : CallReturn c) (post : HostStateM6)
    (args : SessionArgs c) (out : SessionWriteback c args ret) : Prop :=
  sessionArgsAtM6 pre c = some args ∧ m6SessionLeaveState pre c args ret out = some post

/-- The post state of a returning bootstrap load. -/
noncomputable def loadLeaveState (st : HostStateM6) (ret : core.result.Result InputId IoError)
    (raw : core.result.Result parse.Input IoError) : Option HostStateM6 :=
  match ret, raw with
  | .Ok j, .Ok inp' => if j = st.nextInputId then some (st.allocInput inp') else none
  | .Err e, .Err e' => if e = e' then some st else none
  | _, _ => none

/-- The post state of a returning M6 call, or `none` when its return disagrees with the kernel's raw result. -/
noncomputable def m6LeaveState (st : HostStateM6) (c : CallM6) (args : ArgsM6 c) (ret : CallReturnM6 c)
    (out : WritebackM6 c args ret) : Option HostStateM6 :=
  match c, args, ret, out with
  | .session c, args, ret, out => m6SessionLeaveState st c args.down ret out
  | .newRoot _, _, ret, inp' => if ret = st.nextInputId then some (st.allocInput inp') else none
  | .thaw .., _, ret, inp' => if ret = st.nextInputId then some (st.allocInput inp') else none
  | .nameNativeModule iid .., _, _, inp' => some (st.updateInput iid inp')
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
def m6DropState (st : HostStateM6) : DropM6 → HostStateM6
  | .input iid => st.dropInput iid
  | .token tid => st.dropToken tid
  | .modToken m => st.dropModToken m
  | .frozen fid => { st with frozens := setFnM6 st.frozens fid none }
  | .pool pid => st.dropPool pid

/-- `PublicOps` for the M6 ABI. Pool drops require a live entry; input/token/modToken/frozen keep
their existing unconditional drop semantics. -/
noncomputable def m6PublicOps (p : Nat) : PublicOps m6ABI p where
  enter _ _ _ c args st := if m6ArgsAt st c args then some st else none
  leave _ _ c args ret out st := m6LeaveState st c args ret out
  drop _ _ d st :=
    match d with
    | .pool pid => if (st.pools pid).isSome then some (st.dropPool pid) else none
    | _ => some (m6DropState st d)

/-- A returning M6 call's frame: its handles resolve to `args` in `pre`, and `post` is its leave state. -/
def RetainedFrameM6 (ev : CallEventM6) (args : ArgsM6 ev.call) (out : WritebackM6 ev.call args ev.ret) : Prop :=
  m6ArgsAt ev.pre ev.call args ∧ m6LeaveState ev.pre ev.call args ev.ret out = some ev.post

/-- The handles an M6 call resolves at entry depend only on its receiver's input, plus the non-input handles. -/
theorem receiverAccessM6_argsAt (st : HostStateM6) (c : CallM6) (args : ArgsM6 c) :
    m6ArgsAt st c args ↔
      m6ArgsAt { st with inputs := fun j =>
        match receiverAccessM6 c with
        | .none => none
        | .shared i | .exclusive i => if j = i then st.inputs i else none } c args := by
  cases c with
  | session sc => cases sc <;> simp [m6ArgsAt, sessionArgsAtM6, receiverAccessM6, receiverAccess]
  | _ => simp [m6ArgsAt, receiverAccessM6]

/-- The handles an M6 call resolves at entry depend on `st.pools` only at `poolAccessM6 c`. -/
theorem poolAccessM6_argsAt (st : HostStateM6) (c : CallM6) (args : ArgsM6 c) :
    m6ArgsAt st c args ↔
      m6ArgsAt { st with pools := fun j =>
        match poolAccessM6 c with
        | .none => none
        | .shared pid | .exclusive pid => if j = pid then st.pools pid else none } c args := by
  cases c with
  | session sc => cases sc <;> simp [m6ArgsAt, sessionArgsAtM6]
  | _ => simp [m6ArgsAt, poolAccessM6]

/-! ### Aliasing discipline at the public boundary -/

/-- Update the open public activations on one log label. -/
def openPublicStepM6 {p : Nat} (openActs : List (Activation p × ReceiverAccess)) (l : Label m6ABI p) :
    List (Activation p × ReceiverAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, receiverAccessM6 c) :: openActs
  | .leaveABI _ _ _ _ | .leaveUnwoundABI _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- The public activations entered in `log` and not yet left, with the receiver each borrows. -/
def OpenPublicM6 {p : Nat} (log : List (Label m6ABI p)) : List (Activation p × ReceiverAccess) :=
  log.foldl openPublicStepM6 ([] : List _)

/-- Update the open public activations' pool-handle access on one log label. -/
def openPublicPoolStepM6 {p : Nat} (openActs : List (Activation p × PoolAccess)) (l : Label m6ABI p) :
    List (Activation p × PoolAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, poolAccessM6 c) :: openActs
  | .leaveABI _ _ _ _ | .leaveUnwoundABI _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- The public activations entered in `log` and not yet left, with the pool handle each borrows or moves. -/
def OpenPublicPoolM6 {p : Nat} (log : List (Label m6ABI p)) : List (Activation p × PoolAccess) :=
  log.foldl openPublicPoolStepM6 ([] : List _)

/-- Rust's aliasing discipline: at most one live public activation per lane; on each input and on each pool
handle either one exclusive borrow/move or any number of shared borrows; no caller drop of a borrowed input
or borrowed/moved pool handle. -/
def DisjointLivePublicM6 {p : Nat} (log : List (Label m6ABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .enterABI c args →
      (∀ t' a', (⟨l.activation.lane, t'⟩, a') ∉ OpenPublicM6 pre) ∧
      (match receiverAccessM6 c with
      | .none => True
      | .shared id => ∀ act', (act', .exclusive id) ∉ OpenPublicM6 pre
      | .exclusive id =>
          ∀ act', (act', .exclusive id) ∉ OpenPublicM6 pre ∧ (act', .shared id) ∉ OpenPublicM6 pre) ∧
      (match poolAccessM6 c with
      | .none => True
      | .shared pid => ∀ act', (act', .exclusive pid) ∉ OpenPublicPoolM6 pre
      | .exclusive pid =>
          ∀ act', (act', .exclusive pid) ∉ OpenPublicPoolM6 pre ∧ (act', .shared pid) ∉ OpenPublicPoolM6 pre)) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ id, l.observation = .dropPublic (.input id) →
      ∀ act', (act', .exclusive id) ∉ OpenPublicM6 pre ∧ (act', .shared id) ∉ OpenPublicM6 pre) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ pid, l.observation = .dropPublic (.pool pid) →
      ∀ act', (act', .exclusive pid) ∉ OpenPublicPoolM6 pre ∧ (act', .shared pid) ∉ OpenPublicPoolM6 pre)

/-- Each return closes its own activation's entry on the same lane, with no public label of that activation
between them. -/
def PublicWellBracketedM6 {p : Nat} (log : List (Label m6ABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args ret out, l.observation = .leaveABI c args ret out →
      (l.activation, receiverAccessM6 c) ∈ OpenPublicM6 pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      (l.activation, receiverAccessM6 c) ∈ OpenPublicM6 pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false)

/-! ### The runtime and the execution predicate -/

/-- The handles invalidated for later public calls if an M6 call leaves unwound: its receiver `Input`
(if any) and its exclusively moved `PoolId` (for `bindCheckers`; shared `cloneCheckers` borrows do not
retire the pool handle on unwind). -/
def retiredOnUnwindM6 (c : CallM6) : List DropM6 :=
  (match receiverAccessM6 c with
   | .none => []
   | .shared iid | .exclusive iid => [.input iid]) ++
  (match poolAccessM6 c with
   | .exclusive pid => [.pool pid]
   | _ => [])

/-- All `Input` and `PoolId` handles referenced by an M6 call at entry. -/
def usesHandleM6 (c : CallM6) : List DropM6 :=
  (match receiverAccessM6 c with
   | .none => []
   | .shared iid | .exclusive iid => [.input iid]) ++
  (match poolAccessM6 c with
   | .none => []
   | .shared pid | .exclusive pid => [.pool pid])

/-- Any `Input` receiver or exclusively moved `PoolId` of an M6 call that left unwound is not used by any
later M6 public call (`usesHandleM6`), and a retired `PoolId` is not subsequently dropped via
`dropPublic (.pool pid)`. Unwound `cloneCheckers` borrows retire nothing and
remain reusable; existing input-drop semantics are unchanged. -/
def NoReuseAfterUnwindM6 {p : Nat} (log : List (Label m6ABI p)) : Prop :=
  ∀ pre l post, log = pre ++ l :: post →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      ∀ h ∈ retiredOnUnwindM6 c,
        ∀ l' ∈ post,
          (∀ c' args', l'.observation = .enterABI c' args' → h ∉ usesHandleM6 c') ∧
          (∀ pid, h = .pool pid → l'.observation ≠ .dropPublic (.pool pid))

/-- One process's replayed log over the M6 ABI, from a process start, running the extracted code. -/
structure ConcurrentRuntimeM6 where
  p : Nat
  code : CodeTable m6ABI
  atom : AtomicExecution p
  base : Resources code p
  now : Resources code p
  log : List (Label m6ABI p)
  replay : BoundaryReplay (m6PublicOps p) atom ([] : List _) base log now
  start : ProcessStart base HostStateM6.empty
  pinned : CodePinned code m6EntryCode
  disjoint : DisjointLivePublicM6 log
  bracketed : PublicWellBracketedM6 log
  noReuse : NoReuseAfterUnwindM6 log

/-- The `(call, return)` pairs of `log`'s returns, in order. -/
def projectLeaveReturnsM6 {p : Nat} (log : List (Label m6ABI p)) : List ((c : CallM6) × CallReturnM6 c) :=
  log.filterMap fun l =>
    match l.observation with
    | .leaveABI c _ ret _ => some ⟨c, ret⟩
    | _ => none

/-- Along one realized `BoundaryReplay` segment from `(history, r)` through `steps` to `rEnd`, every `envFile`
observation preserves `paths src` and `inodes i`. -/
inductive EnvFilePreservesStaging {code : CodeTable m6ABI} {p : Nat}
    (atom : AtomicExecution p) (src : List U8) (i : Nat) :
    List (Label m6ABI p) → Resources code p → List (Label m6ABI p) → Resources code p → Prop where
  | nil (history r) : EnvFilePreservesStaging atom src i history r ([] : List _) r
  | cons {history r l mid steps rEnd}
      (head : BoundaryStep (m6PublicOps p) atom history r l mid)
      (pres : ∀ e, l.observation = .envFile e →
        mid.cells.files.paths src = r.cells.files.paths src ∧
        mid.cells.files.inodes i = r.cells.files.inodes i)
      (tail : EnvFilePreservesStaging atom src i (history ++ [l]) mid steps rEnd) :
      EnvFilePreservesStaging atom src i history r (l :: steps) rEnd

/-- Operating-system assumption that for a relied-on snapshot write, between exclusive creation and rename, every external file operation neither changes the temporary file's contents nor redirects its path.
For a relied `writeBootstrap` activation `owner`, along one realized replay of `σ` reaching the rename state `r`
and continuing through `after ++ rest` to `σ.now`, `before` contains `owner`'s exclusive creating `fileOpen`
(`opts.createNewFlag = true`) at `src` binding `(src, iSrc)`, and every intervening `envFile` observation along that
realized segment up to `fsRename (src, dest)` preserves `paths src.bytes` and `inodes iSrc`. -/
def StagingUnmodifiedM6 (σ : ConcurrentRuntimeM6) (owner : Activation σ.p)
    (front before after rest : List (Label m6ABI σ.p))
    (src : std.path.PathBuf) (dest : std.path.Path) (ticket : Nat) (r : Resources σ.code σ.p) : Prop :=
  ∃ (preOpen mid : List (Label m6ABI σ.p)) (opts : std.fs.OpenOptions) (f : std.fs.File) (tOpen : Nat)
    (r₀ rPre : Resources σ.code σ.p) (iSrc : Nat),
    let openLabel : Label m6ABI σ.p := ⟨owner, .returnSite ⟨.fileOpen, (src, opts), .Ok f, tOpen⟩⟩
    let renameLabel : Label m6ABI σ.p := ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩
    before = preOpen ++ openLabel :: mid ∧
    opts.createNewFlag = true ∧
    BoundaryReplay (m6PublicOps σ.p) σ.atom ([] : List _) σ.base (front ++ preOpen ++ [openLabel]) r₀ ∧
    r₀.cells.files.paths src.bytes = some iSrc ∧
    EnvFilePreservesStaging σ.atom src.bytes iSrc (front ++ preOpen ++ [openLabel]) r₀ mid rPre ∧
    BoundaryStep (m6PublicOps σ.p) σ.atom (front ++ before) rPre renameLabel r ∧
    BoundaryReplay (m6PublicOps σ.p) σ.atom (front ++ before ++ [renameLabel]) r (after ++ rest) σ.now

/-- `bytes` is the content of the inode that `owner`'s last `fsRename` in `inner` bound to `dest`, read in the
files at that rename's return; `front` is the log before `inner` and `rest` is the log after `inner`. When `relied`
holds, the same `(before, after, src, ticket, r)` satisfies `StagingUnmodifiedM6` along one realized replay to `σ.now`. -/
def RenamedContentM6 (σ : ConcurrentRuntimeM6) (owner : Activation σ.p)
    (front inner rest : List (Label m6ABI σ.p))
    (dest : std.path.Path) (bytes : List UInt8) (relied : Prop) : Prop :=
  ∃ (before after : List (Label m6ABI σ.p)) (src : std.path.PathBuf) (ticket : Nat) (r : Resources σ.code σ.p)
    (i : Nat) (content : List U8),
    inner = before ++ ⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩ :: after ∧
    (∀ l ∈ after, l.activation = owner → ∀ reply, l.observation = .returnSite reply → reply.site ≠ .fsRename) ∧
    BoundaryReplay (m6PublicOps σ.p) σ.atom ([] : List _) σ.base
      (front ++ before ++ [⟨owner, .returnSite ⟨.fsRename, (src, dest), .Ok (), ticket⟩⟩]) r ∧
    r.cells.files.paths dest.bytes = some i ∧ r.cells.files.inodes i = some content ∧
    bytes = bytesOfU8List content ∧
    (relied → StagingUnmodifiedM6 σ owner front before after rest src dest ticket r)

/-- The call events `pref` are the returns of `σ.log` in order: each one's pre state is the previous post state
after the caller's drops, its entry and return are a bracketed pair of one activation in the log, its frame is
retained, and an `Ok` `writeBootstrap` returns the content its own rename bound to the destination (with external
`envFile` noninterference on its staging file from exclusive creation to rename whenever `relied k` holds). -/
def ExecToConcurrentM6 (b : BuildIdentity) (relied : Nat → Prop) (pref : List CallEventM6) (σ : ConcurrentRuntimeM6) : Prop :=
  b.kernel = extractedImage ∧
  pref.map (fun ev => (⟨ev.call, ev.ret⟩ : (c : CallM6) × CallReturnM6 c)) = projectLeaveReturnsM6 σ.log ∧
  ∀ (k : Nat) (hk : k < pref.length),
    let ev := pref[k]'hk
    ev.pre = ev.hostObs.apply (endStateM6 (pref.take k)) ∧
    ∃ (owner : Activation σ.p) (prior inner later : List (Label m6ABI σ.p))
      (args : ArgsM6 ev.call) (out : WritebackM6 ev.call args ev.ret),
      σ.log = prior ++ ⟨owner, .enterABI ev.call args⟩ ::
        (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) ∧
      (projectLeaveReturnsM6 (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner)).length = k ∧
      RetainedFrameM6 ev args out ∧
      ∀ iid path secs tc bytes, (⟨ev.call, ev.ret⟩ : EventM6) = ⟨.writeBootstrap iid path secs tc, .Ok bytes⟩ →
        RenamedContentM6 σ owner (prior ++ [⟨owner, .enterABI ev.call args⟩]) inner
          (⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) (pathOfString path) bytes (relied k)

/-! ### Pool-handle lifetime & `BoundaryReplay` lookup survival -/

private theorem m6SessionLeaveState_pools {st post : HostStateM6} {c : Call} {args : SessionArgs c}
    {ret : CallReturn c} {out : SessionWriteback c args ret}
    (h : m6SessionLeaveState st c args ret out = some post) :
    post.pools = st.pools ∧ post.nextPoolId = st.nextPoolId := by
  cases c with
  | newInput _ =>
    simp only [m6SessionLeaveState] at h
    split at h <;> cases h; exact ⟨rfl, rfl⟩
  | inspect _ _ =>
    simp only [m6SessionLeaveState, Option.some.injEq] at h; cases h; exact ⟨rfl, rfl⟩
  | checkpoint _ =>
    cases ret <;> rcases out with ⟨inp', raw⟩ <;> cases raw <;>
      simp only [m6SessionLeaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨rfl, rfl⟩)
  | commitCp _ _ | rollbackCp _ _ | strName _ _ _ | numName _ _ _ | level _ _ | node _ _
  | declare _ _ | flush _ | whnfUnder _ _ _ _ | inferUnder _ _ _ _ | defEqUnder _ _ _ _ _
  | viewOp _ _ | releaseMem _ | takeRelease _ =>
    simp only [m6SessionLeaveState, Option.some.injEq] at h; cases h; exact ⟨rfl, rfl⟩

private theorem loadLeaveState_pools {st post : HostStateM6}
    {ret : core.result.Result InputId IoError} {raw : core.result.Result parse.Input IoError}
    (h : loadLeaveState st ret raw = some post) :
    post.pools = st.pools ∧ post.nextPoolId = st.nextPoolId := by
  cases ret <;> cases raw <;> simp only [loadLeaveState] at h <;> try cases h
  all_goals (split at h <;> cases h; exact ⟨rfl, rfl⟩)

/-- Every `m6LeaveState` transition advances `nextPoolId` monotonically, preserves `pools` below
`nextPoolId` except at the `pid` moved by `bindCheckers`, and keeps all live pool IDs below
`nextPoolId`. -/
theorem m6LeaveState_pool_props {st post : HostStateM6} {c : CallM6} {args : ArgsM6 c}
    {ret : CallReturnM6 c} {out : WritebackM6 c args ret}
    (h : m6LeaveState st c args ret out = some post) :
    st.nextPoolId ≤ post.nextPoolId ∧
    ((∀ pid ch, st.pools pid = some ch → pid < st.nextPoolId) →
      ∀ pid ch, post.pools pid = some ch → pid < post.nextPoolId) ∧
    (∀ pid, pid < st.nextPoolId → (∀ iid, c ≠ .bindCheckers iid pid) →
      post.pools pid = st.pools pid) := by
  cases c with
  | session sc =>
    obtain ⟨hp, hn⟩ := m6SessionLeaveState_pools h
    exact ⟨hn ▸ Nat.le_refl _, fun hlt pid ch hch => hn ▸ hlt pid ch (hp ▸ hch),
      fun _ _ _ => congrFun hp _⟩
  | newRoot _ | thaw _ _ =>
    simp only [m6LeaveState] at h; split at h <;> cases h
    exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
  | nameNativeModule _ _ _ | enterRootView _ _ _ _ _ | rollbackModuleArtifact _ _ =>
    simp only [m6LeaveState, Option.some.injEq] at h; cases h
    exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
  | beginModuleArtifact _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp only [m6LeaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | commitModuleArtifact _ _ _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp only [m6LeaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | importModuleArtifact _ _ _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp only [m6LeaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | writeBootstrap _ _ _ _ =>
    cases ret <;> cases out <;> simp only [m6LeaveState] at h <;> try cases h
    · exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
    · split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
  | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ =>
    obtain ⟨hp, hn⟩ := loadLeaveState_pools h
    exact ⟨hn ▸ Nat.le_refl _, fun hlt pid ch hch => hn ▸ hlt pid ch (hp ▸ hch),
      fun _ _ _ => congrFun hp _⟩
  | freeze _ =>
    cases ret <;> cases out <;> simp only [m6LeaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | checkerPool _ | cloneCheckers _ =>
    simp only [m6LeaveState] at h; split at h <;> cases h
    refine ⟨Nat.le_succ _, fun hlt pid ch hch => ?_, fun pid hlt _ => ?_⟩
    · simp only [HostStateM6.allocPool, setFnM6] at hch ⊢
      by_cases heq : pid = st.nextPoolId
      · subst heq; exact Nat.lt_succ_self _
      · simp only [heq, ↓reduceIte] at hch
        exact Nat.lt_succ_of_lt (hlt pid ch hch)
    · have hne : pid ≠ st.nextPoolId := Nat.ne_of_lt hlt
      simp only [HostStateM6.allocPool, setFnM6, hne, ↓reduceIte]
  | bindCheckers iid pid0 =>
    cases ret
    simp only [m6LeaveState, Option.some.injEq] at h; cases h
    refine ⟨Nat.le_refl _, fun hlt pid ch hch => ?_, fun pid _ hne => ?_⟩
    · simp only [HostStateM6.dropPool, HostStateM6.updateInput, setFnM6] at hch
      by_cases heq : pid = pid0
      · simp only [heq, ↓reduceIte] at hch; cases hch
      · simp only [heq, ↓reduceIte] at hch; exact hlt pid ch hch
    · have hne' : pid ≠ pid0 := fun heq => hne iid (heq ▸ rfl)
      simp only [HostStateM6.dropPool, HostStateM6.updateInput, setFnM6, hne', ↓reduceIte]

/-- Along any `BoundaryStep` of `m6PublicOps`, `nextPoolId` is monotonic and all live pool IDs stay
strictly below `nextPoolId`. -/
theorem boundaryStep_pools_lt_nextPoolId {code : CodeTable m6ABI} {p : Nat}
    {atom : AtomicExecution p} {history : List (Label m6ABI p)}
    {s t : Resources code p} {l : Label m6ABI p}
    (step : BoundaryStep (m6PublicOps p) atom history s l t) :
    s.public.nextPoolId ≤ t.public.nextPoolId ∧
    ((∀ pid ch, s.public.pools pid = some ch → pid < s.public.nextPoolId) →
      ∀ pid ch, t.public.pools pid = some ch → pid < t.public.nextPoolId) := by
  have hp := step.publicEffect
  unfold PublicStep at hp
  cases hobs : l.observation with
  | enterABI c args =>
    rw [hobs] at hp
    obtain ⟨_, _, he⟩ := hp
    simp only [m6PublicOps] at he
    split at he
    · rw [← Option.some.inj he]; exact ⟨Nat.le_refl _, fun hlt => hlt⟩
    · cases he
  | leaveABI c args ret out =>
    rw [hobs] at hp
    have hprops := m6LeaveState_pool_props hp
    exact ⟨hprops.1, hprops.2.1⟩
  | dropPublic d =>
    rw [hobs] at hp
    simp only [m6PublicOps] at hp
    cases d with
    | pool pid0 =>
      simp only at hp
      split at hp
      · rw [← Option.some.inj hp]
        refine ⟨Nat.le_refl _, fun hlt pid ch hch => ?_⟩
        simp only [HostStateM6.dropPool, setFnM6] at hch
        by_cases heq : pid = pid0
        · simp only [heq, ↓reduceIte] at hch; cases hch
        · simp only [heq, ↓reduceIte] at hch; exact hlt pid ch hch
      · cases hp
    | input _ | token _ | modToken _ | frozen _ =>
      rw [← Option.some.inj hp]; exact ⟨Nat.le_refl _, fun hlt => hlt⟩
  | _ =>
    rw [hobs] at hp; rw [hp]
    exact ⟨Nat.le_refl _, fun hlt => hlt⟩

/-- Along any `BoundaryReplay` segment, `nextPoolId` is monotonic and live pool IDs stay `< nextPoolId`. -/
theorem boundaryReplay_pools_lt_nextPoolId {code : CodeTable m6ABI} {p : Nat}
    {atom : AtomicExecution p} {history steps : List (Label m6ABI p)} {s t : Resources code p}
    (run : BoundaryReplay (m6PublicOps p) atom history s steps t) :
    s.public.nextPoolId ≤ t.public.nextPoolId ∧
    ((∀ pid ch, s.public.pools pid = some ch → pid < s.public.nextPoolId) →
      ∀ pid ch, t.public.pools pid = some ch → pid < t.public.nextPoolId) := by
  induction run with
  | nil => exact ⟨Nat.le_refl _, fun hlt => hlt⟩
  | cons head _ ih =>
    have h1 := boundaryStep_pools_lt_nextPoolId head
    exact ⟨Nat.le_trans h1.1 ih.1, fun hlt => ih.2 (h1.2 hlt)⟩

/-- From `ProcessStart base HostStateM6.empty`, every reachable `BoundaryReplay` state has every live
pool ID strictly below `nextPoolId`. -/
theorem boundaryReplay_start_pools_lt_nextPoolId {code : CodeTable m6ABI} {p : Nat}
    {atom : AtomicExecution p} {base r : Resources code p} {steps : List (Label m6ABI p)}
    (hstart : ProcessStart base HostStateM6.empty)
    (run : BoundaryReplay (m6PublicOps p) atom ([] : List _) base steps r) :
    ∀ pid ch, r.public.pools pid = some ch → pid < r.public.nextPoolId := by
  refine (boundaryReplay_pools_lt_nextPoolId run).2 fun pid ch hch => ?_
  rw [hstart.public] at hch; cases hch

private theorem openPublicPool_foldl_mem {p : Nat}
    (init : List (Activation p × PoolAccess)) (seg : List (Label m6ABI p))
    (act : Activation p) (pa : PoolAccess)
    (hinit : (act, pa) ∈ init)
    (hseg : ∀ l' ∈ seg, l'.activation = act → l'.isABI = false) :
    (act, pa) ∈ seg.foldl openPublicPoolStepM6 init := by
  induction seg generalizing init with
  | nil => exact hinit
  | cons l rest ih =>
    apply ih
    · simp only [openPublicPoolStepM6]
      cases hobs : l.observation with
      | enterABI c args => exact List.mem_cons_of_mem _ hinit
      | leaveABI c args ret out =>
        have hne : act ≠ l.activation := by
          intro heq
          have hf := hseg l (List.mem_cons_self) heq.symm
          rw [Label.isABI, hobs] at hf; cases hf
        exact List.mem_filter.mpr ⟨hinit, decide_eq_true hne⟩
      | leaveUnwoundABI c args =>
        have hne : act ≠ l.activation := by
          intro heq
          have hf := hseg l (List.mem_cons_self) heq.symm
          rw [Label.isABI, hobs] at hf; cases hf
        exact List.mem_filter.mpr ⟨hinit, decide_eq_true hne⟩
      | _ => exact hinit
    · intro l' hl' hact
      exact hseg l' (List.mem_cons_of_mem _ hl') hact

/-- After `⟨act, .enterABI c args⟩`, `(act, poolAccessM6 c)` remains in `OpenPublicPoolM6` across any
suffix `seg` containing no ABI label of `act`. -/
theorem openPublicPool_mem_after_enter {p : Nat}
    (prior seg : List (Label m6ABI p)) (act : Activation p) (c : CallM6) (args : ArgsM6 c)
    (hseg : ∀ l' ∈ seg, l'.activation = act → l'.isABI = false) :
    (act, poolAccessM6 c) ∈ OpenPublicPoolM6 (prior ++ ⟨act, .enterABI c args⟩ :: seg) := by
  simp only [OpenPublicPoolM6, List.foldl_append, List.foldl_cons, openPublicPoolStepM6]
  exact openPublicPool_foldl_mem _ seg act (poolAccessM6 c) List.mem_cons_self hseg

/-- Pool-lookup survival along `BoundaryReplay` directly from `σ.replay`, `σ.start`, `σ.disjoint`,
and `σ.bracketed` (independently of `ExecToConcurrentM6`'s `RetainedFrameM6` conjunct): for any
bracketed `cloneCheckers pid` or `bindCheckers iid pid` span whose entry resolves `pools pid = some ch`,
the exact same `pools pid = some ch` (and `pid < nextPoolId`) holds at the pre-leave state. -/
theorem concurrentRuntimeM6_pool_lookup_survives (σ : ConcurrentRuntimeM6)
    {owner : Activation σ.p} {c : CallM6} {args : ArgsM6 c} {ret : CallReturnM6 c}
    {out : WritebackM6 c args ret}
    {prior inner later : List (Label m6ABI σ.p)}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hinner : ∀ l' ∈ inner, l'.activation = owner → l'.isABI = false)
    {rEnter rLeave : Resources σ.code σ.p}
    (hFront : BoundaryReplay (m6PublicOps σ.p) σ.atom ([] : List _) σ.base prior rEnter)
    (hMid : BoundaryReplay (m6PublicOps σ.p) σ.atom (prior ++ [⟨owner, .enterABI c args⟩])
      rEnter inner rLeave)
    {pid : PoolId} {ch : parse.checkers.Checkers}
    (hacc : poolAccessM6 c = .shared pid ∨ poolAccessM6 c = .exclusive pid)
    (hlookup : rEnter.public.pools pid = some ch) :
    rLeave.public.pools pid = some ch ∧ pid < rLeave.public.nextPoolId := by
  have hltEnter : pid < rEnter.public.nextPoolId :=
    boundaryReplay_start_pools_lt_nextPoolId σ.start hFront pid ch hlookup
  -- Walk `hMid` maintaining `pid < s.public.nextPoolId` and `s.public.pools pid = some ch`.
  suffices hwalk : ∀ (hist v : List (Label m6ABI σ.p)) (rCur : Resources σ.code σ.p),
      BoundaryReplay (m6PublicOps σ.p) σ.atom hist rCur v rLeave →
      ∀ u, hist = prior ++ ⟨owner, .enterABI c args⟩ :: u →
      inner = u ++ v →
      rCur.public.pools pid = some ch →
      pid < rCur.public.nextPoolId →
      rLeave.public.pools pid = some ch ∧ pid < rLeave.public.nextPoolId by
    exact hwalk _ inner rEnter (by simpa using hMid) ([] : List _) rfl rfl hlookup hltEnter
  intro hist v rCur hrem
  clear hMid
  induction hrem with
  | nil => intro u _ _ hcur hltCur; exact ⟨hcur, hltCur⟩
  | @cons hist r0 l r1 rest _ step _ ih =>
    intro u hhist hsplit hcur hltCur
    -- Here `hist = prior ++ ⟨owner, .enterABI c args⟩ :: u`, `inner = u ++ l :: rest`.
    have hprefL : hist ++ [l] <+: σ.log := by
      refine ⟨rest ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
      simp [hlog, hhist, hsplit, List.append_assoc]
    have hownerOpen : (owner, poolAccessM6 c) ∈ OpenPublicPoolM6 hist := by
      rw [hhist]
      apply openPublicPool_mem_after_enter prior u owner c args
      intro l' hl' hact
      exact hinner l' (hsplit ▸ List.mem_append_left _ hl') hact
    have hstepNext := (boundaryStep_pools_lt_nextPoolId step).1
    have hlt1 : pid < r1.public.nextPoolId := Nat.lt_of_lt_of_le hltCur hstepNext
    have hpres : r1.public.pools pid = some ch := by
      have hp := step.publicEffect
      unfold PublicStep at hp
      cases hobs : l.observation with
      | enterABI c' args' =>
        rw [hobs] at hp; obtain ⟨_, _, he⟩ := hp
        simp only [m6PublicOps] at he
        split at he
        · rw [← Option.some.inj he]; exact hcur
        · cases he
      | dropPublic d =>
        rw [hobs] at hp; simp only [m6PublicOps] at hp
        cases d with
        | pool pid' =>
          by_cases heq : pid' = pid
          · subst heq
            have hdisj := σ.disjoint.2.2 hist l hprefL pid' hobs owner
            rcases hacc with hs | he
            · rw [hs] at hownerOpen; exact absurd hownerOpen hdisj.2
            · rw [he] at hownerOpen; exact absurd hownerOpen hdisj.1
          · simp only at hp
            split at hp
            · rw [← Option.some.inj hp]
              simp only [HostStateM6.dropPool, setFnM6, Ne.symm heq, ↓reduceIte]
              exact hcur
            · cases hp
        | input _ | token _ | modToken _ | frozen _ =>
          rw [← Option.some.inj hp]; exact hcur
      | leaveABI c' args' ret' out' =>
        rw [hobs] at hp
        have hprops := m6LeaveState_pool_props hp
        by_cases hbind : ∃ iid', c' = .bindCheckers iid' pid
        · exfalso
          obtain ⟨iid', rfl⟩ := hbind
          have hneOwner : l.activation ≠ owner := by
            intro heq
            have hf := hinner l (hsplit ▸ List.mem_append_right _ List.mem_cons_self) heq
            rw [Label.isABI, hobs] at hf; cases hf
          obtain ⟨_, prior', inner', hhistEq, hinner'⟩ := σ.bracketed.1 hist l hprefL _ args' ret' out' hobs
          rw [hhist] at hhistEq
          -- Compare the position of `l`'s `enterABI` in `hist = prior ++ ⟨owner, .enterABI c args⟩ :: u`.
          rcases List.append_eq_append_iff.mp hhistEq with ⟨mid, hprior'Eq, hmid⟩ | ⟨mid, hpriorEq, hmid⟩
          · -- `prior' = prior ++ mid` and `⟨owner, .enterABI c args⟩ :: u = mid ++ ⟨l.activation, ...⟩ :: inner'`
            cases mid with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hmid
              exact absurd (congrArg Label.activation hmid.1.symm) hneOwner
            | cons x mid' =>
              simp only [List.cons_append, List.cons.injEq] at hmid
              obtain ⟨rfl, huSplit⟩ := hmid
              have hownerOpenAtAct : (owner, poolAccessM6 c) ∈ OpenPublicPoolM6 prior' := by
                rw [hprior'Eq]
                exact openPublicPool_mem_after_enter prior mid' owner c args
                  fun l'' hl'' hact'' => hinner l''
                    (hsplit ▸ List.mem_append_left _ (huSplit ▸ List.mem_append_left _ hl'')) hact''
              have hprefAct : prior' ++ [⟨l.activation, .enterABI (.bindCheckers iid' pid) args'⟩] <+: σ.log := by
                refine ⟨inner' ++ l :: (rest ++ ⟨owner, .leaveABI c args ret out⟩ :: later), ?_⟩
                have h1 : hist ++ l :: (rest ++ ⟨owner, .leaveABI c args ret out⟩ :: later) = σ.log := by
                  simp [hlog, hhist, hsplit, List.append_assoc]
                rw [← h1, hhist, hhistEq]; simp [List.append_assoc]
              have hdisjAct := (σ.disjoint.1 prior' ⟨l.activation, .enterABI (.bindCheckers iid' pid) args'⟩
                hprefAct (.bindCheckers iid' pid) args' rfl).2.2
              simp only [poolAccessM6] at hdisjAct
              rcases hacc with hs | he
              · rw [hs] at hownerOpenAtAct; exact (hdisjAct owner).2 hownerOpenAtAct
              · rw [he] at hownerOpenAtAct; exact (hdisjAct owner).1 hownerOpenAtAct
          · -- `prior = prior' ++ mid` and `⟨l.activation, ...⟩ :: inner' = mid ++ ⟨owner, .enterABI c args⟩ :: u`
            cases mid with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hmid
              exact absurd (congrArg Label.activation hmid.1) hneOwner
            | cons x mid' =>
              simp only [List.cons_append, List.cons.injEq] at hmid
              obtain ⟨rfl, hinner'Eq⟩ := hmid
              have hactOpenAtOwner : (l.activation, .exclusive pid) ∈ OpenPublicPoolM6 prior := by
                rw [hpriorEq]
                exact openPublicPool_mem_after_enter prior' mid' l.activation (.bindCheckers iid' pid) args'
                  fun l'' hl'' hact'' => hinner' l'' (hinner'Eq ▸ List.mem_append_left _ hl'') hact''
              have hprefOwner : prior ++ [⟨owner, .enterABI c args⟩] <+: σ.log := by
                refine ⟨inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
                simp [hlog, List.append_assoc]
              have hdisjOwner := (σ.disjoint.1 prior ⟨owner, .enterABI c args⟩ hprefOwner c args rfl).2.2
              rcases hacc with hs | he
              · rw [hs] at hdisjOwner; exact hdisjOwner l.activation hactOpenAtOwner
              · rw [he] at hdisjOwner; exact (hdisjOwner l.activation).1 hactOpenAtOwner
        · rw [hprops.2.2 pid hltCur fun iid' heq => hbind ⟨iid', heq⟩, hcur]
      | _ =>
        rw [hobs] at hp; rw [hp]; exact hcur
    have hsplit' : inner = (u ++ [l]) ++ rest := by simpa [List.append_assoc] using hsplit
    exact ih (u ++ [l]) (by simp [hhist, List.append_assoc]) hsplit' hpres hlt1

end Layered.Stateful
