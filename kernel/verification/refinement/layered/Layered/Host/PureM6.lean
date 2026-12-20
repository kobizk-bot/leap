import LeapRefinement.Statement.PureHost
import Layered.Stateful.DagTypes
import Layered.Stateful.DagHost

/-!
# Multi-process simple host (`Layered/Host/PureM6.lean`)

Instantiates the simple host's rules (`Leap.Statement.SimpleReplies`, `PureSite`) for the multi-process
call alphabet (`CallM6`), defining `SimpleStateM6`, `PureM6Program`, `SimpleStepM6`, `SimpleHost.RunsM6Of`,
and `SimpleSystem.RunsOf` (pairing per-process simple runs with `DagWiring`).
-/

namespace Layered.Host

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.EndStatement Leap.Statement Layered.Stateful

/-! ### Multi-process simple state -/

/-- Live public handles of one multi-process kernel session on the simple host.
Checkpoint draws are tracked by `Draws` in `SimpleReplies`. -/
structure SimpleStateM6 where
  inputs : InputId → Option parse.Input
  nextInputId : InputId
  tokens : TokenId → Option parse.transaction.Checkpoint
  nextTokenEvent : Nat
  modTokens : MultiProcess.ModuleTokenId → Option parse.artifact.ModuleCheckpoint
  nextModToken : MultiProcess.ModuleTokenId
  frozens : MultiProcess.FrozenId → Option (alloc.sync.Arc snapshot.thaw.Frozen)
  nextFrozenId : MultiProcess.FrozenId
  pools : MultiProcess.PoolId → Option parse.checkers.Checkers
  nextPoolId : MultiProcess.PoolId

def SimpleStateM6.empty : SimpleStateM6 where
  inputs := fun _ => none
  nextInputId := 0
  tokens := fun _ => none
  nextTokenEvent := 0
  modTokens := fun _ => none
  nextModToken := 0
  frozens := fun _ => none
  nextFrozenId := 0
  pools := fun _ => none
  nextPoolId := 0

/-- Between consecutive calls, the caller may drop any subset of its live handles. A frozen handle keeps the
identity of the `freeze` that returned it: every clone of it is the same id, which stays live while any clone does. -/
def SimpleStateM6.AfterCallerOps (st pre : SimpleStateM6) : Prop :=
  pre.nextInputId = st.nextInputId ∧
  pre.nextTokenEvent = st.nextTokenEvent ∧
  pre.nextModToken = st.nextModToken ∧
  pre.nextFrozenId = st.nextFrozenId ∧
  pre.nextPoolId = st.nextPoolId ∧
  (∀ i inp, pre.inputs i = some inp → st.inputs i = some inp) ∧
  (∀ t cp, pre.tokens t = some cp → st.tokens t = some cp) ∧
  (∀ m mcp, pre.modTokens m = some mcp → st.modTokens m = some mcp) ∧
  (∀ f fr, pre.frozens f = some fr → st.frozens f = some fr) ∧
  (∀ p ch, pre.pools p = some ch → st.pools p = some ch)

def SimpleStateM6.toSession (st : SimpleStateM6) : SimpleState where
  inputs := st.inputs
  nextInputId := st.nextInputId
  tokens := st.tokens
  nextTokenEvent := st.nextTokenEvent

def SimpleStateM6.withSession (st : SimpleStateM6) (s : SimpleState) : SimpleStateM6 :=
  { st with
    inputs := s.inputs
    nextInputId := s.nextInputId
    tokens := s.tokens
    nextTokenEvent := s.nextTokenEvent }

def SimpleStateM6.allocInput (st : SimpleStateM6) (inp : parse.Input) : SimpleStateM6 :=
  { st with
    inputs := MultiProcess.setFn st.inputs st.nextInputId (some inp)
    nextInputId := st.nextInputId + 1 }

def SimpleStateM6.updateInput (st : SimpleStateM6) (iid : InputId) (inp : parse.Input) : SimpleStateM6 :=
  { st with inputs := MultiProcess.setFn st.inputs iid (some inp) }

def SimpleStateM6.dropInput (st : SimpleStateM6) (iid : InputId) : SimpleStateM6 :=
  { st with inputs := MultiProcess.setFn st.inputs iid none }

def SimpleStateM6.allocModToken (st : SimpleStateM6) (cp : parse.artifact.ModuleCheckpoint) :
    SimpleStateM6 :=
  { st with
    modTokens := MultiProcess.setFn st.modTokens st.nextModToken (some cp)
    nextModToken := st.nextModToken + 1 }

def SimpleStateM6.dropModToken (st : SimpleStateM6) (cp : MultiProcess.ModuleTokenId) : SimpleStateM6 :=
  { st with modTokens := MultiProcess.setFn st.modTokens cp none }

def SimpleStateM6.allocFrozen (st : SimpleStateM6) (fr : alloc.sync.Arc snapshot.thaw.Frozen) :
    SimpleStateM6 :=
  { st with
    frozens := MultiProcess.setFn st.frozens st.nextFrozenId (some fr)
    nextFrozenId := st.nextFrozenId + 1 }

def SimpleStateM6.allocPool (st : SimpleStateM6) (c : parse.checkers.Checkers) : SimpleStateM6 :=
  { st with
    pools := MultiProcess.setFn st.pools st.nextPoolId (some c)
    nextPoolId := st.nextPoolId + 1 }

def SimpleStateM6.dropPool (st : SimpleStateM6) (pid : MultiProcess.PoolId) : SimpleStateM6 :=
  { st with pools := MultiProcess.setFn st.pools pid none }

/-! ### M6 entry arguments, writebacks, and leave states -/

/-- Resolved entry arguments for each `CallM6`. For `loadBootstrapMapped*`, carries the caller's
`Backing` whose `AsRef<[u8]>` slice equals the event's `bytes` (`Module.BackingBytes`). -/
def SimpleArgsM6 : MultiProcess.Call → Type 1
  | .session c => PLift (SimpleArgs c)
  | .newRoot _ => PUnit
  | .nameNativeModule _ _ nm => PLift (Subtype (fun _ : parse.Input => nm.toUTF8.size ≤ Usize.max))
  | .registerUnexposedDefs _ _ names => PLift (Subtype (fun _ : parse.Input => names.length ≤ Usize.max))
  | .enterRootView _ _ nm imports mask _ exposed =>
      PLift (Subtype (fun _ : parse.Input =>
        nm.toUTF8.size ≤ Usize.max ∧ imports.length ≤ Usize.max ∧ mask.length ≤ Usize.max ∧ exposed.length ≤ Usize.max))
  | .beginModuleArtifact _ arg =>
      PLift (parse.Input × Subtype (fun raw : parse.artifact.Module => arg.AtABI raw))
  | .commitModuleArtifact _ _ arg _ =>
      PLift (parse.Input × parse.artifact.ModuleCheckpoint ×
        Subtype (fun raw : parse.artifact.Module => arg.AtABI raw))
  | .rollbackModuleArtifact _ _ => PLift (parse.Input × parse.artifact.ModuleCheckpoint)
  | .importModuleArtifact _ arg bytes _ =>
      PLift (parse.Input × Subtype (fun raw : parse.artifact.Module => arg.AtABI raw) ×
        PLift (bytes.length ≤ Usize.max))
  | .writeBootstrap _ _ secs _ =>
      PLift (parse.Input × PLift (secs.length ≤ Usize.max))
  | .loadBootstrapMapped bytes secs _ _ =>
      Subtype (fun b : Leap.Statement.MultiProcess.Backing => Layered.Stateful.BackingBytes b bytes) × PLift (secs.length ≤ Usize.max)
  | .loadBootstrapMappedRoot bytes secs _ _ =>
      Subtype (fun b : Leap.Statement.MultiProcess.Backing => Layered.Stateful.BackingBytes b bytes) × PLift (secs.length ≤ Usize.max)
  | .freeze _ => PLift parse.Input
  | .thaw _ _ => PLift (alloc.sync.Arc snapshot.thaw.Frozen)
  | .checkerPool _ => PUnit
  | .cloneCheckers _ => PLift parse.checkers.Checkers
  | .bindCheckers _ _ => PLift (parse.Input × parse.checkers.Checkers)

/-- Raw output type of the extracted `Kernel.Funs` entry function for each `CallM6`. -/
def SimpleOutputM6 : MultiProcess.Call → Type
  | .session c => SimpleOutput c
  | .newRoot _ => parse.Input
  | .nameNativeModule .. => core.result.Result Unit KernelError × parse.Input
  | .registerUnexposedDefs .. => core.result.Result Unit KernelError × parse.Input
  | .enterRootView .. => core.result.Result Unit KernelError × parse.Input
  | .beginModuleArtifact .. => core.result.Result parse.artifact.ModuleCheckpoint KernelError × parse.Input
  | .commitModuleArtifact .. => core.result.Result parse.artifact.Section KernelError × parse.Input
  | .rollbackModuleArtifact .. => core.result.Result Unit KernelError × parse.Input
  | .importModuleArtifact .. =>
      core.result.Result parse.artifact.manifest.Provenance KernelError × parse.Input
  | .writeBootstrap .. => core.result.Result Unit MultiProcess.IoError
  | .loadBootstrapMapped .. => core.result.Result parse.Input MultiProcess.IoError
  | .loadBootstrapMappedRoot .. => core.result.Result parse.Input MultiProcess.IoError
  | .freeze _ => core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen) (MultiProcess.IoError × parse.Input)
  | .thaw .. => parse.Input
  | .checkerPool _ | .cloneCheckers _ => parse.checkers.Checkers
  | .bindCheckers .. => parse.Input

/-- Writeback produced by a `CallM6` alongside its public return value. -/
def SimpleWritebackM6 (c : MultiProcess.Call) (args : SimpleArgsM6 c) (ret : MultiProcess.CallReturn c) : Type :=
  match c with
  | .session c => SimpleWriteback c args.down ret
  | .newRoot _ => parse.Input
  | .nameNativeModule .. | .registerUnexposedDefs .. | .enterRootView .. | .rollbackModuleArtifact .. => parse.Input
  | .beginModuleArtifact .. =>
      parse.Input × core.result.Result parse.artifact.ModuleCheckpoint KernelError
  | .commitModuleArtifact .. =>
      parse.Input × core.result.Result parse.artifact.Section KernelError
  | .importModuleArtifact .. =>
      parse.Input × core.result.Result parse.artifact.manifest.Provenance KernelError
  | .writeBootstrap .. => core.result.Result Unit MultiProcess.IoError
  | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. => core.result.Result parse.Input MultiProcess.IoError
  | .freeze _ => core.result.Result (alloc.sync.Arc snapshot.thaw.Frozen) (MultiProcess.IoError × parse.Input)
  | .thaw .. | .bindCheckers .. => parse.Input
  | .checkerPool _ | .cloneCheckers _ => parse.checkers.Checkers

def simplePackM6 : (c : MultiProcess.Call) → (args : SimpleArgsM6 c) → (ret : MultiProcess.CallReturn c) →
    SimpleWritebackM6 c args ret → SimpleOutputM6 c
  | .session c, args, ret, out => simplePack c args.down ret out
  | .newRoot _, _, _, inp' => inp'
  | .nameNativeModule .., _, ret, inp' => (ret, inp')
  | .registerUnexposedDefs .., _, ret, inp' => (ret, inp')
  | .enterRootView .., _, ret, inp' => (ret, inp')
  | .beginModuleArtifact .., _, _, (inp', raw) => (raw, inp')
  | .commitModuleArtifact .., _, _, (inp', raw) => (raw, inp')
  | .rollbackModuleArtifact .., _, ret, inp' => (ret, inp')
  | .importModuleArtifact .., _, _, (inp', raw) => (raw, inp')
  | .writeBootstrap .., _, _, raw => raw
  | .loadBootstrapMapped .., _, _, raw => raw
  | .loadBootstrapMappedRoot .., _, _, raw => raw
  | .freeze _, _, _, raw => raw
  | .thaw .., _, _, inp' => inp'
  | .checkerPool _, _, _, c => c
  | .cloneCheckers _, _, _, c => c
  | .bindCheckers .., _, _, inp' => inp'

/-- The extracted `Kernel.Funs` entry function for each `CallM6`. -/
noncomputable def m6SourceCall : (c : MultiProcess.Call) → SimpleArgsM6 c → Result (SimpleOutputM6 c)
  | .session c, args => sessionSourceCall c args.down
  | .newRoot threads, _ => parse.Input.new_root threads
  | .nameNativeModule _ idx nm, args =>
      parse.views.Input.name_native_module args.down.val idx (stringToStr nm args.down.property)
  | .registerUnexposedDefs _ idx names, args =>
      parse.views.Input.register_unexposed_defs args.down.val idx (Leap.Statement.MultiProcess.abiSlice names args.down.property)
  | .enterRootView _ idx nm imports mask exposeAll exposed, args =>
      parse.views.Input.enter_root_view args.down.val idx
        (stringToStr nm args.down.property.1)
        (Leap.Statement.MultiProcess.abiSlice imports args.down.property.2.1)
        (Leap.Statement.MultiProcess.abiSlice mask args.down.property.2.2.1) exposeAll (Leap.Statement.MultiProcess.abiSlice exposed args.down.property.2.2.2)
  | .beginModuleArtifact _ _, args =>
      parse.artifact.Input.begin_module_artifact args.down.1 args.down.2.val
  | .commitModuleArtifact _ _ _ prov, args =>
      parse.artifact.io.Input.commit_module_artifact args.down.1 args.down.2.1 args.down.2.2.val
        (MultiProcess.abiProvenance prov)
  | .rollbackModuleArtifact _ _, args =>
      parse.artifact.Input.rollback_module_artifact args.down.1 args.down.2
  | .importModuleArtifact _ _ bytes hash, args =>
      parse.artifact.io.Input.import_module_artifact args.down.1 args.down.2.1.val
        (Leap.Statement.MultiProcess.abiBytes bytes args.down.2.2.down) (Leap.Statement.MultiProcess.abiDigest hash)
  | .writeBootstrap _ path secs tc, args =>
      snapshot.write_bootstrap args.down.1 (MultiProcess.pathOfString path) (MultiProcess.abiSections secs args.down.2.down)
        (Leap.Statement.MultiProcess.abiDigest tc)
  | .loadBootstrapMapped _ secs tc threads, args =>
      snapshot.load_bootstrap_mapped args.1.val (MultiProcess.abiSections secs args.2.down) (Leap.Statement.MultiProcess.abiDigest tc) threads
  | .loadBootstrapMappedRoot _ secs tc threads, args =>
      snapshot.load_bootstrap_mapped_root args.1.val (MultiProcess.abiSections secs args.2.down) (Leap.Statement.MultiProcess.abiDigest tc) threads
  | .freeze _, args => snapshot.thaw.freeze args.down
  | .thaw _ threads, args => snapshot.thaw.thaw' args.down threads
  | .checkerPool nm, _ => parse.checkers.pool nm
  | .cloneCheckers _, args => parse.checkers.Checkers.Insts.CoreCloneClone.clone args.down
  | .bindCheckers _ _, args => parse.Input.bind_checkers args.down.1 args.down.2

/-- `args` are the resolved operands of `c` in `st`. -/
def simpleArgsAtM6 (st : SimpleStateM6) : (c : MultiProcess.Call) → SimpleArgsM6 c → Prop
  | .session c, args => simpleArgsAt st.toSession c = some args.down
  | .newRoot _, _ => True
  | .nameNativeModule i .., args => st.inputs i = some args.down.val
  | .registerUnexposedDefs i .., args => st.inputs i = some args.down.val
  | .enterRootView i .., args => st.inputs i = some args.down.val
  | .beginModuleArtifact i _, args => st.inputs i = some args.down.1
  | .commitModuleArtifact i m .., args =>
      st.inputs i = some args.down.1 ∧ st.modTokens m = some args.down.2.1
  | .rollbackModuleArtifact i m, args =>
      st.inputs i = some args.down.1 ∧ st.modTokens m = some args.down.2
  | .importModuleArtifact i .., args => st.inputs i = some args.down.1
  | .writeBootstrap i .., args => st.inputs i = some args.down.1
  | .loadBootstrapMapped .., _ => True
  | .loadBootstrapMappedRoot .., _ => True
  | .freeze i, args => st.inputs i = some args.down
  | .thaw f _, args => st.frozens f = some args.down
  | .checkerPool _, _ => True
  | .cloneCheckers pid, args => st.pools pid = some args.down
  | .bindCheckers iid pid, args => st.inputs iid = some args.down.1 ∧ st.pools pid = some args.down.2

/-- Leave state for a `loadBootstrapMapped*` call. -/
noncomputable def simpleLoadLeaveState (st : SimpleStateM6)
    (ret : core.result.Result InputId MultiProcess.IoError) (raw : core.result.Result parse.Input MultiProcess.IoError) :
    Option SimpleStateM6 := by
  classical
  exact match ret, raw with
    | .Ok iid, .Ok inp' => if iid = st.nextInputId then some (st.allocInput inp') else none
    | .Err e, .Err e' => if e = e' then some st else none
    | _, _ => none

/-- Update `st` after `c` returns `ret` with writeback `out`. -/
noncomputable def simpleLeaveStateM6 (st : SimpleStateM6) :
    (c : MultiProcess.Call) → (args : SimpleArgsM6 c) → (ret : MultiProcess.CallReturn c) →
    SimpleWritebackM6 c args ret → Option SimpleStateM6 := by
  classical
  intro c args ret out
  exact match c, args, ret, out with
    | .session c, args, ret, out =>
        (simpleLeaveState st.toSession c args.down ret out).map st.withSession
    | .newRoot _, _, retId, inp' =>
        if retId = st.nextInputId then some (st.allocInput inp') else none
    | .nameNativeModule iid .., _, _, inp' | .registerUnexposedDefs iid .., _, _, inp' | .enterRootView iid .., _, _, inp' =>
        some (st.updateInput iid inp')
    | .beginModuleArtifact iid _, _, ret, (inp', raw) =>
        match ret, raw with
        | .Ok mid, .Ok mcp =>
            if mid = st.nextModToken then some ((st.updateInput iid inp').allocModToken mcp) else none
        | .Err e, .Err e' => if e = e' then some (st.updateInput iid inp') else none
        | _, _ => none
    | .commitModuleArtifact iid cp .., _, ret, (inp', raw) =>
        let post := (st.updateInput iid inp').dropModToken cp
        match ret, raw with
        | .Ok (bytes, digest), .Ok sec =>
            if bytes = MultiProcess.bytesOfU8List sec.bytes.val ∧ digest = MultiProcess.digestOfArray sec.hash then some post
            else none
        | .Err e, .Err e' => if e = e' then some post else none
        | _, _ => none
    | .rollbackModuleArtifact iid cp, _, _, inp' =>
        some ((st.updateInput iid inp').dropModToken cp)
    | .importModuleArtifact iid .., _, ret, (inp', raw) =>
        match ret, raw with
        | .Ok p, .Ok rp => if p = MultiProcess.provenanceOfRaw rp then some (st.updateInput iid inp') else none
        | .Err e, .Err e' => if e = e' then some (st.updateInput iid inp') else none
        | _, _ => none
    | .writeBootstrap .., _, ret, raw =>
        match ret, raw with
        | .Ok _, .Ok () => some st
        | .Err e, .Err e' => if e = e' then some st else none
        | _, _ => none
    | .loadBootstrapMapped .., _, ret, raw => simpleLoadLeaveState st ret raw
    | .loadBootstrapMappedRoot .., _, ret, raw => simpleLoadLeaveState st ret raw
    | .freeze iid, _, ret, raw =>
        match ret, raw with
        | .Ok fid, .Ok fr =>
            if fid = st.nextFrozenId then some ((st.dropInput iid).allocFrozen fr) else none
        | .Err e, .Err (e', inp') => if e = e' then some (st.updateInput iid inp') else none
        | _, _ => none
    | .thaw .., _, retId, inp' =>
        if retId = st.nextInputId then some (st.allocInput inp') else none
    | .checkerPool _, _, retId, c =>
        if retId = st.nextPoolId then some (st.allocPool c) else none
    | .cloneCheckers _, _, retId, c =>
        if retId = st.nextPoolId then some (st.allocPool c) else none
    | .bindCheckers iid pid, _, (), inp' =>
        some ((st.updateInput iid inp').dropPool pid)

/-- The bytes a successful `writeBootstrap` event reports as published. -/
def _root_.Leap.Statement.MultiProcess.Event.published : MultiProcess.Event → Option (List U8)
  | ⟨.writeBootstrap .., .Ok bytes⟩ => some (bytes.map MultiProcess.u8OfUInt8)
  | _ => none

/-- The pure program of the multi-process call interface: the pure core of each call's entry function and the
recursively run cores. `SimpleHost.RunsM6Of` and `SimpleSystem.RunsOf` are stated for the generated program. -/
structure PureM6Program where
  closures : PureClosures
  entry : (c : MultiProcess.Call) → SimpleArgsM6 c → Core pureSignature (SimpleOutputM6 c)
  entry_recovers : ∀ c args, Recovers pureSourceCall (m6SourceCall c args) (entry c args)

/-- One multi-process call step on the simple host. `relied` says whether a successful load reads this event's
published bytes: only then must they be what the call wrote to its staging file. A `writeBootstrap` event that is
not relied on (or returns `Err`, so `ev.published = none`) has no external staging-file preservation hypothesis in
`RunsM6` and leaves the process's `SimpleStateM6` and `Draws` unchanged (`writeBootstrapUnrelied`). -/
inductive SimpleStepM6 (prog : PureM6Program) (relied : Prop)
    (draws : Draws) (pre : SimpleStateM6) (ev : MultiProcess.Event) (post : SimpleStateM6) (draws' : Draws) : Prop
  | intro (args : SimpleArgsM6 ev.call) (q : Cursor pureSignature) (out : SimpleWritebackM6 ev.call args ev.ret)
      (staged' : Option Sink) (published : Option (List U8)) :
      simpleArgsAtM6 pre ev.call args →
      prog.entry ev.call args q = .ok (simplePackM6 ev.call args ev.ret out, []) →
      SimpleReplies prog.closures (MultiProcess.Call.targetInput ev.call) ⟨draws, [], none, none⟩ q
        ⟨draws', [], staged', published⟩ →
      (relied → published = ev.published) →
      simpleLeaveStateM6 pre ev.call args ev.ret out = some post →
      SimpleStepM6 prog relied draws pre ev post draws'
  | writeBootstrapUnrelied (iid : InputId) (path : String) (secs : List (U32 × Model.Digest)) (tc : Model.Digest) :
      ev.call = .writeBootstrap iid path secs tc →
      (¬ relied ∨ ev.published = none) →
      pre.inputs iid ≠ none →
      (ev.published.isSome → ∃ inp, pre.inputs iid = some inp ∧ inp.transaction_failed = false ∧ inp.jobs.val = []) →
      post = pre →
      draws' = draws →
      SimpleStepM6 prog relied draws pre ev post draws'

/-- A finite sequence of M6 simple-host steps from event index `i` and `(st, draws)` along `tr`, with caller handle
drops between consecutive calls. `relied j` says whether a successful load reads event `j`'s published bytes. -/
inductive SimpleStepsM6 (prog : PureM6Program) (relied : Nat → Prop) :
    Nat → SimpleStateM6 → Draws → MultiProcess.Transcript → Prop
  | nil {i st draws} : SimpleStepsM6 prog relied i st draws List.nil
  | cons {i st pre post draws draws' ev rest} :
      SimpleStateM6.AfterCallerOps st pre →
      SimpleStepM6 prog (relied i) draws pre ev post draws' →
      SimpleStepsM6 prog relied (i + 1) post draws' rest →
      SimpleStepsM6 prog relied i st draws (ev :: rest)

/-- One process's M6 transcript on the simple host, where `relied j` marks the events whose published bytes a
successful load reads. -/
def SimpleHost.RunsM6Of (prog : PureM6Program) (relied : Nat → Prop) (tr : MultiProcess.Transcript) : Prop :=
  SimpleStepsM6 prog relied 0 SimpleStateM6.empty List.nil tr

/-- Simple runs of several processes linked by `W : DagWiring F`: each process runs on the simple host, and the writes
the wiring makes snapshot sources publish what they wrote. -/
def SimpleSystem.RunsOf (prog : PureM6Program) (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F) : Prop :=
  ∀ (k : Nat) (tr : MultiProcess.Transcript), F[k]? = some tr → SimpleHost.RunsM6Of prog (MultiProcess.UsedSnapshotWrite W k) tr

end Layered.Host
