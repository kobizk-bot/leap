module

public import Kernel
public import Model.Module.Dag
public import LeapRefinement.Statement.KernelAPI
public import LeapRefinement.Statement.BuildPremises
public import LeapRefinement.Host.Concurrent

/-!
# The multi-process kernel interface and artifact provenance

The ABI decoding helpers (`digestOfArray`, `bytesOfU8List`, `u8OfUInt8`, `blake3`, `Backing`,
`provenanceOfRaw`, `IsEqName`), the multi-process call alphabet (`Call`, `CallReturn`, `Event`,
`Transcript`, `Call.entry`, `ConsumerCallsCovered`), the per-process host state (`HostState`,
`HostObs`, `CallEvent`, `endState`), receiver and checker-pool aliasing classifications
(`receiverAccess`, `PoolAccess`, `poolAccess`), and the rank-based acyclic artifact-provenance
graph (`ArtifactProvenance`, `UsedSnapshotWrite`).
-/

@[expose] public section

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement (ReceiverAccess)

namespace Leap.Statement.MultiProcess

/-! ### ABI decoding helpers -/

/-- Convert a 32-byte Aeneas array into `Model.Digest` (`Vector UInt8 32`). -/
def digestOfArray (a : Array Std.U8 32#usize) : Model.Digest :=
  ⟨(a.val.map fun b => UInt8.ofNat b.val).toArray, by simp [a.property]⟩

/-- Convert a `List Std.U8` into `List UInt8`. -/
def bytesOfU8List (bs : List Std.U8) : List UInt8 :=
  bs.map fun b => UInt8.ofNat b.val

/-- Convert a `UInt8` into an Aeneas `Std.U8`. -/
def u8OfUInt8 (b : UInt8) : Std.U8 :=
  UScalar.ofNatCore b.toNat b.toBitVec.isLt

/-- The extraction's BLAKE3 digest, returning `Model.Digest` for every slice representable in
`Usize.max`. -/
noncomputable def blake3 (bytes : List UInt8) : Model.Digest :=
  if h : bytes.length ≤ Usize.max then
    let bs : Slice Std.U8 := Slice.from (bytes.map u8OfUInt8) (by simpa using h)
    digestOfArray (parse.artifact.io.blake3Digest bs)
  else
    Vector.replicate 32 0

/-- Immutable `Backing` trait object carrying a mapped flat-image byte slice. -/
abbrev Backing :=
  alloc.sync.Arc (Dyn (fun (_dyn : Type) => core.convert.AsRef _dyn (Slice Std.U8)))

/-- Convert an Aeneas `parse.artifact.manifest.Provenance` into `Model.Provenance`. -/
def provenanceOfRaw : parse.artifact.manifest.Provenance → Model.Provenance
  | .Source => .source
  | .StandIn => .standIn
  | .StockBootstrap => .stockBootstrap

/-- `Eq`, or a copy of it (`parse/views.rs:28, 744-747`). -/
def IsEqName (n : Model.Name) : Prop :=
  n = `Eq ∨ ∃ k : Nat, n = .num (.str `Eq "_leap_copy") k

/-! ### Multi-process handles, calls, and transcripts -/

/-- Logical identifier of an open module-artifact checkpoint token. -/
abbrev ModuleTokenId := Nat

/-- Logical identifier of an immutable in-process frozen kernel snapshot (`Arc<Frozen>`). -/
abbrev FrozenId := Nat

/-- Logical identifier of a background checking thread pool (`Checkers`). -/
abbrev PoolId := Nat

/-- Extracted Rust I/O error type (`std::io::Error`) returned by snapshot file operations. -/
abbrev IoError := core.io.error.Error

/-- A module argument at the Rust ABI boundary (`artifact/mod.rs`): `partialAxioms`
carries raw `(ownerModIdx, displayName)` handles. -/
structure AbiModuleArg where
  index : U32
  «name» : String
  toolchain : Model.Digest
  imports : List (U32 × Model.Digest)
  partialAxioms : List (U32 × U32)
  exposeAll : Bool
  exposePrivateOf : List U32

/-- Public kernel call alphabet for multi-process builds, extending single-session `Call` with
modules, root views, saved-image snapshots, freeze/thaw, and checker pools. -/
inductive Call where
  | session (c : Leap.Statement.Call)
  | newRoot (threads : NonZeroUsize)
  | nameNativeModule (iid : InputId) (modIdx : U32) («name» : String)
  | enterRootView (iid : InputId) (modIdx : U32) («name» : String)
      (imports : List U32) (partialAxioms : List (U32 × U32)) (exposeAll : Bool) (exposePrivateOf : List U32)
  | beginModuleArtifact (iid : InputId) (arg : AbiModuleArg)
  | commitModuleArtifact (iid : InputId) (cp : ModuleTokenId)
      (arg : AbiModuleArg) (prov : Model.Provenance)
  | rollbackModuleArtifact (iid : InputId) (cp : ModuleTokenId)
  | importModuleArtifact (iid : InputId) (arg : AbiModuleArg)
      (bytes : List UInt8) (hash : Model.Digest)
  | writeBootstrap (iid : InputId) (path : String)
      (sections : List (U32 × Model.Digest)) (toolchain : Model.Digest)
  | loadBootstrapMapped (bytes : List UInt8)
      (sections : List (U32 × Model.Digest)) (toolchain : Model.Digest) (threads : NonZeroUsize)
  | loadBootstrapMappedRoot (bytes : List UInt8)
      (sections : List (U32 × Model.Digest)) (toolchain : Model.Digest) (threads : NonZeroUsize)
  | freeze (iid : InputId)
  | thaw (fid : FrozenId) (threads : NonZeroUsize)
  | checkerPool («name» : String)
  | cloneCheckers (pid : PoolId)
  | bindCheckers (iid : InputId) (pid : PoolId)
  | registerUnexposedDefs (iid : InputId) (modIdx : U32) (names : List U32)

/-- Return type of each multi-process call. -/
abbrev CallReturn : Call → Type
  | .session c => Leap.Statement.CallReturn c
  | .newRoot _ => InputId
  | .nameNativeModule .. => core.result.Result Unit KernelError
  | .registerUnexposedDefs .. => core.result.Result Unit KernelError
  | .enterRootView .. => core.result.Result Unit KernelError
  | .beginModuleArtifact .. => core.result.Result ModuleTokenId KernelError
  | .commitModuleArtifact .. => core.result.Result (List UInt8 × Model.Digest) KernelError
  | .rollbackModuleArtifact .. => core.result.Result Unit KernelError
  | .importModuleArtifact .. => core.result.Result Model.Provenance KernelError
  | .writeBootstrap .. => core.result.Result (List UInt8) IoError
  | .loadBootstrapMapped .. => core.result.Result InputId IoError
  | .loadBootstrapMappedRoot .. => core.result.Result InputId IoError
  | .freeze _ => core.result.Result FrozenId IoError
  | .thaw .. => InputId
  | .checkerPool _ => PoolId
  | .cloneCheckers _ => PoolId
  | .bindCheckers .. => Unit

/-- One normally returning multi-process kernel call paired with its return value. -/
structure Event where
  call : Call
  ret : CallReturn call

/-- A return-ordered sequence of completed multi-process kernel calls for one process. -/
abbrev Transcript := List Event

/-- The ABI entry a multi-process call invokes. -/
def Call.entry : Call → AbiEntry
  | .session c => c.entry
  | .newRoot _ => .inputNewRoot
  | .nameNativeModule .. => .nameNativeModule
  | .registerUnexposedDefs .. => .registerUnexposedDefs
  | .enterRootView .. => .enterRootView
  | .beginModuleArtifact .. => .beginModuleArtifact
  | .commitModuleArtifact .. => .commitModuleArtifact
  | .rollbackModuleArtifact .. => .rollbackModuleArtifact
  | .importModuleArtifact .. => .importModuleArtifact
  | .writeBootstrap .. => .snapshotWriteBootstrap
  | .loadBootstrapMapped .. => .snapshotLoadBootstrapMapped
  | .loadBootstrapMappedRoot .. => .snapshotLoadBootstrapMappedRoot
  | .freeze _ => .snapshotFreeze
  | .thaw .. => .snapshotThaw
  | .checkerPool _ => .checkerPool
  | .cloneCheckers _ => .checkersClone
  | .bindCheckers .. => .bindCheckers

/-- Every `leap-kernel` entry point listed in either consumer inventory of build `b` is modeled by
`Call`, except the stateless ABI-fingerprint helper `snapshot::path`. -/
def ConsumerCallsCovered (b : BuildIdentity) : Prop :=
  ∀ e, e ∈ b.elaborator.inventory ∨ e ∈ b.cli.inventory →
    e = .snapshotPath ∨ ∃ c : Call, c.entry = e

/-! ### ABI marshaling helpers -/

def abiSlice {α : Type} (xs : List α) (h : xs.length ≤ Usize.max) : Slice α :=
  Slice.from xs h

def abiBytes (bs : List UInt8) (h : bs.length ≤ Usize.max) : Slice Std.U8 :=
  abiSlice (bs.map u8OfUInt8) (by simpa using h)

def abiDigest (d : Model.Digest) : Array Std.U8 32#usize :=
  Array.from (d.toArray.toList.map u8OfUInt8) (by simp)

def abiProvenance : Model.Provenance → parse.artifact.manifest.Provenance
  | .source => .Source
  | .standIn => .StandIn
  | .stockBootstrap => .StockBootstrap

def abiSections (sections : List (U32 × Model.Digest)) (h : sections.length ≤ Usize.max) :
    Slice (U32 × Array Std.U8 32#usize) :=
  abiSlice (sections.map fun (i, d) => (i, abiDigest d)) (by simpa using h)

def AbiModuleArg.AtABI (arg : AbiModuleArg) (raw : parse.artifact.Module) : Prop :=
  ∃ (hn : arg.name.toUTF8.size ≤ Usize.max)
    (hi : arg.imports.length ≤ Usize.max)
    (hm : arg.partialAxioms.length ≤ Usize.max) (hp : arg.exposePrivateOf.length ≤ Usize.max),
    raw = {
      index := arg.index
      «name» := stringToStr arg.name hn
      toolchain := abiDigest arg.toolchain
      imports := abiSlice (arg.imports.map fun (i, d) => ⟨i, abiDigest d⟩) (by simpa using hi)
      partial_axioms := abiSlice arg.partialAxioms hm
      expose_all := arg.exposeAll
      expose_private_of := abiSlice arg.exposePrivateOf hp
    }

/-! ### Per-process host state and handle-table updates -/

/-- Public handle table of one multi-process kernel process across call boundaries:
ownership of both session and module checkpoints lives in the extracted `U64` data
(`Input.transaction` and `Checkpoint.owner`). -/
structure HostState where
  inputs : InputId → Option parse.Input
  nextInputId : InputId
  tokens : TokenId → Option parse.transaction.Checkpoint
  nextTokenEvent : Nat
  modTokens : ModuleTokenId → Option parse.artifact.ModuleCheckpoint
  nextModToken : ModuleTokenId
  frozens : FrozenId → Option (alloc.sync.Arc snapshot.thaw.Frozen)
  nextFrozenId : FrozenId
  pools : PoolId → Option parse.checkers.Checkers
  nextPoolId : PoolId
  nextOwner : U64
  limits : ThreadLimits

def HostState.empty : HostState where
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
  nextOwner := 0#u64
  limits := { maxRecDepth := none, cancel := false }

/-- Caller-owned handle drops and thread-limit changes between multi-process calls. -/
structure HostObs where
  droppedInputs : List InputId
  droppedTokens : List TokenId
  droppedModTokens : List ModuleTokenId
  droppedFrozens : List FrozenId
  droppedPools : List PoolId
  limitsBefore : ThreadLimits

def HostObs.apply (obs : HostObs) (st : HostState) : HostState where
  inputs := fun i => if i ∈ obs.droppedInputs then none else st.inputs i
  nextInputId := st.nextInputId
  tokens := fun t => if t ∈ obs.droppedTokens then none else st.tokens t
  nextTokenEvent := st.nextTokenEvent
  modTokens := fun m => if m ∈ obs.droppedModTokens then none else st.modTokens m
  nextModToken := st.nextModToken
  frozens := fun f => if f ∈ obs.droppedFrozens then none else st.frozens f
  nextFrozenId := st.nextFrozenId
  pools := fun p => if p ∈ obs.droppedPools then none else st.pools p
  nextPoolId := st.nextPoolId
  nextOwner := st.nextOwner
  limits := obs.limitsBefore

def setFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

def HostState.allocInput (st : HostState) (inp : parse.Input) : HostState :=
  { st with inputs := setFn st.inputs st.nextInputId (some inp), nextInputId := st.nextInputId + 1 }

def HostState.updateInput (st : HostState) (iid : InputId) (inp : parse.Input) : HostState :=
  { st with inputs := setFn st.inputs iid (some inp) }

def HostState.dropInput (st : HostState) (iid : InputId) : HostState :=
  { st with inputs := setFn st.inputs iid none }

def HostState.allocToken (st : HostState) (cp : parse.transaction.Checkpoint) : HostState :=
  { st with
    tokens := setFn st.tokens (st.nextTokenEvent, 0) (some cp)
    nextTokenEvent := st.nextTokenEvent + 1 }

def HostState.dropToken (st : HostState) (tid : TokenId) : HostState :=
  { st with tokens := setFn st.tokens tid none }

def HostState.allocModToken (st : HostState) (cp : parse.artifact.ModuleCheckpoint) : HostState :=
  { st with modTokens := setFn st.modTokens st.nextModToken (some cp), nextModToken := st.nextModToken + 1 }

def HostState.dropModToken (st : HostState) (cp : ModuleTokenId) : HostState :=
  { st with modTokens := setFn st.modTokens cp none }

def HostState.allocFrozen (st : HostState) (fr : alloc.sync.Arc snapshot.thaw.Frozen) : HostState :=
  { st with frozens := setFn st.frozens st.nextFrozenId (some fr), nextFrozenId := st.nextFrozenId + 1 }

def HostState.allocPool (st : HostState) (c : parse.checkers.Checkers) : HostState :=
  { st with pools := setFn st.pools st.nextPoolId (some c), nextPoolId := st.nextPoolId + 1 }

def HostState.dropPool (st : HostState) (pid : PoolId) : HostState :=
  { st with pools := setFn st.pools pid none }

/-- One completed multi-process kernel call paired with its pre-state, return value, post-state,
and the host observations recorded with it. -/
structure CallEvent where
  call : Call
  pre : HostState
  ret : CallReturn call
  post : HostState
  hostObs : HostObs

def endState (p : List CallEvent) : HostState :=
  match p.getLast? with
  | none => HostState.empty
  | some ev => ev.post

/-! ### Aliasing classifications and artifact provenance -/

/-- Rust aliasing discipline for concurrent overlapping multi-process spans. -/
def receiverAccess : Call → ReceiverAccess
  | .session c => Leap.EndStatement.receiverAccess c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw ..
  | .checkerPool _ | .cloneCheckers _ => .none
  | .writeBootstrap iid .. => .shared iid
  | .nameNativeModule iid .. | .registerUnexposedDefs iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .freeze iid | .bindCheckers iid _ => .exclusive iid

/-- Pool-handle borrow/move discipline for concurrent overlapping multi-process spans. -/
inductive PoolAccess where
  | none
  | shared (pid : PoolId)
  | exclusive (pid : PoolId)
  deriving DecidableEq

/-- Returns how a multi-process call accesses a checker-pool handle (`cloneCheckers` uses it
shared, `bindCheckers` uses it exclusively). -/
def poolAccess : Call → PoolAccess
  | .cloneCheckers pid => .shared pid
  | .bindCheckers _ pid => .exclusive pid
  | _ => .none

/-- Returns the kernel state identifier targeted by a multi-process call, or `none` for calls
that allocate a new input or operate only on pools. -/
def Call.targetInput : Call → Option InputId
  | .session c => Leap.Statement.Call.targetInput c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw ..
  | .checkerPool _ | .cloneCheckers _ => none
  | .nameNativeModule iid .. | .registerUnexposedDefs iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .writeBootstrap iid .. | .freeze iid | .bindCheckers iid _ => some iid

/-- Returns the kernel state identifier associated with a multi-process event (the created handle
for allocation calls, otherwise the call's target handle). -/
def Event.input? (ev : Event) : Option InputId :=
  match ev.call, ev.ret with
  | .session (.newInput _), iid => some iid
  | .newRoot _, iid => some iid
  | .thaw _ _, iid => some iid
  | .loadBootstrapMapped .., .Ok iid => some iid
  | .loadBootstrapMappedRoot .., .Ok iid => some iid
  | c, _ => c.targetInput

/-- Acyclic artifact-provenance graph mapping each successful module import or snapshot load in
`F` to an earlier matching commit or snapshot write. `rank` increases strictly along every step of
every run and along every import or snapshot edge, covering concurrent processes sharing a cache
or artifact store. -/
structure ArtifactProvenance (F : List Transcript) where
  rank : Model.EventPos → Nat
  rankStep : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩
  importSrc : Model.EventPos → Option Model.EventPos
  snapshotSrc : Model.EventPos → Option Model.EventPos
  acyclic : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) → rank t < rank s
  importMatch : ∀ (k i : Nat) (trK : Transcript) (iid : InputId)
      (arg : AbiModuleArg) (bytes : List UInt8) (hash : Model.Digest) (prov : Model.Provenance),
      F[k]? = some trK →
      trK[i]? = some (⟨.importModuleArtifact iid arg bytes hash, .Ok prov⟩ : Event) →
      ∃ (t : Model.EventPos) (trJ : Transcript) (iidJ : InputId) (cpJ : ModuleTokenId)
        (argJ : AbiModuleArg) (provJ : Model.Provenance),
        importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hash)⟩ : Event)
  snapshotMatch : ∀ (k i : Nat) (trK : Transcript) (ev : Event)
      (bytes : List UInt8) (secsL : List (U32 × Model.Digest))
      (tcL : Model.Digest) (threads : NonZeroUsize) (iid' : InputId),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      ∃ (t : Model.EventPos) (trJ : Transcript) (iidJ : InputId) (pathJ : String)
        (secsW : List (U32 × Model.Digest)) (tcW : Model.Digest),
        snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : Event)

/-- Whether a multi-process event is a successful bootstrap load (either normal or root). -/
def Event.IsOkLoad : Event → Prop
  | ⟨.loadBootstrapMapped .., .Ok _⟩ => True
  | ⟨.loadBootstrapMappedRoot .., .Ok _⟩ => True
  | _ => False

/-- Step `i` of run `k` is a snapshot write relied on by some successful saved-image load in `W`. -/
def UsedSnapshotWrite {F : List Transcript} (W : ArtifactProvenance F) (k i : Nat) : Prop :=
  ∃ (s : Model.EventPos) (trS : Transcript) (ev : Event),
    W.snapshotSrc s = some ⟨k, i⟩ ∧ F[s.run]? = some trS ∧ trS[s.step]? = some ev ∧ ev.IsOkLoad

end Leap.Statement.MultiProcess
