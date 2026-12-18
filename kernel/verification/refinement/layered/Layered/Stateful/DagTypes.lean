import Layered.Stateful.Module
import Layered.Stateful.ModuleImport
import Layered.Stateful.StepSim
import LeapRefinement.Statement.Runs
import LeapRefinement.Statement.Soundness
import LeapRefinement.Statement.ConsistencyBridge
import LeapRefinement.Host.Concurrent

/-!
# The multi-process call surface (`Layered.Stateful.DagTypes`)

The calls of the module (M6) layer, their returns and transcripts, the caller-visible host state across
calls and its between-call frame, the checkpoint owner draw, and the receiver each call borrows.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-! ### 1. M6 ABI/call surface, `RunsM6`, and `InventoryModeledM6` -/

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

/-- Public kernel call alphabet for multi-process builds, extending single-session `Call` with modules, root views, saved-image snapshots, freeze/thaw, and checker pools.
Raw M6 call alphabet extending `Call`. -/
inductive CallM6 where
  | session (c : Call)
  | newRoot (threads : NonZeroUsize)
  | nameNativeModule (iid : InputId) (modIdx : U32) («name» : String)
  | enterRootView (iid : InputId) (modIdx : U32) («name» : String)
      (imports : List U32) (partialAxioms : List (U32 × U32))
  | beginModuleArtifact (iid : InputId) (arg : AbiModuleArg)
  | commitModuleArtifact (iid : InputId) (cp : ModuleTokenId)
      (arg : AbiModuleArg) (prov : Model.Provenance)
  | rollbackModuleArtifact (iid : InputId) (cp : ModuleTokenId)
  | importModuleArtifact (iid : InputId) (arg : AbiModuleArg)
      (bytes : List UInt8) (hash : Model.Digest)
  | writeBootstrap (iid : InputId) (path : String)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest)
  | loadBootstrapMapped (bytes : List UInt8)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
  | loadBootstrapMappedRoot (bytes : List UInt8)
      (secs : List (U32 × Model.Digest)) (tc : Model.Digest) (threads : NonZeroUsize)
  | freeze (iid : InputId)
  | thaw (fid : FrozenId) (threads : NonZeroUsize)
  | checkerPool («name» : String)
  | cloneCheckers (pid : PoolId)
  | bindCheckers (iid : InputId) (pid : PoolId)

/-- Return type of each M6 call. -/
abbrev CallReturnM6 : CallM6 → Type
  | .session c => CallReturn c
  | .newRoot _ => InputId
  | .nameNativeModule .. => core.result.Result Unit KernelError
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
structure EventM6 where
  call : CallM6
  ret : CallReturnM6 call

/-- A return-ordered sequence of completed multi-process kernel calls for one process. -/
abbrev TranscriptM6 := List EventM6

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

def abiSections (secs : List (U32 × Model.Digest)) (h : secs.length ≤ Usize.max) :
    Slice (U32 × Array Std.U8 32#usize) :=
  abiSlice (secs.map fun (i, d) => (i, abiDigest d)) (by simpa using h)

def AbiModuleArg.AtABI (arg : AbiModuleArg) (raw : parse.artifact.Module) : Prop :=
  ∃ (hn : arg.name.toUTF8.size ≤ Usize.max)
    (hi : arg.imports.length ≤ Usize.max)
    (hm : arg.partialAxioms.length ≤ Usize.max),
    raw = {
      index := arg.index
      «name» := stringToStr arg.name hn
      toolchain := abiDigest arg.toolchain
      imports := abiSlice (arg.imports.map fun (i, d) => ⟨i, abiDigest d⟩) (by simpa using hi)
      partial_axioms := abiSlice arg.partialAxioms hm
    }

/-- Public handle table of one multi-process kernel process across call boundaries.
M6 host state across normally returning calls:
ownership of both session and module checkpoints lives in the extracted `U64` data
(`Input.transaction` and `Checkpoint.owner`). -/
structure HostStateM6 where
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

def HostStateM6.empty : HostStateM6 where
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

/-- Caller-owned handle drops and thread-limit changes between M6 calls. -/
structure HostObsM6 where
  droppedInputs : List InputId
  droppedTokens : List TokenId
  droppedModTokens : List ModuleTokenId
  droppedFrozens : List FrozenId
  droppedPools : List PoolId
  limitsBefore : ThreadLimits

def HostObsM6.apply (obs : HostObsM6) (st : HostStateM6) : HostStateM6 where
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

def setFnM6 {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

def HostStateM6.allocInput (st : HostStateM6) (inp : parse.Input) : HostStateM6 :=
  { st with inputs := setFnM6 st.inputs st.nextInputId (some inp), nextInputId := st.nextInputId + 1 }

def HostStateM6.updateInput (st : HostStateM6) (iid : InputId) (inp : parse.Input) : HostStateM6 :=
  { st with inputs := setFnM6 st.inputs iid (some inp) }

def HostStateM6.dropInput (st : HostStateM6) (iid : InputId) : HostStateM6 :=
  { st with inputs := setFnM6 st.inputs iid none }

def HostStateM6.allocToken (st : HostStateM6) (cp : parse.transaction.Checkpoint) : HostStateM6 :=
  { st with
    tokens := setFnM6 st.tokens (st.nextTokenEvent, 0) (some cp)
    nextTokenEvent := st.nextTokenEvent + 1 }

def HostStateM6.dropToken (st : HostStateM6) (tid : TokenId) : HostStateM6 :=
  { st with tokens := setFnM6 st.tokens tid none }

def HostStateM6.allocModToken (st : HostStateM6) (cp : parse.artifact.ModuleCheckpoint) :
    HostStateM6 :=
  { st with modTokens := setFnM6 st.modTokens st.nextModToken (some cp), nextModToken := st.nextModToken + 1 }

def HostStateM6.dropModToken (st : HostStateM6) (cp : ModuleTokenId) : HostStateM6 :=
  { st with modTokens := setFnM6 st.modTokens cp none }

def HostStateM6.allocFrozen (st : HostStateM6) (fr : alloc.sync.Arc snapshot.thaw.Frozen) :
    HostStateM6 :=
  { st with frozens := setFnM6 st.frozens st.nextFrozenId (some fr), nextFrozenId := st.nextFrozenId + 1 }

def HostStateM6.allocPool (st : HostStateM6) (c : parse.checkers.Checkers) : HostStateM6 :=
  { st with pools := setFnM6 st.pools st.nextPoolId (some c), nextPoolId := st.nextPoolId + 1 }

def HostStateM6.dropPool (st : HostStateM6) (pid : PoolId) : HostStateM6 :=
  { st with pools := setFnM6 st.pools pid none }

/-- One atomic draw from `CHECKPOINTS` (`parse/transaction.rs:8-14`):
returns `none` at `U64.max`, otherwise `some (c + 1)` and advances the counter. -/
def DrawOwner (c : U64) (ans : Option U64) (c' : U64) : Prop :=
  if c.val = U64.max then ans = none ∧ c' = c
  else
    let next : U64 := ⟨BitVec.ofNat 64 (c.val + 1)⟩
    ans = some next ∧ c' = next

/-- Host draw-contract bridge for paired artifact checkpoint draws (`beginModuleArtifactDraw` /
`importModuleArtifactDraw`): two consecutive `DrawOwner` steps from `c` with `ctr ≤ c.val`
supply strict owner ordering (`ctr < o₁.val` and `o₁.val < o₂.val`) for serial draw-explicit
artifact steps. -/
theorem drawOwner_pair_strict {c mid c' : U64} {draw₁ draw₂ : Option U64} {ctr : Nat}
    (hctr : ctr ≤ c.val)
    (hd₁ : DrawOwner c draw₁ mid) (hd₂ : DrawOwner mid draw₂ c') :
    (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
    (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val) := by
  unfold DrawOwner at hd₁ hd₂
  split at hd₁
  · obtain ⟨rfl, -⟩ := hd₁
    refine ⟨?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ h _; cases h
  · rename_i hlt₁
    obtain ⟨rfl, rfl⟩ := hd₁
    have hmax : U64.max = 2 ^ 64 - 1 := by scalar_tac
    have hc1 : c.val < U64.max := Nat.lt_of_le_of_ne (by scalar_tac) hlt₁
    have hval₁ : (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val = c.val + 1 := by
      change (BitVec.ofNat 64 (c.val + 1)).toNat = c.val + 1
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun o₁ ho₁ => ?_, fun o₁ o₂ ho₁ ho₂ => ?_⟩
    · cases ho₁; omega
    · cases ho₁
      split at hd₂
      · obtain ⟨rfl, -⟩ := hd₂; cases ho₂
      · rename_i hlt₂
        obtain ⟨rfl, -⟩ := hd₂; cases ho₂
        have hc2 : (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val < U64.max :=
          Nat.lt_of_le_of_ne (by scalar_tac) hlt₂
        have hval₂ : (⟨BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val + 1)⟩ : U64).val =
            (⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val + 1 := by
          change (BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (c.val + 1)⟩ : U64).val + 1)).toNat = _
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        omega

/-- What an `Ok bytes` return of `snapshot::write_bootstrap` produces (`snapshot.rs:49-58, 102-114`),
parameterized over an arbitrary 10-bit `PtrEqReplies` record `r` via `Layered.Check.encodeReply r`
(covering runs that answer two `Arc::ptr_eq` calls on equal images differently; the extracted
`snapshot.encode.encode'` call is included by `Layered.Check.encode_eq_some_reply`). -/
def WriteBootstrapBytes (inp : parse.Input) (secs : List (U32 × Model.Digest))
    (tc : Model.Digest) (bytes : List UInt8) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max) (reg : alloc.vec.Vec Std.U8)
    (hreg : reg.val.length ≤ Usize.max) (r : Layered.Check.PtrEqReplies)
    (ioErr : IoError) (buf : ByteBuf),
    parse.Input.ensure_quiescent inp = .ok (.Ok ()) ∧
    parse.artifact.io.bootstrap.encode_bootstrap_registry
      inp (abiSections secs hsecs) (abiDigest tc) = .ok (.Ok reg) ∧
    Layered.Check.encodeReply r (ByteBuf.writeInst ioErr) (ByteBuf.seekInst ioErr)
      inp (Slice.from reg.val hreg) (0#u64, 0#u64) ByteBuf.empty = .ok (.Ok buf) ∧
    bytes = buf.bytes

/-- What `snapshot::load_bootstrap_mapped{,_root}` runs (`snapshot.rs:118-145`). -/
def LoadBootstrapStep (isRoot : Bool) (backing : Backing) (secs : List (U32 × Model.Digest))
    (tc : Model.Digest) (threads : NonZeroUsize)
    (res : core.result.Result parse.Input IoError) : Prop :=
  ∃ (hsecs : secs.length ≤ Usize.max),
    (if isRoot then snapshot.load_bootstrap_mapped_root
     else snapshot.load_bootstrap_mapped)
      backing (abiSections secs hsecs) (abiDigest tc) threads = .ok res

/-- One completed multi-process kernel call paired with its pre-state, return value, post-state, and the host observations recorded with it. -/
structure CallEventM6 where
  call : CallM6
  pre : HostStateM6
  ret : CallReturnM6 call
  post : HostStateM6
  hostObs : HostObsM6

def endStateM6 (p : List CallEventM6) : HostStateM6 :=
  match p.getLast? with
  | none => HostStateM6.empty
  | some ev => ev.post

/-- Rust aliasing discipline for concurrent overlapping M6 spans. -/
def receiverAccessM6 : CallM6 → ReceiverAccess
  | .session c => receiverAccess c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw ..
  | .checkerPool _ | .cloneCheckers _ => .none
  | .writeBootstrap iid .. => .shared iid
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .freeze iid | .bindCheckers iid _ => .exclusive iid

/-- Pool-handle borrow/move discipline for concurrent overlapping M6 spans. -/
inductive PoolAccess where
  | none
  | shared (pid : PoolId)
  | exclusive (pid : PoolId)
  deriving DecidableEq

/-- Returns how a multi-process call accesses a checker-pool handle (`cloneCheckers` uses it shared, `bindCheckers` uses it exclusively). -/
def poolAccessM6 : CallM6 → PoolAccess
  | .cloneCheckers pid => .shared pid
  | .bindCheckers _ pid => .exclusive pid
  | _ => .none

/-- Returns the kernel state identifier targeted by a multi-process call, or `none` for calls that allocate a new input or operate only on pools. -/
def CallM6.targetInput : CallM6 → Option InputId
  | .session c => Leap.Statement.Call.targetInput c
  | .newRoot _ | .loadBootstrapMapped .. | .loadBootstrapMappedRoot .. | .thaw ..
  | .checkerPool _ | .cloneCheckers _ => none
  | .nameNativeModule iid .. | .enterRootView iid .. | .beginModuleArtifact iid _
  | .commitModuleArtifact iid .. | .rollbackModuleArtifact iid _ | .importModuleArtifact iid ..
  | .writeBootstrap iid .. | .freeze iid | .bindCheckers iid _ => some iid

/-- Returns the kernel state identifier associated with a multi-process event (the created handle for allocation calls, otherwise the call's target handle). -/
def EventM6.input? (ev : EventM6) : Option InputId :=
  match ev.call, ev.ret with
  | .session (.newInput _), iid => some iid
  | .newRoot _, iid => some iid
  | .thaw _ _, iid => some iid
  | .loadBootstrapMapped .., .Ok iid => some iid
  | .loadBootstrapMappedRoot .., .Ok iid => some iid
  | c, _ => c.targetInput

/-- Acyclic artifact-provenance graph mapping each successful module import or snapshot load in `F` to an earlier matching commit or snapshot write.
Rank-based causal wiring of a finite acyclic family `F`:
`rank` increases strictly along every step of every run and along every import or snapshot edge,
covering concurrent processes sharing a cache or artifact store. -/
structure DagWiring (F : List TranscriptM6) where
  rank : Model.DagSite → Nat
  rankStep : ∀ r s, rank ⟨r, s⟩ < rank ⟨r, s + 1⟩
  importSrc : Model.DagSite → Option Model.DagSite
  snapshotSrc : Model.DagSite → Option Model.DagSite
  acyclic : ∀ s t, (importSrc s = some t ∨ snapshotSrc s = some t) → rank t < rank s
  importMatch : ∀ (k i : Nat) (trK : TranscriptM6) (iid : InputId)
      (arg : AbiModuleArg) (bytes : List UInt8) (hash : Model.Digest) (prov : Model.Provenance),
      F[k]? = some trK →
      trK[i]? = some (⟨.importModuleArtifact iid arg bytes hash, .Ok prov⟩ : EventM6) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (cpJ : ModuleTokenId)
        (argJ : AbiModuleArg) (provJ : Model.Provenance),
        importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.commitModuleArtifact iidJ cpJ argJ provJ, .Ok (bytes, hash)⟩ : EventM6)
  snapshotMatch : ∀ (k i : Nat) (trK : TranscriptM6) (ev : EventM6)
      (bytes : List UInt8) (secsL : List (U32 × Model.Digest))
      (tcL : Model.Digest) (threads : NonZeroUsize) (iid' : InputId),
      F[k]? = some trK → trK[i]? = some ev →
      (ev = ⟨.loadBootstrapMapped bytes secsL tcL threads, .Ok iid'⟩ ∨
       ev = ⟨.loadBootstrapMappedRoot bytes secsL tcL threads, .Ok iid'⟩) →
      ∃ (t : Model.DagSite) (trJ : TranscriptM6) (iidJ : InputId) (pathJ : String)
        (secsW : List (U32 × Model.Digest)) (tcW : Model.Digest),
        snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some trJ ∧
        trJ[t.step]? = some (⟨.writeBootstrap iidJ pathJ secsW tcW, .Ok bytes⟩ : EventM6)

/-- Whether an M6 event is a successful bootstrap load (either normal or root). -/
def EventM6.IsOkLoad : EventM6 → Prop
  | ⟨.loadBootstrapMapped .., .Ok _⟩ => True
  | ⟨.loadBootstrapMappedRoot .., .Ok _⟩ => True
  | _ => False

/-- Step `i` of run `k` is a snapshot write relied on by some successful saved-image load in `W`.
Site `⟨k, i⟩` is targeted as the snapshot source of some successful bootstrap load in `F`. -/
def ReliedWrite {F : List TranscriptM6} (W : DagWiring F) (k i : Nat) : Prop :=
  ∃ (s : Model.DagSite) (trS : TranscriptM6) (ev : EventM6),
    W.snapshotSrc s = some ⟨k, i⟩ ∧ F[s.run]? = some trS ∧ trS[s.step]? = some ev ∧ ev.IsOkLoad

/-- Strict site order induced by a rank-based `DagWiring`. -/
def DagWiring.lt {F : List TranscriptM6} (W : DagWiring F) : Model.DagSite → Model.DagSite → Prop :=
  InvImage (· < ·) W.rank

theorem DagWiring.wf {F : List TranscriptM6} (W : DagWiring F) : WellFounded W.lt :=
  InvImage.wf W.rank Nat.lt_wfRel.wf

theorem DagWiring.runMono {F : List TranscriptM6} (W : DagWiring F) (r s₁ s₂ : Nat)
    (h : s₁ < s₂) : W.lt ⟨r, s₁⟩ ⟨r, s₂⟩ := by
  induction s₂ with
  | zero => exact False.elim (Nat.not_lt_zero s₁ h)
  | succ s₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (W.rankStep r s₂)
    · exact W.rankStep r s₁

end Layered.Stateful
