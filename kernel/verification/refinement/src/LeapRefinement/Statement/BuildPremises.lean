module

public import Kernel
public import LeapRefinement.Statement.KernelAPI

/-!
# Build identity, ABI entries, and standard-library premises

The public types shared by both soundness theorems: host state and thread limits, ABI string/vector
adapters, the extracted kernel image (`KernelImage`, `extractedImage`), consumer build identity
(`ExecutableIdentity`, `AbiEntry`, `ConsumerBuild`, `BuildIdentity`, `Call.entry`, `LeapAlphabet`,
`ConsumerCallsCovered`), and the Rust standard-library and image premises (`StdLibraryLaws`,
`StdLibAndImagePremises`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.Statement

/-! ### Host state and ABI value adapters -/

/-- Thread-local resource limit configuration active before a call (`limits.rs:26-45`). -/
structure ThreadLimits where
  maxRecDepth : Option Usize
  cancel : Bool
  deriving DecidableEq

/-- Process-wide host state across normally returning single-session call boundaries:
live inputs, owned checkpoint tokens, process-wide value checkpoint owner IDs, and active thread
limits. -/
structure HostState where
  inputs : InputId → Option Kernel.parse.Input
  nextInputId : InputId
  tokens : TokenId → Option Kernel.parse.transaction.Checkpoint
  nextTokenEvent : Nat
  activeOwnerIds : InputId → List Nat
  tokenOwnerIds : TokenId → Option Nat
  limits : ThreadLimits

/-- Initial empty host state before any call. -/
def HostState.empty : HostState where
  inputs := fun _ => none
  nextInputId := 0
  tokens := fun _ => none
  nextTokenEvent := 0
  activeOwnerIds := fun _ => []
  tokenOwnerIds := fun _ => none
  limits := { maxRecDepth := none, cancel := false }

/-- Encode a Lean `String` as an Aeneas UTF-8 byte slice `Str` (when its byte length fits in `Usize`). -/
def stringToStr (s : String) (h : s.toUTF8.size ≤ Usize.max) : Str :=
  Slice.from
    (s.toUTF8.data.toList.map (fun b => UScalar.ofNatCore b.toNat (by have := b.toBitVec.isLt; exact this)))
    (by rw [List.length_map, Array.length_toList]; exact h)

/-- Convert a `List U32` into an Aeneas `alloc.vec.Vec U32` (when its length fits in `Usize`). -/
def listToVec (xs : List U32) (h : xs.length ≤ Usize.max) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from xs h

/-! ### Build identity, ABI entries and the consumer alphabet -/

/-- Identity of the extracted kernel image: the digests and tools `Generated.stamp` records. -/
structure KernelImage where
  sourceDigest : String
  generatedDigest : String
  charon : String
  aeneas : String
  lean : String
  overflowChecks : Bool
  deriving DecidableEq

/-- The kernel image `Kernel.Funs` is extracted from (`generated/Kernel/Generated.stamp`). -/
def extractedImage : KernelImage where
  sourceDigest := "48d889895705cd364360121e880921aca69cf252bf382d6f93306a4ee95361a2"
  generatedDigest := "9165de19240f746a0c5ad8b2ee280a8a91fd190c8aeeafe8f00a11548b7efb01"
  charon := "0.1.308 (90d3f8dc4cce1bfc0be93af508ead6afee833492)"
  aeneas := "9197b3f6"
  lean := "leanprover/lean4:v4.36.0"
  overflowChecks := false

/-- Identity of a deployed executable and its build: source pin, executable digest, Cargo
manifest and lock, profile, exact build command and environment, compiler and target, panic,
overflow and debug-assertion settings, LTO and codegen units, and the runtime Lean version. -/
structure ExecutableIdentity where
  sourceCommit : String
  sha256 : String
  manifestDigest : String
  profile : String
  buildCommand : String
  rustc : String
  target : String
  panicAbort : Bool
  overflowChecks : Bool
  debugAssertions : Bool
  fatLto : Bool
  codegenUnits : Nat
  runtimeLean : String
  deriving DecidableEq

/-- A kernel ABI operation, one per public Rust entry point a consumer can call. -/
inductive AbiEntry where
  | inputNew | strName | numName | level | node | declare | flush
  | checkpoint | commitCheckpoint | rollback
  | whnfUnder | inferUnder | isDefEqUnder
  | inputNewRoot | nameNativeModule
  | enterRootView | visibleConstant | declarationName | declared | displayName
  | repeated | viewGeneration
  | beginModuleArtifact | commitModuleArtifact | rollbackModuleArtifact | importModuleArtifact
  | snapshotPath
  | snapshotWriteBootstrap | snapshotLoadBootstrapMapped | snapshotLoadBootstrapMappedRoot
  | snapshotFreeze | snapshotThaw
  | getDecl | nameKey | nameText | nameCount | getLevel | getNode | termCounts | count
  | releaseCheckingMemory | takeLargeCheckingRelease
  | checkerPool | checkersClone | bindCheckers
  | registerUnexposedDefs
  deriving DecidableEq

/-- One consumer of a build in one `argv[0]` mode: its executable and the kernel ABI entries the
compiler-derived inventory finds it calls, through every supported entry point. -/
structure ConsumerBuild where
  mode : String
  executable : ExecutableIdentity
  inventory : List AbiEntry

/-- Identity of a Leap build pairing its kernel image with its elaborator and CLI consumer builds
(whose inventories are read by the coverage predicates `ConsumerCallsCovered` and
`MultiProcess.ConsumerCallsCovered`). The two consumers may share an executable. -/
structure BuildIdentity where
  kernel : KernelImage
  elaborator : ConsumerBuild
  cli : ConsumerBuild

/-- The ABI entry a call invokes. -/
def Call.entry : Call → AbiEntry
  | .newInput _ => .inputNew
  | .mkStrName _ _ _ => .strName
  | .mkNumName _ _ _ => .numName
  | .level _ _ => .level
  | .node _ _ => .node
  | .declare _ _ => .declare
  | .flush _ => .flush
  | .checkpoint _ => .checkpoint
  | .commitCheckpoint _ _ => .commitCheckpoint
  | .rollbackCheckpoint _ _ => .rollback
  | .whnfUnder _ _ _ _ => .whnfUnder
  | .inferUnder _ _ _ _ => .inferUnder
  | .defEqUnder _ _ _ _ _ => .isDefEqUnder
  | .inspect _ (.getDecl _) => .getDecl
  | .inspect _ (.nameKey _) => .nameKey
  | .inspect _ (.nameText _) => .nameText
  | .inspect _ .nameCount => .nameCount
  | .inspect _ (.getLevel _) => .getLevel
  | .inspect _ (.getNode _) => .getNode
  | .inspect _ .termCounts => .termCounts
  | .inspect _ (.visibleConstant _) => .visibleConstant
  | .inspect _ (.declared _) => .declared
  | .inspect _ (.repeated _) => .repeated
  | .inspect _ .viewGeneration => .viewGeneration
  | .viewOp _ (.declarationName _) => .declarationName
  | .viewOp _ (.displayName _) => .displayName
  | .releaseCheckingMemory _ => .releaseCheckingMemory
  | .takeRelease _ => .takeLargeCheckingRelease

/-- `LeapAlphabet b`: the calls of an entry either consumer of `b` calls. -/
def LeapAlphabet (b : BuildIdentity) (c : Call) : Prop :=
  c.entry ∈ b.elaborator.inventory ∨ c.entry ∈ b.cli.inventory

/-- Every entry the inventories of `b` name is modeled by some single-session call constructor. -/
def ConsumerCallsCovered (b : BuildIdentity) : Prop :=
  ∀ e, e ∈ b.elaborator.inventory ∨ e ∈ b.cli.inventory → ∃ c : Call, c.entry = e

/-! ### Standard-library and image premises -/

/-- Lawfulness of a Rust `PartialEq` instance against Lean's `DecidableEq`, scoping
`hashMapLaws`, `hashSetLaws`, and `Option.eq` to structural comparators. -/
def LawfulRustPartialEq {K : Type} [DecidableEq K] (peq : core.cmp.PartialEq K K) : Prop :=
  ∀ a b : K, peq.eq a b = Result.ok (decide (a = b))

/-- Lawfulness of a Rust `Eq` instance against Lean's `DecidableEq`. -/
def LawfulRustEq {K : Type} [DecidableEq K] (eqI : core.cmp.Eq K) : Prop :=
  LawfulRustPartialEq eqI.partialEqInst

/-- Totality of a `(Hash, BuildHasher)` dictionary pair, scoping `hashMapLaws` and `hashSetLaws`
to non-panicking hasher instances. -/
def LawfulTotalHasher {K S H : Type} (hashI : core.hash.Hash K)
    (bhI : Kernel.core.hash.BuildHasher S H) : Prop :=
  (∀ s : S, ∃ h : H, bhI.build_hasher s = Result.ok h) ∧
  (∀ (k : K) (h : H), ∃ h' : H, hashI.hash bhI.HasherInst k h = Result.ok h')

/-- Total preorder predicate on an `Ordering`-valued comparator. -/
def TotalPreorder {K : Type} (cmp : K → K → Ordering) : Prop :=
  (∀ a, cmp a a = .eq) ∧
  (∀ a b, cmp a b = .lt ↔ cmp b a = .gt) ∧
  (∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt)

/-- Lawfulness of a Rust `Ord` instance against a total preorder `cmp`: every comparison method
on the `Ord` dictionary and its `PartialOrd` parent (`cmp`, `partial_cmp`, `lt`, `le`, `gt`, `ge`)
returns the matching result of `cmp`. -/
def LawfulRustOrd {K : Type} (ord : core.cmp.Ord K) (cmp : K → K → Ordering) : Prop :=
  TotalPreorder cmp ∧
  ∀ a b : K,
    ord.cmp a b = Result.ok (cmp a b) ∧
    ord.partialOrdInst.partial_cmp a b = Result.ok (some (cmp a b)) ∧
    ord.partialOrdInst.lt a b = Result.ok (cmp a b == .lt) ∧
    ord.partialOrdInst.le a b = Result.ok (cmp a b != .gt) ∧
    ord.partialOrdInst.gt a b = Result.ok (cmp a b == .gt) ∧
    ord.partialOrdInst.ge a b = Result.ok (cmp a b != .lt)

/-- `core::slice::sort_unstable_by_key`: for any pure total key closure and lawful `Ord K` instance
over a total preorder `cmp`, a returning sort produces a permutation of the input slice pairwise
non-descending under `cmp ∘ key` (no stability assumed). -/
def SortUnstableByKeyLaw : Prop :=
  ∀ {T K F : Type} (fnInst : core.ops.function.FnMut F T K) (ordInst : core.cmp.Ord K)
    (cmp : K → K → Ordering) (key : T → K) (f : F) (s out : Slice T),
    LawfulRustOrd ordInst cmp →
    (∀ x : T, fnInst.call_mut f x = Result.ok (key x, f)) →
    _root_.core.slice.Slice.sort_unstable_by_key fnInst ordInst s f = Result.ok out →
    out.val.Perm s.val ∧ out.val.Pairwise (fun a b => cmp (key a) (key b) ≠ .gt)

/-- `core::slice::sort_unstable_by`: for any pure total-preorder comparator closure `f`, a returning
sort produces a permutation of the input slice pairwise non-descending under `cmp`. -/
def SortUnstableByLaw : Prop :=
  ∀ {T F : Type} (fnInst : core.ops.function.FnMut F (T × T) Ordering)
    (cmp : T → T → Ordering) (f : F) (s out : Slice T),
    TotalPreorder cmp →
    (∀ a b : T, fnInst.call_mut f (a, b) = Result.ok (cmp a b, f)) →
    _root_.core.slice.Slice.sort_unstable_by fnInst s f = Result.ok out →
    out.val.Perm s.val ∧ out.val.Pairwise (fun a b => cmp a b ≠ .gt)

/-- The standard-library and target laws: the operational laws of
the Rust standard library and the 64-bit target that the fixed Aeneas translation calls into.
Host non-vacuity uses the target size law, and mapped bootstrap uses library laws.
The pure session soundness theorem takes a run of the simple generated session program.

Every field is lawful against real Rust and contains **no** typing, `EnvWF`, or batch-validity
premise. Pure deterministic stdlib externals are additionally linked as concrete Lean definitions
in `KernelModel.*`. -/
structure StdLibraryLaws : Prop where
  /-- Assumes `NonZeroUsize::MIN` evaluates to a `NonZeroUsize` whose `get` returns `1#usize`
  and `NonZeroUsize::get` returns a nonzero `Usize` for every `NonZeroUsize`. -/
  nonZeroUsizeLaws :
    (∃ nz, _root_.core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN = Result.ok nz ∧
      _root_.core.num.nonzero.NonZero.get Kernel.Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner nz = Result.ok 1#usize) ∧
    (∀ nz, ∃ v : Usize,
      _root_.core.num.nonzero.NonZero.get Kernel.Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner nz = Result.ok v ∧
      v.val > 0)
  /-- Assumes `HashMap` (`default`, `insert`, `remove`, `clear`, `get`, `contains_key`) obeys
  exact finite partial-map laws for every **lawful** Rust `Eq` comparator (`LawfulRustEq eqI`),
  total hasher (`LawfulTotalHasher hashI bhI`), and successful `Default::default` for `S`. -/
  hashMapLaws :
    ∀ {K V S A H : Type} [DecidableEq K]
      (eqI : core.cmp.Eq K) (hashI : core.hash.Hash K)
      (bhI : Kernel.core.hash.BuildHasher S H),
      LawfulRustEq eqI →
      LawfulTotalHasher hashI bhI →
      (∀ (dS : core.default.Default S) (s0 : S),
        dS.default = Result.ok s0 →
        ∃ empty,
          _root_.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V dS =
            Result.ok empty ∧
          ∀ k, _root_.std.collections.hash.map.HashMap.get eqI hashI bhI
            (Kernel.core.borrow.Borrow.Blanket K) hashI eqI empty k = Result.ok none) ∧
      ∀ (m m' : _root_.std.collections.hash.map.HashMap K V S A) (k k' : K) (v : V) (old : Option V),
        (_root_.std.collections.hash.map.HashMap.insert eqI hashI bhI m k v = Result.ok (old, m') →
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k =
            Result.ok old ∧
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' =
            if k' = k then Result.ok (some v)
            else _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k') ∧
        (_root_.std.collections.hash.map.HashMap.remove eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok (old, m') →
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k =
            Result.ok old ∧
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' =
            if k' = k then Result.ok none
            else _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k') ∧
        (_root_.std.collections.hash.map.HashMap.clear m = Result.ok m' →
          _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m' k' = Result.ok none) ∧
        (∀ b, _root_.std.collections.hash.map.HashMap.contains_key eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok b →
          ∃ r, _root_.std.collections.hash.map.HashMap.get eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket K) hashI eqI m k = Result.ok r ∧ r.isSome = b)
  /-- Assumes `HashSet` (`default`, `insert`, `remove`, `contains`) obeys exact finite set laws
  for every **lawful** Rust `Eq` comparator (`LawfulRustEq eqI`), total hasher, and successful
  `Default::default` for `S`. -/
  hashSetLaws :
    ∀ {T S A H : Type} [DecidableEq T]
      (eqI : core.cmp.Eq T) (hashI : core.hash.Hash T)
      (bhI : Kernel.core.hash.BuildHasher S H),
      LawfulRustEq eqI →
      LawfulTotalHasher hashI bhI →
      (∀ (dS : core.default.Default S) (s0 : S),
        dS.default = Result.ok s0 →
        ∃ empty,
          _root_.std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default T dS =
            Result.ok empty ∧
          ∀ x, _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI
            (Kernel.core.borrow.Borrow.Blanket T) hashI eqI empty x = Result.ok false) ∧
      ∀ (s s' : _root_.std.collections.hash.set.HashSet T S A) (x y : T) (ch : Bool),
        (_root_.std.collections.hash.set.HashSet.insert eqI hashI bhI s x = Result.ok (ch, s') →
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x =
            Result.ok (!ch) ∧
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s' y =
            if y = x then Result.ok true
            else _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s y) ∧
        (_root_.std.collections.hash.set.HashSet.remove eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x = Result.ok (ch, s') →
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s x =
            Result.ok ch ∧
          _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s' y =
            if y = x then Result.ok false
            else _root_.std.collections.hash.set.HashSet.contains eqI hashI bhI (Kernel.core.borrow.Borrow.Blanket T) hashI eqI s y)
  /-- Assumes `core.mem.take`, `Result.is_err`, `Option.eq` (under `LawfulRustPartialEq`),
  and `Str.eq` obey exact kernel-independent Rust stdlib semantics. -/
  coreStdLaws :
    (∀ {T : Type} (dI : core.default.Default T) (x d : T),
      dI.default = Result.ok d → _root_.core.mem.take dI x = Result.ok (x, d)) ∧
    (∀ {T E : Type} (r : core.result.Result T E),
      _root_.core.result.Result.is_err r = Result.ok (match r with | .Ok _ => false | .Err _ => true)) ∧
    (∀ {T : Type} [DecidableEq T] (peq : core.cmp.PartialEq T T),
      LawfulRustPartialEq peq →
      ∀ a b : Option T,
        _root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq peq a b =
          Result.ok (decide (a = b))) ∧
    (∀ a b : Str,
      _root_.Str.Insts.CoreCmpPartialEqStr.eq a b = Result.ok (decide (a.val = b.val)))
  /-- Assumes `Vec` external operations (`is_empty`, `clear`, `truncate`, `pop`) obey exact
  sequence laws on the underlying Lean list `v.val`. -/
  vecLaws :
    ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize),
      _root_.alloc.vec.Vec.is_empty alloc.alloc.Global v = Result.ok v.val.isEmpty ∧
      (∀ v', _root_.alloc.vec.Vec.clear alloc.alloc.Global v = Result.ok v' → v'.val = []) ∧
      (∀ v', _root_.alloc.vec.Vec.truncate alloc.alloc.Global v n = Result.ok v' → v'.val = v.val.take n.val) ∧
      (∀ o v', _root_.alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v') →
        match v.val.reverse with
        | [] => o = none ∧ v'.val = []
        | last :: initRev => o = some last ∧ v'.val = initRev.reverse)
  /-- Assumes the build targets a 64-bit platform. -/
  platform64 : System.Platform.numBits = 64
  /-- Assumes `core::mem::size_of::<T>()` returns, for every `T`: in Rust it is a compile-time constant. -/
  sizeOfTotal : ∀ T : Type, ∃ n, _root_.core.mem.size_of T = Result.ok n
  /-- Assumes `core::mem::size_of::<usize>()` is `8`, the 64-bit target. -/
  sizeOfUsize : _root_.core.mem.size_of Usize = Result.ok 8#usize
  /-- Assumes `slice::sort_unstable_by_key` sorts into a permutation, non-descending by key. -/
  sortUnstableByKeyLaw : SortUnstableByKeyLaw
  /-- Assumes `slice::sort_unstable_by` sorts into a permutation, non-descending by comparator. -/
  sortUnstableByLaw : SortUnstableByLaw

/-- Premises of both soundness theorems: the Rust standard-library laws (`StdLibraryLaws`) plus
equality between `b.kernel` and `extractedImage`. -/
structure StdLibAndImagePremises (b : BuildIdentity) : Prop extends StdLibraryLaws where
  /-- Assumes the kernel of build `b` is the image `Kernel.Funs` was extracted from. -/
  kernelImage : b.kernel = extractedImage

end Leap.Statement
