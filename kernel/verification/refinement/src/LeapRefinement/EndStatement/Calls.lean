module

public import Kernel
public import LeapRefinement.Decode
public import LeapRefinement.Statement.KernelAPI

/-!
# End Statement: Build Identity, Concrete M1–M3 Call Alphabet, Host State, `StepPinned`, `ExecPinned`, and `Live`

Build identity, concrete M1–M3 call alphabet (`tier ≤ 3`), host state, and pinned execution.
M4 calls (views, artifacts, snapshots, inspections, memory release) are outside this M1–M3
alphabet.

`StepGraph` is the M1–M3 transition graph over the extracted functions in `Kernel.Funs`;
`StepPinned b` / `ExecPinned b` restrict it to a build `b` whose kernel is that extracted image.
`LeapAlphabet b` is the union of the ABI entries the two consumers of `b` call. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-! ### The extracted functions an inspection and a naming call run -/

/-- The extracted function an inspection calls. -/
noncomputable def InspectOp.run (inp : Kernel.parse.Input) : (op : InspectOp) → Result op.Ret
  | .getDecl n => Kernel.parse.Input.get_decl inp n
  | .nameKey n => Kernel.parse.Input.name_key inp n
  | .nameText n => Kernel.parse.Input.name_text inp n
  | .nameCount => Kernel.parse.Input.name_count inp
  | .getLevel l => Kernel.parse.Input.get_level inp l
  | .getNode e => Kernel.parse.Input.get_node inp e
  | .termCounts => Kernel.parse.Input.term_counts inp
  | .visibleConstant n => Kernel.parse.views.Input.visible_constant inp n
  | .declared n => Kernel.parse.views.Input.declared inp n
  | .repeated n => Kernel.parse.views.Input.repeated inp n
  | .viewGeneration => Kernel.parse.views.Input.view_generation inp

/-- The extracted function a naming call runs. -/
noncomputable def ViewCallOp.run (inp : Kernel.parse.Input) : ViewCallOp → Result (U32 × Kernel.parse.Input)
  | .declarationName n => Kernel.parse.views.Input.declaration_name inp n
  | .displayName n => Kernel.parse.views.Input.display_name inp n

/-! ### Host state, host observations, call events, and finite prefixes -/

/-- Thread-local resource limit configuration active before a call (`limits.rs:26-45`). -/
structure ThreadLimits where
  maxRecDepth : Option Usize
  cancel : Bool
  deriving DecidableEq

/-- Process-wide host state across normally returning M1–M3 call boundaries:
live inputs, owned checkpoint tokens, process-wide value checkpoint owner IDs (the target
M2 value-ID model, not erased `Arc<()>`), and active thread limits. -/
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

/-- Physical between-boundary host observations for one M1–M3 call: caller-owned input/token
drops, thread limits before the call, and physical declaration-map delta `(installedDelta,
removedKeys)` constrained against `lookupDeclInMap` in `StepGraph`. -/
structure HostObs (_c : Call) where
  droppedInputs : List InputId
  droppedTokens : List TokenId
  limitsBefore : ThreadLimits
  installedDelta : List (U32 × Kernel.env.Decl)
  removedKeys : List U32

/-- Call-boundary record of one normally returning extracted call: pre-state, return value
(distinguishing `.Ok` from `.Err` for fallible entry points), post-state, and physical host
observations. No inner-bind instrumentation appears here. -/
structure CallEvent where
  call : Call
  pre : HostState
  ret : CallReturn call
  post : HostState
  hostObs : HostObs call

/-- A concrete finite prefix of normally returning calls. -/
abbrev RustPrefix := List CallEvent

/-- Final host state of a finite prefix (`endState [] = HostState.empty`,
`endState (p ++ [ev]) = ev.post`). -/
def endState (p : RustPrefix) : HostState :=
  match p.getLast? with
  | none => HostState.empty
  | some ev => ev.post

/-- Drained predicate on an `Input`:
neither poisoned nor holding queued jobs. -/
def drained (r : Kernel.parse.Input) : Prop :=
  r.transaction_failed = false ∧ r.jobs.val.isEmpty = true

/-- Encode a Lean `String` as an Aeneas UTF-8 byte slice `Str` (when its byte length fits in `Usize`). -/
def stringToStr (s : String) (h : s.toUTF8.size ≤ Usize.max) : Str :=
  Slice.from
    (s.toUTF8.data.toList.map (fun b => UScalar.ofNatCore b.toNat (by have := b.toBitVec.isLt; exact this)))
    (by rw [List.length_map, Array.length_toList]; exact h)

/-- Convert a `List U32` into an Aeneas `alloc.vec.Vec U32` (when its length fits in `Usize`). -/
def listToVec (xs : List U32) (h : xs.length ≤ Usize.max) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from xs h

/-- Physical lookup of a declaration row `n` in an `Input`'s `env.decls` map via the
fixed extracted `Kernel.storage.Map.get` function. -/
noncomputable def lookupDeclInMap (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (n : U32) :
    Result (Option Kernel.env.Decl) :=
  Kernel.storage.Map.get
    Kernel.U32.Insts.CoreHashHash
    core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    Kernel.U32.Insts.CoreHashHash
    core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    (Kernel.core.borrow.Borrow.Blanket U32)
    Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
    m n

/-- Total number of constructors across all primary families of an `InductiveBlock` (`C = Σ_s c_s`). -/
def indTotalCtors (blk : Kernel.declaration.InductiveBlock) : Nat :=
  blk.types.val.foldl (fun acc ty => acc + ty.constructors.val.length) 0

/-- Public role ordinal of primary family `s` (`0 ≤ s < m`): `s`. -/
def indFormerOrd (s : Nat) : Nat := s

/-- Public role ordinal of constructor `c` of primary family `s`:
`m + Σ_{j < s} c_j + c`. -/
def indCtorOrd (blk : Kernel.declaration.InductiveBlock) (s c : Nat) : Nat :=
  blk.types.val.length +
    ((blk.types.val.take s).foldl (fun acc ty => acc + ty.constructors.val.length) 0) + c

/-- Public role ordinal of primary recursor `T_s.rec`: `m + C + s`. -/
def indRecrOrd (blk : Kernel.declaration.InductiveBlock) (s : Nat) : Nat :=
  blk.types.val.length + indTotalCtors blk + s

/-- Public role ordinal of auxiliary recursor `T_0.rec_(a+1)`: `m + C + m + a`. -/
def indAuxRecrOrd (blk : Kernel.declaration.InductiveBlock) (a : Nat) : Nat :=
  blk.types.val.length + indTotalCtors blk + blk.types.val.length + a

/-- Canonical primary role key order for a submitted declaration:
- for `.Inductive blk`: all primary formers `T_0, ..., T_{m-1}` followed by all constructors
  `T_0.c_0, ..., T_{m-1}.c_{k-1}` (matching ordinals `0..m-1` and `m..m+C-1`, distinct from
  `Declaration::names` used for duplicate checks);
- for all other declarations: the submitted member names in declaration order. -/
def canonicalPrimaryRoleKeys : Kernel.declaration.Declaration → List U32
  | .Axiom sig _ => [sig.«name»]
  | .Definition sig _ _ _ => [sig.«name»]
  | .Theorem sig _ => [sig.«name»]
  | .Opaque sig _ _ => [sig.«name»]
  | .Quotient sig _ => [sig.«name»]
  | .Inductive blk =>
    (blk.types.val.map fun ty => ty.signature.«name») ++
    (blk.types.val.flatMap fun ty => ty.constructors.val.map fun ct => ct.signature.«name»)
  | .MutualDefinitions defs _ =>
    defs.val.map fun d => d.signature.«name»

/-- Strictly increasing by raw `U32.val` (canonical order for diagnostic/unmatched keys). -/
def StrictlySortedU32 : List U32 → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.val < b.val ∧ StrictlySortedU32 (b :: rest)

/-- Strictly increasing lexicographic order on `(ordinal, rawKey)` pairs. -/
def StrictlySortedOrdKey : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | (o₁, k₁) :: (o₂, k₂) :: rest =>
    (o₁ < o₂ ∨ (o₁ = o₂ ∧ k₁ < k₂)) ∧ StrictlySortedOrdKey ((o₂, k₂) :: rest)

/-- Predicate identifying a `.Recursor` row `r` whose key denotes `T_s.rec` for primary family `s`. -/
def isPrimRecRow (preKeys postKeys : Nat → Option Kernel.env.NameKey)
    (blk : Kernel.declaration.InductiveBlock) (s : Nat) (r : U32 × Kernel.env.Decl) : Prop :=
  (match r.2.kind with | .Recursor _ _ _ _ _ _ _ => True | _ => False) ∧
  ∃ ind famName,
    blk.types.val[s]? = some ind ∧
    NameKeyDenotes preKeys ind.signature.«name» famName ∧
    NameKeyDenotes postKeys r.1 (.str famName "rec")

/-- Predicate identifying a `.Recursor` row `r` whose key denotes `T_0.rec_(a+1)`. -/
def isAuxRecRow (preKeys postKeys : Nat → Option Kernel.env.NameKey)
    (blk : Kernel.declaration.InductiveBlock) (a : Nat) (r : U32 × Kernel.env.Decl) : Prop :=
  (match r.2.kind with | .Recursor _ _ _ _ _ _ _ => True | _ => False) ∧
  ∃ ind0 fam0Name,
    blk.types.val[0]? = some ind0 ∧
    NameKeyDenotes preKeys ind0.signature.«name» fam0Name ∧
    NameKeyDenotes postKeys r.1 (.str fam0Name s!"rec_{a + 1}")

/-- Unique canonical delta enumeration order:
never filters executions (any finite set of changed rows admits a unique canonical enumeration),
while rejecting any permuted host witness (including swapping two primary recursors `A.rec`/`B.rec`
or two auxiliary recursors `T.rec_1`/`T.rec_2`):
1. Every present key from `(canonicalPrimaryRoleKeys d).eraseDups` appears first, in the exact
   relative order of `canonicalPrimaryRoleKeys d`.
2. Next (for `.Inductive blk`), every present primary recursor row `T_s.rec` (not in bucket 1),
   ordered strictly by `(s, r.1.val)`.
3. Next (for `.Inductive blk`), every present auxiliary recursor row `T_0.rec_(a+1)` (not in
   buckets 1–2), ordered strictly by `(a, r.1.val)`.
4. Finally, all remaining unmatched rows (none matching buckets 1–3) appear in strictly increasing
   `U32.val` order. -/
def CanonicalDeltaOrder (preKeys postKeys : Nat → Option Kernel.env.NameKey)
    (d : Kernel.declaration.Declaration)
    (installed : List (U32 × Kernel.env.Decl)) : Prop :=
  let primaryKeys := (canonicalPrimaryRoleKeys d).eraseDups
  let presentPrimary := primaryKeys.filter fun k => installed.any fun r => r.1 == k
  ∃ (primaryRows primRecRows auxRecRows extraRows : List (U32 × Kernel.env.Decl)),
    installed = primaryRows ++ primRecRows ++ auxRecRows ++ extraRows ∧
    primaryRows.map Prod.fst = presentPrimary ∧
    (match d with
     | .Inductive blk =>
       (∃ (primOrds : List Nat) (hpl : primOrds.length = primRecRows.length),
         (∀ (i : Fin primRecRows.length),
           let r := primRecRows[i]
           let s := primOrds[i.val]'(by omega)
           r.1 ∉ primaryKeys ∧
           isPrimRecRow preKeys postKeys blk s r ∧
           (∀ s' < s, ¬ isPrimRecRow preKeys postKeys blk s' r)) ∧
         StrictlySortedOrdKey (primOrds.zip (primRecRows.map fun r => r.1.val))) ∧
       (∃ (auxOrds : List Nat) (hal : auxOrds.length = auxRecRows.length),
         (∀ (i : Fin auxRecRows.length),
           let r := auxRecRows[i]
           let a := auxOrds[i.val]'(by omega)
           r.1 ∉ primaryKeys ∧
           (∀ s, ¬ isPrimRecRow preKeys postKeys blk s r) ∧
           isAuxRecRow preKeys postKeys blk a r ∧
           (∀ a' < a, ¬ isAuxRecRow preKeys postKeys blk a' r)) ∧
         StrictlySortedOrdKey (auxOrds.zip (auxRecRows.map fun r => r.1.val))) ∧
       (∀ r ∈ extraRows,
         r.1 ∉ primaryKeys ∧
         (∀ s, ¬ isPrimRecRow preKeys postKeys blk s r) ∧
         (∀ a, ¬ isAuxRecRow preKeys postKeys blk a r))
     | _ =>
       primRecRows = [] ∧
       auxRecRows = [] ∧
       (∀ r ∈ extraRows, r.1 ∉ primaryKeys)) ∧
    StrictlySortedU32 (extraRows.map Prod.fst)

/-- Physical declaration-map delta between `preMap` and `postMap`:
every installed key is present with its exact new row in `postMap` and differed in `preMap`,
every removed key is absent in `postMap` and was present in `preMap` (canonically sorted),
and every key where `lookupDeclInMap postMap k ≠ lookupDeclInMap preMap k` is accounted for in
`installed` or `removed` (no silent failing-lookup escape). -/
def MapDeltaMatches
    (preMap postMap : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (installed : List (U32 × Kernel.env.Decl)) (removed : List U32) : Prop :=
  (installed.map Prod.fst).Nodup ∧
  removed.Nodup ∧
  StrictlySortedU32 removed ∧
  (∀ p ∈ installed,
    lookupDeclInMap postMap p.1 = Result.ok (some p.2) ∧
    lookupDeclInMap preMap p.1 ≠ Result.ok (some p.2)) ∧
  (∀ k ∈ removed,
    lookupDeclInMap postMap k = Result.ok none ∧
    lookupDeclInMap preMap k ≠ Result.ok none) ∧
  (∀ k : U32,
    lookupDeclInMap postMap k ≠ lookupDeclInMap preMap k →
    (∃ d, lookupDeclInMap postMap k = Result.ok (some d) ∧ (k, d) ∈ installed) ∨
    (lookupDeclInMap postMap k = Result.ok none ∧ k ∈ removed))

/-- Between-boundary host transition: allows caller-owned input/token drops and thread-limit
updates while framing all surviving kernel inputs, surviving owned tokens, and owner identities. -/
def HostFrameBetween {c : Call} (st : HostState) (obs : HostObs c) (pre : HostState) : Prop :=
  (∀ iid, pre.inputs iid = if iid ∈ obs.droppedInputs then none else st.inputs iid) ∧
  pre.nextInputId = st.nextInputId ∧
  (∀ tid, pre.tokens tid = if tid ∈ obs.droppedTokens then none else st.tokens tid) ∧
  pre.nextTokenEvent = st.nextTokenEvent ∧
  (∀ iid, pre.activeOwnerIds iid = if iid ∈ obs.droppedInputs then [] else st.activeOwnerIds iid) ∧
  (∀ tid, pre.tokenOwnerIds tid = if tid ∈ obs.droppedTokens then none else st.tokenOwnerIds tid) ∧
  pre.limits = obs.limitsBefore

/-- Frame all inputs other than `iid`, and update input `iid` to `inp'`, preserving all tokens,
owner identities, and thread limits. -/
def FrameUpdateInput (pre post : HostState) (iid : InputId) (inp' : Kernel.parse.Input) : Prop :=
  (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
  post.nextInputId = pre.nextInputId ∧
  post.tokens = pre.tokens ∧
  post.nextTokenEvent = pre.nextTokenEvent ∧
  post.activeOwnerIds = pre.activeOwnerIds ∧
  post.tokenOwnerIds = pre.tokenOwnerIds ∧
  post.limits = pre.limits

/-- M2 process-wide value checkpoint ownership test against `activeOwnerIds` / `tokenOwnerIds`:
`tid` owns the active innermost transaction of `iid` iff its value ID matches the head of
`st.activeOwnerIds iid`. (Independent of erased `Arc<()>` pointer identity.) -/
def OwnsActiveCheckpoint (st : HostState) (iid : InputId) (tid : TokenId) : Prop :=
  ∃ oid rest, st.tokenOwnerIds tid = some oid ∧ st.activeOwnerIds iid = oid :: rest

/-- Single-step M1–M3 transition `StepGraph st ev` of the extracted image:
1. `ev.pre` arises from `st` via `HostFrameBetween st ev.hostObs ev.pre`.
2. `(ev.ret, ev.post)` satisfies the exact graph equation of the fixed Aeneas-extracted function
   in `Kernel.Funs`, framing untouched inputs/tokens, applying by-value moves (`rollbackCp`
   consumes `tid` even on refusal; `commitCp` borrows `tid`), recording physical map deltas on
   `declare`/`commitCp`/`rollbackCp`, and enforcing value-ID M2 ownership (`OwnsActiveCheckpoint`). -/
def StepGraph (st : HostState) (ev : CallEvent) : Prop :=
  HostFrameBetween st ev.hostObs ev.pre ∧
  match ev with
  | ⟨.newInput threads, pre, ret, post, _⟩ =>
    ∃ inp', Kernel.parse.Input.new threads = Result.ok inp' ∧
      ret = pre.nextInputId ∧
      (∀ j, post.inputs j = if j = pre.nextInputId then some inp' else pre.inputs j) ∧
      post.nextInputId = pre.nextInputId + 1 ∧
      post.tokens = pre.tokens ∧
      post.nextTokenEvent = pre.nextTokenEvent ∧
      post.activeOwnerIds = pre.activeOwnerIds ∧
      post.tokenOwnerIds = pre.tokenOwnerIds ∧
      post.limits = pre.limits
  | ⟨.strName iid pfx s, pre, ret, post, _⟩ =>
    ∃ (inp inp' : Kernel.parse.Input) (hs : s.toUTF8.size ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.str_name inp pfx (stringToStr s hs) = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.numName iid pfx k, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.num_name inp pfx k = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.level iid u, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.level inp u = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.node iid e, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.node inp e = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.declare iid d, pre, ret, post, obs⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.declaration.Input.declare inp d = Result.ok (ret, inp') ∧
      MapDeltaMatches inp.env.decls inp'.env.decls obs.installedDelta obs.removedKeys ∧
      CanonicalDeltaOrder (arenaCell inp.env.name_keys) (arenaCell inp'.env.name_keys) d obs.installedDelta ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.flush iid, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.flush inp = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.checkpoint iid, pre, ret, post, _⟩ =>
    ∃ inp inp' rawRet,
      pre.inputs iid = some inp ∧
      Kernel.parse.transaction.Input.checkpoint inp = Result.ok (rawRet, inp') ∧
      match rawRet, ret with
      | .Ok cp, .Ok tid =>
        tid = (pre.nextTokenEvent, 0) ∧
        (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
        post.nextInputId = pre.nextInputId ∧
        (∀ t, post.tokens t = if t = tid then some cp else pre.tokens t) ∧
        post.nextTokenEvent = pre.nextTokenEvent + 1 ∧
        (∀ j, post.activeOwnerIds j =
          if j = iid then pre.nextTokenEvent :: pre.activeOwnerIds j else pre.activeOwnerIds j) ∧
        (∀ t, post.tokenOwnerIds t =
          if t = tid then some pre.nextTokenEvent else pre.tokenOwnerIds t) ∧
        post.limits = pre.limits
      | .Err e₁, .Err e₂ =>
        e₁ = e₂ ∧ FrameUpdateInput pre post iid inp'
      | _, _ => False
  | ⟨.commitCp iid tid, pre, ret, post, obs⟩ =>
    ∃ inp inp' cp,
      pre.inputs iid = some inp ∧
      pre.tokens tid = some cp ∧
      Kernel.parse.transaction.Input.commit_checkpoint inp cp = Result.ok (ret, inp') ∧
      MapDeltaMatches inp.env.decls inp'.env.decls obs.installedDelta obs.removedKeys ∧
      -- `commit_checkpoint` borrows its token: caller retains possession of `tid`.
      (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
      post.nextInputId = pre.nextInputId ∧
      post.tokens = pre.tokens ∧
      post.nextTokenEvent = pre.nextTokenEvent ∧
      post.tokenOwnerIds = pre.tokenOwnerIds ∧
      post.limits = pre.limits ∧
      match ret with
      | .Ok () =>
        OwnsActiveCheckpoint pre iid tid ∧
        (∀ j, post.activeOwnerIds j =
          if j = iid then (pre.activeOwnerIds j).tail else pre.activeOwnerIds j)
      | .Err _ =>
        post.activeOwnerIds = pre.activeOwnerIds ∧
        (¬ OwnsActiveCheckpoint pre iid tid → inp' = inp)
  | ⟨.rollbackCp iid tid, pre, ret, post, obs⟩ =>
    ∃ inp inp' cp,
      pre.inputs iid = some inp ∧
      pre.tokens tid = some cp ∧
      Kernel.parse.transaction.Input.rollback inp cp = Result.ok (ret, inp') ∧
      MapDeltaMatches inp.env.decls inp'.env.decls obs.installedDelta obs.removedKeys ∧
      -- `rollback` consumes its token by value even on a wrong-owner refusal.
      (∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j) ∧
      post.nextInputId = pre.nextInputId ∧
      (∀ t, post.tokens t = if t = tid then none else pre.tokens t) ∧
      post.nextTokenEvent = pre.nextTokenEvent ∧
      (∀ t, post.tokenOwnerIds t = if t = tid then none else pre.tokenOwnerIds t) ∧
      post.limits = pre.limits ∧
      match ret with
      | .Ok () =>
        OwnsActiveCheckpoint pre iid tid ∧
        (∀ j, post.activeOwnerIds j =
          if j = iid then (pre.activeOwnerIds j).tail else pre.activeOwnerIds j)
      | .Err _ =>
        ¬ OwnsActiveCheckpoint pre iid tid ∧
        inp' = inp ∧
        post.activeOwnerIds = pre.activeOwnerIds
  | ⟨.whnfUnder iid params e n, pre, ret, post, _⟩ =>
    ∃ (inp inp' : Kernel.parse.Input) (hp : params.length ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.query.Input.whnf_under inp (listToVec params hp) e n = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.inferUnder iid params e n, pre, ret, post, _⟩ =>
    ∃ (inp inp' : Kernel.parse.Input) (hp : params.length ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.query.Input.infer_under inp (listToVec params hp) e n = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.defEqUnder iid params a b n, pre, ret, post, _⟩ =>
    ∃ (inp inp' : Kernel.parse.Input) (hp : params.length ≤ Usize.max),
      pre.inputs iid = some inp ∧
      Kernel.parse.query.Input.is_def_eq_under inp (listToVec params hp) a b n = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.inspect iid op, pre, ret, post, _⟩ =>
    ∃ inp,
      pre.inputs iid = some inp ∧
      op.run inp = Result.ok ret ∧
      FrameUpdateInput pre post iid inp
  | ⟨.viewOp iid op, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      op.run inp = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.releaseMem iid, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.release_checking_memory inp = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'
  | ⟨.takeRelease iid, pre, ret, post, _⟩ =>
    ∃ inp inp',
      pre.inputs iid = some inp ∧
      Kernel.parse.Input.take_large_checking_release inp = Result.ok (ret, inp') ∧
      FrameUpdateInput pre post iid inp'

/-! ### Physical arena reading via extracted `Arena.try_get` and handle liveness (`Live`) -/

/-- Canonical representation invariant for `UniverseArgs` (`universe_args.rs:8,19-30`):
the public constructor never produces `some v` with an empty vector (empty args use `none`). -/
def UniverseArgsCanonical (us : Kernel.expr_ast.universe_args.UniverseArgs) : Prop :=
  ∀ v, us = some v → v.val ≠ []

/-- Check that every name/level/expression handle embedded in a `Node` lies in-range of the
given arena sizes (`nameCount`, `levelCount`, `nodeCount`) and `UniverseArgs` is canonical. -/
def NodeHandlesLive (nameCount levelCount nodeCount : Nat) : Kernel.expr_ast.Node → Prop
  | .Bound _ => True
  | .Free _ => True
  | .«Sort» u => u.val < levelCount
  | .Const n us =>
    n.val < nameCount ∧
    UniverseArgsCanonical us ∧
    match us with
    | none => True
    | some v => ∀ u ∈ v.val, u.val < levelCount
  | .App f a => f.val < nodeCount ∧ a.val < nodeCount
  | .Lam t b => t.val < nodeCount ∧ b.val < nodeCount
  | .Pi t b => t.val < nodeCount ∧ b.val < nodeCount
  | .Let t v b => t.val < nodeCount ∧ v.val < nodeCount ∧ b.val < nodeCount
  | .Proj n _ s => n.val < nameCount ∧ s.val < nodeCount
  | .Nat _ => True
  | .Str _ => True

/-- Check that every name/level handle embedded in a `Univ` lies in-range. -/
def UnivHandlesLive (nameCount levelCount : Nat) : Kernel.level_ast.Univ → Prop
  | .Zero => True
  | .Succ u => u.val < levelCount
  | .Max a b => a.val < levelCount ∧ b.val < levelCount
  | .IMax a b => a.val < levelCount ∧ b.val < levelCount
  | .Param n => n.val < nameCount

/-- Check that every handle in a `Signature` lies in-range. -/
def SigHandlesLive (nameCount nodeCount : Nat) (sig : Kernel.declaration.Signature) : Prop :=
  sig.«name».val < nameCount ∧
  (∀ p ∈ sig.params.val, p.val < nameCount) ∧
  sig.ty.val < nodeCount

/-- Check that every handle in a `Declaration` lies in-range. -/
def DeclHandlesLive (nameCount nodeCount : Nat) : Kernel.declaration.Declaration → Prop
  | .Axiom sig _ => SigHandlesLive nameCount nodeCount sig
  | .Definition sig val _ _ => SigHandlesLive nameCount nodeCount sig ∧ val.val < nodeCount
  | .Theorem sig val => SigHandlesLive nameCount nodeCount sig ∧ val.val < nodeCount
  | .Opaque sig val _ => SigHandlesLive nameCount nodeCount sig ∧ val.val < nodeCount
  | .Quotient sig _ => SigHandlesLive nameCount nodeCount sig
  | .Inductive blk =>
    ∀ ty ∈ blk.types.val,
      SigHandlesLive nameCount nodeCount ty.signature ∧
      ∀ ct ∈ ty.constructors.val, SigHandlesLive nameCount nodeCount ct.signature
  | .MutualDefinitions defs _ =>
    ∀ d ∈ defs.val, SigHandlesLive nameCount nodeCount d.signature ∧ d.value.val < nodeCount

/-- Arena sizes of an `Input` (`names`, `levels`, `nodes`). -/
structure ArenaSizes where
  nameCount : Nat
  levelCount : Nat
  nodeCount : Nat

/-- Extract the three arena lengths of a live `Input`. -/
def inputArenaSizes (inp : Kernel.parse.Input) : ArenaSizes where
  nameCount := arenaLen inp.env.name_keys
  levelCount := arenaLen inp.t.u.levels
  nodeCount := arenaLen inp.t.scope.packed

/-- Per-event argument liveness & borrow discipline:
own-arena live argument slots, ABI byte/vector length bounds, canonical `UniverseArgs`, and
actual caller possession of tokens. Does NOT require closed terms, matching top tokens, or
successful checks. -/
def LiveEvent (ev : CallEvent) : Prop :=
  match ev.call with
  | .newInput _ => True
  | .strName iid pfx s =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      pfx.val < (inputArenaSizes inp).nameCount ∧
      s.toUTF8.size ≤ Usize.max
  | .numName iid pfx _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      pfx.val < (inputArenaSizes inp).nameCount
  | .level iid u =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      UnivHandlesLive sz.nameCount sz.levelCount u
  | .node iid e =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      NodeHandlesLive sz.nameCount sz.levelCount sz.nodeCount e
  | .declare iid d =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      DeclHandlesLive sz.nameCount sz.nodeCount d
  | .flush iid =>
    ∃ inp, ev.pre.inputs iid = some inp
  | .checkpoint iid =>
    ∃ inp, ev.pre.inputs iid = some inp
  | .commitCp iid tid =>
    ∃ inp cp, ev.pre.inputs iid = some inp ∧ ev.pre.tokens tid = some cp
  | .rollbackCp iid tid =>
    ∃ inp cp, ev.pre.inputs iid = some inp ∧ ev.pre.tokens tid = some cp
  | .whnfUnder iid params e _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      params.length ≤ Usize.max ∧
      (∀ p ∈ params, p.val < sz.nameCount) ∧
      e.val < sz.nodeCount
  | .inferUnder iid params e _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      params.length ≤ Usize.max ∧
      (∀ p ∈ params, p.val < sz.nameCount) ∧
      e.val < sz.nodeCount
  | .defEqUnder iid params a b _ =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      params.length ≤ Usize.max ∧
      (∀ p ∈ params, p.val < sz.nameCount) ∧
      a.val < sz.nodeCount ∧ b.val < sz.nodeCount
  | .inspect iid op =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      let sz := inputArenaSizes inp
      match op with
      | .getDecl n | .nameKey n | .nameText n | .visibleConstant n | .declared n | .repeated n =>
        n.val < sz.nameCount
      | .getLevel l => l.val < sz.levelCount
      | .getNode e => e.val < sz.nodeCount
      | .nameCount | .termCounts | .viewGeneration => True
  | .viewOp iid op =>
    ∃ inp, ev.pre.inputs iid = some inp ∧
      match op with
      | .declarationName n | .displayName n => n.val < (inputArenaSizes inp).nameCount
  | .releaseMem iid =>
    ∃ inp, ev.pre.inputs iid = some inp
  | .takeRelease iid =>
    ∃ inp, ev.pre.inputs iid = some inp

/-- Prefix-wide liveness predicate `Live p`. -/
def Live (p : RustPrefix) : Prop :=
  ∀ ev ∈ p, LiveEvent ev

/-! ### Milestone tiers (`tier`, `Allowed`, `UsesTransactions`) -/

/-- Milestone tier of each call:
1 for creation/builders/declare/flush (M1), 2 for transactions (M2), 3 for queries (M3), 4 for the
M4 calls. -/
def tier : Call → Nat
  | .newInput _          => 1
  | .strName _ _ _       => 1
  | .numName _ _ _       => 1
  | .level _ _           => 1
  | .node _ _            => 1
  | .declare _ _         => 1
  | .flush _             => 1
  | .checkpoint _        => 2
  | .commitCp _ _        => 2
  | .rollbackCp _ _      => 2
  | .whnfUnder _ _ _ _   => 3
  | .inferUnder _ _ _ _  => 3
  | .defEqUnder _ _ _ _ _ => 3
  | .inspect _ _         => 4
  | .viewOp _ _          => 4
  | .releaseMem _        => 4
  | .takeRelease _       => 4

/-- Milestone alphabet `Allowed m`: all calls of tier `≤ m`. -/
def Allowed (m : Nat) (c : Call) : Prop :=
  tier c ≤ m

/-- Whether a call alphabet `A` actually includes any transactional checkpoint call (M2).
Scopes the returned-owners theorem `ReturnedOwners` so it never applies to a query-only alphabet. -/
def UsesTransactions (A : Call → Prop) : Prop :=
  (∃ iid, A (.checkpoint iid)) ∨
  (∃ iid tid, A (.commitCp iid tid)) ∨
  (∃ iid tid, A (.rollbackCp iid tid))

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
  sourceDigest := "6545f6c4fb2b64e33599b8d626a42c1f346c0e44cae6772e20d17b4ab9a4ceb7"
  generatedDigest := "c64f63426f9b73b412fc439fe091bd97013a2a2f3d33520b98d903f9a6cccaa0"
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
  deriving DecidableEq

/-- One consumer of a build in one `argv[0]` mode: its executable and the kernel ABI entries the
compiler-derived inventory finds it calls, through every supported entry point. -/
structure ConsumerBuild where
  mode : String
  executable : ExecutableIdentity
  inventory : List AbiEntry

/-- Identity of a Leap build pairing its kernel image with its elaborator and CLI consumer builds (whose inventories are read by the coverage predicates `InventoryModeled` and `InventoryModeledM6`).
A deployed build: its kernel image and its two consumers, the elaborator with its
worker and the `leap` CLI. The two may share an executable. -/
structure BuildIdentity where
  kernel : KernelImage
  elaborator : ConsumerBuild
  cli : ConsumerBuild

/-- The ABI entry a call invokes. -/
def Call.entry : Call → AbiEntry
  | .newInput _ => .inputNew
  | .strName _ _ _ => .strName
  | .numName _ _ _ => .numName
  | .level _ _ => .level
  | .node _ _ => .node
  | .declare _ _ => .declare
  | .flush _ => .flush
  | .checkpoint _ => .checkpoint
  | .commitCp _ _ => .commitCheckpoint
  | .rollbackCp _ _ => .rollback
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
  | .releaseMem _ => .releaseCheckingMemory
  | .takeRelease _ => .takeLargeCheckingRelease

/-- `LeapAlphabet b`: the calls of an entry either consumer of `b` calls. -/
def LeapAlphabet (b : BuildIdentity) (c : Call) : Prop :=
  c.entry ∈ b.elaborator.inventory ∨ c.entry ∈ b.cli.inventory

/-- Every entry the inventories of `b` name is modeled by some call constructor. -/
def InventoryModeled (b : BuildIdentity) : Prop :=
  ∀ e, e ∈ b.elaborator.inventory ∨ e ∈ b.cli.inventory → ∃ c : Call, c.entry = e

/-- One returned call of build `b`: its kernel is the extracted image and the call follows that
image's graph. -/
def StepPinned (b : BuildIdentity) (st : HostState) (ev : CallEvent) : Prop :=
  b.kernel = extractedImage ∧ StepGraph st ev

/-- `ExecPinned b p` holds iff `p` is generated inductively from the empty host state by
`StepPinned b`. -/
inductive ExecPinned (b : BuildIdentity) : RustPrefix → Prop where
  | nil : ExecPinned b []
  | snoc {p ev} : ExecPinned b p → StepPinned b (endState p) ev → ExecPinned b (p ++ [ev])

end Leap.EndStatement
