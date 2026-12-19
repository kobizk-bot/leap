import Model.ProofParts
import SessionTheory.ListLemmas
import Layered.Stateful.ErrorImportP
import Layered.Stateful.PackedPhys
import Layered.Stateful.WorkerTypedP
import Layered.Stateful.WorkerSoundP
import Layered.Stateful.NativeBackingP
import Layered.Stateful.EvalPollSim
import Layered.Stateful.WorkerPhysWiringP
import Layered.Stateful.QueryLoopP
import Layered.Check.NativeVerdicts
import Layered.Check.VerifierNatRows
import Layered.Check.WorkerRetry
import Layered.Check.DeclsFrame
import Layered.Check.WriterDecodes
import LeapRefinement.Host.SessionPoolHandles
import LeapRefinement.Transfer.Twin.ParseInstallM4
import LeapRefinement.Transfer.Twin.ParseViewsLoops
import LeapRefinement.Transfer.Twin.Declaration
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.StringSchemaM4
import LeapRefinement.Transfer.Twin.NbeStore
import Layered.Stateful.DeclareRewindP
import Layered.Stateful.EngineVerdictKeyP
import Layered.Check.SavedBatch
import Layered.Check.CouplingRows
import Layered.Stateful.Flush
import Layered.Stateful.Query
import Layered.Stateful.Marks
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.EntryReadsWithin
import LeapRefinement.Host.ReadsCores
import Layered.Check.FlushFrames
import LeapRefinement.Host.Accessors
import LeapRefinement.Host.Transfer.Initialization

/-!
# Shared flush, worker, and query simulation

A body that reaches cancellation, pages, borrow, memory, or range claims runs on a legal
cursor (`bodyAt`, `AllReplies (LegalReply …)`). Pool, catch, and draw sites use the connected
reply derivation over the consumed cursor (`SimpleReplies`, `BodyRun`). The reply rules use
`pureSessionProgram.closures`.

A dispatched handle records its work in the reply state. `WorkRunsOK` supplies the checked
outcome of a legal run, and `ReplyOK.waitOk` connects it to the wait. `ReplyOK.catchOk` supplies
the run of the generated catch closure. `JobCheckedOKP` records a run of the generated
`check_job` body.

The site-free coverage, settlement, store-pool, and batch-release frames are in
`Layered.Stateful.Flush`.
-/

namespace Layered.Stateful

open scoped Model.ProofParts

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical Layered.Stateful.HostBridge
open Leap.Statement Leap.Host Leap.Host.PureRun

set_option autoImplicit false
open Leap.Host.Occurrence (Body MBody)
open Leap.Refinement.Fixpoint

/-- A run of the pure body `b` that consumes the replies `used` and leaves `rest` unread, returning `a`. At a public
entry `rest = []`; a nested run threads the reply state over `used`. -/
def BodyRun {α : Type} (b : Body pureSignature α) (used rest : Cursor pureSignature) (a : α) : Prop :=
  b.eval b.entry (used ++ rest) = Result.ok (a, rest)

/-- A reply derivation over a concatenated cursor splits at the boundary. -/
theorem SimpleReplies.split {c : PureClosures} {o : Option InputId} {σ σ'' : ReplyState}
    {q₁ q₂ : Cursor pureSignature} (h : SimpleReplies c o σ (q₁ ++ q₂) σ'') :
    ∃ σ', SimpleReplies c o σ q₁ σ' ∧ SimpleReplies c o σ' q₂ σ'' := by
  induction q₁ generalizing σ with
  | nil => exact ⟨σ, .nil, h⟩
  | cons r q ih =>
    cases h with
    | cons hr hrest =>
      obtain ⟨σ', h1, h2⟩ := ih hrest
      exact ⟨σ', .cons hr h1, h2⟩

/-- A run of a sequence of bodies splits its consumed replies between the first body and the continuation. -/
theorem BodyRun.bind {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {used rest : Cursor pureSignature} {a : β}
    (h : BodyRun (b.bind g) used rest a) :
    ∃ x u₁ u₂, used = u₁ ++ u₂ ∧ BodyRun b u₁ (u₂ ++ rest) x ∧ BodyRun (g x) u₂ rest a := by
  unfold BodyRun at h
  obtain ⟨x, mid, h1, h2⟩ := body_bind_ok h
  obtain ⟨u₂, hu₂⟩ := body_prefix _ _ h2
  obtain ⟨u₁, hu₁⟩ := body_prefix _ _ h1
  subst hu₂
  have hused : used = u₁ ++ u₂ := by
    have := hu₁
    rw [← List.append_assoc] at this
    exact List.append_cancel_right this
  subst hused
  refine ⟨x, u₁, u₂, rfl, ?_, ?_⟩
  · unfold BodyRun; rw [List.append_assoc] at h1; exact h1
  · unfold BodyRun; exact h2

/-- `body_lift_ok` for a lifted step whose entry frame has been reduced to `()`. -/
theorem body_lift_ok' {α : Type} {v : Result α} {q rest : Cursor pureSignature} {a : α}
    (h : (Body.lift (σ := pureSignature) v).eval () q = Result.ok (a, rest)) : v = Result.ok a ∧ rest = q :=
  Leap.Host.PureRun.body_lift_ok h

/-- A body run that leaves `rest` unread runs the same on the consumed replies alone. -/
theorem BodyRun.bodyAt {α : Type} {b : Body pureSignature α} {used rest : Cursor pureSignature} {a : α}
    (h : BodyRun b used rest a) : bodyAt b used = Result.ok a :=
  Leap.Host.PureRun.bodyAt_truncate h

/-- A run of a lifted step followed by a body: the lifted value feeds the body, which consumes all the replies. -/
theorem BodyRun.lift_bind {α β : Type} {v : Result α} {g : α → Body pureSignature β}
    {used rest : Cursor pureSignature} {a : β}
    (h : BodyRun ((Body.lift v).bind g) used rest a) :
    ∃ x, v = Result.ok x ∧ BodyRun (g x) used rest a :=
  Leap.Host.PureRun.body_bind_lift_ok h

/-- A run of a lifted step consumes no replies. -/
theorem BodyRun.lift {α : Type} {v : Result α} {used rest : Cursor pureSignature} {a : α}
    (h : BodyRun (Body.lift v) used rest a) : v = Result.ok a ∧ used = [] := by
  obtain ⟨hv, hr⟩ := Leap.Host.PureRun.body_lift_ok h
  exact ⟨hv, by simpa using hr⟩

/-- A body run that leaves `rest` unread runs on the consumed replies alone and leaves none. -/
theorem BodyRun.truncate {α : Type} {b : Body pureSignature α} {used rest : Cursor pureSignature} {a : α}
    (h : BodyRun b used rest a) : b.eval b.entry used = Result.ok (a, []) :=
  Leap.Host.PureRun.body_truncate b h

/-- A run of a body followed by a lifted step: the body consumes all the replies, and the lifted step maps its value. -/
theorem BodyRun.bind_lift {α β : Type} {b : Body pureSignature α} {f : α → Result β}
    {used rest : Cursor pureSignature} {a : β}
    (h : BodyRun (b.bind fun x => Body.lift (f x)) used rest a) :
    ∃ x, BodyRun b used rest x ∧ f x = Result.ok a := by
  unfold BodyRun at h ⊢
  obtain ⟨x, mid, h1, h2⟩ := body_bind_ok h
  obtain ⟨hv, hmid⟩ := body_lift_ok h2
  subst hmid
  exact ⟨x, h1, hv⟩

/-! ### Raw arena equality across the batch -/

/-- Two term stores hold the same decoded cells and level values (`TermsCellsEq`) and the same raw values in the six
node arenas (`TermArenasEq`), with the same flat backing on the universe map. The cells and raw values
are what a fork (`terms_fork_leased_phys_frame`), a freeze and a rewind to a checkpoint
(`terms_rewind_phys_frame`) keep. -/
def TermsForkEq (t₁ t₂ : term.Terms) : Prop :=
  TermsCellsEq t₁ t₂ ∧ TermArenasEq t₁.scope t₂.scope ∧
    t₁.u.map.base.flat = t₂.u.map.base.flat

/-- Single-base-image coherence (`snapshot/encode.rs:40-59`, `storage.rs:106-127`): every
image-backed page cache and packed hint index in `s` comes from the unique backing `flat.Image`
`baseImg` (so `baseImg = none` allows both unsealed in-memory bases and sealed chunked bases with
`pages = none` produced by `freeze`/`thaw`, and `shared_base_image` never copies from a mismatched
image regardless of `Arc::ptr_eq`). -/
def SingleBaseImage (s : parse.Input) (baseImg : Option (alloc.sync.Arc flat.Image)) : Prop :=
  let baseMatches {T : Type} (b : storage.Base T) : Prop :=
    ∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → baseImg = some pg.cache.image
  let mapMatches {K V : Type} (m : storage.Map K V) : Prop :=
    ∀ fa, m.flat = some fa → baseMatches fa.entries
  baseMatches s.t.scope.packed.base ∧
  baseMatches s.t.scope.extra.base ∧
  baseMatches s.t.scope.level_args.base ∧
  baseMatches s.t.scope.wide_masks.base ∧
  baseMatches s.t.scope.nats.base ∧
  baseMatches s.t.scope.strs.base ∧
  baseMatches s.t.scope.free_bounds.base ∧
  baseMatches s.t.u.levels.base ∧
  baseMatches s.env.names.base ∧
  baseMatches s.env.name_keys.base ∧
  mapMatches s.t.u.map.base ∧
  mapMatches s.env.name_map ∧
  mapMatches s.env.name_intern ∧
  mapMatches s.env.decls ∧
  ∀ hi, s.t.scope.hints.packed = some hi → baseImg = some hi.image

theorem checkedChildLevelMapBase {t₀ t t' : term.Terms}
    (base : LevelMapBaseOK t₀) (fork : TermsForkEq t t₀)
    (keep : Layered.Session.MapKeep t t') : LevelMapBaseOK t' :=
  (base.of_mapKeep fork.2.2).of_mapKeep keep

structure FlushPhysical (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unleased : Unleased s
  compactNone : s.env.compact_name_intern = none
  levelMapBase : LevelMapBaseOK s.t
  hintIndex : HintIndexOK s.t.scope.hints s.t.scope s.env.names
  depsTail : MemoTailClear s.dependencies
  nameMapFlat : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  declsFlat : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  closuresFlat : ∀ current, s.views.current = some current →
    FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures

structure FlushInput (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  notFailed : s.transaction_failed = false ∧ k.failed = false
  phys : FlushPhysical s g.rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE g.rows
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  caches : RepCaches s g
  jobs : RepJobs s k g

structure SafeRowsFor (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  complete : ∀ r ∈ Model.logical k.entries, ∃ h d, g.rows h = some d ∧ DenotesRow s d r
  sound : ∀ h d, g.rows h = some d → d.unsafe_ = false → d.«partial» = false →
    ∃ r ∈ Model.logical k.entries, DenotesRow s d r

theorem SafeRowsFor.of_rows {s : parse.Input} {k : Model.K} {g : RepGhost}
    {rs : List Model.Row}
    (complete : ∀ r ∈ rs, ∃ h d, g.rows h = some d ∧ DenotesRow s d r)
    (sound : ∀ h d, g.rows h = some d → ∃ r ∈ rs, DenotesRow s d r)
    (safe : rs.filter Model.Row.safe = Model.logical k.entries) : SafeRowsFor s k g := by
  constructor
  · intro r hr
    rw [← safe] at hr
    exact complete r (List.mem_filter.mp hr).1
  · intro h d hd hu hp
    obtain ⟨r, hr, den⟩ := sound h d hd
    refine ⟨r, safe ▸ List.mem_filter.mpr ⟨hr, ?_⟩, den⟩
    simp [Model.Row.safe, ← den.unsafeEq, ← den.partialEq, hu, hp]

theorem SafeRowsFor.prefix {s : parse.Input} {k : Model.K} {g : RepGhost}
    (h : SafeRowsFor s k g) (idx : Nat) :
    ∀ r ∈ Model.logical (k.entries.take idx), ∃ n d, g.rows n = some d ∧ DenotesRow s d r := by
  intro r hr
  apply h.complete
  simp only [Model.logical, List.mem_filter, List.mem_flatMap] at hr ⊢
  obtain ⟨⟨e, he, er⟩, safe⟩ := hr
  exact ⟨⟨e, List.mem_of_mem_take he, er⟩, safe⟩

theorem SafeRowsFor.cone {s : parse.Input} {k : Model.K} {g : RepGhost}
    (h : SafeRowsFor s k g) (idx : Nat) (e : Model.Entry) :
    ∀ r ∈ Model.cone e.spelled (k.entries.take idx) e.decl e.rows,
      ∃ n d, g.rows n = some d ∧ DenotesRow s d r :=
  fun r hr => h.prefix idx r ((Model.cone_sublist e.spelled _ e.decl e.rows).subset hr)

theorem session_supplier {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : Rep s k g ctr) : FlushInput s k g ∧ SafeRowsFor s k g := by
  obtain ⟨ready, good, phys, rows, marks, caches, jobs⟩ := h
  have p := phys.core
  obtain ⟨_, _, _, _, _, _, _, _, map, _, _, nmFlat, _, declFlat⟩ := p.unpacked
  have levelMap : LevelMapBaseOK s.t := by
    intro fm hf
    rw [map] at hf
    cases hf
  have hintIndex : HintIndexOK s.t.scope.hints s.t.scope s.env.names := by
    intro hi hh
    rw [p.freshBase.1] at hh
    cases hh
  have nameMapFlat : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro fm hf
    change s.env.name_map.flat = some fm at hf
    rw [nmFlat] at hf; cases hf
  have declsFlat : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro fm hf
    change s.env.decls.flat = some fm at hf
    rw [declFlat] at hf; cases hf
  exact ⟨⟨⟨ready, good⟩,
    ⟨p.terms, p.termNames, p.envRows, p.keys, p.envNames, p.envHandles, p.quotValid,
      p.unleased, p.compactNone, levelMap, hintIndex, p.depsTail,
      nameMapFlat, declsFlat,
      fun _ hc => by rw [marks.views.current] at hc; cases hc⟩,
    phys.partialShape, phys.live, marks.journaled, caches, jobs⟩,
    SafeRowsFor.of_rows rows.complete rows.sound rfl⟩

theorem declared_agrees {s out : parse.Input} {rows : U32 → Option env.Decl}
    (before : EnvRows s.env rows) (after : EnvRows out.env rows) (views : out.views = s.views)
    (n : U32) : Declared out n ↔ Declared s n :=
  ⟨fun h => declared_of_rows before views.symm h (declared_rows after h),
    fun h => declared_of_rows after views h (declared_rows before h)⟩

/-- A worker diagnostic is well formed in the batch's names. If the entry strings are valid,
its attached term store also has valid strings. -/
def SettlementErrorOK (entry : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str))
    (err : error_ast.Error error.Diagnostic) : Prop :=
  ErrorPhysOK err names ∧
  (TermStringsUtf8 entry → ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)

private theorem SettlementErrorOK.without_storage {entry : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {err : error_ast.Error error.Diagnostic}
    (plain : errorStorage err = none) : SettlementErrorOK entry names err := by
  simp [SettlementErrorOK, ErrorPhysOK, plain]

/-! ### Checked jobs and worker outcomes over pure runs -/

/-- A queued job has an accepting legal `check_job` run from a physical fork of `s₀.t` and a
pooled store entry. -/
def JobCheckedOKP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (job : parse.Job) : Prop :=
  ∃ (t t' : term.Terms) (st st' : nbe.Store) (q : Cursor pureSignature),
    TermsPhysOK t ∧ TermsForkEq t s₀.t ∧
    StorePoolEntryOK s₀ rows st ∧
    AllReplies (LegalReply pureSessionProgram.closures o) q ∧
    bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', .Ok ())

/-- Every schedule position covered by `covered` maps under `order` to an in-range job index whose
job satisfies `JobCheckedOKP o s₀ rows ev job`. -/
def CoveredJobsCheckedP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (jobs : List parse.Job)
    (order : List Usize) (covered : List (Usize × Usize)) : Prop :=
  ∀ seg ∈ covered, ∀ (pos : Nat), seg.1.val ≤ pos → pos < seg.2.val →
    ∃ (origIdx : Usize) (job : parse.Job),
      order[pos]? = some origIdx ∧
      jobs[origIdx.val]? = some job ∧
      JobCheckedOKP o s₀ rows ev job

def WorkerOutcomeOKP (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (batch : parse.Batch) (outcome : WorkerOutcome) : Prop :=
  let (r, st, _, _, cov) := outcome
  StorePhysOK st s₀.t.scope batch.env.names ∧
  StorePoolEntryOK s₀ rows st ∧
  CoveredJobsCheckedP o s₀ rows batch.env batch.jobs.val batch.order.val cov.val ∧
  (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err batch.env.names) ∧
  (TermStringsUtf8 s₀.t → ∀ idx err, r = .Err (idx, err) →
    ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)

def WorkRunsOK (o : Option InputId) (s₀ : parse.Input) (rows : U32 → Option env.Decl)
    (batch : parse.Batch) (work : parse.Work) : Prop :=
  ∀ (σw σw' : ReplyState) (qw : Cursor pureSignature) (outcome : WorkerOutcome) (b : Bool),
    σw.handles = [] → SimpleReplies pureSessionProgram.closures o σw qw σw' →
    pureSessionProgram.closures.workRun work qw = .ok ((outcome, b), []) →
    WorkerOutcomeOKP o s₀ rows batch outcome

/-- The work `dispatch_batch` hands to a worker for `batch`: the batch's jobs, order and environment snapshot, a term
fork of `s₀`'s terms and a pooled store, with the premises of the worker's run. -/
def WorkReady (s₀ : parse.Input) (g : RepGhost) (batch : parse.Batch) (work : parse.Work) : Prop :=
  work.jobs = batch.jobs ∧ work.order = batch.order ∧ work.env = batch.env ∧
  (∀ j ∈ work.jobs.val, j ∈ s₀.jobs.val) ∧
  TermsPhysOK work.terms ∧ TermNamesIn work.terms work.env.names ∧ TermsForkEq work.terms s₀.t ∧
  HintIndexOK work.terms.scope.hints work.terms.scope work.env.names ∧
  EnvRows work.env g.rows ∧ EnvNamesIn g.rows (arenaLen work.env.names) ∧
  FlushNameKeysOK work.env ∧ EnvSnapshotOf work.env s₀.env ∧
  StorePhysOK work.store work.terms.scope work.env.names ∧ StorePoolEntryOK s₀ g.rows work.store ∧
  ∀ j ∈ work.jobs.val, ContextNamesIn j.context work.env.names ∧
    DeclNamesIn (arenaLen work.env.names) j.decl

structure CheckJobPost (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (st' : nbe.Store) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) : Prop where
  terms : TermsPhysOK t'
  names : TermNamesIn t' ev.names
  termsPrefix : TermsPrefix t t'
  backing : Layered.Stateful.TermsBackingKept t t'
  mapKeep : Layered.Session.MapKeep t t'
  levelMapBase : LevelMapBaseOK t'
  hintIndex : HintIndexOK t'.scope.hints t'.scope ev.names
  store : StorePhysOK st' t'.scope ev.names
  checked : CheckedStoreOK t' ev ctx st'
  error : ∀ err, r = .Err err → ErrorPhysOK err ev.names
  strings : TermStringsUtf8 t → TermStringsUtf8 t'
  errorStrings : TermStringsUtf8 t → ∀ err, r = .Err err →
    ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms

structure CheckOnePost (s₀ : parse.Input) (g : RepGhost) (t t' : term.Terms)
    (ev : env.Environment) (st' : nbe.Store) (job : parse.Job) (base : term.TermsCheckpoint)
    (o : Option InputId) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) : Prop where
  terms : TermsPhysOK t'
  names : TermNamesIn t' ev.names
  termsPrefix : TermsPrefix t t'
  mapKeep : Layered.Session.MapKeep t t'
  levelMapBase : LevelMapBaseOK t'
  hintIndex : HintIndexOK t'.scope.hints t'.scope ev.names
  store : StorePhysOK st' s₀.t.scope ev.names
  pool : StorePoolEntryOK s₀ g.rows st'
  checked : r = .Ok () → TermsForkEq t' t ∧ term.Terms.checkpoint t' = .ok base ∧
    JobCheckedOKP o s₀ g.rows ev job
  error : ∀ err, r = .Err err → ErrorPhysOK err ev.names
  strings : TermStringsUtf8 t → TermStringsUtf8 t'
  errorStrings : TermStringsUtf8 t → ∀ err, r = .Err err →
    ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms

theorem packedHintsKept {t t' : term.Terms} (h : Layered.Stateful.TermsBackingKept t t') :
    t'.scope.hints.packed = t.scope.hints.packed := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, eq, -⟩ := h
  exact eq

theorem baseLenKept {t t' : term.Terms} (h : Layered.Stateful.TermsBackingKept t t') :
    t'.scope.base_len = t.scope.base_len := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, eq, -⟩ := h
  exact eq

theorem forkPackedHints {t child owner : term.Terms} {lease : term.TermsLease}
    (call : term.Terms.fork_leased t = .ok ((child, lease), owner)) :
    child.scope.hints.packed = t.scope.hints.packed ∧ owner.scope.hints.packed = t.scope.hints.packed := by
  unfold term.Terms.fork_leased at call
  obtain ⟨⟨⟨sc, sl⟩, scOwner⟩, scRun, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨u, ll, ml⟩, uOwner⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨inst, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold scope_backend.Storage.fork_leased at scRun
  iterate 7 obtain ⟨_, _, scRun⟩ := bind_eq_ok scRun
  obtain ⟨⟨⟨hints, hl⟩, hintsOwner⟩, hintsRun, scRun⟩ := bind_eq_ok scRun
  iterate 5 obtain ⟨_, _, scRun⟩ := bind_eq_ok scRun
  cases Result.ok_injective scRun
  unfold scope_backend.TermHints.fork_leased at hintsRun
  iterate 2 obtain ⟨_, _, hintsRun⟩ := bind_eq_ok hintsRun
  obtain ⟨cloned, clone, hintsRun⟩ := bind_eq_ok hintsRun
  cases Result.ok_injective hintsRun
  have eq : core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArc hint_index.HintIndex)
      t.scope.hints.packed = .ok t.scope.hints.packed := by
    cases t.scope.hints.packed <;>
      simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone, bind_ok]
  exact ⟨Result.ok_injective (clone.symm.trans eq), rfl⟩

theorem forkHintIndexOK {t child owner : term.Terms} {lease : term.TermsLease}
    {names snapshotNames : verified_arena.Arena (alloc.sync.Arc Str)}
    (prior : HintIndexOK t.scope.hints t.scope names)
    (call : term.Terms.fork_leased t = .ok ((child, lease), owner))
    (same : TermsForkEq child t) (nameLen : arenaLen snapshotNames = arenaLen names) :
    HintIndexOK child.scope.hints child.scope snapshotNames := by
  intro hi hit
  rw [same.1.2.2.1, nameLen]
  exact prior hi ((forkPackedHints call).1.symm.trans hit)

private theorem pool_for_job {s : parse.Input} {k : Model.K} {g : RepGhost}
    {job : parse.Job} {st selected : nbe.Store}
    (jobs : RepJobs s k g) (mem : job ∈ s.jobs.val)
    (old : StorePoolEntryOK s g.rows st)
    (select : nbe.Store.for_context st job.context = .ok selected) :
    StorePoolEntryOK s g.rows selected ∧ selected.generation = some job.context.generation := by
  have valid := jobs.jobs job mem
  have holder := old.holder
  obtain ⟨_, _, selectedHolder⟩ := for_context_verdicts valid.known holder select
  have selectedGen : selected.generation = some job.context.generation := by
    obtain ⟨_, _, _, _, _, _, _, _, fields⟩ := store_for_context_spec select
    rw [fields]
  have selectedInv : ∃ G, StoreInv (staticWorld s.t s.env job.context job.context.known) G selected s.env ∧
      ∀ lid, G.locals selected.context.val lid = none := by
    rcases old with ⟨_, _, values⟩ | ⟨tag, gen, _, _, _, _, values⟩
    · exact select_in_reader (G := Ghost.init) valid.known holder (fun _ => values _ _) (fun _ _ => rfl) select
    · by_cases same : tag.generation = job.context.generation
      · obtain ⟨_, _, G, _, _, _, inv, locals⟩ := values s.env job.context (.queued mem) same
        exact select_in_reader valid.known holder (fun _ => ⟨_, inv⟩) (fun _ => locals) select
      · have different : ¬ (st.generation = none ∨ st.generation = some job.context.generation) := by
          rw [gen]
          simp [same]
        exact select_in_reader (G := Ghost.init) valid.known holder
          (fun h => (different h).elim) (fun _ _ => rfl) select
  refine ⟨.inr ⟨job.context, selectedGen, valid.dead.1, valid.dead.2, selectedHolder, ?_, ?_⟩, selectedGen⟩
  · intro n hit
    obtain ⟨d, declared⟩ := selectedHolder.has_decl hit
    exact valid.env.rowsNamed n d (Result.ok_injective ((valid.env.table.map n).symm.trans declared))
  · intro reader ctx reads generation
    have compatible : reader = s.env ∧ ctx = job.context := by
      cases reads with
      | captured => exact ⟨rfl, (jobs.gensCached job mem generation).symm⟩
      | queued other => exact ⟨rfl, (jobs.gens job mem _ other generation).symm⟩
    obtain ⟨rfl, rfl⟩ := compatible
    obtain ⟨G, inv, locals⟩ := selectedInv
    exact ⟨rfl, g.rows, G, fun _ => rfl, valid.known.knownOK, valid.env, inv, locals⟩

private theorem release_values_src {o : Option InputId} {q rest : Cursor pureSignature}
    {st out : nbe.Store}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : (Twin.Body.Kernel.nbe.Store.release_values st).eval
      (Twin.Body.Kernel.nbe.Store.release_values st).entry q = .ok (out, rest)) :
    nbe.Store.release_values st = .ok out := by
  unfold Twin.Body.Kernel.nbe.Store.release_values at hrun
  obtain ⟨⟨native, _⟩, hn, afterNative⟩ := body_bind_lift_ok hrun
  obtain ⟨⟨signatures, _⟩, hs, afterSigs⟩ := body_bind_lift_ok afterNative
  obtain ⟨clean, mid, cleanRun, tailRun⟩ := body_bind_ok afterSigs
  have cleanSource := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src hq cleanRun
  obtain ⟨endEq, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
  unfold nbe.Store.release_values
  simp only [hn, hs, cleanSource, bind_ok]
  exact endEq

-- A worker installs its job budget before running check_typed.
private theorem workerEngine_new_normalize_budget_src {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafeFlag partialFlag : Bool} {en : nbe.Engine}
    {q rest : Cursor pureSignature}
    (dead : ctx.live = false)
    (run : let b := Twin.Body.Kernel.nbe.Engine.new cfg t frozen ev ctx s params unsafeFlag partialFlag
      b.eval b.entry q = .ok (en, rest)) :
    ∃ budget, limits.Budget.unlimited = .ok budget ∧
      nbe.Engine.new cfg t frozen ev ctx s params unsafeFlag partialFlag =
        .ok { en with budget := budget } := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.new.eq_body] at run
  rw [nbe.Engine.new.eq_def]
  obtain ⟨pick, picked, run⟩ := body_bind_lift_ok run
  rcases lastScope : s.last_scope with ⟨past, first, second, scope⟩
  simp only [lastScope] at picked ⊢
  change ∃ budget, limits.Budget.unlimited = .ok budget ∧
    Aeneas.Std.bind (if (scope != 0#u32) = true then _ else _) _ =
      .ok { en with budget := budget }
  erw [picked, bind_ok]
  obtain ⟨⟨F,V,C,S,id⟩, selected, run⟩ := body_bind_lift_ok run
  simp only [lastScope] at selected
  erw [selected, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have ctxSame : C = ctx := by
    cases pick with
    | inl _ =>
      dsimp only at selected
      iterate 8 obtain ⟨_, _, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective selected
      rfl
    | inr saved =>
      cases Result.ok_injective selected
      split at picked
      · obtain ⟨stage, hstage, picked⟩ := bind_eq_ok picked
        cases stage <;> dsimp only at picked
        · cases Result.ok_injective picked
        · cases Result.ok_injective picked
          split at hstage
          · obtain ⟨next, hnext, hstage⟩ := bind_eq_ok hstage
            cases next <;> dsimp only at hstage
            · cases Result.ok_injective hstage
            · cases Result.ok_injective hstage
              split at hnext
              · obtain ⟨same, _, hnext⟩ := bind_eq_ok hnext
                split at hnext
                · cases Result.ok_injective hnext
                  rfl
                · cases Result.ok_injective hnext
              · cases Result.ok_injective hnext
          · cases Result.ok_injective hstage
      · cases Result.ok_injective picked
  subst C
  obtain ⟨known, _, knownRun, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.Known.new.eq_body, Twin.Body.Kernel.synthetic.known.eq_body] at knownRun
  have knownEq := (body_lift_ok ((body_dite_neg (by simp [dead])).symm.trans knownRun)).1
  change Result.ok ctx.known = .ok known at knownEq
  have sourceKnown : nbe.Known.new V ctx = .ok known := (known_new_nonlive dead).trans knownEq
  rw [sourceKnown, bind_ok]
  iterate 10
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨infer, mkInfer, run⟩ := body_bind_lift_ok run
  obtain ⟨eval, mkEval, run⟩ := body_bind_lift_ok run
  have sameTable : eval = infer := Result.ok_injective (mkEval.symm.trans mkInfer)
  subst eval
  rw [mkInfer, bind_ok]
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  let budget : limits.Budget :=
    { left := core.num.U64.MAX, cancel := ⟨⟨1, false⟩⟩, reached := none }
  have budgetRun : limits.Budget.unlimited = .ok budget := by
    unfold limits.Budget.unlimited limits.CancelToken.never limits.NEVER budget
    simp only [bind_ok]
  erw [budgetRun]
  have finish := (body_lift_ok run).1
  obtain ⟨_, hm, finish⟩ := bind_eq_ok finish
  obtain ⟨_, keys, finish⟩ := bind_eq_ok finish
  obtain ⟨_, closures, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  refine ⟨budget, rfl, ?_⟩
  erw [bind_ok, bind_ok, hm, bind_ok, keys, bind_ok, closures, bind_ok]

private theorem workerEngine_new_key {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafeFlag partialFlag : Bool} {en : nbe.Engine}
    {q rest : Cursor pureSignature}
    (dead : ctx.live = false)
    (run : let b := Twin.Body.Kernel.nbe.Engine.new cfg t frozen ev ctx s params unsafeFlag partialFlag
      b.eval b.entry q = .ok (en, rest)) :
    en.s.verdict_known = ctx.known := by
  obtain ⟨_, _, source⟩ := workerEngine_new_normalize_budget_src dead run
  obtain ⟨_, _, _, known, _, _, _, _, key, _⟩ := engine_new_overlay_fields source
  exact key.trans (Result.ok_injective (known.symm.trans (known_new_nonlive dead)))

private theorem workerDeclarationLoop_key
    {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s store : nbe.Store} {decl : env.Decl} {value : Option U32}
    {isTheorem : Bool} {limits : limits.Limits}
    {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (dead : ctx.live = false)
    (inputKey : s.verdict_known = ctx.known)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.check.check_declaration_loop t ev ctx s decl value isTheorem limits
      b.eval b.entry q = .ok ((out, store, verdict), rest)) :
    store.verdict_known = s.verdict_known := by
  dsimp only at run
  rw [Twin.Body.Kernel.check.check_declaration_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : term.Terms × env.Environment × synthetic.Context × nbe.Store ×
      env.Decl × Option U32 × Bool × Kernel.limits.Limits) qc
      (out : term.Terms × nbe.Store × core.result.Result Unit (error_ast.Error error.Diagnostic)) _ =>
      p.2.2.1.live = false →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      p.2.2.2.1.verdict_known = p.2.2.1.known →
      out.2.1.verdict_known = p.2.2.2.1.verdict_known)
    _ ?_ () _ q (out, store, verdict) rest run dead legal inputKey
  intro _ ⟨t, ev, ctx, store, d, value, isThm, limits⟩ calls ih q out rest run dead legal inputKey
  dsimp only at run dead inputKey ⊢
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨en, _, newRun, run⟩ := bind_body_ok run
  have key := workerEngine_new_key dead newRun
  obtain ⟨_, cut⟩ := body_prefix _ _ newRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨en₁, mode, run⟩ := bind_lift_ok run
  unfold nbe.Engine.native_on_demand at mode
  cases Result.ok_injective mode
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  obtain ⟨en₂, limited, run⟩ := bind_lift_ok run
  unfold nbe.Engine.limit_recursion at limited
  obtain ⟨_, _, limited⟩ := bind_eq_ok limited
  cases Result.ok_injective limited
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  obtain ⟨_, started, run⟩ := bind_lift_ok run
  obtain ⟨threshold, rfl⟩ := Layered.Check.attempt_fields started
  obtain ⟨⟨r, checked⟩, _, typed, run⟩ := bind_body_ok run
  have checkedKey := (check_typed_verdict_knownP legal typed).trans key
  obtain ⟨_, cut⟩ := body_prefix _ _ typed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨r', _, run⟩ := bind_lift_ok run
  obtain ⟨pending, _, run⟩ := bind_lift_ok run
  obtain ⟨parts, partsEq, run⟩ := bind_lift_ok run
  unfold nbe.Engine.into_parts at partsEq
  cases Result.ok_injective partsEq
  cases pending with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    exact checkedKey.trans inputKey.symm
  | some op =>
    obtain ⟨⟨verdicts, writeBack⟩, writeBackRun, run⟩ := bind_lift_ok run
    unfold nbe.Store.verdicts at writeBackRun
    cases Result.ok_injective writeBackRun
    obtain ⟨⟨settledDecls, terms, native⟩, mid, authorized, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ authorized
    exact (ih () _ mid out rest (MBody.evalWith_call_ok run) dead
      (allReplies_suffix (cut ▸ legal)) checkedKey).trans (checkedKey.trans inputKey.symm)

/-- The returning checker store keeps the queued context’s native verdict key. -/
theorem check_job_verdict_knownP
    {t out : term.Terms} {ev : env.Environment} {s store : nbe.Store} {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : bodyAt (Twin.Body.Kernel.parse.check_job t ev s job) q = .ok (out, store, r)) :
    store.verdict_known = job.context.known := by
  obtain ⟨tail, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.parse.check_job.eq_body] at run
  obtain ⟨ctx, ctxEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context = .ok ctx at ctxEq
  cases Result.ok_injective ctxEq
  obtain ⟨selected, _, select, run⟩ := body_bind_ok run
  obtain ⟨known, _, _, knownRun, _, _, _, _, selectedFields⟩ :=
    store_for_context_spec (Leap.Host.Transfer.nbe.Store.for_context_src legal select)
  unfold synthetic.Context.impl.known at knownRun
  obtain ⟨_, _, knownRun⟩ := bind_eq_ok knownRun
  cases Result.ok_injective knownRun
  have selectedKey : selected.verdict_known = job.context.known := by
    rw [selectedFields]
  obtain ⟨_, cut⟩ := body_prefix _ _ select
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨ctx, ctxEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context = .ok ctx at ctxEq
  cases Result.ok_injective ctxEq
  obtain ⟨d, _, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.check.check_declaration.eq_body] at run
  obtain ⟨live, liveEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context.live = .ok live at liveEq
  cases Result.ok_injective liveEq
  obtain ⟨_, asserted, run⟩ := body_bind_lift_ok run
  have dead : job.context.live = false := by
    simpa using (Layered.Terms.massert_ok (b := (!job.context.live) = true) asserted)
  obtain ⟨⟨mid, checked, verdict⟩, _, check, run⟩ := body_bind_ok run
  have key := (workerDeclarationLoop_key dead selectedKey legal check).trans selectedKey
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨ret, _⟩ := body_lift_ok run
  cases Result.ok_injective ret
  exact key


private theorem workerEngine_config_inv {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {G : Ghost} {Δ : Ctx} (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (depth : U32) (budget : limits.Budget) (threshold : Usize) :
    let configured := { en with native := nbe.Native.OnDemand, depth_limit := depth, budget, region_at := threshold }
    Inv (engineWorld configured) G Δ configured ∧ OuterOK rows configured := by
  let configured := { en with native := nbe.Native.OnDemand, depth_limit := depth, budget, region_at := threshold }
  change Inv (engineWorld configured) G Δ configured ∧ OuterOK rows configured
  have world : engineWorld configured = engineWorld en := engineWorld_congr rfl rfl rfl rfl
  have outer' : OuterOK rows configured :=
    ⟨outer.store, outer.levels, outer.inst, outer.nodes, outer.declMeta, outer.env, outer.known,
      by rw [world]; exact outer.nat⟩
  refine ⟨?_, outer'⟩
  rw [world]
  have worldMatches := world ▸ outer'.world
  reframe inv using [] with [worldMatches]


private theorem workerCheckTyped_store_postP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {G : Ghost} {Δ : Ctx} {d : env.Decl} {value : Option U32}
    {isThm : Bool} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t)
    (closed : DeclsClosed en.t en.env) (holder : HolderOK en.t en.env en.s.verdict_known en.s.native)
    (names : ∀ n, (n, true) ∈ en.s.native.contents.entries → n.val < arenaLen en.env.names)
    (generation : en.s.generation = some en.context.generation)
    (known : en.known = en.context.known) (empty : en.locals.val = [])
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.check.check_typed en d value isThm
      body.eval body.entry q = .ok ((r, out), rest)) :
    TermsPhysOK out.t ∧ TermsPrefix en.t out.t ∧ MapKeep en.t out.t ∧ LevelMapBaseOK out.t ∧
      EnvOK out.t en.env en.context rows ∧ DeclsClosed out.t en.env ∧ CheckedStoreOK out.t en.env en.context out.s := by
  obtain ⟨G', post⟩ := workerCheckTyped_frameP inv outer flat legal run
  have emptyOut : out.locals.val = [] := by rw [post.sameLocals, empty]
  obtain ⟨closed', holder', stored, finished⟩ :=
    worker_readback_store outer post.toQuotePost emptyOut closed holder
  have world : engineWorld out = staticWorld out.t en.env en.context en.context.known :=
    engineWorld_eq_staticWorld rfl post.env post.context (post.known.trans known)
  have keep := post.map arcGetMutLaw
  let before := outer.store.terms.store
  let after := post.outer.store.terms.store
  have termsPrefix : TermsPrefix en.t out.t :=
    ⟨arenaVals_prefix_of_extends before.packed after.packed post.xN.packed,
      arenaVals_prefix_of_extends before.extra after.extra post.xN.extra,
      arenaVals_prefix_of_extends before.level_args after.level_args post.xN.level_args,
      arenaVals_prefix_of_extends before.wide_masks after.wide_masks post.xN.wide_masks,
      arenaVals_prefix_of_extends before.nats after.nats post.xN.nats,
      arenaVals_prefix_of_extends before.strs after.strs post.xN.strs,
      arenaVals_prefix_of_extends outer.levels.mem post.outer.levels.mem post.xL⟩
  exact ⟨⟨post.outer.store, post.outer.levels, post.outer.inst⟩, termsPrefix, keep, flat.of_mapKeep keep,
    by rw [← post.env, ← post.context]; exact post.outer.env,
    post.env ▸ closed', post.generation.trans generation, post.env ▸ holder',
    fun n mem => names n (post.native ▸ mem), G',
    by rw [← world, ← post.env]; exact stored, finished⟩


private abbrev WorkerDeclarationArgs := term.Terms × env.Environment × synthetic.Context × nbe.Store ×
  env.Decl × Option U32 × Bool × limits.Limits

private abbrev WorkerResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private theorem workerBase_values_prefix {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : verified_arena.Arena α} (h : ArenaWF a) : a.base.values.val <+: arenaVals a := by
  cases hf : a.base.flat with
  | some fl => rw [(h.base.flatOK fl hf).2.2.2.1]; exact List.nil_prefix
  | none =>
    rw [arenaVals_of_inMemory (InMemoryArenaWF.of_wf h hf)]
    exact List.prefix_append _ _

private theorem workerFrozen_prefix {t : term.Terms} {fz : term.Frozen}
    (hw : TermStoreWF t.scope) (hfz : term.Terms.frozen t = .ok fz) :
    (alloc.sync.Arc.deref fz.packed).values.val <+: arenaVals t.scope.packed ∧
    (alloc.sync.Arc.deref fz.extra).values.val <+: arenaVals t.scope.extra := by
  unfold term.Terms.frozen scope_backend.Storage.frozen_bases at hfz
  obtain ⟨⟨a, a1⟩, hab, hfz⟩ := bind_eq_ok hfz
  cases Result.ok_injective hfz
  obtain ⟨a', ha, hab⟩ := bind_eq_ok hab
  obtain ⟨a1', ha1, hab⟩ := bind_eq_ok hab
  cases Result.ok_injective hab
  unfold verified_arena.Arena.shared_base at ha ha1
  obtain ⟨_, _, ha⟩ := bind_eq_ok ha
  obtain ⟨_, _, ha1⟩ := bind_eq_ok ha1
  cases Result.ok_injective ha
  cases Result.ok_injective ha1
  exact ⟨workerBase_values_prefix hw.packed, workerBase_values_prefix hw.extra⟩

/-- The selected store seeds the actual engine returned by the generated constructor. -/
private theorem workerEngine_seedP {cfg : limits.Config} {t : term.Terms} {fz : term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {rows : U32 → Option env.Decl} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafeFlag partialFlag : Bool} {en : nbe.Engine} {G : Ghost}
    {q rest : Cursor pureSignature}
    (dead : ctx.live = false) (frozen : t.frozen = .ok fz)
    (phys : TermsPhysOK t)
    (envOK : EnvOK t ev ctx rows) (known : KnownOK ev ctx ctx.known)
    (safeNat : ∀ n, (staticWorld t ev ctx ctx.known).authorized n →
      NatReservedOK (staticWorld t ev ctx ctx.known))
    (store : StoreInv (staticWorld t ev ctx ctx.known) G s ev)
    (empty : ∀ lid, G.locals s.context.val lid = none)
    (key : s.verdict_known = ctx.known)
    (run : let body := Twin.Body.Kernel.nbe.Engine.new cfg t (some fz) ev ctx s params unsafeFlag partialFlag
      body.eval body.entry q = .ok (en, rest)) :
    OuterOK rows en ∧
      (∃ G' Δ, Inv (engineWorld en) G' Δ en ∧
        Δ.params = params.val ∧ Δ.unsafe_ = unsafeFlag ∧ Δ.partial_ = partialFlag) ∧
      en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ en.known = ctx.known ∧
      en.s.verdict_known = s.verdict_known ∧ en.s.native = s.native ∧
      en.s.generation = s.generation ∧ en.locals.val = [] := by
  obtain ⟨sourceBudget, _, new⟩ := workerEngine_new_normalize_budget_src dead run
  let src := { en with budget := sourceBudget }
  change nbe.Engine.new cfg t (some fz) ev ctx s params unsafeFlag partialFlag = .ok src at new
  obtain ⟨sameT, sameEnv, sameCtx, knownRun, packedEq, extraEq, locals, _, keyOut, native, _, _⟩ :=
    engine_new_overlay_fields new
  have knownEq := Result.ok_injective (knownRun.symm.trans (known_new_nonlive dead))
  have world := engineWorld_eq_staticWorld sameT sameEnv sameCtx knownEq
  have frozenPre := workerFrozen_prefix phys.store.terms.store frozen
  have overlay : NodeOverlayOK src := by
    constructor
    · intro i x hit
      rw [sameT, arenaCell_eq_vals phys.store.terms.store.packed]
      rw [packedEq] at hit
      simp only [Option.elim] at hit
      obtain ⟨tail, vals⟩ := frozenPre.1
      rw [← vals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
      exact hit
    · intro i x hit
      rw [sameT, arenaCell_eq_vals phys.store.terms.store.extra]
      rw [extraEq] at hit
      simp only [Option.elim] at hit
      obtain ⟨tail, vals⟩ := frozenPre.2
      rw [← vals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
      exact hit
  have outer : OuterOK rows src :=
    ⟨sameT ▸ phys.store, sameT ▸ phys.levels, sameT ▸ phys.inst, overlay,
      engine_new_declMetaAgrees envOK.table envOK.quotKind new,
      by rw [sameT, sameEnv, sameCtx]; exact envOK,
      by rw [sameEnv, sameCtx, knownEq]; exact known, by rw [world]; exact safeNat⟩
  have worldMatches : WorldMatches (staticWorld t ev ctx ctx.known) src := world ▸ outer.world
  obtain ⟨G', inv, _, _, _, _⟩ := engine_new_of_store_inv store empty new worldMatches
  have restored : { src with budget := en.budget } = en := by cases en; rfl
  have sameWorld : engineWorld { src with budget := en.budget } = engineWorld src :=
    engineWorld_congr rfl rfl rfl rfl
  have restoredInv := (world.symm ▸ inv).with_budget en.budget
  rw [← sameWorld, restored] at restoredInv
  exact ⟨restored ▸ outer.with_budget en.budget, ⟨G', _, restoredInv, rfl, rfl, rfl⟩,
    sameT, sameEnv, sameCtx, knownEq, keyOut.trans (knownEq.trans key.symm),
    native (key.trans knownEq.symm), engine_new_same_generation (en := src) new, locals⟩

private theorem workerArenaExtends {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (wa : ArenaWF a) (wb : ArenaWF b) (p : arenaVals a <+: arenaVals b) : ArenaExtends a b := by
  intro i x h
  rw [arenaCell_eq_vals wa] at h
  obtain ⟨suffix, eq⟩ := p
  rw [arenaCell_eq_vals wb, ← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

private theorem workerPrefixExtends {a b : term.Terms}
    (ha : TermsPhysOK a) (hb : TermsPhysOK b) (pre : TermsPrefix a b) :
    TermArenasExtend a.scope b.scope ∧ ArenaExtends a.u.levels b.u.levels := by
  let wa := ha.store.terms.store
  let wb := hb.store.terms.store
  exact ⟨⟨workerArenaExtends wa.packed wb.packed pre.packed,
    workerArenaExtends wa.extra wb.extra pre.extra,
    workerArenaExtends wa.level_args wb.level_args pre.level_args,
    workerArenaExtends wa.wide_masks wb.wide_masks pre.wide_masks,
    workerArenaExtends wa.nats wb.nats pre.nats,
    workerArenaExtends wa.strs wb.strs pre.strs⟩,
    workerArenaExtends ha.levels.mem hb.levels.mem pre.levels⟩

private theorem workerCheckpointEqual {a b : term.Terms} {cp : term.TermsCheckpoint}
    (ha : TermsPhysOK a) (hb : TermsPhysOK b) (eq : TermArenasEq b.scope a.scope)
    (levels : arenaVals b.u.levels = arenaVals a.u.levels) (run : a.checkpoint = .ok cp) :
    b.checkpoint = .ok cp := by
  have lens {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
      (wa : ArenaWF a) (wb : ArenaWF b) (eq : arenaVals b = arenaVals a) : b.len = a.len := by
    have same := arenaLen_agree wa wb eq
    unfold verified_arena.Arena.len
    simp only [alloc.sync.Arc.deref, storage.Base.impl.len, lift, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    exact (arena_len_of_bounded (n := b.base.len.wrapping_add b.tail.len) wb.bounded (by simp [verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift, bind_ok])).trans
      (same.trans (arena_len_of_bounded (n := a.base.len.wrapping_add a.tail.len) wa.bounded (by simp [verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift, bind_ok])).symm)
  let wa := ha.store.terms.store
  let wb := hb.store.terms.store
  unfold term.Terms.checkpoint scope_backend.Storage.checkpoint at run ⊢
  rw [lens wa.packed wb.packed eq.packed, lens wa.extra wb.extra eq.extra,
    lens wa.level_args wb.level_args eq.level_args, lens wa.wide_masks wb.wide_masks eq.wide_masks,
    lens wa.nats wb.nats eq.nats, lens wa.strs wb.strs eq.strs, lens ha.levels.mem hb.levels.mem levels]
  exact run

private theorem workerForkEq {a b : term.Terms}
    (ha : TermsPhysOK a) (hb : TermsPhysOK b) (eq : TermArenasEq a.scope b.scope)
    (levels : arenaVals a.u.levels = arenaVals b.u.levels)
    (backing : a.u.map.base.flat = b.u.map.base.flat) : TermsForkEq a b := by
  let wa := ha.store.terms.store
  let wb := hb.store.terms.store
  exact ⟨⟨(eq.extends wa wb).cells, (eq.symm.extends wb wa).cells,
    arenaLen_agree wb.packed wa.packed eq.packed, levels⟩, eq, backing⟩

private theorem workerEnvOK {a : term.Terms} {ev source : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (h : EnvOK a source ctx rows) (snapshot : EnvSnapshotOf ev source)
    (rowTable : EnvRows ev rows) (names : ArenaWF ev.names) : EnvOK a ev ctx rows := by
  refine { h with
    table := rowTable
    namesWF := names
    reservedSafe := ?_
    reservedNamed := ?_
    rowsNamed := ?_
    declsFlat := ?_
    nameMapFlat := ?_ }
  · intro n d txt row cell reserved
    rw [arenaCell_agree h.namesWF names snapshot.2.2.1] at cell
    exact h.reservedSafe n d txt row cell reserved
  · intro txt n reserved resolved
    rw [arenaCell_agree h.namesWF names snapshot.2.2.1]
    exact h.reservedNamed txt n reserved (by simpa only [resolve_name_map snapshot.2.1] using resolved)
  · intro n d row
    rw [arenaLen_agree h.namesWF names snapshot.2.2.1]
    exact h.rowsNamed n d row
  · rw [snapshot.1]
    exact h.declsFlat
  · rw [snapshot.2.1]
    exact h.nameMapFlat

private theorem worker_staticWorld_snapshot {t : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (source : EnvRows ev rows) (snapshot : EnvRows ev' rows) (snap : EnvSnapshotOf ev' ev)
    (names : arenaCell ev'.names = arenaCell ev.names)
    (keys : arenaCell ev'.name_keys = arenaCell ev.name_keys) :
    staticWorld t ev' ctx kn = staticWorld t ev ctx kn := by
  classical
  have decls (n : U32) : ev'.get_opt n = ev.get_opt n :=
    (env_get_opt_rows snapshot n).trans (env_get_opt_rows source n).symm
  have resolves (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text :=
    resolve_name_map snap.2.1 ctx text
  have keyReads : IndexExtends ev'.name_keys ev.name_keys :=
    fun i x h => index_cell_iff.mpr (keys ▸ index_cell_iff.mp h)
  have nameReads : IndexExtends ev'.names ev.names :=
    fun i x h => index_cell_iff.mpr (names ▸ index_cell_iff.mp h)
  have backKeys : IndexExtends ev.name_keys ev'.name_keys :=
    fun i x h => index_cell_iff.mpr (keys.symm ▸ index_cell_iff.mp h)
  have backNames : IndexExtends ev.names ev'.names :=
    fun i x h => index_cell_iff.mpr (names.symm ▸ index_cell_iff.mp h)
  have receipt (n : U32) : NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n := by
    constructor
    · exact NativeMatch.mono (.refl _) (.refl _) keyReads nameReads
        (fun text _ h => resolves text ▸ h) (fun n _ h => by rwa [← snap.1])
    · exact NativeMatch.mono (.refl _) (.refl _) backKeys backNames
        (fun text _ h => (resolves text).symm ▸ h) (fun n _ h => by rwa [snap.1])
  let nameAt (e : env.Environment) (n : U32) : Result Str := do
    let a ← env.Environment.impl.names e
    let i ← lift (UScalar.cast .Usize n)
    let arc ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
    Result.ok (alloc.sync.Arc.deref arc)
  have nameAgrees (n : U32) (s : Str) : nameAt ev' n = .ok s ↔ nameAt ev n = .ok s := by
    unfold nameAt env.Environment.impl.names
    simp only [lift, alloc.sync.Arc.deref, bind_ok]
    constructor
    · intro h
      obtain ⟨x, read, tail⟩ := bind_eq_ok h
      exact (bind_of_ok (nameReads _ _ read)).trans tail
    · intro h
      obtain ⟨x, read, tail⟩ := bind_eq_ok h
      exact (bind_of_ok (backNames _ _ read)).trans tail
  have ops (n : U32) (op : native.Op) :
      (∃ s, nameAt ev' n = .ok s ∧ native.Op.of s = .ok (some op)) ↔
      (∃ s, nameAt ev n = .ok s ∧ native.Op.of s = .ok (some op)) := by
    simp only [nameAgrees]
  unfold staticWorld
  congr 1
  · funext n
    rw [decls n]
  · funext n
    change (if h : ∃ op s, nameAt ev' n = .ok s ∧ native.Op.of s = .ok (some op)
      then some h.choose else none) =
      (if h : ∃ op s, nameAt ev n = .ok s ∧ native.Op.of s = .ok (some op)
        then some h.choose else none)
    have agree := exists_congr fun op => ops n op
    by_cases found : ∃ op s, nameAt ev' n = .ok s ∧ native.Op.of s = .ok (some op)
    · have found' := agree.mp found
      rw [dite_eq_left found, dite_eq_left found']
      obtain ⟨left, hleft, opleft⟩ := found.choose_spec
      obtain ⟨right, hright, opright⟩ := found'.choose_spec
      have textEq := Result.ok_injective (((nameAgrees n left).mp hleft).symm.trans hright)
      subst right
      exact Result.ok_injective (opleft.symm.trans opright)
    · rw [dite_eq_right found, dite_eq_right (fun h => found (agree.mpr h))]
  · funext n
    change ((∃ op s, nameAt ev' n = .ok s ∧ native.Op.of s = .ok (some op)) ∧ _) =
      ((∃ op s, nameAt ev n = .ok s ∧ native.Op.of s = .ok (some op)) ∧ _)
    exact propext (and_congr (exists_congr fun op => ops n op) (receipt n))

private theorem workerSelectedStore_seed {s₀ : parse.Input} {k : Model.K} {g : RepGhost}
    {t : term.Terms} {ev : env.Environment} {job : parse.Job} {st selected : nbe.Store}
    (hrep : FlushInput s₀ k g) (mem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (fork : TermsForkEq t s₀.t)
    (rows : EnvRows ev g.rows) (keys : FlushNameKeysOK ev) (snap : EnvSnapshotOf ev s₀.env)
    (pool : StorePoolEntryOK s₀ g.rows st)
    (selectedRun : st.for_context job.context = .ok selected) :
    EnvOK t ev job.context g.rows ∧ KnownResolutions ev job.context job.context.known ∧
    selected.generation = some job.context.generation ∧
    HolderOK t ev selected.verdict_known selected.native ∧
    (∀ n, (n, true) ∈ selected.native.contents.entries → n.val < arenaLen ev.names) ∧
    staticWorld t ev job.context job.context.known = staticWorld s₀.t s₀.env job.context job.context.known ∧
    DeclsClosed t ev ∧
    ∃ G, StoreInv (staticWorld t ev job.context job.context.known) G selected ev ∧
      ∀ lid, G.locals selected.context.val lid = none := by
  let src := hrep.phys.terms
  have valid := hrep.jobs.jobs job mem
  obtain ⟨selectedOK, generation⟩ := pool_for_job hrep.jobs mem pool selectedRun
  have reader := workerEnvOK valid.env snap rows keys.tables.1
  have namesEq := arenaCell_agree valid.env.namesWF keys.tables.1 snap.2.2.1
  have keysEq := arenaCell_agree hrep.phys.keys.tables.flush.2.1 keys.tables.2.1 snap.2.2.2
  have nodes := fork.2.1.cells_eq ht.store.terms.store src.store.terms.store
  have levels := arenaCell_agree src.levels.mem ht.levels.mem fork.1.2.2.2
  have lvlLen := arenaLen_agree src.levels.mem ht.levels.mem fork.1.2.2.2
  have forkEnv : EnvOK t ev job.context g.rows :=
    envOK_of_cells_eq reader rfl rfl rfl reader.namesWF rfl (fun _ => rfl) (congrFun nodes) lvlLen
  have known : KnownResolutions ev job.context job.context.known := by
    intro i txt m atText atSlot
    rw [resolve_name_map snap.2.1]
    exact valid.known i txt m atText atSlot
  have receipts : HolderOK t ev selected.verdict_known selected.native := by
    apply selectedOK.holder.grow (fork.2.1.symm.extends src.store.terms.store ht.store.terms.store)
      (fun i x hit => by rwa [levels])
      (fun i x hit => index_cell_iff.mpr (keysEq.symm ▸ index_cell_iff.mp hit))
      (fun i x hit => index_cell_iff.mpr (namesEq.symm ▸ index_cell_iff.mp hit))
    intro _ d hit
    exact ⟨d, by rwa [snap.1], RowKept.refl d⟩
  have worldSnap := worker_staticWorld_snapshot (t := t) (ctx := job.context)
    (kn := job.context.known) valid.env.table reader.table snap namesEq keysEq
  have worldFork := staticWorld_of_cells (ev := s₀.env) (ctx := job.context)
    (kn := job.context.known) fork.2.1 src.store.terms.store ht.store.terms.store levels
  have world := worldSnap.trans worldFork
  have closed : DeclsClosed t ev := by
    apply declsClosed_of_agree hrep.caches.declsClosed nodes
    · intro n
      rw [snap.1]
    · intro nm h
      obtain ⟨n, d, named, key, declared⟩ := h
      exact ⟨n, d, by simpa only [nameGet, snap.2.1] using named, keysEq.symm ▸ key, snap.1.symm ▸ declared⟩
    · unfold PartialShape
      rw [snap.1]
      exact hrep.partialShape
  refine ⟨forkEnv, known, generation, receipts, ?_⟩
  rcases selectedOK with ⟨fresh, _⟩ | ⟨tag, tagGen, _, _, _, bounds, read⟩
  · rw [generation] at fresh
    contradiction
  · have eq := Option.some.inj (tagGen.symm.trans generation)
    obtain ⟨_, jobRows, G, req, _, henv, inv, locals⟩ :=
      read s₀.env job.context (.queued mem) eq
    obtain rfl := req rfl
    refine ⟨?_, world, closed, G, world.symm ▸ StoreInv.env_congr_rows inv henv reader, locals⟩
    intro n hit
    rw [arenaLen_agree valid.env.namesWF keys.tables.1 snap.2.2.1]
    exact bounds n hit

private theorem workerCheckedPool {s₀ : parse.Input} {k : Model.K} {g : RepGhost}
    {t child : term.Terms} {ev : env.Environment} {job : parse.Job} {st out : nbe.Store}
    (hrep : FlushInput s₀ k g) (jobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (hchild : TermsPhysOK child)
    (fork : TermsForkEq t s₀.t) (pre : TermsPrefix t child)
    (rows : EnvRows ev g.rows) (names : FlushNameKeysOK ev) (snap : EnvSnapshotOf ev s₀.env)
    (checked : CheckedStoreOK child ev job.context st)
    (key : st.verdict_known = job.context.known)
    (finish : (out = st ∧ TermArenasEq child.scope t.scope ∧
        arenaCell child.u.levels = arenaCell t.u.levels) ∨
      st.release_values = .ok out ∨ st.clear = .ok out) :
    StorePoolEntryOK s₀ g.rows out := by
  let jobs := hrep.jobs
  let valid := jobs.jobs job jobMem
  let src := hrep.phys.terms
  have known : KnownResolutions ev job.context job.context.known := by
    intro i txt m atText atSlot
    rw [resolve_name_map snap.2.1]
    exact valid.known i txt m atText atSlot
  have reader := workerEnvOK valid.env snap rows names.tables.1
  obtain ⟨nodes, levels⟩ := workerPrefixExtends ht hchild pre
  have forkNodes := fork.2.1.symm.extends src.store.terms.store ht.store.terms.store
  have forkLevel := arenaCell_agree src.levels.mem ht.levels.mem fork.1.2.2.2
  obtain ⟨generation, receipts, _, G, inv, empty⟩ := checked
  have finish' : (out = st ∧ TermStoreWF child.scope ∧ TermArenasEq child.scope s₀.t.scope ∧
        arenaCell child.u.levels = arenaCell s₀.t.u.levels) ∨
      st.release_values = .ok out ∨ st.clear = .ok out := by
    rcases finish with ⟨eq, termEq, levelEq⟩ | trim
    · exact .inl ⟨eq, hchild.store.terms.store, termEq.trans fork.2.1, levelEq.trans forkLevel⟩
    · exact .inr trim
  obtain ⟨outGen, outKey, hold, G', outInv, outEmpty⟩ :=
    worker_store_at_base src.store src.levels reader
      (forkNodes.trans nodes) (fun i x cell => levels i x (by rw [forkLevel]; exact cell))
      generation key known receipts inv empty finish'
  have nameEq := arenaCell_agree valid.env.namesWF names.tables.1 snap.2.2.1
  have keysEq := arenaCell_agree hrep.phys.keys.tables.flush.2.1 names.tables.2.1 snap.2.2.2
  have keepRows : RowsKept ev s₀.env := fun n d h =>
    ⟨d, by rw [← snap.1]; exact h, RowKept.refl d⟩
  have hold' : HolderOK s₀.t s₀.env out.verdict_known out.native := by
    rw [outKey] at hold ⊢
    intro ctx agrees
    exact (hold job.context known.headsAt).grow (.refl _) (.refl _)
      (fun i x h => index_cell_iff.mpr (by rw [← keysEq]; exact index_cell_iff.mp h))
      (fun i x h => index_cell_iff.mpr (by rw [← nameEq]; exact index_cell_iff.mp h))
      (known.headsKept agrees) keepRows
  refine .inr ⟨job.context, outGen, valid.dead.1, valid.dead.2, hold', ?_, ?_⟩
  · intro n hit
    obtain ⟨d, found⟩ := hold'.has_decl hit
    exact valid.env.rowsNamed n d (Result.ok_injective ((valid.env.table.map n).symm.trans found))
  · intro target ctx eligible gen
    have same : target = s₀.env ∧ ctx = job.context := by
      cases eligible with
      | captured => exact ⟨rfl, (jobs.gensCached job jobMem gen).symm⟩
      | queued other => exact ⟨rfl, (jobs.gens job jobMem _ other gen).symm⟩
    obtain ⟨rfl, rfl⟩ := same
    have world := worker_staticWorld_snapshot (t := s₀.t) (ctx := job.context)
      (kn := job.context.known) valid.env.table reader.table snap nameEq keysEq
    exact ⟨rfl, g.rows, G', fun _ => rfl, valid.known.knownOK, valid.env,
      world ▸ Layered.Check.StoreInv.env_congr_rows outInv reader valid.env, outEmpty⟩

private theorem workerError_context {old out : error_ast.Error error.Diagnostic}
    {text : Str} (run : error.ErrorDiagnostic.context old text = .ok out) :
    errorStorage out = errorStorage old := by
  unfold error.ErrorDiagnostic.context at run
  cases old <;> simp only [error.ErrorDiagnostic.diagnostic_mut, bind_ok] at run
  all_goals
    iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    rfl


private theorem TermStringsUtf8.of_arenas {s t : term.Terms}
    (hs : TermsPhysOK s) (ht : TermsPhysOK t) (eq : TermArenasEq t.scope s.scope)
    (utf8 : TermStringsUtf8 s) : TermStringsUtf8 t := by
  intro i str hit
  apply utf8 i str
  rw [← arenaCell_agree hs.store.terms.store.strs ht.store.terms.store.strs eq.strs]
  exact hit

private theorem HintIndexOK.of_backing_prefix {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : HintIndexOK t.scope.hints t.scope names)
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (pre : TermsPrefix t t') (back : Layered.Stateful.TermsBackingKept t t') :
    HintIndexOK t'.scope.hints t'.scope names := by
  intro hi hit
  have old := h hi ((packedHintsKept back).symm.trans hit)
  exact ⟨Nat.le_trans old.1 (termLen_le_of_prefix ht.store.terms.store ht'.store.terms.store pre),
    old.2.1, old.2.2⟩

private theorem budget_finish_ok {b : limits.Budget} {r : WorkerResult}
    (h : b.finish r = .ok (.Ok ())) : r = .Ok () := by
  unfold limits.Budget.finish at h
  cases hr : b.reached with
  | none =>
    simp only [hr] at h
    exact Result.ok_injective h
  | some lim =>
    simp only [hr] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

private theorem budget_finish_error_post {b : limits.Budget} {r finished : WorkerResult}
    {t : term.Terms} {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : b.finish r = .ok finished)
    (prior : ∀ err, r = .Err err → ErrorPhysOK err names ∧
      (TermStringsUtf8 t → ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)) :
    ∀ err, finished = .Err err → ErrorPhysOK err names ∧
      (TermStringsUtf8 t → ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  unfold limits.Budget.finish at h
  cases hr : b.reached with
  | none =>
    simp only [hr] at h
    cases Result.ok_injective h
    exact prior
  | some lim =>
    simp only [hr] at h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    intro err eq
    cases eq
    have noSt : ErrorNoStorage e := by
      unfold limits.exceeded at he
      cases lim <;> simp only at he
      all_goals
        obtain ⟨d, hd, he⟩ := bind_eq_ok he
        cases Result.ok_injective he
        unfold error.Diagnostic.resource at hd
        obtain ⟨_, _, hd⟩ := bind_eq_ok hd
        unfold error.Diagnostic.new at hd
        cases Result.ok_injective hd
        rfl
    exact ⟨fun _ hs => (by rw [noSt] at hs; cases hs), fun _ _ hs => (by rw [noSt] at hs; cases hs)⟩

private theorem cloneVec_u32_val {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = .ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  cases hsp
  rfl

private theorem declCertificate_to_derivesCert {W : Layered.Nbe.World} {G G' : Ghost} {Δ : Ctx}
    {en out : nbe.Engine} {d : env.Decl} {value : Option U32} {isThm : Bool}
    (hp : EnginePost W G Δ en out G')
    (hcert : Layered.Check.DeclCertificate W G'.locals Δ d value isThm)
    (hlocEmpty : en.locals.val = [])
    (huns : Δ.unsafe_ = false)
    (hparams : Δ.params = d.params.val) :
    Layered.Check.DeclDerivesCert W d value isThm := by
  have hloc' : out.locals.val = [] := by rw [hp.sameLocalsVec]; exact hlocEmpty
  obtain ⟨Δ', hnl, hf⟩ := noLocals_scopeFrame_of_empty_locals hp.inv hloc'
  obtain ⟨τ, u, hty, hprop, hval⟩ := hcert
  obtain ⟨hinf, hwhnf⟩ := hty Δ' hf
  exact ⟨Δ', τ, u, hnl, hf.2.2.2.2.1.trans huns, hf.2.2.1.trans hparams, hinf, hwhnf, hprop,
    fun v hv => hval v hv Δ' hf⟩

/-- Native authorization during a worker's retry step preserves all term-store, backing, map,
environment, verdict-holder, and store invariants across `Twin.Body.Kernel.native.authorized`. -/
private theorem workerAuthorized_stepP
    {t terms : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {s : nbe.Store} {G : Ghost}
    {op : U32} {settledDecls : Bool} {native' : NativeVerdicts}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (dead : ctx.live = false) (phys : TermsPhysOK t) (flat : LevelMapBaseOK t)
    (envOK : EnvOK t ev ctx rows)
    (keysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (knownRes : KnownResolutions ev ctx ctx.known)
    (closed : DeclsClosed t ev) (holder : HolderOK t ev s.verdict_known s.native)
    (key : s.verdict_known = ctx.known)
    (storeInv : StoreInv (staticWorld t ev ctx ctx.known) G s ev)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.native.authorized t ev ctx s.native op
      body.eval body.entry q = .ok ((settledDecls, terms, native'), rest)) :
    TermsPhysOK terms ∧ TermsPrefix t terms ∧
      Layered.Stateful.TermsBackingKept t terms ∧ Layered.Session.MapKeep t terms ∧
      LevelMapBaseOK terms ∧ EnvOK terms ev ctx rows ∧ DeclsClosed terms ev ∧
      HolderOK terms ev ctx.known native' ∧
      (∀ n, (n, true) ∈ native'.contents.entries → n.val < arenaLen ev.names) ∧
      staticWorld terms ev ctx ctx.known = staticWorld t ev ctx ctx.known ∧
      StoreInv (staticWorld terms ev ctx ctx.known) G { s with native := native' } ev ∧
      TermArenasEq terms.scope t.scope ∧
      arenaCell terms.u.levels = arenaCell t.u.levels ∧
      termCell terms.scope = termCell t.scope := by
  have knownNew : nbe.Known.new ev ctx = .ok ctx.known := known_new_nonlive dead
  have prior : VerdictsOK t ev ctx s.native := (key ▸ holder) ctx knownRes.headsAt
  obtain ⟨post, _⟩ :=
    authorized_verdictsP phys.store phys.levels phys.inst envOK keysBase knownNew knownRes closed prior legal run
  obtain ⟨backing, mapKeep⟩ := native_authorized_backingP legal run
  have termsPhys : TermsPhysOK terms := ⟨post.store, post.levels, post.inst⟩
  have levelVals : arenaVals terms.u.levels = arenaVals t.u.levels :=
    arenaVals_eq_of_cells phys.levels.mem post.levels.mem (congrFun post.levelCells)
  have termsPre : TermsPrefix t terms :=
    TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl t) post.arenas levelVals
  have holderOut : HolderOK terms ev ctx.known native' := by
    intro ctx' agrees
    exact post.verdicts.grow (.refl _) (.refl _) (fun _ _ h => h) (fun _ _ h => h)
      (knownRes.headsKept agrees) (fun _ d hd => ⟨d, hd, .refl d⟩)
  have boundsOut : ∀ n, (n, true) ∈ native'.contents.entries → n.val < arenaLen ev.names := by
    intro n hit
    obtain ⟨d, declared⟩ := holderOut.has_decl hit
    exact post.env.rowsNamed n d (Result.ok_injective ((post.env.table.map n).symm.trans declared))
  have worldEq : staticWorld terms ev ctx ctx.known = staticWorld t ev ctx ctx.known :=
    staticWorld_of_cells post.arenas phys.store.terms.store post.store.terms.store post.levelCells
  have storeInvOut :
      StoreInv (staticWorld terms ev ctx ctx.known) G { s with native := native' } ev := by
    rw [worldEq]
    exact storeInv.mono_world_with_native (WorldExtends.refl _)
      (by rw [← worldEq]; exact VerdictsOK.nativeOK_static (s := { s with native := native' }) post.verdicts)
  exact ⟨termsPhys, termsPre, backing, mapKeep, flat.of_mapKeep mapKeep, post.env, post.closed,
    holderOut, boundsOut, worldEq, storeInvOut, post.arenas, post.levelCells, post.nodes⟩

private theorem workerEngine_new_replace_native_of_ne {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafeFlag partialFlag : Bool} {en : nbe.Engine}
    {known : nbe.Known} (vs : NativeVerdicts)
    (hknown : nbe.Known.new ev ctx = .ok known)
    (hne : s.verdict_known ≠ known)
    (hnew : nbe.Engine.new cfg t frozen ev ctx s params unsafeFlag partialFlag = .ok en) :
    nbe.Engine.new cfg t frozen ev ctx { s with native := vs } params unsafeFlag partialFlag = .ok en := by
  unfold nbe.Engine.new at hnew ⊢
  dsimp only at hnew ⊢
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at hnew
  obtain ⟨s1, hs1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨⟨frozen1, env2, context1, s2, scope1⟩, hs2, hnew⟩ := bind_eq_ok hnew
  obtain ⟨k0, hk0, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s3, hk, hnew⟩ := bind_eq_ok hnew
  let s1' : Sum Unit ((Option term.Frozen) × env.Environment × synthetic.Context × nbe.Store × U32) :=
    s1.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr (frozen, ev, ctx, { s with native := vs }, scope))
  have hs1Spec : ∀ r, s1 = Sum.inr r → r = (frozen, ev, ctx, s, scope) := by
    intro r hr
    by_cases hsc0 : scope ≠ 0#u32
    · have hbn : (scope != 0#u32) = true := bne_iff_ne.mpr hsc0
      simp only [hbn, ↓reduceIte] at hs1
      obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
      split at hs2'
      · obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
        split at hs3'
        · obtain ⟨b2, _, hs3'⟩ := bind_eq_ok hs3'
          split at hs3'
          · cases Result.ok_injective hs3'; cases Result.ok_injective hs2'
            cases Result.ok_injective hs1; cases hr; rfl
          · cases Result.ok_injective hs3'; cases Result.ok_injective hs2'
            cases Result.ok_injective hs1; cases hr
        · cases Result.ok_injective hs3'; cases Result.ok_injective hs2'
          cases Result.ok_injective hs1; cases hr
      · cases Result.ok_injective hs2'; cases Result.ok_injective hs1; cases hr
    · have hbn : (scope != 0#u32) = false := by simp [Classical.not_not.mp hsc0]
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1; cases hr
  refine (bind_of_ok (v := s1') ?_).trans ?_
  · by_cases hsc0 : scope ≠ 0#u32
    · have hbn : (scope != 0#u32) = true := bne_iff_ne.mpr hsc0
      simp only [hbn, ↓reduceIte] at hs1 ⊢
      by_cases hb : b = unsafeFlag
      · subst hb
        simp only [↓reduceIte] at hs1 ⊢
        by_cases hb1 : b1 = partialFlag
        · subst hb1
          simp only [↓reduceIte] at hs1 ⊢
          obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
          obtain ⟨b2, hb2, hs3'⟩ := bind_eq_ok hs3'
          refine (bind_of_ok (v := s1') ?_).trans ?_
          · refine (bind_of_ok (v := s1') ?_).trans ?_
            · refine (bind_of_ok hb2).trans ?_
              cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs3' ⊢
              · cases Result.ok_injective hs3'; cases Result.ok_injective hs2'; cases Result.ok_injective hs1; rfl
              · cases Result.ok_injective hs3'; cases Result.ok_injective hs2'; cases Result.ok_injective hs1
                simp only [s1', hls, Sum.elim_inr]
            · cases s1' <;> rfl
          · cases s1' <;> rfl
        · simp only [hb1, ↓reduceIte, bind_ok] at hs1 ⊢
          cases Result.ok_injective hs1; rfl
      · simp only [hb, ↓reduceIte, bind_ok] at hs1 ⊢
        cases Result.ok_injective hs1; rfl
    · have hbn : (scope != 0#u32) = false := by simp [Classical.not_not.mp hsc0]
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
      cases Result.ok_injective hs1; rfl
  · have hstep2 : env2 = ev ∧ context1 = ctx ∧ s2.verdict_known = s.verdict_known := by
      cases hs1C : s1 with
      | inl _ =>
        rw [hs1C] at hs2
        iterate 8 obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
        exact ⟨rfl, rfl, rfl⟩
      | inr r =>
        rw [hs1C] at hs2
        have hr := hs1Spec r hs1C
        subst r
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
        exact ⟨rfl, rfl, rfl⟩
    refine (bind_of_ok (v := (frozen1, env2, context1, { s2 with native := vs }, scope1)) ?_).trans ?_
    · dsimp only [s1']
      clear s1'
      cases hs1C : s1 with
      | inl _ =>
        rw [hs1C] at hs2
        simp only [Sum.elim_inl]
        obtain ⟨len, hlen, hs2⟩ := bind_eq_ok hs2
        obtain ⟨i1, hi1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨next, hnext, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v1, hv1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨e, entry_back⟩, hp, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨scope2, or_insert_back⟩, hp1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v3, hv3, hs2⟩ := bind_eq_ok hs2
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
        simp only [hlen, hi1, hnext, hv1, hp, hp1, hv2, hv3, bind_ok, Aeneas.Std.uncurry_apply_pair]
      | inr r =>
        rw [hs1C] at hs2
        simp only [Sum.elim_inr]
        have hr := hs1Spec r hs1C
        subst r
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
        rfl
    · refine (bind_of_ok hk0).trans ?_
      have hk0Eq : k0 = known := Result.ok_injective (hk0.symm.trans (hstep2.1 ▸ hstep2.2.1 ▸ hknown))
      have hkeep : nbe.Store.keep_verdicts_for { s2 with native := vs } k0 = Result.ok s3 := by
        subst k0
        rw [keep_verdicts_for_spec] at hk ⊢
        have hne2 : s2.verdict_known ≠ known := hstep2.2.2.symm ▸ hne
        simp only [hne2, ↓reduceIte] at hk ⊢
        obtain ⟨cl, hcl, hk⟩ := bind_eq_ok hk
        cases Result.ok_injective hk
        have hcl' : std.collections.hash.map.HashMap.clear vs = Result.ok cl :=
          (show std.collections.hash.map.HashMap.clear s2.native =
            std.collections.hash.map.HashMap.clear vs from rfl).symm.trans hcl
        rw [hcl', bind_ok]
      refine (bind_of_ok hkeep).trans ?_
      exact hnew

private theorem workerEngine_seed_poolP {cfg : limits.Config} {t : term.Terms} {fz : term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {rows : U32 → Option env.Decl} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafeFlag partialFlag : Bool} {en : nbe.Engine} {G : Ghost}
    {q rest : Cursor pureSignature}
    (dead : ctx.live = false) (frozen : t.frozen = .ok fz)
    (phys : TermsPhysOK t)
    (envOK : EnvOK t ev ctx rows) (knownRes : KnownResolutions ev ctx ctx.known)
    (safeNat : ∀ n, (staticWorld t ev ctx ctx.known).authorized n →
      NatReservedOK (staticWorld t ev ctx ctx.known))
    (storeVs : ∃ vs, StoreInv (staticWorld t ev ctx ctx.known) G { s with native := vs } ev)
    (empty : ∀ lid, G.locals s.context.val lid = none)
    (holder : HolderOK t ev s.verdict_known s.native)
    (run : let body := Twin.Body.Kernel.nbe.Engine.new cfg t (some fz) ev ctx s params unsafeFlag partialFlag
      body.eval body.entry q = .ok (en, rest)) :
    OuterOK rows en ∧
      (∃ G' Δ, Inv (engineWorld en) G' Δ en ∧
        Δ.params = params.val ∧ Δ.unsafe_ = unsafeFlag ∧ Δ.partial_ = partialFlag) ∧
      en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ en.known = ctx.known ∧
      en.s.verdict_known = ctx.known ∧ HolderOK t ev en.s.verdict_known en.s.native ∧
      en.locals.val = [] := by
  by_cases hkey : s.verdict_known = ctx.known
  · obtain ⟨vs, hsinv⟩ := storeVs
    have prior : VerdictsOK t ev ctx s.native := (hkey ▸ holder) ctx knownRes.headsAt
    have storeInv : StoreInv (staticWorld t ev ctx ctx.known) G s ev := by
      have hnat : NativeOK (staticWorld t ev ctx ctx.known) ⟨{ { s with native := vs } with native := s.native }, ev⟩ :=
        VerdictsOK.nativeOK_static (s := { { s with native := vs } with native := s.native }) prior
      have h1 := hsinv.mono_world_with_native (WorldExtends.refl _) hnat
      have hEq : { { s with native := vs } with native := s.native } = s := by cases s; rfl
      simpa only [hEq] using h1
    obtain ⟨outer, inv, sameT, sameEnv, sameCtx, knownEq, keyOut, nativeEq, _, noLocals⟩ :=
      workerEngine_seedP dead frozen phys envOK knownRes.knownOK safeNat storeInv empty hkey run
    exact ⟨outer, inv, sameT, sameEnv, sameCtx, knownEq, keyOut.trans hkey,
      by rw [keyOut, nativeEq]; exact holder, noLocals⟩
  · obtain ⟨vs, hsinv⟩ := storeVs
    obtain ⟨sourceBudget, _, new⟩ := workerEngine_new_normalize_budget_src dead run
    let src := { en with budget := sourceBudget }
    change nbe.Engine.new cfg t (some fz) ev ctx s params unsafeFlag partialFlag = .ok src at new
    obtain ⟨sameT, sameEnv, sameCtx, knownRun, packedEq, extraEq, locals, _, keyOut, _, nativeEmpty, _⟩ :=
      engine_new_overlay_fields new
    have knownEq := Result.ok_injective (knownRun.symm.trans (known_new_nonlive dead))
    have new' := workerEngine_new_replace_native_of_ne vs (known_new_nonlive dead) hkey new
    have world := engineWorld_eq_staticWorld sameT sameEnv sameCtx knownEq
    have frozenPre := workerFrozen_prefix phys.store.terms.store frozen
    have overlay : NodeOverlayOK src := by
      constructor
      · intro i x hit
        rw [sameT, arenaCell_eq_vals phys.store.terms.store.packed]
        rw [packedEq] at hit
        simp only [Option.elim] at hit
        obtain ⟨tail, vals⟩ := frozenPre.1
        rw [← vals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
        exact hit
      · intro i x hit
        rw [sameT, arenaCell_eq_vals phys.store.terms.store.extra]
        rw [extraEq] at hit
        simp only [Option.elim] at hit
        obtain ⟨tail, vals⟩ := frozenPre.2
        rw [← vals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
        exact hit
    have outer : OuterOK rows src :=
      ⟨sameT ▸ phys.store, sameT ▸ phys.levels, sameT ▸ phys.inst, overlay,
        engine_new_declMetaAgrees envOK.table envOK.quotKind new,
        by rw [sameT, sameEnv, sameCtx]; exact envOK,
        by rw [sameEnv, sameCtx, knownEq]; exact knownRes.knownOK, by rw [world]; exact safeNat⟩
    have worldMatches : WorldMatches (staticWorld t ev ctx ctx.known) src := world ▸ outer.world
    obtain ⟨G', inv, _, _, _, _⟩ := engine_new_of_store_inv hsinv empty new' worldMatches
    have restored : { src with budget := en.budget } = en := by cases en; rfl
    have sameWorld : engineWorld { src with budget := en.budget } = engineWorld src :=
      engineWorld_congr rfl rfl rfl rfl
    have restoredInv := (world.symm ▸ inv).with_budget en.budget
    rw [← sameWorld, restored] at restoredInv
    have hnatEmpty : en.s.native.contents.entries = [] := nativeEmpty (knownEq.symm ▸ hkey)
    have hholdOut : HolderOK t ev en.s.verdict_known en.s.native := by
      intro ctx' _ m hm
      rw [hnatEmpty] at hm
      cases hm
    exact ⟨restored ▸ outer.with_budget en.budget, ⟨G', _, restoredInv, rfl, rfl, rfl⟩,
      sameT, sameEnv, sameCtx, knownEq, keyOut.trans knownEq, hholdOut, locals⟩

private theorem workerDeclarationLoop_cert_coreP
    {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s store : nbe.Store} {decl : env.Decl} {value : Option U32}
    {isTheorem : Bool} {lim : limits.Limits}
    {o : Option InputId} {q rest : Cursor pureSignature} {rows : U32 → Option env.Decl} {G : Ghost}
    (dead : ctx.live = false) (phys : TermsPhysOK t) (flat : LevelMapBaseOK t)
    (envOK : EnvOK t ev ctx rows)
    (keysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (knownRes : KnownResolutions ev ctx ctx.known)
    (safeNat : ∀ (t' : term.Terms), TermsPhysOK t' → TermsPrefix t t' → EnvOK t' ev ctx rows →
      ∀ n, (staticWorld t' ev ctx ctx.known).authorized n →
        NatReservedOK (staticWorld t' ev ctx ctx.known))
    (storeVs : ∃ vs, StoreInv (staticWorld t ev ctx ctx.known) G { s with native := vs } ev)
    (empty : ∀ lid, G.locals s.context.val lid = none)
    (closed : DeclsClosed t ev) (holder : HolderOK t ev s.verdict_known s.native)
    (hsafe : decl.unsafe_ = false)
    (dTyBound : decl.ty.val < termLen t.scope)
    (dValBound : ∀ v, value = some v → v.val < termLen t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.check.check_declaration_loop t ev ctx s decl value isTheorem lim
      body.eval body.entry q = .ok ((out, store, .Ok ()), rest)) :
    Layered.Check.DeclDerivesCert (staticWorld t ev ctx ctx.known) decl value isTheorem := by
  dsimp only at run
  rw [Twin.Body.Kernel.check.check_declaration_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : WorkerDeclarationArgs) qc
      (res : term.Terms × nbe.Store × WorkerResult) _ =>
      let (t, ev, ctx, s, d, value, isThm, _) := p
      ctx.live = false → TermsPhysOK t → LevelMapBaseOK t →
      EnvOK t ev ctx rows →
      FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base →
      KnownResolutions ev ctx ctx.known →
      (∀ (t' : term.Terms), TermsPhysOK t' → TermsPrefix t t' → EnvOK t' ev ctx rows →
        ∀ n, (staticWorld t' ev ctx ctx.known).authorized n →
          NatReservedOK (staticWorld t' ev ctx ctx.known)) →
      (∃ G vs, StoreInv (staticWorld t ev ctx ctx.known) G { s with native := vs } ev ∧
        ∀ lid, G.locals s.context.val lid = none) →
      DeclsClosed t ev → HolderOK t ev s.verdict_known s.native →
      d.unsafe_ = false → d.ty.val < termLen t.scope →
      (∀ v, value = some v → v.val < termLen t.scope) →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      res.2.2 = .Ok () →
      Layered.Check.DeclDerivesCert (staticWorld t ev ctx ctx.known) d value isThm)
    _ ?_ () _ q (out, store, .Ok ()) rest run
    dead phys flat envOK keysBase knownRes safeNat ⟨G, storeVs.choose, storeVs.choose_spec, empty⟩ closed holder
    hsafe dTyBound dValBound legal rfl
  intro _ ⟨t, ev, ctx, store, d, value, isThm, lim⟩ calls ih q res rest run
    dead phys flat envOK keysBase knownRes safeNat ⟨G, vs, storeInv, empty⟩ closed holder
    hsafe dTyBound dValBound legal okRes
  dsimp only at run dead phys flat envOK keysBase knownRes safeNat closed holder hsafe dTyBound dValBound okRes ⊢
  obtain ⟨frozen, frozenRun, run⟩ := bind_lift_ok run
  obtain ⟨params, paramsRun, run⟩ := bind_lift_ok run
  obtain ⟨en, _, newRun, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ newRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨en₁, mode, run⟩ := bind_lift_ok run
  unfold nbe.Engine.native_on_demand at mode
  cases Result.ok_injective mode
  obtain ⟨configured, _, run⟩ := bind_lift_ok run
  obtain ⟨en₂, limited, run⟩ := bind_lift_ok run
  unfold nbe.Engine.limit_recursion at limited
  obtain ⟨depth, _, limited⟩ := bind_eq_ok limited
  cases Result.ok_injective limited
  obtain ⟨budget, _, run⟩ := bind_lift_ok run
  obtain ⟨_, started, run⟩ := bind_lift_ok run
  obtain ⟨threshold, rfl⟩ := Layered.Check.attempt_fields started
  obtain ⟨⟨r, checked⟩, _, typed, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ typed
  have legalAfterTyped := allReplies_suffix (cut ▸ legal)
  obtain ⟨finished, finishRun, run⟩ := bind_lift_ok run
  obtain ⟨pending, _, run⟩ := bind_lift_ok run
  obtain ⟨parts, partsEq, run⟩ := bind_lift_ok run
  unfold nbe.Engine.into_parts at partsEq
  cases Result.ok_injective partsEq
  have safeNat0 : ∀ n, (staticWorld t ev ctx ctx.known).authorized n →
      NatReservedOK (staticWorld t ev ctx ctx.known) :=
    safeNat t phys (Layered.Check.TermsPrefix.refl t) envOK
  obtain ⟨outer, ⟨G', Δ, inv, hΔparams, hΔuns, _⟩, sameT, sameEnv, sameCtx, knownEq,
    keyOut, holderStart, noLocals⟩ :=
    workerEngine_seed_poolP dead frozenRun phys envOK knownRes safeNat0 ⟨vs, storeInv⟩ empty holder newRun
  obtain ⟨invConfigured, outerConfigured⟩ := workerEngine_config_inv inv outer depth budget threshold
  let start := { en with native := nbe.Native.OnDemand, depth_limit := depth, budget, region_at := threshold }
  change Inv (engineWorld start) G' Δ start at invConfigured
  change OuterOK rows start at outerConfigured
  have startWorld : engineWorld start = staticWorld t ev ctx ctx.known :=
    engineWorld_eq_staticWorld sameT sameEnv sameCtx knownEq
  cases pending with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    dsimp only at okRes
    rw [okRes] at finishRun
    have rOk : r = .Ok () := budget_finish_ok finishRun
    subst rOk
    obtain ⟨G₂, hp, hcert⟩ := workerCheckTyped_certP invConfigured legal typed
    have cert := declCertificate_to_derivesCert hp hcert noLocals (hΔuns.trans hsafe)
      (hΔparams.trans (cloneVec_u32_val paramsRun))
    exact startWorld ▸ cert
  | some op =>
    obtain ⟨⟨verdicts, writeBack⟩, writeBackRun, run⟩ := bind_lift_ok run
    unfold nbe.Store.verdicts at writeBackRun
    cases Result.ok_injective writeBackRun
    obtain ⟨⟨settledDecls, terms, native'⟩, mid, authorized, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ authorized
    have legalNext := allReplies_suffix (cut ▸ legalAfterTyped)
    have checkedKey : checked.s.verdict_known = ctx.known :=
      (check_typed_verdict_knownP legal typed).trans keyOut
    have closed' : DeclsClosed start.t start.env := by rw [sameT, sameEnv]; exact closed
    have holder' : HolderOK start.t start.env start.s.verdict_known start.s.native := by
      rw [sameT, sameEnv]; exact holderStart
    obtain ⟨G₂, post⟩ := workerCheckTyped_frameP invConfigured outerConfigured (sameT.symm ▸ flat) legal typed
    have emptyOut : checked.locals.val = [] := by rw [post.sameLocals, noLocals]
    obtain ⟨checkedClosed0, checkedHolder0, checkedStored, checkedEmpty⟩ :=
      worker_readback_store outerConfigured post.toQuotePost emptyOut closed' holder'
    have checkedWorld : engineWorld checked = staticWorld checked.t ev ctx ctx.known :=
      engineWorld_eq_staticWorld rfl (post.env.trans sameEnv) (post.context.trans sameCtx) (post.known.trans knownEq)
    have checkedPhys : TermsPhysOK checked.t := ⟨post.outer.store, post.outer.levels, post.outer.inst⟩
    let before := outerConfigured.store.terms.store
    let after := post.outer.store.terms.store
    have checkedPre : TermsPrefix t checked.t := by
      have hp : TermsPrefix start.t checked.t :=
        ⟨arenaVals_prefix_of_extends before.packed after.packed post.xN.packed,
          arenaVals_prefix_of_extends before.extra after.extra post.xN.extra,
          arenaVals_prefix_of_extends before.level_args after.level_args post.xN.level_args,
          arenaVals_prefix_of_extends before.wide_masks after.wide_masks post.xN.wide_masks,
          arenaVals_prefix_of_extends before.nats after.nats post.xN.nats,
          arenaVals_prefix_of_extends before.strs after.strs post.xN.strs,
          arenaVals_prefix_of_extends outerConfigured.levels.mem post.outer.levels.mem post.xL⟩
      rwa [sameT] at hp
    have checkedFlat : LevelMapBaseOK checked.t :=
      (sameT.symm ▸ flat).of_mapKeep (post.map arcGetMutLaw)
    have checkedEnvOK : EnvOK checked.t ev ctx rows := by
      have h := post.outer.env; rwa [post.env, sameEnv, post.context, sameCtx] at h
    have checkedClosed : DeclsClosed checked.t ev := by
      rwa [post.env, sameEnv] at checkedClosed0
    have checkedHolder : HolderOK checked.t ev checked.s.verdict_known checked.s.native := by
      rwa [post.env, sameEnv] at checkedHolder0
    have checkedInv : StoreInv (staticWorld checked.t ev ctx ctx.known) G₂ checked.s ev := by
      rw [← checkedWorld, ← sameEnv, ← post.env]; exact checkedStored
    obtain ⟨checkedNodes, checkedLevels⟩ := workerPrefixExtends phys checkedPhys checkedPre
    obtain ⟨termsPhys, termsPre, _, _, termsFlat, termsEnvOK, termsClosed,
      termsHolder, _, termsWorld, termsInv, _, _, _⟩ :=
      workerAuthorized_stepP dead checkedPhys checkedFlat checkedEnvOK keysBase knownRes
        checkedClosed checkedHolder checkedKey checkedInv legalAfterTyped authorized
    have lenLe1 : termLen t.scope ≤ termLen checked.t.scope :=
      termLen_le_of_prefix phys.store.terms.store checkedPhys.store.terms.store checkedPre
    have lenLe2 : termLen checked.t.scope ≤ termLen terms.scope :=
      termLen_le_of_prefix checkedPhys.store.terms.store termsPhys.store.terms.store termsPre
    have nextCert := ih () _ mid res rest (MBody.evalWith_call_ok run)
      dead termsPhys termsFlat termsEnvOK keysBase knownRes
      (fun t' ht' hpre' => safeNat t' ht' ((checkedPre.trans termsPre).trans hpre'))
      ⟨G₂, native', termsInv, checkedEmpty⟩
      termsClosed (checkedKey.symm ▸ termsHolder)
      hsafe (lt_of_lt_of_le dTyBound (Nat.le_trans lenLe1 lenLe2))
      (fun v hv => lt_of_lt_of_le (dValBound v hv) (Nat.le_trans lenLe1 lenLe2))
      legalNext okRes
    rw [termsWorld] at nextCert
    exact DeclDerivesCert.restrict phys.store phys.levels envOK checkedNodes checkedLevels
      dTyBound dValBound nextCert

private theorem workerTermClosed_lt_termLen {t : term.Terms} {e : U32}
    (ht : TermsPhysOK t) (hc : TermClosed t e) : e.val < termLen t.scope := by
  obtain ⟨raw, hden, _⟩ := hc
  have hcell : ∃ nd, termCell t.scope e.val = some nd := by
    cases hden <;> exact ⟨_, ‹_›⟩
  obtain ⟨_, hnd⟩ := hcell
  exact termCell_some_lt ht.store.terms.store.packed hnd

/-! ### Job checking on a legal cursor -/

/-- A legal declaration-checking run gives the model checks for an accepted declaration. -/
theorem check_declaration_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : FlushInput s k g) (hsafe : SafeRowsFor s k g)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermsForkEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st)
    (hgen : st.generation = none ∨ st.generation = some job.context.generation)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.check.check_declaration t ev job.context st job.decl job.value job.theorem job.limits) q = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.check.check_declaration.eq_body] at run
  obtain ⟨live, liveEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context.live = .ok live at liveEq
  cases Result.ok_injective liveEq
  obtain ⟨_, asserted, run⟩ := body_bind_lift_ok run
  have dead : job.context.live = false := by
    simpa using (Layered.Terms.massert_ok (b := (!job.context.live) = true) asserted)
  obtain ⟨⟨mid, checked, r⟩, _, loop, run⟩ := body_bind_ok run
  obtain ⟨final, _, formatted, run⟩ := body_bind_ok run
  obtain ⟨done, _⟩ := body_lift_ok run
  cases Result.ok_injective done
  have rOk : r = .Ok () := by
    cases r with
    | Ok _ => rfl
    | Err _ =>
      obtain ⟨_, _, _, formatted⟩ := body_bind_ok formatted
      obtain ⟨_, _, _, formatted⟩ := body_bind_ok formatted
      obtain ⟨done', _⟩ := body_lift_ok formatted
      cases Result.ok_injective done'
  subst rOk
  have hjobMem : job ∈ s.jobs.val := List.mem_of_getElem? hj
  have valid : JobOK s g.rows job := hrep.jobs.jobs job hjobMem
  let src := hrep.phys.terms
  have ht : TermsPhysOK t := hsnapT.1
  have fork : TermsForkEq t s.t := hsnapT.2
  have reader := workerEnvOK valid.env hsnapE.2.1 hsnapE.1 hsnapE.2.2.tables.1
  have namesEq := arenaCell_agree valid.env.namesWF hsnapE.2.2.tables.1 hsnapE.2.1.2.2.1
  have keysEq := arenaCell_agree hrep.phys.keys.tables.flush.2.1 hsnapE.2.2.tables.2.1 hsnapE.2.1.2.2.2
  have nodes := fork.2.1.cells_eq ht.store.terms.store src.store.terms.store
  have levels := arenaCell_agree src.levels.mem ht.levels.mem fork.1.2.2.2
  have lvlLen := arenaLen_agree src.levels.mem ht.levels.mem fork.1.2.2.2
  have forkEnv : EnvOK t ev job.context g.rows :=
    envOK_of_cells_eq reader rfl rfl rfl reader.namesWF rfl (fun _ => rfl) (congrFun nodes) lvlLen
  have known : KnownResolutions ev job.context job.context.known := by
    intro i txt m atText atSlot
    rw [resolve_name_map hsnapE.2.1.2.1]
    exact valid.known i txt m atText atSlot
  have receipts : HolderOK t ev st.verdict_known st.native := by
    apply hst.holder.grow (fork.2.1.symm.extends src.store.terms.store ht.store.terms.store)
      (fun i x hit => by rwa [levels])
      (fun i x hit => index_cell_iff.mpr (keysEq.symm ▸ index_cell_iff.mp hit))
      (fun i x hit => index_cell_iff.mpr (namesEq.symm ▸ index_cell_iff.mp hit))
    intro _ d hit
    exact ⟨d, by rwa [hsnapE.2.1.1], RowKept.refl d⟩
  have worldSnap := worker_staticWorld_snapshot (t := t) (ctx := job.context)
    (kn := job.context.known) valid.env.table reader.table hsnapE.2.1 namesEq keysEq
  have worldFork := staticWorld_of_cells (ev := s.env) (ctx := job.context)
    (kn := job.context.known) fork.2.1 src.store.terms.store ht.store.terms.store levels
  have world := worldSnap.trans worldFork
  have closed : DeclsClosed t ev := by
    apply declsClosed_of_agree hrep.caches.declsClosed nodes
    · intro n; rw [hsnapE.2.1.1]
    · intro nm h
      obtain ⟨n, d, named, key, declared⟩ := h
      exact ⟨n, d, by simpa only [nameGet, hsnapE.2.1.2.1] using named,
        keysEq.symm ▸ key, hsnapE.2.1.1.symm ▸ declared⟩
    · unfold PartialShape; rw [hsnapE.2.1.1]; exact hrep.partialShape
  have hGInv : ∃ G vs, StoreInv (staticWorld t ev job.context job.context.known) G { st with native := vs } ev ∧
      ∀ lid, G.locals st.context.val lid = none := by
    rcases hst with ⟨_, _, values⟩ | ⟨tag, tagGen, _, _, _, _, read⟩
    · obtain ⟨vs, hinvVs⟩ := values (staticWorld t ev job.context job.context.known) ev
      exact ⟨Ghost.init, vs, hinvVs, fun _ => rfl⟩
    · rcases hgen with hnone | hsome
      · rw [tagGen] at hnone; cases hnone
      · have eq := Option.some.inj (tagGen.symm.trans hsome)
        obtain ⟨_, _, G, req, _, henv, inv, locals⟩ := read s.env job.context (.queued hjobMem) eq
        obtain rfl := req rfl
        exact ⟨G, st.native, world.symm ▸ StoreInv.env_congr_rows inv henv reader, locals⟩
  obtain ⟨G, vs, storeInv, empty⟩ := hGInv
  have flat := hrep.phys.levelMapBase.of_mapKeep fork.2.2
  have safeNat : ∀ (t' : term.Terms), TermsPhysOK t' → TermsPrefix t t' →
      EnvOK t' ev job.context g.rows →
      ∀ n, (staticWorld t' ev job.context job.context.known).authorized n →
        NatReservedOK (staticWorld t' ev job.context job.context.known) :=
    fun _ _ _ env' _ auth => auth.2.natReservedOK env' known.knownOK
  have dTyBoundS : job.decl.ty.val < termLen s.t.scope :=
    workerTermClosed_lt_termLen src valid.closed.1
  have dValBoundS : ∀ v, job.value = some v → v.val < termLen s.t.scope := fun v hv =>
    workerTermClosed_lt_termLen src (valid.closed.2 v (by simp [hv]))
  have hlenEq : termLen t.scope = termLen s.t.scope := fork.1.2.2.1
  have hcertT := workerDeclarationLoop_cert_coreP dead ht flat forkEnv hsnapE.2.2.tables.2.1.base known safeNat
    ⟨vs, storeInv⟩ empty closed receipts valid.safe.1 (hlenEq.symm ▸ dTyBoundS)
    (fun v hv => hlenEq.symm ▸ dValBoundS v hv) hq loop
  have hNodesExt : TermArenasExtend s.t.scope t.scope :=
    fork.2.1.symm.extends src.store.terms.store ht.store.terms.store
  have hLevelsExt : ArenaExtends s.t.u.levels t.u.levels :=
    fun i x h => levels ▸ h
  have hcertS := Layered.Check.DeclDerivesCert.restrict src.store src.levels reader
    hNodesExt hLevelsExt dTyBoundS dValBoundS hcertT
  exact WorkerSoundP.worker_declDerivesCert_sound src hrep.phys.keys hrep.live.table
    hrep.jobs hsafe.sound (hsafe.prefix idx) (hsafe.cone idx e)
    hinv hj hidx he hsnapE hcertS

/-- A legal run of a queued check job establishes its model checks. -/
theorem check_job_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {j idx : Nat}
    {job : parse.Job}
    {e : Model.Entry}
    (hrep : FlushInput s k g) (hsafe : SafeRowsFor s k g)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermsForkEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', .Ok ())) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.check_job.eq_body] at run
  obtain ⟨ctx, hctx, run⟩ := body_bind_lift_ok run
  have actualCtx : job.context = ctx := Result.ok_injective hctx
  subst ctx
  obtain ⟨selected, after, select, run⟩ := body_bind_ok run
  have selectedSrc := Leap.Host.Transfer.nbe.Store.for_context_src hq select
  obtain ⟨_, cut⟩ := body_prefix _ _ select
  have legal : AllReplies (LegalReply pureSessionProgram.closures o) after := allReplies_suffix (cut ▸ hq)
  obtain ⟨ctx, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨decl, hdecl, run⟩ := body_bind_lift_ok run
  have actualCtx : job.context = ctx := Result.ok_injective hctx
  have actualDecl : job.decl = decl := Result.ok_injective hdecl
  subst ctx decl
  obtain ⟨pool, gen⟩ := pool_for_job hrep.jobs (List.mem_of_getElem? hj) hst selectedSrc
  exact check_declaration_soundP hrep hsafe hinv hj hidx he hsnapT hsnapE
    pool (.inr gen) legal (bodyAt_of run)

private theorem workerEngine_new_phys_fields {cfg : limits.Config}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (hnew : nbe.Engine.new cfg t frozen env context s params unsafe_ partial_ = .ok en) :
    en.s.vals = s.vals ∧ en.s.u = s.u ∧ en.params = params ∧ en.failure = none := by
  unfold nbe.Engine.new at hnew
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at hnew; dsimp only at hnew
  obtain ⟨s1', hs1', hnew⟩ := bind_eq_ok hnew
  obtain ⟨⟨_, _, _, s2', _⟩, hs2', hnew⟩ := bind_eq_ok hnew
  obtain ⟨known, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s3, hk, hnew⟩ := bind_eq_ok hnew
  have hs3 : s3.vals = s2'.vals ∧ s3.u = s2'.u := by
    unfold nbe.Store.keep_verdicts_for at hk
    obtain ⟨_, _, hk⟩ := bind_eq_ok hk
    split at hk
    · obtain ⟨_, _, hk⟩ := bind_eq_ok hk
      cases Result.ok_injective hk; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective hk; exact ⟨rfl, rfl⟩
  simp only [lift, bind_ok] at hnew
  iterate 11 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have hs2 : s2'.vals = s.vals ∧ s2'.u = s.u := by
    cases hs1C : s1' with
    | inr r =>
      rw [hs1C] at hs2'
      cases Result.ok_injective hs2'
      by_cases hsc0 : scope ≠ 0#u32
      · have hbn : (scope != 0#u32) = true := bne_iff_ne.mpr hsc0
        simp only [hbn, ↓reduceIte] at hs1'
        obtain ⟨s2a, hs2a, hs1'⟩ := bind_eq_ok hs1'
        split at hs2a
        · obtain ⟨s3a, hs3a, hs2a⟩ := bind_eq_ok hs2a
          split at hs3a
          · obtain ⟨b2, _, hs3a⟩ := bind_eq_ok hs3a
            split at hs3a
            · cases Result.ok_injective hs3a; cases Result.ok_injective hs2a
              cases Result.ok_injective hs1'; cases hs1C; exact ⟨rfl, rfl⟩
            · cases Result.ok_injective hs3a; cases Result.ok_injective hs2a
              cases Result.ok_injective hs1'; cases hs1C
          · cases Result.ok_injective hs3a; cases Result.ok_injective hs2a
            cases Result.ok_injective hs1'; cases hs1C
        · cases Result.ok_injective hs2a; cases Result.ok_injective hs1'; cases hs1C
      · have hbn : (scope != 0#u32) = false := by simp [Classical.not_not.mp hsc0]
        simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hs1'
        cases Result.ok_injective hs1'; cases hs1C
    | inl _ =>
      rw [hs1C] at hs2'
      iterate 8 obtain ⟨_, _, hs2'⟩ := bind_eq_ok hs2'
      obtain ⟨_, _, _, _, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hs2')
      exact ⟨rfl, rfl⟩
  exact ⟨hs3.1.trans hs2.1, hs3.2.trans hs2.2, rfl, rfl⟩

/-- Full native-retry loop postcondition for `check.check_declaration_loop`: calls
`check_typed_worker_phys_runP` directly per attempt and proves all term, name, prefix, backing,
level-map, hint-index, store, checked-store, strings, and loop-error invariants across arbitrary
native retries. -/
private theorem workerDeclarationLoop_full_postP
    {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s store : nbe.Store} {decl : env.Decl} {value : Option U32}
    {isTheorem : Bool} {lim : limits.Limits} {verdict : WorkerResult}
    {o : Option InputId} {q rest : Cursor pureSignature} {rows : U32 → Option env.Decl} {G : Ghost}
    (dead : ctx.live = false) (phys : TermsPhysOK t) (tNames : TermNamesIn t ev.names)
    (flat : LevelMapBaseOK t) (hhint : HintIndexOK t.scope.hints t.scope ev.names)
    (storePhys : StorePhysOK s t.scope ev.names)
    (envOK : EnvOK t ev ctx rows) (envNames : EnvNamesIn rows (arenaLen ev.names))
    (keys : FlushNameKeysOK ev) (ctxNames : ContextNamesIn ctx ev.names)
    (paramNames : ∀ p ∈ decl.params.val, p.val < arenaLen ev.names)
    (knownRes : KnownResolutions ev ctx ctx.known)
    (safeNat : ∀ (t' : term.Terms), TermsPhysOK t' → TermsPrefix t t' → EnvOK t' ev ctx rows →
      ∀ n, (staticWorld t' ev ctx ctx.known).authorized n →
        NatReservedOK (staticWorld t' ev ctx ctx.known))
    (storeInv : StoreInv (staticWorld t ev ctx ctx.known) G s ev)
    (empty : ∀ lid, G.locals s.context.val lid = none)
    (key : s.verdict_known = ctx.known) (generation : s.generation = some ctx.generation)
    (closed : DeclsClosed t ev) (holder : HolderOK t ev s.verdict_known s.native)
    (names : ∀ n, (n, true) ∈ s.native.contents.entries → n.val < arenaLen ev.names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.check.check_declaration_loop t ev ctx s decl value isTheorem lim
      body.eval body.entry q = .ok ((out, store, verdict), rest)) :
    TermsPhysOK out ∧ TermNamesIn out ev.names ∧ TermsPrefix t out ∧
      Layered.Stateful.TermsBackingKept t out ∧ Layered.Session.MapKeep t out ∧
      LevelMapBaseOK out ∧ HintIndexOK out.scope.hints out.scope ev.names ∧
      StorePhysOK store out.scope ev.names ∧ CheckedStoreOK out ev ctx store ∧
      (TermStringsUtf8 t → TermStringsUtf8 out) ∧
      (∀ err, verdict = .Err err → ErrorPhysOK err ev.names ∧
        (TermStringsUtf8 t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms)) := by
  dsimp only at run
  rw [Twin.Body.Kernel.check.check_declaration_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : WorkerDeclarationArgs) qc
      (res : term.Terms × nbe.Store × WorkerResult) _ =>
      let (t, ev, ctx, s, d, _value, _isThm, _) := p
      ctx.live = false → TermsPhysOK t → TermNamesIn t ev.names →
      LevelMapBaseOK t → HintIndexOK t.scope.hints t.scope ev.names →
      StorePhysOK s t.scope ev.names →
      EnvOK t ev ctx rows → EnvNamesIn rows (arenaLen ev.names) →
      FlushNameKeysOK ev → ContextNamesIn ctx ev.names →
      (∀ p ∈ d.params.val, p.val < arenaLen ev.names) →
      KnownResolutions ev ctx ctx.known →
      (∀ (t' : term.Terms), TermsPhysOK t' → TermsPrefix t t' → EnvOK t' ev ctx rows →
        ∀ n, (staticWorld t' ev ctx ctx.known).authorized n →
          NatReservedOK (staticWorld t' ev ctx ctx.known)) →
      (∃ G, StoreInv (staticWorld t ev ctx ctx.known) G s ev ∧
        ∀ lid, G.locals s.context.val lid = none) →
      s.verdict_known = ctx.known → s.generation = some ctx.generation →
      DeclsClosed t ev → HolderOK t ev s.verdict_known s.native →
      (∀ n, (n, true) ∈ s.native.contents.entries → n.val < arenaLen ev.names) →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      TermsPhysOK res.1 ∧ TermNamesIn res.1 ev.names ∧ TermsPrefix t res.1 ∧
        Layered.Stateful.TermsBackingKept t res.1 ∧ Layered.Session.MapKeep t res.1 ∧
        LevelMapBaseOK res.1 ∧ HintIndexOK res.1.scope.hints res.1.scope ev.names ∧
        StorePhysOK res.2.1 res.1.scope ev.names ∧ CheckedStoreOK res.1 ev ctx res.2.1 ∧
        (TermStringsUtf8 t → TermStringsUtf8 res.1) ∧
        (∀ err, res.2.2 = .Err err → ErrorPhysOK err ev.names ∧
          (TermStringsUtf8 t → ∀ storage, errorStorage err = some storage →
            TermStringsUtf8 storage.terms)))
    _ ?_ () _ q (out, store, verdict) rest run
    dead phys tNames flat hhint storePhys envOK envNames keys ctxNames paramNames
    knownRes safeNat ⟨G, storeInv, empty⟩
    key generation closed holder names legal
  intro _ ⟨t, ev, ctx, store, d, value, isThm, lim⟩ calls ih q res rest run
    dead phys tNames flat hhint storePhys envOK envNames keys ctxNames paramNames
    knownRes safeNat ⟨G, storeInv, empty⟩
    key generation closed holder names legal
  dsimp only at run dead phys tNames flat hhint storePhys envOK envNames keys ctxNames paramNames knownRes safeNat key generation closed holder names ⊢
  obtain ⟨frozen, frozenRun, run⟩ := bind_lift_ok run
  obtain ⟨params, paramsRun, run⟩ := bind_lift_ok run
  obtain ⟨en, _, newRun, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ newRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨en₁, mode, run⟩ := bind_lift_ok run
  unfold nbe.Engine.native_on_demand at mode
  cases Result.ok_injective mode
  obtain ⟨configured, _, run⟩ := bind_lift_ok run
  obtain ⟨en₂, limited, run⟩ := bind_lift_ok run
  unfold nbe.Engine.limit_recursion at limited
  obtain ⟨depth, _, limited⟩ := bind_eq_ok limited
  cases Result.ok_injective limited
  obtain ⟨budget, _, run⟩ := bind_lift_ok run
  obtain ⟨_, started, run⟩ := bind_lift_ok run
  obtain ⟨threshold, rfl⟩ := Layered.Check.attempt_fields started
  obtain ⟨⟨r, checked⟩, _, typed, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ typed
  have legalAfterTyped := allReplies_suffix (cut ▸ legal)
  obtain ⟨finished, finishRun, run⟩ := bind_lift_ok run
  obtain ⟨pending, _, run⟩ := bind_lift_ok run
  obtain ⟨parts, partsEq, run⟩ := bind_lift_ok run
  unfold nbe.Engine.into_parts at partsEq
  cases Result.ok_injective partsEq
  have safeNat0 : ∀ n, (staticWorld t ev ctx ctx.known).authorized n →
      NatReservedOK (staticWorld t ev ctx ctx.known) :=
    safeNat t phys (Layered.Check.TermsPrefix.refl t) envOK
  obtain ⟨outer, ⟨G', Δ, inv, -, -, -⟩, sameT, sameEnv, sameCtx, knownEq,
    keyOut, nativeEq, genOut, noLocals⟩ :=
    workerEngine_seedP dead frozenRun phys envOK knownRes.knownOK safeNat0 storeInv empty key newRun
  obtain ⟨invConfigured, outerConfigured⟩ := workerEngine_config_inv inv outer depth budget threshold
  let start := { en with native := nbe.Native.OnDemand, depth_limit := depth, budget, region_at := threshold }
  change Inv (engineWorld start) G' Δ start at invConfigured
  change OuterOK rows start at outerConfigured
  obtain ⟨sourceBudget, _, newSrc⟩ := workerEngine_new_normalize_budget_src dead newRun
  have srcTermsPhys :=
    engine_new_terms_phys_ok phys storePhys.termsIn
      (fun _ h => by cases Option.some.inj h; exact ⟨t, phys.store.terms.store, .refl _, frozenRun⟩) newSrc
  have startTermsPhys : EngineTermsPhysOK start :=
    ⟨srcTermsPhys.terms, srcTermsPhys.storeTerms, srcTermsPhys.locals, srcTermsPhys.frozen,
      srcTermsPhys.failureExpr⟩
  obtain ⟨startValsEq, startUEq, startParamsEq, startFailureNone⟩ := workerEngine_new_phys_fields newSrc
  have startStoreNames : StoreNamesOK start.s start.env.names := by
    rw [sameEnv]
    exact ⟨by rw [startUEq]; exact storePhys.names.lvlNames,
      by rw [startValsEq]; exact storePhys.names.valNames⟩
  have startParamsIn : ∀ p ∈ start.params.val, p.val < arenaLen start.env.names := by
    intro p hp
    rw [sameEnv]
    rw [startParamsEq, cloneVec_u32_val paramsRun] at hp
    exact paramNames p hp
  have startTransferWF : EvalPollSim.EvalTransferWF start :=
    { storeWF := sameT ▸ phys.store.terms.store
      termLevelsWF := sameT ▸ phys.levels.mem
      termLevelMapFlat := fun fm hfm => by
        rw [sameT] at hfm
        exact flat fm hfm
      namesWF := sameEnv ▸ envOK.namesWF
      declsFlat := sameEnv ▸ envOK.declsFlat
      nameMapFlat := sameEnv ▸ envOK.nameMapFlat
      storeLevelsWF := startUEq ▸ storeInv.levels.mem
      storeLevelMapFlat := startUEq ▸ storeInv.clearable.uFlat }
  have closed' : DeclsClosed start.t start.env := by rw [sameT, sameEnv]; exact closed
  have holder' : HolderOK start.t start.env start.s.verdict_known start.s.native := by
    rw [sameT, sameEnv]; exact keyOut.symm ▸ nativeEq.symm ▸ holder
  have names' (n : U32) (mem : (n, true) ∈ start.s.native.contents.entries) :
      n.val < arenaLen start.env.names := by
    rw [sameEnv]; exact names n (nativeEq ▸ mem)
  have gen' : start.s.generation = some start.context.generation := by
    rw [sameCtx]; exact genOut.trans generation
  have known' : start.known = start.context.known := by rw [sameCtx]; exact knownEq
  have checkedPost := workerCheckTyped_store_postP invConfigured outerConfigured
    (sameT.symm ▸ flat) closed' holder' names' gen' known' noLocals legal typed
  rw [sameT, sameEnv, sameCtx] at checkedPost
  obtain ⟨checkedPhys, checkedPre, checkedMap, checkedFlat, checkedEnvOK, checkedClosed, checkedStore⟩ := checkedPost
  obtain ⟨checkedBack, _⟩ := check_typed_backingP legal typed
  rw [sameT] at checkedBack
  have checkedHints : HintIndexOK checked.t.scope.hints checked.t.scope ev.names :=
    HintIndexOK.of_backing_prefix hhint phys checkedPhys checkedPre checkedBack
  have startWorkerNames : EvalPollSim.WorkerEngineNamesOK rows start :=
    { tNames := sameT.symm ▸ sameEnv.symm ▸ tNames
      storeNames := startStoreNames
      envRows := sameEnv.symm ▸ envOK.table
      envNames := sameEnv.symm ▸ envNames
      keys := sameEnv.symm ▸ keys
      known := knownEq.symm ▸ sameEnv.symm ▸ ctxNames.2
      ctxNames := sameCtx.symm ▸ sameEnv.symm ▸ ctxNames
      params := startParamsIn
      failureNames := fun _ hf => by rw [startFailureNone] at hf; cases hf }
  obtain ⟨hWPost, _, checkedStrings, checkedErrW⟩ :=
    check_typed_worker_phys_runP (rows := rows) startTransferWF startTermsPhys
      legal typed
  have checkedWorkerNames := hWPost.2.1 startWorkerNames
  have checkedEnvEq : checked.env = ev := hWPost.1.2.2.1.trans sameEnv
  have checkedNames : TermNamesIn checked.t ev.names := checkedEnvEq ▸ checkedWorkerNames.tNames
  have checkedStorePhys : StorePhysOK checked.s checked.t.scope ev.names :=
    ⟨hWPost.1.1.storeTerms, checkedEnvEq ▸ checkedWorkerNames.storeNames⟩
  have checkedErr : ∀ err, r = .Err err → ErrorPhysOK err ev.names ∧
      (TermStringsUtf8 start.t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms) := by
    intro err herr
    have h := checkedErrW startWorkerNames err herr
    exact ⟨checkedEnvEq ▸ h.1, h.2⟩
  rw [sameT] at checkedStrings checkedErr
  cases pending with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    exact ⟨checkedPhys, checkedNames, checkedPre, checkedBack, checkedMap, checkedFlat,
      checkedHints, checkedStorePhys, checkedStore, checkedStrings,
      budget_finish_error_post finishRun checkedErr⟩
  | some op =>
    obtain ⟨⟨verdicts, writeBack⟩, writeBackRun, run⟩ := bind_lift_ok run
    unfold nbe.Store.verdicts at writeBackRun
    cases Result.ok_injective writeBackRun
    obtain ⟨⟨settledDecls, terms, native'⟩, mid, authorized, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ authorized
    have legalNext := allReplies_suffix (cut ▸ legalAfterTyped)
    have checkedKey : checked.s.verdict_known = ctx.known :=
      (check_typed_verdict_knownP legal typed).trans (keyOut.trans key)
    obtain ⟨checkedGen, checkedHolder, checkedBounds, G₂, checkedInv, checkedEmpty⟩ := checkedStore
    obtain ⟨termsPhys, termsPre, termsBack, termsMap, termsFlat, termsEnvOK, termsClosed,
      termsHolder, termsBounds, _, termsInv, termsArenas, termsLevelCells, termsNodeCells⟩ :=
      workerAuthorized_stepP dead checkedPhys checkedFlat checkedEnvOK keys.tables.2.1.base knownRes
        checkedClosed checkedHolder checkedKey checkedInv legalAfterTyped authorized
    have termsNames : TermNamesIn terms ev.names :=
      ⟨fun i u hu => checkedNames.levels i u (by rw [← termsLevelCells]; exact hu),
       fun i nd hnd => checkedNames.nodes i nd (by rw [← termsNodeCells]; exact hnd)⟩
    have termsHints : HintIndexOK terms.scope.hints terms.scope ev.names :=
      HintIndexOK.of_backing_prefix checkedHints checkedPhys termsPhys termsPre termsBack
    have termsStorePhys : StorePhysOK { checked.s with native := native' } terms.scope ev.names :=
      ⟨StoreTermsIn.mono checkedStorePhys.termsIn
          (termLen_le_of_prefix checkedPhys.store.terms.store termsPhys.store.terms.store termsPre),
        ⟨checkedStorePhys.names.lvlNames, checkedStorePhys.names.valNames⟩⟩
    obtain ⟨outPhys, outNames, outPre, outBack, outMap, outFlat, outHints,
      outStorePhys, outChecked, outStrings, outErr⟩ :=
      ih () _ mid res rest (MBody.evalWith_call_ok run)
        dead termsPhys termsNames termsFlat termsHints termsStorePhys
        termsEnvOK envNames keys ctxNames paramNames knownRes
        (fun t' ht' hpre' => safeNat t' ht' ((checkedPre.trans termsPre).trans hpre'))
        ⟨G₂, termsInv, checkedEmpty⟩
        checkedKey checkedGen termsClosed (checkedKey.symm ▸ termsHolder) termsBounds
        legalNext
    have stepStrings : TermStringsUtf8 t → TermStringsUtf8 terms := fun utf8 =>
      TermStringsUtf8.of_arenas checkedPhys termsPhys termsArenas (checkedStrings utf8)
    exact ⟨outPhys, outNames, (checkedPre.trans termsPre).trans outPre,
      (checkedBack.trans termsBack).trans outBack, (checkedMap.trans termsMap).trans outMap,
      outFlat, outHints, outStorePhys, outChecked, fun utf8 => outStrings (stepStrings utf8),
      fun err he => ⟨(outErr err he).1, fun utf8 => (outErr err he).2 (stepStrings utf8)⟩⟩

/-- Physical and store invariants for the job check on a legal cursor. -/
theorem check_job_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s₀ k g)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hhint : HintIndexOK t.scope.hints t.scope ev.names)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_job t ev st job) q = .ok (t', st', r)) :
    CheckJobPost t t' ev job.context st' r := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.check_job.eq_body] at run
  obtain ⟨ctx, ctxEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context = .ok ctx at ctxEq
  cases Result.ok_injective ctxEq
  obtain ⟨selected, _, select, run⟩ := body_bind_ok run
  have selectedSrc := Leap.Host.Transfer.nbe.Store.for_context_src hq select
  obtain ⟨ctxKnown, _, _, knownRun, _, _, _, _, selectedFields⟩ :=
    store_for_context_spec selectedSrc
  unfold synthetic.Context.impl.known at knownRun
  obtain ⟨_, _, knownRun⟩ := bind_eq_ok knownRun
  cases Result.ok_injective knownRun
  have selectedKey : selected.verdict_known = job.context.known := by rw [selectedFields]
  have selectedPhys := storePhysOK_for_context hst selectedSrc
  obtain ⟨envOK, knownRes, generation, holder, bounds, _, closed, G, inv, empty⟩ :=
    workerSelectedStore_seed hrep hjobMem ht htEq hrows hkeys hsnap hpool selectedSrc
  have flat := hrep.phys.levelMapBase.of_mapKeep htEq.2.2
  obtain ⟨_, cut⟩ := body_prefix _ _ select
  have legal := allReplies_suffix (cut ▸ hq)
  obtain ⟨ctx, ctxEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context = .ok ctx at ctxEq
  cases Result.ok_injective ctxEq
  obtain ⟨d, dEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.decl = .ok d at dEq
  cases Result.ok_injective dEq
  rw [Twin.Body.Kernel.check.check_declaration.eq_body] at run
  obtain ⟨live, liveEq, run⟩ := body_bind_lift_ok run
  change Result.ok job.context.live = .ok live at liveEq
  cases Result.ok_injective liveEq
  obtain ⟨_, asserted, run⟩ := body_bind_lift_ok run
  have dead : job.context.live = false := by
    simpa using (Layered.Terms.massert_ok (b := (!job.context.live) = true) asserted)
  obtain ⟨⟨mid, after, verdict⟩, loopTail, check, run⟩ := body_bind_ok run
  obtain ⟨_, _, formatted, run⟩ := body_bind_ok run
  obtain ⟨ret, _⟩ := body_lift_ok run
  cases Result.ok_injective ret
  have safeNat : ∀ (t' : term.Terms), TermsPhysOK t' → TermsPrefix t t' →
      EnvOK t' ev job.context g.rows →
      ∀ n, (staticWorld t' ev job.context job.context.known).authorized n →
        NatReservedOK (staticWorld t' ev job.context job.context.known) :=
    fun _ _ _ env' _ auth => auth.2.natReservedOK env' knownRes.knownOK
  obtain ⟨outPhys, outNames, outPre, outBack, outMap, outFlat, outHints,
    outStorePhys, outChecked, outStrings, loopErr⟩ :=
    workerDeclarationLoop_full_postP dead ht hn flat hhint selectedPhys
      envOK hen hkeys hctx hjobDecl.2.1 knownRes safeNat inv empty selectedKey
      generation closed holder bounds legal check
  have errPost : ∀ err, r = .Err err → ErrorPhysOK err ev.names ∧
      (TermStringsUtf8 t →
        ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
    cases verdict with
    | Ok _ =>
      obtain ⟨done, _⟩ := body_lift_ok formatted
      cases Result.ok_injective done
      intro _ impossible
      cases impossible
    | Err err =>
      obtain ⟨_, cut⟩ := body_prefix _ _ check
      have formatLegal : AllReplies (LegalReply pureSessionProgram.closures o) loopTail :=
        allReplies_suffix (cut ▸ legal)
      obtain ⟨_, _, shape, formatted⟩ := body_bind_ok formatted
      obtain ⟨_, _, attach, formatted⟩ := body_bind_ok formatted
      obtain ⟨done, _⟩ := body_lift_ok formatted
      cases Result.ok_injective done
      obtain ⟨prior, strings⟩ := loopErr err rfl
      intro _ agrees
      cases agrees
      exact declaration_error_format_postP outPhys outNames prior strings formatLegal shape attach
  exact ⟨outPhys, outNames, outPre, outBack, outMap, outFlat, outHints,
    outStorePhys, outChecked, fun err he => (errPost err he).1, outStrings,
    fun utf8 err he => (errPost err he).2 utf8⟩

/-- Physical invariants for a single worker check, with `JobCheckedOKP` on success. -/
theorem check_one_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {job : parse.Job}
    {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s₀ k g)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hhint : HintIndexOK t.scope.hints t.scope ev.names)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hctx : ContextNamesIn job.context ev.names)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_one t ev st job base budget) q = .ok ((t', st', r), budget')) :
    CheckOnePost s₀ g t t' ev st' job base o r := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.check_one.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨child, checked, verdict⟩, after, jobRun, run⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ jobRun
  have jobLegal : AllReplies (LegalReply pureSessionProgram.closures o) used :=
    fun reply mem => (cut ▸ hq) reply (List.mem_append_left _ mem)
  have afterLegal : AllReplies (LegalReply pureSessionProgram.closures o) after :=
    allReplies_suffix (cut ▸ hq)
  have didCheck := bodyAt_truncate (cut ▸ jobRun)
  have key := check_job_verdict_knownP jobLegal didCheck
  have post := check_job_phys_frameP hrep hjobMem ht hn htEq hhint hrows hen hkeys hsnap
    hst hpool hctx hjobDecl jobLegal didCheck
  have childOK := post.terms
  have childLevelMap := checkedChildLevelMapBase hrep.phys.levelMapBase htEq post.mapKeep
  have childNames := post.names
  have pre := post.termsPrefix
  have checkedPhys := post.store
  have checkedOK := post.checked
  obtain ⟨_, afterRead, read, run⟩ := body_bind_ok run
  obtain ⟨_, readCut⟩ := body_prefix _ _ read
  have afterLegal := allReplies_suffix (readCut ▸ afterLegal)
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨action, budgetDone⟩, _, run⟩ := body_bind_lift_ok run
  dsimp only at run
  cases verdict with
  | Err err =>
    obtain ⟨fresh, _, freshRun, run⟩ := body_bind_ok run
    have defaulted := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src afterLegal freshRun
    iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨done, _⟩ := body_lift_ok run
    obtain ⟨_, _, done⟩ := bind_eq_ok done
    obtain ⟨decorated, contextRun, done⟩ := bind_eq_ok done
    cases Result.ok_injective done
    obtain ⟨_, _, empty, untagged⟩ := store_default_spec defaulted
    refine ⟨childOK, childNames, pre, post.mapKeep, post.levelMapBase, post.hintIndex,
      storePhysOK_default defaulted,
      .inl ⟨untagged, (fun _ _ _ mem => by simp [empty] at mem), ?_⟩,
      (fun impossible => nomatch impossible), ?_, post.strings, ?_⟩
    · intro W reader
      exact ⟨_, (store_default_inv defaulted).1⟩
    · intro e eq
      cases eq
      intro storage found
      rw [workerError_context contextRun] at found
      exact post.error err rfl storage found
    · intro utf8 e eq storage found
      cases eq
      rw [workerError_context contextRun] at found
      exact post.errorStrings utf8 err rfl storage found
  | Ok u =>
    cases u
    have verified : JobCheckedOKP o s₀ g.rows ev job :=
      ⟨t, child, st, checked, used, ht, htEq, hpool, jobLegal, didCheck⟩
    have baseBound : child.scope.base_len.val ≤ termLen t.scope := by
      rw [baseLenKept post.backing]
      exact ht.store.terms.freeBounds.baseLen
    have trimFrame {terms : term.Terms} {store : nbe.Store}
        (rewind : child.rewind base = .ok terms)
        (trim : checked.release_values = .ok store ∨ checked.clear = .ok store) :
        CheckOnePost s₀ g t terms ev store job base o (.Ok ()) := by
      obtain ⟨termsOK, termsNames, eq, levels⟩ := terms_rewind_phys_frame ht hn childOK pre baseBound hcp rewind
      have flat : Layered.Session.MapKeep t terms :=
        (terms_rewind_map_flat rewind).trans post.mapKeep
      have fork := workerForkEq termsOK ht eq levels flat
      have hints : HintIndexOK terms.scope.hints terms.scope ev.names := by
        intro hi hit
        rw [fork.1.2.2.1]
        exact hhint hi (((packedHintsKept (terms_rewind_backing_kept rewind)).trans
          (packedHintsKept post.backing)).symm.trans hit)
      have storePhys : StorePhysOK store s₀.t.scope ev.names := by
        rcases trim with release | clear
        · exact storePhysOK_release_values release
        · exact storePhysOK_clear clear
      exact ⟨termsOK, termsNames, TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl t) eq levels,
        flat, post.levelMapBase.of_mapKeep (terms_rewind_map_flat rewind), hints, storePhys,
        workerCheckedPool hrep hjobMem ht childOK htEq pre hrows hkeys hsnap checkedOK key (.inr trim),
        fun _ => ⟨fork, workerCheckpointEqual ht termsOK eq levels hcp, verified⟩,
        (fun _ e => nomatch e), TermStringsUtf8.of_arenas ht termsOK eq, fun _ _ e => nomatch e⟩
    have replayRewind {p tail : Cursor pureSignature} {out : term.Terms}
        (legal : AllReplies (LegalReply pureSessionProgram.closures o) p)
        (run : let b := Twin.Body.Kernel.term.Terms.rewind child base
          b.eval b.entry p = .ok (out, tail)) : child.rewind base = .ok out :=
      Leap.Host.Transfer.term.Terms.rewind_src childOK.store.terms.store
        childLevelMap legal run
    have clearFrame (run : let b := (Twin.Body.Kernel.nbe.Store.clear checked).bind (fun store =>
            (Twin.Body.Kernel.term.Terms.rewind child base).bind (fun terms =>
              Body.lift (Result.ok ((terms, store, core.result.Result.Ok ()), budgetDone))))
        b.eval b.entry afterRead = .ok (((t', st', r), budget'), rest)) :
        CheckOnePost s₀ g t t' ev st' job base o r := by
      dsimp only at run
      obtain ⟨store, _, clear, run⟩ := body_bind_ok run
      obtain ⟨_, clearCut⟩ := body_prefix _ _ clear
      obtain ⟨terms, _, rewind, run⟩ := body_bind_ok run
      have cleared := Leap.Host.Transfer.nbe.Store.clear_src afterLegal clear
      have rewound := replayRewind (allReplies_suffix (clearCut ▸ afterLegal)) rewind
      obtain ⟨endEq, _⟩ := body_lift_ok run
      cases Result.ok_injective endEq
      exact trimFrame rewound (.inr cleared)
    cases action with
    | Clear => exact clearFrame run
    | Release =>
      obtain ⟨store, _, release, run⟩ := body_bind_ok run
      obtain ⟨_, releaseCut⟩ := body_prefix _ _ release
      obtain ⟨terms, _, rewind, run⟩ := body_bind_ok run
      have released := release_values_src afterLegal release
      have rewound := replayRewind (allReplies_suffix (releaseCut ▸ afterLegal)) rewind
      obtain ⟨endEq, _⟩ := body_lift_ok run
      cases Result.ok_injective endEq
      exact trimFrame rewound (.inl released)
    | Keep =>
      obtain ⟨actual, cpRun, run⟩ := body_bind_lift_ok run
      obtain ⟨ne, cmpRun, run⟩ := body_bind_lift_ok run
      by_cases moved : ne = true
      · exact clearFrame ((body_dite_pos moved).symm.trans run)
      · replace run := (body_dite_neg moved).symm.trans run
        have same : actual = base := Classical.byContradiction fun diff => moved ((terms_checkpoint_ne cmpRun).2 diff)
        have checkedCp := same ▸ cpRun
        obtain ⟨endEq, _⟩ := body_lift_ok run
        cases Result.ok_injective endEq
        obtain ⟨eq, levels⟩ := terms_same_checkpoint_arenas ht childOK pre hcp checkedCp
        have fork := workerForkEq childOK ht eq levels post.mapKeep
        have levelCell := arenaCell_agree ht.levels.mem childOK.levels.mem levels
        refine ⟨childOK, childNames, pre, post.mapKeep, post.levelMapBase, post.hintIndex,
          ⟨checkedPhys.termsIn.mono ?_, checkedPhys.names⟩,
          workerCheckedPool hrep hjobMem ht childOK htEq pre hrows hkeys hsnap checkedOK key
            (.inl ⟨rfl, eq, levelCell⟩),
          fun _ => ⟨fork, checkedCp, verified⟩, (fun _ e => nomatch e), post.strings, fun _ _ e => nomatch e⟩
        exact Nat.le_of_eq (fork.1.2.2.1.trans htEq.1.2.2.1)


private theorem TermsForkEq.trans {a b c : term.Terms}
    (h : TermsForkEq a b) (h' : TermsForkEq b c) : TermsForkEq a c :=
  ⟨⟨fun i x hh => h'.1.1 i x (h.1.1 i x hh),
    fun i x hh => h.1.2.1 i x (h'.1.2.1 i x hh),
    h.1.2.2.1.trans h'.1.2.2.1, h.1.2.2.2.trans h'.1.2.2.2⟩,
    h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

private theorem termsIn_at_fork {t a : term.Terms} {st : nbe.Store}
    (h : StoreTermsIn st t.scope) (hfork : TermsForkEq t a) : StoreTermsIn st a.scope :=
  h.mono (Nat.le_of_eq hfork.1.2.2.1)

private theorem storePhys_at_source {t a : term.Terms} {st : nbe.Store}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : StorePhysOK st t.scope names) (hfork : TermsForkEq t a) : StorePhysOK st a.scope names :=
  ⟨termsIn_at_fork h.termsIn hfork, h.names⟩

private theorem storePhys_at_fork {t a : term.Terms} {st : nbe.Store}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : StorePhysOK st a.scope names) (hfork : TermsForkEq t a) : StorePhysOK st t.scope names :=
  ⟨h.termsIn.mono (Nat.le_of_eq hfork.1.2.2.1.symm), h.names⟩


private theorem TermsForkEq.refl (t : term.Terms) : TermsForkEq t t :=
  ⟨⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl⟩, TermArenasEq.refl _, rfl⟩

private theorem TermsForkEq.reverse_prefix {a b : term.Terms}
    (h : TermsForkEq a b) : TermsPrefix b a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.1.packed]
  · rw [h.2.1.extra]
  · rw [h.2.1.level_args]
  · rw [h.2.1.wide_masks]
  · rw [h.2.1.nats]
  · rw [h.2.1.strs]
  · rw [h.1.2.2.2]

private theorem index_slice {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = .ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  next y hy =>
    cases Result.ok_injective h
    exact hy

/-- Physical and coverage invariants for the worker position loop. -/
theorem check_positions_phys_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {t t' : term.Terms}
    {ev : env.Environment}
    {st st' : nbe.Store}
    {jobs : Slice parse.Job}
    {order : Slice Usize}
    {seg : Usize × Usize}
    {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : term.TermsCheckpoint}
    {budget budget' : parse.CheckingBudget}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s₀ k g)
    (hjobsSub : ∀ j ∈ jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK t)
    (hn : TermNamesIn t ev.names)
    (htEq : TermsForkEq t s₀.t)
    (hhint : HintIndexOK t.scope.hints t.scope ev.names)
    (hrows : EnvRows ev g.rows)
    (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev)
    (hsnap : EnvSnapshotOf ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names)
    (hpool : StorePoolEntryOK s₀ g.rows st)
    (hcp : term.Terms.checkpoint t = .ok base)
    (hjobs : ∀ j ∈ jobs.val, ContextNamesIn j.context ev.names ∧
      DeclNamesIn (arenaLen ev.names) j.decl)
    (hcov : CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val covered.val)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.check_positions t ev st jobs order seg covered base budget) q = .ok ((t', st', r), covered', budget')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val covered'.val ∧
    (r = .Ok () → TermsForkEq t' t ∧ term.Terms.checkpoint t' = .ok base) ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err ev.names) ∧
    HintIndexOK t'.scope.hints t'.scope ev.names ∧
    (TermStringsUtf8 t → ∀ idx err, r = .Err (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  obtain ⟨rest, hrun⟩ := of_bodyAt hrun
  rw [Leap.Host.Twin.Body.Kernel.parse.check_positions.eq_body] at hrun
  obtain ⟨⟨terms, stOut, result, covOut, budOut⟩, mid, hloop, hout⟩ := body_bind_ok hrun
  obtain ⟨hout, _⟩ := body_lift_ok hout
  change Result.ok ((terms, stOut, result), covOut, budOut) = _ at hout
  cases Result.ok_injective hout
  let spec := fun (_ : Unit)
    (args : Slice parse.Job × Slice Usize × term.Terms × env.Environment × nbe.Store ×
      alloc.vec.Vec (Usize × Usize) × term.TermsCheckpoint × parse.CheckingBudget × Usize × Usize)
    (cursor : Cursor pureSignature)
    (out : term.Terms × nbe.Store × core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) ×
      alloc.vec.Vec (Usize × Usize) × parse.CheckingBudget)
    (_ : Cursor pureSignature) =>
    let (js, ord, terms, env, store, cov, cp, _, _, _) := args
    js = jobs → ord = order → env = ev →
    TermsPhysOK terms → TermNamesIn terms ev.names → TermsForkEq terms t →
    HintIndexOK terms.scope.hints terms.scope ev.names →
    StorePhysOK store terms.scope ev.names → StorePoolEntryOK s₀ g.rows store →
    term.Terms.checkpoint terms = Result.ok cp →
    CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val cov.val →
    AllReplies (LegalReply pureSessionProgram.closures o) cursor →
    TermsPhysOK out.1 ∧ TermNamesIn out.1 ev.names ∧ TermsPrefix t out.1 ∧
    StorePhysOK out.2.1 s₀.t.scope ev.names ∧ StorePoolEntryOK s₀ g.rows out.2.1 ∧
    CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val out.2.2.2.1.val ∧
    (out.2.2.1 = core.result.Result.Ok () → TermsForkEq out.1 t ∧ term.Terms.checkpoint out.1 = Result.ok cp) ∧
    (∀ idx err, out.2.2.1 = core.result.Result.Err (idx, err) → ErrorPhysOK err ev.names) ∧
    HintIndexOK out.1.scope.hints out.1.scope ev.names ∧
    (TermStringsUtf8 t → ∀ idx err, out.2.2.1 = core.result.Result.Err (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)
  suffices known : spec () (jobs, order, t, ev, st, covered, base, budget, seg.2, seg.1)
      q (t', st', r, covered', budget') mid by
    obtain ⟨ht, hn, hpre, hstore, hpool, hcov, hfinal, herr, hints, strings⟩ :=
      known rfl rfl rfl ht hn (TermsForkEq.refl t) hhint hst hpool hcp hcov hq
    refine ⟨ht, hn, hpre, hstore, hpool, hcov, ?_, herr, hints, strings⟩
    intro hr
    exact hfinal hr
  rw [Leap.Host.Twin.Body.Kernel.parse.check_positions_loop.eq_body] at hloop
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hloop
  intro _ args calls ih start out tail run
  rcases args with ⟨js, ord, terms, env, store, cov, cp, available, stop, pos⟩
  dsimp only [spec]
  intro hj ho he termsOK namesOK fork hintOK storeOK storePool hcp hcovered hlegal
  subst js ord env
  dsimp only at run
  by_cases inside : pos < stop
  · replace run := (evalWith_dite_pos inside).symm.trans run
    obtain ⟨index, hindex, run⟩ := bind_lift_ok run
    obtain ⟨job, hjob, run⟩ := bind_lift_ok run
    obtain ⟨⟨⟨nextTerms, nextStore, result⟩, nextBudget⟩, afterCheck, hcheck, run⟩ := bind_body_ok run
    have mem : job ∈ jobs.val := List.mem_of_getElem? (index_slice hjob)
    obtain ⟨hctx, hdecl⟩ := hjobs job mem
    have post :=
      check_one_phys_frameP hrep (hjobsSub job mem) termsOK namesOK (fork.trans htEq) hintOK hrows hen hkeys hsnap
        storeOK storePool hctx hcp hdecl
        hlegal (bodyAt_of hcheck)
    cases result with
    | Ok u =>
      cases u
      obtain ⟨nextFork, nextCP, checked⟩ := post.checked rfl
      obtain ⟨nextCov, hc, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨u, hcur⟩ := body_prefix _ _ hcheck
      have hnextLegal : AllReplies (LegalReply pureSessionProgram.closures o) afterCheck :=
        allReplies_suffix (hcur ▸ hlegal)
      have hcov' : CoveredJobsCheckedP o s₀ g.rows ev jobs.val order.val nextCov.val := by
        intro range hr i hlo hhi
        rcases cover_spec hc range i hr hlo hhi with rfl | ⟨prior, hpr, hlo', hhi'⟩
        · exact ⟨index, job, index_slice hindex, index_slice hjob, checked⟩
        · exact hcovered prior hpr i hlo' hhi'
      have hfork := nextFork.trans fork
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run) rfl rfl rfl post.terms post.names hfork post.hintIndex
        (storePhys_at_fork post.store (hfork.trans htEq)) post.pool nextCP hcov' hnextLegal
    | Err err =>
      obtain ⟨hval, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective hval
      refine ⟨post.terms, post.names, fork.reverse_prefix.trans post.termsPrefix, post.store, post.pool,
        hcovered, by simp, ?_, post.hintIndex, ?_⟩
      · intro i e he
        cases core.result.Result.Err.inj he
        exact post.error err rfl
      · intro utf8 i e he
        cases core.result.Result.Err.inj he
        exact post.errorStrings (TermStringsUtf8.of_arenas ht termsOK fork.2.1 utf8) err rfl
  · replace run := (evalWith_dite_neg inside).symm.trans run
    obtain ⟨hval, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hval
    exact ⟨termsOK, namesOK, fork.reverse_prefix, storePhys_at_source storeOK (fork.trans htEq),
      storePool, hcovered, (fun _ => ⟨fork, hcp⟩), by simp, hintOK, by simp⟩
/-- Derive the model checks from the recorded legal job run. -/
theorem check_job_sound_of_checkedOKP {o : Option InputId} {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ev : env.Environment} {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hrep : FlushInput s k g) (hsafe : SafeRowsFor s k g) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hchk : JobCheckedOKP o s g.rows ev job) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  obtain ⟨t, t', st, st', q, ht, hteq, hpool, hq, hrun⟩ := hchk
  exact check_job_soundP hrep hsafe hinv hj hidx he ⟨ht, hteq⟩ hsnapE hpool hq hrun

/-! ### The workers -/

private abbrev WorkerLoopIn (R : Type) := Slice parse.Job × Slice Usize × R × term.Terms × env.Environment ×
  nbe.Store × term.TermsCheckpoint × parse.Progress × alloc.vec.Vec (Usize × Usize)

private abbrev WorkerLoopOut (R : Type) := term.Terms × nbe.Store ×
  core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) × R ×
  parse.Progress × alloc.vec.Vec (Usize × Usize)

private noncomputable def workerLoopBody {R : Type}
    (next : R → MBody pureSignature Unit (fun _ => WorkerLoopIn R) (fun _ => WorkerLoopOut R)
      (Option (Usize × Usize) × R)) (_ : Unit) (args : WorkerLoopIn R) :
    MBody pureSignature Unit (fun _ => WorkerLoopIn R) (fun _ => WorkerLoopOut R) (WorkerLoopOut R) :=
  let (jobs, order, ranges, terms, env, store, cp, progress, covered) := args
  (next ranges).bind fun result =>
    Option.casesOn result.1
      (MBody.lift (.ok (terms, store, .Ok (), result.2, progress, covered))) fun range =>
      (MBody.lift (Slice.index_usize order range.1)).bind fun index =>
        (MBody.ofBody (Leap.Host.Twin.Body.Kernel.parse.check_positions
          terms env store jobs order range covered cp progress.budget)).bind fun checked =>
          (MBody.lift (core.result.Result.is_err checked.1.2.2)).bind fun bad =>
            if _ : bad = true then
              MBody.lift (.ok (checked.1.1, checked.1.2.1, checked.1.2.2, result.2,
                { «at» := index, budget := checked.2.2 }, checked.2.1))
            else
              MBody.call () (jobs, order, result.2, checked.1.1, env, checked.1.2.1, cp,
                { «at» := index, budget := checked.2.2 }, checked.2.1)

private theorem workerLoop_frame {R : Type}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {state : parse.WorkerState R}
    {t' : term.Terms} {ranges' : R}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : FlushInput s₀ k g)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hhint : HintIndexOK state.terms.scope.hints state.terms.scope state.env.names)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (next : R → MBody pureSignature Unit (fun _ => WorkerLoopIn R) (fun _ => WorkerLoopOut R)
      (Option (Usize × Usize) × R))
    (hnext : ∀ (calls : Unit → WorkerLoopIn R → Core pureSignature (WorkerLoopOut R)) rs start out tail,
      (next rs).evalWith calls (next rs).entry start = .ok (out, tail) →
        ∃ first, start = first ++ tail)
    (hrun : let body := Body.mutual (workerLoopBody next) () (state.jobs, state.order,
      state.ranges, state.terms, state.env, state.store, state.base, prog, alloc.vec.Vec.new _)
      body.eval body.entry q = .ok ((t', st', r, ranges', prog', covered), rest)) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, r = .Err (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  let spec := fun (_ : Unit) (args : WorkerLoopIn R) (cursor : Cursor pureSignature)
    (out : WorkerLoopOut R) (_ : Cursor pureSignature) =>
    let (jobs, order, _, terms, env, store, cp, _, covered) := args
    jobs = state.jobs → order = state.order → env = state.env →
    TermsPhysOK terms → TermNamesIn terms state.env.names → TermsForkEq terms s₀.t →
    HintIndexOK terms.scope.hints terms.scope state.env.names →
    StorePhysOK store terms.scope state.env.names → StorePoolEntryOK s₀ g.rows store →
    term.Terms.checkpoint terms = Result.ok cp →
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val →
    AllReplies (LegalReply pureSessionProgram.closures o) cursor →
    StorePhysOK out.2.1 s₀.t.scope state.env.names ∧ StorePoolEntryOK s₀ g.rows out.2.1 ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val out.2.2.2.2.2.val ∧
    (∀ idx err, out.2.2.1 = core.result.Result.Err (idx, err) → ErrorPhysOK err state.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, out.2.2.1 = core.result.Result.Err (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)
  suffices known : spec () (state.jobs, state.order, state.ranges, state.terms, state.env,
      state.store, state.base, prog, alloc.vec.Vec.new _) q (t', st', r, ranges', prog', covered) rest by
    exact known rfl rfl rfl ht hn htEq hhint hst hpool hcp (by simp [CoveredJobsCheckedP, alloc.vec.Vec.new]) hq
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hrun
  intro _ args calls ih start out tail run
  rcases args with ⟨jobs, order, ranges, terms, env, store, cp, progress, cov⟩
  dsimp only [spec]
  intro hj ho he termsOK namesOK fork hintOK storeOK storePool hcp hcov legal
  subst jobs order env
  dsimp only [workerLoopBody] at run
  obtain ⟨⟨range, nextRanges⟩, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, hcur⟩ := hnext calls ranges start _ mid hstep
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid :=
    allReplies_suffix (hcur ▸ legal)
  cases range with
  | none =>
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq
    exact ⟨storePhys_at_source storeOK fork, storePool, hcov, by simp, by simp⟩
  | some range =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨⟨nextTerms, nextStore, result⟩, coverage, budget⟩, after, hcheck, run⟩ :=
      bind_body_ok run
    obtain ⟨hnext, hn, _, hs, hpool, hcov', hfinish, herr, nextHints, strings⟩ :=
      check_positions_phys_soundP hrep hjobsSub termsOK namesOK fork hintOK hrows hen hkeys hsnap
        storeOK storePool hcp
        hjobs hcov legalMid (bodyAt_of hcheck)
    obtain ⟨bad, hbad, run⟩ := bind_lift_ok run
    cases result with
    | Ok u =>
      cases u
      have hb : bad = false := (Result.ok_injective hbad).symm
      subst bad
      replace run := (evalWith_dite_neg Bool.false_ne_true).symm.trans run
      obtain ⟨_, hcur⟩ := body_prefix _ _ hcheck
      have legalAfter : AllReplies (LegalReply pureSessionProgram.closures o) after :=
        allReplies_suffix (hcur ▸ legalMid)
      obtain ⟨same, cp'⟩ := hfinish rfl
      have nextFork := same.trans fork
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run) rfl rfl rfl hnext hn nextFork nextHints
        (storePhys_at_fork hs nextFork) hpool cp' hcov' legalAfter
    | Err failure =>
      have hb : bad = true := (Result.ok_injective hbad).symm
      subst bad
      replace run := (evalWith_dite_pos rfl).symm.trans run
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective eq
      exact ⟨hs, hpool, hcov', herr,
        fun utf8 => strings (TermStringsUtf8.of_arenas hrep.phys.terms termsOK fork.2.1 utf8)⟩

/-- Physical and coverage invariants for the cursor worker closure supplied by `ReplyOK.catchOk`. -/
theorem worker_catch_cursor_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {state : parse.WorkerState parse.Cursor}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : FlushInput s₀ k g)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hhint : HintIndexOK state.terms.scope.hints state.terms.scope state.env.names)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : pureSessionProgram.closures.catchRun .workerCursor (state, prog, ()) q =
      .ok (((r, st', covered), prog'), [])) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, r = .Err (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  change (Leap.Host.Twin.Body.PureSource.workerRunCursor state prog).eval
    (Leap.Host.Twin.Body.PureSource.workerRunCursor state prog).entry q = _ at hrun
  rw [Leap.Host.Twin.Body.PureSource.workerRunCursor.eq_body,
    Leap.Host.Twin.Body.Kernel.parse.worker_run.i463125415.LeapRefinement.Host.Twin.Bodies.Sites.eq_body] at hrun
  obtain ⟨⟨⟨terms, st, result⟩, ranges, progress, cov⟩, _, hmain, hout⟩ := body_bind_ok hrun
  obtain ⟨hout, _⟩ := body_lift_ok hout
  change Result.ok ((result, st, cov), progress) = _ at hout
  cases Result.ok_injective hout
  rw [Leap.Host.Twin.Body.Kernel.parse.worker_loop.i2696441044.LeapRefinement.Host.Twin.Bodies.Sites.eq_body] at hmain
  obtain ⟨⟨final, s, r', rs, p, c⟩, _, hloop, hout⟩ := body_bind_ok hmain
  obtain ⟨hout, _⟩ := body_lift_ok hout
  change Result.ok ((final, s, r'), rs, p, c) = _ at hout
  cases Result.ok_injective hout
  rw [Leap.Host.Twin.Body.Kernel.parse.worker_loop_loop.i4026835481.LeapRefinement.Host.Twin.Bodies.Sites.eq_body] at hloop
  apply workerLoop_frame hrep hjobsSub ht hn htEq hhint hrows hen hkeys hsnap hst hpool hcp hjobs hq
    (next := (fun rs => MBody.lift (parse.Cursor.Insts.Leap_kernelParseRanges.next_range rs))) (hrun := hloop)
  intro calls rs start out tail hnext
  exact ⟨[], by simpa using (MBody.evalWith_lift_ok hnext).2.symm⟩

/-- Physical and coverage invariants for the shared worker closure supplied by `ReplyOK.catchOk`. -/
theorem worker_catch_shared_soundP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {state : parse.WorkerState parse.Shared}
    {prog prog' : parse.Progress}
    {r : core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrep : FlushInput s₀ k g)
    (hjobsSub : ∀ j ∈ state.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hhint : HintIndexOK state.terms.scope.hints state.terms.scope state.env.names)
    (hrows : EnvRows state.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.env.names))
    (hkeys : FlushNameKeysOK state.env)
    (hsnap : EnvSnapshotOf state.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.jobs.val, ContextNamesIn j.context state.env.names ∧
      DeclNamesIn (arenaLen state.env.names) j.decl)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : pureSessionProgram.closures.catchRun .workerShared (state, prog, ()) q =
      .ok (((r, st', covered), prog'), [])) :
    StorePhysOK st' s₀.t.scope state.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    CoveredJobsCheckedP o s₀ g.rows state.env state.jobs.val state.order.val covered.val ∧
    (∀ idx err, r = .Err (idx, err) → ErrorPhysOK err state.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, r = .Err (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  change (Leap.Host.Twin.Body.PureSource.workerRunShared state prog).eval
    (Leap.Host.Twin.Body.PureSource.workerRunShared state prog).entry q = _ at hrun
  rw [Leap.Host.Twin.Body.PureSource.workerRunShared.eq_body,
    Leap.Host.Twin.Body.Kernel.parse.worker_run.i2259731548.LeapRefinement.Host.Twin.Bodies.Sites.eq_body] at hrun
  obtain ⟨⟨⟨terms, st, result⟩, ranges, progress, cov⟩, _, hmain, hout⟩ := body_bind_ok hrun
  obtain ⟨hout, _⟩ := body_lift_ok hout
  change Result.ok ((result, st, cov), progress) = _ at hout
  cases Result.ok_injective hout
  rw [Leap.Host.Twin.Body.Kernel.parse.worker_loop.i1799553023.LeapRefinement.Host.Twin.Bodies.Sites.eq_body] at hmain
  obtain ⟨⟨final, s, r', rs, p, c⟩, _, hloop, hout⟩ := body_bind_ok hmain
  obtain ⟨hout, _⟩ := body_lift_ok hout
  change Result.ok ((final, s, r'), rs, p, c) = _ at hout
  cases Result.ok_injective hout
  rw [Leap.Host.Twin.Body.Kernel.parse.worker_loop_loop.i666036354.LeapRefinement.Host.Twin.Bodies.Sites.eq_body] at hloop
  apply workerLoop_frame hrep hjobsSub ht hn htEq hhint hrows hen hkeys hsnap hst hpool hcp hjobs hq
    (next := (fun rs => MBody.ofBody (Leap.Host.Twin.Body.Kernel.parse.Shared.Insts.Leap_kernelParseRanges.next_range rs))) (hrun := hloop)
  intro calls rs start out tail hnext
  exact body_prefix _ _ (MBody.evalWith_ofBody_ok hnext)

private theorem worker_panic_outcome {o : Option InputId} {s₀ : parse.Input}
    {rows : U32 → Option env.Decl} {batch : parse.Batch}
    {st : nbe.Store} {idx : Usize} {err : error_ast.Error error.Diagnostic}
    {large : Bool}
    (fresh : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (plain : errorStorage err = none) :
    WorkerOutcomeOKP o s₀ rows batch
      (.Err (idx, err), st, large, true, alloc.vec.Vec.new _) := by
  obtain ⟨_, _, empty, untagged⟩ := store_default_spec fresh
  refine ⟨storePhysOK_default fresh, .inl ⟨untagged, (fun _ _ _ mem => by simp [empty] at mem), ?_⟩,
    by simp [CoveredJobsCheckedP, alloc.vec.Vec.new], ?_, ?_⟩
  · intro W reader
    exact ⟨st.native, (store_default_inv fresh).1⟩
  · intro i e he
    cases he
    simp [ErrorPhysOK, plain]
  · intro _ _ e eq
    cases eq
    simp [plain]

/-- The work `dispatch_batch` hands out runs to a checked outcome on every legal run
(the generated `Work.run` enters `worker_entry`, whose caught run is the worker closure's, `worker_catch_*_soundP`). -/
theorem work_run_soundP {o : Option InputId} {s₀ : parse.Input} {k : Model.K} {g : RepGhost}
    {batch : parse.Batch} {work : parse.Work}
    (hrep : FlushInput s₀ k g) (hready : WorkReady s₀ g batch work) :
    WorkRunsOK o s₀ g.rows batch work := by
  intro σ σ' q outcome b _ legal run
  rcases hready with ⟨jobs, order, env, jobsSub, terms, names, fork, hints, rows, envNames, keys, snap,
    store, pool, checked⟩
  change (Twin.Body.Kernel.parse.Work.run work).eval
    (Twin.Body.Kernel.parse.Work.run work).entry q = _ at run
  rw [Twin.Body.Kernel.parse.Work.run.eq_body] at run
  generalize hs : work.share = share at run
  cases share <;> dsimp only at run
  all_goals
    obtain ⟨ev, hev, run⟩ := body_bind_lift_ok run
    obtain ⟨js, hjs, run⟩ := body_bind_lift_ok run
    obtain ⟨os, hos, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    have envRead : work.env = ev := Result.ok_injective hev
    have jobsRead : work.jobs = js := Result.ok_injective hjs
    have orderRead : work.order = os := Result.ok_injective hos
    subst ev js os
    first
    | rw [Twin.Body.Kernel.parse.worker_entry.i463611463.LeapRefinement.Host.Twin.Bodies.L037_0.eq_body] at run
    | rw [Twin.Body.Kernel.parse.worker_entry.i443521468.LeapRefinement.Host.Twin.Bodies.L037_0.eq_body] at run
  all_goals
    obtain ⟨base, cp, run⟩ := body_bind_lift_ok run
    obtain ⟨budget, _, run⟩ := body_bind_lift_ok run
    obtain ⟨reply, rest, read, tail⟩ := body_bind_ok run
    obtain ⟨ticket, rfl⟩ := body_read_ok read
    cases legal with
    | cons hreply hrest =>
      cases hreply with
      | catchOk caught caughtRun =>
        obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok tail
        cases Result.ok_injective hout
        rw [WorkerOutcomeOKP, ← jobs, ← order, ← env]
        have caughtLegal := Leap.Host.PureRun.SimpleReplies.allLegal caught
        first
        | have sound := worker_catch_cursor_soundP (hrun := caughtRun) (hrep := hrep) (hq := caughtLegal)
        | have sound := worker_catch_shared_soundP (hrun := caughtRun) (hrep := hrep) (hq := caughtLegal)
        have result := sound (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using jobsSub)
          terms names fork hints rows envNames keys snap store pool cp
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using checked)
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using result
      | catchErr =>
        obtain ⟨err, errSrc, tail⟩ := body_bind_lift_ok tail
        obtain ⟨st, _, defaultRun, tail⟩ := body_bind_ok tail
        obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok tail
        cases Result.ok_injective hout
        exact worker_panic_outcome (Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src (Leap.Host.PureRun.SimpleReplies.allLegal hrest) defaultRun)
          (error_str_fact s₀.t errSrc)

/-- Physical growth and field transport shared by the session and module wrappers. -/
structure FlushFrame (s out : parse.Input) (g : RepGhost) : Prop where
  growth : ArenasExtend s out
  physical : FlushPhysical out g.rows
  termsBacking : Layered.Stateful.TermsBackingKept s.t out.t
  envBacking : EnvBackingKept s.env out.env
  mapKeep : Layered.Session.MapKeep s.t out.t
  env : EnvAgrees out.env s.env
  decls : out.env.decls = s.env.decls
  nameMap : out.env.name_map = s.env.name_map
  nameIntern : out.env.name_intern = s.env.name_intern
  views : out.views = s.views
  journals : EnvJournaled out.env (g.marks.reverse.map (·.e0))
  transaction : out.transaction = s.transaction
  readers : out.names = s.names ∧ out.levels = s.levels ∧ out.exprs = s.exprs
  dependencyUndo : out.dependency_undo = s.dependency_undo
  dependencies : out.dependencies = s.dependencies
  root : out.root = s.root
  threads : out.threads = s.threads
  baseVerdicts : out.base_verdicts = s.base_verdicts
  recordingDeps : out.recording_deps = s.recording_deps
  written : out.env.written = s.env.written
  baseHolder : HolderOK out.t out.env out.base_verdicts.1 out.base_verdicts.2
  hintChains : Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK out.t.scope
  image : ∀ image, SingleBaseImage s image → SingleBaseImage out image
  extendsImage : ∀ img, SingleBaseImage s (some img) →
    ExtendingBaseOK s img → ExtendingBaseOK out img
  strings : TermStringsUtf8 s.t → TermStringsUtf8 out.t

structure ActiveBatch (s₀ : parse.Input) (k : Model.K) (g : RepGhost)
    (batch : parse.Batch) (s : parse.Input) (nTermLeases : Nat) : Prop where
  entry : FlushInput s₀ k g
  guarded : s.transaction_failed = true
  termsPhys : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  termsEq : TermsCellsEq s.t s₀.t
  nodeArenas : TermArenasEq s.t.scope s₀.t.scope
  levelMap : Layered.Session.MapKeep s₀.t s.t
  envRows : EnvRows s.env g.rows
  keys : NameKeysOK s.env
  namesEq : NamesCellsEq s.env s₀.env
  envAgrees : EnvAgrees s.env s₀.env
  envNames : EnvNamesIn g.rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t g.rows
  quotValid : QuotKindValid g.rows
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  termLeases : TermsLeasesEq s.t nTermLeases
  envLeased : EnvSnapshotLeased s.env batch.snapshot
  hintIndex : HintIndexOK s.t.scope.hints s.t.scope s.env.names
  packedHints : s.t.scope.hints.packed = s₀.t.scope.hints.packed
  baseLen : s.t.scope.base_len = s₀.t.scope.base_len
  arenaMappedness :
    s.t.scope.packed.base.flat.isNone = s₀.t.scope.packed.base.flat.isNone ∧
    s.t.scope.extra.base.flat.isNone = s₀.t.scope.extra.base.flat.isNone ∧
    s.t.scope.level_args.base.flat.isNone = s₀.t.scope.level_args.base.flat.isNone ∧
    s.t.scope.wide_masks.base.flat.isNone = s₀.t.scope.wide_masks.base.flat.isNone ∧
    s.t.scope.nats.base.flat.isNone = s₀.t.scope.nats.base.flat.isNone ∧
    s.t.scope.strs.base.flat.isNone = s₀.t.scope.strs.base.flat.isNone ∧
    s.t.scope.free_bounds.base.flat.isNone = s₀.t.scope.free_bounds.base.flat.isNone ∧
    s.t.u.levels.base.flat.isNone = s₀.t.u.levels.base.flat.isNone ∧
    s.env.names.base.flat.isNone = s₀.env.names.base.flat.isNone ∧
    s.env.name_keys.base.flat.isNone = s₀.env.name_keys.base.flat.isNone
  hintChains : Layered.Check.HintChainsOK s₀.t.scope → Layered.Check.HintChainsOK s.t.scope
  image : ∀ image, SingleBaseImage s₀ image → SingleBaseImage s image
  extendsImage : ∀ img, SingleBaseImage s₀ (some img) → ExtendingBaseOK s₀ img → ExtendingBaseOK s img
  freeTailEmpty : s.t.scope.free_tail.val = []
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s₀ g.rows st ∧ StorePhysOK st s₀.t.scope s₀.env.names
  baseHolder : HolderOK s₀.t s₀.env s.base_verdicts.1 s.base_verdicts.2
  baseSame : s.base_verdicts = s₀.base_verdicts
  jobsEmpty : s.jobs.val = []
  batchJobs : batch.jobs.val = s₀.jobs.val
  batchEnvRows : EnvRows batch.env g.rows
  batchEnvKeys : FlushNameKeysOK batch.env
  batchEnvSnap : EnvSnapshotOf batch.env s₀.env
  ownerMaps : s.env.decls = s₀.env.decls ∧ s.env.name_map = s₀.env.name_map
  untouched :
    s.count = s₀.count ∧ s.views = s₀.views ∧ s.transaction = s₀.transaction ∧
    s.names = s₀.names ∧ s.levels = s₀.levels ∧ s.exprs = s₀.exprs ∧
    s.context = s₀.context ∧ s.generations = s₀.generations ∧
    s.dependencies = s₀.dependencies ∧ s.dependency_undo = s₀.dependency_undo ∧
    s.level_param_ids = s₀.level_param_ids ∧ s.level_masks = s₀.level_masks ∧
    s.param_mask_table = s₀.param_mask_table ∧ s.param_mask_ids = s₀.param_mask_ids ∧
    s.expr_param_ok = s₀.expr_param_ok ∧
    s.string_package = s₀.string_package ∧ s.fingerprints = s₀.fingerprints ∧
    s.package_verdicts = s₀.package_verdicts ∧ s.clique = s₀.clique ∧
    s.root = s₀.root ∧ s.root_view = s₀.root_view ∧ s.threads = s₀.threads ∧
    s.recording_deps = s₀.recording_deps ∧
    s.env.written = s₀.env.written ∧ s.env.checking_cache = s₀.env.checking_cache ∧
    s.env.name_intern = s₀.env.name_intern ∧ s.env.compact_name_intern = none

/-- Taking the snapshot preserves the live owner's declaration and name maps. -/
theorem snapshotOwnerMaps {ev owner : env.Environment}
    {snapshot : alloc.sync.Arc env.Environment} {lease : env.SnapshotLease}
    (call : env.Environment.snapshot_for_checking ev = .ok ((snapshot, lease), owner)) :
    owner.decls = ev.decls ∧ owner.name_map = ev.name_map :=
  ⟨(Layered.Check.snapshot_for_checking_decls call).1,
    Layered.Check.snapshot_for_checking_nameMap call⟩

open Leap.Refinement.Fixpoint in
/-- Releasing the snapshot keeps the live owner's maps, which still equal the entry maps. -/
theorem ActiveBatch.releaseOwnerMaps {s₀ s out : parse.Input} {k : Model.K} {g : RepGhost}
    {batch : parse.Batch} (active : ActiveBatch s₀ k g batch s 0)
    (call : parse.Input.release_batch s batch = .ok out) :
    out.env.decls = s₀.env.decls ∧ out.env.name_map = s₀.env.name_map := by
  unfold parse.Input.release_batch at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨env, retire, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have maps := Layered.Check.retire_snapshot_framing retire
  exact ⟨maps.1.trans active.ownerMaps.1, maps.2.1.trans active.ownerMaps.2⟩

/-- Batch settlement returns while the outer guard is still active. -/
def BatchSettlementPost (s out : parse.Input) (k : Model.K) (g : RepGhost)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) : Prop :=
  FlushFrame s out g ∧ out.transaction_failed = true ∧
  (r = .Ok () → k.FlushOK ∧ ArenasExtend out s ∧ out.jobs.val = [] ∧
    FlushInput { out with transaction_failed := false } k.flushed g)

theorem covered_jobs_flushOK {o : Option InputId} {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ev : env.Environment} (jobs : RepJobs s k g)
    (covered : ∀ (j : Nat) job, s.jobs.val[j]? = some job → JobCheckedOKP o s g.rows ev job)
    (check : ∀ (j idx : Nat) job e, s.jobs.val[j]? = some job →
      (deferredIndices k.entries)[j]? = some idx → k.entries[idx]? = some e →
      JobCheckedOKP o s g.rows ev job → Model.Checks e.spelled (k.entries.take idx) e.decl e.rows) :
    k.FlushOK := by
  apply flushOK_of_deferred_checks
  intro j idx e hidx he
  have bound : j < s.jobs.val.length := by
    rw [jobs.model.lenEq]
    exact (List.getElem?_eq_some_iff.mp hidx).1
  let job := s.jobs.val[j]
  have atJob : s.jobs.val[j]? = some job := List.getElem?_eq_getElem bound
  exact check j idx job e atJob hidx he (covered j job atJob)

/-- Ordered flush returns either a ready input or a poisoned one. -/
structure FlushPost (s out : parse.Input) (k : Model.K) (g : RepGhost)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) : Prop where
  frame : FlushFrame s out g
  success : r = .Ok () → k.FlushOK ∧ ArenasExtend out s ∧ out.jobs.val = [] ∧
    FlushInput out k.flushed g
  refusal : ∀ err, r = .Err err → out.transaction_failed = true

/-- Interpret the query operands and its level parameters in the entry input. -/

def QueryDenotes (s : parse.Input) (ps : List Model.Name) (n : Usize)
    (q : parse.query.Query) (mq : Model.Query) : Prop :=
  match q, mq with
  | .Whnf e, .whnf qs tm m => qs = ps ∧ DenotesTerm s e tm ∧ m = n.val
  | .Infer e, .infer qs tm m => qs = ps ∧ DenotesTerm s e tm ∧ m = n.val
  | .DefEq a b, .defEq qs ta tb m => qs = ps ∧ DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
  | _, _ => False

def AnswerDenotes (out : parse.Input) (a : parse.query.Answer) (ma : Model.QueryAnswer) : Prop :=
  match a, ma with
  | .Term e, .term tm => DenotesTerm out e tm
  | .DefEq b, .flag b' => b = b'
  | _, _ => False

structure QueryLoopPost (s out : parse.Input) (k : Model.K) (g : RepGhost) (q : parse.query.Query)
    (n : Usize) (ps : List Model.Name)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) : Prop where
  state : FlushInput out k g
  growth : ArenasExtend s out
  recordUpdate : out = { s with t := out.t }
  backing : Layered.Stateful.TermsBackingKept s.t out.t
  mapKeep : Layered.Session.MapKeep s.t out.t
  hintChains : Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK out.t.scope
  image : ∀ image, SingleBaseImage s image → SingleBaseImage out image
  extendsImage : ∀ img, SingleBaseImage s (some img) →
    ExtendingBaseOK s img → ExtendingBaseOK out img
  strings : TermStringsUtf8 s.t → TermStringsUtf8 out.t
  bounds : ∀ e, r = .Ok (.Term e) → e.val < termLen out.t.scope
  answer : ∀ a, r = .Ok a → ∀ mq ma, QueryDenotes s ps n q mq → AnswerDenotes out a ma →
    Model.Answers k.entries mq ma


inductive QueryRefusal (s out : parse.Input) (k : Model.K) (g : RepGhost) : Prop
  | beforeFlush (same : out = s)
  | inFlush (frame : FlushFrame s out g) (poisoned : out.transaction_failed = true)
  | afterFlush (frame : FlushFrame s out g) (checks : k.FlushOK)
      (state : FlushInput out k.flushed g)

/-- A query either gives a model answer or preserves the representation for its refusal phase. -/
structure QueryPost (s out : parse.Input) (k : Model.K) (g : RepGhost) (params : alloc.vec.Vec U32)
    (q : parse.query.Query) (n : Usize)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) : Prop where
  growth : ArenasExtend s out
  answer : ∀ a, r = .Ok a → FlushFrame s out g ∧ k.FlushOK ∧ FlushInput out k.flushed g ∧
    ∃ (ps : List Model.Name) (mq : Model.Query) (ma : Model.QueryAnswer),
      List.Forall₂ (DenotesName out) params.val ps ∧ ps.Nodup ∧
      QueryDenotes out ps n q mq ∧ AnswerDenotes out a ma ∧ Model.Answers k.flushed.entries mq ma
  refusal : ∀ err, r = .Err err → QueryRefusal s out k g


theorem QueryLoopPost.toFlushFrame {s out : parse.Input} {k : Model.K} {g : RepGhost}
    {q : parse.query.Query} {n : Usize} {ps : List Model.Name}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (h : QueryLoopPost s out k g q n ps r) : FlushFrame s out g := by
  have eno : out.env = s.env := by rw [h.recordUpdate]
  refine {
    growth := h.growth
    physical := h.state.phys
    termsBacking := h.backing
    envBacking := by rw [eno]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mapKeep := h.mapKeep
    env := by rw [eno]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    decls := by rw [eno]
    nameMap := by rw [eno]
    nameIntern := by rw [eno]
    views := by rw [h.recordUpdate]
    journals := h.state.journaled
    transaction := by rw [h.recordUpdate]
    readers := ⟨by rw [h.recordUpdate],
      by rw [h.recordUpdate],
      by rw [h.recordUpdate]⟩
    dependencyUndo := by rw [h.recordUpdate]
    dependencies := by rw [h.recordUpdate]
    root := by rw [h.recordUpdate]
    threads := by rw [h.recordUpdate]
    baseVerdicts := by rw [h.recordUpdate]
    recordingDeps := by rw [h.recordUpdate]
    written := by rw [eno]
    baseHolder := h.state.caches.baseHolder
    hintChains := h.hintChains
    image := h.image
    extendsImage := h.extendsImage
    strings := h.strings }

open Leap.Host in

theorem FlushFrame.savedPackedHints {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g)
    (prior : ∀ m ∈ g.marks, s.t.scope.hints.packed = m.inpC.t.scope.hints.packed) :
    ∀ m ∈ g.marks, out.t.scope.hints.packed = m.inpC.t.scope.hints.packed :=
  fun m hm => (packedHintsKept h.termsBacking).trans (prior m hm)

theorem FlushFrame.savedBaseImage {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g)
    (prior : ∀ m ∈ g.marks, ∀ img, SingleBaseImage m.inpC img → SingleBaseImage s img) :
    ∀ m ∈ g.marks, ∀ img, SingleBaseImage m.inpC img → SingleBaseImage out img :=
  fun m hm img same => h.image img (prior m hm img same)

private theorem envBackingTrans {a b c : env.Environment}
    (h : EnvBackingKept a b) (h' : EnvBackingKept b c) : EnvBackingKept a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12⟩

theorem FlushFrame.trans {s mid out : parse.Input} {g : RepGhost}
    (first : FlushFrame s mid g) (last : FlushFrame mid out g) : FlushFrame s out g :=
  { last with
    growth := Layered.Sim.ArenasExtend.trans first.growth last.growth
    termsBacking := Layered.Stateful.TermsBackingKept.trans first.termsBacking last.termsBacking
    envBacking := envBackingTrans first.envBacking last.envBacking
    mapKeep := Layered.Session.MapKeep.trans first.mapKeep last.mapKeep
    env := last.env.trans first.env
    decls := last.decls.trans first.decls
    nameMap := last.nameMap.trans first.nameMap
    nameIntern := last.nameIntern.trans first.nameIntern
    views := last.views.trans first.views
    transaction := last.transaction.trans first.transaction
    readers := ⟨last.readers.1.trans first.readers.1, last.readers.2.1.trans first.readers.2.1,
      last.readers.2.2.trans first.readers.2.2⟩
    dependencyUndo := last.dependencyUndo.trans first.dependencyUndo
    dependencies := last.dependencies.trans first.dependencies
    root := last.root.trans first.root
    threads := last.threads.trans first.threads
    baseVerdicts := last.baseVerdicts.trans first.baseVerdicts
    recordingDeps := last.recordingDeps.trans first.recordingDeps
    written := last.written.trans first.written
    hintChains := fun prior => last.hintChains (first.hintChains prior)
    image := fun img prior => last.image img (first.image img prior)
    extendsImage := fun img prior ext => last.extendsImage img
      (first.image (some img) prior) (first.extendsImage img prior ext)
    strings := fun prior => last.strings (first.strings prior) }

theorem refusal_after_query_loop {s mid out : parse.Input} {k : Model.K} {g : RepGhost}
    {q : parse.query.Query} {n : Usize} {ps : List Model.Name} {err : error_ast.Error error.Diagnostic}
    (flush : FlushPost s mid k g (.Ok ())) (loop : QueryLoopPost mid out k.flushed g q n ps (.Err err)) :
    QueryRefusal s out k g :=
  .afterFlush (flush.frame.trans loop.toFlushFrame) (flush.success rfl).1 loop.state

/-! ### Dispatch, settlement and recheck -/

private theorem simpleReplies_catchCoarse_frame
    {o : Option InputId} {σ σ' : ReplyState}
    {q : Cursor pureSignature} {hs : List (WorkHandle × parse.Work)}
    (hsites : ∀ r ∈ q, catchCoarseSite r.site = true)
    (hq : SimpleReplies pureSessionProgram.closures o σ q σ') :
    σ' = σ ∧ SimpleReplies pureSessionProgram.closures o { σ with handles := hs } q { σ with handles := hs } := by
  induction q generalizing σ with
  | nil =>
    cases hq
    exact ⟨rfl, .nil⟩
  | cons r rs ih =>
    cases hq with
    | cons hrep hrest =>
      have hr := hsites r List.mem_cons_self
      have ht := fun x hx => hsites x (List.mem_cons_of_mem _ hx)
      cases hrep with
      | vecCapacity h =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.vecCapacity h) hrest'⟩
      | mapCapacity h =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.mapCapacity h) hrest'⟩
      | storeSize =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .storeSize hrest'⟩
      | claimRange =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .claimRange hrest'⟩
      | claimQueueNew =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .claimQueueNew hrest'⟩
      | bufNew =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .bufNew hrest'⟩
      | mappedAligned =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .mappedAligned hrest'⟩
      | arcGetMut h1 h2 =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.arcGetMut h1 h2) hrest'⟩
      | pagesNew h =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.pagesNew h) hrest'⟩
      | pagesGet hsub hdec =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.pagesGet hsub hdec) hrest'⟩
      | pagesTrim h =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.pagesTrim h) hrest'⟩
      | pagesShare h =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.pagesShare h) hrest'⟩
      | pagesRenewed h =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons (.pagesRenewed h) hrest'⟩
      | pagesBytes =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .pagesBytes hrest'⟩
      | pagesIsShared =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .pagesIsShared hrest'⟩
      | limitsDeclaring =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .limitsDeclaring hrest'⟩
      | cancelNever =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .cancelNever hrest'⟩
      | cancelPoll =>
        obtain ⟨rfl, hrest'⟩ := ih ht hrest
        exact ⟨rfl, .cons .cancelPoll hrest'⟩
      | _ =>
        simp only [catchCoarseSite] at hr
        contradiction

private theorem catchRun_sites {k : CatchKind} {a : k.Arg} {q : Cursor pureSignature}
    {res : k.OkVal} {out' : parse.Progress}
    (hrun : pureSessionProgram.closures.catchRun k a q = .ok ((res, out'), [])) :
    ∀ r ∈ q, catchCoarseSite r.site = true := by
  cases k <;> rcases a with ⟨state, progress, extra⟩
  · change (Leap.Host.Twin.Body.PureSource.workerRunCursor state progress).eval
      (Leap.Host.Twin.Body.PureSource.workerRunCursor state progress).entry q = _ at hrun
    obtain ⟨pre, hq, hsites⟩ := (twinCatchCursor_sites state progress).eval_consumed hrun
    rw [hq, List.append_nil]
    exact hsites
  · change (Leap.Host.Twin.Body.PureSource.workerRunShared state progress).eval
      (Leap.Host.Twin.Body.PureSource.workerRunShared state progress).entry q = _ at hrun
    obtain ⟨pre, hq, hsites⟩ := (twinCatchShared_sites state progress).eval_consumed hrun
    rw [hq, List.append_nil]
    exact hsites
  · change (Leap.Host.Twin.Body.Kernel.parse.recheck_run state progress).eval
      (Leap.Host.Twin.Body.Kernel.parse.recheck_run state progress).entry q = _ at hrun
    obtain ⟨pre, hq, hsites⟩ := (twinCatchRecheck_sites state progress).eval_consumed hrun
    rw [hq, List.append_nil]
    exact hsites

/-- A run of a generated catch closure (the two workers' and `recheck_run`'s) records and consumes no
handle: those closures reach no dispatch or wait. A settlement step uses it across a `catchOk` reply. -/
theorem catchRun_handles {o : Option InputId} {k : CatchKind} {a : k.Arg} {q : Cursor pureSignature}
    {σ σ' : ReplyState} {res : k.OkVal} {out' : parse.Progress}
    (hq : SimpleReplies pureSessionProgram.closures o σ q σ')
    (hrun : pureSessionProgram.closures.catchRun k a q = .ok ((res, out'), [])) :
    σ'.handles = σ.handles :=
  congrArg ReplyState.handles
    (simpleReplies_catchCoarse_frame (hs := σ.handles) (catchRun_sites hrun) hq).1

/-- Physical invariants for the cold recheck closure on a legal cursor. -/
theorem recheck_run_phys_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {state : parse.RecheckState}
    {prog prog' : parse.Progress}
    {oerr : Option (Usize × error_ast.Error error.Diagnostic)}
    {st' : nbe.Store}
    (hrep : FlushInput s₀ k g)
    (hjobsSub : ∀ j ∈ state.batch.jobs.val, j ∈ s₀.jobs.val)
    (ht : TermsPhysOK state.terms)
    (hn : TermNamesIn state.terms state.batch.env.names)
    (htEq : TermsForkEq state.terms s₀.t)
    (hhint : HintIndexOK state.terms.scope.hints state.terms.scope state.batch.env.names)
    (hrows : EnvRows state.batch.env g.rows)
    (hen : EnvNamesIn g.rows (arenaLen state.batch.env.names))
    (hkeys : FlushNameKeysOK state.batch.env)
    (hsnap : EnvSnapshotOf state.batch.env s₀.env)
    (hst : StorePhysOK state.store state.terms.scope state.batch.env.names)
    (hpool : StorePoolEntryOK s₀ g.rows state.store)
    (hcp : term.Terms.checkpoint state.terms = .ok state.base)
    (hjobs : ∀ j ∈ state.batch.jobs.val, ContextNamesIn j.context state.batch.env.names ∧
      DeclNamesIn (arenaLen state.batch.env.names) j.decl)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.recheck_run state prog) q = .ok ((oerr, st'), prog')) :
    StorePhysOK st' s₀.t.scope state.batch.env.names ∧
    StorePoolEntryOK s₀ g.rows st' ∧
    (∀ idx err, oerr = some (idx, err) → ErrorPhysOK err state.batch.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, oerr = some (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  obtain ⟨rest, hrun⟩ := of_bodyAt hrun
  rw [Leap.Host.Twin.Body.Kernel.parse.recheck_run.eq_body] at hrun
  obtain ⟨⟨found, store, progress⟩, mid, hloop, hout⟩ := body_bind_ok hrun
  obtain ⟨hout, _⟩ := body_lift_ok hout
  change Result.ok ((found, store), progress) = _ at hout
  cases Result.ok_injective hout
  let spec := fun (_ : Unit)
    (args : parse.RecheckState × term.Terms × nbe.Store × parse.Batch × Usize ×
      term.TermsCheckpoint × parse.Progress × Usize) (cursor : Cursor pureSignature)
    (out : Option (Usize × error_ast.Error error.Diagnostic) × nbe.Store × parse.Progress)
    (_ : Cursor pureSignature) =>
    args.2.2.2.1 = state.batch →
    TermsPhysOK args.2.1 → TermNamesIn args.2.1 state.batch.env.names →
    TermsForkEq args.2.1 s₀.t →
    HintIndexOK args.2.1.scope.hints args.2.1.scope state.batch.env.names →
    StorePhysOK args.2.2.1 args.2.1.scope state.batch.env.names →
    StorePoolEntryOK s₀ g.rows args.2.2.1 →
    term.Terms.checkpoint args.2.1 = .ok args.2.2.2.2.2.1 →
    AllReplies (LegalReply pureSessionProgram.closures o) cursor →
    StorePhysOK out.2.1 s₀.t.scope state.batch.env.names ∧ StorePoolEntryOK s₀ g.rows out.2.1 ∧
    (∀ idx err, out.1 = some (idx, err) → ErrorPhysOK err state.batch.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, out.1 = some (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)
  suffices h : spec () (state, state.terms, state.store, state.batch, state.before, state.base, prog, 0#usize)
      q (oerr, st', prog') mid by
    exact h rfl ht hn htEq hhint hst hpool hcp hq
  rw [Leap.Host.Twin.Body.Kernel.parse.recheck_run_loop.eq_body] at hloop
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hloop
  intro _ args calls ih start out tail run
  rcases args with ⟨reader, t, st, batch, before, cp, p, idx⟩
  intro hbatch tOK tNames tEq hintOK stOK stPool tcp hlegal
  change batch = state.batch at hbatch
  subst batch
  dsimp only at run
  by_cases inside : idx < before
  · replace run := (evalWith_dite_pos inside).symm.trans run
    obtain ⟨already, _, run⟩ := bind_lift_ok run
    obtain ⟨step, cursor, hstep, run⟩ := MBody.evalWith_bind_ok run
    cases already with
    | true =>
      replace hstep := (evalWith_dite_pos rfl).symm.trans hstep
      obtain ⟨hvalue, hcur⟩ := MBody.evalWith_lift_ok hstep
      cases Result.ok_injective hvalue
      subst cursor
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run) rfl tOK tNames tEq hintOK stOK stPool tcp hlegal
    | false =>
      replace hstep := (evalWith_dite_neg Bool.false_ne_true).symm.trans hstep
      obtain ⟨jobsVec, hjobsVec, hstep⟩ := bind_lift_ok hstep
      obtain ⟨job, hjob, hstep⟩ := bind_lift_ok hstep
      obtain ⟨ev, hev, hstep⟩ := bind_lift_ok hstep
      have hjv : jobsVec = state.batch.jobs := (Result.ok_injective hjobsVec).symm
      have hev' : ev = state.batch.env := (Result.ok_injective hev).symm
      subst jobsVec ev
      obtain ⟨⟨⟨terms', store', result⟩, budget'⟩, afterCheck, hcheck, hstep⟩ := bind_body_ok hstep
      obtain ⟨_, hcur⟩ := body_prefix _ _ hcheck
      have hnextLegal : AllReplies (LegalReply pureSessionProgram.closures o) afterCheck :=
        allReplies_suffix (hcur ▸ hlegal)
      have jobIn : job ∈ state.batch.jobs.val := by
        change Slice.index_usize (alloc.sync.Arc.deref state.batch.jobs).slice idx = .ok job at hjob
        exact List.mem_of_getElem? (index_slice hjob)
      obtain ⟨hctx, hdecl⟩ := hjobs job jobIn
      have post :=
        check_one_phys_frameP hrep (hjobsSub job jobIn) tOK tNames tEq hintOK hrows hen hkeys hsnap
          stOK stPool hctx tcp hdecl
          hlegal (bodyAt_of hcheck)
      cases result with
      | Ok u =>
        cases u
        obtain ⟨nextEq, nextCP, _⟩ := post.checked rfl
        obtain ⟨hvalue, hcur⟩ := MBody.evalWith_lift_ok hstep
        cases Result.ok_injective hvalue
        subst cursor
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        have hnext := nextEq.trans tEq
        exact ih () _ _ _ _ (MBody.evalWith_call_ok run) rfl post.terms post.names hnext post.hintIndex
          (storePhys_at_fork post.store hnext) post.pool nextCP hnextLegal
      | Err e =>
        obtain ⟨hvalue, _⟩ := MBody.evalWith_lift_ok hstep
        cases Result.ok_injective hvalue
        obtain ⟨hvalue, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective hvalue
        refine ⟨post.store, post.pool, ?_, ?_⟩
        · intro j err herr
          cases Option.some.inj herr
          exact post.error e rfl
        · intro utf8 j err herr
          cases Option.some.inj herr
          exact post.errorStrings (TermStringsUtf8.of_arenas hrep.phys.terms tOK tEq.2.1 utf8) e rfl
  · replace run := (evalWith_dite_neg inside).symm.trans run
    obtain ⟨hv, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hv
    exact ⟨storePhys_at_source stOK tEq, stPool, by simp, by simp⟩
private theorem pooled_store_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s s' : parse.Input} {st : nbe.Store}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.parse.Input.pooled_store s
      b.eval b.entry q = .ok ((st, s'), rest)) :
    parse.Input.pooled_store s = .ok (st, s') := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.Input.pooled_store.eq_body] at run
  obtain ⟨⟨old, stores⟩, pop, run⟩ := body_bind_lift_ok run
  unfold parse.Input.pooled_store
  rw [pop, bind_ok]
  cases old with
  | none =>
    obtain ⟨copy, clone, run⟩ := body_bind_lift_ok run
    obtain ⟨st', _, storeRun, tailRun⟩ := body_bind_ok run
    rw [Twin.Body.Kernel.nbe.Store.with_verdicts.eq_body] at storeRun
    obtain ⟨_, _, defaultRun, storeTail⟩ := body_bind_ok storeRun
    have defaultSrc := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src legal defaultRun
    obtain ⟨storeOut, _⟩ := Leap.Host.PureRun.body_lift_ok storeTail
    obtain ⟨out, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
    have created : nbe.Store.with_verdicts s.base_verdicts.1 copy = .ok st' := by
      unfold nbe.Store.with_verdicts
      rw [defaultSrc, bind_ok]
      exact storeOut
    change Std.bind (std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
      core.clone.CloneU32 core.clone.CloneBool rustc_hash.FxBuildHasher.Insts.CoreCloneClone
      core.clone.CloneGlobal s.base_verdicts.2) (fun hm =>
        Std.bind (nbe.Store.with_verdicts s.base_verdicts.1 hm) fun store =>
          Result.ok (store, { s with stores := stores })) = _
    rw [clone, bind_ok, created, bind_ok]
    exact out
  | some st' =>
    exact (Leap.Host.PureRun.body_lift_ok run).1

private theorem deadContext_names_in {ev : env.Environment} {ctx : synthetic.Context}
    (dead : ctx.live = false) (known : KnownResolutions ev ctx ctx.known)
    (bounded : ∀ {text n}, SpellingText text → synthetic.resolve ev ctx text = .ok (some n) →
      n.val < arenaLen ev.names) :
    ContextNamesIn ctx ev.names := by
  have knownBound : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text →
      (knownOptions ctx.known)[i]? = some o →
      ∀ (n : U32), o = some n → n.val < arenaLen ev.names := by
    intro i text o ht ho n hn
    subst o
    exact bounded (known_spelling (List.mem_of_getElem? ht)) (known i text (some n) ht ho)
  refine ⟨?_, ?_⟩
  · intro o ho n hn
    subst o
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    have iSlots : i < 25 := by
      simpa only [ctx.names.property, show (25#usize).val = 25 from rfl] using
        (List.getElem?_eq_some_iff.mp hi).1
    have iSpellings : i < synthetic.SPELLINGS.val.length := by
      simpa [synthetic.SPELLINGS.property] using iSlots
    let text := synthetic.SPELLINGS.val[i]
    apply bounded (text := text) ⟨i, List.getElem?_eq_getElem iSpellings⟩
    have small : i < 2 ^ UScalarTy.Usize.numBits :=
      iSlots.trans (25#usize).hBounds
    let j : Usize := UScalar.ofNatCore i small
    have pos : synthetic.position text = .ok (some j) := by
      unfold synthetic.position core.slice.Slice.binary_search
      simp only [lift, bind_ok, Array.to_slice, Slice.from_val, synthetic.SPELLINGS.property]
      have search := spelling_search_indexed ⟨i, iSlots⟩
      dsimp only [Fin.val, Shared0A.Insts.CoreCmpOrd] at search
      simp only [show (25#usize).val = 25 from rfl, text, search, bind_ok]
      have fits : i < 2 ^ System.Platform.numBits := small
      simp [fits, core.result.Result.ok]
      exact UScalar.eq_of_val_eq rfl
    unfold synthetic.resolve
    rw [pos, bind_ok, dead]
    simp [core.option.Option.and_then,
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
      Array.index_usize, j, hi]
  · unfold KnownNamesIn
    exact ⟨knownBound 0 _ _ rfl rfl, knownBound 1 _ _ rfl rfl, knownBound 2 _ _ rfl rfl,
      knownBound 3 _ _ rfl rfl, knownBound 4 _ _ rfl rfl, knownBound 5 _ _ rfl rfl,
      knownBound 6 _ _ rfl rfl, knownBound 7 _ _ rfl rfl, knownBound 8 _ _ rfl rfl,
      knownBound 9 _ _ rfl rfl, knownBound 10 _ _ rfl rfl, knownBound 11 _ _ rfl rfl,
      knownBound 12 _ _ rfl rfl, knownBound 13 _ _ rfl rfl⟩

private theorem queued_context_names_in {s : parse.Input} {k : Model.K} {g : RepGhost}
    {job : parse.Job} (jobs : RepJobs s k g) (mem : job ∈ s.jobs.val) :
    ContextNamesIn job.context s.env.names := by
  have valid := jobs.jobs job mem
  obtain ⟨j, inQueue⟩ := List.getElem?_of_mem mem
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp inQueue
  have entry := jobs.model.entries j bound
  dsimp only at entry
  rw [atIndex] at entry
  obtain ⟨_, _, _, _, _, _, resolved, _⟩ := entry
  apply deadContext_names_in valid.dead.1 valid.known
  intro text n spelling h
  obtain ⟨_, _, atName, _⟩ := resolved text spelling n h
  exact valid.env.namesWF.some_lt atName

private theorem forkTerms_cells {t child owner : term.Terms} {lease : term.TermsLease}
    (ht : TermsPhysOK t) (hc : TermsPhysOK child)
    (same : TermArenasEq child.scope t.scope) (levels : arenaVals child.u.levels = arenaVals t.u.levels)
    (fork : term.Terms.fork_leased t = .ok ((child, lease), owner)) :
    TermsForkEq child t := by
  have fromChild := same.extends hc.store.terms.store ht.store.terms.store
  have toChild := same.symm.extends ht.store.terms.store hc.store.terms.store
  have childLength : termLen child.scope = termLen t.scope := by
    change arenaLen child.scope.packed = arenaLen t.scope.packed
    rw [← arenaVals_length hc.store.terms.store.packed, ← arenaVals_length ht.store.terms.store.packed, same.packed]
  exact ⟨⟨fromChild.cells, toChild.cells, childLength, levels⟩, same,
    congrArg (fun base : alloc.sync.Arc (storage.Map level_ast.Univ U32) => base.flat)
      (terms_fork_leased_child_map_base fork)⟩


private theorem retireArena_fields {α : Type} {a a' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (h : verified_arena.Arena.retire a lease = .ok a') :
    a' = { a with leases := a.leases.wrapping_sub 1#usize } := by
  unfold verified_arena.Arena.retire at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  change Result.ok (a.leases.wrapping_sub 1#usize) = .ok n at hn
  cases Result.ok_injective hn
  exact (Result.ok_injective h).symm

private theorem retireInterner_fields {K V : Type} {h : core.hash.Hash K} {e : core.cmp.Eq K}
    {s : storage.StableHash K} {c : core.clone.Clone K} {m m' : verified_interner.Interner K V}
    {lease : verified_interner.InternerLease}
    (run : verified_interner.Interner.retire h e s c m lease = .ok m') :
    m' = { m with leases := m.leases.wrapping_sub 1#usize } := by
  unfold verified_interner.Interner.retire at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨n, hn, run⟩ := bind_eq_ok run
  change Result.ok (m.leases.wrapping_sub 1#usize) = .ok n at hn
  cases Result.ok_injective hn
  exact (Result.ok_injective run).symm

private theorem wrapping_retire_after_fork (u : Usize) (room : u < core.num.Usize.MAX) :
    (u.wrapping_add 1#usize).wrapping_sub 1#usize = u := by
  have bound : u.val < Usize.max := room
  have added := Leap.Refinement.Models.usize_wrapping_succ_val u bound (Nat.le_refl _)
  apply UScalar.eq_of_val_eq
  rw [Leap.Refinement.Models.usize_wrapping_pred_val _ (by rw [added]; omega), added]
  omega

private theorem arena_retire_after_fork {α : Type} {a child owner out : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (fork : verified_arena.Arena.fork_leased a = .ok ((child, lease), owner))
    (retire : verified_arena.Arena.retire owner lease = .ok out) :
    out = a := by
  unfold verified_arena.Arena.fork_leased at fork
  iterate 3 obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  obtain ⟨_, room, fork⟩ := bind_eq_ok fork
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at fork
  have owned := (Prod.mk.inj (Result.ok_injective fork)).2
  subst owner
  rw [retireArena_fields retire, wrapping_retire_after_fork a.leases (by simpa using massert_ok room)]

private theorem interner_retire_after_fork {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {clone : core.clone.Clone K}
    {a child owner out : verified_interner.Interner K V} {lease : verified_interner.InternerLease}
    (fork : verified_interner.Interner.fork_leased hash eq stable clone a = .ok ((child, lease), owner))
    (retire : verified_interner.Interner.retire hash eq stable clone owner lease = .ok out) :
    out = a := by
  unfold verified_interner.Interner.fork_leased at fork
  iterate 3 obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  obtain ⟨_, room, fork⟩ := bind_eq_ok fork
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at fork
  obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  have owned := (Prod.mk.inj (Result.ok_injective fork)).2
  subst owner
  rw [retireInterner_fields retire, wrapping_retire_after_fork a.leases (by simpa using massert_ok room)]

private theorem hints_retire_after_fork {a child owner out : scope_backend.TermHints}
    {lease : scope_backend.HintsLease}
    (fork : scope_backend.TermHints.fork_leased a = .ok ((child, lease), owner))
    (retire : scope_backend.TermHints.retire owner lease = .ok out) :
    out = a := by
  unfold scope_backend.TermHints.fork_leased at fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hHeads, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hPrev, fork⟩ := bind_eq_ok fork
  obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  cases Result.ok_injective fork
  unfold scope_backend.TermHints.retire at retire
  obtain ⟨_, hrHeads, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hrPrev, retire⟩ := bind_eq_ok retire
  cases Result.ok_injective retire
  rw [interner_retire_after_fork hHeads hrHeads, interner_retire_after_fork hPrev hrPrev]

private theorem scope_retire_after_fork {a child owner out : scope_backend.Storage}
    {lease : scope_backend.StorageLease}
    (fork : scope_backend.Storage.fork_leased a = .ok ((child, lease), owner))
    (retire : scope_backend.Storage.retire owner lease = .ok out) :
    out = a := by
  unfold scope_backend.Storage.fork_leased at fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hPacked, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hExtra, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hArgs, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hWide, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hNats, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hStrings, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hBounds, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hHints, fork⟩ := bind_eq_ok fork
  iterate 5 obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  cases Result.ok_injective fork
  unfold scope_backend.Storage.retire at retire
  obtain ⟨_, hRPacked, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRExtra, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRArgs, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRWide, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRNats, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRStrings, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRBounds, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hRHints, retire⟩ := bind_eq_ok retire
  cases Result.ok_injective retire
  rw [arena_retire_after_fork hPacked hRPacked, arena_retire_after_fork hExtra hRExtra,
    arena_retire_after_fork hArgs hRArgs, arena_retire_after_fork hWide hRWide,
    arena_retire_after_fork hNats hRNats, arena_retire_after_fork hStrings hRStrings,
    arena_retire_after_fork hBounds hRBounds, hints_retire_after_fork hHints hRHints]

private theorem universes_retire_after_fork {a child owner out : term.Universes}
    {levels : verified_arena.ArenaLease} {map : verified_interner.InternerLease}
    (fork : term.Universes.fork_leased a = .ok ((child, levels, map), owner))
    (retire : term.Universes.retire owner levels map = .ok out) :
    out = a := by
  unfold term.Universes.fork_leased at fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hLevels, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hMap, fork⟩ := bind_eq_ok fork
  cases Result.ok_injective fork
  unfold term.Universes.retire at retire
  obtain ⟨_, hrLevels, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hrMap, retire⟩ := bind_eq_ok retire
  cases Result.ok_injective retire
  rw [arena_retire_after_fork hLevels hrLevels, interner_retire_after_fork hMap hrMap]

private theorem terms_retire_after_fork {t child owner out : term.Terms}
    {lease : term.TermsLease}
    (fork : term.Terms.fork_leased t = .ok ((child, lease), owner))
    (retire : term.Terms.retire owner lease = .ok out) :
    out = t := by
  unfold term.Terms.fork_leased at fork
  obtain ⟨⟨⟨_, _⟩, _⟩, hScope, fork⟩ := bind_eq_ok fork
  obtain ⟨⟨⟨_, _, _⟩, _⟩, hUniverses, fork⟩ := bind_eq_ok fork
  obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  cases Result.ok_injective fork
  unfold term.Terms.retire at retire
  obtain ⟨_, hrScope, retire⟩ := bind_eq_ok retire
  obtain ⟨_, hrUniverses, retire⟩ := bind_eq_ok retire
  cases Result.ok_injective retire
  rw [scope_retire_after_fork hScope hrScope, universes_retire_after_fork hUniverses hrUniverses]

private theorem ActiveBatch.withPool
    {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {batch : parse.Batch} {n : Nat}
    {stores : alloc.vec.Vec nbe.Store} {large : Bool}
    (active : ActiveBatch s₀ k g batch s n)
    (pool : ∀ st ∈ stores.val, StorePoolEntryOK s₀ g.rows st ∧ StorePhysOK st s₀.t.scope s₀.env.names) :
    ActiveBatch s₀ k g batch { s with stores := stores, large_checking_release := large } n := by
  refine { active with pool := pool, extendsImage := ?_ }
  intro img same prior
  obtain ⟨witness⟩ := active.extendsImage img same prior
  exact ⟨{ witness with all := witness.all }⟩

start_proof recheck_phys_frame_proof
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {batch : parse.Batch}
    {seen : Slice Bool}
    {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hact : ActiveBatch s₀ k g batch s 0)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.recheck s batch seen before) used rest (oerr, s')) :
    ActiveBatch s₀ k g batch s' 0 ∧
    (∀ err, oerr = some err → SettlementErrorOK s₀.t batch.env.names err) := by
  rw [Twin.Body.Kernel.parse.Input.recheck.eq_body] at hrun
  obtain ⟨⟨⟨child, lease⟩, owner⟩, fork, run⟩ := hrun.lift_bind
  obtain ⟨base, checkpoint, run⟩ := run.lift_bind
  obtain ⟨⟨store, mid⟩, qpool, qcatch, rfl, poolRun, run⟩ := run.bind
  obtain ⟨_, poolReplies, catchReplies⟩ := SimpleReplies.split hq
  have source := pooled_store_src (Leap.Host.PureRun.SimpleReplies.allLegal poolReplies) poolRun.truncate
  have act := hact
  have core := act.entry.phys
  obtain ⟨⟨_, rfl, remaining⟩, poolPhys, storePool⟩ :=
    pooled_store_ok (s := { s with t := owner })
      act.pool act.baseHolder source
  obtain ⟨_, _, run⟩ := run.lift_bind
  obtain ⟨reply, read, tail⟩ := run.bind_lift
  obtain ⟨ticket, cursor⟩ := body_read_ok read.truncate
  subst qcatch
  clear * - catchReplies fork checkpoint store act core poolPhys storePool remaining tail hact

resume_proof recheck_phys_frame_proof := by
  cases catchReplies
  case' cons hreply hrest =>
    cases hreply
    case catchErr =>
      obtain ⟨err, plain, tail⟩ := bind_eq_ok tail
      obtain ⟨terms, retire, tail⟩ := bind_eq_ok tail
      have restored := terms_retire_after_fork fork retire
      subst terms
      cases Result.ok_injective tail
      refine ⟨act.withPool remaining, ?_⟩
      intro e he
      cases Option.some.inj he
      have storage : errorStorage err = none := error_str_fact s₀.t plain
      exact SettlementErrorOK.without_storage storage
    case' catchOk _ _ _ _ result caughtRun caught =>
      obtain ⟨childPhys, childNames, sameNodes, sameLevels, _, _, _, _, _, _⟩ :=
        terms_fork_leased_phys_frame act.termsPhys act.termNames act.freeTailEmpty fork
      have childFork := (forkTerms_cells act.termsPhys childPhys sameNodes sameLevels fork).trans
        ⟨act.termsEq, act.nodeArenas, act.levelMap⟩
      have envLen : arenaLen batch.env.names = arenaLen s₀.env.names := by
        rw [← arenaVals_length act.batchEnvKeys.tables.1, ← arenaVals_length core.keys.tables.1,
          act.batchEnvSnap.2.2.1]
      have curLen : arenaLen s.env.names = arenaLen s₀.env.names := by
        rw [← arenaVals_length act.keys.tables.1, ← arenaVals_length core.keys.tables.1, act.namesEq.1]
      have childBatchNames : TermNamesIn child batch.env.names :=
        ⟨fun i u hu => by rw [envLen, ← curLen]; exact childNames.levels i u hu,
          fun i n hn => by rw [envLen, ← curLen]; exact childNames.nodes i n hn⟩
      have envBatchNames : EnvNamesIn g.rows (arenaLen batch.env.names) := by
        rw [envLen, ← curLen]
        exact act.envNames
      have physInBatch : StorePhysOK store child.scope batch.env.names := by
        apply storePhys_at_fork (h := ?_) childFork
        apply storePhysOK_mono core.terms.store.terms.store core.terms.store.terms.store
          core.keys.tables.1 act.batchEnvKeys.tables.1 poolPhys (Layered.Check.TermsPrefix.refl _)
        exact ⟨by rw [act.batchEnvSnap.2.2.1], by rw [act.batchEnvSnap.2.2.2]⟩
      have jobsSub : ∀ j ∈ batch.jobs.val, j ∈ s₀.jobs.val := by rw [act.batchJobs]; exact fun _ h => h
      have jobChecks : ∀ j ∈ batch.jobs.val, ContextNamesIn j.context batch.env.names ∧
          DeclNamesIn (arenaLen batch.env.names) j.decl := by
        intro j hj
        have member := jobsSub j hj
        have job := act.entry.jobs.jobs j member
        have ctx := queued_context_names_in act.entry.jobs member
        rcases ctx with ⟨slots, known⟩
        refine ⟨⟨fun o ho n hn => by rw [envLen]; exact slots o ho n hn, ?_⟩,
          envBatchNames _ _ job.row⟩
        · unfold KnownNamesIn at known ⊢
          rwa [envLen]
      have childHints := forkHintIndexOK act.hintIndex fork
        (forkTerms_cells act.termsPhys childPhys sameNodes sameLevels fork) (envLen.trans curLen.symm)
      clear * - result act core fork tail jobsSub childPhys childBatchNames childFork childHints
        envBatchNames physInBatch storePool checkpoint jobChecks caught caughtRun remaining

resume_proof recheck_phys_frame_proof := by
  have replay := recheck_run_phys_frameP (hrep := act.entry)
    (hjobsSub := jobsSub) (ht := childPhys)
    childBatchNames childFork childHints act.batchEnvRows envBatchNames act.batchEnvKeys act.batchEnvSnap
    physInBatch storePool checkpoint jobChecks (Leap.Host.PureRun.SimpleReplies.allLegal caught)
    (bodyAt_of caughtRun)
  obtain ⟨physical, pooled, diagnostics, strings⟩ := replay
  clear * - physical pooled diagnostics strings result fork tail act core remaining

finish_proof recheck_phys_frame_proof := by
  obtain ⟨stores, push, tail⟩ := bind_eq_ok tail
  obtain ⟨err, map, tail⟩ := bind_eq_ok tail
  obtain ⟨terms, retire, tail⟩ := bind_eq_ok tail
  have restored := terms_retire_after_fork fork retire
  subst terms
  cases Result.ok_injective tail
  have poolOK : ∀ st ∈ stores.val, StorePoolEntryOK s₀ g.rows st ∧
      StorePhysOK st s₀.t.scope s₀.env.names := by
    intro st mem
    rw [Layered.Check.vec_push_val push, List.mem_append] at mem
    rcases mem with mem | mem
    · exact remaining st mem
    · have eq := List.mem_singleton.mp mem
      subst st
      refine ⟨pooled, storePhysOK_mono core.terms.store.terms.store core.terms.store.terms.store
        act.batchEnvKeys.tables.1 core.keys.tables.1 physical (Layered.Check.TermsPrefix.refl _) ?_⟩
      exact ⟨by rw [act.batchEnvSnap.2.2.1], by rw [act.batchEnvSnap.2.2.2]⟩
  refine ⟨act.withPool poolOK, ?_⟩
  · intro e he
    cases found : result.1 with
    | none =>
      rw [found] at map
      change Result.ok none = .ok oerr at map
      have impossible := (Result.ok_injective map).trans he
      cases impossible
    | some pair =>
      rcases pair with ⟨idx, diag⟩
      rw [found] at map
      unfold Aeneas.Std.core.option.Option.map at map
      change Std.bind (Result.ok diag) (fun d => Result.ok (some d)) = .ok oerr at map
      rw [bind_ok] at map
      have eq := Option.some.inj ((Result.ok_injective map).trans he)
      subst e
      exact ⟨diagnostics idx diag found, fun utf8 => strings utf8 idx diag found⟩

private theorem internerEntriesLoop0_tail
    {K V : Type} (hash : core.hash.Hash K) (eq : core.cmp.Eq K) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (K × V)) (i : verified_interner.Interner K V)
      (acc out : alloc.vec.Vec (K × V)),
      verified_interner.Interner.entries_loop0 hash eq iter i acc = .ok out →
      ∀ j : verified_interner.Interner K V, j.tail = i.tail →
        verified_interner.Interner.entries_loop0 hash eq iter j acc = .ok out := by
  intro iter i acc out run
  let Post (f : alloc.vec.into_iter.IntoIter (K × V) →
      alloc.vec.Vec (K × V) → Result (alloc.vec.Vec (K × V))) :=
    ∀ step collected result, f step collected = .ok result →
      ∀ j : verified_interner.Interner K V, j.tail = i.tail →
        verified_interner.Interner.entries_loop0 hash eq step j collected = .ok result
  have replay : Post (fun step collected => verified_interner.Interner.entries_loop0 hash eq step i collected) := by
    refine verified_interner.Interner.entries_loop0.fixpoint_induct (motive := Post) _ _ _ ?_ ?_
    · unfold Post
      admissible_ok_imp
    · intro _ ih step collected result run j tail
      obtain ⟨⟨item, next⟩, iterRun, run⟩ := bind_eq_ok run
      rw [verified_interner.Interner.entries_loop0.eq_def, iterRun, bind_ok]
      cases item with
      | none => exact run
      | some entry =>
        rcases entry with ⟨key, value⟩
        obtain ⟨present, read, run⟩ := bind_eq_ok run
        obtain ⟨entries, pushed, run⟩ := bind_eq_ok run
        change Std.bind (std.collections.hash.map.HashMap.contains_key eq hash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.Borrow.Blanket K) hash eq j.tail key) _ = _
        rw [tail, read, bind_ok, pushed, bind_ok]
        exact ih _ _ _ run j tail
  exact replay iter acc out run

private theorem hintEntries_before_retire {i : verified_interner.Interner U32 U32}
    {leases : Usize} {v : alloc.vec.Vec (U32 × U32)}
    (run : verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord { i with leases := leases } = .ok v) :
    verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord i = .ok v := by
  unfold verified_interner.Interner.entries at run ⊢
  simp only [lift, bind_ok] at run ⊢
  obtain ⟨_, values, run⟩ := bind_eq_ok run
  obtain ⟨_, iter, run⟩ := bind_eq_ok run
  obtain ⟨_, accum, run⟩ := bind_eq_ok run
  have same := internerEntriesLoop0_tail _ _ _ _ _ _ accum i rfl
  rw [values, bind_ok, iter, bind_ok, same, bind_ok]
  exact run

private theorem ActiveBatch.retire_store
    {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {n : Nat} {batch : parse.Batch}
    {t' : term.Terms} {lease : term.TermsLease} {stores : alloc.vec.Vec nbe.Store}
    {large : Bool}
    (h : ActiveBatch s₀ k g batch s (n + 1))
    (hretire : term.Terms.retire s.t lease = .ok t')
    (hpool : ∀ st ∈ stores.val, StorePoolEntryOK s₀ g.rows st ∧ StorePhysOK st s₀.t.scope s₀.env.names) :
    ActiveBatch s₀ k g batch
      { s with t := t', stores := stores, large_checking_release := s.large_checking_release || large } n := by
  obtain ⟨ht, hn, hscope, _, _⟩ := terms_retire_phys_frame h.termsPhys h.termNames hretire
  unfold term.Terms.retire at hretire
  obtain ⟨scope', hscope', hretire⟩ := bind_eq_ok hretire
  obtain ⟨u', hu', hretire⟩ := bind_eq_ok hretire
  cases Result.ok_injective hretire
  unfold scope_backend.Storage.retire at hscope'
  obtain ⟨packed, hp, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨extra, he, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨args, ha, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨wide, hw, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨nats, hnat, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨strs, hstr, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨free, hf, hscope'⟩ := bind_eq_ok hscope'
  obtain ⟨hints, hh, hscope'⟩ := bind_eq_ok hscope'
  cases Result.ok_injective hscope'
  unfold scope_backend.TermHints.retire at hh
  obtain ⟨heads, hheads, hprev⟩ := bind_eq_ok hh
  obtain ⟨previous, hprevious, hh'⟩ := bind_eq_ok hprev
  cases Result.ok_injective hh'
  unfold term.Universes.retire at hu'
  obtain ⟨levels, hl, hu'⟩ := bind_eq_ok hu'
  obtain ⟨map, hm, hu'⟩ := bind_eq_ok hu'
  cases Result.ok_injective hu'
  have := retireArena_fields hp
  have := retireArena_fields he
  have := retireArena_fields ha
  have := retireArena_fields hw
  have := retireArena_fields hnat
  have := retireArena_fields hstr
  have := retireArena_fields hf
  have := retireInterner_fields hheads
  have := retireInterner_fields hprevious
  have := retireArena_fields hl
  have := retireInterner_fields hm
  subst packed extra args wide nats strs free heads previous levels map
  have decrement (u : Usize) (hu : u.val = n + 1) :
      (u.wrapping_sub 1#usize).val = n := by
    have le : (1#usize).val ≤ u.val := by
      change 1 ≤ u.val
      rw [hu]
      omega
    have eq := Leap.Refinement.Models.uscalar_wrapping_sub_val u (1#usize) le
    rw [hu] at eq
    exact eq
  have leases := h.termLeases
  obtain ⟨np, ne, na, nw, nn, ns, nf, nh, nprev, nl, nm⟩ := leases
  exact { h with
    termsPhys := ht
    termNames := hn
    nodeArenas := hscope.trans h.nodeArenas
    termsEq := h.termsEq
    envHandles := h.envHandles
    termLeases := ⟨decrement _ np, decrement _ ne, decrement _ na, decrement _ nw,
      decrement _ nn, decrement _ ns, decrement _ nf, decrement _ nh, decrement _ nprev,
      decrement _ nl, decrement _ nm⟩
    freeTailEmpty := h.freeTailEmpty
    pool := hpool
    untouched := h.untouched
    hintChains := fun prior => by
      have old := h.hintChains prior
      refine ⟨old.headsIn, old.prevDown, old.prevKeysIn, old.prevInj, old.headNotPrev,
        old.headsInj, ?_⟩
      intro entries run
      exact old.headsListed entries (hintEntries_before_retire run)
    extendsImage := fun img same prior => by
      obtain ⟨witness⟩ := h.extendsImage img same prior
      exact ⟨{ witness with all := witness.all }⟩ }

private theorem settle_worker_outcomeP {o : Option InputId} {s₀ : parse.Input} {rows : U32 → Option env.Decl}
    {batch : parse.Batch}
    {received : Option ((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize))}
    {failure : Option (Usize × error_ast.Error error.Diagnostic)}
    {mstore : Option nbe.Store} {largeRel lost : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (hrec : ∀ outcome, received = some outcome → WorkerOutcomeOKP o s₀ rows batch outcome)
    (hcall : parse.settle_worker_outcome received =
      .ok (failure, mstore, largeRel, lost, covered)) :
    (∀ st, mstore = some st → StorePhysOK st s₀.t.scope batch.env.names ∧
      StorePoolEntryOK s₀ rows st) ∧
    CoveredJobsCheckedP o s₀ rows batch.env batch.jobs.val batch.order.val covered.val ∧
    (∀ idx err, failure = some (idx, err) → ErrorPhysOK err batch.env.names) ∧
    (TermStringsUtf8 s₀.t → ∀ idx err, failure = some (idx, err) →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms) := by
  unfold parse.settle_worker_outcome at hcall
  cases received with
  | none =>
    obtain ⟨err, herr, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    have plain : errorStorage err = none := error_str_fact s₀.t herr
    refine ⟨by simp, by simp [CoveredJobsCheckedP, alloc.vec.Vec.new], ?_, ?_⟩
    · intro idx e hf
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
      simp [ErrorPhysOK, plain]
    · intro _ idx e hf
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
      simp [plain]
  | some outcome =>
    have hok := hrec outcome rfl
    rcases outcome with ⟨r, st, large, panicked, cov⟩
    rcases hok with ⟨hphys, hpool, hcov, herr, strings⟩
    cases r with
    | Ok value =>
      change Std.bind (Result.ok (none : Option (Usize × error_ast.Error error.Diagnostic)))
        (fun o => Result.ok (o, some st, large, panicked, cov)) = _ at hcall
      simp only [bind_ok] at hcall
      cases Result.ok_injective hcall
      exact ⟨fun _ h => Option.some.inj h ▸ ⟨hphys, hpool⟩, hcov, by simp, by simp⟩
    | Err failure =>
      change Std.bind (Result.ok (some failure))
        (fun o => Result.ok (o, some st, large, panicked, cov)) = _ at hcall
      simp only [bind_ok] at hcall
      cases Result.ok_injective hcall
      refine ⟨fun _ h => Option.some.inj h ▸ ⟨hphys, hpool⟩, hcov, ?_, ?_⟩
      · intro idx err hf
        exact herr idx err (congrArg core.result.Result.Err (Option.some.inj hf))
      · intro utf8 idx err hf
        exact strings utf8 idx err (congrArg core.result.Result.Err (Option.some.inj hf))


private theorem waitOutcomeP {owner : Option InputId} {before after : ReplyState}
    {handle : WorkHandle} {ret : PureSite.Reply .handleWait} {ticket : Nat}
    {received : Option WorkOutcome} {s₀ : parse.Input} {rows : U32 → Option env.Decl} {batch : parse.Batch}
    (hreply : ReplyOK pureSessionProgram.closures owner before
      ⟨.handleWait, handle, ret, ticket⟩ after)
    (hreg : ∀ work, (handle, work) ∈ before.handles → WorkRunsOK owner s₀ rows batch work)
    (hreceived : core.result.Result.ok ret = .ok received) :
    (∀ out, received = some out → WorkerOutcomeOKP owner s₀ rows batch out) ∧
    ∀ p ∈ after.handles, p ∈ before.handles := by
  cases hreply with
  | waitLost perm =>
    have hnone : none = received := Result.ok_injective hreceived
    subst received
    exact ⟨by simp, fun p hp => perm.symm.subset (List.mem_cons_of_mem _ hp)⟩
  | waitOk perm hq hrun =>
    cases Result.ok_injective hreceived
    refine ⟨?_, fun p hp => perm.symm.subset (List.mem_cons_of_mem _ hp)⟩
    intro out hout
    cases hout
    exact hreg _ (perm.symm.subset List.mem_cons_self) _ _ _ _ _ rfl hq hrun

private def settledPool (s : parse.Input) : Option nbe.Store → Result (alloc.vec.Vec nbe.Store)
  | none => Result.ok s.stores
  | some st => s.stores.push st

private theorem pool_settle_push {s₀ s : parse.Input} {batch : parse.Batch} {k : Model.K}
    {g : RepGhost} {leases : Nat} {mstore : Option nbe.Store}
    {stores : alloc.vec.Vec nbe.Store}
    (hact : ActiveBatch s₀ k g batch s leases)
    (hmstore : ∀ st, mstore = some st → StorePhysOK st s₀.t.scope batch.env.names ∧
      StorePoolEntryOK s₀ g.rows st)
    (hrun : settledPool s mstore = Result.ok stores) :
    ∀ st ∈ stores.val, StorePoolEntryOK s₀ g.rows st ∧ StorePhysOK st s₀.t.scope s₀.env.names := by
  cases mstore with
  | none =>
    cases Result.ok_injective hrun
    exact hact.pool
  | some st =>
    have hval := Layered.Check.vec_push_val hrun
    intro v hmem
    rw [hval, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hact.pool v hmem
    · obtain rfl := List.mem_singleton.mp hmem
      obtain ⟨hphys, hpool⟩ := hmstore v rfl
      have h₀ := hact.entry.phys
      exact ⟨hpool, storePhysOK_mono h₀.terms.store.terms.store h₀.terms.store.terms.store
        hact.batchEnvKeys.tables.1 h₀.keys.tables.1 hphys (Layered.Check.TermsPrefix.refl _)
        ⟨by rw [hact.batchEnvSnap.2.2.1], by rw [hact.batchEnvSnap.2.2.2]⟩⟩

private theorem keep_earliest_ok {old new : Option (Usize × error_ast.Error error.Diagnostic)}
    {ix : Usize} {err : error_ast.Error error.Diagnostic}
    {valid : error_ast.Error error.Diagnostic → Prop}
    (hOld : ∀ i e, old = some (i, e) → valid e)
    (hNew : valid err)
    (hrun : parse.keep_earliest old (ix, err) = .ok new) :
    ∀ i e, new = some (i, e) → valid e := by
  unfold parse.keep_earliest at hrun
  cases old with
  | none =>
    simp only [core.option.Option.as_ref, core.option.Option.is_none_or, uncurry_apply_pair,
      bind_ok, ↓reduceIte] at hrun
    cases Result.ok_injective hrun
    intro i e he
    cases Option.some.inj he
    exact hNew
  | some old =>
    rcases old with ⟨atOld, oldErr⟩
    simp only [core.option.Option.as_ref, core.option.Option.is_none_or, uncurry_apply_pair,
      parse.keep_earliest.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairUsizeErrorDiagnosticBool.call_once,
      bind_ok] at hrun
    by_cases earlier : ix < atOld
    · simp only [earlier, decide_true, ↓reduceIte] at hrun
      cases Result.ok_injective hrun
      intro i e he
      cases Option.some.inj he
      exact hNew
    · simp only [earlier, decide_false, Bool.false_eq_true, ↓reduceIte] at hrun
      cases Result.ok_injective hrun
      exact hOld

private theorem coverage_or_prior {o : Option InputId} {s₀ : parse.Input} {rows : U32 → Option env.Decl}
    {batch : parse.Batch} {seen seen' : Slice Bool} {seg : Slice (Usize × Usize)} {count : Option Usize}
    (hseen : ∀ (i : Nat) job, seen.val[i]? = some true → batch.jobs.val[i]? = some job →
      JobCheckedOKP o s₀ rows batch.env job)
    (hcov : CoveredJobsCheckedP o s₀ rows batch.env batch.jobs.val batch.order.val seg.val)
    (hcall : parse.covered_indices (alloc.vec.Vec.deref (alloc.sync.Arc.deref batch.order)) seg seen =
      .ok (count, seen')) :
    seen'.val.length = seen.val.length ∧
      ∀ (i : Nat) job, seen'.val[i]? = some true → batch.jobs.val[i]? = some job →
        JobCheckedOKP o s₀ rows batch.env job := by
  obtain ⟨hlen, hmarks⟩ := covered_indices_sound hcall
  refine ⟨hlen, ?_⟩
  intro i job hs hj
  rcases hmarks i hs with hold | ⟨range, hmem, pos, ix, hlo, hhi, horig, heq⟩
  · exact hseen i job hold hj
  · obtain ⟨j, target, hj', hjob, checked⟩ := hcov range hmem pos hlo hhi
    have horig' : batch.order.val[pos]? = some ix := by
      rwa [Layered.Check.vec_deref_val] at horig
    have same : j = ix := Option.some.inj (hj'.symm.trans horig')
    subst j
    rw [heq, hj] at hjob
    cases Option.some.inj hjob
    exact checked

private abbrev FailureSlot := Option (Usize × error_ast.Error error.Diagnostic)

private def FailureSlotOK (entry : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str)) (x : FailureSlot) : Prop :=
  ∀ idx err, x = some (idx, err) → SettlementErrorOK entry names err

private theorem settleErrors_phys {entry : term.Terms} {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {failure earliest panic earliest' panic' : FailureSlot} {lost : Bool}
    (hf : FailureSlotOK entry names failure) (he : FailureSlotOK entry names earliest)
    (hp : FailureSlotOK entry names panic)
    (hrun : (match failure with
      | none => Result.ok (earliest, panic)
      | some found => do
        let (old, back) ←
          if lost then Result.ok (panic, fun slot => (earliest, slot))
          else Result.ok (earliest, fun slot => (slot, panic))
        let new ← parse.keep_earliest old found
        Result.ok (back new)) = .ok (earliest', panic')) :
    FailureSlotOK entry names earliest' ∧ FailureSlotOK entry names panic' := by
  cases failure with
  | none =>
    cases Result.ok_injective hrun
    exact ⟨he, hp⟩
  | some error =>
    rcases error with ⟨idx, err⟩
    cases lost
    · change Std.bind (Result.ok (earliest, fun slot : FailureSlot => (slot, panic))) _ = _ at hrun
      rw [bind_ok] at hrun
      obtain ⟨new, hnew, hout⟩ := bind_eq_ok hrun
      cases Result.ok_injective hout
      exact ⟨keep_earliest_ok he (hf idx err rfl) hnew, hp⟩
    · change Std.bind (Result.ok (panic, fun slot : FailureSlot => (earliest, slot))) _ = _ at hrun
      rw [bind_ok] at hrun
      obtain ⟨new, hnew, hout⟩ := bind_eq_ok hrun
      cases Result.ok_injective hout
      exact ⟨he, keep_earliest_ok hp (hf idx err rfl) hnew⟩

/-- A recheck consumes connected replies, including the closure run supplied by `ReplyOK.catchOk`. -/
theorem recheck_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {batch : parse.Batch}
    {seen : Slice Bool}
    {before : Usize}
    {oerr : Option (error_ast.Error error.Diagnostic)}
    (hact : ActiveBatch s₀ k g batch s 0)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.recheck s batch seen before) used rest (oerr, s')) :
    ActiveBatch s₀ k g batch s' 0 ∧
    (∀ err, oerr = some err → SettlementErrorOK s₀.t batch.env.names err) :=
  recheck_phys_frame_proof hact hq hrun

/-- Joining abandoned work preserves the frame using the outcomes of its recorded handles. -/
theorem join_abandoned_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {batch : parse.Batch}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (hact : ActiveBatch s₀ k g batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned s dispatched) used rest s') :
    ActiveBatch s₀ k g batch s' 0 := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned.eq_body] at hrun
  obtain ⟨iter, hiter, hrun⟩ := BodyRun.lift_bind hrun
  have heq : iter = dispatched := (Result.ok_injective hiter).symm
  subst iter
  let spec := fun (_ : Unit) (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input)
      (cursor : Cursor pureSignature) (out : parse.Input) (tail : Cursor pureSignature) =>
    ∃ consumed, cursor = consumed ++ tail ∧
      ∀ σ σ', SimpleReplies pureSessionProgram.closures o σ consumed σ' →
        ActiveBatch s₀ k g batch args.2 args.1.val.length →
        (∀ d ∈ args.1.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work) →
        ActiveBatch s₀ k g batch out 0
  suffices known : spec () (dispatched, s) (used ++ rest) s' rest by
    obtain ⟨consumed, hcur, post⟩ := known
    have hu := List.append_cancel_right hcur
    subst consumed
    exact post σ σ' hq hact hreg
  erw [Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned_loop.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hrun
  intro _ args calls ih start out tail run
  rcases args with ⟨it, inp⟩
  dsimp only at run
  obtain ⟨⟨item, it'⟩, hnext, run⟩ := bind_lift_ok run
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hnil
    cases Result.ok_injective hnext
    obtain ⟨heq, hcur⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective heq
    refine ⟨[], by simpa using hcur.symm, ?_⟩
    intro σ σ' _ hact _
    simpa [hnil] using hact
  · rename_i d ds hcons
    cases Result.ok_injective hnext
    obtain ⟨ret, mid, hread, run⟩ := bind_body_ok run
    obtain ⟨ticket, hcur⟩ := body_read_ok hread
    obtain ⟨received, hrecv, run⟩ := bind_lift_ok run
    obtain ⟨t, hretire, run⟩ := bind_lift_ok run
    obtain ⟨⟨failure, mstore, large, lost, segments⟩, houtcome, run⟩ := bind_lift_ok run
    have hnextLen : ds.length + 1 = it.val.length := by simp [hcons]
    cases mstore with
    | none =>
      obtain ⟨usedNext, hnextCur, next⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run)
      simp only [alloc.vec.Vec.from_val] at next
      refine ⟨⟨.handleWait, d.handle, ret, ticket⟩ :: usedNext,
        by rw [hcur, hnextCur]; rfl, ?_⟩
      intro σ σ' hq hact hreg
      cases hq with
      | cons hreply htail =>
        have hd : d ∈ it.val := hcons ▸ List.mem_cons_self
        obtain ⟨_, hsub⟩ := waitOutcomeP hreply (hreg d hd) hrecv
        have hact' := ActiveBatch.retire_store (large := large)
          (hnextLen.symm ▸ hact) hretire hact.pool
        apply next _ _ htail hact'
        intro worker hw work hwork
        exact hreg worker (hcons ▸ List.mem_cons_of_mem _ hw) work (hsub _ hwork)
    | some store =>
      obtain ⟨pool, hpool, run⟩ := bind_lift_ok run
      obtain ⟨usedNext, hnextCur, next⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run)
      simp only [alloc.vec.Vec.from_val] at next
      refine ⟨⟨.handleWait, d.handle, ret, ticket⟩ :: usedNext,
        by rw [hcur, hnextCur]; rfl, ?_⟩
      intro σ σ' hq hact hreg
      cases hq with
      | cons hreply htail =>
        have hd : d ∈ it.val := hcons ▸ List.mem_cons_self
        obtain ⟨hrecd, hsub⟩ := waitOutcomeP hreply (hreg d hd) hrecv
        obtain ⟨hstore, _, _⟩ := settle_worker_outcomeP hrecd houtcome
        have hpool' := pool_settle_push (mstore := some store) hact hstore hpool
        have hact' := ActiveBatch.retire_store (large := large)
          (hnextLen.symm ▸ hact) hretire hpool'
        apply next _ _ htail hact'
        intro worker hw work hwork
        exact hreg worker (hcons ▸ List.mem_cons_of_mem _ hw) work (hsub _ hwork)
/-- The settlement loop preserves the physical frame and coverage as `ReplyOK.waitOk` supplies recorded worker outcomes. -/
theorem settle_batch_loop_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched}
    {batch : parse.Batch}
    {seen seen' : alloc.vec.Vec Bool}
    {covCount covCount' : Usize}
    {covOk covOk' : Bool}
    {earliest earliest' panic1 panic1' : Option (Usize × error_ast.Error error.Diagnostic)}
    (hact : ActiveBatch s₀ k g batch s iter.val.length)
    (hseenLen : seen.val.length = batch.jobs.val.length)
    (hseen : ∀ (j : Nat) (job : parse.Job),
      seen.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job)
    (hfailErr : (∀ idx err, earliest = some (idx, err) → SettlementErrorOK s₀.t batch.env.names err) ∧
      (∀ idx err, panic1 = some (idx, err) → SettlementErrorOK s₀.t batch.env.names err))
    (hreg : ∀ d ∈ iter.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop iter s batch seen covCount covOk earliest panic1) used rest (s', seen', covCount', covOk', earliest', panic1')) :
    ActiveBatch s₀ k g batch s' 0 ∧
    seen'.val.length = batch.jobs.val.length ∧
    (∀ (j : Nat) (job : parse.Job),
      seen'.val[j]? = some true → batch.jobs.val[j]? = some job →
      JobCheckedOKP o s₀ g.rows batch.env job) ∧
    (∀ idx err, earliest' = some (idx, err) → SettlementErrorOK s₀.t batch.env.names err) ∧
    (∀ idx err, panic1' = some (idx, err) → SettlementErrorOK s₀.t batch.env.names err) := by
  let spec := fun (_ : Unit)
    (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input × parse.Batch ×
      alloc.vec.Vec Bool × Usize × Bool × FailureSlot × FailureSlot)
    (cursor : Cursor pureSignature)
    (out : parse.Input × alloc.vec.Vec Bool × Usize × Bool × FailureSlot × FailureSlot)
    (tail : Cursor pureSignature) =>
    ∃ consumed, cursor = consumed ++ tail ∧
      ∀ σ σ', SimpleReplies pureSessionProgram.closures o σ consumed σ' →
        ActiveBatch s₀ k g args.2.2.1 args.2.1 args.1.val.length →
        args.2.2.2.1.val.length = args.2.2.1.jobs.val.length →
        (∀ (i : Nat) job, args.2.2.2.1.val[i]? = some true → args.2.2.1.jobs.val[i]? = some job →
          JobCheckedOKP o s₀ g.rows args.2.2.1.env job) →
        FailureSlotOK s₀.t args.2.2.1.env.names args.2.2.2.2.2.2.1 →
        FailureSlotOK s₀.t args.2.2.1.env.names args.2.2.2.2.2.2.2 →
        (∀ d ∈ args.1.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows args.2.2.1 work) →
        ActiveBatch s₀ k g args.2.2.1 out.1 0 ∧
          out.2.1.val.length = args.2.2.1.jobs.val.length ∧
          (∀ (i : Nat) job, out.2.1.val[i]? = some true → args.2.2.1.jobs.val[i]? = some job →
            JobCheckedOKP o s₀ g.rows args.2.2.1.env job) ∧
          FailureSlotOK s₀.t args.2.2.1.env.names out.2.2.2.2.1 ∧
          FailureSlotOK s₀.t args.2.2.1.env.names out.2.2.2.2.2
  suffices known : spec () (iter, s, batch, seen, covCount, covOk, earliest, panic1)
      (used ++ rest) (s', seen', covCount', covOk', earliest', panic1') rest by
    obtain ⟨consumed, hcur, post⟩ := known
    have hu := List.append_cancel_right hcur
    subst consumed
    exact post σ σ' hq hact hseenLen hseen hfailErr.1 hfailErr.2 hreg
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hrun
  intro _ args calls ih start out tail run
  rcases args with ⟨it, inp, b, flags, count, cov, ear, pan⟩
  dsimp only at run
  obtain ⟨⟨item, it'⟩, hnext, run⟩ := bind_lift_ok run
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hnil
    cases Result.ok_injective hnext
    obtain ⟨heq, hcur⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective heq
    refine ⟨[], by simpa using hcur.symm, ?_⟩
    intro σ σ' _ hact hlen hseen he hp _
    simpa [hnil] using And.intro hact (And.intro hlen (And.intro hseen (And.intro he hp)))
  · rename_i d ds hcons
    cases Result.ok_injective hnext
    obtain ⟨ret, mid, hread, run⟩ := bind_body_ok run
    obtain ⟨ticket, hcur⟩ := body_read_ok hread
    obtain ⟨received, hrecv, run⟩ := bind_lift_ok run
    obtain ⟨t, hretire, run⟩ := bind_lift_ok run
    obtain ⟨⟨failure, mstore, large, lost, segments⟩, houtcome, run⟩ := bind_lift_ok run
    obtain ⟨pool, hpool, run⟩ := bind_lift_ok run
    obtain ⟨⟨ear', pan'⟩, herrors, run⟩ := bind_lift_ok run
    obtain ⟨order, horder, run⟩ := bind_lift_ok run
    obtain ⟨⟨flagsSlice, back⟩, hflags, run⟩ := bind_lift_ok run
    obtain ⟨⟨updated, scanned⟩, hscan, run⟩ := bind_lift_ok run
    have heqOrder : order = b.order := (Result.ok_injective horder).symm
    subst order
    change Result.ok (flags.slice, fun s : Slice Bool => ({ slice := s } : alloc.vec.Vec Bool)) =
      .ok (flagsSlice, back) at hflags
    cases Result.ok_injective hflags
    have hnextLen : ds.length + 1 = it.val.length := by simp [hcons]
    cases updated <;> try (obtain ⟨_, _, run⟩ := bind_lift_ok run)
    all_goals
      obtain ⟨usedNext, hnextCur, next⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run)
      simp only [alloc.vec.Vec.from_val] at next
      refine ⟨⟨.handleWait, d.handle, ret, ticket⟩ :: usedNext,
        by rw [hcur, hnextCur]; rfl, ?_⟩
      intro σ σ' hq hact hseenLen hseen he hp hreg
      cases hq with
      | cons hreply htail =>
        have hd : d ∈ it.val := hcons ▸ List.mem_cons_self
        obtain ⟨hrecd, hsub⟩ := waitOutcomeP hreply (hreg d hd) hrecv
        obtain ⟨hstore, hchecked, hfailed, strings⟩ := settle_worker_outcomeP hrecd houtcome
        have hpool' := pool_settle_push (mstore := mstore) hact hstore hpool
        have hact' := ActiveBatch.retire_store (large := large)
          (hnextLen.symm ▸ hact) hretire hpool'
        have hsegments : CoveredJobsCheckedP o s₀ g.rows b.env b.jobs.val b.order.val segments.deref.val := by
          rw [Layered.Check.vec_deref_val]
          exact hchecked
        obtain ⟨hnscan, hcheck⟩ := coverage_or_prior hseen hsegments hscan
        have errorOK : FailureSlotOK s₀.t b.env.names failure :=
          fun idx err hit => ⟨hfailed idx err hit, fun utf8 => strings utf8 idx err hit⟩
        obtain ⟨he', hp'⟩ := settleErrors_phys errorOK he hp herrors
        apply next _ _ htail hact' (hnscan.trans hseenLen) hcheck he' hp'
        intro worker hw work hwork
        apply hreg worker (hcons ▸ List.mem_cons_of_mem _ hw) work
        exact hsub _ hwork
local notation "settleMapError" =>
  Leap.Host.Twin.Body.Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1.i355998548.LeapRefinement.Host.Twin.Bodies.L039_0

private theorem settle_batch_exitP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hact : ActiveBatch s₀ k g batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (r, s')) :
    ∃ (mid released : parse.Input) (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (post : term.Terms) (q : Cursor pureSignature),
      ActiveBatch s₀ k g batch mid 0 ∧ parse.Input.release_batch mid batch = .ok released ∧
      s' = { released with t := post } ∧
      (verdict = .Ok () → ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
        JobCheckedOKP o s₀ g.rows batch.env job) ∧
      (∀ err, verdict = .Err err → SettlementErrorOK s₀.t batch.env.names err) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) q ∧
      bodyAt (settleMapError verdict released.t) q = .ok (r, post) := by
  let goal :=
    ∃ (mid released : parse.Input) (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (post : term.Terms) (q : Cursor pureSignature),
      ActiveBatch s₀ k g batch mid 0 ∧ parse.Input.release_batch mid batch = .ok released ∧
      s' = { released with t := post } ∧
      (verdict = .Ok () → ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
        JobCheckedOKP o s₀ g.rows batch.env job) ∧
      (∀ err, verdict = .Err err → SettlementErrorOK s₀.t batch.env.names err) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) q ∧
      bodyAt (settleMapError verdict released.t) q = .ok (r, post)
  change goal
  have finish {mid : parse.Input} {q : Cursor pureSignature}
      {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (active : ActiveBatch s₀ k g batch mid 0)
      (coverage : (verdict = .Ok () → ∀ (j : Nat) (job : parse.Job), batch.jobs.val[j]? = some job →
        JobCheckedOKP o s₀ g.rows batch.env job))
      (errOK : ∀ err, verdict = .Err err → SettlementErrorOK s₀.t batch.env.names err)
      (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
      (run : BodyRun ((Body.lift (parse.Input.release_batch mid batch)).bind fun released =>
        (settleMapError verdict released.t).bind fun result =>
          Body.lift (Result.ok (result.1, { released with t := result.2 }))) q rest (r, s')) : goal := by
    obtain ⟨released, release, run⟩ := run.lift_bind
    obtain ⟨⟨result, post⟩, map, output⟩ := run.bind_lift
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective output)
    exact ⟨mid, released, verdict, post, q, active, release, rfl, coverage, errOK, legal, map.bodyAt⟩
  have finishErr {mid : parse.Input} {q : Cursor pureSignature}
      {err : error_ast.Error error.Diagnostic}
      (active : ActiveBatch s₀ k g batch mid 0)
      (errOK : SettlementErrorOK s₀.t batch.env.names err)
      (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
      (run : BodyRun ((Body.lift (parse.Input.release_batch mid batch)).bind fun released =>
        (settleMapError (.Err err) released.t).bind fun result =>
          Body.lift (Result.ok (result.1, { released with t := result.2 }))) q rest (r, s')) : goal := by
    refine finish (verdict := .Err err) active (fun impossible => nomatch impossible) ?_ legal run
    intro e eq
    exact core.result.Result.Err.inj eq ▸ errOK
  have noStorage (err : error_ast.Error error.Diagnostic)
      (eq : errorStorage err = none) : SettlementErrorOK s₀.t batch.env.names err :=
    SettlementErrorOK.without_storage eq
  rw [Twin.Body.Kernel.parse.Input.settle_batch.eq_body] at hrun
  obtain ⟨jobs, hjobs, hrun⟩ := hrun.lift_bind
  obtain ⟨seen, hseen, hrun⟩ := hrun.lift_bind
  obtain ⟨iter, hiter, hrun⟩ := hrun.lift_bind
  obtain ⟨⟨mid, seen', count, cov, earliest, panic⟩, first, last, rfl, hloop, htail⟩ := hrun.bind
  obtain ⟨_, hqFirst, hqLast⟩ := SimpleReplies.split hq
  have legal := Leap.Host.PureRun.SimpleReplies.allLegal hqLast
  have hj : jobs = batch.jobs := (Result.ok_injective hjobs).symm
  have hi : iter = dispatched := (Result.ok_injective hiter).symm
  subst jobs iter
  have hinit := alloc.vec.from_elem_spec core.clone.CloneBool false
    (alloc.vec.Vec.len (alloc.sync.Arc.deref batch.jobs)) rfl
  erw [hseen] at hinit
  obtain ⟨hvalues, _⟩ := (Aeneas.Std.WP.spec_ok seen).mp hinit
  have hlen₀ : seen.val.length = batch.jobs.val.length := by
    change seen.val.length = (alloc.sync.Arc.deref batch.jobs).val.length
    simp [hvalues]
  obtain ⟨active, flagsLen, covered, earliestOK, panicOK⟩ := settle_batch_loop_frameP
    hact hlen₀ (by simp [hvalues, List.getElem?_replicate])
      ⟨by simp, by simp⟩ hreg hqFirst hloop
  cases panic with
  | some panic =>
    exact finishErr active (panicOK panic.1 panic.2 rfl) legal htail
  | none =>
    cases earliest with
    | some failure =>
      rcases failure with ⟨idx, err⟩
      have errOK := earliestOK idx err rfl
      change BodyRun (if _ : batch.reordered = true then
        if _ : idx > 0#usize then _ else _ else _) _ _ _ at htail
      split at htail
      · split at htail
        · obtain ⟨⟨error, after⟩, _, _, rfl, recheck, htail⟩ := htail.bind
          obtain ⟨_, qrecheck, qfinish⟩ := SimpleReplies.split hqLast
          obtain ⟨kept, checked⟩ := recheck_phys_frameP active qrecheck recheck
          obtain ⟨diagnostic, selected, htail⟩ := htail.lift_bind
          have selectedOK : SettlementErrorOK s₀.t batch.env.names diagnostic := by
            change Result.ok (core.option.Option.unwrap_or error err) = .ok diagnostic at selected
            cases hError : error with
            | none =>
              have same : err = diagnostic := Result.ok_injective (by simpa only [hError, core.option.Option.unwrap_or] using selected)
              exact same ▸ errOK
            | some new =>
              have same : new = diagnostic := Result.ok_injective (by simpa only [hError, core.option.Option.unwrap_or] using selected)
              exact same ▸ checked new hError
          exact finishErr kept selectedOK (Leap.Host.PureRun.SimpleReplies.allLegal qfinish) htail
        · exact finishErr active errOK legal htail
      · exact finishErr active errOK legal htail
    | none =>
      change BodyRun (if _ : cov = true then
        if _ : count = alloc.vec.Vec.len (alloc.sync.Arc.deref batch.jobs) then _ else _ else _) _ _ _ at htail
      split at htail
      · split at htail
        · obtain ⟨scan, scanRun, htail⟩ := htail.lift_bind
          obtain ⟨⟨all, final⟩, allRun, htail⟩ := htail.lift_bind
          change BodyRun (if _ : all = true then _ else _) _ _ _ at htail
          split at htail
          next allOK =>
            subst all
            have seenTrue : ∀ flag ∈ seen'.val, flag = true := by
              rw [← slice_iter_rest scanRun]
              apply all_true (p0 := ()) (Q := fun flag : Bool => flag = true) slice_pops
                (pred := parse.Input.settle_batch.closure.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool)
                (self := scan) (p := ()) (r := final) _ allRun rfl
              intro flag b p hp
              obtain ⟨he, h⟩ := Prod.mk.inj (Result.ok_injective hp)
              exact ⟨h.symm, fun h => he.trans h⟩
            apply finish active ?_ (by simp) legal htail
            intro _ idx job hit
            have inside : idx < seen'.val.length := by
              rw [flagsLen]
              exact (List.getElem?_eq_some_iff.mp hit).1
            exact covered idx job (by
              rw [List.getElem?_eq_getElem inside]
              exact congrArg some (seenTrue _ (List.getElem_mem inside))) hit
          · obtain ⟨_, text, htail⟩ := htail.lift_bind
            exact finishErr active (noStorage _ (error_str_fact s₀.t text)) legal htail
        · obtain ⟨_, text, htail⟩ := htail.lift_bind
          exact finishErr active (noStorage _ (error_str_fact s₀.t text)) legal htail
      · obtain ⟨_, text, htail⟩ := htail.lift_bind
        exact finishErr active (noStorage _ (error_str_fact s₀.t text)) legal htail

private theorem released_spelling_agree {a b : parse.Input} (hE : EnvAgrees b.env a.env)
    (hloc : b.views.local = a.views.local) (hcur : b.views.current = a.views.current)
    (hcl : b.views.closures = a.views.closures)
    (how : ∀ n, storage.packed.OwnerMap.owner b.views.owners n = storage.packed.OwnerMap.owner a.views.owners n)
    (text : Str) : parse.views.Input.spelling b text = parse.views.Input.spelling a text := by
  have h1 := nameGet_agree hE text
  have h2 : ∀ n, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref b.env.decls) n =
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref a.env.decls) n :=
    fun n => lookupDeclInMap_agree hE n
  unfold nameGet at h1
  unfold parse.views.Input.spelling parse.views.Input.visible_constant env.Environment.impl.name_map
    env.Environment.impl.decls parse.views.ModuleViews.visible parse.views.ModuleViews.includes
    storage.Map.contains_key
  simp only [bind_ok, h1, h2, hloc, hcur, hcl, how]

/-- Releasing the last snapshot returns a quiescent input, with both directions of arena
extension and the same declaration identities. The outer guard is still set. -/
private theorem releasedBatch_post {s₀ s out : parse.Input} {k : Model.K}
    {g : RepGhost} {batch : parse.Batch}
    (act : ActiveBatch s₀ k g batch s 0)
    (release : parse.Input.release_batch s batch = .ok out) :
    FlushFrame s₀ out g ∧ ArenasExtend out s₀ ∧ out.transaction_failed = true ∧ out.jobs.val = [] ∧
      FlushInput { out with transaction_failed := false } k.flushed g := by
  have maps := act.releaseOwnerMaps release
  obtain ⟨declsLedger, namesLedger, rfl, envRows, keys, journals, unleased⟩ :=
    release_batch_frame act.envLeased act.termLeases act.envRows act.keys act.journaled release
  let out : parse.Input := { s with env := { s.env with
    names := { s.env.names with leases := 0#usize }
    name_keys := { s.env.name_keys with leases := 0#usize }
    decls_ledger := declsLedger
    names_ledger := namesLedger } }
  let cleared := { out with transaction_failed := false }
  change FlushFrame s₀ out g ∧ ArenasExtend out s₀ ∧ out.transaction_failed = true ∧
    out.jobs.val = [] ∧ FlushInput cleared k.flushed g
  let pre := act.entry.phys
  let preCaches := act.entry.caches
  obtain ⟨_, sameView, sameTransaction, sameNames, sameLevelsMap, sameExprs, sameCtx, sameGen,
    sameDeps, sameUndo, _, _, _, _, _, sameString, sameFingerprints, samePackage, sameClique,
    sameRoot, _, sameThreads, sameRecording, sameWritten, hc, sameIntern, compact⟩ := act.untouched
  have fork : TermsForkEq out.t s₀.t := ⟨act.termsEq, act.nodeArenas, act.levelMap⟩
  have forkBack : TermsForkEq s₀.t out.t :=
    ⟨⟨fork.1.2.1, fork.1.1, fork.1.2.2.1.symm, fork.1.2.2.2.symm⟩, fork.2.1.symm, fork.2.2.symm⟩
  have namesVals : arenaVals out.env.names = arenaVals s₀.env.names := act.namesEq.1
  have keyVals : arenaVals out.env.name_keys = arenaVals s₀.env.name_keys := act.namesEq.2
  have cellsN := arenaCell_agree pre.keys.tables.1 keys.tables.1 namesVals
  have keysEq := arenaCell_agree pre.keys.tables.2.1 keys.tables.2.1 keyVals
  have levelCells := arenaCell_agree pre.terms.levels.mem act.termsPhys.levels.mem fork.1.2.2.2
  have forward : ArenasExtend s₀ out :=
    ⟨fork.reverse_prefix, ⟨by rw [namesVals], by rw [keyVals]⟩,
      forkBack.2.1.extends pre.terms.store.terms.store act.termsPhys.store.terms.store,
      fun i v h => by rw [levelCells]; exact h, fun i v h => by rw [cellsN]; exact h,
      fun i v h => by rw [keysEq]; exact h⟩
  have backward : ArenasExtend out s₀ :=
    ⟨forkBack.reverse_prefix, ⟨by rw [namesVals], by rw [keyVals]⟩,
      fork.2.1.extends act.termsPhys.store.terms.store pre.terms.store.terms.store,
      fun i v h => by rw [levelCells] at h; exact h, fun i v h => by rw [cellsN] at h; exact h,
      fun i v h => by rw [keysEq] at h; exact h⟩
  have agree : EnvAgrees out.env s₀.env := act.envAgrees
  have nameLen := arenaLen_agree pre.keys.tables.1 keys.tables.1 namesVals
  have releasedNameLen : arenaLen out.env.names = arenaLen s.env.names :=
    arenaLen_agree act.keys.tables.1 keys.tables.1 rfl
  have termNames : TermNamesIn out.t out.env.names :=
    ⟨fun i u hu => by rw [releasedNameLen]; exact act.termNames.levels i u hu,
      fun i n hn => by rw [releasedNameLen]; exact act.termNames.nodes i n hn⟩
  have hints : HintIndexOK out.t.scope.hints out.t.scope out.env.names := by
    intro hi hit
    rw [releasedNameLen]
    exact act.hintIndex hi hit
  have physical : FlushPhysical out g.rows :=
    ⟨act.termsPhys, termNames, envRows, keys, releasedNameLen.symm ▸ act.envNames, act.envHandles,
      act.quotValid, unleased, compact, pre.levelMapBase.of_mapKeep act.levelMap,
      hints, sameDeps.symm ▸ pre.depsTail,
      maps.2.symm ▸ pre.nameMapFlat, maps.1.symm ▸ pre.declsFlat,
      sameView.symm ▸ pre.closuresFlat⟩
  have moveHolder {key vs} (holder : HolderOK s₀.t s₀.env key vs) :
      HolderOK out.t out.env key vs :=
    Layered.Session.HolderOK.agree holder forward.2.2.1 forward.2.2.2.1 agree
      pre.keys.tables.1 keys.tables.1 pre.keys.tables.2.1 keys.tables.2.1
  have holder : HolderOK out.t out.env out.base_verdicts.1 out.base_verdicts.2 :=
    moveHolder act.baseHolder
  have backing : Layered.Stateful.TermsBackingKept s₀.t out.t := by
    obtain ⟨_, _, _, _, p₀, e₀, a₀, w₀, n₀, s₀', f₀, h₀, prev₀, l₀, m₀, _⟩ := pre.unleased
    obtain ⟨_, _, _, _, p, e, a, w, n, s, f, h, prev, l, m, _⟩ := unleased
    obtain ⟨mp, me, ma, mw, mn, ms, mf, ml, _, _⟩ := act.arenaMappedness
    exact ⟨p.trans p₀.symm, e.trans e₀.symm, a.trans a₀.symm, w.trans w₀.symm, n.trans n₀.symm,
      s.trans s₀'.symm, f.trans f₀.symm, mp, me, ma, mw, mn, ms, mf, h.trans h₀.symm,
      prev.trans prev₀.symm, act.packedHints, act.baseLen, l.trans l₀.symm, ml,
      m.trans m₀.symm, congrArg Option.isNone act.levelMap, fun _ => act.termsPhys.store.hints.hintBasesUnpacked⟩
  have envBacking : EnvBackingKept s₀.env out.env := by
    obtain ⟨dl₀, nl₀, n₀, k₀, _, _, _, _, _, _, _, _, _, _, _, undo₀⟩ := pre.unleased
    obtain ⟨dl, nl, n, k, _, _, _, _, _, _, _, _, _, _, _, undo⟩ := unleased
    obtain ⟨_, _, _, _, _, _, _, _, mn, mk⟩ := act.arenaMappedness
    exact ⟨alloc.vec.Vec.ext _ _ (dl.trans dl₀.symm), alloc.vec.Vec.ext _ _ (nl.trans nl₀.symm),
      n.trans n₀.symm, k.trans k₀.symm, mn, mk,
      congrArg (fun m => m.flat.isNone) maps.2, congrArg (fun m => m.flat.isNone) sameIntern,
      congrArg (fun m => m.flat.isNone) maps.1, compact.trans pre.compactNone.symm,
      undo.trans undo₀.symm, sameWritten⟩
  have frame : FlushFrame s₀ out g := {
    growth := forward
    physical := physical
    termsBacking := backing
    envBacking := envBacking
    mapKeep := act.levelMap
    env := agree
    decls := maps.1
    nameMap := maps.2
    nameIntern := sameIntern
    views := sameView
    journals := journals
    transaction := sameTransaction
    readers := ⟨sameNames, sameLevelsMap, sameExprs⟩
    dependencyUndo := sameUndo
    dependencies := sameDeps
    root := sameRoot
    threads := sameThreads
    baseVerdicts := act.baseSame
    recordingDeps := sameRecording
    written := sameWritten
    baseHolder := holder
    hintChains := act.hintChains
    image := act.image
    extendsImage := fun img same prior => by
      obtain ⟨witness⟩ := act.extendsImage img same prior
      exact ⟨{ witness with all := witness.all }⟩
    strings := TermStringsUtf8.of_arenas pre.terms act.termsPhys act.nodeArenas }
  have empty : out.jobs.val = [] := act.jobsEmpty
  have envAgrees : EnvAgrees cleared.env s₀.env := agree
  have sameTermArenas : TermArenasEq cleared.t.scope s₀.t.scope := act.nodeArenas
  have sameTermCells : termCell cleared.t.scope = termCell s₀.t.scope :=
    act.nodeArenas.cells_eq act.termsPhys.store.terms.store pre.terms.store.terms.store
  have levelLen := arenaLen_agree pre.terms.levels.mem act.termsPhys.levels.mem fork.1.2.2.2
  have envOK := act.entry.live.agree sameTermCells levelLen envAgrees (.inr hc) keys.tables.1
  have shape : PartialShape cleared.env := by
    intro n raw decl flagged
    exact act.entry.partialShape n raw (by rwa [lookupDeclInMap_agree envAgrees] at decl) flagged
  have keptSpelling text : parse.views.Input.spelling cleared text = parse.views.Input.spelling s₀ text :=
    released_spelling_agree envAgrees (by rw [sameView]) (by rw [sameView]) (by rw [sameView])
      (fun _ => by rw [sameView]) text
  have spelling : ∀ nm, Spelled s₀.env nm → Spelled cleared.env nm := by
    intro nm ⟨key, raw, hn, hk, hr⟩
    exact ⟨key, raw, by rwa [nameGet_agree envAgrees], by rwa [keysEq],
      by rwa [lookupDeclInMap_agree envAgrees]⟩
  have declares : Layered.Check.Declared cleared = Layered.Check.Declared s₀ :=
    funext fun n => propext (declared_agrees pre.envRows envRows sameView n)
  have cached : CachedContextOK cleared := by
    change KnownResolutions cleared.env cleared.context cleared.context.known ∧
      cleared.context.live = false ∧ cleared.context.generation.val ≤ cleared.generations.val ∧ _
    rw [sameCtx, sameGen]
    obtain ⟨known, dead, bound, reads⟩ := preCaches.cached
    refine ⟨fun i text o ht ho => by rw [resolve_agree envAgrees]; exact known i text o ht ho,
      dead, bound, ?_⟩
    intro text ht o ho
    rw [keptSpelling] at ho
    rw [resolve_agree envAgrees]
    exact reads text ht o ho
  have moveHolder {key vs} (holder : HolderOK s₀.t s₀.env key vs) :
      HolderOK cleared.t cleared.env key vs :=
    Layered.Session.HolderOK.agree holder forward.2.2.1 forward.2.2.2.1 envAgrees
      pre.keys.tables.1 keys.tables.1 pre.keys.tables.2.1 keys.tables.2.1
  have packageHolder : HolderOK cleared.t cleared.env cleared.package_verdicts.1 cleared.package_verdicts.2 := by
    change HolderOK cleared.t cleared.env out.package_verdicts.1 out.package_verdicts.2
    rw [samePackage]
    exact moveHolder preCaches.packageHolder
  have pool : ∀ st ∈ cleared.stores.val, StorePoolEntryOK cleared g.rows st := by
    intro st mem
    change st ∈ out.stores.val at mem
    rcases (act.pool st mem).1 with ⟨gen, holder, values⟩ | ⟨tag, gen, dead, bound, holder, named, read⟩
    · exact .inl ⟨gen, moveHolder holder, values⟩
    · refine .inr ⟨tag, gen, dead, by rwa [sameGen], moveHolder holder, ?_, ?_⟩
      · intro n hit
        rw [nameLen]
        exact named n hit
      · intro reader ctx reads generation
        cases reads with
        | queued queued => simp [cleared, empty] at queued
        | captured =>
          rw [sameCtx] at generation
          obtain ⟨same, jobRows, G, hrows, known, env, inv, locals⟩ :=
            read s₀.env s₀.context .captured generation
          obtain rfl := hrows rfl
          refine ⟨same.trans sameCtx.symm, g.rows, G, fun _ => rfl, ?_,
            ?_, ?_, locals⟩
          · rw [sameCtx]
            exact fun slot text mem => by rw [resolve_agree envAgrees]; exact known slot text mem
          · rw [sameCtx]
            exact env.agree sameTermCells levelLen envAgrees (.inr hc) keys.tables.1
          · rw [sameCtx]
            exact storeInv_staticWorld_agree pre.terms.store act.termsPhys.store
              sameTermArenas levelCells
              envAgrees (.inr hc) pre.envRows pre.keys.tables.1 keys.tables.1
              pre.keys.tables.2.1 keys.tables.2.1 inv
  have poolPhys : ∀ st ∈ cleared.stores.val, StorePhysOK st cleared.t.scope cleared.env.names := by
    intro st mem
    change st ∈ out.stores.val at mem
    exact storePhysOK_mono pre.terms.store.terms.store act.termsPhys.store.terms.store
      pre.keys.tables.1 keys.tables.1 (act.pool st mem).2 forward.1 forward.2.1
  have entry : EntryPhys cleared := by
    obtain ⟨⟨⟨namesOK, levelsOK, exprsOK⟩, off, closed⟩, idle⟩ := preCaches.entry
    have namesMap : cleared.names = s₀.names := sameNames
    have levelsMap : cleared.levels = s₀.levels := sameLevelsMap
    have exprsMap : cleared.exprs = s₀.exprs := sameExprs
    refine ⟨⟨⟨?_, ?_, ?_⟩, sameRecording.trans off, ?_⟩, sameClique.trans idle⟩
    · rw [namesMap]
      exact namesOK.mono fun _ h => NameOK.mono forward.2.2.2.2.2 h
    · rw [levelsMap, levelCells]
      exact levelsOK
    · rw [exprsMap, sameTermCells]
      exact exprsOK
    · unfold Layered.Check.DepClosed at *
      rw [sameRecording, sameDeps, sameTermCells, declares, off]
      simpa only [off, Bool.false_eq_true, ↓reduceIte] using closed
  have literals : LiteralAdmission cleared := by
    refine ⟨fun enabled nm mem => spelling nm (preCaches.literals.cached (sameString ▸ enabled) nm mem), ?_⟩
    intro root nm marked node
    apply spelling nm (preCaches.literals.memo root nm ?_ ?_)
    · unfold DepMarked at marked ⊢
      rw [sameRecording, sameDeps, preCaches.constant.1] at marked
      simpa only [preCaches.constant.1, Bool.false_eq_true, ↓reduceIte] using marked
    · rwa [sameTermCells] at node
  have fingerprints : FingerprintsValidFor cleared cleared.fingerprints := by
    rw [sameFingerprints]
    refine preCaches.fingerprints.mono (FingerprintsAgree.of_arenaExtends
      forward.2.2.1 forward.2.2.2.1 forward.2.2.2.2.2
      ?_)
    intro n d hit
    rwa [declaration_identity_congr (a := cleared) (b := s₀) n maps.1
      (congrArg (·.owners) sameView) (congrArg (·.base) sameView) (congrArg (·.identities) sameView)]
  have clearedPhysical : FlushPhysical cleared g.rows := by
    cases physical
    constructor <;> assumption
  have stringPkgSafe : StringPackageOK cleared := by
    refine ⟨fun enabled nm hnm => ?_, fun e x marked cell => ?_⟩
    · obtain ⟨text, h, d, hsp, hcell, hspell, hdecl, hu, hp, hden⟩ :=
        preCaches.stringPackageSafe.1 (sameString ▸ enabled) nm hnm
      have hnameCells := arenaCell_agree pre.keys.tables.1 keys.tables.1 envAgrees.2.2.2.2.2.2.1
      exact ⟨text, h, d, hsp, by rw [hnameCells]; exact hcell, (keptSpelling text).trans hspell,
        (lookupDeclInMap_agree envAgrees h).trans hdecl, hu, hp, hden.mono forward⟩
    · rw [sameString]
      apply preCaches.stringPackageSafe.2 e x _ (sameTermCells ▸ cell)
      unfold DepMarked at marked ⊢
      rw [sameRecording, sameDeps, preCaches.constant.1] at marked
      simpa only [preCaches.constant.1, Bool.false_eq_true, ↓reduceIte] using marked
  refine ⟨frame, backward, act.guarded, empty, ⟨⟨rfl, act.entry.notFailed.2⟩,
    clearedPhysical, shape, envOK, journals, ?_, RepJobs.of_empty empty (RepJobsModel.of_flushed empty)⟩⟩
  exact ⟨cached, packageHolder, holder, pool, poolPhys, entry, literals, stringPkgSafe,
    preCaches.natLitVisible.of_transport forward.2.2.2.2.2
      (fun e marked => by
        unfold DepMarked at marked ⊢
        rw [sameRecording, sameDeps, preCaches.constant.1] at marked
        simpa only [preCaches.constant.1, Bool.false_eq_true, ↓reduceIte] using marked)
      (fun _ _ _ cell => sameTermCells ▸ cell)
      (fun h d hd => ⟨d, (lookupDeclInMap_agree envAgrees h).trans hd⟩)
      (fun _ _ _ hv => sameView.symm ▸ hv),
    declsClosed_of_agree preCaches.declsClosed sameTermCells (lookupDeclInMap_agree envAgrees) spelling shape,
    fingerprints, sameRecording.trans preCaches.constant.1, sameWritten.trans preCaches.constant.2⟩

private theorem arenaCell_eq_of_extension {α : Type} [ArenaRecord α]
    {a b : verified_arena.Arena α} (old : ArenaWF a) (grow : ArenaExtends a b)
    {i : Nat} (hi : i < arenaLen a) : arenaCell b i = arenaCell a i := by
  obtain ⟨v, atOld⟩ := arenaCell_of_lt old hi
  rw [grow i v atOld, atOld]

private theorem arenaLen_le_of_growth {α : Type} {a b : verified_arena.Arena α}
    (h : ArenaGrowth a b) : arenaLen a ≤ arenaLen b := by
  unfold arenaLen
  rw [h.base]
  exact Nat.add_le_add_left h.tail.length_le _

private theorem extendingBase_after_diagnostic {s : parse.Input} {t : term.Terms}
    {img : alloc.sync.Arc flat.Image}
    (old : TermsPhysOK s.t)
    (grow : ArenasExtend s { s with t := t })
    (step : TermArenaGrowth s.t t)
    (before : ExtendingBaseOK s img) : ExtendingBaseOK { s with t := t } img := by
  obtain ⟨w⟩ := before
  have cell := grow.2.2.1
  let wf := old.store.terms.store
  refine ⟨{
    all := w.all
    baseFmt := w.baseFmt
    baseDir := w.baseDir
    baseV := w.baseV
    loaded := w.loaded
    decoded := w.decoded
    derived := w.derived
    tables := w.tables
    packedLe := w.packedLe.trans (arenaLen_le_of_growth step.scope.packed)
    extraLe := w.extraLe.trans (arenaLen_le_of_growth step.scope.extra)
    levelArgsLe := w.levelArgsLe.trans (arenaLen_le_of_growth step.scope.level_args)
    wideMasksLe := w.wideMasksLe.trans (arenaLen_le_of_growth step.scope.wide_masks)
    natsLe := w.natsLe.trans (arenaLen_le_of_growth step.scope.nats)
    strsLe := w.strsLe.trans (arenaLen_le_of_growth step.scope.strs)
    levelsLe := w.levelsLe.trans (arenaLen_le_of_growth step.levels)
    namesLe := w.namesLe
    prefixKeys := w.prefixKeys
    prefixDisplay := w.prefixDisplay
    prefixLevels := ?_
    prefixNodes := ?_
    prefixPacked := ?_
    prefixExtra := ?_
    prefixLevelArgs := ?_
    prefixWideMasks := ?_
    prefixNats := ?_
    prefixStrs := ?_
    declsFlat := w.declsFlat }⟩
  · intro i hi
    have read := w.prefixLevels i hi
    cases atOld : arenaCell s.t.u.levels i with
    | none => simp [atOld] at read
    | some level =>
      rw [atOld] at read
      rw [grow.2.2.2.1 i level atOld]
      exact read
  · intro i hi
    have read := w.prefixNodes i hi
    cases atOld : termCell s.t.scope i with
    | none => simp [atOld] at read
    | some node =>
      rw [atOld] at read
      rw [cell.node atOld]
      exact read
  · intro i hi p raw atNew enc
    rw [arenaCell_eq_of_extension wf.packed cell.packed (hi.trans_le w.packedLe)] at atNew
    exact w.prefixPacked i hi p raw atNew enc
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.extra cell.extra (hi.trans_le w.extraLe)] at atNew
    exact w.prefixExtra i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.level_args cell.level_args (hi.trans_le w.levelArgsLe)] at atNew
    exact w.prefixLevelArgs i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.wide_masks cell.wide_masks (hi.trans_le w.wideMasksLe)] at atNew
    exact w.prefixWideMasks i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.nats cell.nats (hi.trans_le w.natsLe)] at atNew
    exact w.prefixNats i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.strs cell.strs (hi.trans_le w.strsLe)] at atNew
    exact w.prefixStrs i hi val atNew

/-- Mapped diagnostic import extends the released term store, retaining the shared frame and
the input image. The node replay preserves UTF-8 by checking each new string's fingerprint. -/
private theorem settlement_import_attachedP
    {o : Option InputId} {q rest : Cursor pureSignature}
    {s₀ released : parse.Input} {g : RepGhost} {post : term.Terms}
    {err err' : error_ast.Error error.Diagnostic}
    (frame : FlushFrame s₀ released g)
    (errOK : SettlementErrorOK s₀.t released.env.names err)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.import err released.t
      b.eval b.entry q = .ok ((err', post), rest)) :
    FlushFrame s₀ { released with t := post } g := by
  obtain ⟨phys, names, pre, step⟩ :=
    error_import_terms_frameP frame.physical.terms frame.physical.termNames
      frame.physical.levelMapBase errOK.1 legal run
  let before := frame.physical
  have grow := arenasExtend_terms_of_prefix before.terms phys pre
  have hintIndex : HintIndexOK post.scope.hints post.scope released.env.names := by
    intro hi hit
    rw [packedHintsKept step.backing] at hit
    obtain ⟨nodes, names, sections⟩ := before.hintIndex hi hit
    exact ⟨nodes.trans (arenaLen_le_of_growth step.growth.scope.packed), names, sections⟩
  have ready : FlushPhysical ({ released with t := post } : parse.Input) g.rows :=
    { before with
      terms := phys
      termNames := names
      envHandles := envHandlesIn_mono_terms before.terms.store.terms.store phys.store.terms.store
        before.terms.levels.mem phys.levels.mem before.envHandles pre
      unleased := before.unleased.of_backing
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ step.backing
      levelMapBase := before.levelMapBase.of_mapKeep step.mapKeep
      hintIndex := hintIndex }
  refine { frame with
    growth := frame.growth.trans grow
    physical := ready
    termsBacking := frame.termsBacking.trans step.backing
    mapKeep := frame.mapKeep.trans step.mapKeep
    baseHolder := frame.baseHolder.grow grow.2.2.1 grow.2.2.2.1
      (IndexExtends.refl _) (IndexExtends.refl _)
      (fun _ d look => ⟨d, look, RowKept.refl d⟩)
    hintChains := fun _ =>
      let h := phys.store.hints
      ⟨h.headsIn, h.prevDown, h.prevKeysIn, h.prevInj, h.headNotPrev, h.headsInj, h.headsListed⟩
    image := ?_
    extendsImage := fun img same prior =>
      extendingBase_after_diagnostic before.terms grow step.growth (frame.extendsImage img same prior)
    strings := fun valid => step.strings (frame.strings valid) }
  intro img same
  have kept := frame.image img same
  have scope := step.growth.scope
  simpa only [SingleBaseImage, scope.packed.base, scope.extra.base, scope.level_args.base,
    scope.wide_masks.base, scope.nats.base, scope.strs.base,
    congrArg verified_arena.Arena.base scope.freeBounds, step.growth.levels.base,
    (show post.u.map.base.flat = released.t.u.map.base.flat from step.mapKeep),
    packedHintsKept step.backing] using kept

private theorem settlement_import_frameP
    {o : Option InputId} {q rest : Cursor pureSignature}
    {s₀ released : parse.Input} {g : RepGhost} {post : term.Terms}
    {err err' : error_ast.Error error.Diagnostic}
    (frame : FlushFrame s₀ released g)
    (errOK : SettlementErrorOK s₀.t released.env.names err)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.import err released.t
      b.eval b.entry q = .ok ((err', post), rest)) :
    FlushFrame s₀ { released with t := post } g := by
  cases storage : errorStorage err with
  | some _ =>
    exact settlement_import_attachedP frame errOK legal run
  | none =>
    dsimp only at run
    rw [Twin.Body.Kernel.error.ErrorDiagnostic.import.eq_body] at run
    obtain ⟨⟨diagnostic, back⟩, dEq, run⟩ := body_bind_lift_ok run
    have same : diagnostic.storage = errorStorage err := by
      cases err <;> simp only [error.ErrorDiagnostic.diagnostic_mut] at dEq <;>
        (cases Result.ok_injective dEq; rfl)
    rw [same.trans storage] at run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective done)).2
    exact frame

private theorem settleMapError_frameP
    {o : Option InputId} {q : Cursor pureSignature}
    {s₀ released : parse.Input} {g : RepGhost} {post : term.Terms}
    {verdict r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (frame : FlushFrame s₀ released g)
    (errors : ∀ err, verdict = .Err err → SettlementErrorOK s₀.t released.env.names err)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : bodyAt (settleMapError verdict released.t) q = .ok (r, post)) :
    FlushFrame s₀ { released with t := post } g ∧
      (r = .Ok () → verdict = .Ok () ∧ post = released.t) := by
  obtain ⟨rest, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1.i355998548.LeapRefinement.Host.Twin.Bodies.L039_0.eq_body] at run
  cases verdict with
  | Ok u =>
    obtain ⟨out, ret, run⟩ := body_bind_lift_ok run
    cases Result.ok_injective ret
    obtain ⟨ret, _⟩ := body_lift_ok run
    cases Result.ok_injective ret
    cases u
    exact ⟨frame, fun _ => ⟨rfl, rfl⟩⟩
  | Err err =>
    obtain ⟨_, _, run, ret⟩ := body_bind_ok run
    obtain ⟨⟨err', t'⟩, _, importRun, outRun⟩ := body_bind_ok run
    obtain ⟨out, _⟩ := body_lift_ok outRun
    cases Result.ok_injective out
    obtain ⟨ret, _⟩ := body_lift_ok ret
    cases Result.ok_injective ret
    rw [Twin.Body.Kernel.parse.Input.settle_batch.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once.eq_body]
      at importRun
    obtain ⟨⟨_, _⟩, _, importRun, outRun⟩ := body_bind_ok importRun
    obtain ⟨out, _⟩ := body_lift_ok outRun
    cases Result.ok_injective out
    exact ⟨settlement_import_frameP frame (errors err rfl) legal importRun, fun impossible => nomatch impossible⟩

/-- Settlement consumes the registered workers while the outer guard remains active. -/
theorem settle_batchP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s out : parse.Input} {k : Model.K} {g : RepGhost}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hsafe : SafeRowsFor s₀ k g) (hinv : Model.Inv k)
    (hact : ActiveBatch s₀ k g batch s dispatched.val.length)
    (hreg : ∀ d ∈ dispatched.val, ∀ work, (d.handle, work) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch work)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched batch) used rest (r, out)) :
    BatchSettlementPost s₀ out k g r := by
  obtain ⟨mid, released, verdict, post, q, active, release, rfl, coverage, errors, legal, mapped⟩ :=
    settle_batch_exitP hact hreg hq hrun
  obtain ⟨frame, backward, guarded, jobsEmpty, ready⟩ := releasedBatch_post active release
  have sameNames : arenaLen released.env.names = arenaLen batch.env.names := by
    have eq := frame.env.2.2.2.2.2.2.1.trans active.batchEnvSnap.2.2.1.symm
    exact arenaLen_agree active.batchEnvKeys.tables.1 frame.physical.keys.tables.1 eq
  have importErrors : ∀ err, verdict = .Err err → SettlementErrorOK s₀.t released.env.names err := by
    intro err hit
    obtain ⟨error, strings⟩ := errors err hit
    refine ⟨?_, strings⟩
    intro st saved
    obtain ⟨terms, names⟩ := error st saved
    exact ⟨terms, ⟨fun i u hu => by
      unfold UnivNamesIn
      cases u <;> first | trivial | simpa only [UnivNamesIn, sameNames] using names.levels i _ hu,
      fun i node found => by
        unfold NodeNamesIn
        cases node <;> first | trivial | simpa only [NodeNamesIn, sameNames] using names.nodes i _ found⟩⟩
  obtain ⟨output, success⟩ := settleMapError_frameP frame importErrors legal mapped
  refine ⟨output, guarded, ?_⟩
  intro returnedOK
  obtain ⟨verdictOK, rfl⟩ := success returnedOK
  refine ⟨covered_jobs_flushOK (o := o) (ev := batch.env) active.entry.jobs ?_ ?_, backward, jobsEmpty, ready⟩
  · intro j job mem
    exact coverage verdictOK j job (active.batchJobs.symm ▸ mem)
  · intro j idx job e atJob atIndex atEntry checked
    exact check_job_sound_of_checkedOKP active.entry hsafe hinv atJob atIndex atEntry
      ⟨active.batchEnvRows, active.batchEnvSnap, active.batchEnvKeys⟩ checked

/-! ### The flush -/

theorem FlushFrame.unpacked {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g) (old : InputUnpacked s) : InputUnpacked out :=
  InputUnpacked.of_backing old h.envBacking h.termsBacking

theorem FlushFrame.sessionPhysical {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g) (old : RepPhysFailed s g.rows) : RepPhysFailed out g.rows := by
  let p := h.physical
  exact ⟨p.envRows, p.keys, p.terms, p.termNames, p.envNames, p.envHandles, p.quotValid,
    h.unpacked old.unpacked, ⟨(packedHintsKept h.termsBacking).trans old.freshBase.1,
      (baseLenKept h.termsBacking).trans old.freshBase.2⟩,
    p.compactNone, p.unleased, p.depsTail, p.terms.store.hints.hintBasesUnpacked⟩

theorem FlushFrame.failedCaches {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g)
    (constant : s.recording_deps = false ∧ s.env.written = none) : RepCachesFailed out :=
  ⟨h.baseHolder, h.recordingDeps.trans constant.1, h.written.trans constant.2⟩

theorem pairwise_append_last_mono {α : Type} {R : α → α → Prop}
    {xs : List α} {x y : α} (old : (xs ++ [x]).Pairwise R)
    (step : ∀ z, R z x → R z y) : (xs ++ [y]).Pairwise R := by
  obtain ⟨earlier, _, last⟩ := List.pairwise_append.mp old
  refine List.pairwise_append.mpr ⟨earlier, by simp, ?_⟩
  intro z hz w hw
  obtain rfl := List.mem_singleton.mp hw
  exact step z (last z hz x (by simp))

theorem FlushFrame.sessionMarks {s out : parse.Input} {k k' : Model.K} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : RepMarks s k g ctr) (model : RepMarksModel k' g) :
    RepMarks out k' g ctr := by
  refine ⟨old.mark, old.views.congr h.views h.root, ?_, h.transaction.trans old.transaction,
    old.parents, old.owners, h.journals, ?_, ?_, ?_, ?_,
    old.depUndoDesc, old.outermostUndo, ?_, model⟩
  · rw [h.readers.1, h.readers.2.1, h.readers.2.2]
    exact old.readers
  · exact pairwise_append_last_mono old.chain (fun _ hz => hz.trans h.growth.1)
  · exact pairwise_append_last_mono old.nameChain (fun _ hz =>
      ⟨hz.1.trans h.growth.2.1.1, hz.2.trans h.growth.2.1.2⟩)
  · intro m hm
    simpa only [DepUndoAt, h.dependencyUndo, h.dependencies] using old.depUndo m hm
  · rw [h.dependencyUndo]
    exact old.outermost
  · intro m hm
    simpa only [h.baseVerdicts, h.root, h.threads] using old.constant m hm

theorem FlushFrame.sessionReady {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : Rep s k g ctr)
    (ready : FlushInput out k.flushed g) : Rep out k.flushed g ctr := by
  obtain ⟨_, _, phys, rows, marks, _, _⟩ := old
  exact ⟨ready.notFailed.1, ready.notFailed.2,
    ⟨h.sessionPhysical phys.core, ready.partialShape, ready.live⟩,
    (rows.of_arenasExtend h.growth h.physical.envRows).of_flushed,
    h.sessionMarks marks marks.model.of_flushed, ready.caches, ready.jobs⟩

theorem FlushFrame.sessionPoisoned {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : Rep s k g ctr)
    (poison : out.transaction_failed = true) : RepFailed out { k with failed := true } g ctr := by
  obtain ⟨_, _, phys, rows, marks, caches, _⟩ := old
  refine ⟨poison, rfl, h.sessionPhysical phys.core, ?_, h.sessionMarks marks ?_,
    h.failedCaches caches.constant⟩
  · intro r hr
    obtain ⟨key, d, hit, den⟩ := rows.complete r hr
    exact ⟨key, d, hit, den.mono h.growth⟩
  · exact { marks.model with lenEq := marks.model.lenEq }

/-- The poison flag is tracked separately from the physical flush frame. -/
private theorem FlushFrame.failedFlag {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g) (flag : Bool) : FlushFrame s { out with transaction_failed := flag } g := by
  refine { h with physical := ?_, extendsImage := ?_ }
  · cases h.physical
    constructor <;> assumption
  · intro img same old
    obtain ⟨witness⟩ := h.extendsImage img same old
    exact ⟨{ witness with all := witness.all }⟩

private theorem FlushFrame.refl {s : parse.Input} {k : Model.K} {g : RepGhost}
    (entry : FlushInput s k g) : FlushFrame s s g := {
  growth := ArenasExtend.refl _
  physical := entry.phys
  termsBacking := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  envBacking := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mapKeep := rfl
  env := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  decls := rfl
  nameMap := rfl
  nameIntern := rfl
  views := rfl
  journals := entry.journaled
  transaction := rfl
  readers := ⟨rfl, rfl, rfl⟩
  dependencyUndo := rfl
  dependencies := rfl
  root := rfl
  threads := rfl
  baseVerdicts := rfl
  recordingDeps := rfl
  written := rfl
  baseHolder := entry.caches.baseHolder
  hintChains := id
  image := fun _ => id
  extendsImage := fun _ _ => id
  strings := id }



/-! ### Worker-pool handle preservation on non-pool bodies and packed freeze replay -/

private theorem fileStep_handles_replace {σ σ' : ReplyState} {isOk : Bool} {step : Sink → Option Sink}
    {hs : List (WorkHandle × parse.Work)}
    (hf : FileStep σ σ' isOk step) :
    FileStep { σ with handles := hs } { σ' with handles := hs } isOk step ∧ σ'.handles = σ.handles :=
  ⟨⟨hf.1, rfl, hf.2.2.1, hf.2.2.2⟩, hf.2.1⟩

private theorem replyOK_noPool_handles
    {o : Option InputId} {σ σ' : ReplyState}
    {r : ReplyAt pureSignature} {hs : List (WorkHandle × parse.Work)}
    (hno : Leap.EndStatement.noPoolSite r.site = true)
    (hrep : ReplyOK pureSessionProgram.closures o σ r σ') :
    ReplyOK pureSessionProgram.closures o { σ with handles := hs } r { σ' with handles := hs } ∧
    σ'.handles = σ.handles := by
  cases hrep with
  | vecCapacity h => exact ⟨.vecCapacity h, rfl⟩
  | mapCapacity h => exact ⟨.mapCapacity h, rfl⟩
  | storeSize => exact ⟨.storeSize, rfl⟩
  | drawNone => exact ⟨.drawNone, rfl⟩
  | drawSome hown hfresh => exact ⟨.drawSome hown hfresh, rfl⟩
  | runErr | runOk _ | waitLost _ | waitOk _ _ _ =>
    simp only [Leap.EndStatement.noPoolSite] at hno
    contradiction
  | claimRange => exact ⟨.claimRange, rfl⟩
  | claimQueueNew => exact ⟨.claimQueueNew, rfl⟩
  | catchOk hsub hrun =>
    obtain ⟨rfl, hsub'⟩ := simpleReplies_catchCoarse_frame (catchRun_sites hrun) hsub
    exact ⟨.catchOk hsub' hrun, rfl⟩
  | catchErr => exact ⟨.catchErr, rfl⟩
  | stagedCreateOk => exact ⟨.stagedCreateOk, rfl⟩
  | stagedCreateErr hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.stagedCreateErr hf', hh⟩
  | bufNew => exact ⟨.bufNew, rfl⟩
  | bufWriteAll hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.bufWriteAll hf', hh⟩
  | bufStreamPosition hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.bufStreamPosition hf', hh⟩
  | bufSeek hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.bufSeek hf', hh⟩
  | bufFlush hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.bufFlush hf', hh⟩
  | bufIntoInner hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.bufIntoInner hf', hh⟩
  | fileSyncAll hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.fileSyncAll hf', hh⟩
  | renameOk hst => exact ⟨.renameOk hst, rfl⟩
  | renameErr hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.renameErr hf', hh⟩
  | removeFileOk => exact ⟨.removeFileOk, rfl⟩
  | removeFileErr hf =>
    obtain ⟨hf', hh⟩ := fileStep_handles_replace hf
    exact ⟨.removeFileErr hf', hh⟩
  | stagingLockNew => exact ⟨.stagingLockNew, rfl⟩
  | stagingLock => exact ⟨.stagingLock, rfl⟩
  | stagingUnlock => exact ⟨.stagingUnlock, rfl⟩
  | mappedAligned => exact ⟨.mappedAligned, rfl⟩
  | arcGetMut h1 h2 => exact ⟨.arcGetMut h1 h2, rfl⟩
  | arcStrongCount => exact ⟨.arcStrongCount, rfl⟩
  | arcPtrEqImage => exact ⟨.arcPtrEqImage, rfl⟩
  | idleMutexNew => exact ⟨.idleMutexNew, rfl⟩
  | pagesNew h => exact ⟨.pagesNew h, rfl⟩
  | pagesGet hsub hdec => exact ⟨.pagesGet hsub hdec, rfl⟩
  | pagesTrim h => exact ⟨.pagesTrim h, rfl⟩
  | pagesShare h => exact ⟨.pagesShare h, rfl⟩
  | pagesRenewed h => exact ⟨.pagesRenewed h, rfl⟩
  | pagesBytes => exact ⟨.pagesBytes, rfl⟩
  | pagesIsShared => exact ⟨.pagesIsShared, rfl⟩
  | limitsDeclaring => exact ⟨.limitsDeclaring, rfl⟩
  | cancelNever => exact ⟨.cancelNever, rfl⟩
  | cancelPoll => exact ⟨.cancelPoll, rfl⟩


private theorem simpleReplies_noPool_handles {o : Option InputId} {σ σ' : ReplyState}
    {q : Cursor pureSignature}
    (hno : ∀ r ∈ q, Leap.EndStatement.noPoolSite r.site = true)
    (hq : SimpleReplies pureSessionProgram.closures o σ q σ') :
    σ'.handles = σ.handles := by
  induction q generalizing σ with
  | nil => cases hq; rfl
  | cons r qs ih =>
    cases hq with
    | cons hr hrest =>
      have h1 := (replyOK_noPool_handles (hs := σ.handles) (hno r List.mem_cons_self) hr).2
      have h2 := ih (fun x mem => hno x (List.mem_cons_of_mem _ mem)) hrest
      exact h2.trans h1

private theorem pooled_store_handles_eq {o : Option InputId} {used rest : Cursor pureSignature}
    {σ σ' : ReplyState} {s s' : parse.Input} {st : nbe.Store}
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.pooled_store s) used rest (st, s')) :
    σ'.handles = σ.handles := by
  have hno : (Twin.Body.Kernel.parse.Input.pooled_store s).ReadsWithin
      (fun site => Leap.EndStatement.noPoolSite site = true) := by reads_within
  obtain ⟨pre, hcur, hpre⟩ := hno.eval_consumed hrun
  cases List.append_cancel_right hcur
  exact simpleReplies_noPool_handles hpre hq

section FreezeReplay

private theorem exclusive_source {α : Type} (a : alloc.sync.Arc α) :
    verified_exclusive.arc_exclusive_mut a = .ok (a, id) := by
  unfold verified_exclusive.arc_exclusive_mut
  rw [alloc.sync.Arc.get_mut.eq_source]
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0, bind_ok]
  rfl

private theorem cursor_after {o : Option InputId} {α : Type} {q rest : Cursor pureSignature}
    {b : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : b.eval b.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨_, rfl⟩ := body_prefix _ _ run
  exact allReplies_suffix legal


private theorem append_to_empty {A : Type} {α : Type} {dst tail : alloc.vec.Vec α}
    (empty : dst.val = []) : alloc.vec.Vec.append A dst tail = .ok (tail, dst) := by
  unfold alloc.vec.Vec.append
  have fits : dst.val.length + tail.val.length ≤ Usize.max := by simp [empty]
  rw [dite_eq_left fits]
  congr 1
  apply Prod.ext
  · apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.from_val, empty, List.nil_append]
  · apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new] using empty.symm

private def appendBaseValues {α : Type} (values tail : alloc.vec.Vec α) (len : Usize)
    (back : alloc.vec.Vec α → alloc.vec.Vec α × Option (storage.Flat α)) :
    Result (storage.Base α × alloc.vec.Vec α) :=
  Std.bind (alloc.vec.Vec.append alloc.alloc.Global values tail) fun result =>
    let p := back result.1
    Result.ok (⟨p.1, len, p.2⟩, result.2)

private noncomputable def appendBaseBody (k : PureVecKind) (values tail : alloc.vec.Vec k.Elem)
    (len : Usize)
    (back : alloc.vec.Vec k.Elem → alloc.vec.Vec k.Elem × Option (storage.Flat k.Elem)) :
    Body pureSignature (storage.Base k.Elem × alloc.vec.Vec k.Elem) :=
  if _ : values.val.isEmpty = true then
    (Body.read (σ := pureSignature) (PureSite.vecCapacity k) tail).bind fun tailCap =>
      (Body.read (σ := pureSignature) (PureSite.vecCapacity k) values).bind fun valuesCap =>
        Body.lift (if (show Usize from tailCap) ≥ (show Usize from valuesCap) then
          let p := back tail
          Result.ok (⟨p.1, len, p.2⟩, values)
        else appendBaseValues values tail len back)
  else
    Body.lift (appendBaseValues values tail len back)

private theorem appendBaseBody_result {k : PureVecKind} {values tail : alloc.vec.Vec k.Elem}
    {len : Usize}
    {back : alloc.vec.Vec k.Elem → alloc.vec.Vec k.Elem × Option (storage.Flat k.Elem)}
    {q rest : Cursor pureSignature} {out : storage.Base k.Elem × alloc.vec.Vec k.Elem}
    (run : (appendBaseBody k values tail len back).eval
      (appendBaseBody k values tail len back).entry q = .ok (out, rest)) :
    appendBaseValues values tail len back = .ok out := by
  unfold appendBaseBody at run
  by_cases empty : values.val.isEmpty = true
  · replace run := (body_dite_pos empty).symm.trans run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨eq, _⟩ := body_lift_ok run
    have vals : values.val = [] := List.isEmpty_iff.mp empty
    have hEq : appendBaseValues values tail len back =
        Result.ok (⟨(back tail).1, len, (back tail).2⟩, values) := by
      unfold appendBaseValues
      rw [append_to_empty vals, bind_ok]
    simpa only [hEq, ite_self] using eq
  · exact (body_lift_ok ((body_dite_neg empty).symm.trans run)).1

private theorem base_append_normal {α : Type} (base : storage.Base α) (tail : alloc.vec.Vec α) :
    storage.Base.append base tail =
      match base.flat with
      | none =>
        appendBaseValues base.values tail (base.len.wrapping_add tail.len) (fun v => (v, none))
      | some flat1 =>
        appendBaseValues flat1.tail tail (base.len.wrapping_add tail.len)
          (fun v => (base.values, some { flat1 with tail := v })) := by
  unfold storage.Base.append
  cases hf : base.flat with
  | none =>
    simp only [bind_ok, lift, alloc.vec.Vec.is_empty, Aeneas.Std.uncurry_apply_pair]
    by_cases empty : base.values.val.isEmpty = true
    · rw [ite_eq_left empty]
      have vals : base.values.val = [] := List.isEmpty_iff.mp empty
      rw [appendBaseValues, append_to_empty vals, bind_ok]
      rw [alloc.vec.Vec.capacity.eq_source]
      simp [alloc.vec.Vec.capacity.source, core.mem.swap, bind_ok]
    · rw [ite_eq_right empty]
      rfl
  | some flat1 =>
    simp only [bind_ok, lift, alloc.vec.Vec.is_empty, Aeneas.Std.uncurry_apply_pair]
    by_cases empty : flat1.tail.val.isEmpty = true
    · rw [ite_eq_left empty]
      have vals : flat1.tail.val = [] := List.isEmpty_iff.mp empty
      rw [appendBaseValues, append_to_empty vals, bind_ok]
      rw [alloc.vec.Vec.capacity.eq_source]
      simp [alloc.vec.Vec.capacity.source, core.mem.swap, bind_ok]
    · rw [ite_eq_right empty]
      rfl

set_option hygiene false in
local macro "replay_base_append" kind:term " using " equation:ident : tactic => `(tactic| (
  dsimp only at run
  rw [$equation:ident] at run
  obtain ⟨len, hlen, run⟩ := body_bind_lift_ok run
  have hlen : base.len.wrapping_add tail.len = len := Result.ok_injective hlen
  subst len
  obtain ⟨dst, hdst, run⟩ := body_bind_lift_ok run
  rw [base_append_normal base tail]
  cases hf : base.flat with
  | none =>
    rw [hf] at hdst
    cases Result.ok_injective hdst
    obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
    have he : base.values.val.isEmpty = empty := Result.ok_injective hempty
    subst empty
    exact appendBaseBody_result (k := $kind) (q := q) run
  | some flat1 =>
    rw [hf] at hdst
    cases Result.ok_injective hdst
    obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
    have he : flat1.tail.val.isEmpty = empty := Result.ok_injective hempty
    subst empty
    exact appendBaseBody_result (k := $kind) (q := q) run))

set_option hygiene false in
local macro "replay_arena_freeze" kind:term " with " appendSource:ident " using " equation:ident : tactic =>
  `(tactic| (
    dsimp only at run
    rw [$equation:ident] at run
    obtain ⟨empty, hEmpty, run⟩ := body_bind_lift_ok run
    unfold verified_arena.Arena.freeze
    rw [hEmpty, bind_ok]
    by_cases h : empty = true
    · rw [ite_eq_left h]
      exact (body_lift_ok ((body_dite_pos h).symm.trans run)).1
    rw [ite_eq_right h]
    replace run := (body_dite_neg h).symm.trans run
    by_cases privateBase : a.private = true
    · rw [ite_eq_left privateBase]
      exact (body_lift_ok ((body_dite_pos privateBase).symm.trans run)).1
    rw [ite_eq_right privateBase]
    replace run := (body_dite_neg privateBase).symm.trans run
    by_cases leased : a.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨view, _, borrow, run⟩ := body_bind_ok run
    have borrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer $kind legal borrow
    have hview := Result.ok_injective (borrowed.symm.trans (exclusive_source a.base))
    subst view
    obtain ⟨append, _, happend, run⟩ := body_bind_ok run
    have eq := $appendSource:ident happend
    dsimp only at eq
    rw [exclusive_source a.base, bind_ok]
    change ((storage.Base.append a.base a.tail) >>= _) = .ok out
    rw [eq, bind_tc_ok]
    exact (body_lift_ok run).1))

private theorem base_append_level_src {base : storage.Base (level_ast.Univ)}
    {tail : alloc.vec.Vec (level_ast.Univ)} {q rest : Cursor pureSignature}
    {out : storage.Base (level_ast.Univ) × alloc.vec.Vec (level_ast.Univ)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Twin.Bodies.L000_11 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .level using Twin.Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body

private theorem arena_freeze_level_src {o : Option InputId} {a : verified_arena.Arena (level_ast.Univ)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (level_ast.Univ)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Twin.Bodies.L000_11 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .levelBase with base_append_level_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body

private theorem free_tail_loop_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : scope_backend.Storage} {start stop i : Usize}
    (flat : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.scope_backend.Storage.flush_free_tail_loop s start stop i
      b.eval b.entry q = .ok (out, rest)) :
    scope_backend.Storage.flush_free_tail_loop s start stop i = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.scope_backend.Storage.flush_free_tail_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : scope_backend.Storage × Usize × Usize × Usize) qc result _ =>
      FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord args.1.packed.base →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      scope_backend.Storage.flush_free_tail_loop args.1 args.2.1 args.2.2.1 args.2.2.2 = .ok result)
    _ ?_ () (s, start, stop, i) q out rest run flat legal
  intro _ args calls ih startCursor result tail run hf legal
  obtain ⟨inp, lower, upper, index⟩ := args
  dsimp only at run ⊢
  rw [scope_backend.Storage.flush_free_tail_loop]
  by_cases inside : index < upper
  · replace run := (evalWith_dite_pos inside).symm.trans run
    obtain ⟨node, mid, read, run⟩ := bind_body_ok run
    have readSource : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.packed index = .ok node :=
      Leap.Host.Accessors.arena_index_transfer .PackedNode (a := inp.packed) (i := index) hf legal read
    obtain ⟨front, eq⟩ := body_prefix _ _ read
    have afterRead : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      rw [eq] at legal
      exact allReplies_suffix legal
    obtain ⟨bound, free, run⟩ := bind_lift_ok run
    obtain ⟨arena, arenaCall, run⟩ := bind_lift_ok run
    obtain ⟨next, nextCall, run⟩ := bind_lift_ok run
    have recursive := ih () _ _ _ _ (MBody.evalWith_call_ok run) hf afterRead
    rw [ite_eq_left inside, readSource, bind_ok, free, bind_ok]
    change (do
      let storage ← _
      let next ← lift (index.wrapping_add 1#usize)
      scope_backend.Storage.flush_free_tail_loop { inp with free_bounds := storage } lower upper next) =
        .ok result
    simp only [arenaCall, nextCall, bind_tc_ok]
    exact recursive
  · replace run := (evalWith_dite_neg inside).symm.trans run
    exact (by simpa only [inside, ↓reduceIte] using (MBody.evalWith_lift_ok run).1)


private theorem free_tail_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : scope_backend.Storage}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.scope_backend.Storage.flush_free_tail s
      b.eval b.entry q = .ok (out, rest)) :
    scope_backend.Storage.flush_free_tail s = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.scope_backend.Storage.flush_free_tail.eq_body] at run
  obtain ⟨empty, hEmpty, run⟩ := body_bind_lift_ok run
  unfold scope_backend.Storage.flush_free_tail
  rw [hEmpty, bind_ok]
  by_cases h : empty = true
  · rw [ite_eq_left h]
    exact (body_lift_ok ((body_dite_pos h).symm.trans run)).1
  · rw [ite_eq_right h]
    replace run := (body_dite_neg h).symm.trans run
    obtain ⟨_, len, run⟩ := body_bind_lift_ok run
    obtain ⟨_, bound, run⟩ := body_bind_lift_ok run
    obtain ⟨_, minRun, run⟩ := body_bind_lift_ok run
    obtain ⟨flushed, _, hflush, run⟩ := body_bind_ok run
    have same := free_tail_loop_src packed legal hflush
    simp only [len, bound, minRun, bind_ok]
    rw [same, bind_ok]
    exact (body_lift_ok run).1

private theorem universes_freeze_src {o : Option InputId} {q rest : Cursor pureSignature}
    {u out : term.Universes}
    (map : ∀ fm, u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Universes.freeze u
      b.eval b.entry q = .ok (out, rest)) :
    term.Universes.freeze u = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Universes.freeze.eq_body] at run
  unfold term.Universes.freeze
  obtain ⟨frozen, _, arena, run⟩ := body_bind_ok run
  rw [arena_freeze_level_src legal arena, bind_ok]
  have legal := cursor_after legal arena
  rcases frozen with ⟨ready, levelsOut⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨mapOut, _, interner, run⟩ := body_bind_ok run
  rw [Leap.Host.Transfer.verified_interner.Interner.freeze.i1455831908_src map legal interner, bind_ok]
  exact (body_lift_ok run).1

private theorem base_append_packed_src {base : storage.Base (scope_backend.PackedNode)}
    {tail : alloc.vec.Vec (scope_backend.PackedNode)} {q rest : Cursor pureSignature}
    {out : storage.Base (scope_backend.PackedNode) × alloc.vec.Vec (scope_backend.PackedNode)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i2092928578.LeapRefinement.Host.Twin.Bodies.L002_6 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .packed using Twin.Body.Kernel.storage.Base.append.i2092928578.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem arena_freeze_packed_src {o : Option InputId} {a : verified_arena.Arena (scope_backend.PackedNode)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (scope_backend.PackedNode)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i3142323339.LeapRefinement.Host.Twin.Bodies.L002_6 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .packedBase with base_append_packed_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i3142323339.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem base_append_pair_src {base : storage.Base (Array U32 2#usize)}
    {tail : alloc.vec.Vec (Array U32 2#usize)} {q rest : Cursor pureSignature}
    {out : storage.Base (Array U32 2#usize) × alloc.vec.Vec (Array U32 2#usize)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i4136462744.LeapRefinement.Host.Twin.Bodies.L000_8 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .pair using Twin.Body.Kernel.storage.Base.append.i4136462744.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body

private theorem arena_freeze_pair_src {o : Option InputId} {a : verified_arena.Arena (Array U32 2#usize)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (Array U32 2#usize)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i1212831201.LeapRefinement.Host.Twin.Bodies.L000_8 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .pairBase with base_append_pair_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i1212831201.LeapRefinement.Host.Twin.Bodies.L000_8.eq_body

private theorem base_append_level_args_src {base : storage.Base (U32)}
    {tail : alloc.vec.Vec (U32)} {q rest : Cursor pureSignature}
    {out : storage.Base (U32) × alloc.vec.Vec (U32)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1315402836.LeapRefinement.Host.Twin.Bodies.L002_6 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .levelArgs using Twin.Body.Kernel.storage.Base.append.i1315402836.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem arena_freeze_level_args_src {o : Option InputId} {a : verified_arena.Arena (U32)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (U32)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i82244405.LeapRefinement.Host.Twin.Bodies.L002_6 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .levelArgsBase with base_append_level_args_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i82244405.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem base_append_wide_masks_src {base : storage.Base (U64)}
    {tail : alloc.vec.Vec (U64)} {q rest : Cursor pureSignature}
    {out : storage.Base (U64) × alloc.vec.Vec (U64)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i590386116.LeapRefinement.Host.Twin.Bodies.L002_6 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .wideMasks using Twin.Body.Kernel.storage.Base.append.i590386116.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem arena_freeze_wide_masks_src {o : Option InputId} {a : verified_arena.Arena (U64)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (U64)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i3878722405.LeapRefinement.Host.Twin.Bodies.L002_6 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .wideMasksBase with base_append_wide_masks_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i3878722405.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem base_append_nats_src {base : storage.Base (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {tail : alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint)} {q rest : Cursor pureSignature}
    {out : storage.Base (alloc.sync.Arc num_bigint.biguint.BigUint) × alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i3149401678.LeapRefinement.Host.Twin.Bodies.L002_6 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .nats using Twin.Body.Kernel.storage.Base.append.i3149401678.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem arena_freeze_nats_src {o : Option InputId} {a : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i3901739823.LeapRefinement.Host.Twin.Bodies.L002_6 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .natsBase with base_append_nats_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i3901739823.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem base_append_strs_src {base : storage.Base (alloc.sync.Arc String)}
    {tail : alloc.vec.Vec (alloc.sync.Arc String)} {q rest : Cursor pureSignature}
    {out : storage.Base (alloc.sync.Arc String) × alloc.vec.Vec (alloc.sync.Arc String)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i3031011712.LeapRefinement.Host.Twin.Bodies.L002_6 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .strs using Twin.Body.Kernel.storage.Base.append.i3031011712.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private theorem arena_freeze_strs_src {o : Option InputId} {a : verified_arena.Arena (alloc.sync.Arc String)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (alloc.sync.Arc String)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i303975177.LeapRefinement.Host.Twin.Bodies.L002_6 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .strsBase with base_append_strs_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i303975177.LeapRefinement.Host.Twin.Bodies.L002_6.eq_body

private noncomputable abbrev scopeFreezeTail (s : scope_backend.Storage) (packedReady : Bool) :
    Result (verified_arena.Arena (Array U32 2#usize) × verified_arena.Arena U32 ×
      verified_arena.Arena U64 × verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint) ×
      verified_arena.Arena (alloc.sync.Arc String) × verified_arena.Arena (Array U32 2#usize) ×
      scope_backend.TermHints × Bool) :=
  if packedReady
  then
    do
    let (b4, a7) ← verified_arena.Arena.freeze s.extra
    if b4
    then
      let (b5, a8) ← verified_arena.Arena.freeze s.level_args
      if b5
      then
        let (b6, a9) ← verified_arena.Arena.freeze s.wide_masks
        if b6
        then
          let (b7, a10) ← verified_arena.Arena.freeze s.nats
          if b7
          then
            let (b8, a11) ← verified_arena.Arena.freeze s.strs
            if b8
            then
              let (b9, a12) ←
                verified_arena.Arena.freeze s.free_bounds
              if b9
              then
                let (b10, i) ←
                  verified_interner.Interner.freeze
                    U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash
                    core.marker.CopyU32 core.clone.CloneU32
                    PairU32U32.Insts.Leap_kernelStoragePageRecord
                    s.hints.heads
                if b10
                then
                  let (ok2, i1) ←
                    verified_interner.Interner.freeze
                      U32.Insts.CoreHashHash core.cmp.EqU32
                      U32.Insts.Leap_kernelStorageStableHash
                      core.marker.CopyU32 core.clone.CloneU32
                      PairU32U32.Insts.Leap_kernelStoragePageRecord
                      s.hints.previous
                  Result.ok (a7, a8, a9, a10, a11, a12,
                    { s.hints with heads := i, previous := i1 },
                    ok2)
                else
                  Result.ok (a7, a8, a9, a10, a11, a12,
                    { s.hints with heads := i }, false)
              else Result.ok (a7, a8, a9, a10, a11, a12, s.hints, false)
            else
              Result.ok (a7, a8, a9, a10, a11, s.free_bounds, s.hints,
                false)
          else
            Result.ok (a7, a8, a9, a10, s.strs, s.free_bounds,
              s.hints, false)
        else
          Result.ok (a7, a8, a9, s.nats, s.strs, s.free_bounds,
            s.hints, false)
      else
        Result.ok (a7, a8, s.wide_masks, s.nats, s.strs,
          s.free_bounds, s.hints, false)
    else
      Result.ok (a7, s.level_args, s.wide_masks, s.nats,
        s.strs, s.free_bounds, s.hints, false)
  else
    Result.ok (s.extra, s.level_args, s.wide_masks, s.nats,
      s.strs, s.free_bounds, s.hints, false)


set_option hygiene false in
local macro "replay_leased" : tactic => `(tactic| (
  obtain ⟨leased, hleased, run⟩ := body_bind_lift_ok run
  rw [hleased, bind_ok]
  by_cases held : leased = true
  · rw [ite_eq_left held]
    exact (body_lift_ok ((body_dite_pos held).symm.trans run)).1
  rw [ite_eq_right held]
  replace run := (body_dite_neg held).symm.trans run))

set_option hygiene false in
local macro "replay_scope_freeze_packed" transfer:term : tactic => `(tactic| (
  obtain ⟨frozen, _, freeze, run⟩ := body_bind_ok run
  have same := $transfer legal freeze
  have legal := cursor_after legal freeze
  obtain ⟨flag, arena⟩ := frozen
  simp only [same, bind_ok, Aeneas.Std.uncurry_apply_pair]
  by_cases ready : flag = true
  case neg =>
    rw [ite_eq_right ready]
    exact (body_lift_ok ((body_dite_neg ready).symm.trans run)).1
  rw [ite_eq_left ready]
  replace run := (body_dite_pos ready).symm.trans run))

theorem scope_freeze_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s : scope_backend.Storage} {out : Bool × scope_backend.Storage}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.scope_backend.Storage.freeze s
      b.eval b.entry q = .ok (out, rest)) :
    scope_backend.Storage.freeze s = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.scope_backend.Storage.freeze.eq_body] at run
  unfold scope_backend.Storage.freeze
  replay_leased
  replay_leased
  replay_leased
  obtain ⟨s', _, flush, run⟩ := body_bind_ok run
  have flushed := free_tail_src packed legal flush
  rw [flushed, bind_ok]
  have legal := cursor_after legal flush
  obtain ⟨packedOut, _, packedFreeze, run⟩ := body_bind_ok run
  rw [arena_freeze_packed_src legal packedFreeze, bind_ok]
  have legal := cursor_after legal packedFreeze
  obtain ⟨ready, arena⟩ := packedOut
  obtain ⟨tailOut, _, run, ret⟩ := body_bind_ok run
  have tail : scopeFreezeTail s' ready = .ok tailOut := by
    unfold scopeFreezeTail
    by_cases hasPacked : ready = true
    · rw [ite_eq_left hasPacked]
      replace run := (body_dite_pos hasPacked).symm.trans run
      replay_scope_freeze_packed arena_freeze_pair_src
      replay_scope_freeze_packed arena_freeze_level_args_src
      replay_scope_freeze_packed arena_freeze_wide_masks_src
      replay_scope_freeze_packed arena_freeze_nats_src
      replay_scope_freeze_packed arena_freeze_strs_src
      replay_scope_freeze_packed arena_freeze_pair_src
      replay_scope_freeze_packed Leap.Host.Transfer.verified_interner.Interner.freeze.i1696678116_src
      obtain ⟨last, _, hz, run⟩ := body_bind_ok run
      rw [Leap.Host.Transfer.verified_interner.Interner.freeze.i1696678116_src legal hz, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right hasPacked]
      exact (body_lift_ok ((body_dite_neg hasPacked).symm.trans run)).1
  change (scopeFreezeTail s' ready >>= _) = .ok out
  rw [tail, bind_tc_ok]
  exact (body_lift_ok ret).1


private theorem terms_freeze_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {out : term.Terms}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (levelMap : LevelMapBaseOK s.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Terms.freeze s.t
      b.eval b.entry q = .ok (out, rest)) :
    term.Terms.freeze s.t = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Terms.freeze.eq_body] at run
  unfold term.Terms.freeze
  obtain ⟨frozen, _, froz, run⟩ := body_bind_ok run
  rw [scope_freeze_src packed legal froz, bind_ok]
  have legal := cursor_after legal froz
  rcases frozen with ⟨ready, scope⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨universes, _, h, run⟩ := body_bind_ok run
  rw [universes_freeze_src levelMap legal h, bind_ok]
  exact (body_lift_ok run).1

private theorem base_append_name_src {base : storage.Base (alloc.sync.Arc Str)}
    {tail : alloc.vec.Vec (alloc.sync.Arc Str)} {q rest : Cursor pureSignature}
    {out : storage.Base (alloc.sync.Arc Str) × alloc.vec.Vec (alloc.sync.Arc Str)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_0 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .name using Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem arena_freeze_name_src {o : Option InputId} {a : verified_arena.Arena (alloc.sync.Arc Str)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_0 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .nameBase with base_append_name_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem base_append_name_key_src {base : storage.Base (env.NameKey)}
    {tail : alloc.vec.Vec (env.NameKey)} {q rest : Cursor pureSignature}
    {out : storage.Base (env.NameKey) × alloc.vec.Vec (env.NameKey)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_0 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .nameKey using Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem arena_freeze_name_key_src {o : Option InputId} {a : verified_arena.Arena (env.NameKey)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (env.NameKey)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_0 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze .nameKeyBase with base_append_name_key_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body


private theorem arc_exclusive_mut_name_snap_src {o : Option InputId}
    {a : alloc.sync.Arc (storage.Base (alloc.sync.Arc Str))}
    {q rest : Cursor pureSignature}
    {r : storage.Base (alloc.sync.Arc Str) ×
      (storage.Base (alloc.sync.Arc Str) → alloc.sync.Arc (storage.Base (alloc.sync.Arc Str)))}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i2684689018.LeapRefinement.Host.Twin.Bodies.L000_1 a).eval
      (Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i2684689018.LeapRefinement.Host.Twin.Bodies.L000_1 a).entry q =
      .ok (r, rest)) :
    verified_exclusive.arc_exclusive_mut a = .ok r := by
  rw [Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i2684689018.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at h
  obtain ⟨⟨ro, back⟩, _, hr, h⟩ := body_bind_ok h
  obtain ⟨_, hqe⟩ := body_read_ok hr
  obtain ⟨_, _, hok⟩ := hq _ (by rw [hqe]; exact List.mem_cons_self ..)
  have hv := (body_lift_ok h).1
  unfold verified_exclusive.arc_exclusive_mut
  rw [alloc.sync.Arc.get_mut.eq_source]
  unfold alloc.sync.Arc.get_mut.source
  cases hok with
  | arcGetMut hsome _ =>
    cases ro with
    | none => simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv
    | some y =>
      obtain ⟨rfl, hback⟩ := hsome y rfl
      simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv ⊢
      rw [← hv]
      congr 1
      funext t1
      exact (hback t1).symm

private theorem arc_exclusive_mut_name_key_snap_src {o : Option InputId}
    {a : alloc.sync.Arc (storage.Base env.NameKey)}
    {q rest : Cursor pureSignature}
    {r : storage.Base env.NameKey ×
      (storage.Base env.NameKey → alloc.sync.Arc (storage.Base env.NameKey))}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i1753519259.LeapRefinement.Host.Twin.Bodies.L000_1 a).eval
      (Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i1753519259.LeapRefinement.Host.Twin.Bodies.L000_1 a).entry q =
      .ok (r, rest)) :
    verified_exclusive.arc_exclusive_mut a = .ok r := by
  rw [Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.i1753519259.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at h
  obtain ⟨⟨ro, back⟩, _, hr, h⟩ := body_bind_ok h
  obtain ⟨_, hqe⟩ := body_read_ok hr
  obtain ⟨_, _, hok⟩ := hq _ (by rw [hqe]; exact List.mem_cons_self ..)
  have hv := (body_lift_ok h).1
  unfold verified_exclusive.arc_exclusive_mut
  rw [alloc.sync.Arc.get_mut.eq_source]
  unfold alloc.sync.Arc.get_mut.source
  cases hok with
  | arcGetMut hsome _ =>
    cases ro with
    | none => simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv
    | some y =>
      obtain ⟨rfl, hback⟩ := hsome y rfl
      simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv ⊢
      rw [← hv]
      congr 1
      funext t1
      exact (hback t1).symm

private theorem base_append_name_snap_src {base : storage.Base (alloc.sync.Arc Str)}
    {tail : alloc.vec.Vec (alloc.sync.Arc Str)} {q rest : Cursor pureSignature}
    {out : storage.Base (alloc.sync.Arc Str) × alloc.vec.Vec (alloc.sync.Arc Str)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_1 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .name using Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem arena_freeze_name_snap_src {o : Option InputId} {a : verified_arena.Arena (alloc.sync.Arc Str)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_1 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  obtain ⟨empty, hEmpty, run⟩ := body_bind_lift_ok run
  unfold verified_arena.Arena.freeze
  rw [hEmpty, bind_ok]
  by_cases h : empty = true
  · rw [ite_eq_left h]
    exact (body_lift_ok ((body_dite_pos h).symm.trans run)).1
  rw [ite_eq_right h]
  replace run := (body_dite_neg h).symm.trans run
  by_cases privateBase : a.private = true
  · rw [ite_eq_left privateBase]
    exact (body_lift_ok ((body_dite_pos privateBase).symm.trans run)).1
  rw [ite_eq_right privateBase]
  replace run := (body_dite_neg privateBase).symm.trans run
  by_cases leased : a.leases > 0#usize
  · rw [ite_eq_left leased]
    exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
  rw [ite_eq_right leased]
  replace run := (body_dite_neg leased).symm.trans run
  obtain ⟨view, _, borrow, run⟩ := body_bind_ok run
  have borrowed := arc_exclusive_mut_name_snap_src legal borrow
  have hview := Result.ok_injective (borrowed.symm.trans (exclusive_source a.base))
  subst view
  obtain ⟨append, _, happend, run⟩ := body_bind_ok run
  have eq := base_append_name_snap_src happend
  dsimp only at eq
  rw [exclusive_source a.base, bind_ok]
  change ((storage.Base.append a.base a.tail) >>= _) = .ok out
  rw [eq, bind_tc_ok]
  exact (body_lift_ok run).1

private theorem base_append_name_key_snap_src {base : storage.Base env.NameKey}
    {tail : alloc.vec.Vec env.NameKey} {q rest : Cursor pureSignature}
    {out : storage.Base env.NameKey × alloc.vec.Vec env.NameKey}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_1 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append .nameKey using Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem arena_freeze_name_key_snap_src {o : Option InputId} {a : verified_arena.Arena env.NameKey}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena env.NameKey}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_1 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at run
  obtain ⟨empty, hEmpty, run⟩ := body_bind_lift_ok run
  unfold verified_arena.Arena.freeze
  rw [hEmpty, bind_ok]
  by_cases h : empty = true
  · rw [ite_eq_left h]
    exact (body_lift_ok ((body_dite_pos h).symm.trans run)).1
  rw [ite_eq_right h]
  replace run := (body_dite_neg h).symm.trans run
  by_cases privateBase : a.private = true
  · rw [ite_eq_left privateBase]
    exact (body_lift_ok ((body_dite_pos privateBase).symm.trans run)).1
  rw [ite_eq_right privateBase]
  replace run := (body_dite_neg privateBase).symm.trans run
  by_cases leased : a.leases > 0#usize
  · rw [ite_eq_left leased]
    exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
  rw [ite_eq_right leased]
  replace run := (body_dite_neg leased).symm.trans run
  obtain ⟨view, _, borrow, run⟩ := body_bind_ok run
  have borrowed := arc_exclusive_mut_name_key_snap_src legal borrow
  have hview := Result.ok_injective (borrowed.symm.trans (exclusive_source a.base))
  subst view
  obtain ⟨append, _, happend, run⟩ := body_bind_ok run
  have eq := base_append_name_key_snap_src happend
  dsimp only at eq
  rw [exclusive_source a.base, bind_ok]
  change ((storage.Base.append a.base a.tail) >>= _) = .ok out
  rw [eq, bind_tc_ok]
  exact (body_lift_ok run).1

private theorem snapshot_for_checking_src {o : Option InputId} {q rest : Cursor pureSignature}
    {ev : env.Environment}
    {out : (alloc.sync.Arc env.Environment × env.SnapshotLease) × env.Environment}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.env.Environment.snapshot_for_checking ev
      b.eval b.entry q = .ok (out, rest)) :
    env.Environment.snapshot_for_checking ev = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.snapshot_for_checking.eq_body] at run
  unfold env.Environment.snapshot_for_checking
  obtain ⟨⟨b, a⟩, _, freezeN, run⟩ := body_bind_ok run
  rw [arena_freeze_name_snap_src legal freezeN, bind_ok]
  have legal := cursor_after legal freezeN
  obtain ⟨_, hOK1, run⟩ := body_bind_lift_ok run
  change (massert (b = true) >>= _) = .ok out
  rw [hOK1, bind_tc_ok]
  obtain ⟨⟨b1, a1⟩, _, freezeK, run⟩ := body_bind_ok run
  rw [arena_freeze_name_key_snap_src legal freezeK, bind_ok]
  exact (body_lift_ok run).1

end FreezeReplay

/-! ### Dispatch batch physical and handle-registration frame -/

private theorem dispatch_vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem uscalar_wrapping_add_one_val (u : Usize) (hlt : u.val < Usize.max) :
    (u.wrapping_add 1#usize).val = u.val + 1 := by
  have hmax : Usize.max + 1 = 2 ^ System.Platform.numBits := by
    simp [Usize.max, Usize.numBits]
  have hlt2 : u.bv.toNat + 1 < 2 ^ System.Platform.numBits := by
    change u.bv.toNat < Usize.max at hlt
    omega
  unfold Usize.wrapping_add UScalar.wrapping_add
  simp only [UScalar.val, UScalarTy.numBits, BitVec.toNat_add]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  rw [h1]
  exact Nat.mod_eq_of_lt hlt2

private theorem arena_freeze_flat_meta {α : Type} {a a' : verified_arena.Arena α}
    (h : verified_arena.Arena.freeze a = .ok (true, a')) :
    a'.leases = a.leases ∧
    a'.base.flat.isNone = a.base.flat.isNone ∧
    (∀ fl, a'.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, a.base.flat = some fl0 ∧ fl0.pages = some pg) := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  by_cases hemp : b = true
  · rw [ite_eq_left hemp] at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨rfl, rfl, fun fl hfl pg hpg => ⟨fl, hfl, hpg⟩⟩
  · rw [ite_eq_right hemp] at h
    by_cases hpriv : a.private = true
    · rw [ite_eq_left hpriv] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · rw [ite_eq_right hpriv] at h
      by_cases hlease : a.leases > 0#usize
      · rw [ite_eq_left hlease] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      · rw [ite_eq_right hlease] at h
        obtain ⟨⟨base0, back⟩, hmut, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_eq hmut
        obtain ⟨⟨base1, v⟩, happ, h⟩ := bind_eq_ok h
        have ha' : a' = { a with base := back base1, tail := v } :=
          (Prod.mk.inj (Result.ok_injective h)).2.symm
        subst ha'
        have hbaseEq : back base1 = base1 := hback base1
        have happ' := happ
        rw [base_append_normal] at happ'
        cases hf : a.base.flat with
        | none =>
          rw [hf] at happ'
          unfold appendBaseValues at happ'
          obtain ⟨res, _, happ'⟩ := bind_eq_ok happ'
          cases (Prod.mk.inj (Result.ok_injective happ')).1
          refine ⟨rfl, ?_, ?_⟩
          · dsimp only
            rw [hbaseEq]
          · intro fl hfl
            dsimp only at hfl
            rw [hbaseEq] at hfl
            cases hfl
        | some fl0 =>
          rw [hf] at happ'
          unfold appendBaseValues at happ'
          obtain ⟨res, _, happ'⟩ := bind_eq_ok happ'
          cases (Prod.mk.inj (Result.ok_injective happ')).1
          refine ⟨rfl, ?_, ?_⟩
          · dsimp only
            rw [hbaseEq]
            simp
          · intro fl hfl pg hpg
            dsimp only at hfl
            rw [hbaseEq] at hfl
            have hfl0 : fl = { fl0 with tail := res.1 } := (Option.some.inj hfl).symm
            subst hfl0
            exact ⟨fl0, rfl, hpg⟩

private theorem arena_fork_leased_meta {α : Type} [ArenaRecord α]
    {a child owner : verified_arena.Arena α} {lease : verified_arena.ArenaLease}
    (hwf : ArenaWF a)
    (h : verified_arena.Arena.fork_leased a = .ok ((child, lease), owner)) :
    ArenaWF child ∧ ArenaWF owner ∧
    arenaVals child = arenaVals a ∧ arenaVals owner = arenaVals a ∧
    owner = { a with leases := a.leases.wrapping_add 1#usize } ∧
    a.leases.val < Usize.max ∧
    (a.leases.wrapping_add 1#usize).val = a.leases.val + 1 := by
  unfold verified_arena.Arena.fork_leased at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  obtain ⟨u1, hu1, h⟩ := bind_eq_ok h
  cases u1
  have hTail : a.tail.val = [] := List.eq_nil_of_length_eq_zero (by simpa using massert_ok hu1)
  obtain ⟨u2, _, h⟩ := bind_eq_ok h
  cases u2
  obtain ⟨u3, hu3, h⟩ := bind_eq_ok h
  cases u3
  have hLt : a.leases.val < Usize.max := by
    have hlt := massert_ok hu3
    simpa [core.num.Usize.MAX, Usize.max] using hlt
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  have hAdd := uscalar_wrapping_add_one_val a.leases hLt
  let ch : verified_arena.Arena α :=
    { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize }
  let ow : verified_arena.Arena α := { a with leases := a.leases.wrapping_add 1#usize }
  have hChildLen : arenaLen ch = arenaLen a := by
    simp [ch, arenaLen, alloc.vec.Vec.new, hTail]
  have hChildCell : ∀ i, arenaCell ch i = arenaCell a i := by
    intro i
    have htry : ∀ x : Usize, verified_arena.Arena.try_get ArenaRecord.record ch x =
        verified_arena.Arena.try_get ArenaRecord.record a x := by
      intro x
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail
      simp only [ch, lift, alloc.sync.Arc.deref, bind_ok]
      congr 1; funext o; cases o with
      | some _ => rfl
      | none =>
        simp [core.slice.Slice.get, alloc.vec.Vec.new, alloc.vec.Vec.deref, hTail]
    unfold arenaCell
    split
    · rename_i hi
      have hlt : i < 2 ^ UScalarTy.Usize.numBits := by
        have hmax : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
          simp [Usize.max, UScalarTy.numBits, Usize.numBits]
        omega
      dsimp only
      have hfun := htry (Usize.ofNatCore i hlt)
      generalize verified_arena.Arena.try_get ArenaRecord.record ch (Usize.ofNatCore i hlt) = r1 at hfun ⊢
      subst hfun; rfl
    · rfl
  have hChildWF : ArenaWF ch :=
    ⟨fun i hi => by rw [hChildCell]; exact hwf.cells i (hChildLen ▸ hi),
     fun i hi => by rw [hChildCell]; exact hwf.past i (hChildLen ▸ hi),
     hwf.base, by rw [hChildLen]; exact hwf.bounded⟩
  have hOwnerWF : ArenaWF ow :=
    ⟨hwf.cells, hwf.past, hwf.base, hwf.bounded⟩
  have hChildVals : arenaVals ch = arenaVals a :=
    Layered.Check.arenaVals_eq_of_cells hwf hChildWF hChildCell
  have hOwnerVals : arenaVals ow = arenaVals a := rfl
  exact ⟨hChildWF, hOwnerWF, hChildVals, hOwnerVals, rfl, hLt, hAdd⟩

private theorem interner_fork_leased_meta {K V : Type}
    (hash : core.hash.Hash K) (eq : core.cmp.Eq K)
    (sh : storage.StableHash K) (cl : core.clone.Clone K)
    {m child owner : verified_interner.Interner K V} {lease : verified_interner.InternerLease}
    (h : verified_interner.Interner.fork_leased hash eq sh cl m = .ok ((child, lease), owner)) :
    owner = { m with leases := m.leases.wrapping_add 1#usize } ∧
    child.base = m.base ∧
    (m.leases.wrapping_add 1#usize).val = m.leases.val + 1 := by
  unfold verified_interner.Interner.fork_leased at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨u3, hu3, h⟩ := bind_eq_ok h
  cases u3
  have hLt : m.leases.val < Usize.max := by
    have hlt := massert_ok hu3
    simpa [core.num.Usize.MAX, Usize.max] using hlt
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨hm, _, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  exact ⟨rfl, rfl, uscalar_wrapping_add_one_val m.leases hLt⟩

private theorem mapLedger_hold_empty {ml ml' : env.MapLedger} {lbl : U64}
    (hemp : ml.holders.val = [])
    (h : env.MapLedger.hold ml = .ok (lbl, ml')) :
    ml'.holders.val = [(lbl, 1#usize)] := by
  unfold env.MapLedger.hold at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoNone : o = none := by
    unfold env.MapLedger.entry at ho
    rw [env.MapLedger.entry_loop.eq_1] at ho
    have hlen : ml.holders.len = 0#usize := by
      apply UScalar.eq_of_val_eq
      change ml.holders.val.length = 0
      rw [hemp]; rfl
    simp [hlen] at ho
    exact ho.symm
  subst o
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hpush := dispatch_vec_push_val hv
  simpa [hemp] using hpush

private theorem entries_cloned_loop1_spec :
    ∀ (xs : List (U32 × U32)) (acc out : alloc.vec.Vec (U32 × U32)),
      storage.producer.Map.entries_cloned_loop1 core.clone.CloneU32 core.clone.CloneU32 ⟨xs⟩ acc = .ok out →
      out.val = acc.val ++ xs := by
  intro xs
  induction xs with
  | nil =>
    intro acc out h
    rw [storage.producer.Map.entries_cloned_loop1.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok] at h
    cases Result.ok_injective h
    simp
  | cons p ps ih =>
    intro acc out h
    rw [storage.producer.Map.entries_cloned_loop1.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok, core.clone.CloneU32] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    have hval : acc1.val = acc.val ++ [p] := dispatch_vec_push_val hpush
    have hrec := ih acc1 out h
    rw [hrec, hval, List.append_assoc]
    rfl

private theorem entries_loop0_empty_tail {m : verified_interner.Interner U32 U32}
    (htail : m.tail.contents.entries = []) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × U32)) (acc out : alloc.vec.Vec (U32 × U32)),
      verified_interner.Interner.entries_loop0 U32.Insts.CoreHashHash core.cmp.EqU32 iter m acc = .ok out →
      out.val = acc.val ++ iter.val := by
  intro iter acc out run
  let Post (f : alloc.vec.into_iter.IntoIter (U32 × U32) → alloc.vec.Vec (U32 × U32) →
      Result (alloc.vec.Vec (U32 × U32))) :=
    ∀ it a r, f it a = .ok r → r.val = a.val ++ it.val
  have replay : Post (fun it a => verified_interner.Interner.entries_loop0 U32.Insts.CoreHashHash core.cmp.EqU32 it m a) := by
    refine verified_interner.Interner.entries_loop0.fixpoint_induct (motive := Post) _ _ _ ?_ ?_
    · unfold Post; admissible_ok_imp
    · intro _ ih it a r h
      obtain ⟨⟨item, next⟩, hnext, h⟩ := bind_eq_ok h
      unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
      split at hnext
      · rename_i hval
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases Result.ok_injective h
        simp [hval]
      · rename_i p ps hval
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        obtain ⟨present, hpres, h⟩ := bind_eq_ok h
        have hfalse : present = false := by
          simp [std.collections.hash.map.HashMap.contains_key, KernelModel.FiniteMap.search, htail] at hpres
          exact hpres
        subst present
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a1, hpush, h⟩ := bind_eq_ok h
        have ha1 : a1.val = a.val ++ [p] := dispatch_vec_push_val hpush
        have hrec := ih _ _ _ h
        rw [hrec, ha1, List.append_assoc]
        simp [hval]
  exact replay iter acc out run

private theorem finiteMap_search_u32 (k : U32) (xs : List (U32 × U32)) :
    KernelModel.FiniteMap.search (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 k xs =
      Result.ok (xs.find? (fun p => decide (p.1 = k))) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [KernelModel.FiniteMap.search, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      core.cmp.EqU32, core.cmp.PartialEqU32, liftFun2, core.cmp.impls.PartialEqU32.eq,
      bind_ok, List.find?]
    by_cases hpk : p.1 = k
    · subst hpk; simp
    · simp [hpk, ih]

private theorem list_find?_of_nodup_mem {α β : Type} [DecidableEq α]
    {xs : List (α × β)} (hnodup : (xs.map Prod.fst).Nodup) {e : α × β} (hmem : e ∈ xs) :
    xs.find? (fun p => decide (p.1 = e.1)) = some e := by
  induction xs with
  | nil => cases hmem
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [List.find?]
    · have hne : p.1 ≠ e.1 := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htail)
      simp [List.find?, hne, ih hnodup.2 htail]

private theorem hintEntries_of_empty_tail {m : verified_interner.Interner U32 U32}
    (hflat : m.base.flat = none) (htail : m.tail.contents.entries = [])
    {v : alloc.vec.Vec (U32 × U32)}
    (h : verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m = .ok v) :
    (v.val.map (·.1)).Nodup ∧ ∀ e ∈ v.val, Layered.Check.hintGet m e.1 = Result.ok (some e.2) := by
  have tailOrder : KernelModel.mapOrder m.tail = [] :=
    List.perm_nil.mp (htail ▸ KernelModel.mapOrder_perm m.tail)
  have tailLoop (acc : alloc.vec.Vec (U32 × U32)) :
      verified_interner.Interner.entries_loop1 core.clone.CloneU32 core.clone.CloneU32 ⟨[]⟩ acc = .ok acc := by
    rw [verified_interner.Interner.entries_loop1.eq_1]
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok]
    rfl
  unfold verified_interner.Interner.entries at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  have hitEq : it = v0 := (Result.ok_injective hit).symm
  subst it
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  simp only [SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    std.collections.hash.map.HashMap.iter, tailOrder, bind_ok, tailLoop] at h
  have hvEq : v1 = v := Result.ok_injective h
  subst hvEq
  have hv1Val : v1.val = v0.val := by
    have h0 := entries_loop0_empty_tail htail v0 (alloc.vec.Vec.new _) v1 hv1
    simpa [alloc.vec.Vec.new] using h0
  have hv0Val : v0.val = KernelModel.mapOrder m.base.local := by
    unfold storage.producer.Map.entries_cloned at hv0
    simp only [hflat, bind_ok] at hv0
    obtain ⟨_, _, hv0⟩ := bind_eq_ok hv0
    simp only [SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
      std.collections.hash.map.HashMap.iter, bind_ok] at hv0
    have h1 := entries_cloned_loop1_spec (KernelModel.mapOrder m.base.local) _ v0 hv0
    simpa [alloc.vec.Vec.with_capacity] using h1
  have hperm : v1.val.Perm m.base.local.contents.entries := by
    rw [hv1Val, hv0Val]
    exact KernelModel.mapOrder_perm m.base.local
  refine ⟨?_, ?_⟩
  · exact m.base.local.contents.unique.perm (hperm.symm.map Prod.fst)
  · intro e he
    have hmem : e ∈ m.base.local.contents.entries := hperm.subset he
    have hlook : m.base.local.contents.entries.find? (fun p => decide (p.1 = e.1)) = some e :=
      list_find?_of_nodup_mem m.base.local.contents.unique hmem
    simp [Layered.Check.hintGet, verified_interner.Interner.get, storage.Map.get,
      std.collections.hash.map.HashMap.get, lift, alloc.sync.Arc.deref,
      htail, finiteMap_search_u32, hlook]

private theorem finiteMap_search_u32_lookup (k : U32) (m : KernelModel.FiniteMap U32 U32) :
    ∃ p, KernelModel.FiniteMap.search (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 k m.entries = Result.ok p ∧
      Option.map Prod.snd p = KernelModel.FiniteMap.lookup m k := by
  refine ⟨_, finiteMap_search_u32 k m.entries, ?_⟩
  unfold KernelModel.FiniteMap.lookup
  congr 1; congr 1; funext p
  by_cases h : p.1 = k <;> simp [h]

private theorem hintGet_eq_internerLookup {m : verified_interner.Interner U32 U32}
    (hflat : m.base.flat = none) (k : U32) :
    Layered.Check.hintGet m k = Result.ok (Layered.Terms.internerLookup m k) := by
  obtain ⟨pt, hptS, hptL⟩ := finiteMap_search_u32_lookup k m.tail.contents
  obtain ⟨pb, hpbS, hpbL⟩ := finiteMap_search_u32_lookup k m.base.local.contents
  simp only [Layered.Check.hintGet, Layered.Terms.internerLookup, verified_interner.Interner.get,
    storage.Map.get, std.collections.hash.map.HashMap.get, lift, alloc.sync.Arc.deref, hflat,
    core.option.Option.is_none, hptS, hpbS, hptL, hpbL, bind_ok]
  cases KernelModel.FiniteMap.lookup m.tail.contents k with
  | some v => rfl
  | none =>
    cases KernelModel.FiniteMap.lookup m.base.local.contents k <;> rfl

private theorem terms_freeze_unpack {t t' : term.Terms}
    (hFreeze : term.Terms.freeze t = .ok t') :
    ∃ sc1, scope_backend.Storage.flush_free_tail t.scope = .ok sc1 ∧
      verified_arena.Arena.freeze sc1.packed = .ok (true, t'.scope.packed) ∧
      verified_arena.Arena.freeze sc1.extra = .ok (true, t'.scope.extra) ∧
      verified_arena.Arena.freeze sc1.level_args = .ok (true, t'.scope.level_args) ∧
      verified_arena.Arena.freeze sc1.wide_masks = .ok (true, t'.scope.wide_masks) ∧
      verified_arena.Arena.freeze sc1.nats = .ok (true, t'.scope.nats) ∧
      verified_arena.Arena.freeze sc1.strs = .ok (true, t'.scope.strs) ∧
      verified_arena.Arena.freeze sc1.free_bounds = .ok (true, t'.scope.free_bounds) ∧
      verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord sc1.hints.heads = .ok (true, t'.scope.hints.heads) ∧
      verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord sc1.hints.previous = .ok (true, t'.scope.hints.previous) ∧
      verified_arena.Arena.freeze t.u.levels = .ok (true, t'.u.levels) := by
  unfold term.Terms.freeze at hFreeze
  obtain ⟨⟨b, sc⟩, hsc, hc1⟩ := bind_eq_ok hFreeze
  obtain ⟨uMb, hm, hc2⟩ := bind_eq_ok hc1
  cases uMb
  have hbt : b = true := massert_ok hm
  subst hbt
  obtain ⟨u, hu, hc3⟩ := bind_eq_ok hc2
  cases Result.ok_injective hc3
  unfold term.Universes.freeze at hu
  obtain ⟨⟨bl, al⟩, hal, hu1⟩ := bind_eq_ok hu
  obtain ⟨uMl, hml, hu2⟩ := bind_eq_ok hu1
  cases uMl
  have hbl : bl = true := massert_ok hml
  subst hbl
  obtain ⟨⟨_, _⟩, _, hu3⟩ := bind_eq_ok hu2
  obtain ⟨uMm, _, hu4⟩ := bind_eq_ok hu3
  cases uMm
  cases Result.ok_injective hu4
  unfold scope_backend.Storage.freeze at hsc
  obtain ⟨lb, _, hsc⟩ := bind_eq_ok hsc
  cases lb
  case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc
  obtain ⟨lb, _, hsc⟩ := bind_eq_ok hsc
  cases lb
  case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc
  obtain ⟨lb, _, hsc⟩ := bind_eq_ok hsc
  cases lb
  case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc
  obtain ⟨sc1, hft, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨b3, a⟩, ha, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, th, ok1⟩, hif, hsc⟩ := bind_eq_ok hsc
  obtain ⟨hok1, hscEq⟩ := Prod.mk.inj (Result.ok_injective hsc)
  subst hok1
  subst hscEq
  cases b3
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b4, a7⟩, ha7, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b4
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b5, a8⟩, ha8, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b5
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b6, a9⟩, ha9, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b6
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b7, a10⟩, ha10, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b7
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b8, a11⟩, ha11, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b8
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b9, a12⟩, ha12, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b9
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨b10, i⟩, hi, hif⟩ := bind_eq_ok hif
  simp only [Aeneas.Std.uncurry_apply_pair] at hif
  cases b10
  case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
  simp only [↓reduceIte] at hif
  obtain ⟨⟨ok2, i1⟩, hi1, hif⟩ := bind_eq_ok hif
  have hEq := Result.ok_injective hif
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEq
  exact ⟨sc1, hft, ha, ha7, ha8, ha9, ha10, ha11, ha12, hi, hi1, hal⟩

private theorem hintChains_after_freeze {t t' : term.Terms}
    (hHints : Layered.Terms.HintChainsOK t.scope)
    (hLen : termLen t'.scope = termLen t.scope)
    (hFreeze : term.Terms.freeze t = .ok t')
    (hPrior : Layered.Check.HintChainsOK t.scope) :
    Layered.Check.HintChainsOK t'.scope := by
  obtain ⟨sc1, hft, _, _, _, _, _, _, _, hhH, hhP, _⟩ := terms_freeze_unpack hFreeze
  obtain ⟨_, _, _, _, _, hshape⟩ := Layered.Stateful.flush_free_tail_backing hft
  have hHeadsEq : sc1.hints.heads = t.scope.hints.heads := by rw [hshape]
  have hPrevEq : sc1.hints.previous = t.scope.hints.previous := by rw [hshape]
  rw [hHeadsEq] at hhH
  rw [hPrevEq] at hhP
  obtain ⟨hHf, _, _, hHtail, hHlook, _⟩ :=
    Layered.Terms.interner_freeze_spec hHints.headsFlat hHints.headsUndo hhH
  obtain ⟨hPf, _, _, _, hPlook, _⟩ :=
    Layered.Terms.interner_freeze_spec hHints.prevFlat hHints.prevUndo hhP
  have hHeadsGet : ∀ k, Layered.Check.hintGet t'.scope.hints.heads k =
      Layered.Check.hintGet t.scope.hints.heads k := fun k => by
    rw [hintGet_eq_internerLookup hHf, hintGet_eq_internerLookup hHints.headsFlat, hHlook]
  have hPrevGet : ∀ k, Layered.Check.hintGet t'.scope.hints.previous k =
      Layered.Check.hintGet t.scope.hints.previous k := fun k => by
    rw [hintGet_eq_internerLookup hPf, hintGet_eq_internerLookup hHints.prevFlat, hPlook]
  exact ⟨fun k n hr => by rw [hLen]; exact hPrior.headsIn k n ((hHeadsGet k).symm.trans hr),
    fun n p hr => hPrior.prevDown n p ((hPrevGet n).symm.trans hr),
    fun n p hr => by rw [hLen]; exact hPrior.prevKeysIn n p ((hPrevGet n).symm.trans hr),
    fun n n' p hr hr' => hPrior.prevInj n n' p ((hPrevGet n).symm.trans hr) ((hPrevGet n').symm.trans hr'),
    fun k h n hr hr' => hPrior.headNotPrev k h n ((hHeadsGet k).symm.trans hr) ((hPrevGet n).symm.trans hr'),
    fun k k' h hr hr' => hPrior.headsInj k k' h ((hHeadsGet k).symm.trans hr) ((hHeadsGet k').symm.trans hr'),
    fun v hv => hintEntries_of_empty_tail hHf hHtail hv⟩

private theorem terms_freeze_singleBaseImage {t t' : term.Terms}
    (hFreeze : term.Terms.freeze t = .ok t') :
    (∀ fl, t'.scope.packed.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.packed.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.scope.extra.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.extra.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.scope.level_args.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.level_args.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.scope.wide_masks.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.wide_masks.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.scope.nats.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.nats.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.scope.strs.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.strs.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.scope.free_bounds.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.scope.free_bounds.base.flat = some fl0 ∧ fl0.pages = some pg) ∧
    (∀ fl, t'.u.levels.base.flat = some fl → ∀ pg, fl.pages = some pg →
      ∃ fl0, t.u.levels.base.flat = some fl0 ∧ fl0.pages = some pg) := by
  obtain ⟨sc1, hft, ha0, ha1, ha2, ha3, ha4, ha5, ha6, _, _, hal⟩ := terms_freeze_unpack hFreeze
  obtain ⟨_, hfb, _, _, _, hshape⟩ := Layered.Stateful.flush_free_tail_backing hft
  have h0 := (arena_freeze_flat_meta ha0).2.2
  have h1 := (arena_freeze_flat_meta ha1).2.2
  have h2 := (arena_freeze_flat_meta ha2).2.2
  have h3 := (arena_freeze_flat_meta ha3).2.2
  have h4 := (arena_freeze_flat_meta ha4).2.2
  have h5 := (arena_freeze_flat_meta ha5).2.2
  have h6 := (arena_freeze_flat_meta ha6).2.2
  have hU := (arena_freeze_flat_meta hal).2.2
  rw [hshape] at h0 h1 h2 h3 h4 h5
  rw [hfb] at h6
  exact ⟨h0, h1, h2, h3, h4, h5, h6, hU⟩

private theorem flushNameKeysOK_of_cells {ev₀ ev : env.Environment}
    (h0 : NameKeysOK ev₀) (hN : ArenaWF ev.names) (hK : ArenaWF ev.name_keys)
    (hNVals : arenaVals ev.names = arenaVals ev₀.names)
    (hKVals : arenaVals ev.name_keys = arenaVals ev₀.name_keys)
    (hNM : ev.name_map = ev₀.name_map) :
    FlushNameKeysOK ev := by
  have hNCell : arenaCell ev.names = arenaCell ev₀.names := arenaCell_agree h0.tables.1 hN hNVals
  have hKCell : arenaCell ev.name_keys = arenaCell ev₀.name_keys := arenaCell_agree h0.tables.2.1 hK hKVals
  have hNLen : arenaLen ev.names = arenaLen ev₀.names := arenaLen_agree h0.tables.1 hN hNVals
  have hKLen : arenaLen ev.name_keys = arenaLen ev₀.name_keys := arenaLen_agree h0.tables.2.1 hK hKVals
  have hNameGet : ∀ q, nameGet ev q = nameGet ev₀ q := fun q => by unfold nameGet; rw [hNM]
  refine ⟨⟨hN, hK, by rw [hNLen, hKLen]; exact h0.tables.2.2.1,
    by rw [hKCell]; exact h0.tables.2.2.2.1,
    by rw [hNCell]; exact h0.tables.2.2.2.2.1,
    fun q n hget => by rw [hNCell]; exact h0.tables.2.2.2.2.2.1 q n (by rwa [hNameGet] at hget),
    fun i k hpos hcell => by
      rw [hKCell] at hcell
      obtain ⟨d, hd, hn⟩ := h0.tables.2.2.2.2.2.2.2.2 i k hpos hcell
      exact ⟨d, by rw [Layered.Check.keyDisplay_agree h0.tables.1 hN hNVals]; exact hd, by rw [hNCell]; exact hn⟩⟩,
    fun i p s hcell => by rw [hKCell] at hcell; exact h0.strParent i p s hcell,
    fun i p k hcell => by rw [hKCell] at hcell; exact h0.numParent i p k hcell,
    fun i p s hcell => by rw [hKCell] at hcell; exact h0.utf8 i p s hcell,
    fun sp hsp n q hden hcell => by
      rw [hNameGet]
      rw [hKCell] at hden
      rw [hNCell] at hcell
      exact h0.spelling sp hsp n q hden hcell⟩

private theorem nameKeysOK_of_cells {ev₀ ev : env.Environment}
    (h0 : NameKeysOK ev₀) (hN : ArenaWF ev.names) (hK : ArenaWF ev.name_keys)
    (hNVals : arenaVals ev.names = arenaVals ev₀.names)
    (hKVals : arenaVals ev.name_keys = arenaVals ev₀.name_keys)
    (hNM : ev.name_map = ev₀.name_map) (hNI : ev.name_intern = ev₀.name_intern) :
    NameKeysOK ev := by
  have hf := flushNameKeysOK_of_cells h0 hN hK hNVals hKVals hNM
  have hKCell : arenaCell ev.name_keys = arenaCell ev₀.name_keys := arenaCell_agree h0.tables.2.1 hK hKVals
  have hInternGet : ∀ k, internGet ev k = internGet ev₀ k := fun k => by unfold internGet; rw [hNI]
  refine ⟨⟨hf.tables.1, hf.tables.2.1, hf.tables.2.2.1, hf.tables.2.2.2.1,
    hf.tables.2.2.2.2.1, hf.tables.2.2.2.2.2.1,
    fun k n hget => by rw [hKCell]; exact h0.tables.2.2.2.2.2.2.1 k n (by rwa [hInternGet] at hget),
    fun i k hcell => by
      rw [hKCell] at hcell
      obtain ⟨n, hn, hget⟩ := h0.tables.2.2.2.2.2.2.2.1 i k hcell
      exact ⟨n, hn, by rw [hInternGet]; exact hget⟩,
    hf.tables.2.2.2.2.2.2⟩, hf.strParent, hf.numParent, hf.utf8, hf.spelling⟩

private theorem envJournaled_of_cells {ev₀ ev : env.Environment} {snaps : List env.Environment}
    (h0 : EnvJournaled ev₀ snaps)
    (hD : ev.decls = ev₀.decls) (hNM : ev.name_map = ev₀.name_map)
    (hNI : ev.name_intern = ev₀.name_intern)
    (hNVals : arenaVals ev.names = arenaVals ev₀.names)
    (hKVals : arenaVals ev.name_keys = arenaVals ev₀.name_keys) :
    EnvJournaled ev snaps := by
  rcases h0 with ⟨h1, h2, h3, h4, h5, h6, hpw⟩
  refine ⟨hD ▸ h1, hD ▸ h2, hNM ▸ h3, hNM ▸ h4, hNI ▸ h5, hNI ▸ h6, ?_⟩
  rw [List.pairwise_append] at hpw ⊢
  refine ⟨hpw.1, by simp, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst b
  exact Layered.Check.namesPrefix_congr (hpw.2.2 a ha ev₀ (List.mem_singleton_self _)) hNVals hKVals

private theorem ActiveBatch.of_dispatch_init
    {s₀ : parse.Input} {k : Model.K} {g : RepGhost}
    {tFrozen : term.Terms} {evSnap : alloc.sync.Arc env.Environment}
    {snapLease : env.SnapshotLease} {evOwner : env.Environment}
    {jobsArc : alloc.sync.Arc (alloc.vec.Vec parse.Job)}
    {orderArc : alloc.sync.Arc (alloc.vec.Vec Usize)}
    {sm : parse.StreamMemo} {reordered : Bool} {storeBase storeMax : Usize}
    (entry : FlushInput s₀ k g)
    (hFreeze : term.Terms.freeze s₀.t = .ok tFrozen)
    (hSnap : env.Environment.snapshot_for_checking s₀.env = .ok ((evSnap, snapLease), evOwner))
    (hJobs : jobsArc = s₀.jobs) :
    ActiveBatch s₀ k g
      { snapshot := snapLease, jobs := jobsArc, env := evSnap, order := orderArc,
        reordered := reordered, store_base := storeBase, store_max := storeMax }
      { s₀ with
        transaction_failed := true,
        t := tFrozen,
        env := evOwner,
        jobs := alloc.vec.Vec.new parse.Job,
        stream_memo := sm } 0 := by
  have hp := entry.phys
  obtain ⟨htPhys, htNames0, hArenas, hLevelsVals, hFreeTail⟩ :=
    terms_freeze_phys_frame hp.terms hp.termNames hFreeze
  have hBack := terms_freeze_backing hFreeze
  have hMapKeep : Layered.Session.MapKeep s₀.t tFrozen :=
    Layered.Session.terms_freeze_map_flat hFreeze
  have hFrozenLen : termLen tFrozen.scope = termLen s₀.t.scope := by
    change arenaLen tFrozen.scope.packed = arenaLen s₀.t.scope.packed
    rw [← arenaVals_length htPhys.store.terms.store.packed,
      ← arenaVals_length hp.terms.store.terms.store.packed, hArenas.packed]
  have hTCells : TermsCellsEq tFrozen s₀.t :=
    ⟨(hArenas.extends htPhys.store.terms.store hp.terms.store.terms.store).cells,
     (hArenas.symm.extends hp.terms.store.terms.store htPhys.store.terms.store).cells,
     hFrozenLen, hLevelsVals⟩
  have hPrefix : Layered.Check.TermsPrefix s₀.t tFrozen :=
    ⟨by rw [hArenas.packed], by rw [hArenas.extra], by rw [hArenas.level_args],
     by rw [hArenas.wide_masks], by rw [hArenas.nats], by rw [hArenas.strs],
     by rw [hLevelsVals]⟩
  have hTermFlatPages := terms_freeze_singleBaseImage hFreeze
  unfold env.Environment.snapshot_for_checking at hSnap
  obtain ⟨⟨bn, an⟩, han, hSnap1⟩ := bind_eq_ok hSnap
  obtain ⟨un, hun, hSnap2⟩ := bind_eq_ok hSnap1
  cases un
  have hbn : bn = true := massert_ok hun
  subst hbn
  obtain ⟨⟨bk, ak⟩, hak, hSnap3⟩ := bind_eq_ok hSnap2
  obtain ⟨uk, huk, hSnap4⟩ := bind_eq_ok hSnap3
  cases uk
  have hbk : bk = true := massert_ok huk
  subst hbk
  obtain ⟨ct, hct, hSnap5⟩ := bind_eq_ok hSnap4
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at hSnap5
  obtain ⟨⟨⟨namesChild, namesLease⟩, namesOwner⟩, hForkN, hSnap6⟩ := bind_eq_ok hSnap5
  obtain ⟨⟨⟨keysChild, keysLease⟩, keysOwner⟩, hForkK, hSnap7⟩ := bind_eq_ok hSnap6
  obtain ⟨mEmpty, _, hSnap8⟩ := bind_eq_ok hSnap7
  obtain ⟨⟨dLbl, dLedger⟩, hHoldD, hSnap9⟩ := bind_eq_ok hSnap8
  obtain ⟨⟨nLbl, nLedger⟩, hHoldN, hSnap10⟩ := bind_eq_ok hSnap9
  simp only [alloc.sync.Arc.new] at hSnap10
  have hinj := Result.ok_injective hSnap10
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hinj
  obtain ⟨hAnWF, _, hAnCell⟩ := Layered.Check.arena_freeze_wf hp.keys.tables.1 han
  obtain ⟨hAkWF, _, hAkCell⟩ := Layered.Check.arena_freeze_wf hp.keys.tables.2.1 hak
  have hAnVals : arenaVals an = arenaVals s₀.env.names :=
    Layered.Check.arenaVals_eq_of_cells hp.keys.tables.1 hAnWF (fun i => congrFun hAnCell i)
  have hAkVals : arenaVals ak = arenaVals s₀.env.name_keys :=
    Layered.Check.arenaVals_eq_of_cells hp.keys.tables.2.1 hAkWF (fun i => congrFun hAkCell i)
  obtain ⟨hAnLeases, hAnFlatNone, hAnFlatPages⟩ := arena_freeze_flat_meta han
  obtain ⟨hAkLeases, hAkFlatNone, hAkFlatPages⟩ := arena_freeze_flat_meta hak
  obtain ⟨hNcWF, hNoWF, hNcVals, hNoVals, hNoEq, _, hNoAdd⟩ := arena_fork_leased_meta hAnWF hForkN
  obtain ⟨hKcWF, hKoWF, hKcVals, hKoVals, hKoEq, _, hKoAdd⟩ := arena_fork_leased_meta hAkWF hForkK
  have hNoVals0 : arenaVals namesOwner = arenaVals s₀.env.names := hNoVals.trans hAnVals
  have hKoVals0 : arenaVals keysOwner = arenaVals s₀.env.name_keys := hKoVals.trans hAkVals
  have hNcVals0 : arenaVals namesChild = arenaVals s₀.env.names := hNcVals.trans hAnVals
  have hKcVals0 : arenaVals keysChild = arenaVals s₀.env.name_keys := hKcVals.trans hAkVals
  have hNoLeases : namesOwner.leases = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [hNoEq]
    change (an.leases.wrapping_add 1#usize).val = 1
    rw [hNoAdd, hAnLeases, hp.unleased.2.2.1]; rfl
  have hKoLeases : keysOwner.leases = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [hKoEq]
    change (ak.leases.wrapping_add 1#usize).val = 1
    rw [hKoAdd, hAkLeases, hp.unleased.2.2.2.1]; rfl
  have hHoldDVal := mapLedger_hold_empty hp.unleased.1 hHoldD
  have hHoldNVal := mapLedger_hold_empty hp.unleased.2.1 hHoldN
  have hOwnerKeys : NameKeysOK
      { s₀.env with
        names := namesOwner,
        name_keys := keysOwner,
        decls_ledger := dLedger,
        names_ledger := nLedger } :=
    nameKeysOK_of_cells hp.keys hNoWF hKoWF hNoVals0 hKoVals0 rfl rfl
  have hSnapKeys : FlushNameKeysOK
      { s₀.env with
        decls := s₀.env.decls,
        names := namesChild,
        name_map := s₀.env.name_map,
        name_keys := keysChild,
        name_intern := mEmpty,
        compact_name_intern := none,
        checking_cache := some ct,
        decls_ledger := { s₀.env.decls_ledger with holders := alloc.vec.Vec.new _ },
        names_ledger := { s₀.env.names_ledger with holders := alloc.vec.Vec.new _ },
        saved_decls_undo := 0#usize,
        written := none } :=
    flushNameKeysOK_of_cells hp.keys hNcWF hKcWF hNcVals0 hKcVals0 rfl
  have hOwnerLen : arenaLen namesOwner = arenaLen s₀.env.names :=
    arenaLen_agree hp.keys.tables.1 hNoWF hNoVals0
  have hOwnerCell : arenaCell namesOwner = arenaCell s₀.env.names :=
    arenaCell_agree hp.keys.tables.1 hNoWF hNoVals0
  have hOwnerKCell : arenaCell keysOwner = arenaCell s₀.env.name_keys :=
    arenaCell_agree hp.keys.tables.2.1 hKoWF hKoVals0
  have hTermNamesOwner : TermNamesIn tFrozen namesOwner :=
    ⟨fun i u hu => by rw [hOwnerLen]; exact htNames0.levels i u hu,
     fun i n hn => by rw [hOwnerLen]; exact htNames0.nodes i n hn⟩
  have hUl : arenaLen tFrozen.u.levels = arenaLen s₀.t.u.levels :=
    arenaLen_agree hp.terms.levels.mem htPhys.levels.mem hLevelsVals
  have hEnvHandles : EnvHandlesIn tFrozen g.rows := by
    intro h d hd
    have old := hp.envHandles h d hd
    unfold DeclHandlesIn at old ⊢
    refine ⟨by rw [hFrozenLen]; exact old.1, ?_⟩
    cases hk : d.kind with
    | Definition val _ =>
      rw [hk] at old; dsimp only at old ⊢; rw [hFrozenLen]; exact old.2
    | Inductive _ _ ctors _ _ _ _ _ _ =>
      rw [hk] at old; dsimp only at old ⊢
      exact ⟨by rw [hUl]; exact old.2.1, by rw [hUl]; exact old.2.2⟩
    | Recursor _ _ _ _ rules _ _ =>
      rw [hk] at old; dsimp only at old ⊢
      intro r hr; rw [hFrozenLen]; exact old.2 r hr
    | _ => trivial
  have hUnl := hp.unleased
  have hTermLeases : TermsLeasesEq tFrozen 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hBack.1, hUnl.2.2.2.2.1]; rfl
    · rw [hBack.2.1, hUnl.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.1, hUnl.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.1, hUnl.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hUnl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hHintIdx : HintIndexOK tFrozen.scope.hints tFrozen.scope namesOwner := by
    have h0 := HintIndexOK.of_backing_prefix hp.hintIndex hp.terms htPhys hPrefix hBack
    intro hi hit
    have h := h0 hi hit
    rw [hOwnerLen]; exact h
  have hNoFlatNone : namesOwner.base.flat.isNone = s₀.env.names.base.flat.isNone := by
    rw [hNoEq]; exact hAnFlatNone
  have hKoFlatNone : keysOwner.base.flat.isNone = s₀.env.name_keys.base.flat.isNone := by
    rw [hKoEq]; exact hAkFlatNone
  have hOwnerEnvAgrees : EnvAgrees
      { s₀.env with
        names := namesOwner,
        name_keys := keysOwner,
        decls_ledger := dLedger,
        names_ledger := nLedger } s₀.env :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hNoVals0, hKoVals0⟩
  have hOwnerEnvRows : EnvRows
      { s₀.env with
        names := namesOwner,
        name_keys := keysOwner,
        decls_ledger := dLedger,
        names_ledger := nLedger } g.rows :=
    ⟨hp.envRows.map, hp.envRows.names, hp.envRows.dense, hp.envRows.metaAbsent,
     hp.envRows.metaClass, hp.envRows.metaNonrec, hp.envRows.metaPresent⟩
  have hAnLen : arenaLen an = arenaLen s₀.env.names :=
    arenaLen_agree hp.keys.tables.1 hAnWF hAnVals
  have hMidEnvRows : EnvRows { s₀.env with names := an, name_keys := ak } g.rows :=
    ⟨hp.envRows.map, hp.envRows.names, hp.envRows.dense, hp.envRows.metaAbsent,
     hp.envRows.metaClass, hp.envRows.metaNonrec, hp.envRows.metaPresent⟩
  have hCtRows := Layered.Check.checking_tables_envRows hMidEnvRows
    (fun n d hd => by
      change n.val < arenaLen an
      rw [hAnLen, ← hp.envRows.names n d hd]
      exact (hp.envNames n d hd).1)
    hAnWF hct
  have hSnapEnvRows : EnvRows
      { s₀.env with
        decls := s₀.env.decls,
        names := namesChild,
        name_map := s₀.env.name_map,
        name_keys := keysChild,
        name_intern := mEmpty,
        compact_name_intern := none,
        checking_cache := some ct,
        decls_ledger := { s₀.env.decls_ledger with holders := alloc.vec.Vec.new _ },
        names_ledger := { s₀.env.names_ledger with holders := alloc.vec.Vec.new _ },
        saved_decls_undo := 0#usize,
        written := none } g.rows :=
    ⟨hp.envRows.map, hp.envRows.names,
     fun c ds hc hds => by cases Option.some.inj hc; exact hCtRows.1 ds hds,
     fun c ms hc hms => by cases Option.some.inj hc; exact hCtRows.2.1 ms hms,
     fun c ms hc hms => by cases Option.some.inj hc; exact hCtRows.2.2.1 ms hms,
     fun c ms hc hms => by cases Option.some.inj hc; exact hCtRows.2.2.2.1 ms hms,
     fun c ms hc hms => by cases Option.some.inj hc; exact hCtRows.2.2.2.2 ms hms⟩
  exact
    { entry := entry
      guarded := rfl
      termsPhys := htPhys
      termNames := hTermNamesOwner
      termsEq := hTCells
      nodeArenas := hArenas
      levelMap := hMapKeep
      envRows := hOwnerEnvRows
      keys := hOwnerKeys
      namesEq := ⟨hNoVals0, hKoVals0⟩
      envAgrees := hOwnerEnvAgrees
      envNames := by rw [hOwnerLen]; exact hp.envNames
      envHandles := hEnvHandles
      quotValid := hp.quotValid
      journaled := envJournaled_of_cells entry.journaled rfl rfl rfl hNoVals0 hKoVals0
      termLeases := hTermLeases
      envLeased := ⟨hNoLeases, hKoLeases, hHoldDVal, hHoldNVal, hUnl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      hintIndex := hHintIdx
      packedHints := hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      baseLen := hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      arenaMappedness :=
        ⟨hBack.2.2.2.2.2.2.2.1, hBack.2.2.2.2.2.2.2.2.1, hBack.2.2.2.2.2.2.2.2.2.1,
         hBack.2.2.2.2.2.2.2.2.2.2.1, hBack.2.2.2.2.2.2.2.2.2.2.2.1,
         hBack.2.2.2.2.2.2.2.2.2.2.2.2.1, hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNoFlatNone, hKoFlatNone⟩
      hintChains := fun prior => hintChains_after_freeze hp.terms.store.hints hFrozenLen hFreeze prior
      image := fun img hImg => by
        rcases hImg with ⟨hp0, he0, hl0, hw0, hn0, hs0, hfb0, hu0, hnm0, hnk0, hum0, hnmap0, hni0, hd0, hhi0⟩
        refine ⟨fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.1 fl hfl pg hpg; exact hp0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.1 fl hfl pg hpg; exact he0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.2.1 fl hfl pg hpg; exact hl0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.2.2.1 fl hfl pg hpg; exact hw0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.2.2.2.1 fl hfl pg hpg; exact hn0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.2.2.2.2.1 fl hfl pg hpg; exact hs0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.2.2.2.2.2.1 fl hfl pg hpg; exact hfb0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by obtain ⟨fl0, h1, h2⟩ := hTermFlatPages.2.2.2.2.2.2.2 fl hfl pg hpg; exact hu0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by
            rw [hNoEq] at hfl
            obtain ⟨fl0, h1, h2⟩ := hAnFlatPages fl hfl pg hpg
            exact hnm0 fl0 h1 pg h2,
          fun fl hfl pg hpg => by
            rw [hKoEq] at hfl
            obtain ⟨fl0, h1, h2⟩ := hAkFlatPages fl hfl pg hpg
            exact hnk0 fl0 h1 pg h2,
          fun fa hfa fl hfl pg hpg => hum0 fa (hMapKeep ▸ hfa) fl hfl pg hpg,
          hnmap0, hni0, hd0,
          fun hi hhi => hhi0 hi (by rw [← hBack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hhi)⟩
      extendsImage := fun img _ prior => by
        obtain ⟨w⟩ := prior
        have hPc := arenaCell_agree hp.terms.store.terms.store.packed htPhys.store.terms.store.packed hArenas.packed
        have hEc := arenaCell_agree hp.terms.store.terms.store.extra htPhys.store.terms.store.extra hArenas.extra
        have hLc := arenaCell_agree hp.terms.store.terms.store.level_args htPhys.store.terms.store.level_args hArenas.level_args
        have hWc := arenaCell_agree hp.terms.store.terms.store.wide_masks htPhys.store.terms.store.wide_masks hArenas.wide_masks
        have hNc := arenaCell_agree hp.terms.store.terms.store.nats htPhys.store.terms.store.nats hArenas.nats
        have hSc := arenaCell_agree hp.terms.store.terms.store.strs htPhys.store.terms.store.strs hArenas.strs
        have hUc := arenaCell_agree hp.terms.levels.mem htPhys.levels.mem hLevelsVals
        have hPl := arenaLen_agree hp.terms.store.terms.store.packed htPhys.store.terms.store.packed hArenas.packed
        have hEl := arenaLen_agree hp.terms.store.terms.store.extra htPhys.store.terms.store.extra hArenas.extra
        have hLl := arenaLen_agree hp.terms.store.terms.store.level_args htPhys.store.terms.store.level_args hArenas.level_args
        have hWl := arenaLen_agree hp.terms.store.terms.store.wide_masks htPhys.store.terms.store.wide_masks hArenas.wide_masks
        have hNl := arenaLen_agree hp.terms.store.terms.store.nats htPhys.store.terms.store.nats hArenas.nats
        have hSl := arenaLen_agree hp.terms.store.terms.store.strs htPhys.store.terms.store.strs hArenas.strs
        have hUl := arenaLen_agree hp.terms.levels.mem htPhys.levels.mem hLevelsVals
        exact ⟨{ w with
          packedLe := by change _ ≤ arenaLen tFrozen.scope.packed; rw [hPl]; exact w.packedLe
          extraLe := by change _ ≤ arenaLen tFrozen.scope.extra; rw [hEl]; exact w.extraLe
          levelArgsLe := by change _ ≤ arenaLen tFrozen.scope.level_args; rw [hLl]; exact w.levelArgsLe
          wideMasksLe := by change _ ≤ arenaLen tFrozen.scope.wide_masks; rw [hWl]; exact w.wideMasksLe
          natsLe := by change _ ≤ arenaLen tFrozen.scope.nats; rw [hNl]; exact w.natsLe
          strsLe := by change _ ≤ arenaLen tFrozen.scope.strs; rw [hSl]; exact w.strsLe
          levelsLe := by change _ ≤ arenaLen tFrozen.u.levels; rw [hUl]; exact w.levelsLe
          namesLe := by change _ ≤ arenaLen namesOwner; rw [hOwnerLen]; exact w.namesLe
          prefixKeys := fun i hi => by change (arenaCell keysOwner i).bind _ = _; rw [hOwnerKCell]; exact w.prefixKeys i hi
          prefixDisplay := fun i hi => by change (arenaCell namesOwner i).bind _ = _; rw [hOwnerCell]; exact w.prefixDisplay i hi
          prefixLevels := fun i hi => by change (arenaCell tFrozen.u.levels i).map _ = _; rw [hUc]; exact w.prefixLevels i hi
          prefixNodes := fun i hi => by
            change (termCell tFrozen.scope i).bind _ = _
            cases h0 : termCell s₀.t.scope i with
            | none =>
              have := w.prefixNodes i hi
              rw [h0] at this; cases this
            | some nd =>
              have h1 := hTCells.2.1 i nd h0
              rw [h1, ← h0]; exact w.prefixNodes i hi
          prefixPacked := fun i hi p rw0 hcell => w.prefixPacked i hi p rw0 (by rwa [hPc] at hcell)
          prefixExtra := fun i hi p hcell => w.prefixExtra i hi p (by rwa [hEc] at hcell)
          prefixLevelArgs := fun i hi v hcell => w.prefixLevelArgs i hi v (by rwa [hLc] at hcell)
          prefixWideMasks := fun i hi v hcell => w.prefixWideMasks i hi v (by rwa [hWc] at hcell)
          prefixNats := fun i hi v hcell => w.prefixNats i hi v (by rwa [hNc] at hcell)
          prefixStrs := fun i hi v hcell => w.prefixStrs i hi v (by rwa [hSc] at hcell)
          declsFlat := w.declsFlat }⟩
      freeTailEmpty := hFreeTail
      pool := fun st hst => ⟨entry.caches.pool st hst, entry.caches.poolPhys st hst⟩
      baseHolder := entry.caches.baseHolder
      baseSame := rfl
      jobsEmpty := rfl
      batchJobs := by rw [hJobs]
      batchEnvRows := hSnapEnvRows
      batchEnvKeys := hSnapKeys
      batchEnvSnap := ⟨rfl, rfl, hNcVals0, hKcVals0⟩
      ownerMaps := ⟨rfl, rfl⟩
      untouched := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp.compactNone⟩ }

private theorem ActiveBatch.fork_leased
    {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {n : Nat} {batch : parse.Batch}
    {child owner : term.Terms} {lease : term.TermsLease}
    (h : ActiveBatch s₀ k g batch s n)
    (hfork : term.Terms.fork_leased s.t = .ok ((child, lease), owner)) :
    ActiveBatch s₀ k g batch { s with t := owner } (n + 1) ∧
    TermsPhysOK child ∧ TermNamesIn child batch.env.names ∧
    TermsForkEq child s₀.t ∧ HintIndexOK child.scope.hints child.scope batch.env.names := by
  obtain ⟨hcPhys, hcNames, hcArenas, hcLevels, _, hoPhys, hoNames, hoArenas, _, hoFree⟩ :=
    terms_fork_leased_phys_frame h.termsPhys h.termNames h.freeTailEmpty hfork
  have hfork0 := hfork
  unfold term.Terms.fork_leased at hfork
  obtain ⟨⟨⟨scC, _⟩, scO⟩, hsc, hfork⟩ := bind_eq_ok hfork
  obtain ⟨⟨⟨uC, _, _⟩, uO⟩, hu, hfork⟩ := bind_eq_ok hfork
  obtain ⟨_, _, hfork⟩ := bind_eq_ok hfork
  have hinj := Result.ok_injective hfork
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  unfold scope_backend.Storage.fork_leased at hsc
  obtain ⟨⟨⟨_, _⟩, pO⟩, hp, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨_, _⟩, eO⟩, he, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨_, _⟩, laO⟩, hla, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨_, _⟩, wO⟩, hw, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨_, _⟩, nO⟩, hn, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨_, _⟩, sO⟩, hs, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨_, _⟩, fbO⟩, hfb, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨hC, hL⟩, hO⟩, hh, hsc⟩ := bind_eq_ok hsc
  have hsc :
      (do
        let c ← s.t.scope.free_names.fork
        let c1 ← verified_cache.Cache.Insts.CoreDefaultDefault.default
        let c2 ← verified_cache.Cache.Insts.CoreDefaultDefault.default
        let c3 ← verified_cache.Cache.Insts.CoreDefaultDefault.default
        let i ← pO.len
        Result.ok ((({
            packed := _, extra := _, level_args := _, wide_masks := _, nats := _, strs := _,
            free_bounds := _, free_tail := alloc.vec.Vec.new U32, free_tail_base := core.num.Usize.MAX,
            hints := hC, free_names := c, subst_cache := c1, abstract_cache := c2, block_cache := c3,
            values := alloc.vec.Vec.new U32, base_len := i } : scope_backend.Storage),
          ({
            packed := _, extra := _, level_args := _, wide_masks := _, nats := _, strs := _,
            free_bounds := _, hints := hL } : scope_backend.StorageLease)),
          { s.t.scope with
            packed := pO, extra := eO, level_args := laO, wide_masks := wO, nats := nO,
            strs := sO, free_bounds := fbO, hints := hO })) = Result.ok ((scC, _), scO) := hsc
  obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
  obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
  have hscInj := Result.ok_injective hsc
  simp only [Prod.mk.injEq] at hscInj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hscInj
  unfold scope_backend.TermHints.fork_leased at hh
  obtain ⟨⟨⟨hhC, hhL⟩, hhO⟩, hhh, hh⟩ := bind_eq_ok hh
  obtain ⟨⟨⟨hpC, hpL⟩, hpO⟩, hhp, hh⟩ := bind_eq_ok hh
  have hh :
      (do
        let o ← core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArc hint_index.HintIndex)
          s.t.scope.hints.packed
        Result.ok ((({
            packed := o, heads := hhC, previous := hpC, min_id := s.t.scope.hints.min_id,
            «private» := true } : scope_backend.TermHints),
          ({ heads := hhL, previous := hpL } : _)),
          ({
            packed := s.t.scope.hints.packed, heads := hhO, previous := hpO,
            min_id := s.t.scope.hints.min_id, «private» := s.t.scope.hints.private } : scope_backend.TermHints))) =
      Result.ok ((hC, hL), hO) := hh
  obtain ⟨_, _, hh⟩ := bind_eq_ok hh
  have hhInj := Result.ok_injective hh
  simp only [Prod.mk.injEq] at hhInj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hhInj
  unfold term.Universes.fork_leased at hu
  obtain ⟨⟨⟨lC, lL⟩, lO⟩, hl, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨mC, mL⟩, mO⟩, hm, hu⟩ := bind_eq_ok hu
  have hu :
      Result.ok ((({ levels := lC, map := mC } : term.Universes), (lL, mL)),
        ({ levels := lO, map := mO } : term.Universes)) = Result.ok ((uC, _), uO) := hu
  have huInj := Result.ok_injective hu
  simp only [Prod.mk.injEq] at huInj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := huInj
  obtain ⟨_, _, _, _, rfl, _, hpAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.packed hp
  obtain ⟨_, _, _, _, rfl, _, heAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.extra he
  obtain ⟨_, _, _, _, rfl, _, hlaAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.level_args hla
  obtain ⟨_, _, _, _, rfl, _, hwAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.wide_masks hw
  obtain ⟨_, _, _, _, rfl, _, hnAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.nats hn
  obtain ⟨_, _, _, _, rfl, _, hsAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.strs hs
  obtain ⟨_, _, _, _, rfl, _, hfbAdd⟩ := arena_fork_leased_meta h.termsPhys.store.terms.store.free_bounds hfb
  obtain ⟨_, _, _, _, rfl, _, hlAdd⟩ := arena_fork_leased_meta h.termsPhys.levels.mem hl
  obtain ⟨rfl, _, hhhAdd⟩ := interner_fork_leased_meta _ _ _ _ hhh
  obtain ⟨rfl, _, hhpAdd⟩ := interner_fork_leased_meta _ _ _ _ hhp
  obtain ⟨rfl, _, hmAdd⟩ := interner_fork_leased_meta _ _ _ _ hm
  obtain ⟨np, ne, na, nw, nn, ns, nf, nh, nprev, nl, nm⟩ := h.termLeases
  have hChildForkStep := forkTerms_cells h.termsPhys hcPhys hcArenas hcLevels hfork0
  have hChildFork : TermsForkEq _ s₀.t :=
    hChildForkStep.trans ⟨h.termsEq, h.nodeArenas, h.levelMap⟩
  have hEnvLen : arenaLen batch.env.names = arenaLen s.env.names := by
    rw [← arenaVals_length h.batchEnvKeys.tables.1, ← arenaVals_length h.keys.tables.1,
      h.batchEnvSnap.2.2.1, ← h.namesEq.1]
  have hChildNames : TermNamesIn _ batch.env.names :=
    ⟨fun i u hu => by rw [hEnvLen]; exact hcNames.levels i u hu,
     fun i n hn => by rw [hEnvLen]; exact hcNames.nodes i n hn⟩
  have hChildHints : HintIndexOK _ _ batch.env.names :=
    forkHintIndexOK h.hintIndex hfork0 hChildForkStep hEnvLen
  refine ⟨{ h with
      termsPhys := hoPhys
      termNames := hoNames
      nodeArenas := hoArenas.trans h.nodeArenas
      termsEq := h.termsEq
      envHandles := h.envHandles
      termLeases := ⟨by rw [hpAdd, np], by rw [heAdd, ne], by rw [hlaAdd, na], by rw [hwAdd, nw],
        by rw [hnAdd, nn], by rw [hsAdd, ns], by rw [hfbAdd, nf], by rw [hhhAdd, nh],
        by rw [hhpAdd, nprev], by rw [hlAdd, nl], by rw [hmAdd, nm]⟩
      freeTailEmpty := h.freeTailEmpty
      hintChains := fun prior => by
        have old := h.hintChains prior
        refine ⟨old.headsIn, old.prevDown, old.prevKeysIn, old.prevInj, old.headNotPrev,
          old.headsInj, fun entries run => old.headsListed entries (hintEntries_before_retire run)⟩
      extendsImage := fun img same prior => by
        obtain ⟨w⟩ := h.extendsImage img same prior
        exact ⟨{ w with all := w.all }⟩ },
    hcPhys, hChildNames, hChildFork, hChildHints⟩

private theorem dispatch_step_workReady {s₀ s : parse.Input} {k : Model.K} {g : RepGhost}
    {batch : parse.Batch} {n : Nat} {child : term.Terms} {store : nbe.Store} {work : parse.Work}
    (act : ActiveBatch s₀ k g batch s n)
    (hcPhys : TermsPhysOK child)
    (hcNames : TermNamesIn child batch.env.names)
    (hcFork : TermsForkEq child s₀.t)
    (hcHints : HintIndexOK child.scope.hints child.scope batch.env.names)
    (hPoolPhys : StorePhysOK store s₀.t.scope s₀.env.names)
    (hPoolEntry : StorePoolEntryOK s₀ g.rows store)
    (hFields : work.jobs = batch.jobs ∧ work.order = batch.order ∧ work.env = batch.env ∧
      work.terms = child ∧ work.store = store) :
    WorkReady s₀ g batch work := by
  obtain ⟨hJ, hO, hE, hT, hS⟩ := hFields
  have core := act.entry.phys
  have envLen : arenaLen batch.env.names = arenaLen s₀.env.names := by
    rw [← arenaVals_length act.batchEnvKeys.tables.1, ← arenaVals_length core.keys.tables.1,
      act.batchEnvSnap.2.2.1]
  have curLen : arenaLen s.env.names = arenaLen s₀.env.names := by
    rw [← arenaVals_length act.keys.tables.1, ← arenaVals_length core.keys.tables.1, act.namesEq.1]
  have envBatchNames : EnvNamesIn g.rows (arenaLen batch.env.names) := by
    rw [envLen, ← curLen]; exact act.envNames
  have physInBatch : StorePhysOK store child.scope batch.env.names := by
    apply storePhys_at_fork (h := ?_) hcFork
    apply storePhysOK_mono core.terms.store.terms.store core.terms.store.terms.store
      core.keys.tables.1 act.batchEnvKeys.tables.1 hPoolPhys (Layered.Check.TermsPrefix.refl _)
    exact ⟨by rw [act.batchEnvSnap.2.2.1], by rw [act.batchEnvSnap.2.2.2]⟩
  have jobsSub : ∀ j ∈ batch.jobs.val, j ∈ s₀.jobs.val := by
    rw [act.batchJobs]; exact fun _ hj => hj
  have jobChecks : ∀ j ∈ batch.jobs.val, ContextNamesIn j.context batch.env.names ∧
      DeclNamesIn (arenaLen batch.env.names) j.decl := by
    intro j hj
    have member := jobsSub j hj
    have job := act.entry.jobs.jobs j member
    have ctx := queued_context_names_in act.entry.jobs member
    rcases ctx with ⟨slots, known⟩
    refine ⟨⟨fun o ho n hn => by rw [envLen]; exact slots o ho n hn, ?_⟩,
      envBatchNames _ _ job.row⟩
    · unfold KnownNamesIn at known ⊢
      rwa [envLen]
  rw [WorkReady, hJ, hO, hE, hT, hS]
  exact ⟨rfl, rfl, rfl, jobsSub, hcPhys, hcNames, hcFork, hcHints, act.batchEnvRows,
    envBatchNames, act.batchEnvKeys, act.batchEnvSnap, physInBatch, hPoolEntry, jobChecks⟩

private theorem dispatch_handles_push {o : Option InputId} {s₀ : parse.Input}
    {rows : U32 → Option env.Decl} {batch : parse.Batch}
    {dispatched dispatched1 : alloc.vec.Vec parse.Dispatched}
    {hs : List (WorkHandle × parse.Work)} {h : WorkHandle} {w : parse.Work}
    {lease : term.TermsLease}
    (hpush : dispatched.push { handle := h, lease := lease } = .ok dispatched1)
    (hfresh : ∀ p ∈ hs, p.1 ≠ h)
    (hwork : WorkRunsOK o s₀ rows batch w)
    (hprev : ∀ d ∈ dispatched.val, (∃ w', (d.handle, w') ∈ hs) ∧
      ∀ w', (d.handle, w') ∈ hs → WorkRunsOK o s₀ rows batch w') :
    ∀ d ∈ dispatched1.val, (∃ w', (d.handle, w') ∈ (h, w) :: hs) ∧
      ∀ w', (d.handle, w') ∈ (h, w) :: hs → WorkRunsOK o s₀ rows batch w' := by
  have hval := dispatch_vec_push_val hpush
  intro d hd
  rw [hval, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · obtain ⟨⟨w0, hw0⟩, hok⟩ := hprev d hd
    have hne : d.handle ≠ h := hfresh (d.handle, w0) hw0
    refine ⟨⟨w0, List.mem_cons_of_mem _ hw0⟩, fun w' hw' => ?_⟩
    rcases List.mem_cons.mp hw' with heq | hmem
    · exact absurd (Prod.mk.inj heq).1 hne
    · exact hok w' hmem
  · refine ⟨⟨w, List.mem_cons_self ..⟩, fun w' hw' => ?_⟩
    rcases List.mem_cons.mp hw' with heq | hmem
    · cases (Prod.mk.inj heq).2; exact hwork
    · exact absurd rfl (hfresh (h, w') hmem)

private abbrev DispatchLoop1Args :=
  core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_1 ×
    alloc.vec.Vec parse.Dispatched

private theorem dispatch_loop1_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {batch : parse.Batch}
    {iter : core.ops.range.Range Usize} {work : parse.Input.dispatch_batch.closure_1}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    (hact : ActiveBatch s₀ k g batch s dispatched.val.length)
    (hwork : work.1 = batch.env ∧ work.2.1 = batch.jobs ∧ work.2.2.1 = batch.order)
    (hreg : ∀ d ∈ dispatched.val, (∃ w, (d.handle, w) ∈ σ.handles) ∧
      ∀ w, (d.handle, w) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch w)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L008_1
      iter s work dispatched) used rest (r, s')) :
    (∀ dVec, r = .Ok dVec →
      ActiveBatch s₀ k g batch s' dVec.val.length ∧
      ∀ d ∈ dVec.val, (∃ w, (d.handle, w) ∈ σ'.handles) ∧
        ∀ w, (d.handle, w) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch w) ∧
    (∀ err, r = .Err err → ActiveBatch s₀ k g batch s' 0) := by
  let spec := fun (_ : Unit) (args : DispatchLoop1Args)
      (cursor : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
      (tail : Cursor pureSignature) =>
    ∃ consumed, cursor = consumed ++ tail ∧
      ∀ σ σ', SimpleReplies pureSessionProgram.closures o σ consumed σ' →
        ActiveBatch s₀ k g batch args.2.1 args.2.2.2.val.length →
        (args.2.2.1.1 = batch.env ∧ args.2.2.1.2.1 = batch.jobs ∧ args.2.2.1.2.2.1 = batch.order) →
        (∀ d ∈ args.2.2.2.val, (∃ w, (d.handle, w) ∈ σ.handles) ∧
          ∀ w, (d.handle, w) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch w) →
        (∀ dVec, out.1 = .Ok dVec →
          ActiveBatch s₀ k g batch out.2 dVec.val.length ∧
          ∀ d ∈ dVec.val, (∃ w, (d.handle, w) ∈ σ'.handles) ∧
            ∀ w, (d.handle, w) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch w) ∧
        (∀ err, out.1 = .Err err → ActiveBatch s₀ k g batch out.2 0)
  suffices known : spec () (iter, s, work, dispatched) (used ++ rest) (r, s') rest by
    obtain ⟨consumed, hcur, post⟩ := known
    have hu := List.append_cancel_right hcur
    subst consumed
    exact post σ σ' hq hact hwork hreg
  erw [Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L008_1.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hrun
  intro _ args calls ih start out tail run
  rcases args with ⟨it, cur, wClos, disp⟩
  dsimp only at run
  obtain ⟨⟨opt, nextIt⟩, hNext, run⟩ := bind_lift_ok run
  cases opt with
  | none =>
    obtain ⟨hOk, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hOk
    refine ⟨[], rfl, fun σ σ' hq hact _ hreg => ?_⟩
    cases hq
    exact ⟨fun dVec he => by cases core.result.Result.Ok.inj he; exact ⟨hact, hreg⟩,
      fun _ he => by cases he⟩
  | some wid =>
    obtain ⟨⟨⟨child, lease⟩, owner⟩, hFork, run1⟩ := bind_lift_ok run
    dsimp only at run1
    obtain ⟨⟨store, midS⟩, midC1, hPoolRun, run2⟩ := bind_body_ok run1
    obtain ⟨prePool, rfl⟩ := body_prefix _ _ hPoolRun
    obtain ⟨⟨wVal, wClos1⟩, hClosCall, run3⟩ := bind_lift_ok run2
    dsimp only at run3
    obtain ⟨ret, midC2, hReadRun, run4⟩ := bind_body_ok run3
    obtain ⟨tk, rfl⟩ := body_read_ok hReadRun
    cases ret with
    | Ok h =>
      obtain ⟨disp1, hPush, run5⟩ := bind_lift_ok run4
      obtain ⟨consumedTail, rfl, postTail⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run5)
      refine ⟨prePool ++ (⟨.checkersRun, (midS.checkers, wVal), .Ok h, tk⟩ :: consumedTail),
        by simp [List.append_assoc], fun σ σ' hq hact hwClos hreg => ?_⟩
      obtain ⟨σ1, hqPool, hqAfterPool⟩ := SimpleReplies.split hq
      cases hqAfterPool with
      | cons hRep hqTail =>
        cases hRep with
        | runOk hFresh =>
          have hPoolSrc := pooled_store_src (Leap.Host.PureRun.SimpleReplies.allLegal hqPool)
            (body_truncate _ hPoolRun)
          have hHandles1 := pooled_store_handles_eq hqPool hPoolRun
          obtain ⟨hAct1, hcPhys, hcNames, hcFork, hcHints⟩ := hact.fork_leased hFork
          obtain ⟨⟨rem, hMidEq, hRemPool⟩, hPoolPhys, hPoolEntry⟩ :=
            pooled_store_ok (s := { cur with t := owner })
              hAct1.pool hAct1.baseHolder hPoolSrc
          have hAct2 : ActiveBatch s₀ k g batch midS disp1.val.length := by
            have hlen : disp1.val.length = disp.val.length + 1 := by
              rw [dispatch_vec_push_val hPush]; simp
            rw [hlen, hMidEq]
            exact hAct1.withPool hRemPool
          unfold parse.Input.dispatch_batch.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoreWork.call_mut at hClosCall
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hClosCall
          obtain ⟨hwValEq, hClosEq⟩ := Prod.mk.inj (Result.ok_injective hClosCall)
          subst hClosEq
          have hWReady := dispatch_step_workReady (work := wVal) hAct1 hcPhys hcNames hcFork hcHints
            hPoolPhys hPoolEntry
            ⟨by rw [← hwValEq]; exact hwClos.2.1,
             by rw [← hwValEq]; exact hwClos.2.2,
             by rw [← hwValEq]; exact hwClos.1,
             by rw [← hwValEq],
             by rw [← hwValEq]⟩
          have hWorkRuns : WorkRunsOK o s₀ g.rows batch wVal := work_run_soundP hact.entry hWReady
          have hReg1 := dispatch_handles_push hPush hFresh hWorkRuns
            (fun d hd => by rw [hHandles1]; exact hreg d hd)
          exact postTail _ _ hqTail hAct2 hwClos hReg1
    | Err e =>
      obtain ⟨tRet, hRetire, run5⟩ := bind_lift_ok run4
      obtain ⟨joined, midC3, hJoinRun, run6⟩ := bind_body_ok run5
      obtain ⟨preJoin, rfl⟩ := body_prefix _ _ hJoinRun
      obtain ⟨hDone, rfl⟩ := MBody.evalWith_lift_ok run6
      obtain ⟨errStr, _, hDone⟩ := bind_eq_ok hDone
      cases Result.ok_injective hDone
      refine ⟨prePool ++ (⟨.checkersRun, (midS.checkers, wVal), .Err e, tk⟩ :: preJoin),
        by simp [List.append_assoc], fun σ σ' hq hact _ hreg => ?_⟩
      obtain ⟨σ1, hqPool, hqAfterPool⟩ := SimpleReplies.split hq
      cases hqAfterPool with
      | cons hRep hqJoin =>
        cases hRep with
        | runErr =>
          have hPoolSrc := pooled_store_src (Leap.Host.PureRun.SimpleReplies.allLegal hqPool)
            (body_truncate _ hPoolRun)
          have hHandles1 := pooled_store_handles_eq hqPool hPoolRun
          obtain ⟨hAct1, _, _, _, _⟩ := hact.fork_leased hFork
          obtain ⟨⟨rem, hMidEq, hRemPool⟩, _, _⟩ :=
            pooled_store_ok (s := { cur with t := owner })
              hAct1.pool hAct1.baseHolder hPoolSrc
          subst hMidEq
          have hAct2 : ActiveBatch s₀ k g batch { cur with t := owner, stores := rem } (disp.val.length + 1) :=
            hAct1.withPool hRemPool
          have hActRet : ActiveBatch s₀ k g batch { cur with t := tRet, stores := rem } disp.val.length := by
            have hr := ActiveBatch.retire_store (large := false) hAct2 hRetire hRemPool
            simpa only [Bool.or_false] using hr
          have hAct0 := join_abandoned_frameP hActRet
            (fun d hd w hw => (hreg d hd).2 w (hHandles1 ▸ hw)) hqJoin hJoinRun
          exact ⟨(fun _ he => by cases he), fun _ _ => hAct0⟩

private abbrev DispatchLoop3Args :=
  core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_3 ×
    alloc.vec.Vec parse.Dispatched

private theorem dispatch_loop3_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {batch : parse.Batch}
    {iter : core.ops.range.Range Usize} {work : parse.Input.dispatch_batch.closure_3}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    (hact : ActiveBatch s₀ k g batch s dispatched.val.length)
    (hwork : work.1 = batch.env ∧ work.2.1 = batch.jobs ∧ work.2.2.1 = batch.order)
    (hreg : ∀ d ∈ dispatched.val, (∃ w, (d.handle, w) ∈ σ.handles) ∧
      ∀ w, (d.handle, w) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch w)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L008_1
      iter s work dispatched) used rest (r, s')) :
    (∀ dVec, r = .Ok dVec →
      ActiveBatch s₀ k g batch s' dVec.val.length ∧
      ∀ d ∈ dVec.val, (∃ w, (d.handle, w) ∈ σ'.handles) ∧
        ∀ w, (d.handle, w) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch w) ∧
    (∀ err, r = .Err err → ActiveBatch s₀ k g batch s' 0) := by
  let spec := fun (_ : Unit) (args : DispatchLoop3Args)
      (cursor : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
      (tail : Cursor pureSignature) =>
    ∃ consumed, cursor = consumed ++ tail ∧
      ∀ σ σ', SimpleReplies pureSessionProgram.closures o σ consumed σ' →
        ActiveBatch s₀ k g batch args.2.1 args.2.2.2.val.length →
        (args.2.2.1.1 = batch.env ∧ args.2.2.1.2.1 = batch.jobs ∧ args.2.2.1.2.2.1 = batch.order) →
        (∀ d ∈ args.2.2.2.val, (∃ w, (d.handle, w) ∈ σ.handles) ∧
          ∀ w, (d.handle, w) ∈ σ.handles → WorkRunsOK o s₀ g.rows batch w) →
        (∀ dVec, out.1 = .Ok dVec →
          ActiveBatch s₀ k g batch out.2 dVec.val.length ∧
          ∀ d ∈ dVec.val, (∃ w, (d.handle, w) ∈ σ'.handles) ∧
            ∀ w, (d.handle, w) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch w) ∧
        (∀ err, out.1 = .Err err → ActiveBatch s₀ k g batch out.2 0)
  suffices known : spec () (iter, s, work, dispatched) (used ++ rest) (r, s') rest by
    obtain ⟨consumed, hcur, post⟩ := known
    have hu := List.append_cancel_right hcur
    subst consumed
    exact post σ σ' hq hact hwork hreg
  erw [Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L008_1.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () _ _ _ _ hrun
  intro _ args calls ih start out tail run
  rcases args with ⟨it, cur, wClos, disp⟩
  dsimp only at run
  obtain ⟨⟨opt, nextIt⟩, hNext, run⟩ := bind_lift_ok run
  cases opt with
  | none =>
    obtain ⟨hOk, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hOk
    refine ⟨[], rfl, fun σ σ' hq hact _ hreg => ?_⟩
    cases hq
    exact ⟨fun dVec he => by cases core.result.Result.Ok.inj he; exact ⟨hact, hreg⟩,
      fun _ he => by cases he⟩
  | some wid =>
    obtain ⟨⟨⟨child, lease⟩, owner⟩, hFork, run1⟩ := bind_lift_ok run
    dsimp only at run1
    obtain ⟨⟨store, midS⟩, midC1, hPoolRun, run2⟩ := bind_body_ok run1
    obtain ⟨prePool, rfl⟩ := body_prefix _ _ hPoolRun
    obtain ⟨⟨wVal, wClos1⟩, hClosCall, run3⟩ := bind_lift_ok run2
    dsimp only at run3
    obtain ⟨ret, midC2, hReadRun, run4⟩ := bind_body_ok run3
    obtain ⟨tk, rfl⟩ := body_read_ok hReadRun
    cases ret with
    | Ok h =>
      obtain ⟨disp1, hPush, run5⟩ := bind_lift_ok run4
      obtain ⟨consumedTail, rfl, postTail⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run5)
      refine ⟨prePool ++ (⟨.checkersRun, (midS.checkers, wVal), .Ok h, tk⟩ :: consumedTail),
        by simp [List.append_assoc], fun σ σ' hq hact hwClos hreg => ?_⟩
      obtain ⟨σ1, hqPool, hqAfterPool⟩ := SimpleReplies.split hq
      cases hqAfterPool with
      | cons hRep hqTail =>
        cases hRep with
        | runOk hFresh =>
          have hPoolSrc := pooled_store_src (Leap.Host.PureRun.SimpleReplies.allLegal hqPool)
            (body_truncate _ hPoolRun)
          have hHandles1 := pooled_store_handles_eq hqPool hPoolRun
          obtain ⟨hAct1, hcPhys, hcNames, hcFork, hcHints⟩ := hact.fork_leased hFork
          obtain ⟨⟨rem, hMidEq, hRemPool⟩, hPoolPhys, hPoolEntry⟩ :=
            pooled_store_ok (s := { cur with t := owner })
              hAct1.pool hAct1.baseHolder hPoolSrc
          have hAct2 : ActiveBatch s₀ k g batch midS disp1.val.length := by
            have hlen : disp1.val.length = disp.val.length + 1 := by
              rw [dispatch_vec_push_val hPush]; simp
            rw [hlen, hMidEq]
            exact hAct1.withPool hRemPool
          unfold parse.Input.dispatch_batch.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoreWork.call_mut at hClosCall
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hClosCall
          obtain ⟨hwValEq, hClosEq⟩ := Prod.mk.inj (Result.ok_injective hClosCall)
          subst hClosEq
          have hWReady := dispatch_step_workReady (work := wVal) hAct1 hcPhys hcNames hcFork hcHints
            hPoolPhys hPoolEntry
            ⟨by rw [← hwValEq]; exact hwClos.2.1,
             by rw [← hwValEq]; exact hwClos.2.2,
             by rw [← hwValEq]; exact hwClos.1,
             by rw [← hwValEq],
             by rw [← hwValEq]⟩
          have hWorkRuns : WorkRunsOK o s₀ g.rows batch wVal := work_run_soundP hact.entry hWReady
          have hReg1 := dispatch_handles_push hPush hFresh hWorkRuns
            (fun d hd => by rw [hHandles1]; exact hreg d hd)
          exact postTail _ _ hqTail hAct2 hwClos hReg1
    | Err e =>
      obtain ⟨tRet, hRetire, run5⟩ := bind_lift_ok run4
      obtain ⟨joined, midC3, hJoinRun, run6⟩ := bind_body_ok run5
      obtain ⟨preJoin, rfl⟩ := body_prefix _ _ hJoinRun
      obtain ⟨hDone, rfl⟩ := MBody.evalWith_lift_ok run6
      obtain ⟨errStr, _, hDone⟩ := bind_eq_ok hDone
      cases Result.ok_injective hDone
      refine ⟨prePool ++ (⟨.checkersRun, (midS.checkers, wVal), .Err e, tk⟩ :: preJoin),
        by simp [List.append_assoc], fun σ σ' hq hact _ hreg => ?_⟩
      obtain ⟨σ1, hqPool, hqAfterPool⟩ := SimpleReplies.split hq
      cases hqAfterPool with
      | cons hRep hqJoin =>
        cases hRep with
        | runErr =>
          have hPoolSrc := pooled_store_src (Leap.Host.PureRun.SimpleReplies.allLegal hqPool)
            (body_truncate _ hPoolRun)
          have hHandles1 := pooled_store_handles_eq hqPool hPoolRun
          obtain ⟨hAct1, _, _, _, _⟩ := hact.fork_leased hFork
          obtain ⟨⟨rem, hMidEq, hRemPool⟩, _, _⟩ :=
            pooled_store_ok (s := { cur with t := owner })
              hAct1.pool hAct1.baseHolder hPoolSrc
          subst hMidEq
          have hAct2 : ActiveBatch s₀ k g batch { cur with t := owner, stores := rem } (disp.val.length + 1) :=
            hAct1.withPool hRemPool
          have hActRet : ActiveBatch s₀ k g batch { cur with t := tRet, stores := rem } disp.val.length := by
            have hr := ActiveBatch.retire_store (large := false) hAct2 hRetire hRemPool
            simpa only [Bool.or_false] using hr
          have hAct0 := join_abandoned_frameP hActRet
            (fun d hd w hw => (hreg d hd).2 w (hHandles1 ▸ hw)) hqJoin hJoinRun
          exact ⟨(fun _ he => by cases he), fun _ _ => hAct0⟩

/-- Dispatch records the live owner and the work of each registered handle. -/
theorem dispatch_batch_phys_frameP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s₀ s' : parse.Input} {k : Model.K} {g : RepGhost}
    {storeBudget : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (entry : FlushInput s₀ k g)
    (legal : SimpleReplies pureSessionProgram.closures o σ used σ')
    (run : BodyRun (Twin.Body.Kernel.parse.Input.dispatch_batch
      { s₀ with transaction_failed := true } storeBudget useNsLex) used rest (r, s')) :
    (∀ dispatched batch, r = .Ok (dispatched, batch) →
      ActiveBatch s₀ k g batch s' dispatched.val.length ∧
      ∀ d ∈ dispatched.val, (∃ work, (d.handle, work) ∈ σ'.handles) ∧
        ∀ work, (d.handle, work) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch work) ∧
    (∀ err, r = .Err err → FlushFrame s₀ s' g) := by
  rw [Twin.Body.Kernel.parse.Input.dispatch_batch.eq_body] at run
  obtain ⟨tFrozen, qFreeze, qAfterFreeze, rfl, freezeRun, run⟩ := run.bind
  obtain ⟨σ1, freezeLegal, afterFreezeLegal⟩ := SimpleReplies.split legal
  have hFreeze := terms_freeze_src entry.phys.terms.store.terms.store.packed.base
    entry.phys.levelMapBase
    (Leap.Host.PureRun.SimpleReplies.allLegal freezeLegal) freezeRun.truncate
  obtain ⟨⟨vJobs, vEmpty⟩, hTake, run⟩ := run.lift_bind
  have hTakeEq : vJobs = s₀.jobs ∧ vEmpty = alloc.vec.Vec.new parse.Job := by
    unfold core.mem.take at hTake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hTake
    exact Prod.mk.inj (Result.ok_injective hTake).symm
  obtain ⟨rfl, rfl⟩ := hTakeEq
  obtain ⟨jobsArc, hJobsArc, run⟩ := run.lift_bind
  have hJobsEq : jobsArc = s₀.jobs := (Result.ok_injective hJobsArc).symm
  obtain ⟨sm, _, run⟩ := run.lift_bind
  obtain ⟨vLen, _, run⟩ := run.lift_bind
  obtain ⟨⟨vEmpty2, orderVec⟩, qOrder, qAfterOrder, rfl, orderRun, run⟩ := run.bind
  obtain ⟨σ2, _, afterOrderLegal⟩ := SimpleReplies.split afterFreezeLegal
  have hvEmpty2 : vEmpty2 = alloc.vec.Vec.new parse.Job := by
    by_cases hMin : vLen.len ≥ parse.REORDER_MIN_JOBS
    · have hOrd := (body_dite_pos hMin).symm.trans orderRun
      obtain ⟨_, _, _, hTail⟩ := body_bind_ok hOrd
      obtain ⟨hVal, _⟩ := body_lift_ok hTail
      exact (Prod.mk.inj (Result.ok_injective hVal)).1.symm
    · have hOrd := (body_dite_neg hMin).symm.trans orderRun
      obtain ⟨hVal, _⟩ := body_lift_ok hOrd
      obtain ⟨_, _, hVal⟩ := bind_eq_ok hVal
      obtain ⟨_, _, hVal⟩ := bind_eq_ok hVal
      exact (Prod.mk.inj (Result.ok_injective hVal)).1.symm
  subst hvEmpty2
  obtain ⟨orderArc, _, run⟩ := run.lift_bind
  obtain ⟨⟨⟨evSnap, snapLease⟩, evOwner⟩, qSnap, qAfterSnap, rfl, snapRun, run⟩ := run.bind
  obtain ⟨σ3, snapLegal, afterSnapLegal⟩ := SimpleReplies.split afterOrderLegal
  have hSnap := snapshot_for_checking_src
    (Leap.Host.PureRun.SimpleReplies.allLegal snapLegal) snapRun.truncate
  obtain ⟨jobsClone, hJobsClone, run⟩ := run.lift_bind
  have hJobsCloneEq : jobsClone = jobsArc := (Result.ok_injective hJobsClone).symm
  subst jobsClone
  obtain ⟨orderClone, hOrderClone, run⟩ := run.lift_bind
  have hOrderCloneEq : orderClone = orderArc := (Result.ok_injective hOrderClone).symm
  subst orderClone
  obtain ⟨_, _, run⟩ := run.lift_bind
  obtain ⟨_, _, run⟩ := run.lift_bind
  obtain ⟨workers, _, run⟩ := run.lift_bind
  obtain ⟨_, _, run⟩ := run.lift_bind
  let batch : parse.Batch :=
    { snapshot := snapLease
      jobs := jobsArc
      env := evSnap
      order := orderArc
      reordered := decide (vLen.len ≥ parse.REORDER_MIN_JOBS)
      store_base := storeBudget.1
      store_max := storeBudget.2 }
  have hAct0 : ActiveBatch s₀ k g batch
      { s₀ with
        transaction_failed := true,
        t := tFrozen,
        env := evOwner,
        jobs := alloc.vec.Vec.new parse.Job,
        stream_memo := sm } 0 :=
    ActiveBatch.of_dispatch_init entry hFreeze hSnap hJobsEq
  obtain ⟨⟨self1, dispRes⟩, dispRun, finalLift⟩ := run.bind_lift
  have hDispatch :
      (∀ dVec, dispRes = .Ok dVec →
        ActiveBatch s₀ k g batch self1 dVec.val.length ∧
        ∀ d ∈ dVec.val, (∃ w, (d.handle, w) ∈ σ'.handles) ∧
          ∀ w, (d.handle, w) ∈ σ'.handles → WorkRunsOK o s₀ g.rows batch w) ∧
      (∀ err, dispRes = .Err err → ActiveBatch s₀ k g batch self1 0) := by
    by_cases hOne : workers = 1#usize
    · have hD : BodyRun _ _ _ _ := (body_dite_pos hOne).symm.trans dispRun
      obtain ⟨⟨dRes, s2⟩, loopRun, retLift⟩ := hD.bind_lift
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective retLift)
      unfold Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L008_1 at loopRun
      exact dispatch_loop1_phys_frameP (batch := batch)
        (by simpa [alloc.vec.Vec.with_capacity] using hAct0)
        ⟨rfl, rfl, rfl⟩ (by simp [alloc.vec.Vec.with_capacity]) afterSnapLegal loopRun
    · have hD : BodyRun _ _ _ _ := (body_dite_neg hOne).symm.trans dispRun
      obtain ⟨_, _, hD⟩ := hD.lift_bind
      obtain ⟨_, qCol, qAfterCol, rfl, _, hD⟩ := hD.bind
      obtain ⟨σ4, _, afterColLegal⟩ := SimpleReplies.split afterSnapLegal
      obtain ⟨_, _, hD⟩ := hD.lift_bind
      obtain ⟨⟨dRes, s2⟩, loopRun, retLift⟩ := hD.bind_lift
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective retLift)
      unfold Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L008_1 at loopRun
      exact dispatch_loop3_phys_frameP (batch := batch)
        (by simpa [alloc.vec.Vec.with_capacity] using hAct0)
        ⟨rfl, rfl, rfl⟩ (by simp [alloc.vec.Vec.with_capacity]) afterColLegal loopRun
  cases dispRes with
  | Ok dispatched1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finalLift)
    refine ⟨fun d b he => ?_, fun _ he => by cases he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj he)
    exact hDispatch.1 dispatched1 rfl
  | Err e1 =>
    obtain ⟨self2, hRel, finalLift⟩ := bind_eq_ok finalLift
    obtain ⟨e2, _, finalLift⟩ := bind_eq_ok finalLift
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finalLift)
    refine ⟨(fun _ _ he => by cases he), fun _ _ => ?_⟩
    exact (releasedBatch_post (hDispatch.2 e1 rfl) hRel).1

/-- Ordered queued checks preserve the shared frame before the outer transaction result sets the poison flag. -/
theorem check_queued_with_order_simP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s out : parse.Input} {k : Model.K} {g : RepGhost} {budget : Usize × Usize} {lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (entry : FlushInput s k g) (safe : SafeRowsFor s k g) (inv : Model.Inv k)
    (legal : SimpleReplies pureSessionProgram.closures o σ used σ')
    (run : BodyRun (Twin.Body.Kernel.parse.Input.check_queued_with_order s budget lex) used rest (r, out)) :
    FlushFrame s out g ∧
    (r = .Ok () → k.FlushOK ∧ ArenasExtend out s ∧ out.jobs.val = [] ∧ FlushInput out k.flushed g) := by
  rw [Twin.Body.Kernel.parse.Input.check_queued_with_order.eq_body] at run
  obtain ⟨empty, hempty, run⟩ := run.lift_bind
  cases empty
  · rw [dite_eq_right Bool.false_ne_true] at run
    erw [Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L041_0.eq_body] at run
    obtain ⟨⟨settled, guarded⟩, body, ret⟩ := run.bind_lift
    have result : Result.ok (settled, { guarded with transaction_failed := false }) = .ok (r, out) := by
      simp only [core.mem.replace, entry.notFailed.1] at ret
      exact ret
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    erw [Twin.Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once.eq_body]
      at body
    obtain ⟨⟨dispatched, mid⟩, first, last, rfl, dispatch, settle⟩ := body.bind
    obtain ⟨_, dispatchLegal, settleLegal⟩ := SimpleReplies.split legal
    obtain ⟨dispatchedOK, dispatchError⟩ := dispatch_batch_phys_frameP entry dispatchLegal dispatch
    cases dispatched with
    | Err err =>
      obtain ⟨value, _⟩ := settle.lift
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective value)
      exact ⟨(dispatchError err rfl).failedFlag false, fun impossible => nomatch impossible⟩
    | Ok payload =>
      rcases payload with ⟨workers, batch⟩
      obtain ⟨active, registered⟩ := dispatchedOK workers batch rfl
      obtain ⟨frame, _, success⟩ := settle_batchP safe inv active
        (fun d hd => (registered d hd).2) settleLegal settle
      exact ⟨frame.failedFlag false, success⟩
  · rw [dite_eq_left rfl] at run
    obtain ⟨value, _⟩ := run.lift
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective value)
    unfold alloc.vec.Vec.is_empty at hempty
    have jobs := List.isEmpty_iff.mp (Result.ok_injective hempty)
    have checked := entry.jobs.model.all_checked_of_empty jobs
    have fixed : k.entries.map (fun e => { e with checked := true }) = k.entries := by
      calc
        _ = k.entries.map id := List.map_congr_left fun e mem => by
          have h := checked e mem
          cases e
          simp_all
        _ = _ := List.map_id _
    have flushed : k.flushed = k := by
      unfold Model.K.flushed
      rw [fixed]
    refine ⟨FlushFrame.refl entry, fun _ => ⟨?_, ArenasExtend.refl _, jobs, flushed.symm ▸ entry⟩⟩
    intro idx e atIdx unchecked
    exact (Bool.noConfusion (unchecked.symm.trans (checked e (List.mem_of_getElem? atIdx))))

/-- Ordered flush establishes the shared frame and records the poisoned result. -/
theorem flush_with_order_simP
    {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s out : parse.Input} {k : Model.K} {g : RepGhost} {useNsLex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s k g) (safe : SafeRowsFor s k g) (inv : Model.Inv k)
    (legal : SimpleReplies pureSessionProgram.closures o σ used σ')
    (run : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order s useNsLex) used rest (r, out)) :
    FlushPost s out k g r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at run
  obtain ⟨ready, hready, hrun⟩ := BodyRun.lift_bind run
  have hrdy : ready = .Ok () := by
    simp only [parse.transaction.Input.transaction_ready, hrep.notFailed.1, Bool.false_eq_true,
      ↓reduceIte] at hready
    exact (Result.ok_injective hready).symm
  subst ready
  obtain ⟨base, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨max, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨checked, mid⟩, first, last, rfl, hcheck, hfinish⟩ := BodyRun.bind hrun
  obtain ⟨_, hfirst, _⟩ := SimpleReplies.split legal
  obtain ⟨frame, hok⟩ := check_queued_with_order_simP hrep safe inv hfirst hcheck
  change BodyRun ((Leap.Host.Twin.Body.Kernel.core.result.Result.and_then.i3263203804.LeapRefinement.Host.Twin.Bodies.L042_0
    checked mid).bind fun result => Body.lift (parse.transaction.Input.transaction_result mid result)) _ _ _ at hfinish
  obtain ⟨post, hand, htransaction⟩ := BodyRun.bind_lift hfinish
  rw [Leap.Host.Twin.Body.Kernel.core.result.Result.and_then.i3263203804.LeapRefinement.Host.Twin.Bodies.L042_0.eq_body] at hand
  cases checked with
  | Ok u =>
    cases u
    obtain ⟨hflush, hback, hjobs, hrep'⟩ := hok rfl
    have hclique := hrep'.caches.entry.2
    obtain ⟨⟨result, flag⟩, hpair, hpost⟩ := BodyRun.bind_lift hand
    change BodyRun ((Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
      mid ()).bind fun result => Body.lift (Result.ok (result, false))) _ _ _ at hpair
    rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_body,
      Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete.eq_body, hclique] at hpair
    obtain ⟨value, hvalue, hpair⟩ := BodyRun.lift_bind hpair
    have hv : value = core.result.Result.Ok () := (Result.ok_injective hvalue).symm
    subst value
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (BodyRun.lift hpair).1)
    change Result.ok (core.result.Result.Ok ()) = Result.ok post at hpost
    have hpost' := (Result.ok_injective hpost).symm
    subst post
    have htrans : parse.transaction.Input.transaction_result mid (core.result.Result.Ok ()) =
        .ok (.Ok (), mid) := by
      simp [parse.transaction.Input.transaction_result, core.result.Result.is_err, bind_ok]
    have hout := Result.ok_injective (htrans.symm.trans htransaction)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
    exact ⟨frame, (fun _ => ⟨hflush, hback, hjobs, hrep'⟩), by simp⟩
  | Err err =>
    obtain ⟨⟨result, flag⟩, hpair, hpost⟩ := BodyRun.bind_lift hand
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (BodyRun.lift hpair).1)
    change Result.ok (core.result.Result.Err err) = Result.ok post at hpost
    have hpost' := (Result.ok_injective hpost).symm
    subst post
    have htrans : parse.transaction.Input.transaction_result mid (core.result.Result.Err err :
        core.result.Result Unit (error_ast.Error error.Diagnostic)) =
        .ok (.Err err, { mid with transaction_failed := true }) := by
      simp [parse.transaction.Input.transaction_result, core.result.Result.is_err, bind_ok]
    have hout := Result.ok_injective (htrans.symm.trans htransaction)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
    exact ⟨frame.failedFlag true, (fun impossible => nomatch impossible), fun _ _ => rfl⟩

/-! ### Checkpoint and rollback -/

section CheckpointReplay

private theorem environment_begin_src {o : Option InputId} {ev : env.Environment}
    {q rest : Cursor pureSignature}
    {out : core.result.Result Usize (error_ast.Error error.Diagnostic) × env.Environment}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.env.Environment.begin_transaction ev
      b.eval b.entry q = .ok (out, rest)) :
    env.Environment.begin_transaction ev = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.begin_transaction.eq_body] at run
  obtain ⟨_, noCompact, run⟩ := body_bind_lift_ok run
  obtain ⟨held, hheld, run⟩ := body_bind_lift_ok run
  unfold env.Environment.begin_transaction
  simp only [noCompact, bind_ok, hheld]
  by_cases declsHeld : held = true
  · rw [ite_eq_left declsHeld]
    exact (body_lift_ok ((body_dite_pos declsHeld).symm.trans run)).1
  · rw [ite_eq_right declsHeld]
    replace run := (body_dite_neg declsHeld).symm.trans run
    obtain ⟨namesHeld, hn, run⟩ := body_bind_lift_ok run
    rw [hn, bind_ok]
    by_cases names : namesHeld = true
    · rw [ite_eq_left names]
      exact (body_lift_ok ((body_dite_pos names).symm.trans run)).1
    · rw [ite_eq_right names]
      replace run := (body_dite_neg names).symm.trans run
      obtain ⟨frozenNames, _, freezeNames, run⟩ := body_bind_ok run
      rw [arena_freeze_name_src legal freezeNames, bind_ok]
      have legal := cursor_after legal freezeNames
      rcases frozenNames with ⟨namesReady, namesArena⟩
      obtain ⟨_, namesOK, run⟩ := body_bind_lift_ok run
      change (massert (namesReady = true) >>= _) = .ok out
      rw [namesOK, bind_tc_ok]
      obtain ⟨frozenKeys, _, freezeKeys, run⟩ := body_bind_ok run
      rw [arena_freeze_name_key_src legal freezeKeys, bind_ok]
      have legal := cursor_after legal freezeKeys
      rcases frozenKeys with ⟨keysReady, keysArena⟩
      obtain ⟨_, keysOK, run⟩ := body_bind_lift_ok run
      change (massert (keysReady = true) >>= _) = .ok out
      rw [keysOK, bind_tc_ok]
      obtain ⟨decls, _, borrowDecls, run⟩ := body_bind_ok run
      rw [Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap legal borrowDecls, bind_ok]
      have legal := cursor_after legal borrowDecls
      rcases decls with ⟨declTable, declWrite⟩
      obtain ⟨journal, journalRun, run⟩ := body_bind_lift_ok run
      change (storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash declTable >>= _) = .ok out
      rw [journalRun, bind_tc_ok]
      obtain ⟨nameMap, _, borrowNameMap, run⟩ := body_bind_ok run
      rw [Leap.Host.Accessors.arc_exclusive_mut_transfer .nameMap legal borrowNameMap, bind_ok]
      exact (body_lift_ok run).1

/-- `rep_checkpoint_ok` for the body run of `checkpoint_after_flush` on a legal cursor (it reaches capacity sites, so it has no source equation). -/
theorem rep_checkpoint_okP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    {tid : TokenId}
    (hrep : Rep s k g ctr)
    (hquiesc : s.jobs.val = [])
    (hown : ctr < cp.owner.val)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q = .ok (.Ok cp, s')) :
    ∃ (e0 : env.Environment),
      let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
      let k' : Model.K := { k with marks := k.entries.length :: k.marks }
      let g' : RepGhost := { g with marks := m :: g.marks }
      owner = some cp.owner ∧ Rep s' k' g' cp.owner.val ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at run
  obtain ⟨request, requestRun, run⟩ := body_bind_lift_ok run
  cases request with
  | Err err =>
    obtain ⟨out, _⟩ := body_lift_ok run
    obtain ⟨_, _, out⟩ := bind_eq_ok out
    cases (Prod.mk.inj (Result.ok_injective out)).1
  | Ok id =>
    obtain ⟨t, afterFreeze, freezeRun, run⟩ := body_bind_ok run
    obtain ⟨out, _, beginRun, run⟩ := body_bind_ok run
    obtain ⟨ret, _⟩ := body_lift_ok run
    obtain ⟨front, eq⟩ := body_prefix _ _ freezeRun
    have beginLegal : AllReplies (LegalReply pureSessionProgram.closures o) afterFreeze := by
      rw [eq] at hq
      exact allReplies_suffix hq
    have source : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s') := by
      unfold parse.transaction.Input.checkpoint_after_flush
      have hp := hrep.2.2.1.core
      have frozen := terms_freeze_src hp.terms.store.terms.store.packed.base
        (fun fm hfm => by have hlm := hp.unpacked.2.2.2.2.2.2.2.2.1; rw [hlm] at hfm; cases hfm)
        hq freezeRun
      have beginning := environment_begin_src beginLegal beginRun
      simp only [requestRun, frozen, beginning, bind_ok]
      exact ret
    obtain ⟨e0, rep, forward, backward⟩ := rep_checkpoint_ok (tid := tid) hrep hquiesc hown source
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ownerEq, _, _, _, _, _, _, _, _, _, cpEq⟩ :=
      checkpoint_after_flush_steps source
    refine ⟨e0, ?_, rep, forward, backward⟩
    rw [ownerEq, cpEq]

end CheckpointReplay

private theorem checkpoint_held_of_empty {ledger : env.MapLedger} (empty : ledger.holders.val = []) :
    env.MapLedger.held ledger = .ok false := by
  unfold env.MapLedger.held env.MapLedger.entry
  rw [env.MapLedger.entry_loop]
  simp [alloc.vec.Vec.len, empty, core.option.Option.is_some, bind_ok]

private theorem begin_transaction_readyP {s : parse.Input} {ev : env.Environment}
    {q rest : Cursor pureSignature} {err : error_ast.Error error.Diagnostic}
    (unleased : Unleased s)
    (run : let b := Twin.Body.Kernel.env.Environment.begin_transaction s.env
      b.eval b.entry q = .ok ((.Err err, ev), rest)) :
    False := by
  rw [Twin.Body.Kernel.env.Environment.begin_transaction.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨declsHeld, hdecls, run⟩ := body_bind_lift_ok run
  have decls : env.Environment.decls_held { s.env with checking_cache := none } = .ok false := by
    unfold env.Environment.decls_held
    change Std.bind (env.MapLedger.held s.env.decls_ledger)
      (fun b => if b then Result.ok true else Result.ok (decide (s.env.saved_decls_undo > 0#usize))) = _
    rw [checkpoint_held_of_empty unleased.1, bind_ok]
    simp [unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have noDecls : declsHeld = false := Result.ok_injective (hdecls.symm.trans decls)
  subst declsHeld
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨namesHeld, hnames, run⟩ := body_bind_lift_ok run
  have noNames : namesHeld = false :=
    Result.ok_injective (hnames.symm.trans (checkpoint_held_of_empty unleased.2.1))
  subst namesHeld
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨tail, _⟩ := Leap.Host.PureRun.body_lift_ok run
  iterate 3 obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  cases (Prod.mk.inj (Result.ok_injective tail)).1

/-- A refused `checkpoint_after_flush` leaves a represented,
quiescent input unchanged. The environment has no map holders, so the journal-start checks
cannot refuse after the identity draw succeeds. -/
theorem rep_checkpoint_after_flush_errP
    {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {owner : Option U64} {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q =
      .ok (.Err err, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at run
  obtain ⟨draw, _, run⟩ := body_bind_lift_ok run
  cases draw with
  | Err reason =>
    obtain ⟨output, _⟩ := Leap.Host.PureRun.body_lift_ok run
    obtain ⟨_, _, output⟩ := bind_eq_ok output
    cases Result.ok_injective output
    exact ⟨hrep, ArenasExtend.refl _⟩
  | Ok owner =>
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨⟨started, ev⟩, _, start, run⟩ := body_bind_ok run
    cases started with
    | Err refusal =>
      exact (begin_transaction_readyP hrep.2.2.1.core.unleased start).elim
    | Ok names =>
      obtain ⟨output, _⟩ := Leap.Host.PureRun.body_lift_ok run
      iterate 7 obtain ⟨_, _, output⟩ := bind_eq_ok output
      cases (Prod.mk.inj (Result.ok_injective output)).1

set_option hygiene false in
local macro "replay_arena_truncate" kind:term " using " equation:ident : tactic => `(tactic| (
  dsimp only at run
  rw [$equation:ident] at run
  rw [verified_arena.Arena.truncate.eq_def]
  obtain ⟨_, base, run⟩ := body_bind_lift_ok run
  rw [base, bind_ok]
  obtain ⟨length, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  by_cases tailOnly : n ≥ length
  · rw [ite_eq_left tailOnly]
    simpa only [base, len, bind_ok] using (body_lift_ok ((body_dite_pos tailOnly).symm.trans run)).1
  rw [ite_eq_right tailOnly]
  replace run := (body_dite_neg tailOnly).symm.trans run
  by_cases isPrivate : s.private = true
  · rw [ite_eq_left isPrivate]
    exact (body_lift_ok ((body_dite_pos isPrivate).symm.trans run)).1
  rw [ite_eq_right isPrivate]
  replace run := (body_dite_neg isPrivate).symm.trans run
  obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
  rw [test, bind_ok]
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    replace run := (body_dite_pos isEmpty).symm.trans run
    by_cases leased : s.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨_, _, borrow, run⟩ := body_bind_ok run
    rw [Leap.Host.Accessors.arc_exclusive_mut_transfer $kind legal borrow, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right isEmpty]
    exact (body_lift_ok ((body_dite_neg isEmpty).symm.trans run)).1))

private theorem truncate_rollback_names_src {s : verified_arena.Arena (alloc.sync.Arc Str)}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)} {n : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.truncate.i3862369679.LeapRefinement.Host.Twin.Bodies.L000_1 s n
      b.eval b.entry q = .ok (out, rest)) :
    s.truncate n = .ok out := by
  replay_arena_truncate .nameBase using Twin.Body.Kernel.verified_arena.Arena.truncate.i3862369679.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem truncate_rollback_keys_src {s : verified_arena.Arena env.NameKey}
    {out : Bool × verified_arena.Arena env.NameKey} {n : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.truncate.i433173454.LeapRefinement.Host.Twin.Bodies.L000_1 s n
      b.eval b.entry q = .ok (out, rest)) :
    s.truncate n = .ok out := by
  replay_arena_truncate .nameKeyBase using Twin.Body.Kernel.verified_arena.Arena.truncate.i433173454.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem environment_rollback_src {o : Option InputId} {ev out : env.Environment}
    {q rest : Cursor pureSignature} {n : Usize}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.env.Environment.rollback_transaction ev n
      b.eval b.entry q = .ok (out, rest)) :
    env.Environment.rollback_transaction ev n = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.rollback_transaction.eq_body] at run
  obtain ⟨_, held, run⟩ := body_bind_lift_ok run
  obtain ⟨_, exclusiveDecls, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨label, seed⟩, newDeclLabel, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨declTable, putDecls⟩, _, declBorrow, run⟩ := body_bind_ok run
  have declsBorrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap legal declBorrow
  have legal := cursor_after legal declBorrow
  obtain ⟨_, declsRolled, run⟩ := body_bind_lift_ok run
  obtain ⟨_, namesHeld, run⟩ := body_bind_lift_ok run
  obtain ⟨_, exclusiveNames, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨nameLabel, nextSeed⟩, newNameLabel, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨nameTable, putNames⟩, _, namesBorrow, run⟩ := body_bind_ok run
  have namesBorrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer .nameMap legal namesBorrow
  have legal := cursor_after legal namesBorrow
  obtain ⟨_, namesRolled, run⟩ := body_bind_lift_ok run
  obtain ⟨_, internRolled, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨namesReady, namesFrozen⟩, _, freezeNames, run⟩ := body_bind_ok run
  have namesFroze := arena_freeze_name_src legal freezeNames
  have legal := cursor_after legal freezeNames
  obtain ⟨_, namesFrozenOK, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨keysReady, keysFrozen⟩, _, freezeKeys, run⟩ := body_bind_ok run
  have keysFroze := arena_freeze_name_key_src legal freezeKeys
  have legal := cursor_after legal freezeKeys
  obtain ⟨_, keysFrozenOK, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨canCut, cutNames⟩, _, namesCut, run⟩ := body_bind_ok run
  have namesCutSource := truncate_rollback_names_src legal namesCut
  have legal := cursor_after legal namesCut
  obtain ⟨_, namesCutOK, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨keysCut, cutKeys⟩, _, keysCutRun, run⟩ := body_bind_ok run
  have keysCutSource := truncate_rollback_keys_src legal keysCutRun
  unfold env.Environment.rollback_transaction
  simp only [Aeneas.Std.uncurry_apply_pair, held, exclusiveDecls, newDeclLabel, declsBorrowed,
    declsRolled, namesHeld, exclusiveNames, newNameLabel, namesBorrowed, namesRolled, internRolled,
    namesFroze, namesFrozenOK, keysFroze, keysFrozenOK, namesCutSource, namesCutOK, keysCutSource, bind_ok]
  exact (body_lift_ok run).1


private theorem rollback_idle_views_src {q rest : Cursor pureSignature}
    {views out : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} (idle : mark.current = none)
    (run : let b := Twin.Body.Kernel.parse.views.ModuleViews.rollback views t ev mark
      b.eval b.entry q = .ok (out, rest)) :
    parse.views.ModuleViews.rollback views t ev mark = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.views.ModuleViews.rollback.eq_body] at run
  unfold parse.views.ModuleViews.rollback
  iterate 12
    obtain ⟨_, ran, run⟩ := body_bind_lift_ok run
    rw [ran, bind_ok]
  obtain ⟨⟨imports, partials⟩, lists, run⟩ := body_bind_lift_ok run
  simp only [lists, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨cleared, clear, run⟩ := body_bind_lift_ok run
  have current : cleared.current = none := by
    unfold parse.views.ModuleViews.clear_view at clear
    unwind clear
    all_goals cases Result.ok_injective clear; exact idle
  rw [clear, bind_ok]
  have noView : ¬ core.option.Option.is_some cleared.current = true := by
    simp [current, core.option.Option.is_some]
  rw [ite_eq_right noView]
  exact (body_lift_ok ((body_dite_neg noView).symm.trans run)).1

/-- `rep_rollback_owned` for the rollback body run on a legal cursor (it reaches capacity sites). -/
theorem rep_rollback_ownedP
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {m : SavedMark}
    {rest : List SavedMark}
    {rows : U32 → Option env.Decl}
    {ctr : Nat}
    {cut : Nat}
    {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hc : RepCachesFailed s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s m.cp) q = .ok (.Ok (), s')) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  obtain ⟨restCursor, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at run
  obtain ⟨r, owns, run⟩ := body_bind_lift_ok run
  cases r with
  | Err err =>
    obtain ⟨out, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective out)).1
  | Ok u =>
    obtain ⟨jobs, jobsClear, run⟩ := body_bind_lift_ok run
    obtain ⟨cleared, cachesClear, run⟩ := body_bind_lift_ok run
    have clearedShape : cleared = { s with
        jobs := jobs
        stores := cleared.stores
        package_verdicts := cleared.package_verdicts } := by
      unfold parse.transaction.Input.clear_checking_stores at cachesClear
      obtain ⟨_, _, out⟩ := bind_eq_ok cachesClear
      obtain ⟨_, _, out⟩ := bind_eq_ok out
      cases Result.ok_injective out
      rfl
    obtain ⟨frozen, _, freeze, run⟩ := body_bind_ok run
    have termsEq := congrArg parse.Input.t clearedShape
    change cleared.t = s.t at termsEq
    have frozenRun := freeze
    rw [termsEq] at frozenRun
    have frozenSource : term.Terms.freeze s.t = .ok frozen :=
      terms_freeze_src (s := s) hp.terms.store.terms.store.packed.base
        (fun fm hfm => by have hlm := hp.unpacked.2.2.2.2.2.2.2.2.1; rw [hlm] at hfm; cases hfm)
        hq frozenRun
    have frozenPhysical := (terms_freeze_phys_frame hp.terms hp.termNames frozenSource).1
    have frozenBacking := terms_freeze_backing frozenSource
    have frozenUnpacked : InputUnpacked { s with t := frozen } :=
      InputUnpacked.of_backing hp.unpacked (by simp [EnvBackingKept]) frozenBacking
    have legal := cursor_after hq freeze
    obtain ⟨rewound, _, rewind, run⟩ := body_bind_ok run
    have rewindSource := Leap.Host.Transfer.term.Terms.rewind_unpacked_src
      frozenPhysical.store.terms.store
      frozenUnpacked.2.2.2.2.2.2.2.2.1 legal rewind
    have legal := cursor_after legal rewind
    obtain ⟨scratch, forgotten, run⟩ := body_bind_lift_ok run
    have scratchShape :
        scratch = { cleared with t := rewound, fingerprints := scratch.fingerprints } := by
      unfold declaration.identical.Input.forget_fingerprints at forgotten
      obtain ⟨_, _, out⟩ := bind_eq_ok forgotten
      cases Result.ok_injective out
      rfl
    obtain ⟨ev, _, rollEnv, run⟩ := body_bind_ok run
    have scratchEnv := congrArg parse.Input.env scratchShape
    change scratch.env = cleared.env at scratchEnv
    have clearedEnv := congrArg parse.Input.env clearedShape
    change cleared.env = s.env at clearedEnv
    have rollEnvSource := environment_rollback_src (ev := { s.env with checking_cache := none })
      legal (by rwa [scratchEnv, clearedEnv] at rollEnv)
    have legal := cursor_after legal rollEnv
    obtain ⟨names, nameIndex, run⟩ := body_bind_lift_ok run
    obtain ⟨levels, levelIndex, run⟩ := body_bind_lift_ok run
    obtain ⟨exprs, nodeIndex, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨undo, undoTail⟩, undoRun, run⟩ := body_bind_lift_ok run
    obtain ⟨depStack, rollDeps, run⟩ := body_bind_lift_ok run
    obtain ⟨deps, trimDeps, run⟩ := body_bind_lift_ok run
    obtain ⟨paramsOk, exprParams, run⟩ := body_bind_lift_ok run
    obtain ⟨streamParamsOk, streamParams, run⟩ := body_bind_lift_ok run
    obtain ⟨streamDepsOk, streamDeps, run⟩ := body_bind_lift_ok run
    obtain ⟨masks, levelMasks, run⟩ := body_bind_lift_ok run
    obtain ⟨views, _, rollViews, run⟩ := body_bind_ok run
    have markIdle : m.cp.views.current = none := hm.savedIdle m (List.mem_cons_self ..)
    have viewsSource := rollback_idle_views_src markIdle rollViews
    have legal := cursor_after legal rollViews
    have viewsIdle : ViewsIdle { scratch with views := views } rest.length :=
      rollback_views_idle (m := m) (hm.views.congr (by rw [scratchShape, clearedShape])
        (by rw [scratchShape, clearedShape])) markIdle viewsSource
    have kept := env_rollback_backing rollEnvSource
    have nameFlat : ev.name_map.flat = none := by
      have packed := kept.2.2.2.2.2.2.1
      rw [hp.unpacked.2.2.2.2.2.2.2.2.2.2.2.1] at packed
      exact Option.isNone_iff_eq_none.mp packed
    have declFlat : ev.decls.flat = none := by
      have packed := kept.2.2.2.2.2.2.2.2.1
      rw [hp.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2] at packed
      exact Option.isNone_iff_eq_none.mp packed
    obtain ⟨refreshed, _, refresh, run⟩ := body_bind_ok run
    let beforeRefresh : parse.Input := { scratch with
      env := ev, names := names, levels := levels, exprs := exprs, count := m.cp.count, recording_deps := false,
      stream_memo := { param_ok := streamParamsOk, deps_ok := streamDepsOk },
      dependencies := deps, level_masks := masks, expr_param_ok := paramsOk,
      dependency_undo := undoTail, string_package := m.cp.string_package, views := views }
    have idle : ViewsIdle beforeRefresh rest.length := viewsIdle.congr rfl rfl
    have refreshedSource := Leap.Host.Transfer.parse.views.Input.refresh_context_src
      (self := beforeRefresh) (force := true)
      (fun _ hm fm hf => by cases Result.ok_injective hm; change beforeRefresh.env.name_map.flat = some fm at hf; rw [nameFlat] at hf; cases hf)
      (fun _ hm fm hf => by cases Result.ok_injective hm; change beforeRefresh.env.decls.flat = some fm at hf; rw [declFlat] at hf; cases hf)
      (fun _ hc => by rw [idle.current] at hc; cases hc) legal refresh
    have done := (body_lift_ok run).1
    have source : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s') := by
      unfold parse.transaction.Input.rollback
      have freezeCleared : term.Terms.freeze cleared.t = .ok frozen := by
        rw [termsEq]
        exact frozenSource
      have envScratch : env.Environment.rollback_transaction scratch.env m.cp.names = .ok ev := by
        rw [scratchEnv, clearedEnv]
        simpa only [env.Environment.rollback_transaction] using rollEnvSource
      dsimp only [beforeRefresh] at refreshedSource
      simp only [Aeneas.Std.uncurry_apply_pair, owns, jobsClear, cachesClear, freezeCleared,
        rewindSource, forgotten, envScratch, nameIndex, levelIndex, nodeIndex, undoRun, rollDeps,
        trimDeps, exprParams, streamParams, streamDeps, levelMasks, viewsSource, refreshedSource, bind_ok]
      exact done
    exact rep_rollback_owned hp hm hc source

/-- `rep_rollback_wrong_owner` for the rollback body run on a legal cursor. -/
theorem rep_rollback_wrong_ownerP
    {q : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback s cp) q = .ok (.Err err, s')) :
    s' = s := by
  obtain ⟨rest, hrun⟩ := Leap.Host.PureRun.of_bodyAt hrun
  rw [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at hrun
  obtain ⟨check, hcheck, hrun⟩ := Leap.Host.PureRun.body_bind_lift_ok hrun
  have hown := (owns_checkpoint_iff hm hcheck).1
  cases check with
  | Ok u =>
    obtain ⟨m, rest, hm', he⟩ := hown.mp (by cases u; rfl)
    exact (hnot m rest hm' he).elim
  | Err err₀ =>
    obtain ⟨hout, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
    exact (Prod.mk.inj (Result.ok_injective hout)).2.symm

section ReleaseMemory

open Leap.Host.Occurrence (MBody)

private theorem release_loop_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : parse.Input} {i : Usize}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : (Twin.Body.Kernel.parse.Input.release_checking_memory_loop s i).eval
      (Twin.Body.Kernel.parse.Input.release_checking_memory_loop s i).entry q = .ok (out, rest)) :
    parse.Input.release_checking_memory_loop s i = .ok out := by
  unfold Twin.Body.Kernel.parse.Input.release_checking_memory_loop at hrun
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : parse.Input × Usize) qc result _ =>
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
        parse.Input.release_checking_memory_loop args.1 args.2 = .ok result)
    _ ?_ () (s, i) q out rest hrun hq
  intro _ args calls ih start result tail run legal
  obtain ⟨inp, j⟩ := args
  dsimp only at run ⊢
  rw [parse.Input.release_checking_memory_loop]
  dsimp only
  by_cases inside : j < inp.stores.len
  · replace run := (evalWith_dite_pos inside).symm.trans run
    obtain ⟨⟨st, back⟩, hget, afterGet⟩ := bind_lift_ok run
    obtain ⟨released, mid, releaseRun, afterRelease⟩ := bind_body_ok afterGet
    have hr := release_values_src legal releaseRun
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨front, rfl⟩ := body_prefix _ _ releaseRun
      exact allReplies_suffix legal
    obtain ⟨next, hnext, afterStep⟩ := bind_lift_ok afterRelease
    have htail := ih _ _ _ _ _ (MBody.evalWith_call_ok afterStep) legalMid
    simp only [inside, ↓reduceIte, hget, bind_ok]
    change (do
      let fresh ← nbe.Store.release_values st
      let index ← lift (j.wrapping_add 1#usize)
      parse.Input.release_checking_memory_loop { inp with stores := back fresh } index) = .ok result
    simp only [hr, bind_tc_ok, hnext]
    exact htail
  · replace run := (evalWith_dite_neg inside).symm.trans run
    obtain ⟨outEq, _⟩ := MBody.evalWith_lift_ok run
    simpa only [inside, ↓reduceIte] using outEq

private noncomputable abbrev evalReleaseBody {α : Type} (b : Body pureSignature α) := b.eval b.entry

private theorem legalArcMut {o : Option InputId} {k : PureArcKind} {a : alloc.sync.Arc k.Val}
    {r : Option k.Val × (Option k.Val → alloc.sync.Arc k.Val)} {q rest : Cursor pureSignature}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Body.read (σ := pureSignature) (PureSite.arcGetMut k) a) q = .ok (r, rest)) :
    Leap.Host.Transfer.ArcReplyOK a r := by
  obtain ⟨ticket, cursor⟩ := Leap.Host.PureRun.body_read_ok h
  obtain ⟨_, _, allowed⟩ := hq _ (cursor.symm ▸ List.mem_cons_self ..)
  cases allowed with
  | arcGetMut hSome hNone => exact ⟨hSome, hNone⟩

private abbrev PagesMutResult (E C : Type) :=
  Option (storage.page_cache.Pages E) × (Option (storage.page_cache.Pages E) → C)


private theorem unpackedArcPagesMut {o : Option InputId} {k : PureArcKind}
    {E : Type} {a : alloc.sync.Arc k.Val} {q rest : Cursor pureSignature}
    {result : PagesMutResult E (alloc.sync.Arc k.Val)}
    {tail : (Option k.Val × (Option k.Val → alloc.sync.Arc k.Val)) →
      Body pureSignature (PagesMutResult E (alloc.sync.Arc k.Val))}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hnone : ∀ back, tail (none, back) = Body.lift (.ok (none, fun _ => back none)))
    (hsome : ∀ {back mid finish outcome}, evalReleaseBody (tail (some a, back)) mid =
      .ok (outcome, finish) → outcome.1 = none ∧ outcome.2 none = back (some a))
    (h : evalReleaseBody ((Body.read (σ := pureSignature) (PureSite.arcGetMut k) a).bind tail) q =
      .ok (result, rest)) :
    result.1 = none ∧ result.2 none = a := by
  obtain ⟨⟨value, back⟩, mid, readRun, tailRun⟩ := body_bind_ok h
  have allowed := legalArcMut hq readRun
  cases value with
  | none =>
    rw [hnone] at tailRun
    obtain ⟨ret, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
    cases Result.ok_injective ret
    exact ⟨rfl, allowed.2 rfl⟩
  | some current =>
    obtain ⟨he, hw⟩ := allowed.1 current rfl
    subst current
    obtain ⟨hp, hb⟩ := hsome tailRun
    exact ⟨hp, hb.trans (hw a)⟩

private theorem unpackedLiftPagesMut {E A : Type} {cache : A} {q rest : Cursor pureSignature}
    {r : PagesMutResult E A}
    (h : evalReleaseBody (Body.lift (.ok (none, fun _ => cache))) q = .ok (r, rest)) :
    r.1 = none ∧ r.2 none = cache := by
  obtain ⟨hr, _⟩ := Leap.Host.PureRun.body_lift_ok h
  cases Result.ok_injective hr
  exact ⟨rfl, rfl⟩

private theorem unpackedCachePagesMut {E A C : Type} {q rest : Cursor pureSignature}
    {result : PagesMutResult E C} {cache : A} {wrap : A → C}
    {pagesMut : Body pureSignature (PagesMutResult E A)}
    (hunpacked : ∀ {outcome tail}, evalReleaseBody pagesMut q = .ok (outcome, tail) →
      outcome.1 = none ∧ outcome.2 none = cache)
    (h : evalReleaseBody (pagesMut.bind fun p => Body.lift
      (let (pages, put) := p
       Result.ok (pages, fun next => wrap (put next)))) q = .ok (result, rest)) :
    result.1 = none ∧ result.2 none = wrap cache := by
  obtain ⟨⟨pages, put⟩, mid, hfirst, htail⟩ := body_bind_ok h
  obtain ⟨hp, hw⟩ := hunpacked hfirst
  obtain ⟨ret, _⟩ := Leap.Host.PureRun.body_lift_ok htail
  cases Result.ok_injective ret
  exact ⟨hp, congrArg wrap hw⟩

private theorem unpackedVisit {E C : Type} {q rest : Cursor pureSignature} {out : parse.pages.Budget × C}
    {cache : C} {budget : parse.pages.Budget}
    {pagesMut : Body pureSignature (PagesMutResult E C)}
    {pagesOf : C → Body pureSignature (Option (storage.page_cache.Pages E))}
    {withPage : PagesMutResult E C → storage.page_cache.Pages E → Body pureSignature (Sum C (parse.pages.Budget × C))}
    {withBytes : C → storage.page_cache.Pages E → Body pureSignature (parse.pages.Budget × C)}
    (hunpacked : ∀ {p tail}, evalReleaseBody pagesMut q = .ok (p, tail) → p.1 = none ∧ p.2 none = cache)
    (hpages : pagesOf cache = Body.lift (.ok none))
    (h : evalReleaseBody (pagesMut.bind fun p =>
      (Option.casesOn (motive := fun _ => Body pureSignature (Sum C (parse.pages.Budget × C)))
        p.1 (Body.lift (.ok (.inl (p.2 none)))) (withPage p)).bind fun v =>
        Sum.casesOn v (fun c =>
          if _ : core.option.Option.is_none budget.keep = true then
            (pagesOf c).bind fun options =>
              Option.casesOn options (Body.lift (.ok (budget, c))) (withBytes c)
          else Body.lift (.ok (budget, c)))
          (fun res => Body.lift (.ok res))) q = .ok (out, rest)) :
    out = (budget, cache) := by
  obtain ⟨⟨pages, put⟩, mid, hfirst, tailRun⟩ := body_bind_ok h
  obtain ⟨hp, hw⟩ := hunpacked hfirst
  change put none = cache at hw
  change pages = none at hp
  subst pages
  dsimp only at tailRun
  obtain ⟨choice, hc, afterChoice⟩ := body_bind_lift_ok tailRun
  cases Result.ok_injective hc
  dsimp only at afterChoice
  by_cases hk : core.option.Option.is_none budget.keep = true
  · replace afterChoice := (body_dite_pos hk).symm.trans afterChoice
    rw [hw, hpages] at afterChoice
    obtain ⟨maybe, hv, afterView⟩ := body_bind_lift_ok afterChoice
    cases Result.ok_injective hv
    obtain ⟨he, _⟩ := Leap.Host.PureRun.body_lift_ok afterView
    simpa only [hw] using (Result.ok_injective he).symm
  · replace afterChoice := (body_dite_neg hk).symm.trans afterChoice
    obtain ⟨he, _⟩ := Leap.Host.PureRun.body_lift_ok afterChoice
    simpa only [hw] using (Result.ok_injective he).symm



open Twin.Body.Kernel.parse.pages.Budget.visit
open Twin.Body.Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut
open Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut
open Twin.Body.Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut
open Twin.Body.Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut

private theorem releaseCursorSuffix {o : Option InputId} {q rest : Cursor pureSignature}
    {α : Type} {b : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : evalReleaseBody b q = .ok (out, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨front, rfl⟩ := body_prefix _ _ run
  exact allReplies_suffix legal

local macro "unpacked_arena_visit " visit:ident wrapper:ident arc:ident
    " at " run:ident " with " cache:term ", " legal:term ", " flat:term : tactic =>
  `(tactic|
    (unfold $visit at $run:ident
     refine unpackedVisit ?_ ?_ $run
     · intro p tail hmut
       unfold $wrapper at hmut
       refine unpackedCachePagesMut (wrap := fun base => { $cache with base := base }) ?_ hmut
       intro result remain harc
       unfold $arc at harc
       refine unpackedArcPagesMut $legal (fun _ => rfl) ?_ harc
       intro back mid finish outcome hr
       obtain ⟨ret, _⟩ := Leap.Host.PureRun.body_lift_ok hr
       change (do
         let (pages, put) ← storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut ($cache).base
         Result.ok (pages, fun next => back (some (put next)))) = Result.ok outcome at ret
       unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at ret
       rw [($flat), bind_ok] at ret
       cases Result.ok_injective ret
       exact ⟨rfl, rfl⟩
     · simp only [verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages,
         alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages, storage.Base.Insts.Leap_kernelStoragePageCache.pages,
         alloc.sync.Arc.deref, lift, bind_ok, ($flat), core.option.Option.as_ref]))

local macro "unpacked_arc_map " arc:ident mapBody:ident " at " run:ident
    " with " legal:term ", " flat:term : tactic =>
  `(tactic|
    (unfold $arc at $run:ident
     refine unpackedArcPagesMut $legal (fun _ => rfl) ?_ $run
     intro back mid finish outcome hr
     dsimp only at hr
     refine unpackedCachePagesMut (wrap := fun x => back (some x)) ?_ hr
     intro result remain hmap
     unfold $mapBody at hmap
     rw [($flat)] at hmap
     exact unpackedLiftPagesMut hmap))

private theorem unpackedVisitLevelInterner {o : Option InputId} {q rest : Cursor pureSignature}
    {cache : verified_interner.Interner level_ast.Univ U32} {budget : parse.pages.Budget} {out}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q) (hf : cache.base.flat = none)
    (h : evalReleaseBody (i2808477289.LeapRefinement.Host.Twin.Bodies.L001_4
      budget cache) q = .ok (out, rest)) : out = (budget, cache) := by
  unfold i2808477289.LeapRefinement.Host.Twin.Bodies.L001_4 at h
  refine unpackedVisit ?_ ?_ h
  · intro p tail hmut
    unfold i3170974163.LeapRefinement.Host.Twin.Bodies.L001_4 at hmut
    refine unpackedCachePagesMut (wrap := fun base => { cache with base := base }) ?_ hmut
    intro result remain harc
    unpacked_arc_map i1516972294.LeapRefinement.Host.Twin.Bodies.L001_4
      i3513541095.LeapRefinement.Host.Twin.Bodies.L001_4 at harc with hq, hf
  · simp only [
      Twin.Body.Kernel.verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages.i3267826927.LeapRefinement.Host.Twin.Bodies.L001_4,
      alloc.sync.Arc.deref, lift, bind_ok, storage.Map.Insts.Leap_kernelStoragePageCachePair.pages,
      hf, core.option.Option.as_ref]

start_proof unpackedScopeTrimPass {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget : parse.pages.Budget} {out} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.scope_backend.Storage.trim_pass s.t.scope budget)
      q = .ok (out, rest)) : out = (s.t.scope, budget) := by
  obtain ⟨hp, he, ha, hw, hn, hs, hb, _⟩ := hu
  unfold Twin.Body.Kernel.scope_backend.Storage.trim_pass at h
  obtain ⟨a, q₁, run, h⟩ := body_bind_ok h
  have legal₁ := releaseCursorSuffix hq run
  have eq : a = (budget, s.t.scope.packed) := by
    unpacked_arena_visit i4227463359.LeapRefinement.Host.Twin.Bodies.L000_10
      i3134639538.LeapRefinement.Host.Twin.Bodies.L000_10
      i4120713175.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.packed, hq, hp
  subst a
  obtain ⟨a, q₂, run, h⟩ := body_bind_ok h
  have legal₂ := releaseCursorSuffix legal₁ run
  have eq : a = (budget, s.t.scope.extra) := by
    unpacked_arena_visit i2163598328.LeapRefinement.Host.Twin.Bodies.L000_10
      i734584529.LeapRefinement.Host.Twin.Bodies.L000_10
      i1458559391.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.extra, legal₁, he
  subst a
  obtain ⟨a, q₃, run, h⟩ := body_bind_ok h
  clear * - ha hw hn hs hb h run legal₂

resume_proof unpackedScopeTrimPass := by
  have legal₃ := releaseCursorSuffix legal₂ run
  have eq : a = (budget, s.t.scope.level_args) := by
    unpacked_arena_visit i1273455923.LeapRefinement.Host.Twin.Bodies.L000_10
      i1585774436.LeapRefinement.Host.Twin.Bodies.L000_10
      i1685856456.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.level_args, legal₂, ha
  subst a
  obtain ⟨a, q₄, run, h⟩ := body_bind_ok h
  clear * - hw hn hs hb h run legal₃

resume_proof unpackedScopeTrimPass := by
  have legal₄ := releaseCursorSuffix legal₃ run
  have eq : a = (budget, s.t.scope.wide_masks) := by
    unpacked_arena_visit i3390629112.LeapRefinement.Host.Twin.Bodies.L000_10
      i4002152244.LeapRefinement.Host.Twin.Bodies.L000_10
      i1788638063.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.wide_masks, legal₃, hw
  subst a
  obtain ⟨a, q₅, run, h⟩ := body_bind_ok h
  have legal₅ := releaseCursorSuffix legal₄ run
  have eq : a = (budget, s.t.scope.nats) := by
    unpacked_arena_visit i2867786309.LeapRefinement.Host.Twin.Bodies.L000_10
      i3656721854.LeapRefinement.Host.Twin.Bodies.L000_10
      i1688405007.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.nats, legal₄, hn
  subst a
  obtain ⟨a, q₆, run, h⟩ := body_bind_ok h
  clear * - hs hb h run legal₅

finish_proof unpackedScopeTrimPass := by
  have legal₆ := releaseCursorSuffix legal₅ run
  have eq : a = (budget, s.t.scope.strs) := by
    unpacked_arena_visit i4170767556.LeapRefinement.Host.Twin.Bodies.L000_10
      i3759648656.LeapRefinement.Host.Twin.Bodies.L000_10
      i2189042690.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.strs, legal₅, hs
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have eq : a = (budget, s.t.scope.free_bounds) := by
    unpacked_arena_visit i2163598328.LeapRefinement.Host.Twin.Bodies.L000_10
      i734584529.LeapRefinement.Host.Twin.Bodies.L000_10
      i1458559391.LeapRefinement.Host.Twin.Bodies.L000_10 at run with s.t.scope.free_bounds, legal₆, hb
  subst a
  exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

start_proof unpackedEnvTrimPass {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget : parse.pages.Budget} {out} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.env.Environment.trim_pass s.env budget) q = .ok (out, rest)) :
    out = (s.env, budget) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hn, hk, hm, hi, hd⟩ := hu
  unfold Twin.Body.Kernel.env.Environment.trim_pass at h
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₁ := releaseCursorSuffix hq run
  have eq : a = (budget, s.env.names) := by
    unpacked_arena_visit i2295365121.LeapRefinement.Host.Twin.Bodies.L000_1
      i2066494994.LeapRefinement.Host.Twin.Bodies.L000_1
      i1762170487.LeapRefinement.Host.Twin.Bodies.L000_1 at run with s.env.names, hq, hn
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₂ := releaseCursorSuffix legal₁ run
  have eq : a = (budget, s.env.name_keys) := by
    unpacked_arena_visit i2545694986.LeapRefinement.Host.Twin.Bodies.L000_1
      i242107515.LeapRefinement.Host.Twin.Bodies.L000_1
      i2267234824.LeapRefinement.Host.Twin.Bodies.L000_1 at run with s.env.name_keys, legal₁, hk
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  clear * - hm hi hd h run legal₂

finish_proof unpackedEnvTrimPass := by
  have legal₃ := releaseCursorSuffix legal₂ run
  have eq : a = (budget, s.env.name_map) := by
    unfold i3755350970.LeapRefinement.Host.Twin.Bodies.L000_1 at run
    refine unpackedVisit ?_ ?_ run
    · intro p tail hmut
      unpacked_arc_map i603743869.LeapRefinement.Host.Twin.Bodies.L000_1
        i2354800799.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with legal₂, hm
    · simp only [alloc.sync.Arc.deref, lift, bind_ok, storage.Map.Insts.Leap_kernelStoragePageCachePair.pages,
        hm, core.option.Option.as_ref]
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₄ := releaseCursorSuffix legal₃ run
  have eq : a = (budget, s.env.name_intern) := by
    unfold i3393209163.LeapRefinement.Host.Twin.Bodies.L000_1 at run
    refine unpackedVisit ?_ ?_ run
    · intro p tail hmut
      unfold i3559808082.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut
      rw [hi] at hmut
      exact unpackedLiftPagesMut hmut
    · simp only [storage.Map.Insts.Leap_kernelStoragePageCachePair.pages, hi, core.option.Option.as_ref, bind_ok]
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have eq : a = (budget, s.env.decls) := by
    unfold i2972715038.LeapRefinement.Host.Twin.Bodies.L000_1 at run
    refine unpackedVisit ?_ ?_ run
    · intro p tail hmut
      unpacked_arc_map i238749431.LeapRefinement.Host.Twin.Bodies.L000_1
        i3055102063.LeapRefinement.Host.Twin.Bodies.L000_1 at hmut with legal₄, hd
    · simp only [alloc.sync.Arc.deref, lift, bind_ok, storage.Map.Insts.Leap_kernelStoragePageCachePair.pages,
        hd, core.option.Option.as_ref]
  subst a
  exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

private theorem unpackedVisitInput {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {budget : parse.pages.Budget} {out} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.parse.pages.Budget.visit_input budget s) q = .ok (out, rest)) :
    out = (budget, s) := by
  have huFields := hu
  obtain ⟨_, _, _, _, _, _, _, hlevels, hmap, _⟩ := huFields
  unfold Twin.Body.Kernel.parse.pages.Budget.visit_input at h
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₁ := releaseCursorSuffix hq run
  have eq := unpackedScopeTrimPass hu hq run
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₂ := releaseCursorSuffix legal₁ run
  have eq : a = (budget, s.t.u.levels) := by
    unpacked_arena_visit i1226498283.LeapRefinement.Host.Twin.Bodies.L001_4
      i3409193514.LeapRefinement.Host.Twin.Bodies.L001_4
      i3310733411.LeapRefinement.Host.Twin.Bodies.L001_4 at run with s.t.u.levels, legal₁, hlevels
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have legal₃ := releaseCursorSuffix legal₂ run
  have eq := unpackedVisitLevelInterner legal₂ hmap run
  subst a
  obtain ⟨a, _, run, h⟩ := body_bind_ok h
  have eq := unpackedEnvTrimPass hu legal₃ run
  subst a
  exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

/-- On an unpacked input each page visitor has no pages to trim or count. The exclusive borrow
still consumes a reply, and legality ensures that writing it back leaves its cache unchanged. -/
private theorem trim_decoded_pages_unpackedP {o : Option InputId} {q rest : Cursor pureSignature}
    {s out : parse.Input} (hu : InputUnpacked s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : evalReleaseBody (Twin.Body.Kernel.parse.pages.trim_decoded_pages s) q = .ok (out, rest)) :
    out = s := by
  unfold Twin.Body.Kernel.parse.pages.trim_decoded_pages at h
  obtain ⟨limit, _, h⟩ := body_bind_lift_ok h
  unfold Twin.Body.Kernel.parse.pages.trim at h
  obtain ⟨budget, _, h⟩ := body_bind_lift_ok h
  obtain ⟨a, _, hv, h⟩ := body_bind_ok h
  have legal := releaseCursorSuffix hq hv
  have eq := unpackedVisitInput hu hq hv
  subst a
  obtain ⟨available, _, h⟩ := body_bind_lift_ok h
  by_cases trim : budget.reclaimable > available
  · replace h := (body_dite_pos trim).symm.trans h
    obtain ⟨a, _, hv, h⟩ := body_bind_ok h
    have eq := unpackedVisitInput hu legal hv
    subst a
    exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm
  · replace h := (body_dite_neg trim).symm.trans h
    exact (Result.ok_injective (Leap.Host.PureRun.body_lift_ok h).1).symm

private theorem rep_release_loop {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) (hloop : parse.Input.release_checking_memory_loop s 0#usize = .ok out) :
    Rep out k g ctr := by
  have hframe := Layered.Session.release_loop_frame s 0#usize out hloop
  have hshape : out = { s with stores := out.stores } := by rw [← hframe]
  have hFpa : FingerprintsAgree s { s with stores := out.stores } := by
    exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
  have hrel := release_loop_pool hloop
  obtain ⟨hfailed, hkfailed, hp, hrows, hmarks, hc, hjobs⟩ := hrep
  obtain ⟨cached, pkg, base, pool, _, entry, lit, spSafe, natVis, closed, fps, cst⟩ := hc
  refine ⟨hshape.symm ▸ hfailed, hkfailed, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hshape]; reframe_rep hp with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep hrows with [ArenasExtend.refl s]
  · rw [hshape]; reframe_rep hmarks with [ArenasExtend.refl s]
  · rw [hshape]; reframe_rep cached with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep pkg with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep base with [ArenasExtend.refl s, hFpa]
  · intro st hst
    -- Both the untagged and tagged entries preserve the native receipts and their key.
    have hentry := PoolReleased.entries hrel pool st hst
    rw [hshape]
    reframe_rep hentry with [ArenasExtend.refl s, hFpa]
  · intro st hst
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
    obtain ⟨old, _, run⟩ := hrel.2 i _ (List.getElem?_eq_getElem hi)
    have ht := congrArg parse.Input.t hshape
    change out.t = s.t at ht
    have he := congrArg parse.Input.env hshape
    change out.env = s.env at he
    rw [ht, he]
    exact storePhysOK_release_values run
  · rw [hshape]; reframe_rep entry with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep lit with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; exact spSafe
  · rw [hshape]; exact natVis
  · rw [hshape]; exact closed
  · rw [hshape]; reframe_rep fps with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep cst with [ArenasExtend.refl s, hFpa]
  · rw [hshape]; reframe_rep hjobs with [ArenasExtend.refl s]

/-- A returning release either leaves its input alone or releases the store values before
running the page trim on the remaining legal cursor. -/
theorem release_checking_memory_runP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.parse.Input.release_checking_memory s) q = .ok (r, s')) :
    s' = s ∨ ∃ released tail rest,
      s.transaction_failed = false ∧ s.jobs.val = [] ∧
      parse.Input.release_checking_memory_loop s 0#usize = .ok released ∧
      AllReplies (LegalReply pureSessionProgram.closures o) tail ∧
      let trim := Twin.Body.Kernel.parse.pages.trim_decoded_pages released
      trim.eval trim.entry tail = .ok (s', rest) := by
  obtain ⟨rest, hrun⟩ := of_bodyAt hrun
  unfold Twin.Body.Kernel.parse.Input.release_checking_memory at hrun
  obtain ⟨ready, hready, hrun⟩ := body_bind_lift_ok hrun
  cases ready with
  | Err err =>
    exact .inl (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).2.symm
  | Ok u =>
    obtain ⟨empty, hEmptyRun, hrun⟩ := body_bind_lift_ok hrun
    by_cases hempty : empty = true
    · replace hrun := (body_dite_pos hempty).symm.trans hrun
      obtain ⟨released, tail, loopRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨trimmed, finish, trimRun, hrun⟩ := body_bind_ok hrun
      have eq := (Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)).2
      subst s'
      have htf : s.transaction_failed = false := by
        unfold parse.transaction.Input.transaction_ready at hready
        cases hflag : s.transaction_failed with
        | false => rfl
        | true =>
          rw [hflag] at hready
          simp only [↓reduceIte] at hready
          obtain ⟨_, _, hc⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hready
          cases Result.ok_injective hc
      have jobs : s.jobs.val = [] := by
        subst empty
        simp [alloc.vec.Vec.is_empty, List.isEmpty_iff] at hEmptyRun
        exact hEmptyRun
      exact .inr ⟨released, tail, finish, htf, jobs, release_loop_src hq loopRun,
        releaseCursorSuffix hq loopRun, trimRun⟩
    · replace hrun := (body_dite_neg hempty).symm.trans hrun
      obtain ⟨h, _⟩ := Leap.Host.PureRun.body_lift_ok hrun
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- `release_checking_memory` on a represented or failed input, run on a legal cursor
(it reaches page reads and the page-cache trim, so it has no source equation). A refusal returns the input; a
successful run releases the pooled stores' values and trims decoded pages, keeping the model state, the ghost and the
arenas both ways. -/
theorem rep_release_checking_memoryP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepFailed s k g ctr else Rep s k g ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory s) q = .ok (r, s')) :
    (if k.failed then RepFailed s' k g ctr else Rep s' k g ctr) ∧
      ArenasExtend s s' ∧ ArenasExtend s' s := by
  rcases release_checking_memory_runP hq hrun with rfl | ⟨released, _, _, htf, _, hloop, legal, trimRun⟩
  · exact ⟨hrep, ArenasExtend.refl _, ArenasExtend.refl _⟩
  · cases hfailed : k.failed with
    | true =>
      simp only [hfailed, ↓reduceIte] at hrep
      rw [hrep.1] at htf
      cases htf
    | false =>
      simp only [hfailed, Bool.false_eq_true, ↓reduceIte] at hrep ⊢
      have hframe := Layered.Session.release_loop_frame s 0#usize released hloop
      have hshape : released = {s with stores := released.stores} := by rw [← hframe]
      have hu : InputUnpacked released := by rw [hshape]; exact hrep.2.2.1.core.unpacked
      have htrim := trim_decoded_pages_unpackedP hu legal trimRun
      subst s'
      exact ⟨rep_release_loop hrep hloop, by rw [hshape]; exact ArenasExtend.refl s,
        by rw [hshape]; exact ArenasExtend.refl s⟩

end ReleaseMemory

/-- A returning run of the raw query loop changes only its term store. -/
theorem queryLoopRecordUpdate {cfg : limits.Config} {s out : parse.Input} {params : alloc.vec.Vec U32}
    {qry : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : let b := Twin.Body.Kernel.parse.query.Input.query_loop0_loop0 s params qry n st cfg
      b.eval b.entry q = .ok ((r, out), rest)) :
    out = { s with t := out.t } := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.query.Input.query_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : parse.Input × alloc.vec.Vec U32 × parse.query.Query × Usize × nbe.Store × limits.Config)
      _ (result : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input) _ =>
      result.2 = { p.1 with t := result.2.t }) _ ?_ () _ q (r, out) rest run
  intro _ ⟨s, params, qry, n, store, c⟩ calls ih q result rest run
  dsimp only at run ⊢
  iterate 5 obtain ⟨_, _, _, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨wanted, _, run⟩ := bind_lift_ok run
  obtain ⟨parts, _, run⟩ := bind_lift_ok run
  cases wanted with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    rfl
  | some op =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := bind_body_ok run
    exact ih () _ _ result rest (MBody.evalWith_call_ok run)

private theorem perm_wait_unique_key
    {handles hs₀ hs' rest frame : List (WorkHandle × parse.Work)}
    {h : WorkHandle} {work work' : parse.Work}
    (hperm : handles.Perm (hs₀ ++ frame))
    (hperm_hs : hs₀.Perm ((h, work) :: hs'))
    (hperm_rep : handles.Perm ((h, work') :: rest))
    (hnodup : (hs₀.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ hs₀, ∀ q ∈ frame, p.1 ≠ q.1) :
    work' = work ∧
    rest.Perm (hs' ++ frame) ∧
    (hs'.map Prod.fst).Nodup ∧
    (∀ p ∈ hs', ∀ q ∈ frame, p.1 ≠ q.1) := by
  have hnodup_cons : (h :: hs'.map Prod.fst).Nodup := by
    have := hnodup.perm (hperm_hs.map Prod.fst)
    simpa [List.map_cons] using this
  obtain ⟨hnotin_hs', hnodup'⟩ := List.nodup_cons.mp hnodup_cons
  have hmem_hs₀ : (h, work) ∈ hs₀ := hperm_hs.symm.subset List.mem_cons_self
  have hdisj' : ∀ p ∈ hs', ∀ q ∈ frame, p.1 ≠ q.1 := fun p hp q hq =>
    hdisj p (hperm_hs.symm.subset (List.mem_cons_of_mem _ hp)) q hq
  have hcomb : ((h, work') :: rest).Perm ((h, work) :: (hs' ++ frame)) :=
    hperm_rep.symm.trans (hperm.trans (hperm_hs.append_right frame))
  have hmem_comb : (h, work') ∈ (h, work) :: (hs' ++ frame) :=
    hcomb.subset List.mem_cons_self
  have hwork : work' = work := by
    rcases List.mem_cons.mp hmem_comb with heq | htail
    · exact (Prod.mk.inj heq).2
    · rcases List.mem_append.mp htail with h1 | h2
      · exfalso
        exact hnotin_hs' (List.mem_map.mpr ⟨(h, work'), h1, rfl⟩)
      · exfalso
        exact hdisj (h, work) hmem_hs₀ (h, work') h2 rfl
  subst hwork
  exact ⟨rfl, (List.perm_cons (h, work')).mp hcomb, hnodup', hdisj'⟩

private theorem simpleReplies_handle_frame_aux
    {o : Option InputId} {σ σ' : ReplyState}
    {used : Cursor pureSignature}
    {hs₀ hs₁ frame : List (WorkHandle × parse.Work)}
    (hbal : Leap.EndStatement.PoolSteps hs₀ used hs₁)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hperm : σ.handles.Perm (hs₀ ++ frame))
    (hnodup : (hs₀.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ hs₀, ∀ q ∈ frame, p.1 ≠ q.1) :
    SimpleReplies pureSessionProgram.closures o { σ with handles := hs₀ } used { σ' with handles := hs₁ } ∧
    σ'.handles.Perm (hs₁ ++ frame) := by
  induction hbal generalizing σ with
  | nil =>
    cases hq
    exact ⟨.nil, hperm⟩
  | @cons hs_prev _ _ _ _ hstep hsteps ih =>
    cases hq with
    | cons hrep hrest =>
      cases hstep with
      | @runOk c work h t =>
        cases hrep with
        | runOk hfresh =>
          have hfresh_hs : ∀ p ∈ hs_prev, p.1 ≠ h := fun p hp =>
            hfresh p (hperm.symm.subset (List.mem_append_left frame hp))
          have hfresh_frame : ∀ q ∈ frame, q.1 ≠ h := fun q hq =>
            hfresh q (hperm.symm.subset (List.mem_append_right hs_prev hq))
          have hperm1 : ((h, work) :: σ.handles).Perm (((h, work) :: hs_prev) ++ frame) :=
            hperm.cons (h, work)
          have hnodup1 : (((h, work) :: hs_prev).map Prod.fst).Nodup :=
            List.nodup_cons.mpr ⟨fun hmem => by
              obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
              exact hfresh_hs p hp hpeq, hnodup⟩
          have hdisj1 : ∀ p ∈ (h, work) :: hs_prev, ∀ q ∈ frame, p.1 ≠ q.1 := fun p hp q hq => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact (hfresh_frame q hq).symm
            · exact hdisj p hp' q hq
          obtain ⟨hrest', hperm'⟩ := ih hrest hperm1 hnodup1 hdisj1
          exact ⟨.cons (.runOk hfresh_hs) hrest', hperm'⟩
      | runErr =>
        cases hrep with
        | runErr =>
          obtain ⟨hrest', hperm'⟩ := ih hrest hperm hnodup hdisj
          exact ⟨.cons .runErr hrest', hperm'⟩
      | wait hperm_hs =>
        cases hrep with
        | waitLost hperm_rep =>
          obtain ⟨rfl, hperm1, hnodup1, hdisj1⟩ :=
            perm_wait_unique_key hperm hperm_hs hperm_rep hnodup hdisj
          obtain ⟨hrest', hperm'⟩ := ih hrest hperm1 hnodup1 hdisj1
          exact ⟨.cons (.waitLost hperm_hs) hrest', hperm'⟩
        | waitOk hperm_rep hsub hwork =>
          obtain ⟨rfl, hperm1, hnodup1, hdisj1⟩ :=
            perm_wait_unique_key hperm hperm_hs hperm_rep hnodup hdisj
          obtain ⟨hrest', hperm'⟩ := ih hrest hperm1 hnodup1 hdisj1
          exact ⟨.cons (.waitOk hperm_hs hsub hwork) hrest', hperm'⟩
      | other hno =>
        obtain ⟨hrep', hh⟩ := replyOK_noPool_handles (hs := _) hno hrep
        have hperm1 : _ := hh ▸ hperm
        obtain ⟨hrest', hperm'⟩ := ih hrest hperm1 hnodup hdisj
        exact ⟨.cons hrep' hrest', hperm'⟩

private theorem simpleReplies_handle_frame {o : Option InputId} {σ σ' : ReplyState}
    {used : Cursor pureSignature}
    (hbal : Leap.EndStatement.PoolSteps [] used ([]))
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ') :
    SimpleReplies pureSessionProgram.closures o { σ with handles := [] } used { σ' with handles := [] } ∧
    σ'.handles.Perm σ.handles := by
  have h := simpleReplies_handle_frame_aux (frame := σ.handles) hbal hq
    (List.Perm.refl _) List.nodup_nil (fun _ hmem => nomatch hmem)
  simpa only [List.nil_append] using h

/-- Project the pool owned by this returning call while retaining the caller's handles. -/
theorem poolHandleFrame
    {α : Type} {b : Occurrence.Body pureSignature α} {o : Option InputId}
    {used rest : Cursor pureSignature} {σ σ' : ReplyState} {value : α}
    (balanced : HandlesBalanced b) (run : BodyRun b used rest value)
    (replies : SimpleReplies pureSessionProgram.closures o σ used σ') :
    σ'.handles.Perm σ.handles ∧
      SimpleReplies pureSessionProgram.closures o
        { σ with handles := [] } used { σ' with handles := [] } := by
  obtain ⟨consumed, cursor, handles⟩ := balanced (used ++ rest) value rest run
  have same : used = consumed := List.append_cancel_right cursor
  subst consumed
  obtain ⟨projected, kept⟩ := simpleReplies_handle_frame handles replies
  exact ⟨kept, projected⟩

/-! ### The queries -/

private theorem extendingBase_of_prefix {s : parse.Input} {t : term.Terms}
    {img : alloc.sync.Arc flat.Image}
    (old : TermsPhysOK s.t) (new : TermsPhysOK t)
    (grow : ArenasExtend s { s with t := t })
    (before : ExtendingBaseOK s img) : ExtendingBaseOK { s with t := t } img := by
  obtain ⟨w⟩ := before
  have cell := grow.2.2.1
  let wf := old.store.terms.store
  let wf' := new.store.terms.store
  refine ⟨{
    all := w.all
    baseFmt := w.baseFmt
    baseDir := w.baseDir
    baseV := w.baseV
    loaded := w.loaded
    decoded := w.decoded
    derived := w.derived
    tables := w.tables
    packedLe := w.packedLe.trans (arenaLen_le_of_extends wf.packed wf'.packed cell.packed)
    extraLe := w.extraLe.trans (arenaLen_le_of_extends wf.extra wf'.extra cell.extra)
    levelArgsLe := w.levelArgsLe.trans (arenaLen_le_of_extends wf.level_args wf'.level_args cell.level_args)
    wideMasksLe := w.wideMasksLe.trans (arenaLen_le_of_extends wf.wide_masks wf'.wide_masks cell.wide_masks)
    natsLe := w.natsLe.trans (arenaLen_le_of_extends wf.nats wf'.nats cell.nats)
    strsLe := w.strsLe.trans (arenaLen_le_of_extends wf.strs wf'.strs cell.strs)
    levelsLe := w.levelsLe.trans (arenaLen_le_of_extends old.levels.mem new.levels.mem grow.2.2.2.1)
    namesLe := w.namesLe
    prefixKeys := w.prefixKeys
    prefixDisplay := w.prefixDisplay
    prefixLevels := ?_
    prefixNodes := ?_
    prefixPacked := ?_
    prefixExtra := ?_
    prefixLevelArgs := ?_
    prefixWideMasks := ?_
    prefixNats := ?_
    prefixStrs := ?_
    declsFlat := w.declsFlat }⟩
  · intro i hi
    have read := w.prefixLevels i hi
    cases atOld : arenaCell s.t.u.levels i with
    | none => simp [atOld] at read
    | some level =>
      rw [atOld] at read
      rw [grow.2.2.2.1 i level atOld]
      exact read
  · intro i hi
    have read := w.prefixNodes i hi
    cases atOld : termCell s.t.scope i with
    | none => simp [atOld] at read
    | some node =>
      rw [atOld] at read
      rw [cell.node atOld]
      exact read
  · intro i hi p raw atNew enc
    rw [arenaCell_eq_of_extension wf.packed cell.packed (hi.trans_le w.packedLe)] at atNew
    exact w.prefixPacked i hi p raw atNew enc
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.extra cell.extra (hi.trans_le w.extraLe)] at atNew
    exact w.prefixExtra i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.level_args cell.level_args (hi.trans_le w.levelArgsLe)] at atNew
    exact w.prefixLevelArgs i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.wide_masks cell.wide_masks (hi.trans_le w.wideMasksLe)] at atNew
    exact w.prefixWideMasks i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.nats cell.nats (hi.trans_le w.natsLe)] at atNew
    exact w.prefixNats i hi val atNew
  · intro i hi val atNew
    rw [arenaCell_eq_of_extension wf.strs cell.strs (hi.trans_le w.strsLe)] at atNew
    exact w.prefixStrs i hi val atNew

private theorem singleBaseImage_of_packing {s : parse.Input} {t' : term.Terms}
    {img : Option (alloc.sync.Arc flat.Image)}
    (hpk : PackingKeep s.t t') (hbk : TermsBackingKept s.t t')
    (hmap : Layered.Session.MapKeep s.t t')
    (himg : SingleBaseImage s img) : SingleBaseImage { s with t := t' } img := by
  simpa only [SingleBaseImage, hpk.packed, hpk.extra, hpk.level_args, hpk.wide_masks,
    hpk.nats, hpk.strs, hpk.free_bounds, hpk.levels,
    (show t'.u.map.base.flat = s.t.u.map.base.flat from hmap), packedHintsKept hbk] using himg

private theorem flushInput_of_query_terms {s : parse.Input} {k : Model.K} {g : RepGhost}
    {t' : term.Terms}
    (hrep : FlushInput s k g) (hquiesc : s.jobs.val = [])
    (hp' : TermsPhysOK t') (hnames' : TermNamesIn t' s.env.names)
    (hpre : TermsPrefix s.t t') (hbk : TermsBackingKept s.t t')
    (hmap : Layered.Session.MapKeep s.t t')
    (henv' : EnvOK t' s.env synthetic.Context.LIVE g.rows) :
    FlushInput { s with t := t' } k g ∧ ArenasExtend s { s with t := t' } := by
  let out : parse.Input := { s with t := t' }
  have before := hrep.phys
  have grow : ArenasExtend s out := arenasExtend_terms_of_prefix before.terms hp' hpre
  have hxN : TermArenasExtend s.t.scope t'.scope := grow.2.2.1
  have hxL : ArenaExtends s.t.u.levels t'.u.levels := grow.2.2.2.1
  have hintIndex : HintIndexOK t'.scope.hints t'.scope s.env.names :=
    HintIndexOK.of_backing_prefix before.hintIndex before.terms hp' hpre hbk
  have hphys : FlushPhysical out g.rows :=
    { before with
      terms := hp'
      termNames := hnames'
      envHandles := envHandlesIn_mono_terms before.terms.store.terms.store hp'.store.terms.store
        before.terms.levels.mem hp'.levels.mem before.envHandles hpre
      unleased := before.unleased.of_backing
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbk
      levelMapBase := before.levelMapBase.of_mapKeep hmap
      hintIndex := hintIndex }
  have preCaches := hrep.caches
  have moveHolder {key vs} (holder : HolderOK s.t s.env key vs) : HolderOK t' s.env key vs :=
    holder.grow hxN hxL (.refl _) (.refl _) (fun _ d hd => ⟨d, hd, .refl d⟩)
  have hpool : ∀ st ∈ out.stores.val, StorePoolEntryOK out g.rows st := by
    intro st mem
    rcases preCaches.pool st mem with ⟨gen, hold, vals⟩ | ⟨tag, gen, dead, bound, hold, named, read⟩
    · exact .inl ⟨gen, moveHolder hold, vals⟩
    · refine .inr ⟨tag, gen, dead, bound, moveHolder hold, named, ?_⟩
      intro reader ctx reads hgen
      have reads0 : PoolEligible s reader ctx := by
        cases reads with
        | queued hq => simp [out, hquiesc] at hq
        | captured => exact .captured
      obtain ⟨same, jobRows, G, hrows, known, env0, inv0, locs⟩ := read reader ctx reads0 hgen
      have env1 : EnvOK t' reader ctx jobRows :=
        env0.grow hxN before.terms.levels.mem hp'.levels.mem hxL
      have hWext := staticWorld_extends_grow (kn := ctx.known) (by rw [← same]; exact dead) env0 env1 hxN hxL
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      exact ⟨same, jobRows, G, hrows, known, env1, inv0.mono_world hWext (fun _ _ _ h => h), locs⟩
  have hpoolPhys : ∀ st ∈ out.stores.val, StorePhysOK st t'.scope s.env.names := fun st mem =>
    storePhysOK_mono before.terms.store.terms.store hp'.store.terms.store
      before.keys.tables.1 before.keys.tables.1 (preCaches.poolPhys st mem) grow.1 grow.2.1
  have hentry : EntryPhys out := by
    obtain ⟨⟨⟨namesOK, levelsOK, exprsOK⟩, off, closed⟩, idle⟩ := preCaches.entry
    refine ⟨⟨⟨namesOK, ?_, ?_⟩, off, ?_⟩, idle⟩
    · exact levelsOK.mono fun _ ⟨u, hu⟩ => ⟨u, hxL _ _ hu⟩
    · exact exprsOK.mono fun _ ⟨raw, hraw, hfb⟩ => ⟨raw, hraw.mono hxN.cells, hfb⟩
    · unfold Layered.Check.DepClosed at closed ⊢
      simp only [out, off, Bool.false_eq_true, ↓reduceIte] at closed ⊢
      refine ⟨fun u x hm hx => ?_, fun u hm => ?_, closed.tail⟩
      · rcases closed.present u hm with h | ⟨y, hy⟩
        · cases h
        · have hxy : y = x := Option.some.inj ((hxN.cells _ _ hy).symm.trans hx)
          subst hxy
          exact closed.closed u y hm hy
      · rcases closed.present u hm with h | ⟨y, hy⟩
        · cases h
        · exact .inr ⟨y, hxN.cells _ _ hy⟩
  have hlit : LiteralAdmission out := by
    refine ⟨preCaches.literals.cached, fun u nm hm hl => ?_⟩
    obtain ⟨y, hy⟩ := preCaches.entry.1.2.2.present hm
    obtain ⟨raw, hraw⟩ := before.terms.store.terms.decodes u
      (termCell_some_lt before.terms.store.terms.store.packed hy)
    obtain ⟨e, below, needs⟩ := hl
    obtain ⟨below', x, hx'⟩ := nodeBelow_back hxN hraw below
    have hcell : ∀ z, termCell t'.scope e.val = some z → termCell s.t.scope e.val = some z :=
      fun z hz => by rw [hx', Option.some.inj ((hxN.cells _ _ hx').symm.trans hz)]
    have needs' : ((∃ k, termCell s.t.scope e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
        ((∃ str, termCell s.t.scope e.val = some (.Str str)) ∧ nm ∈ strLitNames) := by
      rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨str, cell⟩, mem⟩
      · exact .inl ⟨⟨k, hcell _ cell⟩, mem⟩
      · exact .inr ⟨⟨str, hcell _ cell⟩, mem⟩
    exact preCaches.literals.memo u nm hm ⟨e, below', needs'⟩
  have hspOK : StringPackageOK out := by
    refine ⟨fun hf nm hnm => ?_, fun e x hm hc => ?_⟩
    · obtain ⟨text, h, d, hsp, hcell, hspell, hdecl, hu, hp, hden⟩ := preCaches.stringPackageSafe.1 hf nm hnm
      exact ⟨text, h, d, hsp, hcell, hspell, hdecl, hu, hp, hden.mono grow⟩
    · obtain ⟨y, hy⟩ := preCaches.entry.1.2.2.present hm
      have hyx : y = .Str x := Option.some.inj ((hxN.cells _ _ hy).symm.trans hc)
      subst hyx
      exact preCaches.stringPackageSafe.2 e x hm hy
  have hnatVis : NatLiteralVisibleOK out :=
    preCaches.natLitVisible.of_transport grow.2.2.2.2.2 (fun _ h => h)
      (fun e n hm hc => by
        obtain ⟨y, hy⟩ := preCaches.entry.1.2.2.present hm
        have hyx : y = .Nat n := Option.some.inj ((hxN.cells _ _ hy).symm.trans hc)
        subst hyx; exact hy)
      (fun _ d hd => ⟨d, hd⟩) (fun _ _ _ hv => hv)
  have hclosed : DeclsClosed t' s.env := preCaches.declsClosed.grow hrep.live hxN
  have hfpAg : FingerprintsAgree s out :=
    FingerprintsAgree.of_arenaExtends hxN hxL grow.2.2.2.2.2 (fun _ _ h => h)
  have hfp : FingerprintsValidFor out out.fingerprints := preCaches.fingerprints.mono hfpAg
  have hcaches : RepCaches out g :=
    ⟨preCaches.cached, moveHolder preCaches.packageHolder, moveHolder preCaches.baseHolder,
     hpool, hpoolPhys, hentry, hlit, hspOK, hnatVis, hclosed, hfp, preCaches.constant⟩
  have hjobs : RepJobs out k g := by
    have jm := hrep.jobs.model
    have jm' : RepJobsModel out k g := by reframe_rep jm with [grow, hfpAg]
    exact RepJobs.of_empty hquiesc jm'
  exact ⟨⟨hrep.notFailed, hphys, hrep.partialShape, henv', hrep.journaled, hcaches, hjobs⟩, grow⟩

private theorem queryLoopPost_of_step {s out : parse.Input} {t1 : term.Terms}
    {k : Model.K} {g : RepGhost} {q : parse.query.Query} {n : Usize} {ps : List Model.Name}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp0 : TermsPhysOK s.t) (hp1 : TermsPhysOK t1)
    (hgrow1 : ArenasExtend s { s with t := t1 })
    (hbk1 : TermsBackingKept s.t t1) (hmap1 : Layered.Session.MapKeep s.t t1)
    (hpk1 : PackingKeep s.t t1) (hstr1 : TermStringsUtf8 s.t → TermStringsUtf8 t1)
    (hnext : QueryLoopPost { s with t := t1 } out k g q n ps r) :
    QueryLoopPost s out k g q n ps r where
  state := hnext.state
  growth := hgrow1.trans hnext.growth
  recordUpdate := hnext.recordUpdate
  backing := hbk1.trans hnext.backing
  mapKeep := hmap1.trans hnext.mapKeep
  hintChains := fun _ =>
    let h := hnext.state.phys.terms.store.hints
    ⟨h.headsIn, h.prevDown, h.prevKeysIn, h.prevInj, h.headNotPrev, h.headsInj, h.headsListed⟩
  image := fun img himg => hnext.image img (singleBaseImage_of_packing hpk1 hbk1 hmap1 himg)
  extendsImage := fun img himg hext =>
    hnext.extendsImage img (singleBaseImage_of_packing hpk1 hbk1 hmap1 himg)
      (extendingBase_of_prefix hp0 hp1 hgrow1 hext)
  strings := fun hutf8 => hnext.strings (hstr1 hutf8)
  bounds := hnext.bounds
  answer := fun a ha mq ma hqDen haDen => by
    have hqDen1 : QueryDenotes { s with t := t1 } ps n q mq := by
      cases q <;> cases mq <;> try exact False.elim hqDen
      · exact ⟨hqDen.1, hqDen.2.1.mono hgrow1, hqDen.2.2⟩
      · exact ⟨hqDen.1, hqDen.2.1.mono hgrow1, hqDen.2.2⟩
      · exact ⟨hqDen.1, hqDen.2.1.mono hgrow1, hqDen.2.2.1.mono hgrow1, hqDen.2.2.2⟩
    exact hnext.answer a ha mq ma hqDen1 haDen

/-- The query loop's body run on a legal cursor. -/
theorem query_loop_simP {cfg : limits.Config}
    {o : Option InputId} {qc : Cursor pureSignature}
    {s s' : parse.Input}
    {k : Model.K}
    {g : RepGhost}
    {params : alloc.vec.Vec U32}
    {q : parse.query.Query}
    {n : Usize}
    {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name} {kn : nbe.Known}
    (hrep : FlushInput s k g) (hsafe : SafeRowsFor s k g)
    (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps)
    (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions s.env synthetic.Context.LIVE kn)
    (hstate : QueryState g.rows s.env kn s.t st)
    (hqBound : match (generalizing := false) q with
      | .Whnf e | .Infer e => e.val < termLen s.t.scope
      | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope)
    (hnoFree : match (generalizing := false) q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) qc)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.query.Input.query_loop0_loop0 s params q n st cfg) qc = .ok (r, s')) :
    QueryLoopPost s s' k g q n ps r := by
  unfold bodyAt at hrun
  obtain ⟨⟨⟨r', s''⟩, rest0⟩, hrun, hret⟩ := bind_eq_ok hrun
  obtain ⟨hrEq, hsEq⟩ := Prod.mk.inj (Result.ok_injective hret)
  subst r'; subst s''
  rw [Twin.Body.Kernel.parse.query.Input.query_loop0_loop0.eq_body] at hrun
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : parse.Input × alloc.vec.Vec U32 × parse.query.Query × Usize × nbe.Store × limits.Config)
      (qc : Cursor pureSignature)
      (result : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input)
      (_ : Cursor pureSignature) =>
      ∀ (k : Model.K) (g : RepGhost) (ps : List Model.Name) (kn : nbe.Known),
        FlushInput p.1 k g → SafeRowsFor p.1 k g → Model.Inv k → p.1.jobs.val = [] →
        List.Forall₂ (DenotesName p.1) p.2.1.val ps → ps.Nodup →
        StorePhysOK p.2.2.2.2.1 p.1.t.scope p.1.env.names →
        HolderOK p.1.t p.1.env p.2.2.2.2.1.verdict_known p.2.2.2.2.1.native →
        nbe.Known.new p.1.env synthetic.Context.LIVE = .ok kn →
        KnownResolutions p.1.env synthetic.Context.LIVE kn →
        QueryState g.rows p.1.env kn p.1.t p.2.2.2.2.1 →
        (match (generalizing := false) p.2.2.1 with
          | .Whnf e | .Infer e => e.val < termLen p.1.t.scope
          | .DefEq a b => a.val < termLen p.1.t.scope ∧ b.val < termLen p.1.t.scope) →
        (match (generalizing := false) p.2.2.1 with
          | .Whnf e | .Infer e => scope_backend.Storage.has_free_at p.1.t.scope e = .ok false
          | .DefEq a b =>
              scope_backend.Storage.has_free_at p.1.t.scope a = .ok false ∧
              scope_backend.Storage.has_free_at p.1.t.scope b = .ok false) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        QueryLoopPost p.1 result.2 k g p.2.2.1 p.2.2.2.1 ps result.1)
    _ ?_ () (s, params, q, n, st, cfg) qc (r, s') rest0 hrun
    k g ps kn hrep hsafe hinv hquiesc hps hnd hst hhold hkn hkr hstate hqBound hnoFree hq
  intro _ ⟨s, params, q, n, st, c⟩ calls ih qc ⟨r, out⟩ rest run
    k g ps kn hrep hsafe hinv hquiesc hps hnd hst hhold hkn hkr hstate hqBound hnoFree hleg
  dsimp only at run ⊢
  -- Step 1: core.mem.take s.t
  obtain ⟨⟨t0, _⟩, mid0, hTake, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, mid0a, hDef, hTakeRet⟩ := bind_body_ok hTake
  obtain ⟨_, hcutDef⟩ := body_prefix _ _ hDef
  have hTakeLift := MBody.evalWith_lift_ok hTakeRet
  have hlegAfterTake : AllReplies (LegalReply pureSessionProgram.closures o) mid0 := by
    rw [hTakeLift.2]
    exact allReplies_suffix (hcutDef ▸ hleg)
  have ht0 : t0 = s.t := (Prod.mk.inj (Result.ok_injective hTakeLift.1)).1.symm
  subst ht0
  -- Step 2: clone params
  obtain ⟨v, hClone, run⟩ := bind_lift_ok run
  -- Step 3: check.Checker.new
  obtain ⟨ck, mid1, hNew, run⟩ := bind_body_ok run
  obtain ⟨uNew, hcutNew⟩ := body_prefix _ _ hNew
  have hlegNew : AllReplies (LegalReply pureSessionProgram.closures o) uNew :=
    fun x hx => hlegAfterTake x (hcutNew ▸ List.mem_append_left _ hx)
  have hlegAfterNew : AllReplies (LegalReply pureSessionProgram.closures o) mid1 :=
    allReplies_suffix (hcutNew ▸ hlegAfterTake)
  have hNewTrunc := body_truncate _ (hcutNew ▸ hNew)
  obtain ⟨ck₀, hNewSrc, hMod0, _, hckT, hckEnv⟩ :=
    EvalPollSim.checker_new_sim (fun _ => hrep.phys.nameMapFlat) hlegNew hNewTrunc
  -- Step 4: nbe.Engine.native_on_demand ck.en
  obtain ⟨e1, hOnDemand, run⟩ := bind_lift_ok run
  unfold nbe.Engine.native_on_demand at hOnDemand
  have he1 : e1 = { ck.en with native := .OnDemand } := (Result.ok_injective hOnDemand).symm
  subst he1
  let ck1 : check.Checker := { ck with en := { ck.en with native := .OnDemand } }
  let ck1₀ : check.Checker := { ck₀ with en := { ck₀.en with native := .OnDemand } }
  have hqc : QueryChecker s.env params s.t st ck1₀ := ⟨_, v, ck₀, hClone, hNewSrc, rfl⟩
  have hMod1 : EvalPollSim.CheckerEqModToken ck1 ck1₀ := by
    refine ⟨?_, hMod0.2⟩
    have h1 := hMod0.1
    unfold EvalPollSim.EngineEqModToken at h1 ⊢
    change { ck.en with native := .OnDemand } =
      { { ck₀.en with native := .OnDemand } with
        budget := { ck₀.en.budget with cancel := ck.en.budget.cancel } }
    rw [h1]
  -- Derive physical, Inv, OuterOK, EvalTransferWF on ck1
  obtain ⟨G0, storeInv0⟩ := hstate.inv
  have hnat0 := hstate.nat hkn
  obtain ⟨G', Δ, hinv₀, ho₀, -, -, ht₀, henv₀, hctx₀, hkn₀, hloc₀, -, -, -, -⟩ :=
    query_checker_ok (rows := g.rows) hqc hstate.store hstate.levels hstate.inst hstate.env hkn hnat0 storeInv0
  have hinv1 : Inv (engineWorld ck1.en) G' Δ ck1.en := by
    have hwEq : engineWorld ck1.en = engineWorld ck1₀.en := by
      have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]; rfl
    rw [hwEq]; exact inv_of_eqModToken hMod1.1 hinv₀
  have ho1 : OuterOK g.rows ck1.en := outerOK_of_eqModToken hMod1.1 ho₀
  have hck1T : ck1.en.t = s.t := hckT
  have hck1Env : ck1.en.env = s.env := hckEnv
  have hck1Ctx : ck1.en.context = synthetic.Context.LIVE := by
    have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]; exact hctx₀
  have hck1Kn : ck1.en.known = kn := by
    have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]; exact hkn₀
  have hck1Loc : ck1.en.locals.val = [] := by
    have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]; exact hloc₀
  have hck1Wanted : ck1.en.wanted = none := by
    have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]; exact hqc.wanted
  have hck₀Phys : EnginePhysOK g.rows ck₀.en := by
    have hparamsIn : ∀ p ∈ v.val, p.val < arenaLen s.env.names := by
      intro p hp
      rw [quotientCloneParams hClone] at hp
      have hmem : ∃ nm, DenotesName s p nm := by
        clear hnd
        generalize hl : params.val = l at hps hp
        clear hl
        induction hps with
        | nil => cases hp
        | cons h1 _ ih =>
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨_, h1⟩
          · exact ih hp'
      obtain ⟨_, hden⟩ := hmem
      have hcell : ∃ k, arenaCell s.env.name_keys p.val = some k := by
        cases hden <;> exact ⟨_, ‹_›⟩
      obtain ⟨_, hk⟩ := hcell
      rw [hrep.phys.keys.tables.2.2.1, ← arenaVals_length hrep.phys.keys.tables.2.1]
      rw [arenaCell_eq_vals hrep.phys.keys.tables.2.1] at hk
      exact (List.getElem?_eq_some_iff.mp hk).1
    have hctxNames : ContextNamesIn synthetic.Context.LIVE s.env.names := by
      simp [ContextNamesIn, synthetic.Context.LIVE, KnownNamesIn, nbe.Known.NONE, Array.repeat]
    unfold check.Checker.new check.Checker.with_safety at hNewSrc
    obtain ⟨st1, hSt1, hNewSrc⟩ := bind_eq_ok hNewSrc
    obtain ⟨en, hEn, hNewSrc⟩ := bind_eq_ok hNewSrc
    cases Result.ok_injective hNewSrc
    have hSt1Phys : StorePhysOK st1 s.t.scope s.env.names := by
      unfold nbe.Store.new_local_context at hSt1
      obtain ⟨_, _, hSt1⟩ := bind_eq_ok hSt1
      obtain ⟨_, _, hSt1⟩ := bind_eq_ok hSt1
      obtain ⟨_, _, hSt1⟩ := bind_eq_ok hSt1
      cases Result.ok_injective hSt1
      exact ⟨⟨hst.termsIn.1, hst.termsIn.2⟩, ⟨hst.names.lvlNames, hst.names.valNames⟩⟩
    exact engine_new_phys_ok hrep.phys.terms hrep.phys.termNames hrep.phys.envRows
      hrep.phys.envNames hrep.phys.keys hctxNames hSt1Phys hparamsIn
      (fun _ impossible => by cases impossible) hEn
  have hck1₀Phys : EnginePhysOK g.rows ck1₀.en :=
    ⟨⟨hck₀Phys.terms.terms, hck₀Phys.terms.storeTerms, hck₀Phys.terms.locals,
      hck₀Phys.terms.frozen, hck₀Phys.terms.failureExpr⟩,
     ⟨hck₀Phys.names.tNames, hck₀Phys.names.storeNames, hck₀Phys.names.envRows,
      hck₀Phys.names.envNames, hck₀Phys.names.keys, hck₀Phys.names.known,
      hck₀Phys.names.ctxNames, hck₀Phys.names.params, hck₀Phys.names.failureNames⟩⟩
  have hck1Phys : EnginePhysOK g.rows ck1.en := hck1₀Phys.of_eqModToken hMod1.1
  have hck1WF : EvalPollSim.EvalTransferWF ck1.en :=
    { storeWF := hck1T ▸ hrep.phys.terms.store.terms.store
      termLevelsWF := hck1T ▸ hrep.phys.terms.levels.mem
      termLevelMapFlat := fun fm hfm => by
        rw [hck1T] at hfm; exact hrep.phys.levelMapBase fm hfm
      namesWF := hck1Env ▸ hrep.phys.keys.tables.1
      declsFlat := hck1Env ▸ hrep.phys.declsFlat
      nameMapFlat := hck1Env ▸ hrep.phys.nameMapFlat
      storeLevelsWF := hinv1.levels.mem
      storeLevelMapFlat := hinv1.clearable.uFlat }
  have hck1Flat : LevelMapBaseOK ck1.en.t := hck1T ▸ hrep.phys.levelMapBase
  have hck1Vk : ck1.en.s.verdict_known = kn := by
    have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]
    change ck₀.en.s.verdict_known = kn
    unfold check.Checker.new check.Checker.with_safety at hNewSrc
    obtain ⟨_, _, hNewSrc⟩ := bind_eq_ok hNewSrc
    obtain ⟨en, hEn, hNewSrc⟩ := bind_eq_ok hNewSrc
    cases Result.ok_injective hNewSrc
    obtain ⟨_, _, _, hKnEn, _, _, _, _, hVk, _, _, _⟩ := engine_new_fields hEn
    exact hVk.trans (Result.ok_injective (hKnEn.symm.trans hkn))
  have hck1Hold : HolderOK s.t s.env ck1.en.s.verdict_known ck1.en.s.native := by
    have h1 := hMod1.1; unfold EvalPollSim.EngineEqModToken at h1; rw [h1]
    change HolderOK s.t s.env ck₀.en.s.verdict_known ck₀.en.s.native
    unfold check.Checker.new check.Checker.with_safety at hNewSrc
    obtain ⟨st1, hSt1, hNewSrc⟩ := bind_eq_ok hNewSrc
    obtain ⟨en, hEn, hNewSrc⟩ := bind_eq_ok hNewSrc
    cases Result.ok_injective hNewSrc
    have hSt1Eq : st1.verdict_known = st.verdict_known ∧ st1.native = st.native := by
      unfold nbe.Store.new_local_context at hSt1
      obtain ⟨_, _, hSt1⟩ := bind_eq_ok hSt1
      obtain ⟨_, _, hSt1⟩ := bind_eq_ok hSt1
      obtain ⟨_, _, hSt1⟩ := bind_eq_ok hSt1
      cases Result.ok_injective hSt1
      exact ⟨rfl, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, hVk, hKeep, hClear, _⟩ := engine_new_fields hEn
    by_cases hsame : st1.verdict_known = en.known
    · rw [hVk, hKeep hsame, ← hsame, hSt1Eq.1, hSt1Eq.2]
      exact hhold
    · intro ctx' _
      have hempty := hClear hsame
      intro n hmem
      rw [hempty] at hmem
      cases hmem
  have hops : ∀ x ∈ queryOperands q, x.val < termLen ck1.en.t.scope := by
    rw [hck1T]
    cases q with
    | Whnf e | Infer e =>
      intro x hx; simp [queryOperands] at hx; subst hx; exact hqBound
    | DefEq a b =>
      intro x hx; simp [queryOperands] at hx
      rcases hx with rfl | rfl
      · exact hqBound.1
      · exact hqBound.2
  -- Step 5: parse.query.answer ck1 q n
  obtain ⟨⟨ansR, ck2⟩, mid2, hAns, run⟩ := bind_body_ok run
  obtain ⟨uAns, hcutAns⟩ := body_prefix _ _ hAns
  have hlegAns : AllReplies (LegalReply pureSessionProgram.closures o) uAns :=
    fun x hx => hlegAfterNew x (hcutAns ▸ List.mem_append_left _ hx)
  have hlegAfterAns : AllReplies (LegalReply pureSessionProgram.closures o) mid2 :=
    allReplies_suffix (hcutAns ▸ hlegAfterNew)
  obtain ⟨hp2, hwf2, hpre2, hstr2, henv2, hctx2, hkn2, hvk2, hnat2, hbk2, hmap2, hpk2, hretry2, hbd2⟩ :=
    query_answer_frameP hck1WF hck1Phys hinv1 ho1 hck1Flat hck1Loc hck1Wanted hops hlegAfterNew hAns
  rw [hck1T] at hpre2 hstr2 hbk2 hmap2 hpk2
  rw [hck1Env] at henv2
  rw [hck1Ctx] at hctx2
  rw [hck1Kn] at hkn2
  -- Step 6: wanted + into_parts
  obtain ⟨wanted, hWanted, run⟩ := bind_lift_ok run
  unfold nbe.Engine.impl.wanted at hWanted
  have hwEq : wanted = ck2.en.wanted := (Result.ok_injective hWanted).symm
  subst hwEq
  obtain ⟨⟨t1, st1⟩, hParts, run⟩ := bind_lift_ok run
  unfold check.Checker.into_parts nbe.Engine.into_parts at hParts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hParts)
  -- Common post-answer terms facts
  have hnames1 : TermNamesIn ck2.en.t s.env.names := henv2 ▸ hp2.names.tNames
  have hgrow1_tmp : ArenasExtend s { s with t := ck2.en.t } :=
    arenasExtend_terms_of_prefix hrep.phys.terms hp2.terms.terms hpre2
  have henvOK1 : EnvOK ck2.en.t s.env synthetic.Context.LIVE g.rows :=
    hrep.live.grow hgrow1_tmp.2.2.1 hrep.phys.terms.levels.mem hp2.terms.terms.levels.mem hgrow1_tmp.2.2.2.1
  revert run
  cases hW : ck2.en.wanted with
  | none =>
    intro run
    dsimp only at run
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    obtain ⟨hrep1, hgrow1⟩ := flushInput_of_query_terms hrep hquiesc hp2.terms.terms hnames1
      hpre2 hbk2 hmap2 henvOK1
    refine {
      state := hrep1
      growth := hgrow1
      recordUpdate := rfl
      backing := hbk2
      mapKeep := hmap2
      hintChains := fun _ =>
        let h := hp2.terms.terms.store.hints
        ⟨h.headsIn, h.prevDown, h.prevKeysIn, h.prevInj, h.headNotPrev, h.headsInj, h.headsListed⟩
      image := fun img himg => singleBaseImage_of_packing hpk2 hbk2 hmap2 himg
      extendsImage := fun img _ hext => extendingBase_of_prefix hrep.phys.terms hp2.terms.terms hgrow1 hext
      strings := fun hutf8 => by unfold TermStringsUtf8 at hutf8 ⊢; rw [hstr2]; exact hutf8
      bounds := fun e he => hbd2 e he
      answer := fun a ha mq ma hqDen haDen => ?_ }
    subst ha
    have hqRows : QuerySafeRows s k g := ⟨hrep.phys.envRows, hsafe.complete, hsafe.sound⟩
    have hAnsTrunc := body_truncate _ (hcutAns ▸ hAns)
    cases q <;> cases mq <;> try exact False.elim hqDen
    all_goals
      obtain ⟨hpsEq, hqMatch⟩ := hqDen
      have hpsMq : List.Forall₂ (DenotesName s) params.val _ := hpsEq.symm ▸ hps
      have hndMq : List.Nodup _ := hpsEq.symm ▸ hnd
      cases a <;> cases ma <;> try exact False.elim haDen
      all_goals
        exact query_answer_soundP hrep.phys.keys hrep.phys.terms.store hqRows hinv hpsMq hndMq hkn
          hstate ⟨.refl _, fun _ _ h => h⟩ hqc hMod1 hck1WF hck1Phys hck1Flat
          hqMatch hnoFree hlegAns hAnsTrunc haDen
  | some op =>
    intro run
    dsimp only at run
    obtain ⟨⟨hm, vback⟩, hVerd, run⟩ := bind_lift_ok run
    unfold nbe.Store.verdicts at hVerd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hVerd)
    obtain ⟨⟨settledDecls, t2, hm1⟩, mid3, hAuth, run⟩ := bind_body_ok run
    obtain ⟨_, hcutAuth⟩ := body_prefix _ _ hAuth
    have hlegAfterAuth : AllReplies (LegalReply pureSessionProgram.closures o) mid3 :=
      allReplies_suffix (hcutAuth ▸ hlegAfterAns)
    -- Extract StoreInv on ck2.en.s from hretry2 op hW
    obtain ⟨G2, hqp2⟩ := hretry2 op hW
    have hstoreInv2 : StoreInv (staticWorld ck2.en.t s.env synthetic.Context.LIVE kn) G2 ck2.en.s s.env := by
      have hw2 : engineWorld ck2.en = staticWorld ck2.en.t s.env synthetic.Context.LIVE kn :=
        engineWorld_eq_staticWorld rfl henv2 hctx2 hkn2
      have hsi := hqp2.inv.toStoreInv (W := engineWorld ck2.en)
      rw [hw2, henv2] at hsi
      exact hsi
    have hclosed1 : DeclsClosed ck2.en.t s.env := hrep.caches.declsClosed.grow hrep.live hgrow1_tmp.2.2.1
    have hhold1 : HolderOK ck2.en.t s.env ck2.en.s.verdict_known ck2.en.s.native := by
      rw [hvk2, hnat2]
      exact hck1Hold.grow hgrow1_tmp.2.2.1 hgrow1_tmp.2.2.2.1 (.refl _) (.refl _)
        (fun _ d hd => ⟨d, hd, .refl d⟩)
    have hvk1Eq : ck2.en.s.verdict_known = kn := hvk2.trans hck1Vk
    have hflat1 : LevelMapBaseOK ck2.en.t := hrep.phys.levelMapBase.of_mapKeep hmap2
    obtain ⟨hp3, hpre3, hbk3, hmap3, hpk3, _, henvOK2, hclosed2, hhold2, _, hstoreInv3,
        harenas3, hlevels3, hnodes3⟩ :=
      queryAuthorized_stepP hp2.terms.terms hflat1 henvOK1 hrep.phys.keys.tables.2.1.base hkn hkr hclosed1 hhold1 hvk1Eq
        hstoreInv2 hlegAfterAns hAuth
    have hnames2 : TermNamesIn t2 s.env.names :=
      ⟨fun i u hu => hnames1.levels i u (hlevels3 ▸ hu),
       fun i nd hn => hnames1.nodes i nd (hnodes3 ▸ hn)⟩
    have hpre12 : TermsPrefix s.t t2 := hpre2.trans hpre3
    have hbk12 : TermsBackingKept s.t t2 := hbk2.trans hbk3
    have hmap12 : Layered.Session.MapKeep s.t t2 := hmap2.trans hmap3
    have hpk12 : PackingKeep s.t t2 := hpk2.trans hpk3
    obtain ⟨hrep2, hgrow2⟩ := flushInput_of_query_terms hrep hquiesc hp3 hnames2
      hpre12 hbk12 hmap12 henvOK2
    have hsafe2 : SafeRowsFor { s with t := t2 } k g :=
      ⟨fun row hr => let ⟨h, d, hd, hden⟩ := hsafe.complete row hr; ⟨h, d, hd, hden.mono hgrow2⟩,
       fun h d hd hu hp => let ⟨row, hr, hden⟩ := hsafe.sound h d hd hu hp; ⟨row, hr, hden.mono hgrow2⟩⟩
    have hps2 : List.Forall₂ (DenotesName { s with t := t2 }) params.val ps :=
      hps.imp fun _ _ h => h.mono hgrow2
    have hst1Phys : StorePhysOK { ck2.en.s with native := hm1 } ck2.en.t.scope s.env.names :=
      ⟨⟨hp2.terms.storeTerms.1, hp2.terms.storeTerms.2⟩,
       ⟨henv2 ▸ hp2.names.storeNames.lvlNames, henv2 ▸ hp2.names.storeNames.valNames⟩⟩
    have hst2Phys : StorePhysOK { ck2.en.s with native := hm1 } t2.scope s.env.names :=
      storePhysOK_mono hp2.terms.terms.store.terms.store hp3.store.terms.store
        hrep.phys.keys.tables.1 hrep.phys.keys.tables.1 hst1Phys hpre3 (NamesPrefix.refl _)
    have hhold2' : HolderOK t2 s.env ({ ck2.en.s with native := hm1 }).verdict_known hm1 := by
      change HolderOK t2 s.env ck2.en.s.verdict_known hm1
      rw [hvk1Eq]; exact hhold2
    have hstate2 : QueryState g.rows s.env kn t2 { ck2.en.s with native := hm1 } :=
      ⟨hp3.store, hp3.levels, hp3.inst, henvOK2, hclosed2, hhold2 synthetic.Context.LIVE hkr.headsAt,
       G2, hstoreInv3⟩
    have hlenLe : termLen s.t.scope ≤ termLen t2.scope :=
      termLen_le_of_prefix hrep.phys.terms.store.terms.store hp3.store.terms.store hpre12
    have hqBound2 : match (generalizing := false) q with
        | .Whnf e | .Infer e => e.val < termLen t2.scope
        | .DefEq a b => a.val < termLen t2.scope ∧ b.val < termLen t2.scope := by
      cases q with
      | Whnf e | Infer e => exact Nat.lt_of_lt_of_le hqBound hlenLe
      | DefEq a b => exact ⟨Nat.lt_of_lt_of_le hqBound.1 hlenLe, Nat.lt_of_lt_of_le hqBound.2 hlenLe⟩
    have hnoFree2 : match (generalizing := false) q with
        | .Whnf e | .Infer e => scope_backend.Storage.has_free_at t2.scope e = .ok false
        | .DefEq a b =>
            scope_backend.Storage.has_free_at t2.scope a = .ok false ∧
            scope_backend.Storage.has_free_at t2.scope b = .ok false := by
      cases q with
      | Whnf e | Infer e =>
        exact has_free_at_of_extends hgrow2.2.2.1 hnoFree
      | DefEq a b =>
        exact ⟨has_free_at_of_extends hgrow2.2.2.1 hnoFree.1,
          has_free_at_of_extends hgrow2.2.2.1 hnoFree.2⟩
    have hnext := ih () ({ s with t := t2 }, params, q, n, { ck2.en.s with native := hm1 }, c)
      mid3 (r, out) rest (MBody.evalWith_call_ok run)
      k g ps kn hrep2 hsafe2 hinv hquiesc hps2 hnd hst2Phys hhold2' hkn hkr hstate2
      hqBound2 hnoFree2 hlegAfterAuth
    have hstr12 : TermStringsUtf8 s.t → TermStringsUtf8 t2 := by
      intro hutf8 i str hcell
      have hcell1 : arenaCell ck2.en.t.scope.strs i = some str := by
        rw [arenaCell_agree hp3.store.terms.store.strs hp2.terms.terms.store.terms.store.strs harenas3.strs.symm]
        exact hcell
      rw [hstr2] at hcell1
      exact hutf8 i str hcell1
    exact queryLoopPost_of_step hrep.phys.terms hp3 hgrow2 hbk12 hmap12 hpk12 hstr12 hnext

/-- What a `query` run from `s` to `s'` with result `r` establishes: on an answer, the parameters and the
query's operands denote a model query whose answer the result denotes, and the model steps to it; on a refusal, the
model refuses, poisoned or not. The saved marks are unchanged. -/
def QuerySimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32)
    (qry : parse.query.Query) (n : Usize)
    (r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ ans, r = .Ok ans →
      ∃ (ps : List Model.Name) (mq : Model.Query) (mans : Model.QueryAnswer),
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        (match qry, mq with
          | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s' e tm ∧ m = n.val
          | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s' e tm ∧ m = n.val
          | .DefEq a b, .defEq ps' ta tb m =>
              ps' = ps ∧ DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧ m = n.val
          | _, _ => False) ∧
        (match ans, mans with
          | .Term e, .term tm => DenotesTerm s' e tm
          | .DefEq b, .flag b' => b = b'
          | _, _ => False) ∧
        Model.Step k (.query mq) (.answer mans) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- A name index accepted by `Input.valid_name` lies in the name arena and denotes a model name. -/
private theorem query_validName_denotes {s : parse.Input} {nm : U32}
    (keys : NameKeysOK s.env) (hcall : declaration.Input.valid_name s nm = .ok (.Ok ())) :
    ∃ n, DenotesName s nm n := by
  unfold declaration.Input.valid_name at hcall
  simp only [env.Environment.impl.names, lift, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at hcall
    obtain ⟨e, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | some x =>
    have hcell : Leap.EndStatement.arenaCell s.env.names nm.val = some x := by
      rw [← arenaCell_of_try_get ho]
      simp
    have hlenN : nm.val < Leap.EndStatement.arenaLen s.env.names :=
      keys.tables.1.some_lt hcell
    exact denotesName_total_of_wf keys (by rw [← keys.tables.2.2.1]; exact hlenN)

private theorem query_validExpr_bound {s : parse.Input} {rows : U32 → Option env.Decl} {e : U32}
    (phys : FlushPhysical s rows) (hcall : declaration.Input.valid_expr s e = .ok (.Ok ())) :
    e.val < termLen s.t.scope := by
  unfold declaration.Input.valid_expr at hcall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at hcall
    obtain ⟨err, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | some v =>
    unfold scope_backend.Storage.try_view_node at ho
    simp only [lift, bind_ok] at ho
    obtain ⟨p, hp0, ho⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ho
    cases p with
    | none =>
      simp only [core.option.Option.map] at ho
      cases Result.ok_injective ho
    | some pn =>
      have hcell : Leap.EndStatement.arenaCell s.t.scope.packed e.val = some pn := by
        rw [← arenaCell_of_try_get hp0]
        simp
      exact phys.terms.store.terms.store.packed.some_lt hcell

private theorem query_forall_denotesName {s : parse.Input} :
    ∀ (xs : List U32), (∀ x ∈ xs, ∃ nm, DenotesName s x nm) →
      ∃ ps : List Model.Name, List.Forall₂ (DenotesName s) xs ps
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨nm, hnm⟩ := h x (by simp)
    obtain ⟨ps, hps⟩ := query_forall_denotesName xs (fun y hy => h y (by simp [hy]))
    exact ⟨nm :: ps, .cons hnm hps⟩

private theorem flushPhysical_denotationArenas {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : FlushPhysical s rows) : DenotationArenasOK s :=
  ⟨hp.keys, hp.terms, hp.termNames⟩

private theorem flushInput_stringFlag {s : parse.Input} {k : Model.K} {g : RepGhost}
    (flag : Bool) (hrep : FlushInput s k g)
    (cached : flag = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (admitted : flag = true → StringPackageAdmitted s)
    (mono : s.string_package = true → flag = true) :
    FlushInput { s with string_package := flag } k g ∧
      FlushFrame s { s with string_package := flag } g := by
  let out : parse.Input := { s with string_package := flag }
  have hphys : FlushPhysical out g.rows := {
    terms := hrep.phys.terms
    termNames := hrep.phys.termNames
    envRows := hrep.phys.envRows
    keys := hrep.phys.keys
    envNames := hrep.phys.envNames
    envHandles := hrep.phys.envHandles
    quotValid := hrep.phys.quotValid
    unleased := hrep.phys.unleased
    compactNone := hrep.phys.compactNone
    levelMapBase := hrep.phys.levelMapBase
    hintIndex := hrep.phys.hintIndex
    depsTail := hrep.phys.depsTail
    nameMapFlat := hrep.phys.nameMapFlat
    declsFlat := hrep.phys.declsFlat
    closuresFlat := hrep.phys.closuresFlat
  }
  have lit : LiteralAdmission out := ⟨cached, hrep.caches.literals.memo⟩
  have spOK : StringPackageOK out :=
    ⟨fun hf nm hnm => admitted hf nm hnm,
     fun e x hmark hcell => mono (hrep.caches.stringPackageSafe.2 e x hmark hcell)⟩
  have hx : ArenasExtend s out := ArenasExtend.refl s
  have fp : FingerprintsAgree s out := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun n d h => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact h⟩
  have fp' : FingerprintsValidFor out out.fingerprints := hrep.caches.fingerprints.mono fp
  have natVis : NatLiteralVisibleOK out := hrep.caches.natLitVisible
  have caches : RepCaches out g := by
    have c := hrep.caches
    reframe_rep c with [hx, lit, spOK, natVis, fp']
  have jobs : RepJobs out k g := by
    have j := hrep.jobs
    reframe_rep j with [hx, fp]
  have hrep' : FlushInput out k g :=
    ⟨hrep.notFailed, hphys, hrep.partialShape, hrep.live, hrep.journaled, caches, jobs⟩
  have hframe : FlushFrame s out g := {
    growth := ArenasExtend.refl _
    physical := hphys
    termsBacking := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    envBacking := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    mapKeep := rfl
    env := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    decls := rfl
    nameMap := rfl
    nameIntern := rfl
    views := rfl
    journals := hrep.journaled
    transaction := rfl
    readers := ⟨rfl, rfl, rfl⟩
    dependencyUndo := rfl
    dependencies := rfl
    root := rfl
    threads := rfl
    baseVerdicts := rfl
    recordingDeps := rfl
    written := rfl
    baseHolder := hrep.caches.baseHolder
    hintChains := id
    image := fun _ => id
    extendsImage := fun _ _ ⟨w⟩ => ⟨{ w with all := w.all }⟩
    strings := id
  }
  exact ⟨hrep', hframe⟩

private theorem query_checkStringLiterals_step {o : Option InputId} {q rest : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s k g)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_string_literals s e).eval
      (Twin.Body.Kernel.parse.Input.check_string_literals s e).entry q = .ok ((r, s'), rest)) :
    s' = { s with string_package := s'.string_package } ∧
    FlushInput s' k g ∧ FlushFrame s s' g := by
  have wf := hrep.phys.terms.store.terms.store
  have hsrc : s.check_string_literals e = .ok (r, s') :=
    Leap.Host.Transfer.parse.Input.check_string_literals_src wf.packed wf.extra wf.level_args
      hrep.phys.terms.levels.mem hrep.phys.keys.tables.1 hrep.phys.nameMapFlat hrep.phys.declsFlat
      hrep.phys.closuresFlat legal run
  obtain ⟨same, ready, admitted, mono, _⟩ :=
    check_string_literals_flag hrep.phys.keys.tables hrep.phys.terms.store.terms
      hrep.caches.literals.cached hrep.caches.stringPackageSafe.1 hsrc
  obtain ⟨hrep', hframe⟩ := flushInput_stringFlag s'.string_package hrep ready admitted mono
  rw [← same] at hrep' hframe
  exact ⟨same, hrep', hframe⟩

private theorem safeRows_flushed_mono {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (hsafe : SafeRowsFor s k g) (hext : ArenasExtend s s') :
    SafeRowsFor s' k.flushed g := by
  have hlog : Model.logical k.flushed.entries = Model.logical k.entries := by
    simp only [Model.K.flushed, Model.logical, List.flatMap_map]
  refine ⟨fun r hr => ?_, fun h d hd hu hp => ?_⟩
  · rw [hlog] at hr
    obtain ⟨h, d, hd, hden⟩ := hsafe.complete r hr
    exact ⟨h, d, hd, hden.mono hext⟩
  · obtain ⟨r, hr, hden⟩ := hsafe.sound h d hd hu hp
    exact ⟨r, hlog.symm ▸ hr, hden.mono hext⟩

private theorem query_liveKnown_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {kn : nbe.Known}
    (nameMapFlat : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.live_known s).eval
      (Twin.Body.Kernel.parse.Input.live_known s).entry q = .ok (kn, rest)) :
    nbe.Known.new s.env synthetic.Context.LIVE = .ok kn := by
  rw [Twin.Body.Kernel.parse.Input.live_known.eq_body] at run
  exact Leap.Host.Transfer.nbe.Known.new_src nameMapFlat legal run

private theorem query_withVerdicts_src {o : Option InputId} {q rest : Cursor pureSignature}
    {kn : nbe.Known}
    {hm : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Store.with_verdicts kn hm).eval
      (Twin.Body.Kernel.nbe.Store.with_verdicts kn hm).entry q = .ok (st, rest)) :
    nbe.Store.with_verdicts kn hm = .ok st := by
  rw [Twin.Body.Kernel.nbe.Store.with_verdicts.eq_body] at run
  obtain ⟨fresh, _, hdefRun, run⟩ := body_bind_ok run
  have hdef := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src legal hdefRun
  obtain ⟨done, _⟩ := body_lift_ok run
  unfold nbe.Store.with_verdicts
  rw [hdef, bind_ok]
  exact done

private theorem query_bound_of_terms_eq {before after : term.Terms} {qry : parse.query.Query}
    (same : after = before)
    (bounds : match (generalizing := false) qry with
      | .Whnf e | .Infer e => e.val < termLen before.scope
      | .DefEq a b => a.val < termLen before.scope ∧ b.val < termLen before.scope) :
    match (generalizing := false) qry with
    | .Whnf e | .Infer e => e.val < termLen after.scope
    | .DefEq a b => a.val < termLen after.scope ∧ b.val < termLen after.scope := by
  subst after
  exact bounds

private theorem query_parameter_names_extend {s s' : parse.Input}
    {ids : List U32} {ns : List Model.Name} (growth : ArenasExtend s s')
    (names : List.Forall₂ (DenotesName s) ids ns) : List.Forall₂ (DenotesName s') ids ns :=
  names.imp fun _ _ h => h.mono growth

private theorem query_post_of_loop {s self3 outS : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {qry : parse.query.Query} {n : Usize} {ps : List Model.Name}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hfr13 : FlushFrame s self3 g) (hflushOK : k.FlushOK)
    (hrep3 : FlushInput self3 k.flushed g)
    (hps3 : List.Forall₂ (DenotesName self3) params.val ps) (hnd : ps.Nodup)
    (hqBound3 : match qry with
      | .Whnf e | .Infer e => e.val < termLen self3.t.scope
      | .DefEq a b => a.val < termLen self3.t.scope ∧ b.val < termLen self3.t.scope)
    (qlp : QueryLoopPost self3 outS k.flushed g qry n ps r) :
    QueryPost s outS k g params qry n r := by
  have hfrAll : FlushFrame s outS g := hfr13.trans qlp.toFlushFrame
  refine ⟨hfrAll.growth, ?_, ?_⟩
  · intro a ha
    refine ⟨hfrAll, hflushOK, qlp.state, ps, ?_⟩
    have hpsOut : List.Forall₂ (DenotesName outS) params.val ps :=
      query_parameter_names_extend qlp.growth hps3
    have hma : ∃ ma, AnswerDenotes outS a ma := by
      cases a with
      | Term e =>
        obtain ⟨tm, htm⟩ := denotesTerm_total_of_arenas
          (flushPhysical_denotationArenas qlp.state.phys) (qlp.bounds e ha)
        exact ⟨.term tm, htm⟩
      | DefEq b => exact ⟨.flag b, rfl⟩
    obtain ⟨ma, hma⟩ := hma
    cases qry with
    | Whnf e =>
      obtain ⟨tm, htm⟩ := denotesTerm_total_of_arenas
        (flushPhysical_denotationArenas hrep3.phys) hqBound3
      have hqDen : QueryDenotes self3 ps n (.Whnf e) (.whnf ps tm n.val) := ⟨rfl, htm, rfl⟩
      exact ⟨.whnf ps tm n.val, ma, hpsOut, hnd,
        ⟨rfl, htm.mono qlp.growth, rfl⟩, hma, qlp.answer a ha _ ma hqDen hma⟩
    | Infer e =>
      obtain ⟨tm, htm⟩ := denotesTerm_total_of_arenas
        (flushPhysical_denotationArenas hrep3.phys) hqBound3
      have hqDen : QueryDenotes self3 ps n (.Infer e) (.infer ps tm n.val) := ⟨rfl, htm, rfl⟩
      exact ⟨.infer ps tm n.val, ma, hpsOut, hnd,
        ⟨rfl, htm.mono qlp.growth, rfl⟩, hma, qlp.answer a ha _ ma hqDen hma⟩
    | DefEq a0 b0 =>
      obtain ⟨ta, hta⟩ := denotesTerm_total_of_arenas
        (flushPhysical_denotationArenas hrep3.phys) hqBound3.1
      obtain ⟨tb, htb⟩ := denotesTerm_total_of_arenas
        (flushPhysical_denotationArenas hrep3.phys) hqBound3.2
      have hqDen : QueryDenotes self3 ps n (.DefEq a0 b0) (.defEq ps ta tb n.val) :=
        ⟨rfl, hta, htb, rfl⟩
      exact ⟨.defEq ps ta tb n.val, ma, hpsOut, hnd,
        ⟨rfl, hta.mono qlp.growth, htb.mono qlp.growth, rfl⟩, hma,
        qlp.answer a ha _ ma hqDen hma⟩
  · intro err herr
    subst herr
    exact .afterFlush hfrAll hflushOK qlp.state

start_proof query_simP_proof {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {qry : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s k g) (hsafe : SafeRowsFor s k g) (hinv : Model.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.query' s params qry n) used rest (r, s')) :
    QueryPost s s' k g params qry n r := by
  dsimp only [BodyRun] at hrun
  rw [Twin.Body.Kernel.parse.query.Input.query'.eq_body] at hrun
  obtain ⟨iter0, hiter0, hrun⟩ := body_bind_lift_ok hrun
  have hiter0Slice : iter0.slice.val = params.val ∧ iter0.i = 0 := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      core.slice.Slice.iter at hiter0
    cases Result.ok_injective hiter0
    exact ⟨rfl, rfl⟩
  rw [Twin.Body.Kernel.parse.query.Input.query_loop0.eq_body] at hrun
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (arg : core.slice.iter.Iter U32 × parse.Input × alloc.vec.Vec U32 × parse.query.Query × Usize)
      qc (out : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (∀ (used : Cursor pureSignature) (σ σ' : ReplyState),
        qc = used ++ tail →
        SimpleReplies pureSessionProgram.closures o σ used σ' →
        arg.2.1 = s → arg.2.2.1 = params → arg.2.2.2.1 = qry → arg.2.2.2.2 = n →
        arg.1.slice.val = params.val →
        (∀ x ∈ params.val.take arg.1.i, ∃ nm, DenotesName s x nm) →
        QueryPost s out.2 k g params qry n out.1))
    _ ?_ () (iter0, s, params, qry, n) (used ++ rest) (r, s') rest hrun).2
    used σ σ' rfl hq rfl rfl rfl rfl hiter0Slice.1 (by simp [hiter0Slice.2])
  intro _ ⟨iter, self, params', qry', n'⟩ calls ih qc out tail run
  have hpre : ∀ i x q w mid, calls i x q = .ok (w, mid) → ∃ pre, q = pre ++ mid :=
    fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix hpre _ _ run, ?_⟩
  intro used σ σ' hqc hq hself hparams hqry hn hslice hseen
  dsimp only at hself hparams hqry hn hslice hseen
  cases hself; cases hparams; cases hqry; cases hn; cases hqc
  dsimp only at run
  obtain ⟨⟨opt, iter1⟩, hnext, run0⟩ := bind_lift_ok run
  rcases out with ⟨outR, outS⟩
  cases opt
  case some param =>
    dsimp only at run0
    have hstep : ∃ hlt : iter.i < params.val.length, param = params.val[iter.i]'hlt ∧
        iter1.slice.val = params.val ∧ iter1.i = iter.i + 1 := by
      unfold core.slice.iter.IteratorSliceIter.next at hnext
      split at hnext
      · rename_i hlt
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hnext)
        have hlt' : iter.i < params.val.length := by simpa [Slice.len, hslice] using hlt
        have hp' : param = iter.slice.val[iter.i]'(by simpa [hslice] using hlt') :=
          (Option.some.inj h1).symm
        refine ⟨hlt', ?_, by rw [← h2]; exact hslice, by rw [← h2]⟩
        simpa [hslice] using hp'
      · cases (Prod.mk.inj (Result.ok_injective hnext)).1
    obtain ⟨hlt, hparamEq, hslice1, hi1⟩ := hstep
    obtain ⟨vRes, mid, vRun, run1⟩ := bind_body_ok run0
    obtain ⟨uV, hmid⟩ := body_prefix _ _ vRun
    obtain ⟨uRest, hrest⟩ := member_prefix hpre _ _ run1
    have hused : used = uV ++ uRest :=
      List.append_cancel_right (by simpa [List.append_assoc, hrest] using hmid)
    subst hused
    obtain ⟨σMid, hqV, hqRest⟩ := SimpleReplies.split hq
    cases vRes with
    | Err err =>
      dsimp only at run1
      obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
      exact ⟨ArenasExtend.refl s, (fun _ h => by cases h), fun _ _ => .beforeFlush rfl⟩
    | Ok u =>
      cases u
      dsimp only at run1
      have hvSrc := Leap.Host.Transfer.declaration.Input.valid_name_src
        hrep.phys.keys.tables.1 (SimpleReplies.allLegal hqV) (body_truncate _ (hmid ▸ vRun))
      obtain ⟨nm, hnm⟩ := query_validName_denotes hrep.phys.keys hvSrc
      have hseen1 : ∀ x ∈ params.val.take iter1.i, ∃ nm, DenotesName s x nm := by
        rw [hi1, List.take_add_one]
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hseen x hx
        · rw [List.getElem?_eq_getElem hlt] at hx
          simp only [Option.toList_some, List.mem_singleton] at hx
          exact ⟨nm, hx ▸ hparamEq ▸ hnm⟩
      exact (ih () (iter1, s, params, qry, n) mid (outR, outS) tail (MBody.evalWith_call_ok run1)).2
        uRest σMid σ' hrest hqRest rfl rfl rfl rfl hslice1 hseen1
  case' none =>
    dsimp only at run0
    have hge : params.val.length ≤ iter.i := by
      unfold core.slice.iter.IteratorSliceIter.next at hnext
      split at hnext
      · cases (Prod.mk.inj (Result.ok_injective hnext)).1
      · rename_i hnot
        have : ¬ (iter.i < params.val.length) := by simpa [Slice.len, hslice] using hnot
        omega
    obtain ⟨ps, hps⟩ := query_forall_denotesName params.val (by
      simpa [List.take_of_length_le hge] using hseen)
    obtain ⟨s0, q0, s0Run, run1⟩ := MBody.evalWith_bind_ok run0
    obtain ⟨u0, hq0⟩ := member_prefix hpre _ _ s0Run
    obtain ⟨uAfter0, hafter0⟩ := member_prefix hpre _ _ run1
    have hused0 : used = u0 ++ uAfter0 :=
      List.append_cancel_right (by simpa [List.append_assoc, hafter0] using hq0)
    subst hused0
    obtain ⟨σ0, hqS0, hqAfter0⟩ := SimpleReplies.split hq
    obtain ⟨s1, q1, s1Run, run2⟩ := MBody.evalWith_bind_ok run1
    obtain ⟨u1, hq1⟩ := member_prefix hpre _ _ s1Run
    obtain ⟨uAfter1, hafter1⟩ := member_prefix hpre _ _ run2
    have hused1 : uAfter0 = u1 ++ uAfter1 :=
      List.append_cancel_right (by simpa [List.append_assoc, hafter1, hafter0] using hq1)
    subst hused1
    obtain ⟨σ1, hqS1, hqAfter1⟩ := SimpleReplies.split hqAfter0
    have hS1 : (∀ q', s1 = .inl q' → q' = qry ∧
          match (generalizing := false) qry with
          | .Whnf e | .Infer e => e.val < termLen s.t.scope
          | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope) ∧
        (∀ res out1, s1 = .inr (res, out1) → out1 = s ∧ ∃ err, res = .Err err) := by
      have wfS := hrep.phys.terms.store.terms.store
      have hlegal0 := SimpleReplies.allLegal hqS0
      have hlegal1 := SimpleReplies.allLegal hqS1
      have hSingle {e : U32} (hs0 : s0 = .inl (qry, e))
          (hqryE : match (generalizing := false) qry with | .Whnf e' | .Infer e' => e' = e | .DefEq _ _ => False) :
          (∀ q', s1 = .inl q' → q' = qry ∧
            match (generalizing := false) qry with
            | .Whnf e | .Infer e => e.val < termLen s.t.scope
            | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope) ∧
          (∀ res out1, s1 = .inr (res, out1) → out1 = s ∧ ∃ err, res = .Err err) := by
        subst hs0
        dsimp only at s1Run
        obtain ⟨vr, midV, vRun, s1Run⟩ := bind_body_ok s1Run
        obtain ⟨uV, hmidV⟩ := body_prefix _ _ vRun
        obtain ⟨uVRest, hvRest⟩ := member_prefix hpre _ _ s1Run
        have hu1 : u1 = uV ++ uVRest :=
          List.append_cancel_right (by simpa [List.append_assoc, hvRest, hafter1, hq1] using hmidV)
        subst hu1
        have hlegV : AllReplies (LegalReply pureSessionProgram.closures o) uV :=
          fun x hx => hlegal1 x (List.mem_append_left _ hx)
        cases vr with
        | Err err =>
          dsimp only at s1Run
          obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective done
          exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨rfl, err, rfl⟩)⟩
        | Ok u =>
          cases u
          dsimp only at s1Run
          obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective done
          have hsrc := Leap.Host.Transfer.declaration.Input.valid_expr_src wfS hlegV (body_truncate _ (hmidV ▸ vRun))
          have hbd := query_validExpr_bound hrep.phys hsrc
          refine ⟨fun _ h => ?_, (fun _ _ h => by cases h)⟩
          cases h
          refine ⟨rfl, ?_⟩
          cases qry with
          | Whnf _ | Infer _ => dsimp only at hqryE; subst hqryE; exact hbd
          | DefEq _ _ => cases hqryE
      cases qry with
      | Whnf e =>
        obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s0Run
        exact hSingle (Result.ok_injective done).symm rfl
      | Infer e =>
        obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s0Run
        exact hSingle (Result.ok_injective done).symm rfl
      | DefEq a b =>
        dsimp only at s0Run
        obtain ⟨vr1, mid1, vRun1, s0Run⟩ := bind_body_ok s0Run
        obtain ⟨uA, hmidA⟩ := body_prefix _ _ vRun1
        obtain ⟨uARest, haRest⟩ := member_prefix hpre _ _ s0Run
        have hu0 : u0 = uA ++ uARest :=
          List.append_cancel_right (by simpa [List.append_assoc, haRest, hq0] using hmidA)
        subst hu0
        have hlegA : AllReplies (LegalReply pureSessionProgram.closures o) uA :=
          fun x hx => hlegal0 x (List.mem_append_left _ hx)
        have hlegARest : AllReplies (LegalReply pureSessionProgram.closures o) uARest :=
          fun x hx => hlegal0 x (List.mem_append_right _ hx)
        cases vr1 with
        | Err err =>
          dsimp only at s0Run
          obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s0Run
          cases Result.ok_injective done
          dsimp only at s1Run
          obtain ⟨done1, _⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective done1
          exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨rfl, err, rfl⟩)⟩
        | Ok u =>
          cases u
          have hsrcA := Leap.Host.Transfer.declaration.Input.valid_expr_src wfS hlegA (body_truncate _ (hmidA ▸ vRun1))
          have hbdA := query_validExpr_bound hrep.phys hsrcA
          dsimp only at s0Run
          obtain ⟨vr2, mid2, vRun2, s0Run⟩ := bind_body_ok s0Run
          obtain ⟨uB, hmidB⟩ := body_prefix _ _ vRun2
          obtain ⟨uBRest, hbRest⟩ := member_prefix hpre _ _ s0Run
          have huARest : uARest = uB ++ uBRest :=
            List.append_cancel_right (by simpa [List.append_assoc, hbRest, haRest] using hmidB)
          subst huARest
          have hlegB : AllReplies (LegalReply pureSessionProgram.closures o) uB :=
            fun x hx => hlegARest x (List.mem_append_left _ hx)
          cases vr2 with
          | Err err =>
            dsimp only at s0Run
            obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s0Run
            cases Result.ok_injective done
            dsimp only at s1Run
            obtain ⟨done1, _⟩ := MBody.evalWith_lift_ok s1Run
            cases Result.ok_injective done1
            exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨rfl, err, rfl⟩)⟩
          | Ok u =>
            cases u
            dsimp only at s0Run
            obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s0Run
            cases Result.ok_injective done
            dsimp only at s1Run
            obtain ⟨done1, _⟩ := MBody.evalWith_lift_ok s1Run
            cases Result.ok_injective done1
            have hsrcB := Leap.Host.Transfer.declaration.Input.valid_expr_src wfS hlegB (body_truncate _ (hmidB ▸ vRun2))
            have hbdB := query_validExpr_bound hrep.phys hsrcB
            exact ⟨(fun _ h => by cases h; exact ⟨rfl, hbdA, hbdB⟩), (fun _ _ h => by cases h)⟩
    cases s1
    case inr p =>
      rcases p with ⟨res1, out1⟩
      dsimp only at run2
      obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
      obtain ⟨hout1, err, herr⟩ := hS1.2 res1 out1 rfl
      subst out1; subst herr
      exact ⟨ArenasExtend.refl s, (fun _ h => by cases h), fun _ _ => .beforeFlush rfl⟩
    case' inl query1 =>
      dsimp only at run2
      obtain ⟨hq1eq, hqBound⟩ := hS1.1 query1 rfl
      subst query1
      obtain ⟨⟨rFlush, self1⟩, qFlush, flushRun, run3⟩ := bind_body_ok run2
      obtain ⟨uFlush, hqFlush⟩ := body_prefix _ _ flushRun
      obtain ⟨uTail, htail⟩ := member_prefix hpre _ _ run3
      have huAfter1 : uAfter1 = uFlush ++ uTail :=
        List.append_cancel_right (by simpa [List.append_assoc, htail, hafter1] using hqFlush)
      subst huAfter1
      obtain ⟨σFlush, hqFlushRep, hqTailRep⟩ := SimpleReplies.split hqAfter1
      have hflushRunBody : BodyRun (Twin.Body.Kernel.parse.Input.flush s) uFlush qFlush (rFlush, self1) := by
        simpa only [BodyRun, hqFlush] using flushRun
      have hflushLegal := (poolHandleFrame (flush_balanced s) hflushRunBody hqFlushRep).2
      have hflushOrd : BodyRun (Twin.Body.Kernel.parse.Input.flush_with_order s false) uFlush qFlush (rFlush, self1) := by
        dsimp only [BodyRun] at hflushRunBody ⊢
        rwa [Twin.Body.Kernel.parse.Input.flush.eq_body] at hflushRunBody
      have fpost := flush_with_order_simP hrep hsafe hinv hflushLegal hflushOrd
      cases rFlush
      case Err err =>
        dsimp only at run3
        obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
        exact ⟨fpost.frame.growth, (fun _ h => by cases h),
          fun _ _ => .inFlush fpost.frame (fpost.refusal err rfl)⟩
      case' Ok u =>
        cases u
        dsimp only at run3
        obtain ⟨hflushOK, _, hjobs1, hrep1⟩ := fpost.success rfl
        have hinv1 : Model.Inv k.flushed := Model.inv_step hinv (.flush hrep.notFailed.2 hflushOK)
        have hps1 : List.Forall₂ (DenotesName self1) params.val ps :=
          hps.imp fun _ _ h => h.mono fpost.frame.growth
        have hlenLe : termLen s.t.scope ≤ termLen self1.t.scope :=
          termLen_le_of_prefix hrep.phys.terms.store.terms.store hrep1.phys.terms.store.terms.store
            fpost.frame.growth.1
        have hqBound1 : match (generalizing := false) qry with
            | .Whnf e | .Infer e => e.val < termLen self1.t.scope
            | .DefEq a b => a.val < termLen self1.t.scope ∧ b.val < termLen self1.t.scope := by
          cases qry with
          | Whnf e | Infer e => exact Nat.lt_of_lt_of_le hqBound hlenLe
          | DefEq a b => exact ⟨Nat.lt_of_lt_of_le hqBound.1 hlenLe, Nat.lt_of_lt_of_le hqBound.2 hlenLe⟩
        have hlegalTail : AllReplies (LegalReply pureSessionProgram.closures o) uTail :=
          SimpleReplies.allLegal hqTailRep
        -- Decompose s2 (duplicate universe parameter check)
        obtain ⟨s2, q2, s2Run, run4⟩ := MBody.evalWith_bind_ok run3
        obtain ⟨u2, hq2⟩ := member_prefix hpre _ _ s2Run
        obtain ⟨uAfter2, hafter2⟩ := member_prefix hpre _ _ run4
        have huTail : uTail = u2 ++ uAfter2 :=
          List.append_cancel_right (by simpa [List.append_assoc, hafter2, htail] using hq2)
        subst huTail
        have hlegalAfter2 : AllReplies (LegalReply pureSessionProgram.closures o) uAfter2 :=
          fun x hx => hlegalTail x (List.mem_append_right _ hx)
        have hS2 : (∀ self2, s2 = .inl self2 → self2 = self1 ∧ ps.Nodup) ∧
            (∀ res out2, s2 = .inr (res, out2) → out2 = self1 ∧ ∃ err, res = .Err err) := by
          by_cases hlen : alloc.vec.Vec.len params > 1#usize
          · replace s2Run := (evalWith_dite_pos hlen).symm.trans s2Run
            obtain ⟨b, hb, s2Run⟩ := bind_lift_ok s2Run
            by_cases hbt : b = true
            · replace s2Run := (evalWith_dite_pos hbt).symm.trans s2Run
              obtain ⟨e, _, _, s2Run⟩ := bind_body_ok s2Run
              obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s2Run
              cases Result.ok_injective done
              exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨rfl, e, rfl⟩)⟩
            · replace s2Run := (evalWith_dite_neg hbt).symm.trans s2Run
              obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s2Run
              cases Result.ok_injective done
              have hbF : b = false := Bool.eq_false_iff.mpr hbt
              have hndU : params.val.Nodup := by
                have h := has_duplicates_false (hbF ▸ hb)
                simpa only [vec_deref_val] using h
              exact ⟨(fun _ h => by cases h; exact ⟨rfl, DenotesName.nodup hrep1.phys.keys hps1 hndU⟩),
                (fun _ _ h => by cases h)⟩
          · replace s2Run := (evalWith_dite_neg hlen).symm.trans s2Run
            obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s2Run
            cases Result.ok_injective done
            have hndU : params.val.Nodup := by
              have hle : params.val.length ≤ 1 := by
                have : ¬ (1 < params.val.length) := by simpa [alloc.vec.Vec.len] using hlen
                omega
              cases hlst : params.val with
              | nil => exact List.nodup_nil
              | cons a tl =>
                cases tl with
                | nil => exact List.nodup_singleton a
                | cons b tl' => rw [hlst] at hle; simp at hle
            exact ⟨(fun _ h => by cases h; exact ⟨rfl, DenotesName.nodup hrep1.phys.keys hps1 hndU⟩),
              (fun _ _ h => by cases h)⟩
        cases s2
        case inr p =>
          rcases p with ⟨res2, out2⟩
          dsimp only at run4
          obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run4
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
          obtain ⟨hout2, err, herr⟩ := hS2.2 res2 out2 rfl
          subst out2; subst herr
          exact ⟨fpost.frame.growth, (fun _ h => by cases h), fun _ _ => .afterFlush fpost.frame hflushOK hrep1⟩
        case' inl self2 =>
          dsimp only at run4
          obtain ⟨hself2, hnd⟩ := hS2.1 self2 rfl
          subst self2
          -- Decompose s3 and s4 (has_free_at + check_string_literals)
          obtain ⟨s3, q3, s3Run, run5⟩ := MBody.evalWith_bind_ok run4
          obtain ⟨u3, hq3⟩ := member_prefix hpre _ _ s3Run
          obtain ⟨uAfter3, hafter3⟩ := member_prefix hpre _ _ run5
          have huAfter2 : uAfter2 = u3 ++ uAfter3 :=
            List.append_cancel_right (by simpa [List.append_assoc, hafter3, hafter2] using hq3)
          subst huAfter2
          have hlegal3 : AllReplies (LegalReply pureSessionProgram.closures o) u3 :=
            fun x hx => hlegalAfter2 x (List.mem_append_left _ hx)
          have hlegalAfter3 : AllReplies (LegalReply pureSessionProgram.closures o) uAfter3 :=
            fun x hx => hlegalAfter2 x (List.mem_append_right _ hx)
          obtain ⟨s4, q4, s4Run, run6⟩ := MBody.evalWith_bind_ok run5
          obtain ⟨u4, hq4⟩ := member_prefix hpre _ _ s4Run
          obtain ⟨uAfter4, hafter4⟩ := member_prefix hpre _ _ run6
          have huAfter3 : uAfter3 = u4 ++ uAfter4 :=
            List.append_cancel_right (by simpa [List.append_assoc, hafter4, hafter3] using hq4)
          subst huAfter3
          have hlegal4 : AllReplies (LegalReply pureSessionProgram.closures o) u4 :=
            fun x hx => hlegalAfter3 x (List.mem_append_left _ hx)
          have hlegalAfter4 : AllReplies (LegalReply pureSessionProgram.closures o) uAfter4 :=
            fun x hx => hlegalAfter3 x (List.mem_append_right _ hx)
          have hS4 :
              (∀ self3 query2, s4 = .inl (self3, query2) →
                query2 = qry ∧
                self3 = { self1 with string_package := self3.string_package } ∧
                FlushInput self3 k.flushed g ∧ FlushFrame self1 self3 g ∧
                (match (generalizing := false) qry with
                  | .Whnf e | .Infer e => scope_backend.Storage.has_free_at self3.t.scope e = .ok false
                  | .DefEq a b =>
                      scope_backend.Storage.has_free_at self3.t.scope a = .ok false ∧
                      scope_backend.Storage.has_free_at self3.t.scope b = .ok false)) ∧
              (∀ res out4, s4 = .inr (res, out4) →
                FlushInput out4 k.flushed g ∧ FlushFrame self1 out4 g ∧ ∃ err, res = .Err err) := by
            have hSingle {e : U32} (hs3 : s3 = .inl (qry, e))
                (hqryE : match (generalizing := false) qry with | .Whnf e' | .Infer e' => e' = e | .DefEq _ _ => False) :
                (∀ self3 query2, s4 = .inl (self3, query2) →
                  query2 = qry ∧
                  self3 = { self1 with string_package := self3.string_package } ∧
                  FlushInput self3 k.flushed g ∧ FlushFrame self1 self3 g ∧
                  (match (generalizing := false) qry with
                    | .Whnf e | .Infer e => scope_backend.Storage.has_free_at self3.t.scope e = .ok false
                    | .DefEq a b =>
                        scope_backend.Storage.has_free_at self3.t.scope a = .ok false ∧
                        scope_backend.Storage.has_free_at self3.t.scope b = .ok false)) ∧
                (∀ res out4, s4 = .inr (res, out4) →
                  FlushInput out4 k.flushed g ∧ FlushFrame self1 out4 g ∧ ∃ err, res = .Err err) := by
              subst hs3
              dsimp only at s4Run
              obtain ⟨sc, hsc, s4Run⟩ := bind_lift_ok s4Run
              change Result.ok self1.t.scope = .ok sc at hsc
              cases Result.ok_injective hsc
              obtain ⟨b, qFree, freeRun, s4Run⟩ := bind_body_ok s4Run
              obtain ⟨uFree, hqFree⟩ := body_prefix _ _ freeRun
              obtain ⟨uFreeRest, hfreeRest⟩ := member_prefix hpre _ _ s4Run
              have hu4 : u4 = uFree ++ uFreeRest :=
                List.append_cancel_right (by simpa [List.append_assoc, hfreeRest, hafter4, hq4] using hqFree)
              subst hu4
              have hlegFree : AllReplies (LegalReply pureSessionProgram.closures o) uFree :=
                fun x hx => hlegal4 x (List.mem_append_left _ hx)
              have hlegFreeRest : AllReplies (LegalReply pureSessionProgram.closures o) uFreeRest :=
                fun x hx => hlegal4 x (List.mem_append_right _ hx)
              have hfreeSrc := Leap.Host.Transfer.scope_backend.Storage.has_free_at_src
                hrep1.phys.terms.store.terms.store.packed.base hlegFree (body_truncate _ (hqFree ▸ freeRun))
              by_cases hbt : b = true
              · replace s4Run := (evalWith_dite_pos hbt).symm.trans s4Run
                obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s4Run
                obtain ⟨e1, _, done⟩ := bind_eq_ok done
                cases Result.ok_injective done
                exact ⟨(fun _ _ h => by cases h),
                  (fun _ _ h => by cases h; exact ⟨hrep1, FlushFrame.refl hrep1, e1, rfl⟩)⟩
              · replace s4Run := (evalWith_dite_neg hbt).symm.trans s4Run
                have hbF : b = false := Bool.eq_false_iff.mpr hbt
                rw [hbF] at hfreeSrc
                obtain ⟨⟨r1, s3'⟩, qLit, litRun, s4Run⟩ := bind_body_ok s4Run
                obtain ⟨uLit, hqLit⟩ := body_prefix _ _ litRun
                obtain ⟨uLitRest, hlitRest⟩ := member_prefix hpre _ _ s4Run
                have huFreeRest : uFreeRest = uLit ++ uLitRest :=
                  List.append_cancel_right (by simpa [List.append_assoc, hlitRest, hfreeRest] using hqLit)
                subst huFreeRest
                have hlegLit : AllReplies (LegalReply pureSessionProgram.closures o) uLit :=
                  fun x hx => hlegFreeRest x (List.mem_append_left _ hx)
                obtain ⟨same3, hrep3, hframe3⟩ :=
                  query_checkStringLiterals_step hrep1 hlegLit (body_truncate _ (hqLit ▸ litRun))
                obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s4Run
                cases r1 with
                | Err e1 =>
                  cases Result.ok_injective done
                  exact ⟨(fun _ _ h => by cases h),
                    (fun _ _ h => by cases h; exact ⟨hrep3, hframe3, e1, rfl⟩)⟩
                | Ok _ =>
                  cases Result.ok_injective done
                  refine ⟨fun _ _ h => ?_, (fun _ _ h => by cases h)⟩
                  cases h
                  have ht3 : s3'.t = self1.t := by have := congrArg parse.Input.t same3; exact this
                  refine ⟨rfl, same3, hrep3, hframe3, ?_⟩
                  cases qry with
                  | Whnf _ | Infer _ =>
                    dsimp only at hqryE; subst hqryE
                    rwa [ht3]
                  | DefEq _ _ => cases hqryE
            cases qry with
            | Whnf e =>
              obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s3Run
              exact hSingle (Result.ok_injective done).symm rfl
            | Infer e =>
              obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s3Run
              exact hSingle (Result.ok_injective done).symm rfl
            | DefEq a b =>
              dsimp only at s3Run
              obtain ⟨sc1, hsc1, s3Run⟩ := bind_lift_ok s3Run
              change Result.ok self1.t.scope = .ok sc1 at hsc1
              cases Result.ok_injective hsc1
              obtain ⟨b1, qFree1, freeRun1, s3Run⟩ := bind_body_ok s3Run
              obtain ⟨uF1, hqF1⟩ := body_prefix _ _ freeRun1
              obtain ⟨uF1Rest, hf1Rest⟩ := member_prefix hpre _ _ s3Run
              have hu3 : u3 = uF1 ++ uF1Rest :=
                List.append_cancel_right (by simpa [List.append_assoc, hf1Rest, hq3] using hqF1)
              subst hu3
              have hlegF1 : AllReplies (LegalReply pureSessionProgram.closures o) uF1 :=
                fun x hx => hlegal3 x (List.mem_append_left _ hx)
              have hlegF1Rest : AllReplies (LegalReply pureSessionProgram.closures o) uF1Rest :=
                fun x hx => hlegal3 x (List.mem_append_right _ hx)
              have hfree1 := Leap.Host.Transfer.scope_backend.Storage.has_free_at_src
                hrep1.phys.terms.store.terms.store.packed.base hlegF1 (body_truncate _ (hqF1 ▸ freeRun1))
              by_cases hb1 : b1 = true
              · replace s3Run := (evalWith_dite_pos hb1).symm.trans s3Run
                obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s3Run
                obtain ⟨e1, _, done⟩ := bind_eq_ok done
                cases Result.ok_injective done
                dsimp only at s4Run
                obtain ⟨done4, _⟩ := MBody.evalWith_lift_ok s4Run
                cases Result.ok_injective done4
                exact ⟨(fun _ _ h => by cases h),
                  (fun _ _ h => by cases h; exact ⟨hrep1, FlushFrame.refl hrep1, e1, rfl⟩)⟩
              · replace s3Run := (evalWith_dite_neg hb1).symm.trans s3Run
                have hb1F : b1 = false := Bool.eq_false_iff.mpr hb1
                rw [hb1F] at hfree1
                obtain ⟨sc2, hsc2, s3Run⟩ := bind_lift_ok s3Run
                change Result.ok self1.t.scope = .ok sc2 at hsc2
                cases Result.ok_injective hsc2
                obtain ⟨b2, qFree2, freeRun2, s3Run⟩ := bind_body_ok s3Run
                obtain ⟨uF2, hqF2⟩ := body_prefix _ _ freeRun2
                obtain ⟨uF2Rest, hf2Rest⟩ := member_prefix hpre _ _ s3Run
                have huF1Rest : uF1Rest = uF2 ++ uF2Rest :=
                  List.append_cancel_right (by simpa [List.append_assoc, hf2Rest, hf1Rest] using hqF2)
                subst huF1Rest
                have hlegF2 : AllReplies (LegalReply pureSessionProgram.closures o) uF2 :=
                  fun x hx => hlegF1Rest x (List.mem_append_left _ hx)
                have hlegF2Rest : AllReplies (LegalReply pureSessionProgram.closures o) uF2Rest :=
                  fun x hx => hlegF1Rest x (List.mem_append_right _ hx)
                have hfree2 := Leap.Host.Transfer.scope_backend.Storage.has_free_at_src
                  hrep1.phys.terms.store.terms.store.packed.base hlegF2 (body_truncate _ (hqF2 ▸ freeRun2))
                by_cases hb2 : b2 = true
                · replace s3Run := (evalWith_dite_pos hb2).symm.trans s3Run
                  obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s3Run
                  obtain ⟨e2, _, done⟩ := bind_eq_ok done
                  cases Result.ok_injective done
                  dsimp only at s4Run
                  obtain ⟨done4, _⟩ := MBody.evalWith_lift_ok s4Run
                  cases Result.ok_injective done4
                  exact ⟨(fun _ _ h => by cases h),
                    (fun _ _ h => by cases h; exact ⟨hrep1, FlushFrame.refl hrep1, e2, rfl⟩)⟩
                · replace s3Run := (evalWith_dite_neg hb2).symm.trans s3Run
                  have hb2F : b2 = false := Bool.eq_false_iff.mpr hb2
                  rw [hb2F] at hfree2
                  obtain ⟨⟨r1, s3'⟩, qLit1, litRun1, s3Run⟩ := bind_body_ok s3Run
                  obtain ⟨uL1, hqL1⟩ := body_prefix _ _ litRun1
                  obtain ⟨uL1Rest, hl1Rest⟩ := member_prefix hpre _ _ s3Run
                  have huF2Rest : uF2Rest = uL1 ++ uL1Rest :=
                    List.append_cancel_right (by simpa [List.append_assoc, hl1Rest, hf2Rest] using hqL1)
                  subst huF2Rest
                  have hlegL1 : AllReplies (LegalReply pureSessionProgram.closures o) uL1 :=
                    fun x hx => hlegF2Rest x (List.mem_append_left _ hx)
                  have hlegL1Rest : AllReplies (LegalReply pureSessionProgram.closures o) uL1Rest :=
                    fun x hx => hlegF2Rest x (List.mem_append_right _ hx)
                  obtain ⟨same3, hrep3, hframe3⟩ :=
                    query_checkStringLiterals_step hrep1 hlegL1 (body_truncate _ (hqL1 ▸ litRun1))
                  cases r1 with
                  | Err e1 =>
                    dsimp only at s3Run
                    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s3Run
                    cases Result.ok_injective done
                    dsimp only at s4Run
                    obtain ⟨done4, _⟩ := MBody.evalWith_lift_ok s4Run
                    cases Result.ok_injective done4
                    exact ⟨(fun _ _ h => by cases h),
                      (fun _ _ h => by cases h; exact ⟨hrep3, hframe3, e1, rfl⟩)⟩
                  | Ok _ =>
                    dsimp only at s3Run
                    obtain ⟨⟨r2, s4'⟩, qLit2, litRun2, s3Run⟩ := bind_body_ok s3Run
                    obtain ⟨uL2, hqL2⟩ := body_prefix _ _ litRun2
                    obtain ⟨uL2Rest, hl2Rest⟩ := member_prefix hpre _ _ s3Run
                    have huL1Rest : uL1Rest = uL2 ++ uL2Rest :=
                      List.append_cancel_right (by simpa [List.append_assoc, hl2Rest, hl1Rest] using hqL2)
                    subst huL1Rest
                    have hlegL2 : AllReplies (LegalReply pureSessionProgram.closures o) uL2 :=
                      fun x hx => hlegL1Rest x (List.mem_append_left _ hx)
                    obtain ⟨same4, hrep4, hframe4⟩ :=
                      query_checkStringLiterals_step hrep3 hlegL2 (body_truncate _ (hqL2 ▸ litRun2))
                    have same14 : s4' = { self1 with string_package := s4'.string_package } := by
                      rw [same4, same3]
                    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok s3Run
                    cases r2 with
                    | Err e2 =>
                      cases Result.ok_injective done
                      dsimp only at s4Run
                      obtain ⟨done4, _⟩ := MBody.evalWith_lift_ok s4Run
                      cases Result.ok_injective done4
                      exact ⟨(fun _ _ h => by cases h),
                        (fun _ _ h => by cases h; exact ⟨hrep4, hframe3.trans hframe4, e2, rfl⟩)⟩
                    | Ok _ =>
                      cases Result.ok_injective done
                      dsimp only at s4Run
                      obtain ⟨done4, _⟩ := MBody.evalWith_lift_ok s4Run
                      cases Result.ok_injective done4
                      refine ⟨fun _ _ h => ?_, (fun _ _ h => by cases h)⟩
                      cases h
                      have ht14 : s4'.t = self1.t := by have := congrArg parse.Input.t same14; exact this
                      exact ⟨rfl, same14, hrep4, hframe3.trans hframe4,
                        ⟨ht14.symm ▸ hfree1, ht14.symm ▸ hfree2⟩⟩
          cases s4
          case inr p =>
            rcases p with ⟨res4, out4⟩
            dsimp only at run6
            obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run6
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
            obtain ⟨hrep4, hframe4, err, herr⟩ := hS4.2 res4 out4 rfl
            subst herr
            have hfr := fpost.frame.trans hframe4
            exact ⟨hfr.growth, (fun _ h => by cases h), fun _ _ => .afterFlush hfr hflushOK hrep4⟩
          case' inl p =>
            rcases p with ⟨self3, query2⟩
            dsimp only at run6
            obtain ⟨hq2eq, same3, hrep3, hframe3, hnoFree3⟩ := hS4.1 self3 query2 rfl
            subst query2
            clear * - fpost hframe3 hpre same3 run6 hlegalAfter4 hafter4 hrep3 hsafe hps1 hnd hqBound1
              hinv1 hjobs1 hflushOK hnoFree3

finish_proof query_simP_proof := by
  have hfr13 : FlushFrame s self3 g := fpost.frame.trans hframe3
  obtain ⟨known, qKn, knRun, run7⟩ := bind_body_ok run6
  obtain ⟨uKn, hqKn⟩ := body_prefix _ _ knRun
  obtain ⟨uAfterKn, hafterKn⟩ := member_prefix hpre _ _ run7
  have huAfter4 : uAfter4 = uKn ++ uAfterKn :=
    List.append_cancel_right (by simpa [List.append_assoc, hafterKn, hafter4] using hqKn)
  subst huAfter4
  have hlegKn : AllReplies (LegalReply pureSessionProgram.closures o) uKn :=
    fun x hx => hlegalAfter4 x (List.mem_append_left _ hx)
  have hlegAfterKn : AllReplies (LegalReply pureSessionProgram.closures o) uAfterKn :=
    fun x hx => hlegalAfter4 x (List.mem_append_right _ hx)
  have hkn := query_liveKnown_src hrep3.phys.nameMapFlat hlegKn (body_truncate _ (hqKn ▸ knRun))
  have hliveKn : self3.live_known = .ok known := hkn
  have hkr := knownResolutions_of_live_known hliveKn
  obtain ⟨hm, hpool, run8⟩ := bind_lift_ok run7
  obtain ⟨store, qSt, stRun, run9⟩ := bind_body_ok run8
  obtain ⟨uSt, hqSt⟩ := body_prefix _ _ stRun
  obtain ⟨lim, qL, limRun, run9⟩ := MBody.evalWith_bind_ok run9
  obtain ⟨tk, hqL⟩ := body_read_ok (MBody.evalWith_ofBody_ok limRun)
  obtain ⟨uL, hloopL⟩ := member_prefix hpre _ _ run9
  have hloopTail : qSt = (⟨.limitsDeclaring, (), lim, tk⟩ :: uL) ++ tail := by rw [hqL, hloopL]; rfl
  set uLoop := (⟨.limitsDeclaring, (), lim, tk⟩ :: uL : Cursor pureSignature)
  have huAfterKn : uAfterKn = uSt ++ uLoop :=
    List.append_cancel_right (by simpa [List.append_assoc, hloopTail, hafterKn] using hqSt)
  subst huAfterKn
  have hlegSt : AllReplies (LegalReply pureSessionProgram.closures o) uSt :=
    fun x hx => hlegAfterKn x (List.mem_append_left _ hx)
  have hlegLoop : AllReplies (LegalReply pureSessionProgram.closures o) uLoop :=
    fun x hx => hlegAfterKn x (List.mem_append_right _ hx)
  have hstSrc := query_withVerdicts_src hlegSt (body_truncate _ (hqSt ▸ stRun))
  have hstPhys : StorePhysOK store self3.t.scope self3.env.names := storePhysOK_with_verdicts hstSrc
  obtain ⟨_, hreceipts, hhold⟩ := query_store_verdicts hrep3.caches.baseHolder
    (fun st mem => (hrep3.caches.pool st mem).holder) hliveKn hpool hstSrc
  have hstate : QueryState g.rows self3.env known self3.t store :=
    ⟨hrep3.phys.terms.store, hrep3.phys.terms.levels, hrep3.phys.terms.inst,
     hrep3.live, hrep3.caches.declsClosed, hreceipts, Ghost.init,
     with_verdicts_storeInv hstSrc (VerdictsOK.nativeOK_static hreceipts)⟩
  have hsafe3 : SafeRowsFor self3 k.flushed g := safeRows_flushed_mono hsafe hfr13.growth
  have hjobs3 : self3.jobs.val = [] := (congrArg (fun x => x.jobs.val) same3).trans hjobs1
  have hps3 := query_parameter_names_extend hframe3.growth hps1
  have hqBound3 := query_bound_of_terms_eq (qry := qry) (congrArg parse.Input.t same3) hqBound1
  have hloopBody := MBody.evalWith_ofBody_ok run9
  have hlegL : AllReplies (LegalReply pureSessionProgram.closures o) uL :=
    fun x hx => hlegLoop x (List.mem_cons_of_mem _ hx)
  have qlp := query_loop_simP hrep3 hsafe3 hinv1 hjobs3 hps3 hnd hstPhys hhold hkn hkr hstate
    hqBound3 hnoFree3 hlegL (bodyAt_of (body_truncate _ (hloopL ▸ hloopBody)))
  exact query_post_of_loop hfr13 hflushOK hrep3 hps3 hnd hqBound3 qlp

/-- A query on a represented input, run on replies that obey the simple host's rules.
The body validates the parameters and operands, flushes (`flush_with_order_simP` through the nested run),
checks the parameters for duplicates and runs the query loop (`query_loop_simP`). -/
theorem query_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {qry : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hrep : FlushInput s k g) (hsafe : SafeRowsFor s k g) (hinv : Model.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.query' s params qry n) used rest (r, s')) :
    QueryPost s s' k g params qry n r := by
  exact query_simP_proof hrep hsafe hinv hq hrun

theorem session_query_refusal {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (entry : Rep s k g ctr) (refusal : QueryRefusal s out k g) (q : Model.Query) :
    ∃ k', Model.Step k (.query q) .err k' ∧
      (k'.failed = false → Rep out k' g ctr) ∧ (k'.failed = true → RepFailed out k' g ctr) := by
  cases refusal with
  | beforeFlush same =>
    subst out
    exact ⟨k, .refusedBefore (.query q) (Or.inl ⟨q, rfl⟩), fun _ => entry,
      fun bad => by rw [entry.2.1] at bad; cases bad⟩
  | inFlush frame poison =>
    exact ⟨{ k with failed := true }, .refusedInFlush (.query q) (Or.inl ⟨q, rfl⟩),
      (fun bad => by cases bad), fun _ => frame.sessionPoisoned entry poison⟩
  | afterFlush frame checks state =>
    exact ⟨k.flushed, .refusedAfter (.query q) (Or.inl ⟨q, rfl⟩) entry.2.1 checks,
      fun _ => frame.sessionReady entry state,
      fun bad => by change k.failed = true at bad; rw [entry.2.1] at bad; cases bad⟩

theorem session_query_answer {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {a : parse.query.Answer}
    (entry : Rep s k g ctr) (post : QueryPost s out k g params q n (.Ok a)) :
    ∃ ps mq ma,
      List.Forall₂ (DenotesName out) params.val ps ∧ ps.Nodup ∧
      QueryDenotes out ps n q mq ∧ AnswerDenotes out a ma ∧
      Model.Step k (.query mq) (.answer ma) k.flushed ∧ Rep out k.flushed g ctr := by
  obtain ⟨frame, checks, ready, ps, mq, ma, paramsDenote, distinct, qDenotes, aDenotes, answers⟩ :=
    post.answer a rfl
  exact ⟨ps, mq, ma, paramsDenote, distinct, qDenotes, aDenotes,
    .query entry.2.1 checks answers, frame.sessionReady entry ready⟩

theorem session_query_post {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (entry : Rep s k g ctr) (post : QueryPost s out k g params q n r) :
    QuerySimPost s k g ctr params q n r out := by
  cases r with
  | Ok a =>
    exact ⟨k.flushed, g, rfl, post.growth,
      fun ans eq => by cases eq; exact session_query_answer entry post,
      (fun _ bad => by cases bad)⟩
  | Err err =>
    let fallback : Model.Query := .whnf [] (.sort .zero) 0
    obtain ⟨k', step, ready, poison⟩ := session_query_refusal entry (post.refusal err rfl) fallback
    exact ⟨k', g, rfl, post.growth,
      (fun _ bad => by cases bad), fun _ _ => ⟨⟨fallback, step⟩, ready, poison⟩⟩

/-! ### Framing the caller’s pool -/


end Layered.Stateful
