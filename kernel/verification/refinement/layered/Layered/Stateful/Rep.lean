import Layered.Stateful.Phys
import Layered.Stateful.EngineFrame
import Layered.Session.Reach
import Layered.Check.PackageVerdicts
import Layered.Check.StorePool
import Layered.Check.NdjsonDeps
import Layered.Check.EntryPhysCore
import Layered.Check.PackageContext
import Layered.Check.EnvTransaction

/-!
# Simulation relations `Rep` and `RepFailed`

Wires physical Part 1 (`Layered.Stateful.Phys`, `Layered.Stateful.EngineFrame`) directly to the
model-coupling clauses in `Layered.Sim.RepModel` (`SavedMark`, `RepGhost`, `RepRows`,
`RepMarksModel`, `RepJobsModel`) with zero duplicate definitions:
- Part 2 (`MarkOK`, `DepUndoAt`, `IndexIdle`, `RepTokens`, `RepMarks`);
- Part 3 (`RepCaches`, `RepCachesFailed`);
- Part 4 (`JobOK`, `RepJobs`);
- Assembled `Rep` and `RepFailed`.

`RepPhysFailed` carries `EnvHandlesIn` and `QuotKindValid`, and `RepFailed` carries the forward half
of `RepRows` (`RepRowsForward`: every row of `allRows k.entries`, or `k.effectiveRows` under module
views, is physically present in `s.env` and denotes it).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Part 2: transactions and checkpoint tokens -/

/-- All ten `Model.strLitNames` resolve by spelling in `s`'s current view to safe declarations
(`parse.rs:2509-2520`, `nbe/string_schema.rs:141-145`), certified when `s.string_package = true`. -/
def StringPackageAdmitted (s : parse.Input) : Prop :=
  ∀ nm ∈ Model.strLitNames, ∃ text h d,
    SpellingText text ∧ arenaCell s.env.names h.val = some text ∧
    parse.views.Input.spelling s text = Result.ok (some h) ∧
    lookupDeclInMap s.env.decls h = Result.ok (some d) ∧
    d.unsafe_ = false ∧ d.«partial» = false ∧
    DenotesName s h nm

/-- Cache invariant for `s.string_package`: when set, all ten `Model.strLitNames` are admitted safe
in `s`'s current view; and any `.Str` node marked in `s`'s dependency memo implies `s.string_package = true`. -/
def StringPackageOK (s : parse.Input) : Prop :=
  (s.string_package = true → StringPackageAdmitted s) ∧
  (∀ e x, DepMarked s e → termCell s.t.scope e.val = some (.Str x) → s.string_package = true)

/-- Every dependency-marked `.Nat _` term cell has all three `Nat` literal declarations
(`Nat`, `Nat.zero`, `Nat.succ`) present and visible in the current module view.
This is a live-state representation invariant: a refused dependency walk can leave a marked
`.Nat` cell whose literal check never succeeded, and that state is either poisoned or rolled
back, which is why `RepCachesFailed` does not carry it. -/
def NatLiteralVisibleOK (s : parse.Input) : Prop :=
  ∀ e n, DepMarked s e → termCell s.t.scope e.val = some (.Nat n) →
    ∀ nm ∈ Model.natLitNames,
      ∃ h d, DenotesName s h nm ∧ lookupDeclInMap s.env.decls h = Result.ok (some d) ∧
        s.views.visible h = Result.ok true

theorem spelling_some_parts {s : parse.Input} {text : Str} {h : U32}
    (hsp : parse.views.Input.spelling s text = .ok (some h)) :
    nameGet s.env text = .ok (some h) ∧ s.views.visible h = .ok true := by
  unfold parse.views.Input.spelling at hsp
  simp only [env.Environment.impl.name_map, bind_ok] at hsp
  obtain ⟨o, ho, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
  cases o with
  | none => cases Result.ok_injective hsp
  | some n =>
    obtain ⟨vis, _, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
    by_cases heq : vis = n
    · simp only [heq, ↓reduceIte, env.Environment.impl.decls, bind_ok] at hsp
      obtain ⟨b1, _, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
      cases b1
      · simp [core.bool.Bool.then_some] at hsp
      · simp only [↓reduceIte] at hsp
        obtain ⟨b2, hb2, hsp⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsp
        cases b2
        · simp [core.bool.Bool.then_some] at hsp
        · simp only [core.bool.Bool.then_some, ↓reduceIte] at hsp
          have hnh := Option.some.inj (Result.ok_injective hsp)
          subst hnh
          exact ⟨ho, hb2⟩
    · simp [heq, core.bool.Bool.then_some] at hsp

theorem NatLiteralVisibleOK.of_idle_literals {s : parse.Input}
    (hcur : s.views.current = none) (hlit : LiteralAdmission s) :
    NatLiteralVisibleOK s := by
  intro e n hdm hcell nm hnm
  have hnm' : nm ∈ Layered.Check.natLitNames := by
    simp only [Model.natLitNames, Layered.Check.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm ⊢
    exact hnm
  obtain ⟨h, d, _, hdn, hdecl⟩ := hlit.memo e nm hdm ⟨e, .root, .inl ⟨⟨n, hcell⟩, hnm'⟩⟩
  refine ⟨h, d, hdn, hdecl, ?_⟩
  unfold parse.views.ModuleViews.visible
  rw [hcur]

theorem NatLiteralVisibleOK.of_all_false {s : parse.Input}
    (hrec : s.recording_deps = false) (hf : ∀ j, memoFlag s.dependencies j = false) :
    NatLiteralVisibleOK s := by
  intro e _ hdm _
  simp only [DepMarked, hrec, Bool.false_eq_true, ↓reduceIte, MarkedB, hf] at hdm

theorem NatLiteralVisibleOK.of_transport {s s' : parse.Input}
    (h : NatLiteralVisibleOK s)
    (hkeys : ArenaExtends s.env.name_keys s'.env.name_keys)
    (hmark : ∀ e, DepMarked s' e → DepMarked s e)
    (hcells : ∀ e n, DepMarked s' e → termCell s'.t.scope e.val = some (.Nat n) →
      termCell s.t.scope e.val = some (.Nat n))
    (hdecls : ∀ n d, lookupDeclInMap s.env.decls n = Result.ok (some d) →
      ∃ d', lookupDeclInMap s'.env.decls n = Result.ok (some d'))
    (hvis : ∀ n d, lookupDeclInMap s.env.decls n = Result.ok (some d) →
      s.views.visible n = Result.ok true → s'.views.visible n = Result.ok true) :
    NatLiteralVisibleOK s' := by
  intro e n hdm hc nm hnm
  obtain ⟨h0, d0, hdn, hdecl, hv⟩ := h e n (hmark e hdm) (hcells e n hdm hc) nm hnm
  obtain ⟨d', hd'⟩ := hdecls h0 d0 hdecl
  exact ⟨h0, d', NameKeyDenotes.mono hkeys hdn, hd', hvis h0 d0 hdecl hv⟩

/-- What holds of the input a checkpoint returned, with `below` older marks beneath it. -/
structure MarkOK (below : Nat) (m : SavedMark) : Prop where
  phys : RepPhys m.inpC m.rowsC
  views : ViewsIdle m.inpC (below + 1)
  live : EnvOK m.inpC.t m.inpC.env synthetic.Context.LIVE m.rowsC
  idle : m.inpC.jobs.val = [] ∧
    m.inpC.transaction_failed = false ∧ m.inpC.env.checking_cache = none
  entry : EntryPhys m.inpC
  literals : LiteralAdmission m.inpC
  stringPackageSafe : StringPackageOK m.inpC
  natLitVisible : NatLiteralVisibleOK m.inpC
  declsClosed : DeclsClosed m.inpC.t m.inpC.env
  baseHolder : HolderOK m.inpC.t m.inpC.env m.inpC.base_verdicts.1 m.inpC.base_verdicts.2
  owner : m.inpC.transaction = some m.cp.owner
  terms : term.Terms.checkpoint m.inpC.t = .ok m.cp.terms
  names : m.cp.names.val = arenaLen m.inpC.env.names
  memoLen : m.cp.dependencies.val = m.inpC.dependencies.len.val
  count : m.cp.count = m.inpC.count
  stringFlag : m.cp.string_package = m.inpC.string_package
  viewsMark : m.cp.views.current = none
  agrees : EnvAgrees m.inpC.env m.e0

/-- Unmarking the nodes logged since the mark gives the dependency memo the mark saved. -/
def DepUndoAt (s : parse.Input) (m : SavedMark) : Prop :=
  m.cp.dependency_undo.val ≤ s.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag m.inpC.dependencies j =
    (memoFlag s.dependencies j &&
      !(s.dependency_undo.val.drop m.cp.dependency_undo.val).any (fun e => e.val == j))

/-- A reader index map holding `init` and nothing else, with `k` open checkpoints and empty undo logs. -/
def IndexIdle (m : parse.IndexMap) (init : List U32) (k : Nat) : Prop :=
  m.identity.val ≤ init.length ∧
  (∀ i, i < m.identity.val → init[i]?.map (·.val) = some i) ∧
  m.dense.val = init.drop m.identity.val ∧
  (∀ i, KernelModel.FiniteMap.lookup m.sparse.contents i = none) ∧
  match m.undo with
  | none => k = 0
  | some u =>
      0 < k ∧ u.dense.val = init.length ∧ u.replacements.val = [] ∧ u.sparse.val = [] ∧
      u.checkpoints.val = List.replicate (k - 1) (u.dense, 0#usize, 0#usize)

/-- Host-level tie between open marks and `HostState.tokens`. -/
def RepTokens (σ : Leap.Statement.HostState) (g : RepGhost) : Prop :=
  ∀ m ∈ g.marks, σ.tokens m.tokenId = some m.cp

/-- Part 2: transactions, journals, arena extension chains, and open checkpoint tokens. -/
structure RepMarks (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop where
  mark : ∀ i m, g.marks[i]? = some m → MarkOK (g.marks.length - 1 - i) m
  views : ViewsIdle s g.marks.length
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  parents : ∀ i m, g.marks[i]? = some m → m.cp.parent = g.marks[i + 1]?.map (·.cp.owner)
  owners : (g.marks.map (·.cp.owner)).Nodup ∧ ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  chain : (g.marks.reverse.map (·.inpC.t) ++ [s.t]).Pairwise TermsPrefix
  nameChain : (g.marks.reverse.map (·.inpC.env) ++ [s.env]).Pairwise NamesPrefix
  depUndo : ∀ m ∈ g.marks, DepUndoAt s m
  outermost : g.marks = [] → s.dependency_undo.val = []
  depUndoDesc : (g.marks.map (·.cp.dependency_undo.val)).Pairwise (· ≥ ·)
  outermostUndo : ∀ m, g.marks.getLast? = some m → m.cp.dependency_undo.val = 0
  constant : ∀ m ∈ g.marks, m.inpC.base_verdicts = s.base_verdicts ∧
    m.inpC.root = s.root ∧ m.inpC.threads = s.threads
  model : RepMarksModel k g

/-- Every mark was saved while no view was current. -/
theorem RepMarks.savedIdle {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : RepMarks s k g ctr) : ∀ m ∈ g.marks, m.cp.views.current = none := by
  intro m hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact (h.mark i m hi).viewsMark

/-! ### Part 3: caches -/

/-- Part 3: spelling context, package verdicts, worker store pool, dependency marks,
literal admission, and structural fingerprints. -/
structure RepCaches (s : parse.Input) (g : RepGhost) : Prop where
  cached : Layered.Check.CachedContextOK s
  packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2
  baseHolder : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s g.rows st
  poolPhys : ∀ st ∈ s.stores.val, StorePhysOK st s.t.scope s.env.names
  entry : EntryPhys s
  literals : LiteralAdmission s
  stringPackageSafe : StringPackageOK s
  natLitVisible : NatLiteralVisibleOK s
  declsClosed : DeclsClosed s.t s.env
  fingerprints : FingerprintsValidFor s s.fingerprints
  constant : s.recording_deps = false ∧ s.env.written = none

/-- Transport `DeclsClosed` across identical term cells, agreeing declaration lookups, and
preserved spellings. -/
theorem declsClosed_of_agree {t t' : term.Terms} {e e' : env.Environment}
    (h : DeclsClosed t e) (hcells : termCell t'.scope = termCell t.scope)
    (hdecls : ∀ n, lookupDeclInMap e'.decls n = lookupDeclInMap e.decls n)
    (hspell : ∀ nm, Spelled e nm → Spelled e' nm)
    (hshape : PartialShape e') : DeclsClosed t' e' where
  partialShape := hshape
  consts := fun m d hd root hr n hc' => by
    obtain ⟨d', hd'⟩ := h.consts m d ((hdecls m).symm.trans hd) root hr n (by rwa [hcells] at hc')
    exact ⟨d', (hdecls n).trans hd'⟩
  blockMeta := fun m d hd n hn => by
    obtain ⟨d', hd'⟩ := h.blockMeta m d ((hdecls m).symm.trans hd) n hn
    exact ⟨d', (hdecls n).trans hd'⟩
  nat := fun m d hd root hr e₀ k hb hc' nm hnm =>
    hspell nm (h.nat m d ((hdecls m).symm.trans hd) root hr e₀ k
      (by rwa [hcells] at hb) (by rwa [hcells] at hc') nm hnm)
  str := fun m d hd root hr e₀ x hb hc' nm hnm =>
    hspell nm (h.str m d ((hdecls m).symm.trans hd) root hr e₀ x
      (by rwa [hcells] at hb) (by rwa [hcells] at hc') nm hnm)

/-! ### Part 4: pending jobs -/

/-- Non-journal invariants of a queued `parse.Job` (`Session/Reach.lean` `JobOf` stripped of journal fields). -/
structure JobOK (s : parse.Input) (rows : U32 → Option env.Decl) (job : parse.Job) : Prop where
  row : rows job.decl.«name» = some job.decl
  safe : job.decl.unsafe_ = false ∧ job.decl.«partial» = false
  params : job.decl.params.val.Nodup
  dead : job.context.live = false ∧ job.context.generation.val ≤ s.generations.val
  known : KnownResolutions s.env job.context job.context.known
  env : EnvOK s.t s.env job.context rows
  closed : TermClosed s.t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed s.t e

/-- Part 4: queued jobs (no batch is in flight between calls). -/
structure RepJobs (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  jobs : ∀ job ∈ s.jobs.val, JobOK s g.rows job
  gens : ∀ job ∈ s.jobs.val, ∀ other ∈ s.jobs.val,
    job.context.generation = other.context.generation → job.context = other.context
  gensCached : ∀ job ∈ s.jobs.val, job.context.generation = s.context.generation → job.context = s.context
  model : RepJobsModel s k g

/-- An empty queue has no job contexts to compare. -/
theorem RepJobs.of_empty {s : parse.Input} {k : Model.K} {g : RepGhost}
    (empty : s.jobs.val = []) (model : RepJobsModel s k g) : RepJobs s k g := by
  refine ⟨?_, ?_, ?_, model⟩ <;> simp [empty]

/-! ### Part 5: failed input caches -/

/-- Failed-input caches. -/
structure RepCachesFailed (s : parse.Input) : Prop where
  baseHolder : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  constant : s.recording_deps = false ∧ s.env.written = none

/-! ### Assembled `Rep` and `RepFailed` -/

/-- Full simulation relation for an unpoisoned input. -/
def Rep (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = false ∧ k.failed = false ∧
  RepPhys s g.rows ∧
  RepRows s k g ∧
  RepMarks s k g ctr ∧
  RepCaches s g ∧
  RepJobs s k g

/-- Forward half of `RepRows` carried by `RepFailed` (co-signed Flag 2a-4): every accepted row in
`allRows k.entries` (lifted to `k.effectiveRows` under M6 module views) remains physically present
in `g.rows` and denotes it, while tolerating leftover debris rows from a failed run. -/
def RepRowsForward (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop :=
  ∀ r ∈ Model.allRows k.entries, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r

/-- Simulation relation for a failed (poisoned) input, strong enough for `rollback`, builders,
and inspections (`get_decl`). -/
def RepFailed (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = true ∧ k.failed = true ∧
  RepPhysFailed s g.rows ∧
  RepRowsForward s k g ∧
  RepMarks s k g ctr ∧
  RepCachesFailed s

end Layered.Stateful
