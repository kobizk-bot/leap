import Model.ProofParts
import Layered.Stateful.Query
import Layered.Check.WorkerCalls
import Layered.Check.CheckBlockBasics
import Layered.Check.RecordedStore
import Layered.Stateful.Marks
import Layered.Check.BuiltinsValidateFrame
import Layered.Check.InstallFrame
import Layered.Check.RawReaders
import Layered.Check.ModuleScope
import Layered.Check.QuotientDecls
import Layered.Check.DepForLiterals
import Layered.Session.Flush
import Layered.Session.TermsGrow
import Layered.Session.Transactions

/-!
# Input-field preservation (`RepStep`), declaration-pass frames, and `Input::new` fresh invariants

Provides three shared building blocks for `Marks`, `Declare`, `Inductive`, and `Module`:
1. `RepFieldsEq` / `RepStep`: exact preservation of every `parse.Input` field read by `Rep` and
   `IndFailCore` (everything except `count`, `checkers`, `import_hints`, `stream_memo`,
   `large_checking_release`, `dep_todo`, and the six universe-scope memo fields), plus
   `LiteralAdmission` monotonicity for `string_package`. The transport theorems
   `Rep.of_repStep` and `RepPhysFailed.of_repFields` carry the representation across these steps.
2. Per-pass frames for `string_literal_support`, `check_uninterpreted_expr`,
   `check_universe_scope`, `check_dependencies`, and `parse.validate_signature`;
3. `Input::new` / `Input::new_root` fresh physical facts (`Unleased`, `compact_name_intern = none`,
   `written = none`, `hints.packed = none`, `base_len = 0#usize`, `root`, `root_view`), closing
   the missing base invariants for `Marks.rep_init` and `Module.new_root_sim`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

open scoped Model.ProofParts

/-! ### 1. `RepFieldsEq` and `RepStep` -/

/-- Exact equality of every `parse.Input` field read by `Rep` / `RepFailed` (outside
`string_package`, which is tracked via `LiteralAdmission` in `RepStep`). Leaves the seven
universe-scope/stream memo caches (`level_param_ids`, `level_masks`, `param_mask_table`,
`param_mask_ids`, `expr_param_ok`, `param_todo`, `stream_memo`) as well as `count`, `checkers`,
`import_hints`, `large_checking_release`, `dep_todo`, and `root_view` unconstrained. -/
structure RepFieldsEq (s s' : parse.Input) : Prop where
  t : s'.t = s.t
  env : s'.env = s.env
  names : s'.names = s.names
  levels : s'.levels = s.levels
  exprs : s'.exprs = s.exprs
  threads : s'.threads = s.threads
  jobs : s'.jobs = s.jobs
  recording_deps : s'.recording_deps = s.recording_deps
  stores : s'.stores = s.stores
  package_verdicts : s'.package_verdicts = s.package_verdicts
  base_verdicts : s'.base_verdicts = s.base_verdicts
  context : s'.context = s.context
  generations : s'.generations = s.generations
  dependencies : s'.dependencies = s.dependencies
  transaction : s'.transaction = s.transaction
  dependency_undo : s'.dependency_undo = s.dependency_undo
  transaction_failed : s'.transaction_failed = s.transaction_failed
  clique : s'.clique = s.clique
  views : s'.views = s.views
  fingerprints : s'.fingerprints = s.fingerprints
  root : s'.root = s.root

theorem RepFieldsEq.refl (s : parse.Input) : RepFieldsEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

theorem RepFieldsEq.trans {a b c : parse.Input} (h₁ : RepFieldsEq a b) (h₂ : RepFieldsEq b c) :
    RepFieldsEq a c :=
  ⟨h₂.t.trans h₁.t, h₂.env.trans h₁.env, h₂.names.trans h₁.names, h₂.levels.trans h₁.levels,
    h₂.exprs.trans h₁.exprs, h₂.threads.trans h₁.threads, h₂.jobs.trans h₁.jobs,
    h₂.recording_deps.trans h₁.recording_deps, h₂.stores.trans h₁.stores,
    h₂.package_verdicts.trans h₁.package_verdicts, h₂.base_verdicts.trans h₁.base_verdicts,
    h₂.context.trans h₁.context, h₂.generations.trans h₁.generations,
    h₂.dependencies.trans h₁.dependencies, h₂.transaction.trans h₁.transaction,
    h₂.dependency_undo.trans h₁.dependency_undo, h₂.transaction_failed.trans h₁.transaction_failed,
    h₂.clique.trans h₁.clique, h₂.views.trans h₁.views, h₂.fingerprints.trans h₁.fingerprints,
    h₂.root.trans h₁.root⟩

theorem RepFieldsEq.of_restoreUniverseScopeCaches {s s' : parse.Input}
    (h : restoreUniverseScopeCaches s s' = s) : RepFieldsEq s s' :=
  ⟨by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl⟩

theorem RepFieldsEq.of_count {s : parse.Input} (c : Usize) :
    RepFieldsEq s { s with count := c } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- Full `Rep`-preserving step between two `parse.Input` states: all 21 `RepFieldsEq` fields are
unchanged and `LiteralAdmission` transfers (handling `string_package` turning `true` after
`string_literal_support` certifies the canonical `String` package). -/
structure RepStep (s s' : parse.Input) : Prop where
  fields : RepFieldsEq s s'
  lit : s.recording_deps = false → LiteralAdmission s → LiteralAdmission s'
  strPkg : s'.string_package = true → s.string_package = true ∨ StringPackageAdmitted s
  strPkgMono : s.string_package = true → s'.string_package = true

theorem RepStep.refl (s : parse.Input) : RepStep s s :=
  ⟨RepFieldsEq.refl s, fun _ h => h, fun h => Or.inl h, fun h => h⟩

theorem StringPackageAdmitted.congr {x y : parse.Input}
    (he : y.env = x.env) (hv : y.views = x.views)
    (h : StringPackageAdmitted x) : StringPackageAdmitted y := by
  intro nm hnm
  obtain ⟨text, n, d, hsp, hcell, hspell, hdecl, hu, hp, hden⟩ := h nm hnm
  refine ⟨text, n, d, hsp, he ▸ hcell, ?_, he ▸ hdecl, hu, hp,
    by unfold DenotesName at hden ⊢; rwa [he]⟩
  unfold parse.views.Input.spelling at hspell ⊢
  have hvc : parse.views.Input.visible_constant y = parse.views.Input.visible_constant x := by
    funext k; unfold parse.views.Input.visible_constant; rw [hv]
  simpa only [he, hv, hvc] using hspell

theorem StringPackageAdmitted.of_repFields {s s' : parse.Input}
    (hf : RepFieldsEq s s') (h : StringPackageAdmitted s) : StringPackageAdmitted s' :=
  StringPackageAdmitted.congr hf.env hf.views h

theorem RepStep.trans {a b c : parse.Input} (h₁ : RepStep a b) (h₂ : RepStep b c) :
    RepStep a c :=
  ⟨h₁.fields.trans h₂.fields,
    fun hr h => h₂.lit (h₁.fields.recording_deps.trans hr) (h₁.lit hr h),
    fun hc => match h₂.strPkg hc with
      | Or.inl hb => h₁.strPkg hb
      | Or.inr hadm => Or.inr (StringPackageAdmitted.congr h₁.fields.env.symm h₁.fields.views.symm hadm),
    fun ha => h₂.strPkgMono (h₁.strPkgMono ha)⟩

theorem RepStep.of_fields_string {s s' : parse.Input} (hf : RepFieldsEq s s')
    (hsp : s'.string_package = s.string_package) : RepStep s s' := by
  refine ⟨hf, fun hr h => ?_, fun h => Or.inl (hsp.symm.trans h), fun h => hsp.trans h⟩
  have hrec' : s'.recording_deps = false := hf.recording_deps.trans hr
  refine ⟨fun hs => ?_, fun root nm hdep hlit => ?_⟩
  · rw [hf.env]; exact h.cached (hsp.symm.trans hs)
  · rw [hf.env]
    apply h.memo root nm
    · simpa only [DepMarked, hr, hrec', Bool.false_eq_true, ↓reduceIte, hf.dependencies] using hdep
    · simpa only [hf.t] using hlit

theorem RepStep.of_restoreUniverseScopeCaches {s s' : parse.Input}
    (h : restoreUniverseScopeCaches s s' = s) : RepStep s s' :=
  RepStep.of_fields_string (RepFieldsEq.of_restoreUniverseScopeCaches h) (by rw [← h]; rfl)

theorem RepStep.of_count {s : parse.Input} (c : Usize) :
    RepStep s { s with count := c } :=
  RepStep.of_fields_string (RepFieldsEq.of_count c) rfl

/-! ### Transport of every `Rep` and `RepFailed` component along `RepFieldsEq` / `RepStep` -/

theorem RepPhysFailed.of_repFields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) (hf : RepFieldsEq s s') : RepPhysFailed s' rows := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.quotValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.env]; exact h.envRows
  · rw [hf.env]; exact h.keys
  · rw [hf.t]; exact h.terms
  · rw [hf.t, hf.env]; exact h.termNames
  · rw [hf.env]; exact h.envNames
  · rw [hf.t]; exact h.envHandles
  · have hu := h.unpacked
    unfold InputUnpacked at hu ⊢
    rw [hf.t, hf.env]; exact hu
  · rw [hf.t]; exact h.freshBase
  · rw [hf.env]; exact h.compactNone
  · have hu := h.unleased
    unfold Unleased at hu ⊢
    rw [hf.t, hf.env]; exact hu
  · rw [hf.dependencies]; exact h.depsTail
  · rw [hf.t]; exact h.hintBasesUnpacked


/-- Updating only the terms preserves the failed-input representation when their arenas and backing are kept. -/
theorem RepPhysFailed.of_terms_backing {s : parse.Input} {t : term.Terms} {rows : U32 → Option env.Decl}
    (phys : RepPhysFailed s rows) (terms : TermsPhysOK t) (names : TermNamesIn t s.env.names)
    (termsPrefix : TermsPrefix s.t t) (kept : TermsBackingKept s.t t) :
    RepPhysFailed { s with t } rows := by
  have envKept : EnvBackingKept s.env ({ s with t } : parse.Input).env := by simp [EnvBackingKept]
  have fresh : t.scope.hints.packed = none ∧ t.scope.base_len = 0#usize := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hints, len, _, _, _, _, _⟩ := kept
    exact ⟨hints.trans phys.freshBase.1, len.trans phys.freshBase.2⟩
  exact ⟨phys.envRows, phys.keys, terms, names, phys.envNames,
    envHandlesIn_mono_terms phys.terms.store.terms.store terms.store.terms.store
      phys.terms.levels.mem terms.levels.mem phys.envHandles termsPrefix,
    phys.quotValid, InputUnpacked.of_backing phys.unpacked envKept kept, fresh, phys.compactNone,
    Unleased.of_backing phys.unleased envKept kept, phys.depsTail, kept.hintBasesUnpacked phys.hintBasesUnpacked⟩

theorem RepPhys.of_repFields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhys s rows) (hf : RepFieldsEq s s') : RepPhys s' rows :=
  ⟨h.core.of_repFields hf, by rw [hf.env]; exact h.partialShape, by rw [hf.t, hf.env]; exact h.live⟩

theorem ArenasExtend.of_repFields {s s' : parse.Input} (hf : RepFieldsEq s s') :
    ArenasExtend s s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.t]; exact Layered.Check.TermsPrefix.refl _
  · rw [hf.env]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rw [hf.t]; exact TermArenasExtend.refl _
  · rw [hf.t]; exact fun _ _ h => h
  · rw [hf.env]; exact fun _ _ h => h
  · rw [hf.env]; exact fun _ _ h => h

theorem RepRows.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (h : RepRows s k g) (hf : RepFieldsEq s s') : RepRows s' k g :=
  h.of_arenasExtend (ArenasExtend.of_repFields hf) (by rw [hf.env]; exact h.envRows)

theorem RepRowsForward.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (h : RepRowsForward s k g) (hf : RepFieldsEq s s') : RepRowsForward s' k g := by
  intro r hr
  obtain ⟨hd, raw, hrow, hden⟩ := h r hr
  exact ⟨hd, raw, hrow, DenotesRow.mono (ArenasExtend.of_repFields hf) hden⟩

theorem RepMarks.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : RepMarks s k g ctr) (hf : RepFieldsEq s s') : RepMarks s' k g ctr := by
  refine ⟨h.mark, h.views.congr hf.views hf.root, ?_, ?_, h.parents, h.owners, ?_, ?_, ?_, ?_, ?_,
    h.depUndoDesc, h.outermostUndo, ?_, h.model⟩
  · rw [hf.names, hf.levels, hf.exprs]; exact h.readers
  · rw [hf.transaction]; exact h.transaction
  · rw [hf.env]; exact h.journaled
  · rw [hf.t]; exact h.chain
  · rw [hf.env]; exact h.nameChain
  · intro m hm
    have hd := h.depUndo m hm
    unfold DepUndoAt at hd ⊢
    rw [hf.dependency_undo, hf.dependencies]; exact hd
  · intro hm; rw [hf.dependency_undo]; exact h.outermost hm
  · intro m hm
    rw [hf.base_verdicts, hf.root, hf.threads]; exact h.constant m hm

private theorem spelling_eq_of_repFields {s s' : parse.Input} (hf : RepFieldsEq s s')
    (text : Str) :
    parse.views.Input.spelling s' text = parse.views.Input.spelling s text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  rw [hf.env, hf.views]

private theorem poolEligible_iff_of_repFields {s s' : parse.Input} (hf : RepFieldsEq s s')
    {reader : env.Environment} {ctx : synthetic.Context} :
    PoolEligible s' reader ctx ↔ PoolEligible s reader ctx := by
  constructor
  · intro hp
    cases hp with
    | captured => rw [hf.env, hf.context]; exact .captured
    | queued hj => rw [hf.env]; exact .queued (hf.jobs ▸ hj)
  · intro hp
    cases hp with
    | captured => rw [← hf.env, ← hf.context]; exact .captured
    | queued hj => rw [← hf.env]; exact .queued (hf.jobs.symm ▸ hj)

private theorem storePoolEntryOK_of_repFields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {st : nbe.Store} (hf : RepFieldsEq s s') (h : StorePoolEntryOK s rows st) :
    StorePoolEntryOK s' rows st := by
  rcases h with ⟨hgen, hold, hinv⟩ | ⟨tag, hgen, hlive, hle, hold, hdom, hall⟩
  · exact .inl ⟨hgen, by rw [hf.t, hf.env]; exact hold, hinv⟩
  · refine .inr ⟨tag, hgen, hlive, by rw [hf.generations]; exact hle,
      by rw [hf.t, hf.env]; exact hold, by rw [hf.env]; exact hdom, ?_⟩
    intro reader ctx helig htag
    obtain ⟨rfl, jobRows, G, hreq, hkn, henv, hsi, hloc⟩ :=
      hall reader ctx ((poolEligible_iff_of_repFields hf).mp helig) htag
    exact ⟨rfl, jobRows, G, fun hr => hreq (hr.trans hf.env), hkn,
      by rw [hf.t]; exact henv, by rw [hf.t]; exact hsi, hloc⟩

theorem RepCachesFailed.of_repFields {s s' : parse.Input}
    (h : RepCachesFailed s) (hf : RepFieldsEq s s') : RepCachesFailed s' :=
  ⟨by rw [hf.t, hf.env, hf.base_verdicts]; exact h.baseHolder,
    by rw [hf.recording_deps, hf.env]; exact h.constant⟩

theorem RepCaches.of_repStep {s s' : parse.Input} {g : RepGhost}
    (h : RepCaches s g) (hs : RepStep s s') : RepCaches s' g := by
  have hf := hs.fields
  have hr : s.recording_deps = false := h.constant.1
  have hr' : s'.recording_deps = false := hf.recording_deps.trans hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs.lit hr h.literals, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.cached
    refine ⟨by rw [hf.env, hf.context]; exact h1, by rw [hf.context]; exact h2,
      by rw [hf.context, hf.generations]; exact h3, ?_⟩
    intro text htext o hsp
    rw [spelling_eq_of_repFields hf] at hsp
    rw [hf.env, hf.context]
    exact h4 text htext o hsp
  · rw [hf.t, hf.env, hf.package_verdicts]; exact h.packageHolder
  · rw [hf.t, hf.env, hf.base_verdicts]; exact h.baseHolder
  · intro st hst
    rw [hf.stores] at hst
    exact storePoolEntryOK_of_repFields hf (h.pool st hst)
  · intro st hst
    rw [hf.stores] at hst
    rw [hf.t, hf.env]
    exact h.poolPhys st hst
  · obtain ⟨⟨⟨hn, hl, he⟩, -, hdep⟩, hcl⟩ := h.entry
    refine ⟨⟨⟨?_, ?_, ?_⟩, hr', ?_⟩, by rw [hf.clique]; exact hcl⟩
    · rw [hf.env, hf.names]; exact hn
    · rw [hf.t, hf.levels]; exact hl
    · rw [hf.t, hf.exprs]; exact he
    · unfold DepClosed at hdep ⊢
      simp only [hr, hr', Bool.false_eq_true, ↓reduceIte] at hdep ⊢
      rw [hf.t, hf.dependencies]
      have hdecl : ∀ nm, Declared s' nm ↔ Declared s nm := by
        intro nm
        unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
        rw [hf.env, hf.views]
      refine ⟨fun u x hm hcell => ?_, hdep.present, hdep.tail⟩
      rcases hdep.closed u x hm hcell with hmem | ⟨hcs, hch⟩
      · exact .inl hmem
      · exact .inr ⟨fun n hn => (hdecl n).mpr (hcs n hn), hch⟩
  · refine ⟨fun enabled => ?_, fun e x hm hc' => ?_⟩
    · rcases hs.strPkg enabled with h0 | hadm
      · exact StringPackageAdmitted.of_repFields hf (h.stringPackageSafe.1 h0)
      · exact StringPackageAdmitted.of_repFields hf hadm
    · apply hs.strPkgMono
      apply h.stringPackageSafe.2 e x _ (hf.t ▸ hc')
      unfold DepMarked at hm ⊢
      simpa only [hr, hr', Bool.false_eq_true, ↓reduceIte, hf.dependencies] using hm
  · refine h.natLitVisible.of_transport (hf.env ▸ ArenaExtends.refl _)
      (fun e hm => by
        unfold DepMarked at hm ⊢
        simpa only [hr, hr', Bool.false_eq_true, ↓reduceIte, hf.dependencies] using hm)
      (fun _ _ _ hc => hf.t ▸ hc)
      (fun n d hd => ⟨d, hf.env.symm ▸ hd⟩)
      (fun n _ _ hv => hf.views.symm ▸ hv)
  · rw [hf.t, hf.env]; exact h.declsClosed
  · have hagree : FingerprintsAgree s s' :=
      ⟨fun _ _ h => hf.t ▸ h, fun _ _ h => hf.t ▸ h, fun _ _ h => hf.env ▸ h,
       fun n d h => by
         unfold parse.views.Input.declaration_identity at h ⊢
         rw [hf.views, hf.env]; exact h⟩
    rw [hf.fingerprints]
    exact h.fingerprints.mono hagree
  · rw [hf.recording_deps, hf.env]; exact h.constant

theorem RepJobs.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (h : RepJobs s k g) (hf : RepFieldsEq s s') : RepJobs s' k g := by
  refine ⟨fun job hj => ?_, ?_, ?_, ?_⟩
  · rw [hf.jobs] at hj
    have hjo := h.jobs job hj
    exact ⟨hjo.row, hjo.safe, hjo.params,
      ⟨hjo.dead.1, by rw [hf.generations]; exact hjo.dead.2⟩,
      by rw [hf.env]; exact hjo.known,
      by rw [hf.t, hf.env]; exact hjo.env,
      ⟨by rw [hf.t]; exact hjo.closed.1, fun e he => by rw [hf.t]; exact hjo.closed.2 e he⟩⟩
  · rw [hf.jobs]; exact h.gens
  · rw [hf.jobs, hf.context]; exact h.gensCached
  · obtain ⟨hlen, hmap⟩ := h.model
    have hext := ArenasExtend.of_repFields hf
    refine ⟨by rw [hf.jobs]; exact hlen, fun i hi => ?_⟩
    have hi' : i < s.jobs.val.length := by rw [← hf.jobs]; exact hi
    obtain ⟨e, he, hchk, ⟨r, her, hgr, hdr⟩, hbm, hment, hres, hsp, hnatC, hboolC, hnatL, hstrL⟩ := hmap i hi'
    refine ⟨e, he, hchk, ⟨r, her, ?_, ?_⟩, ?_, hment, ?_, ?_, hnatC, hboolC, hnatL, hstrL⟩
    · simpa only [hf.jobs] using hgr
    · simpa only [hf.jobs] using DenotesRow.mono hext hdr
    · have hbm' : JobBodyMatches s' (s.jobs.val[i]'hi') e.decl := by
        cases hdec : e.decl with
        | «axiom» sig u =>
          rw [hdec] at hbm
          cases u <;> simp only [JobBodyMatches] at hbm ⊢ ; exact hbm
        | definition sig v h sf =>
          rw [hdec] at hbm
          cases sf <;> simp only [JobBodyMatches] at hbm ⊢
          obtain ⟨vh, h1, h2, h3⟩ := hbm
          exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
        | «theorem» sig v =>
          rw [hdec] at hbm
          obtain ⟨vh, h1, h2, h3⟩ := hbm
          exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
        | «opaque» sig v u =>
          rw [hdec] at hbm
          cases u <;> simp only [JobBodyMatches] at hbm ⊢
          obtain ⟨vh, h1, h2, h3⟩ := hbm
          exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
        | «inductive» _ _ => rw [hdec] at hbm; exact hbm
        | quotient _ _ => rw [hdec] at hbm; exact hbm
        | mutualDefs _ _ => rw [hdec] at hbm; exact hbm
      simpa only [hf.jobs] using hbm'
    · intro text htext h0 hr0
      simp only [hf.env, hf.jobs] at hr0 ⊢
      obtain ⟨nm, hdn, hcell, hmem⟩ := hres text htext h0 hr0
      exact ⟨nm, DenotesName.mono hext hdn, hcell, hmem⟩
    · intro nm hfix
      have hsp' := hsp nm hfix
      simp only [hf.env, hf.jobs] at hsp' ⊢
      refine hsp'.trans ⟨?_, ?_⟩
      · rintro ⟨text, h0, ht, hr, hdn⟩
        exact ⟨text, h0, ht, hr, DenotesName.mono hext hdn⟩
      · rintro ⟨text, h0, ht, hr, hdn⟩
        exact ⟨text, h0, ht, hr, by unfold DenotesName at hdn ⊢; rwa [hf.env] at hdn⟩

theorem Rep.of_repStep {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : Rep s k g ctr) (hs : RepStep s s') : Rep s' k g ctr := by
  obtain ⟨htf, hkf, hphys, hrows, hmarks, hcaches, hjobs⟩ := h
  exact ⟨hs.fields.transaction_failed.trans htf, hkf, hphys.of_repFields hs.fields,
    RepRows.of_repFields hrows hs.fields, hmarks.of_repFields hs.fields, hcaches.of_repStep hs,
    hjobs.of_repFields hs.fields⟩

/-! ### 2. Per-pass frames for `Declare` -/

/-- `string_literal_support` preserves all 21 `RepFieldsEq` fields and transfers `LiteralAdmission`
(certifying `Spelled` and `StringPackageAdmitted` when flipping `string_package` to `true`). -/
theorem string_literal_support_repStep {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK s.env)
    (hcall : parse.Input.string_literal_support s = .ok (r, s')) :
    RepStep s s' := by
  have hcall' := hcall
  unfold parse.Input.string_literal_support at hcall
  unwind hcall
  all_goals
    cases Result.ok_injective hcall
    first
    | exact RepStep.refl s
    | (refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl⟩, fun hr hlit => ?_,
          fun _ => Or.inr (string_literal_support_admitted hnt (by cases hs : s.string_package <;> simp_all) hcall'),
          fun _ => rfl⟩
       refine ⟨fun _ => string_support_spelled (input := s) hnt hlit.cached hcall', fun root nm hdep hlt => ?_⟩
       exact hlit.memo root nm
         (by simpa only [DepMarked, hr, Bool.false_eq_true, ↓reduceIte] using hdep) hlt)

private theorem string_literal_support_ok_flag {a c : parse.Input}
    (h : parse.Input.string_literal_support a = Result.ok (.Ok (), c)) : c.string_package = true := by
  unfold parse.Input.string_literal_support at h
  split at h
  · rename_i hsp; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hsp
  · simp only [lift, bind_ok] at h
    obtain ⟨r, _, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok u =>
      cases u
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rfl

/-- `check_dependencies` preserves `StringPackageOK` and `NatLiteralVisibleOK` (when `a.recording_deps = false`),
and certifies both string admission and `Nat` literal visibility for any literal below `root`. -/
theorem check_dependencies_stringPackageOK {a b : parse.Input} {root : U32}
    (plain : a.recording_deps = false) (tables : NameTablesOK a.env) (wf : TermStoreWF a.t.scope)
    (cells : TermCellsDecode a.t.scope) (closed : DepClosed a) (hsp : StringPackageOK a)
    (hnat : NatLiteralVisibleOK a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    StringPackageOK b ∧
    (∀ e x, NodeBelow (termCell a.t.scope) root e → termCell a.t.scope e.val = some (.Str x) →
      StringPackageAdmitted b) ∧
    NatLiteralVisibleOK b ∧
    (∀ e n, NodeBelow (termCell a.t.scope) root e → termCell a.t.scope e.val = some (.Nat n) →
      ∀ nm ∈ Model.natLitNames,
        ∃ h d, DenotesName b h nm ∧ lookupDeclInMap b.env.decls h = Result.ok (some d) ∧
          b.views.visible h = Result.ok true) := by
  obtain ⟨terms, envEq, viewsEq, recorded, closed', _⟩ := dep_ok wf cells closed call
  have endPlain : b.recording_deps = false := recorded.trans plain
  have spCongr : ∀ {x y : parse.Input}, y.env = x.env → y.views = x.views →
      StringPackageAdmitted x → StringPackageAdmitted y := by
    intro x y he hv hx nm hnm
    obtain ⟨text, n, d, hst, hcell, hspell, hdecl, hu, hp, hden⟩ := hx nm hnm
    refine ⟨text, n, d, hst, he ▸ hcell, ?_, he ▸ hdecl, hu, hp, by unfold DenotesName at hden ⊢; rwa [he]⟩
    unfold parse.views.Input.spelling at hspell ⊢
    have hvc : parse.views.Input.visible_constant y = parse.views.Input.visible_constant x := by
      funext m; unfold parse.views.Input.visible_constant; rw [hv]
    simpa only [he, hv, hvc] using hspell
  have natVisCongr : ∀ {x y : parse.Input}, y.env = x.env → y.views = x.views →
      (∀ nm ∈ Model.natLitNames, ∃ h d, DenotesName x h nm ∧ lookupDeclInMap x.env.decls h = Result.ok (some d) ∧
        x.views.visible h = Result.ok true) →
      (∀ nm ∈ Model.natLitNames, ∃ h d, DenotesName y h nm ∧ lookupDeclInMap y.env.decls h = Result.ok (some d) ∧
        y.views.visible h = Result.ok true) := by
    intro x y he hv hx nm hnm
    obtain ⟨h, d, hdn, hdecl, hvis⟩ := hx nm hnm
    exact ⟨h, d, by unfold DenotesName at hdn ⊢; rwa [he], he ▸ hdecl, hv ▸ hvis⟩
  have natGuardVis : ∀ {x : parse.Input}, NameTablesOK x.env →
      parse.Input.literal_dependencies x (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ()) →
      ∀ nm ∈ Model.natLitNames,
        ∃ h d, DenotesName x h nm ∧ lookupDeclInMap x.env.decls h = Result.ok (some d) ∧
          x.views.visible h = Result.ok true := by
    intro x hnt hld nm hnm
    have hnm' : nm ∈ Layered.Check.natLitNames := by
      simp only [Model.natLitNames, Layered.Check.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm ⊢
      exact hnm
    obtain ⟨h, d, hng, hdn, hdecl⟩ := nat_dependencies_spelled hnt hld nm hnm'
    have hmemText : toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.NAT_LITERAL_NAMES).val := by
      have eq : (Array.to_slice term.NAT_LITERAL_NAMES).val =
          Layered.Check.natLitNames.map (fun n => toStr (n.toStringWithSep "." false)) := by
        unfold term.NAT_LITERAL_NAMES
        rfl
      exact eq ▸ List.mem_map_of_mem hnm'
    obtain ⟨h', hsp⟩ := literal_dependencies_spellings hld _ hmemText
    obtain ⟨hng', hvis'⟩ := spelling_some_parts hsp
    have hhEq : h' = h := Option.some.inj (Result.ok_injective (hng'.symm.trans hng))
    rw [hhEq] at hvis'
    exact ⟨h, d, hdn, hdecl, hvis'⟩
  suffices hpost : StringPackageOK b ∧ NatLiteralVisibleOK b ∧ MarkedB b.dependencies root by
    have step : ∀ {u v : U32}, NodeBelow (termCell b.t.scope) u v →
        MarkedB b.dependencies u → MarkedB b.dependencies v := by
      have hcl := closed'
      simp only [DepClosed, endPlain, Bool.false_eq_true, ↓reduceIte] at hcl
      intro u v hnb'
      induction hnb' with
      | root => exact id
      | child _ hcu hmem ih =>
        intro hmu
        rcases hcl.closed _ _ (ih hmu) hcu with hnil | ⟨_, hch⟩
        · cases hnil
        · exact hch _ hmem
    refine ⟨hpost.1, fun e x hnb hcell => ?_, hpost.2.1, fun e n hnb hcell nm hnm => ?_⟩
    · have hme := step (terms.symm ▸ hnb) hpost.2.2
      exact hpost.1.1 (hpost.1.2 e x (by simpa [DepMarked, endPlain] using hme) (terms.symm ▸ hcell))
    · have hme := step (terms.symm ▸ hnb) hpost.2.2
      exact hpost.2.1 e n (by simpa [DepMarked, endPlain] using hme) (terms.symm ▸ hcell) nm hnm
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  obtain ⟨ht, he, hv, hr, prev, markedAt, _⟩ := mark_dependency_ok mark
  have flag : marked.string_package = a.string_package := by
    unfold parse.Input.mark_dependency at mark
    simp only [lift, bind_ok] at mark
    obtain ⟨⟨b1, _⟩, _, mark⟩ := bind_eq_ok mark
    cases b1 with
    | true =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mark)
      rfl
    | false =>
      split at mark
      · obtain ⟨_, _, mark⟩ := bind_eq_ok mark
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mark)
        rfl
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mark)
        rfl
  have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB a.dependencies u := by
    rw [markedAt]
    simp only [MarkedB, memo_cover_flag cover]
  have atRoot : MarkedB marked.dependencies root := (markEq root).2 (.inl rfl)
  have hrecM : marked.recording_deps = false := hr
  cases old with
  | true =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have rootOld : MarkedB a.dependencies root := by
      change memoFlag deps root.val = true at prev
      rwa [memo_cover_flag cover] at prev
    have hmaOf : ∀ u, DepMarked marked u → DepMarked a u := fun u hm => by
      simp only [DepMarked, hrecM, plain, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      exact ((markEq u).1 hm).elim (fun eq => eq ▸ rootOld) id
    refine ⟨⟨fun hs => spCongr he hv (hsp.1 (flag ▸ hs)), fun e x hm hc => ?_⟩, ?_, atRoot⟩
    · rw [flag]
      exact hsp.2 e x (hmaOf e hm) (ht ▸ hc)
    · exact hnat.of_transport (he ▸ ArenaExtends.refl _) hmaOf (fun _ _ _ hc => ht ▸ hc)
        (fun _ d hd => ⟨d, he.symm ▸ hd⟩) (fun _ _ _ hv' => hv.symm ▸ hv')
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, clear_, call⟩ := bind_eq_ok call
    obtain ⟨todo, pushed, call⟩ := bind_eq_ok call
    have empty : cleared.val = [] := by unfold alloc.vec.Vec.clear at clear_; cases Result.ok_injective clear_; rfl
    have one : todo.val = [root] := by
      unfold alloc.vec.Vec.push at pushed
      dsimp only at pushed
      split at pushed
      · cases Result.ok_injective pushed; simp [empty]
      · simp at pushed
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    let P (inp : parse.Input) (pending : List U32) : Prop :=
      (NameTablesOK inp.env ∧ inp.recording_deps = false ∧
       (inp.string_package = true → StringPackageAdmitted inp) ∧
       (∀ u x, MarkedB inp.dependencies u → u ∉ pending → termCell inp.t.scope u.val = some (.Str x) →
         inp.string_package = true) ∧
       (∀ u n, MarkedB inp.dependencies u → u ∉ pending → termCell inp.t.scope u.val = some (.Nat n) →
         ∀ nm ∈ Model.natLitNames,
           ∃ h d, DenotesName inp h nm ∧ lookupDeclInMap inp.env.decls h = Result.ok (some d) ∧
             inp.views.visible h = Result.ok true) ∧
       MarkedB inp.dependencies root) →
      StringPackageOK visited ∧ NatLiteralVisibleOK visited ∧ MarkedB visited.dependencies root
    have hind := depB_loop_induct (out := (.Ok (), visited, rest)) P
      (fun inp heq hP => by
        have hveq : inp = visited := heq.symm
        subst hveq
        obtain ⟨_, hrec, h1, h2, h3, hroot⟩ := hP
        exact ⟨⟨h1, fun e x hm hc => by
          simp only [DepMarked, hrec, Bool.false_eq_true, ↓reduceIte] at hm
          exact h2 e x hm List.not_mem_nil hc⟩,
          fun e n hm hc nm hnm => by
            simp only [DepMarked, hrec, Bool.false_eq_true, ↓reduceIte] at hm
            exact h3 e n hm List.not_mem_nil hc nm hnm,
          hroot⟩)
      (fun x y tail next e nd hce hty hey hvy hry _ hwl hms hnext _ _ ih hP => by
        obtain ⟨hntX, hrecX, h1X, h2X, h3X, hrootX⟩ := hP
        have hrootY : MarkedB y.dependencies root := hms.1 root hrootX
        have hstrY : (y.string_package = true → StringPackageAdmitted y) ∧
            (x.string_package = true → y.string_package = true) ∧
            (∀ s0, nd = .Str s0 → y.string_package = true) := by
          cases nd with
          | Str s0 =>
            obtain ⟨c, hsup, hfl⟩ := hwl
            have hcT : c.string_package = true := string_literal_support_ok_flag hsup
            have hyT : y.string_package = true := hfl.trans hcT
            refine ⟨fun _ => ?_, fun _ => hyT, fun _ _ => hyT⟩
            cases hxfl : x.string_package with
            | true => exact spCongr hey hvy (h1X hxfl)
            | false => exact spCongr hey hvy (string_literal_support_admitted hntX hxfl hsup)
          | Nat _ =>
            obtain ⟨hfl, _⟩ := hwl
            exact ⟨fun hy => spCongr hey hvy (h1X (hfl.symm.trans hy)), fun hx => hfl.trans hx, fun _ h => by cases h⟩
          | _ =>
            exact ⟨fun hy => spCongr hey hvy (h1X (hwl.symm.trans hy)), fun hx => hwl.trans hx, fun _ h => by cases h⟩
        have hnatNd : ∀ n0, nd = .Nat n0 →
            ∀ nm ∈ Model.natLitNames,
              ∃ h d, DenotesName y h nm ∧ lookupDeclInMap y.env.decls h = Result.ok (some d) ∧
                y.views.visible h = Result.ok true := by
          intro n0 hnd
          cases nd with
          | Nat _ => exact natVisCongr hey hvy (natGuardVis hntX hwl.2)
          | _ => cases hnd
        apply ih
        refine ⟨hey ▸ hntX, hry.trans hrecX, hstrY.1, fun u s0 hmu hunot hcu => ?_,
          fun u n0 hmu hunot hcu nm hnm => ?_, hrootY⟩
        · by_cases heu : u = e
          · subst heu
            rw [hty] at hcu
            rw [hce] at hcu
            cases Option.some.inj hcu
            exact hstrY.2.2 s0 rfl
          · have hmuX : MarkedB x.dependencies u := by
              rcases hms.2.1 u hmu with hold | hmemNext
              · exact hold
              · exact absurd hmemNext hunot
            have hunotOld : u ∉ tail ++ [e] := by
              intro hmem
              rcases List.mem_append.mp hmem with ht' | hs'
              · exact hunot (hms.2.2.1 u ht')
              · exact heu (List.mem_singleton.mp hs')
            exact hstrY.2.1 (h2X u s0 hmuX hunotOld (hty ▸ hcu))
        · by_cases heu : u = e
          · subst heu
            rw [hty] at hcu
            rw [hce] at hcu
            cases Option.some.inj hcu
            exact hnatNd n0 rfl nm hnm
          · have hmuX : MarkedB x.dependencies u := by
              rcases hms.2.1 u hmu with hold | hmemNext
              · exact hold
              · exact absurd hmemNext hunot
            have hunotOld : u ∉ tail ++ [e] := by
              intro hmem
              rcases List.mem_append.mp hmem with ht' | hs'
              · exact hunot (hms.2.2.1 u ht')
              · exact heu (List.mem_singleton.mp hs')
            exact natVisCongr hey hvy (h3X u n0 hmuX hunotOld (hty ▸ hcu)) nm hnm)
      todo { marked with dep_todo := v } walk rfl (ht ▸ wf) (ht ▸ cells)
    apply hind
    refine ⟨he ▸ tables, hrecM, fun hs => spCongr he hv (hsp.1 (flag ▸ hs)), fun u x hmu hunot hcu => ?_,
      fun u n hmu hunot hcu nm hnm => ?_, atRoot⟩
    · rw [one, List.mem_singleton] at hunot
      rw [flag]
      have hma : MarkedB a.dependencies u := ((markEq u).1 hmu).resolve_left hunot
      exact hsp.2 u x (by simpa [DepMarked, plain] using hma) (ht ▸ hcu)
    · rw [one, List.mem_singleton] at hunot
      have hma : MarkedB a.dependencies u := ((markEq u).1 hmu).resolve_left hunot
      exact natVisCongr he hv (hnat u n (by simpa [DepMarked, plain] using hma) (ht ▸ hcu)) nm hnm

local macro "close_uninterpreted_branch " inspect:ident hnt:ident : tactic =>
  `(tactic| (
    all_goals
      cases Result.ok_injective $inspect:ident
      first
      | exact True.intro
      | exact RepStep.refl _
      | exact string_literal_support_repStep $hnt:ident ‹_›
      | (clear_steps; simp_all only [ueOut]; exact RepStep.refl _)))

start_proof check_uninterpreted_expr_loop0_repStep (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      NameTablesOK self.env →
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = .ok res →
      RepStep self (litOut res) := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res hnt h
  peel h as ⟨step, _ignored⟩
  obtain ⟨entry, remaining⟩ := step
  cases entry
  case none =>
    cases Result.ok_injective h
    exact RepStep.refl _
  rename_i e
  peel h as ⟨insertion, _ignored⟩
  obtain ⟨fresh, next⟩ := insertion
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  case isFalse => exact ih _ _ _ _ hnt h
  peel h as ⟨store, _ignored⟩
  peel h as ⟨node, _ignored⟩
  obtain ⟨step, inspect, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  suffices frame : (match step with
      | .inl _ => True
      | .inr (.inl payload) => RepStep self payload.1
      | .inr (.inr payload) => RepStep self payload.2) by
    cases step with
    | inl payload =>
      rcases payload with ⟨seen, todo, a, b⟩
      peel h as ⟨todo₁, _ignored⟩
      peel h as ⟨todo₂, _ignored⟩
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
      exact ih todo₂ self seen res hnt h
    | inr selected =>
      cases selected with
      | inl payload =>
        rcases payload with ⟨state, seen, todo⟩
        have hn : NameTablesOK state.env := by rw [frame.fields.env]; exact hnt
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        exact frame.trans (ih todo state seen res hn h)
      | inr payload =>
        simp only [bind_ok] at h
        cases Result.ok_injective h
        exact frame
  clear * - inspect node hnt
  cases node

resume_proof check_uninterpreted_expr_loop0_repStep := by
  cases Result.ok_injective inspect
  exact RepStep.refl _

resume_proof check_uninterpreted_expr_loop0_repStep := by
  cases Result.ok_injective inspect
  exact RepStep.refl _

resume_proof check_uninterpreted_expr_loop0_repStep := by
  unwind inspect
  close_uninterpreted_branch inspect hnt

resume_proof check_uninterpreted_expr_loop0_repStep := by
  dsimp only at inspect
  obtain ⟨names, _, inspect⟩ := bind_eq_ok inspect
  obtain ⟨entry, lookup, inspect⟩ := bind_eq_ok inspect
  clear lookup
  cases entry
  case none =>
    rw [ite_eq_left (show core.option.Option.is_none (none : Option (alloc.sync.Arc Str)) = true from rfl)] at inspect
    peel inspect as ⟨error, _ignored⟩
    cases Result.ok_injective inspect
    exact RepStep.refl _
  case' some text =>
    rw [ite_eq_right (show core.option.Option.is_none (some text) ≠ true from Bool.false_ne_true)] at inspect
    clear * - inspect hnt

resume_proof check_uninterpreted_expr_loop0_repStep := by
  obtain ⟨iterator, _, inspect⟩ := bind_eq_ok inspect
  obtain ⟨⟨found, tail⟩, search, inspect⟩ := bind_eq_ok inspect
  clear search
  cases found
  case some =>
    unwind inspect using [check_uninterpreted_expr_loop0_loop0_eq']
    close_uninterpreted_branch inspect hnt
  clear * - inspect hnt

resume_proof check_uninterpreted_expr_loop0_repStep := by
  obtain ⟨selected, select, inspect⟩ := bind_eq_ok inspect
  suffices unchanged : (match selected with
      | .inl _ => True
      | .inr payload => payload.2 = self.t) by
    cases selected with
    | inl payload =>
      rcases payload with ⟨seen, todo, arity⟩
      dsimp only at inspect
      unwind inspect using [check_uninterpreted_expr_loop0_loop0_eq']
      close_uninterpreted_branch inspect hnt
    | inr payload =>
      rcases payload with ⟨error, terms⟩
      change terms = self.t at unchanged
      subst terms
      simp only [bind_ok] at inspect
      cases Result.ok_injective inspect
      exact RepStep.refl _
  clear * - select

resume_proof check_uninterpreted_expr_loop0_repStep := by
  unwind select
  all_goals
    cases Result.ok_injective select
    first | exact True.intro | rfl

resume_proof check_uninterpreted_expr_loop0_repStep := by
  cases Result.ok_injective inspect
  exact True.intro

resume_proof check_uninterpreted_expr_loop0_repStep := by
  cases Result.ok_injective inspect
  exact True.intro

resume_proof check_uninterpreted_expr_loop0_repStep := by
  cases Result.ok_injective inspect
  exact True.intro

resume_proof check_uninterpreted_expr_loop0_repStep := by
  iterate 3 peel inspect as ⟨todo, _ignored⟩
  cases Result.ok_injective inspect
  exact RepStep.refl _

resume_proof check_uninterpreted_expr_loop0_repStep := by
  unwind inspect
  close_uninterpreted_branch inspect hnt

resume_proof check_uninterpreted_expr_loop0_repStep := by
  peel inspect as ⟨entry, _ignored⟩
  cases entry <;> (cases Result.ok_injective inspect; exact RepStep.refl _)

finish_proof check_uninterpreted_expr_loop0_repStep := by
  peel inspect as ⟨step, literal⟩
  obtain ⟨result, state⟩ := step
  have kept := string_literal_support_repStep hnt literal
  cases result <;> (cases Result.ok_injective inspect; exact kept)

/-- `check_uninterpreted_expr` is a `RepStep` on every verdict (`Ok` and `Err`). -/
theorem check_uninterpreted_expr_repStep {s s' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK s.env)
    (hcall : parse.Input.check_uninterpreted_expr s root params scope rejects_unsafe = .ok (r, s')) :
    RepStep s s' := by
  unfold parse.Input.check_uninterpreted_expr at hcall
  unwind hcall
  all_goals first
    | (cases Result.ok_injective hcall; exact RepStep.refl _)
    | (cases Result.ok_injective hcall
       exact check_uninterpreted_expr_loop0_repStep params scope root rejects_unsafe _ _ _ _ _ hnt ‹_›)

/-- `check_universe_scope` is a `RepStep` on every verdict (`Ok` and `Err`): the fast path only
writes the seven universe-scope memo caches (`params_within_fast_frame`), and the slow diagnostic
path calls `check_uninterpreted_expr` (`check_uninterpreted_expr_repStep`). -/
theorem check_universe_scope_repStep {s s' : parse.Input}
    {root nm : U32} {params : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK s.env)
    (hcall : parse.Input.check_universe_scope s root params nm = .ok (r, s')) :
    RepStep s s' := by
  unfold parse.Input.check_universe_scope at hcall
  unwind hcall
  all_goals first
    | (simp at hcall; done)
    | (cases Result.ok_injective hcall; exact RepStep.refl _)
    | (cases Result.ok_injective hcall
       exact RepStep.of_restoreUniverseScopeCaches (params_within_fast_frame ‹_›))
    | (cases Result.ok_injective hcall
       have h1 := RepStep.of_restoreUniverseScopeCaches (params_within_fast_frame ‹_›)
       have h2 := check_uninterpreted_expr_repStep (by rw [h1.fields.env]; exact hnt) ‹_›
       exact h1.trans h2)

private theorem string_literal_support_fields {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support s = .ok (r, s')) : RepFieldsEq s s' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

private structure DependencyFields (s s' : parse.Input) : Prop where
  fields : ∀ deps undo, RepFieldsEq { s with dependencies := deps, dependency_undo := undo }
    { s' with dependencies := deps, dependency_undo := undo }
  tail : MemoTailClear s.dependencies → MemoTailClear s'.dependencies
  undo : s.transaction = none → s'.dependency_undo = s.dependency_undo

private theorem DependencyFields.of_fields {s s' : parse.Input} (h : RepFieldsEq s s') :
    DependencyFields s s' :=
  ⟨fun _ _ => ⟨h.t, h.env, h.names, h.levels, h.exprs, h.threads, h.jobs, h.recording_deps,
    h.stores, h.package_verdicts, h.base_verdicts, h.context, h.generations, rfl, h.transaction,
    rfl, h.transaction_failed, h.clique, h.views, h.fingerprints, h.root⟩,
    fun ht => h.dependencies.symm ▸ ht, fun _ => h.dependency_undo⟩

private theorem DependencyFields.trans {s m s' : parse.Input}
    (h₁ : DependencyFields s m) (h₂ : DependencyFields m s') : DependencyFields s s' :=
  ⟨fun deps undo => (h₁.fields deps undo).trans (h₂.fields deps undo), h₂.tail ∘ h₁.tail,
    fun ht => (h₂.undo ((h₁.fields _ _).transaction.trans ht)).trans (h₁.undo ht)⟩

private theorem DependencyFields.update (s : parse.Input) (deps : node_memo.NodeMemo Bool)
    (undo : alloc.vec.Vec Usize) (todo : alloc.vec.Vec U32)
    (htail : MemoTailClear s.dependencies → MemoTailClear deps)
    (hundo : s.transaction = none → undo = s.dependency_undo) :
    DependencyFields s { s with dependencies := deps, dependency_undo := undo, dep_todo := todo } :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩, htail, hundo⟩

private theorem dependency_transaction_present {s : parse.Input}
    (flag : core.option.Option.is_some s.transaction = true) (h : s.transaction = none) : False := by
  simp [h, core.option.Option.is_some] at flag

private theorem dependency_mark_tail {α : Type} {e : U32}
    {old transactional : Bool} {undo : alloc.vec.Vec Usize} {todo : alloc.vec.Vec U32}
    {next : alloc.vec.Vec Usize → alloc.vec.Vec U32 → Result α} {out : α}
    (h : (if old then next undo todo else do
      let undo' ← if transactional then
          alloc.vec.Vec.push undo (UScalar.cast .Usize e)
        else Result.ok undo
      let todo' ← alloc.vec.Vec.push todo e
      next undo' todo') = .ok out) :
    ∃ undo' todo', (transactional = false → undo' = undo) ∧ next undo' todo' = .ok out := by
  cases old with
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨undo, todo, fun _ => rfl, h⟩
  | false =>
    cases transactional with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨undo', _, h⟩ := bind_eq_ok h
      obtain ⟨todo', _, h⟩ := bind_eq_ok h
      exact ⟨undo', todo', fun impossible => (Bool.false_ne_true impossible.symm).elim, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      obtain ⟨todo', _, h⟩ := bind_eq_ok h
      exact ⟨undo, todo', fun _ => rfl, h⟩

local macro "close_dep_shape " run:ident start:ident : tactic =>
  `(tactic| (
    all_goals
      cases Result.ok_injective $run:ident
      first
      | exact True.intro
      | exact DependencyFields.of_fields (.refl _)
      | exact DependencyFields.of_fields ‹RepFieldsEq _ _›
      | (refine DependencyFields.update $start:ident _ _ _ (fun ht => ?_) (fun ht => ?_)
         · repeat' first | exact ht | apply memo_replace_tail (by assumption)
         · first | rfl | exact (dependency_transaction_present (s := $start:ident) (by assumption) ht).elim)))

start_proof dep_loop_fields : ∀ (todo : alloc.vec.Vec U32) (s : parse.Input) out,
    parse.Input.check_dependencies_loop_loop todo s = .ok out → DependencyFields s out.2.1 := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo s out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨entry, remaining⟩ := step
  cases entry
  case none =>
    cases Result.ok_injective h
    exact .of_fields (.refl _)
  peel h as ⟨store, _ignored⟩
  peel h as ⟨node, _ignored⟩
  obtain ⟨step, inspect, h⟩ := bind_eq_ok h
  suffices frame : (match step with
      | .inl _ => True
      | .inr (.inl payload) => DependencyFields s payload.1
      | .inr (.inr payload) => DependencyFields s payload.2.1) by
    cases step with
    | inl payload =>
      rcases payload with ⟨pending, a, b⟩
      obtain ⟨next, mark, h⟩ := bind_eq_ok h
      have marks : match next with
          | .inl payload => DependencyFields s payload.1
          | .inr payload => DependencyFields s payload.2.1 := by
        unwind mark
        close_dep_shape mark s
      cases next with
      | inl payload =>
        rcases payload with ⟨state, remaining⟩
        exact marks.trans (ih remaining state out h)
      | inr payload =>
        cases Result.ok_injective h
        exact marks
    | inr selected =>
      cases selected with
      | inl payload =>
        rcases payload with ⟨state, remaining⟩
        simp only [bind_ok] at h
        exact frame.trans (ih remaining state out h)
      | inr payload =>
        simp only [bind_ok] at h
        cases Result.ok_injective h
        exact frame
  clear * - inspect node s
  cases node

resume_proof dep_loop_fields := by
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  unwind inspect
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  dsimp only at inspect
  peel inspect as ⟨step₁, mark₁⟩
  obtain ⟨old₁, memo₁⟩ := step₁
  obtain ⟨⟨memo, undo, todo⟩, save₁, inspect⟩ := bind_eq_ok inspect
  obtain ⟨undo₁, todo₁, undoEq₁, done₁⟩ :=
    dependency_mark_tail (next := fun u t => Result.ok (memo₁, u, t)) save₁
  obtain ⟨rfl, rfl, rfl⟩ := Result.ok_injective done₁
  peel inspect as ⟨step₂, mark₂⟩
  obtain ⟨old₂, memo₂⟩ := step₂
  obtain ⟨⟨memo, undo, todo⟩, save₂, inspect⟩ := bind_eq_ok inspect
  obtain ⟨undo₂, todo₂, undoEq₂, done₂⟩ :=
    dependency_mark_tail (next := fun u t => Result.ok (memo₂, u, t)) save₂
  obtain ⟨rfl, rfl, rfl⟩ := Result.ok_injective done₂
  peel inspect as ⟨step₃, mark₃⟩
  obtain ⟨old₃, memo₃⟩ := step₃
  unwind inspect
  all_goals
    cases Result.ok_injective inspect
    apply DependencyFields.update
    · exact memo_replace_tail mark₃ ∘ memo_replace_tail mark₂ ∘ memo_replace_tail mark₁
    · intro noTransaction
      have inactive : core.option.Option.is_some s.transaction = false := by
        rw [noTransaction]
        rfl
      first
      | exact (undoEq₂ inactive).trans (undoEq₁ inactive)
      | exact (dependency_transaction_present (s := s) (by assumption) noTransaction).elim

resume_proof dep_loop_fields := by
  unwind inspect
  close_dep_shape inspect s

resume_proof dep_loop_fields := by
  unwind inspect
  close_dep_shape inspect s

finish_proof dep_loop_fields := by
  unwind inspect using [string_literal_support_fields]
  close_dep_shape inspect s

private theorem mark_dependency_dep_fields {s s' : parse.Input} {e : U32} {old : Bool}
    (h : parse.Input.mark_dependency s e = .ok (old, s')) : DependencyFields s s' := by
  unfold parse.Input.mark_dependency at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨flag, deps⟩, replaced, h⟩ := bind_eq_ok h
  unwind h
  all_goals
    cases Result.ok_injective h
    exact DependencyFields.update s deps _ _ (memo_replace_tail replaced) (fun ht => by
      first | rfl | exact (dependency_transaction_present (s := s) (by assumption) ht).elim)

private theorem check_dependencies_fields {s s' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : s.recording_deps = false)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) : DependencyFields s s' := by
  unfold parse.Input.check_dependencies at hcall
  rw [ite_eq_right (by rw [hrec]; decide)] at hcall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  peel hcall as ⟨unused, _ignored⟩
  peel hcall as ⟨deps, hcover⟩
  peel hcall as ⟨product, hmark⟩
  obtain ⟨old, marked⟩ := product
  have hf := (DependencyFields.update s deps s.dependency_undo s.dep_todo
    (memo_cover_tail hcover) (fun _ => rfl)).trans (mark_dependency_dep_fields hmark)
  cases old with
  | true =>
    cases Result.ok_injective hcall
    exact hf
  | false =>
    simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hcall
    peel hcall as ⟨product, _ignored⟩
    obtain ⟨todo, rest⟩ := product
    peel hcall as ⟨cleared, _ignored⟩
    peel hcall as ⟨todo', _ignored⟩
    peel hcall as ⟨product, hwalk⟩
    obtain ⟨verdict, visited, remaining⟩ := product
    cases Result.ok_injective hcall
    exact hf.trans ((DependencyFields.update marked _ _ rest id (fun _ => rfl)).trans
      ((dep_loop_fields _ _ _ hwalk).trans (DependencyFields.update visited _ _ remaining id (fun _ => rfl))))

/-- `check_dependencies` in non-recording mode (`s.recording_deps = false`) leaves every `Rep`
field except `dependencies`, `dependency_undo`, and `string_package` identically equal, preserves
`MemoTailClear`, and keeps `dependency_undo` empty outside a transaction. (`DepUndoAt` for open
marks is supplied separately by `Marks.depUndoAt_check_dependencies` / `Session.check_dependencies_undo`.) -/
theorem check_dependencies_rep_fields {s s' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : s.recording_deps = false) (htail : MemoTailClear s.dependencies)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ s'.names = s.names ∧ s'.levels = s.levels ∧
    s'.exprs = s.exprs ∧ s'.threads = s.threads ∧ s'.jobs = s.jobs ∧
    s'.recording_deps = false ∧ s'.stores = s.stores ∧
    s'.package_verdicts = s.package_verdicts ∧ s'.base_verdicts = s.base_verdicts ∧
    s'.context = s.context ∧ s'.generations = s.generations ∧
    s'.transaction = s.transaction ∧ s'.transaction_failed = s.transaction_failed ∧
    s'.clique = s.clique ∧ s'.views = s.views ∧ s'.fingerprints = s.fingerprints ∧
    s'.root = s.root ∧
    MemoTailClear s'.dependencies ∧
    (s.transaction = none → s'.dependency_undo = s.dependency_undo) := by
  have step := check_dependencies_fields hrec hcall
  have hf := step.fields s.dependencies s.dependency_undo
  exact ⟨hf.t, hf.env, hf.names, hf.levels, hf.exprs, hf.threads, hf.jobs,
    hf.recording_deps.trans hrec, hf.stores, hf.package_verdicts, hf.base_verdicts, hf.context,
    hf.generations, hf.transaction, hf.transaction_failed, hf.clique, hf.views, hf.fingerprints,
    hf.root, step.tail htail, step.undo⟩

/-- `parse.validate_signature` (`parse.rs:3717-3724`): runs `builtins::validate` and rewinds `t`
back to its pre-call checkpoint on every verdict (`Ok` or `Err`), keeping all arena values,
backing flags, leases, and `Rep` invariants intact while exposing `builtins.validate = .Ok ()`
on success. -/
theorem validate_signature_rep_frame {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ctx : synthetic.Context} {d : env.Decl} {t' : term.Terms}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : parse.validate_signature s.t s.env ctx d = .ok (r, t')) :
    ArenasExtend s { s with t := t' } ∧
    ArenasExtend { s with t := t' } s ∧
    Rep { s with t := t' } k g ctr ∧
    (r = .Ok () → ∃ t₁, builtins.validate s.t s.env ctx d = .ok (.Ok (), t₁)) := by
  obtain ⟨base, checked, mark, baseCall, validate, markCall, finish⟩ := validate_signature_calls hcall
  obtain ⟨htf, hkf, hp, hr, hm, hc, hj⟩ := hrep
  let orig := hp.core.terms
  have grow := builtins_validate_priv_ext orig.store orig.levels orig.inst validate
  let ht : TermsPhysOK checked := ⟨grow.1, grow.2.1, grow.2.2.1⟩
  let w := orig.store.terms.store
  let w' := ht.store.terms.store
  have pre : TermsPrefix s.t checked :=
    ⟨arenaVals_prefix_of_extends w.packed w'.packed grow.nodesExt.packed,
     arenaVals_prefix_of_extends w.extra w'.extra grow.nodesExt.extra,
     arenaVals_prefix_of_extends w.level_args w'.level_args grow.nodesExt.level_args,
     arenaVals_prefix_of_extends w.wide_masks w'.wide_masks grow.nodesExt.wide_masks,
     arenaVals_prefix_of_extends w.nats w'.nats grow.nodesExt.nats,
     arenaVals_prefix_of_extends w.strs w'.strs grow.nodesExt.strs,
     arenaVals_prefix_of_extends orig.levels.mem ht.levels.mem grow.levelsExt⟩
  have keep := builtins_validate_backing validate
  have baseLen : checked.scope.base_len.val ≤ termLen s.t.scope := by
    have h := grow.2.2.2.2.2.2.2.trans hp.core.freshBase.2
    rw [h]
    exact Nat.zero_le _
  have result : TermsPhysOK t' ∧ TermArenasEq t'.scope s.t.scope ∧
      arenaVals t'.u.levels = arenaVals s.t.u.levels ∧ TermsBackingKept s.t t' := by
    rcases finish with ⟨rfl, rfl⟩ | ⟨_, rewind⟩
    · obtain ⟨eq, lev⟩ := terms_same_checkpoint_arenas orig ht pre baseCall markCall
      exact ⟨ht, eq, lev, keep⟩
    · obtain ⟨store, eq, lev⟩ := terms_rewind_store_frame orig ht pre baseLen baseCall rewind
      exact ⟨store, eq, lev, keep.trans (terms_rewind_backing_kept rewind)⟩
  obtain ⟨ht', eq, levels, kept⟩ := result
  have sameNodes := eq.cells_eq ht'.store.terms.store w
  have sameLevels : ∀ i, arenaCell t'.u.levels i = arenaCell s.t.u.levels i := fun i => by
    rw [arenaCell_eq_vals ht'.levels.mem, arenaCell_eq_vals orig.levels.mem, levels]
  have names : TermNamesIn t' s.env.names :=
    ⟨fun i u hu => hp.core.termNames.levels i u (sameLevels i ▸ hu),
      fun i x hx => hp.core.termNames.nodes i x (sameNodes ▸ hx)⟩
  have fwd := TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl s.t) eq levels
  have rev : TermsPrefix t' s.t :=
    ⟨eq.packed.symm ▸ List.prefix_refl _, eq.extra.symm ▸ List.prefix_refl _,
     eq.level_args.symm ▸ List.prefix_refl _, eq.wide_masks.symm ▸ List.prefix_refl _,
     eq.nats.symm ▸ List.prefix_refl _, eq.strs.symm ▸ List.prefix_refl _,
     levels.symm ▸ List.prefix_refl _⟩
  have eb : EnvBackingKept s.env ({ s with t := t' } : parse.Input).env := by simp [EnvBackingKept]
  have unpack := InputUnpacked.of_backing hp.core.unpacked eb kept
  have unlease := Unleased.of_backing hp.core.unleased eb kept
  have fresh : t'.scope.hints.packed = none ∧ t'.scope.base_len = 0#usize := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint, len, _⟩ := kept
    exact ⟨hint.trans hp.core.freshBase.1, len.trans hp.core.freshBase.2⟩
  obtain ⟨hp', hm', hc', hj'⟩ := rep_phys_after_refused_query hp hm hc hj ht' names fwd unpack fresh unlease
    (kept.hintBasesUnpacked hp.core.hintBasesUnpacked)
  have namesPre : NamesPrefix s.env s.env := ⟨List.prefix_refl _, List.prefix_refl _⟩
  have fwdExt := arenasExtend_of_prefix_wf hp.core hp'.core fwd namesPre
  have revExt := arenasExtend_of_prefix_wf hp'.core hp.core rev namesPre
  exact ⟨fwdExt, revExt, ⟨htf, hkf, hp', hr.of_arenasExtend fwdExt hp'.core.envRows, hm', hc', hj'⟩,
    fun successful => ⟨checked, successful ▸ validate⟩⟩

/-! ### 3. `Input::new` and `Input::new_root` fresh physical invariants -/

/-- `MapLedger.default` starts with an empty holder list. -/
theorem mapLedger_default_holders {l : env.MapLedger}
    (h : env.MapLedger.Insts.CoreDefaultDefault.default = .ok l) :
    l.holders.val = [] := by
  unfold env.MapLedger.Insts.CoreDefaultDefault.default at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
  cases Result.ok_injective hv
  rfl

private theorem arena_default_leases_rs {T : Type} {a : verified_arena.Arena T}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default T = .ok a) : a.leases = 0#usize := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem arena_push_leases_rs {T : Type} {self : verified_arena.Arena T} {value : T}
    {a : verified_arena.Arena T} (h : verified_arena.Arena.push self value = .ok a) :
    a.leases = self.leases := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem interner_insert_leases_rs {K V : Type} {hoh : core.hash.Hash K} {hec : core.cmp.Eq K}
    {hs : storage.StableHash K} {hc : core.clone.Clone K} {hp : storage.PageRecord (K × V)}
    {self : verified_interner.Interner K V} {k : K} {v : V} {I' : verified_interner.Interner K V}
    (h : verified_interner.Interner.insert hoh hec hs hc hp self k v = .ok I') :
    I'.leases = self.leases := by
  unfold verified_interner.Interner.insert at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem intern_leases_rs {src : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ Std.U32} {node : level_ast.Univ}
    {o : Option Std.U32} {a : verified_arena.Arena level_ast.Univ}
    {i : verified_interner.Interner level_ast.Univ Std.U32}
    (h : verified_level_store.intern src hints node = .ok (o, a, i)) :
    a.leases = src.leases ∧ i.leases = hints.leases := by
  unfold verified_level_store.intern at h
  unwind h
  all_goals (cases Result.ok_injective h)
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact ⟨arena_push_leases_rs (by assumption), interner_insert_leases_rs (by assumption)⟩

/-- `Terms.new` starts with zero leases on every arena and hint interner, `hints.packed = none`,
and `base_len = 0#usize`. -/
theorem terms_new_fresh_facts {t : term.Terms} (ht : term.Terms.new = .ok t) :
    t.scope.packed.leases = 0#usize ∧ t.scope.extra.leases = 0#usize ∧
    t.scope.level_args.leases = 0#usize ∧ t.scope.wide_masks.leases = 0#usize ∧
    t.scope.nats.leases = 0#usize ∧ t.scope.strs.leases = 0#usize ∧
    t.scope.free_bounds.leases = 0#usize ∧ t.scope.hints.heads.leases = 0#usize ∧
    t.scope.hints.previous.leases = 0#usize ∧
    t.u.levels.leases = 0#usize ∧ t.u.map.leases = 0#usize ∧
    t.scope.hints.packed = none ∧ t.scope.base_len = 0#usize := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨sc, hsc, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  iterate 3 obtain ⟨_, -, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  have hsc' := hsc
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hsc
  obtain ⟨a, ha, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a1, ha1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a2, ha2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a3, ha3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a4, ha4, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a5, ha5, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a6, ha6, hsc⟩ := bind_eq_ok hsc
  obtain ⟨th, hth, hsc⟩ := bind_eq_ok hsc
  iterate 4 obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at hth
  obtain ⟨i0, hi0, hth⟩ := bind_eq_ok hth
  obtain ⟨i1, hi1, hth⟩ := bind_eq_ok hth
  cases Result.ok_injective hth
  unfold term.Universes.Insts.CoreDefaultDefault.default at hu
  obtain ⟨la, hla, hu⟩ := bind_eq_ok hu
  obtain ⟨lm, hlm, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨_, u0⟩, hu0, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  unfold term.Universes.level at hu0
  obtain ⟨⟨o, la1, lm1⟩, hint, hu0⟩ := bind_eq_ok hu0
  obtain ⟨_, -, hu0⟩ := bind_eq_ok hu0
  cases Result.ok_injective hu0
  obtain ⟨hl1, hl2⟩ := intern_leases_rs hint
  exact ⟨arena_default_leases_rs ha, arena_default_leases_rs ha1, arena_default_leases_rs ha2,
    arena_default_leases_rs ha3, arena_default_leases_rs ha4, arena_default_leases_rs ha5,
    arena_default_leases_rs ha6, interner_default_leases hi0, interner_default_leases hi1,
    by rw [hl1, arena_default_leases_rs hla], by rw [hl2, interner_default_leases hlm],
    rfl, rfl⟩

/-- `Environment.new` starts with empty ledger holders, zero name/key leases,
`compact_name_intern = none`, `checking_cache = none`, `saved_decls_undo = 0#usize`,
and `written = none`. -/
theorem env_new_fresh_facts {ev : env.Environment} (he : env.Environment.new = .ok ev) :
    ev.decls_ledger.holders.val = [] ∧ ev.names_ledger.holders.val = [] ∧
    ev.names.leases = 0#usize ∧ ev.name_keys.leases = 0#usize ∧
    ev.compact_name_intern = none ∧ ev.checking_cache = none ∧
    ev.saved_decls_undo = 0#usize ∧ ev.written = none := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  obtain ⟨⟨_, back⟩, hnm, he⟩ := bind_eq_ok he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  obtain ⟨m2, -, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  unfold env.Environment.name_map_mut at hnm
  obtain ⟨⟨_, _⟩, -, hnm⟩ := bind_eq_ok hnm
  obtain ⟨⟨_, _⟩, -, hnm⟩ := bind_eq_ok hnm
  cases Result.ok_injective hnm
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨_, -, he0⟩ := bind_eq_ok he0
  obtain ⟨na, hna, he0⟩ := bind_eq_ok he0
  obtain ⟨_, -, he0⟩ := bind_eq_ok he0
  obtain ⟨nka, hnka, he0⟩ := bind_eq_ok he0
  obtain ⟨_, -, he0⟩ := bind_eq_ok he0
  obtain ⟨oc, hoc, he0⟩ := bind_eq_ok he0
  obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
  obtain ⟨dl, hdl, he0⟩ := bind_eq_ok he0
  obtain ⟨nl, hnl, he0⟩ := bind_eq_ok he0
  obtain ⟨ow, how, he0⟩ := bind_eq_ok he0
  cases Result.ok_injective he0
  simp only [core.option.Option.Insts.CoreDefaultDefault.default] at hoc hocc how
  cases Result.ok_injective hoc
  cases Result.ok_injective hocc
  cases Result.ok_injective how
  refine ⟨mapLedger_default_holders hdl, by dsimp only; exact mapLedger_default_holders hnl,
    (arena_push_leases_rs ha1).trans (arena_default_leases_rs hna),
    (arena_push_leases_rs ha2).trans (arena_default_leases_rs hnka),
    rfl, rfl, rfl, rfl⟩

/-- `parse.Input.new` starts unleased with `compact_name_intern = none`, `written = none`,
`checking_cache = none`, `hints.packed = none`, `base_len = 0#usize`, `root = false`,
and `root_view = none`. -/
theorem input_new_fresh_facts {threads : Leap.Statement.NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new threads = .ok s) :
    Unleased s ∧
    s.env.compact_name_intern = none ∧
    s.env.checking_cache = none ∧
    s.env.written = none ∧
    s.t.scope.hints.packed = none ∧
    s.t.scope.base_len = 0#usize ∧
    s.root = false ∧
    s.root_view = none := by
  have hrep := input_new_rep hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hpk, hbl⟩ := terms_new_fresh_facts hrep.1
  obtain ⟨hd, hn, hnl, hnkl, hcomp, hcc, hsdu, hwr⟩ := env_new_fresh_facts hrep.2.1
  have hroot : s.root = false ∧ s.root_view = none := by
    unfold parse.Input.new at hcall
    iterate 18 obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨rfl, rfl⟩
  exact ⟨⟨hd, hn, hnl, hnkl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsdu⟩,
    hcomp, hcc, hwr, hpk, hbl, hroot.1, hroot.2⟩

/-- `parse.Input.new_root` delegates to `parse.Input.new` and flips only `root := true`. -/
theorem input_new_root_eq {threads : Leap.Statement.NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new_root threads = .ok s) :
    ∃ s₀, parse.Input.new threads = .ok s₀ ∧ s = { s₀ with root := true } := by
  unfold parse.Input.new_root at hcall
  obtain ⟨s₀, h0, hcall⟩ := bind_eq_ok hcall
  unfold parse.Input.into_root at hcall
  cases Result.ok_injective hcall
  exact ⟨s₀, h0, rfl⟩

/-! ### Name interning preserves the session representation -/

/-- A name-table extension preserving declarations and visibility carries the session representation. -/
theorem rep_after_name_builder {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hshape : s' = { s with env := s'.env })
    (hpf' : RepPhysFailed s' g.rows)
    (hext : ArenasExtend s s')
    (hdecls : s'.env.decls = s.env.decls)
    (hcache : s'.env.checking_cache = s.env.checking_cache ∨ s'.env.checking_cache = none)
    (hwritten : s'.env.written = s.env.written)
    (hjournal : EnvJournaled s.env (g.marks.reverse.map (·.e0)) →
                EnvJournaled s'.env (g.marks.reverse.map (·.e0)))
    (hrepPhys : RepPhys s g.rows → RepPhys s' g.rows)
    (hgrow : NamesGrow s.env s'.env)
    (hkeepGet : ∀ q m, nameGet s.env q = Result.ok (some m) → nameGet s'.env q = Result.ok (some m))
    (henvOK : ∀ rows ctx, EnvOK s.t s.env ctx rows → EnvOK s'.t s'.env ctx rows) :
    (RepFailed s k g ctr → RepFailed s' k g ctr) ∧
    (Rep s k g ctr → Rep s' k g ctr) := by
  have htEq : s'.t = s.t := by rw [hshape]
  have hviewsEq : s'.views = s.views := by rw [hshape]
  have hctxEq : s'.context = s.context := by rw [hshape]
  have hgenEq : s'.generations = s.generations := by rw [hshape]
  have hrecEq : s'.recording_deps = s.recording_deps := by rw [hshape]
  have hdepsEq : s'.dependencies = s.dependencies := by rw [hshape]
  have hjobsEq : s'.jobs = s.jobs := by rw [hshape]
  have hstoresEq : s'.stores = s.stores := by rw [hshape]
  have hmarks_fn : RepMarks s k g ctr → RepMarks s' k g ctr := by
    intro hm
    have hnameChain : ((g.marks.reverse.map (·.inpC.env)) ++ [s'.env]).Pairwise NamesPrefix := by
      have h := hm.nameChain
      rw [List.pairwise_append] at h ⊢
      exact ⟨h.1, List.pairwise_singleton _ _, fun x hx y hy => by
        rw [List.mem_singleton] at hy; subst hy
        have hpx := h.2.2 x hx s.env (List.mem_singleton_self _)
        exact ⟨hpx.1.trans hext.2.1.1, hpx.2.trans hext.2.1.2⟩⟩
    exact
      { mark := hm.mark
        views := hm.views.congr hviewsEq (by rw [hshape])
        readers := by rw [hshape]; exact hm.readers
        transaction := by rw [hshape]; exact hm.transaction
        parents := hm.parents
        owners := hm.owners
        journaled := hjournal hm.journaled
        chain := by rw [htEq]; exact hm.chain
        nameChain := hnameChain
        depUndo := fun m hmem => by rw [hshape]; exact hm.depUndo m hmem
        outermost := fun hnil => by rw [hshape]; exact hm.outermost hnil
        depUndoDesc := hm.depUndoDesc
        outermostUndo := hm.outermostUndo
        constant := fun m hmem => by rw [hshape]; exact hm.constant m hmem
        model := hm.model }
  have hholder : ∀ {key : nbe.Known} {vs : NativeVerdicts},
      HolderOK s.t s.env key vs → HolderOK s'.t s'.env key vs := fun h => by
    rw [htEq]
    exact h.grow (TermArenasExtend.refl _) (ArenaExtends.refl _)
      (IndexExtends.of_extends hext.2.2.2.2.2) (IndexExtends.of_extends hext.2.2.2.2.1)
      (fun _ d hd => ⟨d, by rw [hdecls]; exact hd, RowKept.refl d⟩)
  constructor
  · rintro ⟨htf, hkf, -, hrf, hm, hcf⟩
    refine ⟨by rw [hshape]; exact htf, hkf, hpf',
      fun r hr => let ⟨h, raw, h1, h2⟩ := hrf r hr; ⟨h, raw, h1, DenotesRow.mono hext h2⟩,
      hmarks_fn hm,
      ⟨by rw [show s'.base_verdicts = s.base_verdicts by rw [hshape]]; exact hholder hcf.baseHolder,
       ⟨by rw [hrecEq]; exact hcf.constant.1, hwritten.trans hcf.constant.2⟩⟩⟩
  · rintro ⟨htf, hkf, hp, hrows, hm, hc, hj⟩
    have hp' := hrepPhys hp
    have hFpa : FingerprintsAgree s s' :=
      FingerprintsAgree.of_arenaExtends hext.2.2.1 hext.2.2.2.1 hext.2.2.2.2.2
        (fun n d hd => by
          rw [declaration_identity_congr (a := s') (b := s) n hdecls
            (by rw [hviewsEq]) (by rw [hviewsEq]) (by rw [hviewsEq])]
          exact hd)
    have hrows' : RepRows s' k g :=
      hrows.of_arenasExtend hext (hrows.envRows.kept ⟨hdecls, hcache⟩)
    have hcached' : CachedContextOK s' := by
      obtain ⟨hres, hlive, hgen, hspell⟩ := hc.cached
      refine ⟨fun i text o ht hkn => ?_, by rw [hctxEq]; exact hlive,
        by rw [hctxEq, hgenEq]; exact hgen, fun text hst o hso => ?_⟩
      · rw [hctxEq, resolve_nonlive_env hlive]
        exact hres i text o ht (by rw [← hctxEq]; exact hkn)
      · rw [hctxEq, resolve_nonlive_env hlive]
        rcases hgrow.2 hpf'.keys.tables.1.bounded text with heq | ⟨n, hn, hge⟩
        · have hseq := spelling_eq_of_name_lookup (inp := s) (inp' := s') hviewsEq hdecls heq
          exact hspell text hst o (by rw [← hseq]; exact hso)
        · have hoNone : o = none := by
            unfold parse.views.Input.spelling at hso
            simp only [env.Environment.impl.name_map, bind_ok] at hso
            change (do
              let o1 ← nameGet s'.env text
              match o1 with
              | some val =>
                let i ← parse.views.Input.visible_constant s' val
                if i = val then
                  let m1 ← env.Environment.impl.decls s'.env
                  let b ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                    PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m1 val
                  if b then
                    let b1 ← parse.views.ModuleViews.visible s'.views val
                    core.bool.Bool.then_some b1 val
                  else core.bool.Bool.then_some false val
                else core.bool.Bool.then_some false val
              | none => Result.ok none) = Result.ok o at hso
            rw [hn, bind_ok] at hso
            obtain ⟨i, -, hso⟩ := bind_eq_ok hso
            split at hso
            · simp only [env.Environment.impl.decls, storage.Map.contains_key, bind_ok,
                alloc.sync.Arc.deref, Aeneas.Std.bind_assoc] at hso
              obtain ⟨od, hod, hso⟩ := bind_eq_ok hso
              cases od with
              | none =>
                simp only [core.bool.Bool.then_some] at hso
                exact (Result.ok_injective hso).symm
              | some d =>
                have hrow : g.rows n = some d := by
                  have hmap : lookupDeclInMap s'.env.decls n = Result.ok (g.rows n) := by
                    rw [hdecls]; exact hp.live.table.map n
                  unfold lookupDeclInMap at hmap
                  exact (Result.ok_injective (hod.symm.trans hmap)).symm
                have hlt := hp.live.rowsNamed n d hrow
                omega
            · simp only [core.bool.Bool.then_some] at hso
              exact (Result.ok_injective hso).symm
          have hpreNone : nameGet s.env text = Result.ok none := by
            obtain ⟨o0, ho0⟩ := nameGet_total hp.core.unpacked.2.2.2.2.2.2.2.2.2.2.2.1 text
            cases o0 with
            | none => exact ho0
            | some m =>
              have hm' := hkeepGet text m ho0
              rw [hn] at hm'
              have hmn : m = n := Option.some.inj (Result.ok_injective hm').symm
              subst hmn
              have hlt := hp.core.keys.tables.1.some_lt (hp.core.keys.tables.2.2.2.2.2.1 text m ho0)
              omega
          have hsp0 : parse.views.Input.spelling s text = Result.ok none := by
            unfold parse.views.Input.spelling
            simp only [env.Environment.impl.name_map, bind_ok]
            change (do
              let o1 ← nameGet s.env text
              match o1 with
              | some val =>
                let i ← parse.views.Input.visible_constant s val
                if i = val then
                  let m1 ← env.Environment.impl.decls s.env
                  let b ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                    PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m1 val
                  if b then
                    let b1 ← parse.views.ModuleViews.visible s.views val
                    core.bool.Bool.then_some b1 val
                  else core.bool.Bool.then_some false val
                else core.bool.Bool.then_some false val
              | none => Result.ok none) = Result.ok none
            rw [hpreNone, bind_ok]
          subst hoNone
          exact hspell text hst none hsp0
    have hspelled : ∀ nm, Spelled s.env nm → Spelled s'.env nm := fun nm ⟨n, d, hget, hden, hrow⟩ =>
      ⟨n, d, hkeepGet _ _ hget, DenotesName.mono hext hden, by rw [hdecls]; exact hrow⟩
    have hpool' : ∀ st ∈ s'.stores.val, StorePoolEntryOK s' g.rows st := by
      intro st hst
      rw [hstoresEq] at hst
      rcases hc.pool st hst with ⟨hgn, hhold, hvals⟩ | ⟨tag, hsgn, hdead, hle, hhold, hnamed, hreaders⟩
      · exact .inl ⟨hgn, hholder hhold, hvals⟩
      · refine .inr ⟨tag, hsgn, hdead, by rw [hgenEq]; exact hle, hholder hhold,
          fun n hn => Nat.lt_of_lt_of_le (hnamed n hn) hgrow.1, fun reader ctx helig hgeq => ?_⟩
        have helig0 : PoolEligible s s.env ctx := by
          cases helig with
          | captured => rw [hctxEq]; exact .captured
          | queued hjm => rw [hjobsEq] at hjm; exact .queued hjm
        have hreaderEq : reader = s'.env := by cases helig <;> rfl
        subst hreaderEq
        obtain ⟨heq, jobRows, G, hreq, hckn, hcE, hcinv, hcloc⟩ := hreaders s.env ctx helig0 hgeq
        subst heq
        have hcE' : EnvOK s'.t s'.env tag jobRows := henvOK jobRows tag hcE
        have hX : Layered.Nbe.WorldExtends (staticWorld s.t s.env tag tag.known)
            (staticWorld s'.t s'.env tag tag.known) :=
          staticWorld_extends_grow hdead hcE hcE'
            (by rw [htEq]; exact TermArenasExtend.refl _) (by rw [htEq]; exact ArenaExtends.refl _)
            hext.2.2.2.2.1 hext.2.2.2.2.2 (fun _ _ h => h)
        have hnatRef : ∀ n op, (n, true) ∈ st.native.contents.entries →
            (staticWorld s'.t s'.env tag tag.known).natOp n = some op →
            (staticWorld s.t s.env tag tag.known).natOp n = some op := by
          intro n op hmem hop
          obtain ⟨x, hx⟩ := arenaCell_of_lt hp.core.keys.tables.1 (hnamed n hmem)
          have hidx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names (UScalar.cast .Usize n) =
              Result.ok x := index_cell_iff.mpr (by simpa [U32.cast_Usize_val_eq] using hx)
          have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s'.env.names (UScalar.cast .Usize n) =
              Result.ok x := index_cell_iff.mpr (by simpa [U32.cast_Usize_val_eq] using hext.2.2.2.2.1 _ _ hx)
          have heqOp : (staticWorld s'.t s'.env tag tag.known).natOp n =
              (staticWorld s.t s.env tag tag.known).natOp n := by
            have hread : ∀ (ev0 : env.Environment),
                verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                  alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev0.names (UScalar.cast .Usize n) =
                  Result.ok x →
                (do
                  let a ← env.Environment.impl.names ev0
                  let i ← lift (UScalar.cast .Usize n)
                  let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                    alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
                  Result.ok (alloc.sync.Arc.deref a1)) = Result.ok (alloc.sync.Arc.deref x) := by
              intro ev0 h0
              unfold env.Environment.impl.names
              simp only [lift, bind_ok]
              rw [h0, bind_ok]
            classical
            have h1 := hread s'.env hidx'
            have h2 := hread s.env hidx
            have hcongr : ∀ (r₁ r₂ : Result Str), r₁ = r₂ →
                (if h : ∃ op s, r₁ = Result.ok s ∧ native.Op.of s = Result.ok (some op)
                  then some h.choose else none) =
                (if h : ∃ op s, r₂ = Result.ok s ∧ native.Op.of s = Result.ok (some op)
                  then some h.choose else none) := by
              intro r₁ r₂ hr; subst hr; rfl
            simp only [staticWorld]
            exact hcongr _ _ (h1.trans h2.symm)
          rwa [← heqOp]
        refine ⟨rfl, jobRows, G, fun _ => hreq rfl, ?_, hcE',
          StoreInv.env_grow (hcinv.mono_world hX hnatRef) hcE hcE' (fun _ _ h => h), hcloc⟩
        intro slot text hmem
        rw [resolve_nonlive_env hdead]
        exact hckn slot text hmem
    have hpoolPhys' : ∀ st ∈ s'.stores.val, StorePhysOK st s'.t.scope s'.env.names := by
      intro st hst
      rw [hstoresEq] at hst
      have hp0 := hc.poolPhys st hst
      have hlenN : arenaLen s.env.names ≤ arenaLen s'.env.names := hgrow.1
      rw [htEq]
      reframe hp0 using [@Nat.lt_of_lt_of_le] with [hlenN]
    have hentry' : EntryPhys s' := by
      obtain ⟨⟨⟨hnM, hlM, heM⟩, hrec, hdep⟩, hcl⟩ := hc.entry
      have hdeclEq : Layered.Check.Declared s' = Layered.Check.Declared s := by
        have hgetDep : ∀ (inp : parse.Input) (er : EnvRows inp.env g.rows) (n : U32) (d : env.Decl),
            parse.views.Input.get_dependency inp n = Result.ok (.Ok d) ↔
            parse.views.ModuleViews.visible inp.views n = Result.ok true ∧ g.rows n = some d := by
          intro inp er n d
          unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
          constructor
          · intro hgd
            obtain ⟨r, hr, hgd⟩ := bind_eq_ok hgd
            obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨_, -, hr⟩ := bind_eq_ok hr
              cases Result.ok_injective hr
              cases Result.ok_injective hgd
            | true =>
              simp only [↓reduceIte] at hr
              cases Result.ok_injective hr
              unfold env.Environment.get at hgd
              rw [env_get_opt_rows er n, bind_ok] at hgd
              cases hrow : g.rows n with
              | none =>
                rw [hrow] at hgd
                unfold core.option.Option.ok_or_else at hgd
                obtain ⟨_, -, hgd⟩ := bind_eq_ok hgd
                cases Result.ok_injective hgd
              | some d0 =>
                rw [hrow] at hgd
                unfold core.option.Option.ok_or_else at hgd
                cases Result.ok_injective hgd
                exact ⟨hb, rfl⟩
          · rintro ⟨hb, hrow⟩
            rw [hb, bind_ok]
            simp only [↓reduceIte, bind_ok]
            unfold env.Environment.get
            rw [env_get_opt_rows er n, hrow, bind_ok]
            rfl
        funext n
        apply propext
        unfold Layered.Check.Declared
        simp only [hgetDep s' hrows'.envRows n, hgetDep s hrows.envRows n, hviewsEq]
      refine ⟨⟨⟨?_, ?_, ?_⟩, by rw [hrecEq]; exact hrec, ?_⟩, by rw [hshape]; exact hcl⟩
      · rw [show s'.names = s.names by rw [hshape]]
        exact hnM.mono (fun _ h => NameOK.mono hext.2.2.2.2.2 h)
      · rw [show s'.levels = s.levels by rw [hshape], htEq]; exact hlM
      · rw [show s'.exprs = s.exprs by rw [hshape], htEq]; exact heM
      · unfold Layered.Check.DepClosed at hdep ⊢
        have hsm : s'.stream_memo = s.stream_memo := by rw [hshape]
        simp only [hrecEq, hdepsEq, hdeclEq, htEq, hsm]
        exact hdep
    have hlit' : LiteralAdmission s' :=
      ⟨fun hsp nm hmem => hspelled nm (hc.literals.cached (by rw [← show s'.string_package = s.string_package by rw [hshape]]; exact hsp) nm hmem),
       fun root nm hdm hlat => hspelled nm (hc.literals.memo root nm
         (by unfold DepMarked at hdm ⊢; rw [hrecEq, hdepsEq, show s'.stream_memo = s.stream_memo by rw [hshape]] at hdm; exact hdm)
         (by rw [htEq] at hlat; exact hlat))⟩
    have hspSafe' : StringPackageOK s' := by
      refine ⟨fun hsp nm hmem => ?_, fun e x hm hc' => ?_⟩
      · obtain ⟨text, n, d, hst, hcell, hspell0, hdecl, hu, hp0, hden⟩ :=
          hc.stringPackageSafe.1 (by rw [← show s'.string_package = s.string_package by rw [hshape]]; exact hsp) nm hmem
        refine ⟨text, n, d, hst, hext.2.2.2.2.1 _ _ hcell, ?_, by rw [hdecls]; exact hdecl, hu, hp0, DenotesName.mono hext hden⟩
        unfold parse.views.Input.spelling at hspell0 ⊢
        simp only [env.Environment.impl.name_map, bind_ok] at hspell0 ⊢
        obtain ⟨o0, ho0, hspell1⟩ := bind_eq_ok hspell0
        cases o0 with
        | none => cases Result.ok_injective hspell1
        | some m =>
          have hm' := hkeepGet text m ho0
          change (do let o1 ← nameGet s'.env text; _) = Result.ok (some n)
          rw [hm', bind_ok]
          dsimp only
          have hvce : parse.views.Input.visible_constant s' m = parse.views.Input.visible_constant s m := by
            unfold parse.views.Input.visible_constant; rw [hviewsEq]
          rw [hvce]
          simpa only [env.Environment.impl.decls, hdecls, hviewsEq] using hspell1
      · rw [show s'.string_package = s.string_package by rw [hshape]]
        apply hc.stringPackageSafe.2 e x _ (htEq ▸ hc')
        unfold DepMarked at hm ⊢
        rwa [hrecEq, hdepsEq, show s'.stream_memo = s.stream_memo by rw [hshape]] at hm
    have hnatVis' : NatLiteralVisibleOK s' :=
      hc.natLitVisible.of_transport hext.2.2.2.2.2
        (fun e hm => by
          unfold DepMarked at hm ⊢
          rwa [hrecEq, hdepsEq, show s'.stream_memo = s.stream_memo by rw [hshape]] at hm)
        (fun _ _ _ hc' => htEq ▸ hc')
        (fun _ d hd => ⟨d, by rw [hdecls]; exact hd⟩)
        (fun _ _ _ hv => by rw [hviewsEq]; exact hv)
    have hdeclsClosed' : DeclsClosed s'.t s'.env :=
      declsClosed_of_agree hc.declsClosed (by rw [htEq]) (fun n => by rw [hdecls]) hspelled hp'.partialShape
    have hc' : RepCaches s' g :=
      ⟨hcached', by rw [show s'.package_verdicts = s.package_verdicts by rw [hshape]]; exact hholder hc.packageHolder,
       by rw [show s'.base_verdicts = s.base_verdicts by rw [hshape]]; exact hholder hc.baseHolder,
       hpool', hpoolPhys', hentry', hlit', hspSafe', hnatVis', hdeclsClosed',
       by rw [show s'.fingerprints = s.fingerprints by rw [hshape]]; exact hc.fingerprints.mono hFpa,
       ⟨by rw [hrecEq]; exact hc.constant.1, hwritten.trans hc.constant.2⟩⟩
    have hj' : RepJobs s' k g := by
      refine ⟨fun job hmem => ?_, ?_, ?_, ?_⟩
      · rw [hjobsEq] at hmem
        have hj0 := hj.jobs job hmem
        exact
          { row := hj0.row
            safe := hj0.safe
            params := hj0.params
            dead := ⟨hj0.dead.1, by rw [hgenEq]; exact hj0.dead.2⟩
            known := fun i text o ht hkn => by
              rw [resolve_nonlive_env hj0.dead.1]; exact hj0.known i text o ht hkn
            env := henvOK g.rows job.context hj0.env
            closed := by rw [htEq]; exact hj0.closed }
      · rw [hjobsEq]; exact hj.gens
      · rw [hjobsEq, show s'.context = s.context by rw [hshape]]; exact hj.gensCached
      · refine ⟨by rw [hjobsEq]; exact hj.model.lenEq, fun i hi => ?_⟩
        have hi0 : i < s.jobs.val.length := by rw [← hjobsEq]; exact hi
        have hjobEq : s'.jobs.val[i]'hi = s.jobs.val[i]'hi0 := by
          simp only [hjobsEq]
        have hdeadJ : (s.jobs.val[i]'hi0).context.live = false :=
          (hj.jobs _ (List.getElem_mem hi0)).dead.1
        obtain ⟨e, he, hchk, ⟨r, hrowsE, hgr, hdenR⟩, hbody, hment, hres, hsp, hnatC, hboolC, hnatL, hstrL⟩ := hj.model.entries i hi0
        rw [hjobEq]
        refine ⟨e, he, hchk, ⟨r, hrowsE, hgr, DenotesRow.mono hext hdenR⟩, ?_, hment, ?_, ?_, hnatC, hboolC, hnatL, hstrL⟩
        · cases hd : e.decl with
          | «axiom» ty u =>
            cases u
            · rw [hd] at hbody; exact hbody
            · rw [hd] at hbody; exact hbody
          | definition ty v h sf =>
            cases sf
            · rw [hd] at hbody; obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
            · rw [hd] at hbody; exact hbody
            · rw [hd] at hbody; exact hbody
          | «theorem» ty v =>
            rw [hd] at hbody; obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
          | «opaque» ty v u =>
            cases u
            · rw [hd] at hbody; obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
            · rw [hd] at hbody; exact hbody
          | «inductive» _ | quotient _ _ | mutualDefs _ => rw [hd] at hbody; exact hbody
        · intro text hst h0 hr0
          rw [resolve_nonlive_env hdeadJ] at hr0
          obtain ⟨nm, hdn, hcell, hmem⟩ := hres text hst h0 hr0
          exact ⟨nm, DenotesName.mono hext hdn, hext.2.2.2.2.1 _ _ hcell, hmem⟩
        · intro nm hfix
          rw [hsp nm hfix]
          constructor
          · rintro ⟨text, h0, hst, hr0, hdn⟩
            exact ⟨text, h0, hst, by rw [resolve_nonlive_env hdeadJ]; exact hr0, DenotesName.mono hext hdn⟩
          · rintro ⟨text, h0, hst, hr0, hdn'⟩
            rw [resolve_nonlive_env hdeadJ] at hr0
            obtain ⟨nm0, hdn0, -, -⟩ := hres text hst h0 hr0
            have hnmEq : nm0 = nm := DenotesName.functional (DenotesName.mono hext hdn0) hdn'
            subst hnmEq
            exact ⟨text, h0, hst, hr0, hdn0⟩
    exact ⟨by rw [hshape]; exact htf, hkf, hp', hrows', hmarks_fn hm, hc', hj'⟩

/-- Interning one Unicode component preserves the session representation and denotes the joined name. -/
theorem env_str_name_rep_frame {s : parse.Input} {ev : env.Environment} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {pre n : U32} {part : Str} {nm : Model.Name} {text : String}
    (rep : Rep s k g ctr) (parent : DenotesName s pre nm) (utf : strToUTF8? part = some text)
    (run : env.Environment.str_name s.env pre part = .ok (n, ev)) :
    ArenasExtend s { s with env := ev } ∧ Rep { s with env := ev } k g ctr ∧
      DenotesName { s with env := ev } n (.str nm text) := by
  have phys := rep.2.2.1.core
  have call : parse.Input.str_name s pre part = .ok (n, { s with env := ev }) := by
    unfold parse.Input.str_name
    simp only [run, bind_ok]
    rfl
  obtain ⟨after, grow, _, meaning, physical⟩ := rep_phys_strName phys utf parent call
  obtain ⟨_, _, _, _, _, _, _, fields, cache, _⟩ := str_name_frame phys.compactNone run
  obtain ⟨_, _, intern⟩ := str_name_intern phys.compactNone run
  have decls : ev.decls = s.env.decls := by rw [fields]
  have written : ev.written = s.env.written := by rw [fields]
  have cache' : ev.checking_cache = s.env.checking_cache ∨ ev.checking_cache = none := by
    rw [fields]; exact cache
  have parentBound : pre.val < arenaLen s.env.names := by
    rw [phys.keys.tables.2.2.1]
    cases parent <;> exact phys.keys.tables.2.1.some_lt ‹_›
  have afterKeys := str_name_keys phys.keys phys.compactNone parentBound ⟨text, utf⟩ run
  have framed := rep_after_name_builder (k := k) (g := g) (ctr := ctr) rfl after grow decls cache' written
    (fun h => str_name_journaled h phys.keys.tables.1 phys.keys.tables.2.1 run)
    physical (Layered.Check.intern_name_grow intern) afterKeys.2.2.2.2.2
    (fun rows ctx hE => (input_str_name_sound phys.keys.tables phys.compactNone hE call).2.2.2.2.2.2.2.1)
  exact ⟨grow, framed.2 rep, meaning⟩

end Layered.Stateful
