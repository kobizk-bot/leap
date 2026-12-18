import Layered.Stateful.DeclareInstallP
import Layered.Stateful.NativeBackingP

/-! The recorded package-store prefix and literal checks of the generated inductive block. -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Transfer
open Leap.Refinement.Terms
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

private theorem stage_store_loop_generation :
    ∀ iter store out, parse.Input.stage_store_loop iter store = .ok out → out.generation = store.generation := by
  partial_induct parse.Input.stage_store_loop
  intro loop ih iter store out run
  obtain ⟨⟨o, iter1⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some p =>
    obtain ⟨n, verdict⟩ := p
    simp only [nbe.Store.verdicts, bind_ok] at run
    obtain ⟨⟨e, eb⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨b, ob⟩, _, run⟩ := bind_eq_ok run
    dsimp only at run
    have h := ih _ _ _ run
    exact h

private theorem for_context_run_generation {st out : nbe.Store} {c : synthetic.Context}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Store.for_context st c).eval
      (Twin.Body.Kernel.nbe.Store.for_context st c).entry q = .ok (out, rest)) :
    out.generation = some c.generation := by
  rw [Twin.Body.Kernel.nbe.Store.for_context.eq_body] at run
  obtain ⟨b, _, run⟩ := body_bind_lift_ok run
  cases b with
  | true =>
    rw [body_dite_pos rfl] at run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨hv, -⟩ := body_lift_ok run
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv; rfl
  | false =>
    rw [body_dite_neg Bool.false_ne_true] at run
    obtain ⟨hv, -⟩ := body_lift_ok run
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv; rfl

private theorem stage_store_run_generation {self : parse.Input} {st : nbe.Store} {c : synthetic.Context}
    {q rest : Cursor pureSignature} {out : nbe.Store × nbe.Store}
    (run : (Twin.Body.Kernel.parse.Input.stage_store self st c).eval
      (Twin.Body.Kernel.parse.Input.stage_store self st c).entry q = .ok (out, rest)) :
    out.1.generation = some c.generation := by
  rw [Twin.Body.Kernel.parse.Input.stage_store.eq_body] at run
  obtain ⟨a, mid, _, run⟩ := body_bind_ok run
  obtain ⟨a1, mid1, fc, run⟩ := body_bind_ok run
  have g := for_context_run_generation fc
  obtain ⟨hv, -⟩ := body_lift_ok run
  obtain ⟨k, _, hv⟩ := bind_eq_ok hv
  rcases hbv : self.base_verdicts with ⟨k1, hm⟩
  rw [hbv] at hv
  obtain ⟨b, _, hv⟩ := bind_eq_ok hv
  cases b with
  | true =>
    simp only [↓reduceIte] at hv
    obtain ⟨iter, _, hv⟩ := bind_eq_ok hv
    obtain ⟨st1, hloop, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv
    exact (stage_store_loop_generation _ _ _ hloop).trans g
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    cases Result.ok_injective hv
    exact g

/-- S0 on the generated run: the store `take_package_store` records is selected at the context's generation
(`stage_store` runs `nbe.Store.for_context`, and `native::record` changes only the native verdicts), and the
recorded input keeps the context. -/
theorem package_store_tagP {s₁ s : parse.Input} {checks : nbe.Store}
    {q rest : Cursor pureSignature}
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    checks.generation = some s.context.generation := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.Input.take_package_store.eq_body] at run
  obtain ⟨ctx, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨hm, _, run⟩ := body_bind_lift_ok run
  obtain ⟨st0, mid0, _, run⟩ := body_bind_ok run
  obtain ⟨c, hc, run⟩ := body_bind_lift_ok run
  obtain ⟨st1, mid1, stageRun, run⟩ := body_bind_ok run
  obtain ⟨ops, mid2, _, run⟩ := body_bind_ok run
  obtain ⟨c1, _, run⟩ := body_bind_lift_ok run
  obtain ⟨pr, hv, run⟩ := body_bind_lift_ok run
  obtain ⟨tr, mid3, _, run⟩ := body_bind_ok run
  obtain ⟨hv2, -⟩ := body_lift_ok run
  have hgen := stage_store_run_generation stageRun
  unfold nbe.Store.verdicts at hv
  cases Result.ok_injective hv
  unfold parse.views.Input.context at hctx
  cases Result.ok_injective hctx
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hc
  cases Result.ok_injective hc
  obtain ⟨t', hm2⟩ := tr
  cases Result.ok_injective hv2
  exact hgen

private theorem recorded_core_frame {s : parse.Input} {t : term.Terms}
    {rows : U32 → Option env.Decl} {after : NativeVerdicts}
    (phys : RepStoreCore s rows)
    (post : NativeRecordPost s.t t s.env s.context rows after)
    (kept : TermsBackingKept s.t t) :
    ArenasExtend s { s with t } ∧ ArenasExtend { s with t } s ∧
      RepStoreCore { s with t } rows ∧ BlockPackedFrame s { s with t } := by
  let next := { s with t }
  have terms : TermsPhysOK t := ⟨post.store, post.levels, post.inst⟩
  have levelValues := arenaVals_eq_of_cells phys.terms.levels.mem post.levels.mem (congrFun post.levelCells)
  have extend : ArenasExtend s next :=
    ⟨Layered.Stateful.TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) post.arenas levelValues,
      NamesPrefix.refl _, post.arenas.symm.extends phys.terms.store.terms.store post.store.terms.store,
      fun i u h => congrFun post.levelCells i ▸ h, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have rewind : ArenasExtend next s :=
    ⟨Layered.Stateful.TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) post.arenas.symm levelValues.symm,
      NamesPrefix.refl _, post.arenas.extends post.store.terms.store phys.terms.store.terms.store,
      fun i u h => congrFun post.levelCells.symm i ▸ h, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have names : TermNamesIn t s.env.names :=
    ⟨fun i u read => phys.termNames.levels i u (post.levelCells ▸ read),
      fun i node read => phys.termNames.nodes i node (post.nodes ▸ read)⟩
  have map := post.packing.map arcGetMutLaw
  have nextCore := phys.of_terms_growth terms names extend.1 kept map
  have nodeLength := congrArg List.length post.arenas.packed
  rw [arenaVals_length post.store.terms.store.packed, arenaVals_length phys.terms.store.terms.store.packed] at nodeLength
  have levelLength := congrArg List.length levelValues
  rw [arenaVals_length post.levels.mem, arenaVals_length phys.terms.levels.mem] at levelLength
  have packedHints : t.scope.hints.packed = s.t.scope.hints.packed := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _⟩ := kept
    exact h
  have hints := post.store.hints
  refine ⟨extend, rewind, nextCore, {
    terms := kept
    termBases := ⟨post.packing.packed, post.packing.extra, post.packing.level_args, post.packing.wide_masks,
      post.packing.nats, post.packing.strs, post.packing.free_bounds, post.packing.levels, map⟩
    envBases := (BlockPackedFrame.refl s).envBases
    strsUtf8 := fun valid i value read => valid i value (rewind.2.2.1.strs i value read)
    displayUtf8 := id
    hintIndex := fun valid hi hit => ?_
    hintChains := fun _ => ⟨hints.headsIn, hints.prevDown, hints.prevKeysIn, hints.prevInj,
      hints.headNotPrev, hints.headsInj, hints.headsListed⟩
    extending := fun img => extendingBase_of_arena_growth phys.terms.store.terms.store post.store.terms.store
      extend.2.2.1 extend.2.2.2.1 extend.2.2.2.2.1 extend.2.2.2.2.2
      (le_of_eq levelLength.symm) le_rfl rfl
    }⟩
  obtain ⟨nodeBound, nameBound, sections⟩ := valid hi (packedHints.symm.trans hit)
  refine ⟨?_, nameBound, sections⟩
  change hi.nodes.val ≤ termLen t.scope
  rw [show termLen t.scope = termLen s.t.scope from nodeLength]
  exact nodeBound


/-- The generated package recording retains packed storage and supplies the physical checker-store frame. -/
theorem package_store_packed_backingP {s₁ s : parse.Input}
    {checks : nbe.Store} {rows : U32 → Option env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepStoreCore s₁ rows)
    (envOK : EnvOK s₁.t s₁.env s₁.context rows) (cached : CachedContextOK s₁)
    (closed : DeclsClosed s₁.t s₁.env)
    (package : HolderOK s₁.t s₁.env s₁.package_verdicts.1 s₁.package_verdicts.2)
    (base : HolderOK s₁.t s₁.env s₁.base_verdicts.1 s₁.base_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    ArenasExtend s₁ s ∧ ArenasExtend s s₁ ∧ StorePhysOK checks s.t.scope s.env.names ∧
    (∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks s.env ∧
      ((checks.generation = none ∨ checks.generation = some s.context.generation) →
        ∀ kn, nbe.Known.new s.env s.context = .ok kn →
          Layered.Nbe.WorldExtends W (staticWorld s.t s.env s.context kn))) ∧
    RepStoreCore s rows ∧ BlockPackedFrame s₁ s := by
  obtain ⟨ctx, empty, seeded, staged, _, _, _, _, _, _, capture, ⟨_, seedRun⟩,
    selectRun, selectLegal, recordLegal, recorded, storeEq, shape⟩ := take_package_store_fieldsP legal run
  obtain ⟨sameEnv, sameCtx, _, _, post, _⟩ :=
    take_package_store_frameP phys.terms.store phys.terms.levels phys.terms.inst envOK phys.keys.tables.2.1.base cached closed package base legal run
  have captureEq : ctx = s₁.context := by
    unfold parse.views.Input.context at capture
    exact (Result.ok_injective capture).symm
  subst ctx
  have selected := stage_store_replayP selectLegal selectRun
  obtain ⟨fresh, freshDefault, stagedShape⟩ := stage_store_fresh_fieldsP legal seedRun selected
  have storeShape : checks = { fresh with
      native := checks.native
      verdict_known := checks.verdict_known
      generation := checks.generation } := by
    rw [storeEq, stagedShape]
  let world := staticWorld s.t s.env s.context s.context.known
  have native : Layered.Nbe.Physical.NativeOK world ⟨checks, s.env⟩ :=
    VerdictsOK.nativeOK_static (sameEnv.symm ▸ sameCtx.symm ▸ post.verdicts)
  have storeInv : Layered.Nbe.Physical.StoreInv world Layered.Nbe.Physical.Ghost.init checks s.env := by
    rw [storeShape] at native ⊢
    have inv := (Layered.Nbe.Physical.store_default_inv (W := world) (env := s.env) freshDefault).1
    exact inv.transport (hnat := native) (by cases inv.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid
  have physStore : StorePhysOK checks s.t.scope s.env.names := by
    obtain ⟨⟨t1, t2⟩, ⟨n1, n2⟩⟩ := storePhysOK_default (sc := s.t.scope) (names := s.env.names) freshDefault
    rw [storeShape]
    exact ⟨⟨t1, t2⟩, ⟨n1, n2⟩⟩
  have postKnown : nbe.Known.new s.env s.context = .ok s.context.known := by
    rw [sameEnv, sameCtx]
    simp [nbe.Known.new, synthetic.known, cached.2.1]
  have kept : Layered.Stateful.TermsBackingKept s₁.t s.t := by
    refine nativeRecord_frameP (P := fun next _ => Layered.Stateful.TermsBackingKept s₁.t next)
      (fun first legal call => first.trans (native_authorized_backingP legal call).1)
      (by simp [Layered.Stateful.TermsBackingKept]) recordLegal recorded
  obtain ⟨extend, rewind, core, frame⟩ := recorded_core_frame phys post kept
  refine ⟨?_, ?_, physStore, ⟨world, Layered.Nbe.Physical.Ghost.init, storeInv, ?_⟩, ?_, ?_⟩
  · rw [shape]
    exact extend
  · rw [shape]
    exact rewind
  · intro _ kn known
    have same := Result.ok_injective (known.symm.trans postKnown)
    subst kn
    exact Layered.Nbe.WorldExtends.refl _
  · rw [shape]
    exact { core with }
  · rw [shape]
    refine { frame with extending := ?_ }
    intro img base
    obtain ⟨witness⟩ := frame.extending img base
    exact ⟨{ witness with }⟩


/-- The generated recording prefix establishes the split at a neutral block input. -/
theorem package_store_split_runP {s₁ s : parse.Input} {g : RepGhost} {modelRows : List Model.Row}
    {checks : nbe.Store} {rows : U32 → Option env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepStoreCore s₁ rows) (unpoisoned : s₁.transaction_failed = false)
    (forward : ∀ r ∈ modelRows, ∃ h raw, rows h = some raw ∧ DenotesRow s₁ raw r)
    (marks : BlockMarksReads s₁ g) (caches : RepCachesFailed s₁)
    (envOK : EnvOK s₁.t s₁.env s₁.context rows) (cached : CachedContextOK s₁)
    (closed : DeclsClosed s₁.t s₁.env)
    (package : HolderOK s₁.t s₁.env s₁.package_verdicts.1 s₁.package_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    PackageStoreSplit g modelRows rows s₁ s checks := by
  obtain ⟨_, empty, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ := take_package_store_fieldsP legal run
  obtain ⟨-, -, -, known, record, holder⟩ :=
    take_package_store_frameP phys.terms.store phys.terms.levels phys.terms.inst
      envOK phys.keys.tables.2.1.base cached closed package caches.baseHolder legal run
  obtain ⟨grow, rewind, store, storeInv, out, packed⟩ :=
    package_store_packed_backingP phys envOK cached closed package caches.baseHolder legal run
  have nextCache : RepCachesFailed s := by
    refine ⟨?_, ?_⟩
    · rw [shape]
      exact caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
        (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
    · rw [shape]
      exact caches.constant
  have core : NeutralFailCore s₁ s g modelRows := by
    refine ⟨?_, grow, ⟨rows, out, ?_⟩, nextCache, ?_, ?_, ?_⟩
    · rw [shape]
      exact unpoisoned
    · intro r hr
      obtain ⟨h, raw, present, den⟩ := forward r hr
      exact ⟨h, raw, present, den.mono grow⟩
    · rw [shape]
      exact ⟨marks.holders, marks.savedUndo, marks.journaled, marks.readers,
        marks.transaction, marks.depUndo, marks.outermost⟩
    · rw [shape]
      exact ⟨rfl, rfl⟩
    · rw [shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨empty, shape⟩, known, record, holder, package_store_tagP run, rewind, store, storeInv, core, packed⟩

/-- The literal walk carries the receipt of `string_support_receipt_lit`. -/
theorem check_string_walk_lit (s : parse.Input) (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_string_literals_loop todo s seen = .ok out →
        litOut out = { s with string_package := (litOut out).string_package } ∧
          ((litOut out).string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen out h
  have receipt {r out} (hr : parse.Input.string_literal_support s = .ok (r, out)) :=
    string_support_receipt_lit tables cached hr
  unwind h using [receipt]
  all_goals first
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact ⟨rfl, cached⟩)
    | (cases Result.ok_injective h; assumption)

/-- A `check_string_literals` run changes only the string-package flag, and a set flag certifies that the fixed
literal names are spelled in the entry environment. -/
theorem check_string_literals_lit {s out : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (run : s.check_string_literals root = .ok (r, out)) :
    out = { s with string_package := out.string_package } ∧
      (out.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  unfold parse.Input.check_string_literals at run
  by_cases hsp : s.string_package = true
  · rw [ite_eq_left hsp] at run
    cases Result.ok_injective run
    exact ⟨rfl, cached⟩
  · rw [ite_eq_right (by simpa using hsp)] at run
    obtain ⟨seen, _, run⟩ := bind_eq_ok run
    obtain ⟨y, _, run⟩ := bind_eq_ok run
    obtain ⟨lo, loopRun, run⟩ := bind_eq_ok run
    have walk := check_string_walk_lit s tables cached _ _ lo loopRun
    cases lo with
    | inl i =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨walk.1, walk.2⟩
    | inr p =>
      obtain ⟨r', o'⟩ := p
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨walk.1, walk.2⟩

/-- The literal loop changes only the string-package flag, and a set flag certifies that the fixed literal
names are spelled in the entry environment. -/
theorem check_block_literals_loop0_lit {core : parse.Input}
    (tables : NameTablesOK core.env) :
    ∀ iter (input : parse.Input) s,
      inductive.check_block_literals_loop0 iter input = Result.ok s →
      input.env = core.env →
      (input.string_package = true → ∀ nm ∈ strLitNames, Spelled core.env nm) →
      litOut s = { input with string_package := (litOut s).string_package } ∧
      ((litOut s).string_package = true → ∀ nm ∈ strLitNames, Spelled core.env nm) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h henv hcached
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    exact ⟨rfl, hcached⟩
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_lit (s := input) (henv.symm ▸ tables)
      (fun (hh : input.string_package = true) => henv.symm ▸ hcached hh) hcs
    cases r with
    | Ok _ =>
      have henv1 : input1.env = core.env := by rw [hf.1]; exact henv
      have hrec := ih iter1 input1 s h2 henv1 (fun hh => henv ▸ hf.2 hh)
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, hf.1]
    | Err _ =>
      cases Result.ok_injective h2
      refine ⟨hf.1, fun hh => henv ▸ hf.2 hh⟩

/-- `inductive.check_block_literals` at `.Generated` changes only the string-package flag, and a set flag
certifies that the fixed literal names are spelled in the entry environment. -/
theorem check_block_literals_lit {s s' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
      (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  unfold inductive.check_block_literals at hcall
  unwind hcall
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
       exact check_block_literals_loop0_lit (core := s) tables _ s _ ‹_› rfl cached)

/-- A `.Generated` `check_block_literals` call that returns keeps the literal admission: it changes only the
string-package flag, and a flipped flag certifies the literal names. -/
theorem check_block_literals_litAdmission {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepStoreCore s rows) (hadm : Layered.Session.LiteralAdmission s)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    Layered.Session.LiteralAdmission s' := by
  obtain ⟨sp, hsp⟩ := check_block_literals_spk hcall
  have lit := check_block_literals_lit hp.keys.tables hadm.cached hcall
  refine ⟨fun hf nm hmem => ?_, fun root nm hdep hlt => ?_⟩
  · rw [hsp]
    exact lit.2 hf nm hmem
  · rw [hsp] at hdep hlt ⊢
    exact hadm.memo root nm hdep hlt

open Leap.Host.Occurrence Leap.Host.Accessors in
private theorem check_string_literals_src_of_fields {inp input input1 : parse.Input}
    {rows : U32 → Option env.Decl} {d : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore inp rows) (hv : BlockViewReads inp)
    (ht : input.t = inp.t) (henv : input.env = inp.env) (hvw : input.views = inp.views)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (clRun : (Twin.Body.Kernel.parse.Input.check_string_literals input d).eval
      (Twin.Body.Kernel.parse.Input.check_string_literals input d).entry q = Result.ok ((r, input1), rest)) :
    input.check_string_literals d = Result.ok (r, input1) := by
  have hpk : ArenaWF input.t.scope.packed := by rw [ht]; exact hp.terms.store.terms.store.packed
  have hex : ArenaWF input.t.scope.extra := by rw [ht]; exact hp.terms.store.terms.store.extra
  have hla : ArenaWF input.t.scope.level_args := by rw [ht]; exact hp.terms.store.terms.store.level_args
  have hlv : ArenaWF input.t.u.levels := by rw [ht]; exact hp.terms.store.terms.levelsWF
  have hnm : ArenaWF input.env.names := by rw [henv]; exact hp.keys.tables.1
  have hnm' : input.env.name_map = inp.env.name_map := by rw [henv]
  have hdc' : input.env.decls = inp.env.decls := by rw [henv]
  have hnmM : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    rw [hnm']; exact hp.nameMap
  have hdcM : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    rw [hdc']; exact hp.declMap
  have hcl : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures := by
    rw [hvw]; exact hv.closures
  exact parse.Input.check_string_literals_src hpk hex hla hlv hnm hnmM hdcM hcl legal clRun

open Leap.Host.Occurrence Leap.Host.Accessors in
theorem check_block_literals_loop0_src {inp : parse.Input} {rows : U32 → Option env.Decl}
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_literals.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_literals.closure_1)}
    {out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore inp rows) (hv : BlockViewReads inp)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.check_block_literals_loop0 iter inp).eval
      (Twin.Body.Kernel.inductive.check_block_literals_loop0 iter inp).entry q = Result.ok (out, rest)) :
    inductive.check_block_literals_loop0 iter inp = Result.ok out := by
  rw [Twin.Body.Kernel.inductive.check_block_literals_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_literals.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_literals.closure_1)
        × parse.Input)
      (cursor : Cursor pureSignature)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))
      (tail : Cursor pureSignature) :=
    (∃ pre, cursor = pre ++ tail) ∧ (p.2.t = inp.t → p.2.env = inp.env → p.2.views = inp.views →
      AllReplies (LegalReply pureClosures o) cursor →
        inductive.check_block_literals_loop0 p.1 p.2 = Result.ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, inp) q out rest run).2 rfl rfl rfl legal
  intro _ ⟨iter, input⟩ calls ih cursor out tail run
  refine ⟨member_prefix (fun i a b c d run => (ih i a b c d run).1) _ _ run, ?_⟩
  intro ht henv hvw legal
  rw [inductive.check_block_literals_loop0.eq_def]
  obtain ⟨⟨o, iter1⟩, nextRun, run⟩ := bind_lift_ok run
  rw [nextRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    exact (MBody.evalWith_lift_ok run).1
  | some d =>
    dsimp only
    obtain ⟨⟨r, input1⟩, midB, bodyRun, run⟩ := Occurrence.MBody.evalWith_bind_ok run
    have clRun := Occurrence.MBody.evalWith_ofBody_ok bodyRun
    have srcEq := check_string_literals_src_of_fields hp hv ht henv hvw legal clRun
    obtain ⟨uB, preB⟩ := body_prefix _ _ clRun
    have legalB := allReplies_suffix (preB ▸ legal)
    rw [srcEq, bind_ok]
    cases r with
    | Ok u =>
      obtain ⟨sp, hsp⟩ := check_string_literals_spk srcEq
      have ht1 : input1.t = inp.t := by rw [hsp]; exact ht
      have henv1 : input1.env = inp.env := by rw [hsp]; exact henv
      have hvw1 : input1.views = inp.views := by rw [hsp]; exact hvw
      exact (ih () (iter1, input1) _ _ _ (Occurrence.MBody.evalWith_call_ok run)).2 ht1 henv1 hvw1 legalB
    | Err e =>
      exact (MBody.evalWith_lift_ok run).1

open Leap.Host.Occurrence Leap.Host.Accessors in
theorem check_block_literals_src {inp s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore inp rows) (hv : BlockViewReads inp)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.check_block_literals inp inds ctors .Generated).eval
      (Twin.Body.Kernel.inductive.check_block_literals inp inds ctors .Generated).entry q = Result.ok ((r, s'), rest)) :
    inductive.check_block_literals inp inds ctors .Generated = Result.ok (r, s') := by
  rw [Twin.Body.Kernel.inductive.check_block_literals.eq_body] at run
  obtain ⟨iter1, run1, run⟩ := body_bind_lift_ok run
  obtain ⟨m, run2, run⟩ := body_bind_lift_ok run
  obtain ⟨iter2, run3, run⟩ := body_bind_lift_ok run
  obtain ⟨m1, run4, run⟩ := body_bind_lift_ok run
  obtain ⟨iter3, run5, run⟩ := body_bind_lift_ok run
  obtain ⟨lo, midL, loopRun, run⟩ := body_bind_ok run
  have loopSrc := check_block_literals_loop0_src hp hv legal loopRun
  rw [inductive.check_block_literals.eq_def, run1, bind_ok, run2, bind_ok, run3, bind_ok,
    run4, bind_ok, run5, bind_ok, loopSrc, bind_ok]
  cases lo with
  | inl input1 =>
    dsimp only
    obtain ⟨h1, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rfl
  | inr p =>
    dsimp only
    obtain ⟨h1, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rfl

/-- S0 literal check on the generated run (`inductive.rs:838-853`, `.Generated`): a run on a legal cursor is
the source call for the same result and input (so it changes only the string-package flag,
`check_block_literals_spk`), and an accepting run keeps the literal admission of its input. The common core and the
view reads supply the guarded backing of the row T transfer of `check_string_literals`; on a false-to-true flag change the
common core's key tables and the flag receipt certify the literal names. -/
theorem check_block_literals_runP {s s' : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {rows : U32 → Option env.Decl} {o : Option InputId} {q : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepStoreCore s rows) (hviews : BlockViewReads s)
    (hadm : Layered.Session.LiteralAdmission s)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block_literals s inds ctors .Generated) q = .ok (r, s')) :
    inductive.check_block_literals s inds ctors .Generated = .ok (r, s') ∧
      (r = .Ok () → Layered.Session.LiteralAdmission s') := by
  obtain ⟨rest, hrun'⟩ := of_bodyAt hrun
  have hsrc := check_block_literals_src hp hviews hq hrun'
  exact ⟨hsrc, fun _ => check_block_literals_litAdmission hp hadm hsrc⟩

end Layered.Stateful

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Host.Accessors
open Leap.Refinement.Terms
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check Layered.Stateful

set_option hygiene false in
/-- Close a `validate_all` iteration from the validated input `X`, given its reads `namesX`, `nameMapX`, `declMapX`,
`tstoreX`, `tlevelsX`, `tinstX`, `tmapX`, `envX` and `viewsX`: read the context, validate the row
against the reserved signatures, and either stop with the refusal or continue the walk on the updated terms. -/
local macro "validate_all_tail " X:term:max legalX:ident : tactic => `(tactic| (
  obtain ⟨context, ctxRun, run0⟩ := bind_lift_ok run0
  refine (?_ : Aeneas.Std.bind (parse.views.Input.context $X) _ = _)
  rw [ctxRun, bind_ok]
  obtain ⟨c, cRun, run0⟩ := bind_lift_ok run0
  rw [cRun, bind_ok]
  obtain ⟨d2, d2Run, run0⟩ := bind_lift_ok run0
  obtain rfl : d = d2 := Result.ok_injective (dRun.symm.trans d2Run)
  rw [bind_ok]
  obtain ⟨⟨r2, t'⟩, mid5, valRun, run0⟩ := bind_body_ok run0
  have valSrc := builtins.validate_flat_src namesX nameMapX declMapX tstoreX.terms.store tlevelsX tmapX
    $legalX valRun
  obtain ⟨_, cut5⟩ := body_prefix _ _ valRun
  have legal5 := allReplies_suffix (cut5 ▸ $legalX)
  rw [valSrc, bind_ok]
  cases r2 with
  | Err _ => exact (MBody.evalWith_lift_ok run0).1
  | Ok _ =>
    obtain ⟨storeY, levelsY, instY, -⟩ := Layered.Check.builtins_validate_priv_ext tstoreX tlevelsX tinstX valSrc
    exact ih () _ _ _ _ (MBody.evalWith_call_ok run0) envX viewsX storeY levelsY instY
      (fun fm flat => tmapX fm ((Layered.Session.validate_mapKeep valSrc).symm.trans flat)) legal5))

private theorem validate_all_missing_src {c : inductive.validate_all.closure} {u : Unit} {msg : String}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF c.1.names) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        c u).eval
      (Twin.Body.Kernel.inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        c u).entry q = .ok (msg, rest)) :
    inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once c u = .ok msg := by
  rw [Twin.Body.Kernel.inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once.eq_body]
    at run
  unfold inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
  obtain ⟨ev, n⟩ := c
  obtain ⟨arena, arenaRun, run⟩ := body_bind_lift_ok run
  have arenaEq : arena = ev.names := (Result.ok_injective arenaRun).symm
  subst arena
  obtain ⟨i, castRun, run⟩ := body_bind_lift_ok run
  obtain ⟨text, _, textRun, run⟩ := body_bind_ok run
  have sourceText : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names i = .ok text :=
    arena_index_transfer .ArcStr names.base legal textRun
  refine (?_ : Aeneas.Std.bind (env.Environment.impl.names ev) _ = _)
  rw [arenaRun, bind_ok, castRun, bind_ok, sourceText, bind_ok]
  exact (body_lift_ok run).1

/-- The reads of `validate_all` at a loop state: the term store of the state, and the table, name map and views of
the entry, which the walk keeps. -/
private theorem validate_rules_src {s : parse.Input} {rows : U32 → Option env.Decl}
    {o : Option InputId} (store : RepStoreCore s rows)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    {iter : core.slice.iter.Iter env.Rule} {input : parse.Input} {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global} {n1 : U32} {decl : alloc.sync.Arc env.Decl}
    {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool} {i4 i5 : U32} {v : alloc.vec.Vec U32}
    {i6 : U32} {b1 b2 : Bool} {o' : Option (alloc.sync.Arc env.Identity)} {q rest : Cursor pureSignature}
    {res : parse.Input ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (envEq : input.env = s.env) (viewsEq : input.views = s.views)
    (scope : TermStoreWF input.t.scope) (levels : ArenaWF input.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5
        v i6 b1 b2 o').eval
      (Twin.Body.Kernel.inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5
        v i6 b1 b2 o').entry q = .ok (res, rest)) :
    inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o' =
      .ok res := by
  rw [Twin.Body.Kernel.inductive.validate_all_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.slice.iter.Iter env.Rule × parse.Input × U32 × std.collections.hash.set.IntoIter U32 alloc.alloc.Global ×
        U32 × alloc.sync.Arc env.Decl × Usize × Usize × Usize × Usize × alloc.vec.Vec env.Rule × Bool × U32 × U32 ×
        alloc.vec.Vec U32 × U32 × Bool × Bool × Option (alloc.sync.Arc env.Identity))
      (q : Cursor pureSignature)
      (w : parse.Input ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))
      (_ : Cursor pureSignature) =>
      p.2.1.env = s.env → p.2.1.views = s.views → TermStoreWF p.2.1.t.scope → ArenaWF p.2.1.t.u.levels →
      AllReplies (LegalReply pureClosures o) q →
      match p with
      | (it, inp, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18) =>
        inductive.validate_all_loop0_loop0 it inp a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =
          .ok w)
    _ ?_ () _ q res rest run envEq viewsEq scope levels legal
  intro _ ⟨it, inp, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
    callCore ih cursor w tail run0 env0 views0 scope0 levels0 legal0
  dsimp only at env0 views0 scope0 levels0 run0 ⊢
  rw [inductive.validate_all_loop0_loop0]
  obtain ⟨⟨next, it1⟩, nextRun, run0⟩ := bind_lift_ok run0
  rw [nextRun, bind_ok]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run0).1
  | some rule =>
    obtain ⟨⟨r1, inp1⟩, mid, depRun, run0⟩ := bind_body_ok run0
    have depSrc := parse.Input.check_dependencies_src scope0.packed scope0.extra scope0.level_args levels0
      (env0 ▸ store.keys.tables.1) (env0 ▸ store.nameMap) (env0 ▸ store.declMap)
      (views0 ▸ closures) legal0 depRun
    obtain ⟨_, cut⟩ := body_prefix _ _ depRun
    have legal1 := allReplies_suffix (cut ▸ legal0)
    refine (?_ : Aeneas.Std.bind (parse.Input.check_dependencies inp rule.rhs) _ = _)
    rw [depSrc, bind_ok]
    obtain ⟨sameEnv, sameT, -⟩ := Layered.Check.check_dependencies_frame depSrc
    have sameViews := Layered.Check.check_dependencies_views depSrc
    cases r1 with
    | Err _ => exact (MBody.evalWith_lift_ok run0).1
    | Ok _ =>
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run0) (sameEnv.trans env0) (sameViews.trans views0)
        (sameT ▸ scope0) (sameT ▸ levels0) legal1

/-- `inductive.validate_all` (`inductive.rs:1038-1055`): a returning legal twin run is the source's result. Each used
row is looked up, the dependencies of its type and of every rule right-hand side are walked, and the row is validated
against the reserved signatures on the updated input. -/
theorem inductive.validate_all_src {s out : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : RepStoreCore s rows)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.validate_all s used).eval
      (Twin.Body.Kernel.inductive.validate_all s used).entry q = .ok ((r, out), rest)) :
    inductive.validate_all s used = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.validate_all.eq_body] at run
  unfold inductive.validate_all
  obtain ⟨iter, start, run⟩ := body_bind_lift_ok run
  rw [start, bind_ok]
  rw [Twin.Body.Kernel.inductive.validate_all_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : std.collections.hash.set.IntoIter U32 alloc.alloc.Global × parse.Input)
      (q : Cursor pureSignature) w (_ : Cursor pureSignature) =>
      p.2.env = s.env → p.2.views = s.views → Layered.Terms.StoreOK p.2.t.u.levels p.2.t.scope →
      Leap.Refinement.Levels.LevelArenaWF p.2.t.u.levels →
      InstOK p.2.t →
      (∀ fm, p.2.t.u.map.base.flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures o) q →
      inductive.validate_all_loop0 p.1 p.2 = .ok w)
    _ ?_ () (iter, s) q (r, out) rest run rfl rfl store.terms.store store.terms.levels store.terms.inst
    store.levelMap legal
  intro _ ⟨it, inp⟩ callCore ih cursor w tail run0 env0 views0 tstore0 tlevels0 tinst0 tmap0 legal0
  dsimp only at env0 views0 tstore0 tlevels0 tinst0 tmap0 run0 ⊢
  rw [inductive.validate_all_loop0]
  obtain ⟨⟨next, it1⟩, nextRun, run0⟩ := bind_lift_ok run0
  rw [nextRun, bind_ok]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run0).1
  | some n =>
    obtain ⟨m, declsRun, run0⟩ := bind_lift_ok run0
    have declsEq : m = alloc.sync.Arc.deref inp.env.decls := by
      unfold env.Environment.impl.decls at declsRun
      exact (Result.ok_injective declsRun).symm
    subst declsEq
    refine (?_ : Aeneas.Std.bind (env.Environment.impl.decls inp.env) _ = _)
    rw [declsRun, bind_ok]
    obtain ⟨found, mid, getRun, run0⟩ := bind_body_ok run0
    have declMap : ∀ fm, (alloc.sync.Arc.deref inp.env.decls).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      env0 ▸ store.declMap
    have namesWF : ArenaWF inp.env.names := env0 ▸ store.keys.tables.1
    have getSrc := Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl declMap legal0 getRun
    obtain ⟨_, cut⟩ := body_prefix _ _ getRun
    have legal1 := allReplies_suffix (cut ▸ legal0)
    rw [getSrc, bind_ok]
    obtain ⟨answer, mid1, answerRun, run0⟩ := MBody.evalWith_bind_ok run0
    cases found with
    | none =>
      obtain ⟨msg, mid2, msgRun, answerRun⟩ := bind_body_ok answerRun
      have msgSrc := validate_all_missing_src namesWF legal1 msgRun
      obtain ⟨answerEq, -⟩ := MBody.evalWith_lift_ok answerRun
      cases Result.ok_injective answerEq
      have orElse : core.option.Option.ok_or_else
          inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString
          (none : Option (alloc.sync.Arc env.Decl)) (inp.env, n) = .ok (.Err msg) := by
        change Aeneas.Std.bind
          (inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once (inp.env, n) ())
          (fun e => Result.ok (core.result.Result.Err e)) = _
        rw [msgSrc, bind_ok]
      rw [orElse, bind_ok]
      exact (MBody.evalWith_lift_ok run0).1
    | some val =>
      obtain ⟨answerEq, rfl⟩ := MBody.evalWith_lift_ok answerRun
      cases Result.ok_injective answerEq
      have orElse : core.option.Option.ok_or_else
          inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString (some val) (inp.env, n) =
          .ok (.Ok val) := rfl
      rw [orElse, bind_ok]
      obtain ⟨decl1, cloneRun, run0⟩ := bind_lift_ok run0
      refine (?_ : Aeneas.Std.bind (lift (alloc.sync.Arc.clone val)) _ = _)
      rw [cloneRun, bind_ok]
      obtain ⟨d, dRun, run0⟩ := bind_lift_ok run0
      rw [dRun, bind_ok]
      obtain ⟨⟨r1, inp1⟩, mid3, depRun, run0⟩ := bind_body_ok run0
      have depSrc := parse.Input.check_dependencies_src tstore0.terms.store.packed tstore0.terms.store.extra
        tstore0.terms.store.level_args tlevels0.mem namesWF (env0 ▸ store.nameMap) declMap
        (views0 ▸ closures) legal1 depRun
      obtain ⟨_, cut3⟩ := body_prefix _ _ depRun
      have legal3 := allReplies_suffix (cut3 ▸ legal1)
      obtain ⟨env1, t1, -⟩ := Layered.Check.check_dependencies_frame depSrc
      have views1 := Layered.Check.check_dependencies_views depSrc
      rw [depSrc, bind_ok]
      cases r1 with
      | Err _ => exact (MBody.evalWith_lift_ok run0).1
      | Ok _ =>
      obtain ⟨d1, d1Run, run0⟩ := bind_lift_ok run0
      obtain rfl : d = d1 := Result.ok_injective (dRun.symm.trans d1Run)
      refine (?_ : Aeneas.Std.bind (Result.ok d) _ = _)
      rw [bind_ok]
      obtain ⟨sv, mid4, kindRun, run0⟩ := MBody.evalWith_bind_ok run0
      generalize d.kind = kd at kindRun ⊢
      have envX : inp1.env = s.env := env1.trans env0
      have viewsX : inp1.views = s.views := views1.trans views0
      have tX : inp1.t = inp.t := t1
      have namesX : ArenaWF inp1.env.names := envX ▸ store.keys.tables.1
      have nameMapX : Layered.Stateful.EvalPollSim.NameMapFlatOK inp1.env := envX ▸ store.nameMap
      have declMapX : ∀ fm, (alloc.sync.Arc.deref inp1.env.decls).flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
        envX ▸ store.declMap
      have tstoreX : Layered.Terms.StoreOK inp1.t.u.levels inp1.t.scope := tX ▸ tstore0
      have tlevelsX : Leap.Refinement.Levels.LevelArenaWF inp1.t.u.levels := tX ▸ tlevels0
      have tinstX : InstOK inp1.t := tX ▸ tinst0
      have tmapX : ∀ fm, inp1.t.u.map.base.flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := tX ▸ tmap0
      clear tX
      split
      · rename_i i i1 i2 i3 rules b i4
        obtain ⟨iter2, iterRun, kindRun⟩ := bind_lift_ok kindRun
        obtain ⟨s1, mid6, innerRun, kindRun⟩ := bind_body_ok kindRun
        have innerSrc := validate_rules_src store closures (env1.trans env0) (views1.trans views0)
          (t1 ▸ tstore0.terms.store) (t1 ▸ tlevels0.mem) legal3 innerRun
        obtain ⟨_, cut6⟩ := body_prefix _ _ innerRun
        have legal6 := allReplies_suffix (cut6 ▸ legal3)
        obtain ⟨svEq, rfl⟩ := MBody.evalWith_lift_ok kindRun
        refine (?_ : Aeneas.Std.bind (Aeneas.Std.bind
          (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global rules) _) _ = _)
        rw [iterRun, bind_ok, innerSrc, bind_ok]
        cases s1 with
        | inr pr =>
          obtain rfl : Sum.inr pr = sv := Result.ok_injective svEq
          refine (?_ : Aeneas.Std.bind (Result.ok (Sum.inr pr)) _ = _)
          rw [bind_ok]
          exact (MBody.evalWith_lift_ok run0).1
        | inl i5 =>
          obtain rfl : Sum.inl (i5, it1) = sv := Result.ok_injective svEq
          obtain ⟨env5, t5, -, views5, -⟩ := (Layered.Check.validate_rules_frame _ _ _ innerSrc).1 _ rfl
          refine (?_ : Aeneas.Std.bind (Result.ok (Sum.inl (i5, it1))) _ = _)
          rw [bind_ok]
          have envX : i5.env = s.env := env5.trans (env1.trans env0)
          have viewsX : i5.views = s.views := views5.trans (views1.trans views0)
          have tX : i5.t = inp.t := t5.trans t1
          have namesX : ArenaWF i5.env.names := envX ▸ store.keys.tables.1
          have nameMapX : Layered.Stateful.EvalPollSim.NameMapFlatOK i5.env := envX ▸ store.nameMap
          have declMapX : ∀ fm, (alloc.sync.Arc.deref i5.env.decls).flat = some fm →
              FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
            envX ▸ store.declMap
          have tstoreX : Layered.Terms.StoreOK i5.t.u.levels i5.t.scope := tX ▸ tstore0
          have tlevelsX : Leap.Refinement.Levels.LevelArenaWF i5.t.u.levels := tX ▸ tlevels0
          have tinstX : InstOK i5.t := tX ▸ tinst0
          have tmapX : ∀ fm, i5.t.u.map.base.flat = some fm →
              FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := tX ▸ tmap0
          validate_all_tail i5 legal6
      · rename_i notRecursor
        obtain ⟨rfl, rfl⟩ : sv = Sum.inl (inp1, it1) ∧ mid3 = mid4 := by
          cases kd
          case Recursor => exact (notRecursor _ _ _ _ _ _ _ rfl).elim
          all_goals
            obtain ⟨svEq, rest⟩ := MBody.evalWith_lift_ok kindRun
            exact ⟨(Result.ok_injective svEq).symm, rest.symm⟩
        rw [bind_ok]
        validate_all_tail inp1 legal3

end Leap.Host.Transfer
