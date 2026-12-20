import Layered.Stateful.PackedPhys
import Layered.Stateful.CallFrames
import Layered.Check.ModuleTermReads
import Layered.Check.EnvInsert
import Layered.Terms.Hints
import Layered.Session.Declare

/-! Term growth and node construction preserve the common storage facts and the packed frame. -/

set_option autoImplicit false

open KernelModel
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Shared handle/name well-formedness bundles for `inductive.{Ind,Ctor,Nested}` -/

/-- Expression and level handles of an `inductive.Ind` lie in range of `t`. -/
def IndHandlesIn (t : term.Terms) (ind : inductive.Ind) : Prop :=
  DeclHandlesIn t ind.d

/-- Name handles of an `inductive.Ind` (including `ctors` and `all`) lie below `nLen`. -/
def IndNamesIn (nLen : Nat) (ind : inductive.Ind) : Prop :=
  DeclNamesIn nLen ind.d ∧
  (∀ c ∈ ind.ctors.val, c.val < nLen) ∧
  (∀ a ∈ ind.all.val, a.val < nLen)

/-- Expression and level handles of an `inductive.Ctor` lie in range of `t`. -/
def CtorHandlesIn (t : term.Terms) (c : inductive.Ctor) : Prop :=
  DeclHandlesIn t c.d

/-- Name handles of an `inductive.Ctor` (including `induct`) lie below `nLen`. -/
def CtorNamesIn (nLen : Nat) (c : inductive.Ctor) : Prop :=
  DeclNamesIn nLen c.d ∧ c.induct.val < nLen

/-- Name-blind term/level well-formedness of an `inductive.Nested` state against `t`.
Holds for both ordinary nested discovery (`local_names = none`) and zero-rank template runs
(`local_names = some _`) where synthetic auxiliary names sit outside `env.names`. -/
structure NestedTermsWF (nst : inductive.Nested) (t : term.Terms) : Prop where
  locals : LocalsIn nst.locals t.scope
  params : ∀ p ∈ nst.params.val, p.val < termLen t.scope
  levels : ∀ l ∈ nst.levels.val, l.val < arenaLen t.u.levels
  inds : ∀ ind ∈ nst.inds.val, IndHandlesIn t ind
  ctors : ∀ c ∈ nst.ctors.val, CtorHandlesIn t c
  mapping : ∀ p ∈ nst.mapping.val, p.2.val < termLen t.scope
  groups : ∀ g ∈ nst.groups.val, g.val ≤ nst.mapping.val.length
  replaced : ∀ p ∈ nst.replaced.contents.entries,
    p.1.val < termLen t.scope ∧ p.2.val < termLen t.scope

/-- Extending the terms with their backing kept transports the common read facts. -/
theorem RepStoreCore.of_terms_growth {s : parse.Input} {t : term.Terms}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (terms : TermsPhysOK t) (names : TermNamesIn t s.env.names)
    (termPrefix : TermsPrefix s.t t) (backing : TermsBackingKept s.t t)
    (levelMap : t.u.map.base.flat = s.t.u.map.base.flat) :
    RepStoreCore { s with t } rows := by
  have kept : EnvBackingKept s.env s.env := by simp [EnvBackingKept]
  exact {
    envRows := core.envRows
    keys := core.keys
    terms := terms
    termNames := names
    envNames := core.envNames
    envHandles := envHandlesIn_mono_terms core.terms.store.terms.store terms.store.terms.store
      core.terms.levels.mem terms.levels.mem core.envHandles termPrefix
    quotValid := core.quotValid
    unleased := Unleased.of_backing core.unleased kept backing
    compactNone := core.compactNone
    depsTail := core.depsTail
    hintBasesUnpacked := backing.hintBasesUnpacked core.hintBasesUnpacked
    declMap := core.declMap
    nameMap := core.nameMap
    nameIntern := core.nameIntern
    levelMap := fun map flat => core.levelMap map (levelMap.symm.trans flat)
  }

private theorem arenaCell_of_extension_read {T : Type} [ArenaRecord T]
    {a b : verified_arena.Arena T} (wf : ArenaWF a) (extend : ArenaExtends a b)
    {i : Nat} {x : T} (inBase : i < arenaLen a) (read : arenaCell b i = some x) :
    arenaCell a i = some x := by
  obtain ⟨y, original⟩ := wf.cells i inBase
  rw [extend i y original] at read
  cases Option.some.inj read
  exact original

/-- Extending the arenas and retaining the flat declaration base preserves the base image witness. -/
theorem extendingBase_of_arena_growth {s s' : parse.Input} {img : alloc.sync.Arc flat.Image}
    (ht : TermStoreWF s.t.scope) (ht' : TermStoreWF s'.t.scope)
    (nodes : TermArenasExtend s.t.scope s'.t.scope)
    (levels : ArenaExtends s.t.u.levels s'.t.u.levels)
    (displays : ArenaExtends s.env.names s'.env.names)
    (keys : ArenaExtends s.env.name_keys s'.env.name_keys)
    (levelsLe : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels)
    (namesLe : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (decls : s'.env.decls.flat = s.env.decls.flat)
    (old : ExtendingBaseOK s img) : ExtendingBaseOK s' img := by
  obtain ⟨old⟩ := old
  refine ⟨{
    all := old.all
    baseFmt := old.baseFmt
    baseDir := old.baseDir
    baseV := old.baseV
    loaded := old.loaded
    decoded := old.decoded
    derived := old.derived
    tables := old.tables
    packedLe := old.packedLe.trans (arenaLen_le_of_extends ht.packed ht'.packed nodes.packed)
    extraLe := old.extraLe.trans (arenaLen_le_of_extends ht.extra ht'.extra nodes.extra)
    levelArgsLe := old.levelArgsLe.trans (arenaLen_le_of_extends ht.level_args ht'.level_args nodes.level_args)
    wideMasksLe := old.wideMasksLe.trans (arenaLen_le_of_extends ht.wide_masks ht'.wide_masks nodes.wide_masks)
    natsLe := old.natsLe.trans (arenaLen_le_of_extends ht.nats ht'.nats nodes.nats)
    strsLe := old.strsLe.trans (arenaLen_le_of_extends ht.strs ht'.strs nodes.strs)
    levelsLe := old.levelsLe.trans levelsLe
    namesLe := old.namesLe.trans namesLe
    prefixKeys := ?_
    prefixDisplay := ?_
    prefixLevels := ?_
    prefixNodes := ?_
    prefixPacked := ?_
    prefixExtra := ?_
    prefixLevelArgs := ?_
    prefixWideMasks := ?_
    prefixNats := ?_
    prefixStrs := ?_
    declsFlat := by rw [decls]; exact old.declsFlat }⟩
  · intro i inImage
    obtain ⟨key, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixKeys i inImage)
    rw [keys i key read]
    exact equal
  · intro i inImage
    obtain ⟨display, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixDisplay i inImage)
    rw [displays i display read]
    exact equal
  · intro i inImage
    obtain ⟨level, read, equal⟩ := Option.map_eq_some_iff.mp (old.prefixLevels i inImage)
    rw [levels i level read]
    exact congrArg some equal
  · intro i inImage
    obtain ⟨node, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixNodes i inImage)
    rw [nodes.cells i node read]
    exact equal
  · intro i bound p raw read bits
    exact old.prefixPacked i bound p raw
      (arenaCell_of_extension_read ht.packed nodes.packed (bound.trans_le old.packedLe) read) bits
  · intro i bound p read
    exact old.prefixExtra i bound p
      (arenaCell_of_extension_read ht.extra nodes.extra (bound.trans_le old.extraLe) read)
  · intro i bound p read
    exact old.prefixLevelArgs i bound p
      (arenaCell_of_extension_read ht.level_args nodes.level_args (bound.trans_le old.levelArgsLe) read)
  · intro i bound p read
    exact old.prefixWideMasks i bound p
      (arenaCell_of_extension_read ht.wide_masks nodes.wide_masks (bound.trans_le old.wideMasksLe) read)
  · intro i bound p read
    exact old.prefixNats i bound p
      (arenaCell_of_extension_read ht.nats nodes.nats (bound.trans_le old.natsLe) read)
  · intro i bound p read
    exact old.prefixStrs i bound p
      (arenaCell_of_extension_read ht.strs nodes.strs (bound.trans_le old.strsLe) read)

/-- Changing only the declaration table over the same flat base keeps the arenas and the packed storage. -/
theorem BlockPackedFrame.of_decl_table {inp inp' : parse.Input} (wf : TermStoreWF inp.t.scope)
    (termsEq : inp'.t = inp.t) (names : inp'.env.names = inp.env.names)
    (nameKeys : inp'.env.name_keys = inp.env.name_keys) (nameMap : inp'.env.name_map = inp.env.name_map)
    (intern : inp'.env.name_intern = inp.env.name_intern) (declFlat : inp'.env.decls.flat = inp.env.decls.flat) :
    ArenasExtend inp inp' ∧ BlockPackedFrame inp inp' := by
  have grow : ArenasExtend inp inp' := by
    refine ⟨termsEq.symm ▸ Check.TermsPrefix.refl inp.t, ⟨by rw [names], by rw [nameKeys]⟩, ?_⟩
    rw [termsEq, names, nameKeys]
    exact (ArenasExtend.refl inp).2.2
  have same := BlockPackedFrame.refl inp
  refine ⟨grow, termsEq.symm ▸ same.terms, termsEq.symm ▸ same.termBases, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [names], by rw [nameKeys], by rw [nameMap], by rw [intern], declFlat⟩
  · rw [termsEq]; exact id
  · unfold DisplaysUtf8
    rw [names]
    exact id
  · rw [termsEq, names]; exact id
  · rw [termsEq]; exact id
  · intro img
    exact extendingBase_of_arena_growth wf (termsEq.symm ▸ wf)
      grow.2.2.1 grow.2.2.2.1 grow.2.2.2.2.1 grow.2.2.2.2.2
      (by rw [termsEq]) (by rw [names]) declFlat

/-- Updating the declaration table preserves the common reads and keeps the declaration base, whatever the leases. -/
theorem RepStoreReads.of_decl_update {inp inp' : parse.Input}
    {rows : U32 → Option env.Decl} {d : env.Decl} (phys : RepStoreReads inp rows)
    (envRows : EnvRows inp'.env (Function.update rows d.name (some d)))
    (terms : inp'.t = inp.t) (names : inp'.env.names = inp.env.names)
    (nameMap : inp'.env.name_map = inp.env.name_map) (nameKeys : inp'.env.name_keys = inp.env.name_keys)
    (intern : inp'.env.name_intern = inp.env.name_intern) (declFlat : inp'.env.decls.flat = inp.env.decls.flat)
    (compact : inp'.env.compact_name_intern = inp.env.compact_name_intern)
    (deps : inp'.dependencies = inp.dependencies)
    (hd : DeclHandlesIn inp.t d) (hn : DeclNamesIn (arenaLen inp.env.names) d)
    (quotValid : ∀ q, d.kind = .Quot q → (quotKindOfStr? q).isSome) :
    ArenasExtend inp inp' ∧ RepStoreReads inp' (Function.update rows d.name (some d)) ∧
      BlockPackedFrame inp inp' := by
  obtain ⟨grow, packed⟩ :=
    BlockPackedFrame.of_decl_table phys.terms.store.terms.store terms names nameKeys nameMap intern declFlat
  refine ⟨grow, {
    envRows := envRows
    keys := Layered.Session.NameKeysOK.congr_names phys.keys names nameMap nameKeys intern
    terms := terms.symm ▸ phys.terms
    termNames := by rw [terms, names]; exact phys.termNames
    envNames := ?_
    envHandles := ?_
    quotValid := ?_
    compactNone := compact.symm ▸ phys.compactNone
    depsTail := deps.symm ▸ phys.depsTail
    hintBasesUnpacked := terms.symm ▸ phys.hintBasesUnpacked
    declMap := fun map flat => phys.declMap map (declFlat.symm.trans flat)
    nameMap := by rw [nameMap]; exact phys.nameMap
    nameIntern := by rw [intern]; exact phys.nameIntern
    levelMap := by rw [terms]; exact phys.levelMap
    }, packed⟩
  · rw [names]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hn
    · rw [Function.update_of_ne atNew] at hit
      exact phys.envNames n raw hit
  · rw [terms]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hd
    · rw [Function.update_of_ne atNew] at hit
      exact phys.envHandles n raw hit
  · intro n raw str hit kind
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact quotValid str kind
    · rw [Function.update_of_ne atNew] at hit
      exact phys.quotValid n raw str hit kind

/-- Updating the declaration table preserves the terms and name storage and keeps the declaration base. -/
theorem RepStoreCore.of_decl_update {inp inp' : parse.Input}
    {rows : U32 → Option env.Decl} {d : env.Decl} (phys : RepStoreCore inp rows)
    (envRows : EnvRows inp'.env (Function.update rows d.name (some d)))
    (terms : inp'.t = inp.t) (names : inp'.env.names = inp.env.names)
    (nameMap : inp'.env.name_map = inp.env.name_map) (nameKeys : inp'.env.name_keys = inp.env.name_keys)
    (intern : inp'.env.name_intern = inp.env.name_intern) (declFlat : inp'.env.decls.flat = inp.env.decls.flat)
    (compact : inp'.env.compact_name_intern = inp.env.compact_name_intern)
    (deps : inp'.dependencies = inp.dependencies) (unleased : Unleased inp')
    (hd : DeclHandlesIn inp.t d) (hn : DeclNamesIn (arenaLen inp.env.names) d)
    (quotValid : ∀ q, d.kind = .Quot q → (quotKindOfStr? q).isSome) :
    ArenasExtend inp inp' ∧ RepStoreCore inp' (Function.update rows d.name (some d)) ∧
      BlockPackedFrame inp inp' := by
  obtain ⟨grow, reads, packed⟩ := RepStoreReads.of_decl_update phys.reads envRows terms names nameMap nameKeys
    intern declFlat compact deps hd hn quotValid
  exact ⟨grow, RepStoreCore.of_reads reads unleased, packed⟩

/-- A scope-only term extension preserves the storage representation and the base image. -/
theorem BlockPackedFrame.of_scope_growth {s : parse.Input} {sc : scope_backend.Storage}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (terms : TermsPhysOK { s.t with scope := sc })
    (termPrefix : TermsPrefix s.t { s.t with scope := sc })
    (backing : TermsBackingKept s.t { s.t with scope := sc })
    (bases : ScopePageBasesKept s.t.scope sc)
    (utf8 : StrsUtf8 s.t → StrsUtf8 { s.t with scope := sc })
    (chains : Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK sc) :
    BlockPackedFrame s { s with t := { s.t with scope := sc } } := by
  let t := { s.t with scope := sc }
  have grow : ArenasExtend s { s with t } := arenasExtend_terms_of_prefix core.terms terms termPrefix
  have bound := arenaLen_le_of_extends core.terms.store.terms.store.packed terms.store.terms.store.packed
    grow.2.2.1.packed
  refine ⟨backing, ⟨congrArg (·.flat) bases.packed, congrArg (·.flat) bases.extra,
    congrArg (·.flat) bases.levelArgs, congrArg (·.flat) bases.wideMasks, congrArg (·.flat) bases.nats,
    congrArg (·.flat) bases.strs, congrArg (·.flat) bases.freeBounds, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, utf8, id, ?_, chains,
    fun img => extendingBase_of_arena_growth core.terms.store.terms.store terms.store.terms.store
      grow.2.2.1 (ArenaExtends.refl _) (ArenaExtends.refl _) (ArenaExtends.refl _) le_rfl le_rfl rfl⟩
  intro valid hi hit
  rw [bases.packedHints] at hit
  obtain ⟨nodesIn, namesIn, sections⟩ := valid hi hit
  exact ⟨nodesIn.trans bound, namesIn, sections⟩

private theorem formatStrDisplay_utf8 {ev : env.Environment} {pre : U32}
    {part : alloc.sync.Arc Str} {out : alloc.sync.Arc Str} {buf buf' : String}
    (utf : (strToUTF8? part).isSome)
    (call : env.format_str_display ev.names pre part buf = .ok (out, buf')) :
    (strToUTF8? out).isSome := by
  unfold env.format_str_display at call
  simp only [lift, bind_ok, alloc.sync.Arc.deref, alloc.sync.Arc.clone,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at call
  split at call
  · peel call as ⟨escaped, escapedCall⟩
    split at call
    · iterate 4 obtain ⟨_, -, call⟩ := bind_eq_ok call
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
    · cases Result.ok_injective call
      exact utf
  · iterate 5 obtain ⟨_, -, call⟩ := bind_eq_ok call
    split at call
    · iterate 3 obtain ⟨_, -, call⟩ := bind_eq_ok call
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
    · peel call as ⟨suffix, suffixCall⟩
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩

private theorem formatNumDisplay_utf8 {ev : env.Environment} {pre : U32}
    {part : num_bigint.biguint.BigUint} {out : alloc.sync.Arc Str} {buf buf' : String}
    (call : env.format_num_display ev.names pre part buf = .ok (out, buf')) :
    (strToUTF8? out).isSome := by
  unfold env.format_num_display at call
  simp only [lift, bind_ok, alloc.sync.Arc.deref,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at call
  peel call as ⟨scratch, scratchCall⟩
  split at call
  · iterate 5 obtain ⟨_, -, call⟩ := bind_eq_ok call
    peel call as ⟨display, converted⟩
    cases Result.ok_injective call
    exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
  · iterate 2 obtain ⟨_, -, call⟩ := bind_eq_ok call
    peel call as ⟨display, converted⟩
    cases Result.ok_injective call
    exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩

/-- Consistent structural/display name tables contain only UTF-8 display cells. -/
theorem displaysUtf8_of_keys {ev : env.Environment} (keys : NameKeysOK ev) :
    DisplaysUtf8 ev := by
  intro i display cell
  by_cases root : i = 0
  · subst i
    rw [keys.tables.2.2.2.2.1] at cell
    cases Option.some.inj cell
    exact Option.isSome_iff_exists.mpr ⟨"", strToUTF8_of_bytes (by rw [bv, toStr_ascii (lit_fits _ (by decide)) (by simp), sbv_empty]; rfl)⟩
  · have inside := keys.tables.1.some_lt cell
    obtain ⟨key, atKey⟩ := keys.tables.2.1.cells i (keys.tables.2.2.1 ▸ inside)
    obtain ⟨expect, built, eq⟩ := keys.tables.2.2.2.2.2.2.2.2 i key (Nat.pos_of_ne_zero root) atKey
    rw [cell] at eq
    cases Option.some.inj eq
    cases key with
    | Root => cases Result.ok_injective built
    | Str pre part =>
      obtain ⟨⟨text, _⟩, formatted, rest⟩ := bind_eq_ok built
      cases Option.some.inj (Result.ok_injective rest)
      exact formatStrDisplay_utf8 (Option.isSome_iff_exists.mpr (keys.utf8 _ _ _ atKey)) formatted
    | Num pre part =>
      obtain ⟨⟨text, _⟩, formatted, rest⟩ := bind_eq_ok built
      cases Option.some.inj (Result.ok_injective rest)
      exact formatNumDisplay_utf8 formatted

/-- A completed term-node write exposes the successful write to its scope storage. -/
theorem terms_node_storage_call {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (call : term.Terms.node t node = .ok (out, t')) :
    ∃ leaf, t.scope.node node leaf true = .ok (some out, t'.scope) := by
  unfold term.Terms.node at call
  obtain ⟨⟨candidate, scope⟩, construct, call⟩ := bind_eq_ok call
  obtain ⟨index, expect, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  cases candidate with
  | none => simp [core.option.Option.expect] at expect
  | some value =>
    simp only [core.option.Option.expect] at expect
    cases Result.ok_injective expect
    unfold scope_backend.Storage.construct at construct
    obtain ⟨_, _, construct⟩ := bind_eq_ok construct
    obtain ⟨_, _, construct⟩ := bind_eq_ok construct
    split at construct
    · obtain ⟨leaf, _, actual⟩ := bind_eq_ok construct
      exact ⟨leaf, actual⟩
    · cases Result.ok_injective construct

/-- A terms-only edit with exact bases and valid strings carries the packed stage frame. -/
theorem BlockPackedFrame.of_terms_growth {s : parse.Input} {t : term.Terms}
    (entry : TermsPhysOK s.t)
    (terms : TermsPhysOK t) (termPrefix : TermsPrefix s.t t)
    (backing : TermsBackingKept s.t t) (bases : Layered.Session.TermsFlatBasesKept s.t t)
    (utf8 : StrsUtf8 s.t → StrsUtf8 t) :
    BlockPackedFrame s { s with t } := by
  have grow : ArenasExtend s { s with t } := arenasExtend_terms_of_prefix entry terms termPrefix
  have nodesLe := arenaLen_le_of_extends entry.store.terms.store.packed terms.store.terms.store.packed
    grow.2.2.1.packed
  have levelsLe := arenaLen_le_of_extends entry.levels.mem terms.levels.mem grow.2.2.2.1
  have kept := backing
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, packed, _⟩ := kept
  have hints := terms.store.hints
  refine ⟨backing, bases, (BlockPackedFrame.refl _).envBases, utf8, id, ?_,
    fun _ => ⟨hints.headsIn, hints.prevDown, hints.prevKeysIn, hints.prevInj, hints.headNotPrev,
      hints.headsInj⟩, ?_⟩
  · intro valid hi hit
    rw [packed] at hit
    obtain ⟨nodesIn, namesIn, sections⟩ := valid hi hit
    exact ⟨nodesIn.trans nodesLe, namesIn, sections⟩
  · intro img
    exact extendingBase_of_arena_growth entry.store.terms.store terms.store.terms.store
      grow.2.2.1 grow.2.2.2.1 (ArenaExtends.refl _) (ArenaExtends.refl _) levelsLe le_rfl rfl

/-- A node write preserves the term-store backing and transports its name and string bounds. -/
theorem terms_node_storage_frame {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (phys : TermsPhysOK t) (call : term.Terms.node t node = .ok (out, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsBackingKept t t' ∧
      Layered.Session.TermsFlatBasesKept t t' ∧ (StrsUtf8 t → StrsUtf8 t') ∧
      (∀ {names}, TermNamesIn t names → NodeNamesIn (arenaLen names) node → TermNamesIn t' names) ∧
      out.val < termLen t'.scope := by
  obtain ⟨store, growth, sameU, ⟨_, value, _⟩⟩ := terms_node_store_ok phys.store call
  have shape : ScopeOnly t t' := terms_node_scope call
  have levels : LevelArenaWF t'.u.levels := sameU.symm ▸ phys.levels
  have terms : TermsPhysOK t' := ⟨store, levels, phys.inst.scope_grow shape growth⟩
  have a := phys.store.terms.store
  have b := store.terms.store
  have pre : TermsPrefix t t' :=
    ⟨arenaVals_prefix_of_extends a.packed b.packed growth.packed,
      arenaVals_prefix_of_extends a.extra b.extra growth.extra,
      arenaVals_prefix_of_extends a.level_args b.level_args growth.level_args,
      arenaVals_prefix_of_extends a.wide_masks b.wide_masks growth.wide_masks,
      arenaVals_prefix_of_extends a.nats b.nats growth.nats,
      arenaVals_prefix_of_extends a.strs b.strs growth.strs, by rw [sameU]⟩
  have bases := terms_node_page_bases call
  have exactBases : Layered.Session.TermsFlatBasesKept t t' :=
    ⟨congrArg (·.flat) bases.packed, congrArg (·.flat) bases.extra,
      congrArg (·.flat) bases.levelArgs, congrArg (·.flat) bases.wideMasks,
      congrArg (·.flat) bases.nats, congrArg (·.flat) bases.strs, congrArg (·.flat) bases.freeBounds,
      congrArg (fun u : term.Universes => u.levels.base.flat) sameU,
      congrArg (fun u : term.Universes => u.map.base.flat) sameU⟩
  obtain ⟨_, made⟩ := terms_node_storage_call call
  exact ⟨terms, pre, (terms_node_backing call).2, exactBases,
    fun old => Layered.Check.ModuleCodec.storage_node_strs_utf8 a old made,
    fun old nodeNames => (terms_node_phys_frame phys old nodeNames call).2.1, termCell_some_lt b.packed value⟩

theorem terms_node_store_core {s : parse.Input} {t' : term.Terms} {node : expr_ast.Node} {out : U32}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (names : NodeNamesIn (arenaLen s.env.names) node)
    (call : term.Terms.node s.t node = .ok (out, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ out.val < termLen t'.scope := by
  obtain ⟨terms, pre, kept, bases, utf8, termNames, bounded⟩ :=
    terms_node_storage_frame core.terms call
  exact ⟨arenasExtend_terms_of_prefix core.terms terms pre,
    core.of_terms_growth terms (termNames core.termNames names) pre kept bases.2.2.2.2.2.2.2.2,
    BlockPackedFrame.of_terms_growth (s := s) core.terms terms pre kept bases utf8, bounded⟩

/-- Building a constant uses the packed frame of the underlying node write. -/
theorem terms_constant_store_core {s : parse.Input} {t' : term.Terms} {n out : U32}
    {us : Slice U32} {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (bound : n.val < arenaLen s.env.names) (call : term.Terms.constant s.t n us = .ok (out, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ out.val < termLen t'.scope := by
  unfold term.Terms.constant at call
  obtain ⟨levels, _, call⟩ := bind_eq_ok call
  exact terms_node_store_core core (show NodeNamesIn _ (.Const n levels) from bound) call

private theorem terms_apps_loop_store_core {rows : U32 → Option env.Decl} :
    ∀ (iter : core.slice.iter.Iter U32) (s : parse.Input) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter s.t f = .ok out →
      RepStoreCore s rows → f.val < termLen s.t.scope →
      let next := { s with t := out.2 }
      ArenasExtend s next ∧ RepStoreCore next rows ∧ BlockPackedFrame s next ∧
        out.1.val < termLen next.t.scope := by
  have work : ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = .ok out →
      ∀ s : parse.Input, s.t = t → RepStoreCore s rows → f.val < termLen s.t.scope →
      let next := { s with t := out.2 }
      ArenasExtend s next ∧ RepStoreCore next rows ∧ BlockPackedFrame s next ∧
        out.1.val < termLen next.t.scope := by
    partial_induct term.Terms.apps_loop
    intro loop ih iter t f out call s eq core bound
    obtain ⟨⟨arg, tail⟩, _, call⟩ := bind_eq_ok call
    cases arg with
    | none =>
      cases Result.ok_injective call
      cases eq
      exact ⟨ArenasExtend.refl _, core, BlockPackedFrame.refl _, bound⟩
    | some a =>
      obtain ⟨⟨f', t'⟩, build, call⟩ := bind_eq_ok call
      unfold term.Terms.app at build
      have node : term.Terms.node s.t (.App f a) = .ok (f', t') := eq.symm ▸ build
      obtain ⟨step, mid, stepFrame, fIn⟩ :=
        terms_node_store_core core (show NodeNamesIn _ (.App f a) from trivial) node
      obtain ⟨rest, post, restFrame, valueBound⟩ := ih _ _ _ _ call { s with t := t' } rfl mid fIn
      exact ⟨step.trans rest, post, stepFrame.trans restFrame, valueBound⟩
  exact fun iter s f out call core bound => work iter s.t f out call s rfl core bound

/-- Building an application spine composes the packed frame of each node write. -/
theorem terms_apps_store_core {s : parse.Input} {t' : term.Terms} {f out : U32}
    {args : Slice U32} {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (bound : f.val < termLen s.t.scope) (call : term.Terms.apps s.t f args = .ok (out, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ out.val < termLen t'.scope := by
  unfold term.Terms.apps at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  exact terms_apps_loop_store_core iter s f (out, t') call core bound

private theorem intern_name_store_core {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {key : env.NameKey} {buf buf' : String} {n : U32}
    (phys : RepStoreCore s rows) (keysOK : NameKeysOK ev)
    (names : ArenaExtends s.env.names ev.names) (keys : ArenaExtends s.env.name_keys ev.name_keys)
    (nameBound : n.val < arenaLen ev.names) (nonroot : key ≠ .Root)
    (run : env.Environment.intern_name_in s.env key buf true = .ok (n, ev, buf')) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧
      arenaLen s.env.names ≤ arenaLen ev.names ∧ n.val < arenaLen ev.names := by
  obtain ⟨names', keys', map', intern', cached, ledger, label, shape, cache, nameLeases, nameBase,
    keyLeases, keyBase, nameMap, internMap, holders⟩ := intern_name_in_frame nonroot run
  let nextEnv : env.Environment := { s.env with
    names := names', name_keys := keys', name_map := map', name_intern := intern',
    checking_cache := cached, names_ledger := ledger, last_label := label }
  change ev = nextEnv at shape
  subst ev
  have decls : DeclsKept s.env nextEnv := ⟨rfl, cache⟩
  have self := BlockPackedFrame.refl s
  have backing : EnvBackingKept s.env nextEnv := ⟨rfl, holders, nameLeases, keyLeases,
    congrArg (·.flat.isNone) nameBase, congrArg (·.flat.isNone) keyBase,
    congrArg Option.isNone nameMap, congrArg Option.isNone internMap, rfl, rfl, rfl, rfl⟩
  have namePrefix : NamesPrefix s.env nextEnv :=
    ⟨arenaVals_prefix_of_extends phys.keys.tables.1 keysOK.tables.1 names,
      arenaVals_prefix_of_extends phys.keys.tables.2.1 keysOK.tables.2.1 keys⟩
  have namesLe := arenaLen_le_of_extends phys.keys.tables.1 keysOK.tables.1 names
  refine ⟨⟨Layered.Check.TermsPrefix.refl _, namePrefix, (ArenasExtend.refl s).2.2.1, ArenaExtends.refl _, names, keys⟩, {
    envRows := phys.envRows.kept decls
    keys := keysOK
    terms := phys.terms
    termNames := termNamesIn_mono_names phys.keys.tables.1 keysOK.tables.1 phys.termNames namePrefix
    envNames := envNamesIn_mono_names phys.keys.tables.1 keysOK.tables.1 phys.envNames namePrefix
    envHandles := phys.envHandles
    quotValid := phys.quotValid
    unleased := phys.unleased.of_backing backing self.terms
    compactNone := phys.compactNone
    depsTail := phys.depsTail
    hintBasesUnpacked := phys.hintBasesUnpacked
    declMap := phys.declMap
    nameMap := fun map flat => phys.nameMap map (nameMap.symm.trans flat)
    nameIntern := fun map flat => phys.nameIntern map (internMap.symm.trans flat)
    levelMap := phys.levelMap
    }, ?_, namesLe, nameBound⟩
  refine ⟨self.terms, self.termBases, ⟨congrArg (·.flat) nameBase, congrArg (·.flat) keyBase,
    nameMap, internMap, rfl⟩, id, fun _ => displaysUtf8_of_keys keysOK, ?_, id, ?_⟩
  · intro valid hi hit
    obtain ⟨nodesIn, namesIn, sections⟩ := valid hi hit
    exact ⟨nodesIn, namesIn.trans namesLe, sections⟩
  · intro img
    exact extendingBase_of_arena_growth phys.terms.store.terms.store phys.terms.store.terms.store
      (ArenasExtend.refl s).2.2.1 (ArenaExtends.refl _) names keys le_rfl namesLe rfl

theorem str_name_store_core {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {parent n : U32} {part : Str}
    (phys : RepStoreCore s rows) (parentBound : parent.val < arenaLen s.env.names)
    (utf8 : ∃ str, strToUTF8? part = some str)
    (call : env.Environment.str_name s.env parent part = .ok (n, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧
      arenaLen s.env.names ≤ arenaLen ev.names ∧ n.val < arenaLen ev.names := by
  obtain ⟨keysOK, names, keys, _, nameBound, _⟩ :=
    str_name_keys phys.keys phys.compactNone parentBound utf8 call
  obtain ⟨_, _, run⟩ := str_name_intern phys.compactNone call
  exact intern_name_store_core phys keysOK names keys nameBound (by intro eq; cases eq) run

private theorem num_name_store_core {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {parent n : U32} {part : num_bigint.biguint.BigUint}
    (phys : RepStoreCore s rows) (parentBound : parent.val < arenaLen s.env.names)
    (call : env.Environment.num_name s.env parent part = .ok (n, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧
      arenaLen s.env.names ≤ arenaLen ev.names ∧ n.val < arenaLen ev.names := by
  obtain ⟨keysOK, names, keys, _, nameBound, _⟩ :=
    num_name_keys phys.keys phys.compactNone parentBound call
  obtain ⟨_, _, run⟩ := num_name_intern phys.compactNone call
  exact intern_name_store_core phys keysOK names keys nameBound (by intro eq; cases eq) run

private theorem replacePrefixStoreCore (rows : U32 → Option env.Decl) (ev : env.Environment)
    (old new : U32) :
    ∀ n (out : Option U32 × env.Environment), env.Environment.replace_prefix ev n old new = .ok out →
    ∀ s : parse.Input, s.env = ev → RepStoreCore s rows → new.val < arenaLen ev.names →
      let next := { s with env := out.2 }
      ArenasExtend s next ∧ RepStoreCore next rows ∧ BlockPackedFrame s next ∧
        ∀ ans, out.1 = some ans → ans.val < arenaLen next.env.names := by
  partial_induct env.Environment.replace_prefix
  intro loop ih n out run s envEq core target
  dsimp only at run
  split at run
  · cases Result.ok_injective run
    cases envEq
    exact ⟨ArenasExtend.refl _, core, BlockPackedFrame.refl _, fun _ accepted => by cases accepted; exact target⟩
  · obtain ⟨idx, cast, run⟩ := bind_eq_ok run
    obtain ⟨key, read, run⟩ := bind_eq_ok run
    obtain ⟨cloned, clone, run⟩ := bind_eq_ok run
    rw [nameKey_clone] at clone
    cases Result.ok_injective clone
    cases key with
    | Root =>
      cases Result.ok_injective run
      cases envEq
      exact ⟨ArenasExtend.refl _, core, BlockPackedFrame.refl _, fun _ impossible => by cases impossible⟩
    | Str pre part =>
      obtain ⟨⟨head, mid⟩, replace, run⟩ := bind_eq_ok run
      obtain ⟨grow, phys, frame, prefixIn⟩ := ih _ _ replace s envEq core target
      cases head with
      | none =>
        cases Result.ok_injective run
        exact ⟨grow, phys, frame, fun _ impossible => by cases impossible⟩
      | some head =>
        obtain ⟨suffix, deref, run⟩ := bind_eq_ok run
        change Result.ok part = Result.ok suffix at deref
        cases Result.ok_injective deref
        obtain ⟨⟨ans, next⟩, intern, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        have keyCell := arenaCell_of_index read
        have valid := core.keys.utf8 idx.val pre part (envEq.symm ▸ keyCell)
        obtain ⟨step, post, kept, _, ansIn⟩ := str_name_store_core phys (prefixIn head rfl) valid intern
        exact ⟨grow.trans step, post, frame.trans kept, fun _ accepted => by cases accepted; exact ansIn⟩
    | Num pre digit =>
      obtain ⟨⟨head, mid⟩, replace, run⟩ := bind_eq_ok run
      obtain ⟨grow, phys, frame, prefixIn⟩ := ih _ _ replace s envEq core target
      cases head with
      | none =>
        cases Result.ok_injective run
        exact ⟨grow, phys, frame, fun _ impossible => by cases impossible⟩
      | some head =>
        obtain ⟨⟨ans, next⟩, intern, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        obtain ⟨step, post, kept, _, ansIn⟩ := num_name_store_core phys (prefixIn head rfl) intern
        exact ⟨grow.trans step, post, frame.trans kept, fun _ accepted => by cases accepted; exact ansIn⟩

/-- Prefix replacement preserves the packed name backing and returns a live name when it succeeds. -/
theorem replace_prefix_store_core {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {n old new : U32} {ans : Option U32}
    (phys : RepStoreCore s rows) (target : new.val < arenaLen s.env.names)
    (run : env.Environment.replace_prefix s.env n old new = .ok (ans, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧
      ∀ value, ans = some value → value.val < arenaLen ev.names :=
  replacePrefixStoreCore rows s.env old new n (ans, ev) run s rfl phys target


end Layered.Stateful
