import Layered.Check.InputNewWorld
import Layered.Check.InternName
import Layered.Check.EnvOps
import Layered.Check.Unwind
import Layered.Terms.Abstract
import LeapRefinement.Models.Host
import Layered.Check.EnvNewLive
import Layered.Stateful.Phys

/-! # Fresh inputs, arena builders and term storage -/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes termCell)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check

namespace Layered.Check

theorem envOK_change_ctx {t : term.Terms} {ev : env.Environment}
    {ctx ctx' : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hRN : ∀ text n, text ∈ reservedTexts → synthetic.resolve ev ctx' text = Result.ok (some n) →
      arenaCell ev.names n.val = some text) :
    EnvOK t ev ctx' rows :=
  { hE with reservedNamed := hRN }

theorem envOK_of_cells_eq {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hdecls : ev'.decls = ev.decls) (hnm : ev'.name_map = ev.name_map)
    (hcc : ev'.checking_cache = ev.checking_cache)
    (hwn' : ArenaWF ev'.names)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hcnE' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hcnT' : ∀ k, termCell t'.scope k = termCell t.scope k)
    (hllT' : arenaLen t'.u.levels = arenaLen t.u.levels) :
    EnvOK t' ev' ctx rows := by
  have hfnN : termCell t'.scope = termCell t.scope := funext hcnT'
  have hResEq : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve env.Environment.impl.name_map
    rw [hnm]
  refine
    { table :=
        { map := fun n => by unfold Leap.EndStatement.lookupDeclInMap; rw [hdecls]; exact hE.table.map n
          names := hE.table.names
          dense := fun c ds hc => hE.table.dense c ds (hcc ▸ hc)
          metaAbsent := fun c ms hc => hE.table.metaAbsent c ms (hcc ▸ hc)
          metaClass := fun c ms hc => hE.table.metaClass c ms (hcc ▸ hc)
          metaNonrec := fun c ms hc => hE.table.metaNonrec c ms (hcc ▸ hc)
          metaPresent := fun c ms hc => hE.table.metaPresent c ms (hcc ▸ hc) }
      tyClosed := fun n d hd => by
        obtain ⟨raw, hr, hb⟩ := hE.tyClosed n d hd
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      valueClosed := fun n d val hints hd hk => by
        obtain ⟨raw, hr, hb, hm⟩ := hE.valueClosed n d val hints hd hk
        exact ⟨raw, by rw [hfnN]; exact hr, hb, hm⟩
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' => by
        obtain ⟨raw, hr, hb⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
        rw [hllT']; exact hE.resLevel n d np ni ctors rec refl nst all res idx hd hk
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht => hE.reservedSafe n d text hd (by rw [← hcnE']; exact hc) ht
      reservedNamed := fun text n ht hr => by
        rw [hcnE']; exact hE.reservedNamed text n ht ((hResEq text).symm.trans hr)
      rowsNamed := fun n d hd => by rw [hln']; exact hE.rowsNamed n d hd
      namesWF := hwn'
      declsFlat := by rw [hdecls]; exact hE.declsFlat
      nameMapFlat := by rw [hnm]; exact hE.nameMapFlat
      quotKind := hE.quotKind }

private theorem array_repeat_none_index {n idx : Usize} {res : Option U32}
    (h : Array.index_usize (Array.repeat n (none : Option U32)) idx = Result.ok res) :
    res = none := by
  have hget : (Array.repeat n (none : Option U32)).val[idx.val]? = some res := by
    unfold Array.index_usize at h
    split at h
    · simp at h
    · rename_i v hv
      cases Result.ok_injective h
      exact hv
  rw [Array.repeat_val, List.getElem?_replicate] at hget
  split at hget
  · exact (Option.some.inj hget).symm
  · cases hget

private theorem synthetic_resolve_repeat_none {ev : env.Environment} {ctx : synthetic.Context}
    (hlive : ctx.live = false) (hnames : ctx.names = Array.repeat spellingSlotCount none)
    {text : Str} {res : Option U32}
    (h : synthetic.resolve ev ctx text = Result.ok res) :
    res = none := by
  unfold synthetic.resolve at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  rw [hlive] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases o with
  | none =>
    unfold core.option.Option.and_then at h
    exact (Result.ok_injective h).symm
  | some idx =>
    unfold core.option.Option.and_then
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at h
    dsimp only at h
    rw [hnames] at h
    exact array_repeat_none_index h

private theorem synthetic_resolve_eq_context_new_call {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) spellingSlotCount} {k0 : nbe.Known} {text : Str}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false, «opaque» := mask } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

theorem knownOK_of_context_new {ev : env.Environment} {gen : U64}
    {names : Array (Option U32) spellingSlotCount} {c : synthetic.Context}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new gen names mask = Result.ok c) :
    c.live = false ∧ c.generation = gen ∧ c.names = names ∧ KnownOK ev c c.known ∧
    synthetic.resolve ev c nbe.EAGER_REDUCE_NAME = Result.ok c.known.eager_reduce ∧
    synthetic.resolve ev c (toStr "And") = Result.ok c.known.and := by
  unfold synthetic.Context.new at hc
  obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  unfold nbe.Known.resolved at hk0
  obtain ⟨o0, ho0, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o1, ho1, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o2, ho2, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o3, ho3, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o4, ho4, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o5, ho5, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o6, ho6, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o7, ho7, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o8, ho8, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o9, ho9, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o10, ho10, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o11, ho11, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o12, ho12, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o13, ho13, hk0⟩ := bind_eq_ok hk0
  cases Result.ok_injective hk0
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro slot text hmem
    simp only [knownSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [synthetic_resolve_eq_context_new_call]; exact ho0
    · rw [synthetic_resolve_eq_context_new_call]; exact ho1
    · rw [synthetic_resolve_eq_context_new_call]; exact ho2
    · rw [synthetic_resolve_eq_context_new_call]; exact ho3
    · rw [synthetic_resolve_eq_context_new_call]; exact ho4
    · rw [synthetic_resolve_eq_context_new_call]; exact ho5
    · rw [synthetic_resolve_eq_context_new_call]; exact ho6
    · rw [synthetic_resolve_eq_context_new_call]; exact ho7
    · rw [synthetic_resolve_eq_context_new_call]; exact ho8
    · rw [synthetic_resolve_eq_context_new_call]; exact ho9
    · rw [synthetic_resolve_eq_context_new_call]; exact ho10
    · rw [synthetic_resolve_eq_context_new_call]; exact ho11
  · rw [synthetic_resolve_eq_context_new_call]; exact ho12
  · rw [synthetic_resolve_eq_context_new_call]; exact ho13

private theorem cache_default_empty {c : verified_cache.Cache}
    (h : verified_cache.Cache.Insts.CoreDefaultDefault.default = Result.ok c) :
    c.data.contents.entries = [] := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rfl

theorem cache_has_of_empty {c : verified_cache.Cache} (he : c.data.contents.entries = [])
    {a b d r : U32} (hc : CacheHas c a b d r) : False := by
  obtain ⟨k, _, hl⟩ := hc
  simp [KernelModel.FiniteMap.lookup, he] at hl

/-- The default term storage is empty: no cells, no free tail, empty caches and values, and well-formed (empty)
arenas. Route: unfold `scope_backend.Storage.Insts.CoreDefaultDefault.default` and peel the binds;
`arena_default_wf_empty` for the seven arenas, `cache_default_empty` for the four caches. -/
theorem storage_default_empty {s : scope_backend.Storage}
    (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = Result.ok s) :
    (∀ k, termCell s k = none) ∧ termLen s = 0 ∧ s.free_tail.val = [] ∧ s.values.val = [] ∧
      s.free_names.data.contents.entries = [] ∧ s.subst_cache.data.contents.entries = [] ∧
      s.abstract_cache.data.contents.entries = [] ∧ s.block_cache.data.contents.entries = [] ∧
      arenaLen s.free_bounds = 0 ∧ s.base_len = 0#usize ∧ TermStoreWF s := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := bind_eq_ok h
  obtain ⟨a4, ha4, h⟩ := bind_eq_ok h
  obtain ⟨a5, ha5, h⟩ := bind_eq_ok h
  obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
  obtain ⟨th, -, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hwa, hla, hca⟩ := arena_default_wf_empty ha
  obtain ⟨hw1, hl1, hc1'⟩ := arena_default_wf_empty ha1
  obtain ⟨hw2, hl2, hc2'⟩ := arena_default_wf_empty ha2
  obtain ⟨hw3, hl3, hc3'⟩ := arena_default_wf_empty ha3
  obtain ⟨hw4, hl4, hc4'⟩ := arena_default_wf_empty ha4
  obtain ⟨hw5, hl5, hc5'⟩ := arena_default_wf_empty ha5
  obtain ⟨hw6, hl6, hc6'⟩ := arena_default_wf_empty ha6
  refine ⟨fun k => termCell_none_of_ge hwa (by rw [termLen, hla]; exact Nat.zero_le _),
    by rw [termLen, hla], rfl, rfl, cache_default_empty hc, cache_default_empty hc1,
    cache_default_empty hc2, cache_default_empty hc3, hl6, rfl, ?_⟩
  exact ⟨hwa, hw1, hw2, hw3, hw4, hw5, hw6,
    by rw [hla]; exact Nat.zero_le _, by rw [hl1, hla], by rw [hl4, hla], by rw [hl5, hla],
    by rw [hl2]; decide, by rw [hl3]; decide⟩

/-- The default term storage satisfies `StoreOK` over any well-formed level arena. Route, field by field, from
`storage_default_empty`'s facts:
- `terms.levelsWF`: `hL`; `terms.store`: its `TermStoreWF`;
- `terms.decodes`: vacuous, `e.val < termLen s = 0`;
- `terms.cells`: no packed cell (`termLen s = arenaLen s.packed = 0`, cells past the length are absent by
  `TermStoreWF`'s `packed.past`);
- `terms.levelsIn`: vacuous, every `termCell s e` is `none`;
- `terms.tailBase`: vacuous, `s.free_tail.val = []`;
- `terms.freeBounds` (`FreeBoundsOK`): `sorted`, `inStore`, `belowTail` are vacuous because `free_bounds` has no cell
  (`arenaLen s.free_bounds = 0` and `TermStoreWF`'s `free_bounds.past`); `tailEnd`, `tailSat` and the remaining tail
  clauses are vacuous because `s.free_tail.val = []`;
- `freeNames`: `sound` by `cache_has_of_empty`, `complete` vacuous (no cells); `abstracts`, `substs`, `blocks`:
  `cache_has_of_empty` with the empty caches;
- `values` (`ValuesOK`): vacuous, `s.values.val = []`. -/
theorem storeOK_of_storage_default {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hL : ArenaWF L) (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = Result.ok s) :
    StoreOK L s := by
  obtain ⟨hcell, hlen, hft, hval, he1, he2, he3, he4, hlfb, hbl, hwf⟩ := storage_default_empty h
  have hlen0 : arenaLen s.packed = 0 := by simpa [termLen] using hlen
  have hpacked : ∀ k, arenaCell s.packed k = none :=
    fun k => hwf.packed.past k (by rw [hlen0]; exact Nat.zero_le _)
  have hfree : ∀ k, arenaCell s.free_bounds k = none :=
    fun k => hwf.free_bounds.past k (by rw [hlfb]; exact Nat.zero_le _)
  have hftv : s.free_tail.val = [] := hft
  refine ⟨⟨hL, hwf, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hlen] at he
    exact absurd he (by omega)
  · intro e p raw hp _
    rw [hpacked e.val] at hp
    cases hp
  · intro e n hn
    rw [hcell e] at hn
    cases hn
  · intro h
    exact (h hftv).elim
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j a b _ h1 _
      rw [hfree i] at h1
      cases h1
    · intro i a h1
      rw [hfree i] at h1
      cases h1
    · intro h
      exact (h hftv).elim
    · intro h
      exact (h hftv).elim
    · intro h
      exact (h hftv).elim
    · simp [hlen, hbl]
    · intro h
      exact (h hftv).elim
  · intro v idx hh
    exact (cache_has_of_empty he1 hh).elim
  · intro e v hh
    rw [hcell e.val] at hh
    cases hh
  · intro e t d r hh
    exact (cache_has_of_empty he3 hh).elim
  · intro e v d r hh
    exact (cache_has_of_empty he2 hh).elim
  · intro e d r hh
    exact (cache_has_of_empty he4 hh).elim
  · intro h hh
    rw [hval] at hh
    cases hh
  · refine HintChainsOK.of_default hbl ?_
    unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at h
    iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨th, hth, h⟩ := bind_eq_ok h
    iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hpk : th.packed = none := by
      unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at hth
      obtain ⟨_, _, hth⟩ := bind_eq_ok hth
      obtain ⟨_, _, hth⟩ := bind_eq_ok hth
      cases Result.ok_injective hth
      rfl
    cases th
    simp only at hpk
    subst hpk
    exact hth

/-- Fresh terms instantiate nothing. Route: unfold `term.Terms.new` at `ht` and take it apart with `peel` (from
`Layered.Check.Unwind`) before any `cases Result.ok_injective ht`, which would leave the components opaque. The hash map
default is two binds (the map and its `FxBuildHasher` default): `peel` each. Then unfold `InstOK` with `vals := []`:
`instance_levels` needs `v1.val = []` from the `Vec.new` step first (then `List.Forall₂.nil`); `CacheInst` holds over
the empty `instantiated` map, read through `KernelModel.FiniteMap.lookup` in `simp`. -/
theorem instOK_terms_new {t : term.Terms} (ht : term.Terms.new = Result.ok t) : InstOK t := by
  unfold term.Terms.new at ht
  unfold term.Terms.Insts.CoreDefaultDefault.default at ht
  peel ht as ⟨s, hs⟩
  peel ht as ⟨u, hu⟩
  peel ht as ⟨hm, hhm⟩
  peel ht as ⟨v, hv⟩
  peel ht as ⟨v1, hv1⟩
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv1
  cases Result.ok_injective hv1
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  peel hhm as ⟨h1, hh1⟩
  cases Result.ok_injective hhm
  cases Result.ok_injective ht
  unfold InstOK
  refine ⟨[], ?_, ?_⟩
  · exact List.Forall₂.nil
  · intro e r hl
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-- Fresh terms: a well-formed empty store over the initial level arena. Route: unfold `term.Terms.new` at `ht` and
`peel` it into `hu : term.Universes.Insts.CoreDefaultDefault.default = ok u` and
`hs : scope_backend.Storage.Insts.CoreDefaultDefault.default = ok s` with `t.u = u`, `t.scope = s`. Then the conjuncts
are, in order: `storeOK_of_storage_default (universes_default_wf hu).mem hs`; `universes_default_wf hu`
(`Nbe/Physical/InitEngine`); `instOK_terms_new ht`; the `termCell` conjunct of `storage_default_empty hs`;
`universes_default_cells hu` (`Check/InputNewWorld`). -/
theorem terms_new_invariants {t : term.Terms}
    (ht : term.Terms.new = Result.ok t) :
    StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
    (∀ k, termCell t.scope k = none) ∧
    (∀ k, arenaCell t.u.levels k = inputNewSrcLevels k) := by
  have hinst := instOK_terms_new ht
  unfold term.Terms.new at ht
  unfold term.Terms.Insts.CoreDefaultDefault.default at ht
  peel ht as ⟨s, hs⟩
  peel ht as ⟨u, hu⟩
  peel ht as ⟨hm, hhm⟩
  peel ht as ⟨v, hv⟩
  peel ht as ⟨v1, hv1⟩
  cases Result.ok_injective ht
  exact ⟨storeOK_of_storage_default (universes_default_wf hu).mem hs,
    universes_default_wf hu, hinst, (storage_default_empty hs).1,
    universes_default_cells hu⟩

private theorem storage_map_default_empty {K V : Type}
    {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) :
    m.flat = none ∧ m.«local».contents.entries = [] ∧ m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl, rfl⟩

private theorem map_default_get {K Q V : Type} [DecidableEq Q] {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {H1 : core.hash.Hash Q} {E1 : core.cmp.Eq Q} {S1 : storage.StableHash Q}
    {B : core.borrow.Borrow K Q} {f : K → Q} {P : storage.PageRecord (K × V)}
    (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1) {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) (q : Q) :
    storage.Map.get H E S H1 E1 S1 B P m q = Result.ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  unfold storage.Map.get
  rw [hashmap_get _ _ _ hB _ hE1]
  simp [KernelModel.FiniteMap.empty, core.option.Option.is_none]

/-- `Environment::new` builds consistent name tables whose map resolves only the root's empty text. -/
theorem env_new_tables {e : env.Environment} (he : env.Environment.new = Result.ok e) :
    NameTablesOK e ∧ (∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32) := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨m, hm, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hmut, he⟩ := bind_eq_ok he
  obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
  have hev := Result.ok_injective he
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨nms, hnms, he0⟩ := bind_eq_ok he0
  obtain ⟨nmap, hnmap, he0⟩ := bind_eq_ok he0
  obtain ⟨nks, hnks, he0⟩ := bind_eq_ok he0
  obtain ⟨nint, hnint, he0⟩ := bind_eq_ok he0
  iterate 5 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  have he0' := Result.ok_injective he0
  have hE0names : e0.names = nms := by rw [← he0']
  have hE0keys : e0.name_keys = nks := by rw [← he0']
  have hE0int : e0.name_intern = nint := by rw [← he0']
  have hE0map : e0.name_map = nmap := by rw [← he0']
  rw [hE0names] at ha1
  rw [hE0keys] at ha2
  rw [hE0int] at hm
  unfold alloc.sync.Arc.default at hnmap
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
  obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
  simp only [bind_ok] at hmut
  obtain ⟨hm1, hback⟩ := Prod.mk.inj (Result.ok_injective hmut)
  have hEmap : e.name_map = m2 := by rw [← hev, ← hback]
  have hEint : e.name_intern = m := by rw [← hev, ← hback]
  have hEnames : e.names = a1 := by rw [← hev, ← hback]
  have hEkeys : e.name_keys = a2 := by rw [← hev, ← hback]
  have hm1' : m1 = nmap := by rw [← hm1]; exact hE0map
  rw [hm1'] at hm2
  obtain ⟨wN, lN, cN⟩ := arena_default_wf_empty hnms
  obtain ⟨wK, lK, cK⟩ := arena_default_wf_empty hnks
  obtain ⟨wN', -, lN', cN0, -⟩ := arena_push_wf wN (by rw [lN]; scalar_tac) ha1
  obtain ⟨wK', -, lK', cK0, oK⟩ := arena_push_wf wK (by rw [lK]; scalar_tac) ha2
  rw [lN] at lN' cN0
  rw [lK] at lK' cK0
  have hcK : ∀ i k, arenaCell a2 i = some k → i = 0 ∧ k = .Root := by
    intro i k hk
    by_cases hi : i = 0
    · subst hi; rw [cK0] at hk; cases hk; exact ⟨rfl, rfl⟩
    · rw [oK i (by rw [lK]; exact hi), cK] at hk; cases hk
  have hint : ∀ k, internGet e k = if k = .Root then Result.ok (some 0#u32) else Result.ok none := by
    intro k
    unfold internGet
    rw [hEint, map_get_insert _ _ _ _ _ _ _ env.NameKey.Insts.CoreCloneClone lawfulEq_nameKey (f := id)
      (fun _ => rfl) lawfulEq_nameKey hm k]
    by_cases hk : k = .Root
    · rw [ite_eq_left hk, ite_eq_left (show k = id env.NameKey.Root from hk)]
    · rw [ite_eq_right hk, ite_eq_right (show ¬ k = id env.NameKey.Root from hk)]
      refine map_default_get (f := id) ?_ lawfulEq_nameKey hnint k
      intro _
      rfl
  have hget : ∀ q, nameGet e q = if q = toStr "" then Result.ok (some 0#u32) else Result.ok none := by
    intro q
    unfold nameGet
    rw [hEmap]
    simp only [alloc.sync.Arc.deref]
    rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
      lawfulEq_str hm2 q]
    by_cases hq : q = toStr ""
    · rw [ite_eq_left hq, ite_eq_left (show q = id (toStr "") from hq)]
    · rw [ite_eq_right hq, ite_eq_right (show ¬ q = id (toStr "") from hq)]
      refine map_default_get (f := id) ?_ lawfulEq_str hnmap q
      intro _
      rfl
  have hnameGet : ∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
    intro q n hq
    rw [hget] at hq
    split at hq
    · exact ⟨by assumption, (Option.some.inj (Result.ok_injective hq)).symm⟩
    · cases Result.ok_injective hq
  refine ⟨⟨by rw [hEnames]; exact wN', by rw [hEkeys]; exact wK', by rw [hEnames, hEkeys, lN', lK'],
    by rw [hEkeys]; exact cK0, by rw [hEnames]; exact cN0, fun q n hq => ?_, fun k n hk => ?_,
    fun i k hk => ?_, fun i k hi hk => ?_⟩, hnameGet⟩
  · obtain ⟨rfl, rfl⟩ := hnameGet q n hq
    rw [hEnames]
    exact cN0
  · rw [hint] at hk
    split at hk
    · rename_i hr
      subst hr
      cases Result.ok_injective hk
      rw [hEkeys]
      exact cK0
    · cases Result.ok_injective hk
  · rw [hEkeys] at hk
    obtain ⟨rfl, rfl⟩ := hcK i k hk
    exact ⟨0#u32, rfl, hint .Root⟩
  · rw [hEkeys] at hk
    obtain ⟨rfl, -⟩ := hcK i k hk
    exact absurd hi (Nat.not_lt_zero 0)

theorem env_new_invariants {e : env.Environment} {t : term.Terms}
    (he : env.Environment.new = Result.ok e) :
    EnvOK t e synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK e ∧
    (∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32) := by
  obtain ⟨hnt, hget⟩ := env_new_tables he
  exact ⟨initLiveEnv he hnt, hnt, hget⟩

/-- **§1 Headline Theorem (`parse.Input.new` Entry-Point Soundness):**
`parse.Input.new threads = Result.ok inp` produces a drained `parse.Input` with full physical
invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK` at BOTH `inp.context` and
`synthetic.Context.LIVE`, `KnownOK` at `inp.context`, `NameTablesOK`, `StoreInv`) and
couples directly to `initLogicalWorld` at `inp.context` with `WorldAgreesC` and
`ForallEnv (StepOK Entry.SetSupported)`. -/
theorem input_new_entry_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.jobs.val = [] ∧
    inp.stores.val = [] ∧
    inp.transaction_failed = false ∧
    inp.transaction = none ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.context.live = false ∧
    inp.generations = 1#u64 ∧
    inp.context.generation = 1#u64 ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    EnvOK inp.t inp.env inp.context (fun _ => none) ∧
    EnvOK inp.t inp.env synthetic.Context.LIVE (fun _ => none) ∧
    KnownOK inp.env inp.context inp.context.known ∧
    NameTablesOK inp.env ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) ∧
    (initLogicalWorld inputNewSrcLevels).nodes = termCell inp.t.scope ∧
    (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (initLogicalWorld inputNewSrcLevels).E.as ⟶
        (initLogicalWorld inputNewSrcLevels).E.as) := by
  have hwa := input_new_worldAgreesC (K := K) hnew hkn
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  iterate 6 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  obtain ⟨hok, hlw, hinst, hnodes, hlevels⟩ := terms_new_invariants ht
  obtain ⟨hELive, hnt, -⟩ := env_new_invariants (t := t) he
  obtain ⟨hlive, hgen, hnames, hknC, -, -⟩ := knownOK_of_context_new (ev := e) hc
  have hECtx : EnvOK t e c (fun _ => none) :=
    envOK_change_ctx hELive fun text n _ hr => by
      cases synthetic_resolve_repeat_none hlive hnames hr
  have hMv : mv.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash mv.«local» = Result.ok 0#usize := by
    unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
    iterate 15 obtain ⟨_, -, hmv⟩ := bind_eq_ok hmv
    obtain ⟨o, ho, hmv⟩ := bind_eq_ok hmv
    obtain ⟨mloc, hmloc, hmv⟩ := bind_eq_ok hmv
    iterate 3 obtain ⟨_, -, hmv⟩ := bind_eq_ok hmv
    cases Result.ok_injective hmv
    have hoNone : o = none := by
      unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
      exact (Result.ok_injective ho).symm
    obtain ⟨hflat, hent, -⟩ := storage_map_default_empty hmloc
    refine ⟨hoNone, ?_⟩
    unfold storage.Map.impl.len
    simp only [hflat, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      std.collections.hash.map.HashMap.len]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    simp [hent]
  have hNodesEq : (initLogicalWorld inputNewSrcLevels).nodes = termCell t.scope := by
    funext k
    simp only [initLogicalWorld, hnodes]
  have hLevelsEq : (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell t.u.levels := by
    funext k
    simp only [initLogicalWorld]
    exact (hlevels k).symm
  refine ⟨rfl, rfl, rfl, rfl, hMv.1, hMv.2, hlive, rfl, hgen,
    hok, hlw, hinst, hECtx, hELive, hknC, hnt, hwa, hNodesEq, hLevelsEq, .refl⟩

/-! ### 2. Term / Level / Name Builder Entry Points (`str_name`, `num_name`, `level`, `node`) -/

theorem str_name_env {inp inp' : parse.Input} {pre n : U32} {part : Str}
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    env.Environment.str_name inp.env pre part = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem num_name_env {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    env.Environment.num_name inp.env pre part = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.num_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

private theorem input_name_intern_sound {t : term.Terms} {ev ev' : env.Environment}
    {key : env.NameKey} {n : U32} {buf buf' : String} {rows : U32 → Option env.Decl}
    {ctx : synthetic.Context} (hnt : NameTablesOK ev) (hE : EnvOK t ev ctx rows)
    (run : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' ∧
    ArenaExtends ev.names ev'.names ∧ NameTablesOK ev' ∧ EnvOK t ev' ctx rows ∧
    ArenaExtends ev.name_keys ev'.name_keys := by
  have kept := intern_name_kept run
  have grow := intern_name_grow run
  have keep := intern_name_keep run
  have cells := intern_name_cells run
  obtain ⟨tables, _, _, keys⟩ := intern_name_tables hnt run
  exact ⟨kept, grow, keep, cells, (keep hnt.1).2, tables,
    hE.intern kept grow keep cells (intern_name_map_flat run), keys⟩

/-- `parse.Input.str_name` with the compact interner disabled keeps declarations and
non-environment fields, preserves the name-table and environment invariants, and extends
both name arenas. -/
theorem input_str_name_sound {inp inp' : parse.Input} {pre n : U32} {part : Str}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  obtain ⟨call, frame⟩ := str_name_env h
  obtain ⟨_, _, run⟩ := str_name_intern hc call
  refine ⟨frame, ?_⟩
  have terms : inp'.t = inp.t := by rw [frame]
  rw [terms]
  exact input_name_intern_sound hnt hE run

/-- `parse.Input.num_name` with the compact interner disabled keeps declarations and
non-environment fields, preserves the name-table and environment invariants, and extends
both name arenas. -/
theorem input_num_name_sound {inp inp' : parse.Input} {pre n : U32}
    {part : num_bigint.biguint.BigUint} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  obtain ⟨call, frame⟩ := num_name_env h
  obtain ⟨_, _, run⟩ := num_name_intern hc call
  refine ⟨frame, ?_⟩
  have terms : inp'.t = inp.t := by rw [frame]
  rw [terms]
  exact input_name_intern_sound hnt hE run

/-- `parse.Input.level` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.u.levels`, and installs `lv` at `idx`. -/
theorem input_level_sound {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with u := inp'.t.u } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
    arenaCell inp'.t.u.levels idx.val = some lv ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have htl : term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.level at h
    cases lv with
    | Param _ =>
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hl, rfl⟩
    | Zero | Succ _ | Max _ _ | IMax _ _ =>
      obtain ⟨⟨i2, t1⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hl, rfl⟩
  obtain ⟨hl, hfr⟩ := htl
  obtain ⟨htf, hok', hlw', hinst', hx, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hlenLe : arenaLen inp.t.u.levels ≤ arenaLen inp'.t.u.levels :=
    arenaLen_le_of_extends_wf hlw.mem hlw'.mem hx
  have hscEq : inp'.t.scope = inp.t.scope := by
    have := congrArg term.Terms.scope htf; exact this
  have hevEq : inp'.env = inp.env := by
    have := congrArg parse.Input.env hfr; exact this
  refine ⟨hfr, htf, hok', hlw', hinst', hx, hcell, ?_⟩
  rw [hevEq]
  exact
    { table := hE.table
      tyClosed := fun n d hd => by unfold TermClosed; rw [hscEq]; exact hE.tyClosed n d hd
      valueClosed := fun n d v hints hd hk => by unfold ValueClosed; rw [hscEq]; exact hE.valueClosed n d v hints hd hk
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' => by
        unfold TermClosed; rw [hscEq]; exact hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
      resLevel := fun n d np ni ctors rec refl nst all res i hd hk =>
        Nat.lt_of_lt_of_le (hE.resLevel n d np ni ctors rec refl nst all res i hd hk) hlenLe
      ctorFields := hE.ctorFields
      reservedSafe := hE.reservedSafe
      reservedNamed := hE.reservedNamed
      rowsNamed := hE.rowsNamed
      namesWF := hE.namesWF
      declsFlat := hE.declsFlat
      nameMapFlat := hE.nameMapFlat
      quotKind := hE.quotKind }

/-- `parse.Input.node` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.scope`, and denotes `raw` at `idx`. -/
theorem input_node_sound {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    {raw : RawTerm} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hraw : RawOfNode (termCell inp.t.scope) nd raw)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with scope := inp'.t.scope } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    TermArenasExtend inp.t.scope inp'.t.scope ∧
    RawTermDenotes (termCell inp'.t.scope) idx raw ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have htn : term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.node at h
    cases nd <;> simp only [bind_ok, lift] at h
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
    · obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨⟨i2, t1⟩, hn, hsv⟩ := bind_eq_ok hsv
      cases Result.ok_injective hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hn, rfl⟩
  obtain ⟨hn, hfr⟩ := htn
  obtain ⟨hok', hx, hu, -⟩ := terms_node_store_ok hok hn
  obtain ⟨-, -, -, hden⟩ := terms_node_ok hok.terms hraw hn
  have hsc : ScopeOnly inp.t inp'.t := terms_node_scopeOnly hn
  have hinst' : InstOK inp'.t := hinst.scope_grow hsc hx
  have hlw' : LevelArenaWF inp'.t.u.levels := hu ▸ hlw
  have htf : inp'.t = { inp.t with scope := inp'.t.scope } := by
    unfold term.Terms.node at hn
    obtain ⟨⟨_, _⟩, -, hn⟩ := bind_eq_ok hn
    obtain ⟨_, -, hn⟩ := bind_eq_ok hn
    obtain ⟨-, htEq⟩ := Prod.mk.inj (Result.ok_injective hn)
    rw [← htEq]
  have hevEq : inp'.env = inp.env := by
    have := congrArg parse.Input.env hfr; exact this
  refine ⟨hfr, htf, hok', hlw', hinst', hx, hden, ?_⟩
  rw [hevEq]
  exact
    { table := hE.table
      tyClosed := fun n d hd =>
        let ⟨r, hr, hb⟩ := hE.tyClosed n d hd
        ⟨r, hr.mono hx.cells, hb⟩
      valueClosed := fun n d v hints hd hk =>
        (hE.valueClosed n d v hints hd hk).mono hx.cells
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' =>
        let ⟨raw', hraw', hb⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
        ⟨raw', hraw'.mono hx.cells, hb⟩
      resLevel := hu ▸ hE.resLevel
      ctorFields := hE.ctorFields
      reservedSafe := hE.reservedSafe
      reservedNamed := hE.reservedNamed
      rowsNamed := hE.rowsNamed
      namesWF := hE.namesWF
      declsFlat := hE.declsFlat
      nameMapFlat := hE.nameMapFlat
      quotKind := hE.quotKind }

/-- `verified_arena.Arena.retire` preserves `base`, `tail`, `InMemoryArenaWF`, `arenaLen`, and
every `arenaCell`. -/
theorem arena_retire_ok {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (h : verified_arena.Arena.retire a lease = Result.ok a') :
    a'.base = a.base ∧ a'.tail = a.tail ∧
    arenaLen a' = arenaLen a ∧ (∀ k, arenaCell a' k = arenaCell a k) := by
  unfold verified_arena.Arena.retire at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Length-only universal `U32` witness (`arenaLen allNamesArena ≥ 2^32`) used solely to discharge
`TermNamesIn` when invoking `Layered.Stateful.Phys` frame lemmas. It never supplies a backing or
readable cells. -/
private def allNamesArena : verified_arena.Arena (alloc.sync.Arc Str) :=
  { base := { values := alloc.vec.Vec.new _, len := UScalar.cast .Usize 4294967295#u32, flat := none }
    tail := alloc.slice.Slice.into_vec
      (Std.Array.to_slice (Array.make 1#usize (List.cons (toStr "") List.nil) : Array (alloc.sync.Arc Str) 1#usize))
    «private» := false
    leases := 0#usize }

private theorem arenaLen_allNamesArena : 2 ^ UScalarTy.U32.numBits ≤ arenaLen allNamesArena := by
  unfold arenaLen allNamesArena
  have hc : (UScalar.cast .Usize 4294967295#u32).val = 4294967295 := by scalar_tac
  have ht : (alloc.slice.Slice.into_vec
      (Std.Array.to_slice (Array.make 1#usize (List.cons (toStr "") List.nil) : Array (alloc.sync.Arc Str) 1#usize))).val.length = 1 := rfl
  change 2 ^ UScalarTy.U32.numBits ≤ (UScalar.cast .Usize 4294967295#u32).val + _
  rw [hc, ht]
  decide

private theorem termNamesIn_all (t : term.Terms) : Layered.Stateful.TermNamesIn t allNamesArena := by
  have hge := arenaLen_allNamesArena
  refine ⟨fun _ u _ => ?_, fun _ nd _ => ?_⟩
  · cases u with
    | Param p => exact Nat.lt_of_lt_of_le p.hBounds hge
    | Zero | Succ _ | Max _ _ | IMax _ _ => trivial
  · cases nd with
    | Const n _ => exact Nat.lt_of_lt_of_le n.hBounds hge
    | Proj n _ _ => exact Nat.lt_of_lt_of_le n.hBounds hge
    | _ => trivial

private theorem arena_freeze_tail_nil {α : Type} {a a' : verified_arena.Arena α}
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) : a'.tail.val = [] := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨isEmp, hisEmp, h1⟩ := bind_eq_ok h
  have hisEmpEq : isEmp = a.tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    exact (Result.ok_injective hisEmp).symm
  subst hisEmpEq
  by_cases he : a.tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact List.isEmpty_iff.mp he
  · have hef : a.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at h1
    split at h1
    · cases (Prod.mk.inj (Result.ok_injective h1)).1
    · split at h1
      · cases (Prod.mk.inj (Result.ok_injective h1)).1
      · obtain ⟨⟨base, _⟩, -, h1⟩ := bind_eq_ok h1
        obtain ⟨⟨_, v⟩, happ, h1⟩ := bind_eq_ok h1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
        unfold storage.Base.append at happ
        simp only [lift, bind_ok] at happ
        obtain ⟨⟨vals, back⟩, -, happ⟩ := bind_eq_ok happ
        obtain ⟨b, hb, happ⟩ := bind_eq_ok happ
        have hbeq : b = vals.val.isEmpty := by
          simp only [alloc.vec.Vec.is_empty] at hb
          exact (Result.ok_injective hb).symm
        subst hbeq
        by_cases hve : vals.val.isEmpty = true
        · simp only [hve, ↓reduceIte] at happ
          obtain ⟨_, -, happ⟩ := bind_eq_ok happ
          obtain ⟨_, -, happ⟩ := bind_eq_ok happ
          split at happ
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
            exact List.isEmpty_iff.mp hve
          · obtain ⟨⟨_, v1⟩, hva, happ⟩ := bind_eq_ok happ
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
            unfold alloc.vec.Vec.append at hva
            split at hva
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hva); rfl
            · simp at hva
        · have hvef : vals.val.isEmpty = false := Bool.eq_false_iff.mpr hve
          simp only [hvef, Bool.false_eq_true, ↓reduceIte] at happ
          obtain ⟨⟨_, v1⟩, hva, happ⟩ := bind_eq_ok happ
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
          unfold alloc.vec.Vec.append at hva
          split at hva
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hva); rfl
          · simp at hva

/-- `term.Terms.freeze` preserves `StoreOK`, `LevelArenaWF`, `InstOK`, `termLen`, `termCell`,
and the level arena length and cells, and leaves `packed`, `extra`, and `levels` with empty `tail`. -/
theorem terms_freeze_ok {t t' : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.freeze t = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    (∀ k, termCell t'.scope k = termCell t.scope k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
    termLen t'.scope = termLen t.scope ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    t'.scope.packed.tail.val = [] ∧ t'.scope.extra.tail.val = [] ∧ t'.u.levels.tail.val = [] := by
  obtain ⟨⟨hok', hlw', hinst'⟩, -, haeq, hlvals, -⟩ :=
    Layered.Stateful.terms_freeze_phys_frame ⟨hok, hlw, hinst⟩ (termNamesIn_all t) h
  have hlenN : termLen t'.scope = termLen t.scope := by
    change arenaLen t'.scope.packed = arenaLen t.scope.packed
    rw [← arenaVals_length hok'.terms.store.packed, ← arenaVals_length hok.terms.store.packed, haeq.packed]
  have hlenL : arenaLen t'.u.levels = arenaLen t.u.levels := by
    rw [← arenaVals_length hlw'.mem, ← arenaVals_length hlw.mem, hlvals]
  have hcellN := haeq.cells_eq hok'.terms.store hok.terms.store
  have hcellL : ∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k := fun k => by
    rw [arenaCell_eq_vals hlw'.mem, arenaCell_eq_vals hlw.mem, hlvals]
  have htails : t'.scope.packed.tail.val = [] ∧ t'.scope.extra.tail.val = [] ∧ t'.u.levels.tail.val = [] := by
    unfold term.Terms.freeze at h
    obtain ⟨⟨b, sc⟩, hsc, hc1⟩ := bind_eq_ok h
    obtain ⟨uMb, hm, hc2⟩ := bind_eq_ok hc1
    cases uMb
    have hbt : b = true := by cases b <;> [simp [massert] at hm; rfl]
    subst hbt
    obtain ⟨u, hu, hc3⟩ := bind_eq_ok hc2
    cases Result.ok_injective hc3
    unfold term.Universes.freeze at hu
    obtain ⟨⟨bl, al⟩, hal, hu1⟩ := bind_eq_ok hu
    obtain ⟨uMl, hml, hu2⟩ := bind_eq_ok hu1
    cases uMl
    have hblt : bl = true := by cases bl <;> [simp [massert] at hml; rfl]
    subst hblt
    obtain ⟨⟨_, _⟩, -, hu3⟩ := bind_eq_ok hu2
    obtain ⟨_, -, hu4⟩ := bind_eq_ok hu3
    cases Result.ok_injective hu4
    have hlt := arena_freeze_tail_nil hal
    unfold scope_backend.Storage.freeze at hsc
    obtain ⟨lb0, -, hsc⟩ := bind_eq_ok hsc
    cases lb0
    case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
    simp only [Bool.false_eq_true, ↓reduceIte] at hsc
    obtain ⟨lb1, -, hsc⟩ := bind_eq_ok hsc
    cases lb1
    case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
    simp only [Bool.false_eq_true, ↓reduceIte] at hsc
    obtain ⟨lb2, -, hsc⟩ := bind_eq_ok hsc
    cases lb2
    case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
    simp only [Bool.false_eq_true, ↓reduceIte] at hsc
    obtain ⟨s1, -, hsc⟩ := bind_eq_ok hsc
    obtain ⟨⟨b3, a⟩, ha, hsc⟩ := bind_eq_ok hsc
    simp only [Aeneas.Std.uncurry_apply_pair] at hsc
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, th, ok1⟩, hif, hsc⟩ := bind_eq_ok hsc
    simp only [Aeneas.Std.uncurry_apply_pair] at hsc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsc)
    cases b3
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b4, a7⟩, ha7, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b4
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    have ha1Eq : a7 = a1 := by
      obtain ⟨⟨b5, _⟩, -, hif⟩ := bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases b5
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨b6, _⟩, -, hif⟩ := bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases b6
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨b7, _⟩, -, hif⟩ := bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases b7
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨b8, _⟩, -, hif⟩ := bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases b8
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨b9, _⟩, -, hif⟩ := bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases b9
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨b10, _⟩, -, hif⟩ := bind_eq_ok hif
      simp only [Aeneas.Std.uncurry_apply_pair] at hif
      cases b10
      case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨⟨_, _⟩, -, hif⟩ := bind_eq_ok hif
      exact (Prod.mk.inj (Result.ok_injective hif)).1
    exact ⟨arena_freeze_tail_nil ha, ha1Eq ▸ arena_freeze_tail_nil ha7, hlt⟩
  exact ⟨hok', hlw', hinst', fun k => congrFun hcellN k, hcellL, hlenN, hlenL,
    htails.1, htails.2.1, htails.2.2⟩

end Layered.Check
