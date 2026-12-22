import Layered.Nbe.TableClearable
import Layered.Nbe.IdIndex
import Layered.Nbe.LossyTable
import Layered.Nbe.Reads
import LeapRefinement.Terms.ArenaWF
import LeapRefinement.Terms.MapBacking

/-!
# NBE Store Lifecycle: `StoreClearable`, `init`, `default`, `clear`, `for_context`, `new_local_context`

Route-independent lifecycle proofs for `nbe.Store` at pin `9f5a5d8b4d` (`src/nbe.rs:446-704`):
- `StoreClearable`: every `table.Table` (all 17 scalar tables + 6 array tables in
  `equal`/`unequal`/`incongruent`), both `EnvIndex`es (`frame_ids`, `extended`),
  `NeuIndex` (`neus`), and `Lossy` (`insts`) satisfy their clearability invariants;
- `StoreCachesEmpty` & `StorePostInit`: post-`init` state of every table, index, arena,
  and cache map;
- `store_init_spec`, `store_default_spec`, `store_clear_spec` (retaining `signatures`,
  `native`, and `generation`), `store_for_context_spec` (the generation barrier at
  `nbe.rs:659-665`), and `store_new_local_context_spec` (bumping `context` and clearing
  `insts` while preserving `StoreClearable` and `StoreExtends`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Nbe

private theorem array2_zero_lt {α : Type _} (a : Array α 2#usize) : 0 < a.val.length := by
  rw [a.property]; decide

private theorem array2_one_lt {α : Type _} (a : Array α 2#usize) : 1 < a.val.length := by
  rw [a.property]; decide

/-- Every clearable table, open-addressing index, and epoch-cleared lossy table in `s`
satisfies its physical clearability invariant. -/
structure StoreClearable (s : nbe.Store) : Prop where
  imported : TableClearable s.imported
  frame_ids : IdIndexReady s.frame_ids
  sparse_keys : TableClearable s.sparse_keys
  complete_envs : TableClearable s.complete_envs
  list1 : TableClearable s.list1
  list2 : TableClearable s.list2
  neus : IdIndexReady s.neus
  heads : TableClearable s.heads
  vars : TableClearable s.vars
  insts : LossyReady s.insts
  sorts : TableClearable s.sorts
  extended : IdIndexReady s.extended
  subst_ids : TableClearable s.subst_ids
  subst_levels : TableClearable s.subst_levels
  subst_lists : TableClearable s.subst_lists
  eval : TableClearable s.eval
  consts : TableClearable s.consts
  const_infer : TableClearable s.const_infer
  const_lists : TableClearable s.const_lists
  const_subst_lists : TableClearable s.const_subst_lists
  infer : TableClearable s.infer
  checked : TableClearable s.checked
  equal0 : TableClearable (s.equal.val[0]'(array2_zero_lt s.equal))
  equal1 : TableClearable (s.equal.val[1]'(array2_one_lt s.equal))
  unequal0 : TableClearable (s.unequal.val[0]'(array2_zero_lt s.unequal))
  unequal1 : TableClearable (s.unequal.val[1]'(array2_one_lt s.unequal))
  incongruent0 : TableClearable (s.incongruent.val[0]'(array2_zero_lt s.incongruent))
  incongruent1 : TableClearable (s.incongruent.val[1]'(array2_one_lt s.incongruent))
  valsBound : s.vals.val.length ≤ U32.max
  envsBound : s.envs.val.length ≤ U32.max
  listsBound : s.lists.val.length ≤ U32.max
  substsBound : s.substs.val.length ≤ U32.max
  initialized : s.spines.val ≠ [] → s.vals.val ≠ [] ∧ s.envs.val ≠ []
  uFlat : ∀ fm, (alloc.sync.Arc.deref s.u.map.base).flat = some fm →
    Leap.Refinement.Terms.FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.deref fm).entries

/-- Flat-base well-formedness of a `term.Universes` interner base map. -/
abbrev LevelMapFlatOK (u : term.Universes) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref u.map.base).flat = some fm →
    Leap.Refinement.Terms.FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.deref fm).entries

theorem intern_uFlat {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ} {r : Option U32}
    (hf : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      Leap.Refinement.Terms.FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_store.intern source hints node = ok (r, source', hints')) :
    ∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      Leap.Refinement.Terms.FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries := by
  unfold verified_level_store.intern at h
  obtain ⟨length, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  by_cases hc : b = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    have hpush : ∀ {s : Sum Unit (Option U32 × verified_arena.Arena level_ast.Univ ×
          verified_interner.Interner level_ast.Univ U32)},
        (match s with
          | Sum.inl _ =>
            if length = core.num.Usize.MAX then ok (none, source, hints)
            else do
              let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
              if length > i then ok (none, source, hints)
              else do
                let index ← lift (UScalar.cast .U32 length)
                let source1 ← verified_arena.Arena.push source node
                let hints1 ← verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash
                  level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
                  level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord hints node index
                ok (some index, source1, hints1)
          | Sum.inr v => ok v) = ok (r, source', hints') →
        (s = Sum.inr (r, source', hints') → hints' = hints) →
        ∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
          Leap.Refinement.Terms.FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
            (alloc.sync.Arc.deref fm).entries := by
      intro s hbody hinr
      cases s with
      | inr v =>
        cases Result.ok_injective hbody
        rw [hinr rfl]; exact hf
      | inl _ =>
        dsimp only at hbody
        by_cases hm : length = core.num.Usize.MAX
        · rw [ite_eq_left hm] at hbody; cases Result.ok_injective hbody; exact hf
        · rw [ite_eq_right hm] at hbody
          obtain ⟨i, _, hbody⟩ := bind_eq_ok hbody
          by_cases hg : length > i
          · rw [ite_eq_left hg] at hbody; cases Result.ok_injective hbody; exact hf
          · rw [ite_eq_right hg] at hbody
            obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
            obtain ⟨hints1, hins, hbody⟩ := bind_eq_ok hbody
            cases Result.ok_injective hbody
            intro fm hfm; rw [interner_insert_flat hins] at hfm; exact hf fm hfm
    cases o with
    | none =>
      dsimp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      exact hpush h (fun hsr => by rw [hsr] at hs; simp at hs)
    | some index =>
      dsimp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      refine hpush h (fun hsr => ?_)
      rw [hsr] at hs
      simp only [lift, bind_ok] at hs
      obtain ⟨o1, -, hs⟩ := bind_eq_ok hs
      cases o1 with
      | none => simp at hs
      | some old =>
        simp only [Aeneas.Std.bind_assoc] at hs
        obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
        by_cases hb1 : b1 = true
        · simp only [hb1, ↓reduceIte, bind_ok] at hs
          cases Result.ok_injective hs; rfl
        · simp [hb1] at hs
  · have hbf : b = false := Bool.eq_false_iff.mpr hc
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h; exact hf

theorem universes_level_uFlat {u0 u1 : term.Universes} {node : level_ast.Univ} {r : U32}
    (hf : LevelMapFlatOK u0)
    (h : term.Universes.level u0 node = ok (r, u1)) : LevelMapFlatOK u1 := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, a', m'⟩, hint, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact intern_uFlat hf hint

theorem universes_default_uFlat {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = ok u) : LevelMapFlatOK u := by
  unfold term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, u'⟩, hlv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hfi : LevelMapFlatOK { levels := a, map := i } := by
    unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at hi
    obtain ⟨m, hm, hi⟩ := bind_eq_ok hi
    obtain ⟨arc, harc, hi⟩ := bind_eq_ok hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases Result.ok_injective hi
    unfold storage.Map.Insts.CoreDefaultDefault.default at hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    cases Result.ok_injective hm
    simp only [lift, alloc.sync.Arc.new] at harc
    cases Result.ok_injective harc
    intro fm hfm
    simp [alloc.sync.Arc.deref] at hfm
  exact universes_level_uFlat hfi hlv

theorem StoreClearable.set_val {s : nbe.Store} {i : Usize} {slot : nbe.Slot}
    (h : StoreClearable s) : StoreClearable { s with vals := s.vals.set i slot } :=
  { h with
    valsBound := by simpa [alloc.vec.Vec.set_val_eq] using h.valsBound
    initialized := fun hs => by
      obtain ⟨nonempty, envs⟩ := h.initialized hs
      refine ⟨?_, envs⟩
      intro empty
      have size := congrArg List.length empty
      simp [alloc.vec.Vec.set_val_eq] at size
      exact nonempty size }

/-- Every cache table, index, and clearable map in `s` is empty (leaving `signatures`,
`native`, `generation`, and `list_ids` explicit). -/
structure StoreCachesEmpty (s : nbe.Store) : Prop where
  level_eqs : s.level_eqs.contents.entries = []
  imported : ∀ k v, ¬ TableHas s.imported k v
  frame_ids : ∀ h, ¬ EnvIndexHas s.frame_ids h
  exact_vars : s.exact_vars.contents.entries = []
  sparse_envs : s.sparse_envs.contents.entries = []
  sparse_keys : ∀ k v, ¬ TableHas s.sparse_keys k v
  complete_envs : ∀ k v, ¬ TableHas s.complete_envs k v
  sparse_bytes : s.sparse_bytes = 0#usize
  list1 : ∀ k v, ¬ TableHas s.list1 k v
  list2 : ∀ k v, ¬ TableHas s.list2 k v
  nat_ids : s.nat_ids.contents.entries = []
  neus : ∀ h, ¬ NeuIndexHas s.neus h
  heads : ∀ k v, ¬ TableHas s.heads k v
  vars : ∀ k v, ¬ TableHas s.vars k v
  insts : ∀ k v, ¬ LossyHas s.insts k v
  sorts : ∀ k v, ¬ TableHas s.sorts k v
  prop_val : s.prop_val = nbe.UNUSED
  extended : ∀ h, ¬ EnvIndexHas s.extended h
  subst_ids : ∀ k v, ¬ TableHas s.subst_ids k v
  local_ids : s.local_ids.contents.entries = []
  context : s.context = 0#u32
  literals : s.literals.contents.entries = []
  subst_levels : ∀ k v, ¬ TableHas s.subst_levels k v
  subst_lists : ∀ k v, ¬ TableHas s.subst_lists k v
  eval : ∀ k v, ¬ TableHas s.eval k v
  consts : ∀ k v, ¬ TableHas s.consts k v
  const_infer : ∀ k v, ¬ TableHas s.const_infer k v
  const_lists : ∀ k v, ¬ TableHas s.const_lists k v
  const_subst_lists : ∀ k v, ¬ TableHas s.const_subst_lists k v
  const_types : s.const_types.contents.entries = []
  unfolded : s.unfolded.contents.entries = []
  rules : s.rules.contents.entries = []
  infer : ∀ k v, ¬ TableHas s.infer k v
  types : s.types.contents.entries = []
  checked : ∀ k v, ¬ TableHas s.checked k v
  props : s.props.contents.entries = []
  closed : s.closed.val = []
  equal0 : ∀ k v, ¬ TableHas (s.equal.val[0]'(array2_zero_lt s.equal)) k v
  equal1 : ∀ k v, ¬ TableHas (s.equal.val[1]'(array2_one_lt s.equal)) k v
  unequal0 : ∀ k v, ¬ TableHas (s.unequal.val[0]'(array2_zero_lt s.unequal)) k v
  unequal1 : ∀ k v, ¬ TableHas (s.unequal.val[1]'(array2_one_lt s.unequal)) k v
  incongruent0 : ∀ k v, ¬ TableHas (s.incongruent.val[0]'(array2_zero_lt s.incongruent)) k v
  incongruent1 : ∀ k v, ¬ TableHas (s.incongruent.val[1]'(array2_one_lt s.incongruent)) k v
  scopes : s.scopes.contents.entries = []
  last_scope_id : s.last_scope.2.2.2 = 0#u32

/-- Canonical root environment node pushed at index `0` by `nbe.Store.init`. -/
def rootEnvNode : nbe.EnvNode :=
  { parent := nbe.ROOT, value := 0#u32, len := 0#u32, subst := nbe.NONE,
    link := nbe.ROOT, pruned := nbe.ROOT, presence := 0#u64 }

/-- Canonical empty slice pushed at index `0` of `s.lists` by `nbe.Store.init`. -/
def emptyU32Slice : Slice Std.U32 :=
  Std.Array.to_slice (Std.Array.empty Std.U32 : Array Std.U32 0#usize)

/-- Full structural post-condition of `nbe.Store.init` (and hence `default` and `clear`). -/
structure StorePostInit (s : nbe.Store) : Prop where
  clearable : StoreClearable s
  empty : StoreCachesEmpty s
  vals : s.vals.val = [{ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE }]
  spines : s.spines.val = [{ start := 0#u32, len := 0#u32 }]
  spine_args : s.spine_args.val = []
  envs : s.envs.val = [rootEnvNode]
  frame_values : s.frame_values.val = []
  lists : s.lists.val = [emptyU32Slice]
  nats : s.nats.val = []
  substs : s.substs.val = []
  locals : s.locals.val = []
  list_ids_empty_only : ∀ k v, (k, v) ∈ s.list_ids.contents.entries → k = emptyU32Slice ∧ v = 0#u32

theorem StorePostInit.withGeneration {s : nbe.Store} (h : StorePostInit s) (g : Option Std.U64) :
    StorePostInit { s with generation := g } := by
  cases h with
  | mk hcl hemp hvals hspines hsa henvs hfv hlists hnats hsubsts hlocals hlids =>
    exact ⟨by cases hcl; constructor <;> assumption,
      by cases hemp; constructor <;> assumption,
      hvals, hspines, hsa, henvs, hfv, hlists, hnats, hsubsts, hlocals, hlids⟩

private theorem vec_push_nil {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (hnil : v.val = []) (hp : alloc.vec.Vec.push v x = ok v') :
    v'.val = [x] := by
  have hsp := alloc.vec.Vec.push_spec v x
  rw [hp, WP.spec_ok] at hsp
  have hlt : v.val.length < Usize.max := by
    have hbits := System.Platform.numBits_eq
    rcases hbits with hbits | hbits <;>
      simp [hnil, Usize.max, Usize.numBits, UScalarTy.numBits, hbits]
  simpa [hnil] using hsp hlt

private theorem hashmap_insert_empty_entries {K V S A H : Type}
    {eqI : core.cmp.Eq K} {hashI : core.hash.Hash K} {bhI : core.hash.BuildHasher S H}
    {m m' : std.collections.hash.map.HashMap K V S A} {old : Option V} {k : K} {v : V}
    (hemp : m.contents.entries = [])
    (hins : std.collections.hash.map.HashMap.insert eqI hashI bhI m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → k' = k ∧ v' = v := by
  unfold std.collections.hash.map.HashMap.insert at hins
  rw [hemp] at hins
  simp only [KernelModel.FiniteMap.search, bind_ok] at hins
  obtain ⟨m'', hm'', hok⟩ := bind_eq_ok hins
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  unfold KernelModel.withContents at hm''
  split at hm''
  · cases Result.ok_injective hm''
    intro k' v' hmem
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, hemp,
      List.filter_nil, List.mem_singleton, Prod.mk.injEq] at hmem
    exact hmem
  · exact absurd hm'' (by simp)

/-- `nbe.Store.init` initializes the four sentinel arenas and `list_ids` while preserving
all other fields (`signatures`, `native`, `generation`, and all cache tables). -/
theorem store_init_spec {s s' : nbe.Store}
    (hcl : StoreClearable s) (hemp : StoreCachesEmpty s)
    (hvals : s.vals.val = []) (hspines : s.spines.val = [])
    (hsa : s.spine_args.val = []) (henvs : s.envs.val = [])
    (hfv : s.frame_values.val = []) (hlists : s.lists.val = [])
    (hnats : s.nats.val = []) (hsubsts : s.substs.val = [])
    (hlocals : s.locals.val = []) (hlids : s.list_ids.contents.entries = [])
    (h : nbe.Store.init s = ok s') :
    StorePostInit s' ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, hm⟩, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨⟨?_,
    by cases hemp; constructor <;> assumption,
    vec_push_nil hvals hv, vec_push_nil hspines hv1, hsa,
    vec_push_nil henvs hv2, hfv, vec_push_nil hlists hv3, hnats, hsubsts, hlocals,
    hashmap_insert_empty_entries hlids hhm⟩, rfl, rfl, rfl⟩
  cases hcl
  constructor <;> first | assumption | simp [vec_push_nil hvals hv, vec_push_nil henvs hv2,
    vec_push_nil hlists hv3, U32.max, U32.numBits]

private theorem list2_set_0_get_1 {α : Type _} {l l' : List α} {x0 : α}
    (hl : l.length = 2) (h' : l'.length = 2) (heq : l' = l.set 0 x0) :
    l'[1]'(by omega) = l[1]'(by omega) := by
  match l, hl with
  | [_, _], _ => subst heq; rfl

private theorem list2_set_01 {α : Type _} {l l' : List α} {x0 x1 : α}
    (hl : l.length = 2) (h' : l'.length = 2) (heq : l' = (l.set 0 x0).set 1 x1) :
    l'[0]'(by omega) = x0 ∧ l'[1]'(by omega) = x1 := by
  match l, hl with
  | [_, _], _ => subst heq; exact ⟨rfl, rfl⟩

private theorem array2_default_tables {a : Array (table.Table Unit) 2#usize}
    (h : core.default.DefaultArray.default 2#usize
      (table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault) = ok a) :
    (TableClearable (a.val[0]'(array2_zero_lt a)) ∧ ∀ k v, ¬ TableHas (a.val[0]'(array2_zero_lt a)) k v) ∧
    (TableClearable (a.val[1]'(array2_one_lt a)) ∧ ∀ k v, ¬ TableHas (a.val[1]'(array2_one_lt a)) k v) := by
  unfold core.default.DefaultArray.default at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hcl : TableClearable t := TableClearable.default (C := BuiltinCopy Unit) ht
  have hemp : ∀ k v, ¬ TableHas t k v := table_default_empty (C := BuiltinCopy Unit) ht
  simp only [Array.repeat]
  exact ⟨⟨hcl, hemp⟩, ⟨hcl, hemp⟩⟩

private theorem array2_clear_tables {a a' : Array (table.Table Unit) 2#usize}
    {t0 t0' t1 t1' : table.Table Unit} {b0 b1}
    (h0 : TableClearable (a.val[0]'(array2_zero_lt a))) (h1 : TableClearable (a.val[1]'(array2_one_lt a)))
    (hm0 : Array.index_mut_usize a 0#usize = ok (t0, b0))
    (hc0 : table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t0 = ok t0')
    (hm1 : Array.index_mut_usize (b0 t0') 1#usize = ok (t1, b1))
    (hc1 : table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t1 = ok t1')
    (heq : b1 t1' = a') :
    (TableClearable (a'.val[0]'(array2_zero_lt a')) ∧ ∀ k v, ¬ TableHas (a'.val[0]'(array2_zero_lt a')) k v) ∧
    (TableClearable (a'.val[1]'(array2_one_lt a')) ∧ ∀ k v, ¬ TableHas (a'.val[1]'(array2_one_lt a')) k v) := by
  subst heq
  have hlen : a.val.length = 2 := a.property
  have hsp0 := Array.index_mut_usize_spec a 0#usize (by simp [hlen])
  rw [hm0, WP.spec_ok] at hsp0
  obtain ⟨ht0, hb0⟩ := hsp0
  have hlenB0 : (b0 t0').val.length = 2 := (b0 t0').property
  have hsp1 := Array.index_mut_usize_spec (b0 t0') 1#usize (by simp [hlenB0])
  rw [hm1, WP.spec_ok] at hsp1
  obtain ⟨ht1, hb1⟩ := hsp1
  have ht0' : t0 = a.val[0]'(array2_zero_lt a) := ht0
  have hb0' : (b0 t0').val = a.val.set 0 t0' := by rw [hb0]; simp
  have ht1' : t1 = a.val[1]'(array2_one_lt a) := by
    rw [ht1]
    exact list2_set_0_get_1 hlen hlenB0 hb0'
  subst ht0'; subst ht1'
  have hcl0 := h0.clear hc0
  have hemp0 := table_clear_empty h0 hc0
  have hcl1 := h1.clear hc1
  have hemp1 := table_clear_empty h1 hc1
  have hval' : (b1 t1').val = (a.val.set 0 t0').set 1 t1' := by
    rw [hb1]; simp [hb0']
  obtain ⟨hget0, hget1⟩ := list2_set_01 hlen (b1 t1').property hval'
  rw [hget0, hget1]
  exact ⟨⟨hcl0, hemp0⟩, ⟨hcl1, hemp1⟩⟩

private theorem vec_default_val {α : Type} {x : alloc.vec.Vec α}
    (hx : alloc.vec.Vec.Insts.CoreDefaultDefault.default α = ok x) : x.val = [] := by
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hx
  cases Result.ok_injective hx
  simp [alloc.vec.Vec.new]

private theorem hashmap_default_entries {K V : Type}
    {x : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hx : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok x) :
    x.contents.entries = [] := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hx
  obtain ⟨_, _, hx⟩ := bind_eq_ok hx
  cases Result.ok_injective hx
  rfl

private theorem vec_clear_val {α : Type} {x y : alloc.vec.Vec α}
    (hxy : alloc.vec.Vec.clear alloc.alloc.Global x = ok y) : y.val = [] := by
  unfold alloc.vec.Vec.clear at hxy
  cases Result.ok_injective hxy
  simp [alloc.vec.Vec.new]

private theorem hashmap_clear_entries {K V S A : Type}
    {x y : std.collections.hash.map.HashMap K V S A}
    (hxy : std.collections.hash.map.HashMap.clear x = ok y) : y.contents.entries = [] := by
  unfold std.collections.hash.map.HashMap.clear at hxy
  cases Result.ok_injective hxy
  rfl

private structure StorePreInit1 where
  u : term.Universes
  level_eqs : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global
  imported : table.Table U32
  vals : alloc.vec.Vec nbe.Slot
  spines : alloc.vec.Vec nbe.Spine
  spine_args : alloc.vec.Vec nbe.V
  envs : alloc.vec.Vec nbe.EnvNode
  frame_values : alloc.vec.Vec nbe.V
  frame_ids : nbe.env_index.IdIndex nbe.EnvId
  pruned_cache : nbe.PrunedCache
  exact_vars : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher alloc.alloc.Global
  sparse_envs : std.collections.hash.map.HashMap (U32 × alloc.vec.Vec (U32 × nbe.V)) nbe.EnvId rustc_hash.FxBuildHasher alloc.alloc.Global
  sparse_keys : table.Table nbe.EnvId
  complete_envs : table.Table Unit
  lists : alloc.vec.Vec (Slice U32)
  list1 : table.Table nbe.List
  list2 : table.Table nbe.List
  list_ids : std.collections.hash.map.HashMap (Slice U32) nbe.List rustc_hash.FxBuildHasher alloc.alloc.Global
  nats : alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint)
  nat_ids : std.collections.hash.map.HashMap (alloc.sync.Arc num_bigint.biguint.BigUint) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  substs : alloc.vec.Vec nbe.Subst
  locals : alloc.vec.Vec nbe.LocalInfo
  neus : nbe.env_index.IdIndex nbe.V
  heads : table.Table nbe.V
  vars : table.Table nbe.V
  insts : table.Lossy 16#u32
  sorts : table.Table nbe.V
  uFlat : LevelMapFlatOK u
  level_eqsE : level_eqs.contents.entries = []
  importedR : TableClearable imported
  importedE : ∀ k v, ¬ TableHas imported k v
  valsE : vals.val = []
  spinesE : spines.val = []
  spine_argsE : spine_args.val = []
  envsE : envs.val = []
  frame_valuesE : frame_values.val = []
  frame_idsR : IdIndexReady frame_ids
  frame_idsE : ∀ h, ¬ EnvIndexHas frame_ids h
  exact_varsE : exact_vars.contents.entries = []
  sparse_envsE : sparse_envs.contents.entries = []
  sparse_keysR : TableClearable sparse_keys
  sparse_keysE : ∀ k v, ¬ TableHas sparse_keys k v
  complete_envsR : TableClearable complete_envs
  complete_envsE : ∀ k v, ¬ TableHas complete_envs k v
  listsE : lists.val = []
  list1R : TableClearable list1
  list1E : ∀ k v, ¬ TableHas list1 k v
  list2R : TableClearable list2
  list2E : ∀ k v, ¬ TableHas list2 k v
  list_idsE : list_ids.contents.entries = []
  natsE : nats.val = []
  nat_idsE : nat_ids.contents.entries = []
  substsE : substs.val = []
  localsE : locals.val = []
  neusR : IdIndexReady neus
  neusE : ∀ h, ¬ NeuIndexHas neus h
  headsR : TableClearable heads
  headsE : ∀ k v, ¬ TableHas heads k v
  varsR : TableClearable vars
  varsE : ∀ k v, ¬ TableHas vars k v
  instsR : LossyReady insts
  instsE : ∀ k v, ¬ LossyHas insts k v
  sortsR : TableClearable sorts
  sortsE : ∀ k v, ¬ TableHas sorts k v

private structure StorePreInit2 where
  extended : nbe.env_index.IdIndex nbe.EnvId
  subst_ids : table.Table U32
  local_ids : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  literals : std.collections.hash.map.HashMap U32 nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  subst_levels : table.Table U32
  subst_lists : table.Table nbe.List
  eval : table.Table nbe.V
  consts : table.Table nbe.V
  const_infer : table.Table (nbe.V × nbe.List × U32)
  const_lists : table.Table nbe.List
  const_subst_lists : table.Table nbe.List
  const_types : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  unfolded : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  rules : std.collections.hash.map.HashMap (U32 × U32 × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  infer : table.Table (nbe.V × U32)
  types : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global
  checked : table.Table nbe.V
  props : std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global
  closed : alloc.vec.Vec (Option Bool)
  equal : Array (table.Table Unit) 2#usize
  unequal : Array (table.Table Unit) 2#usize
  incongruent : Array (table.Table Unit) 2#usize
  scopes : std.collections.hash.map.HashMap (alloc.vec.Vec U32 × Bool × Bool) U32 rustc_hash.FxBuildHasher alloc.alloc.Global
  extendedR : IdIndexReady extended
  extendedE : ∀ h, ¬ EnvIndexHas extended h
  subst_idsR : TableClearable subst_ids
  subst_idsE : ∀ k v, ¬ TableHas subst_ids k v
  local_idsE : local_ids.contents.entries = []
  literalsE : literals.contents.entries = []
  subst_levelsR : TableClearable subst_levels
  subst_levelsE : ∀ k v, ¬ TableHas subst_levels k v
  subst_listsR : TableClearable subst_lists
  subst_listsE : ∀ k v, ¬ TableHas subst_lists k v
  evalR : TableClearable eval
  evalE : ∀ k v, ¬ TableHas eval k v
  constsR : TableClearable consts
  constsE : ∀ k v, ¬ TableHas consts k v
  const_inferR : TableClearable const_infer
  const_inferE : ∀ k v, ¬ TableHas const_infer k v
  const_listsR : TableClearable const_lists
  const_listsE : ∀ k v, ¬ TableHas const_lists k v
  const_subst_listsR : TableClearable const_subst_lists
  const_subst_listsE : ∀ k v, ¬ TableHas const_subst_lists k v
  const_typesE : const_types.contents.entries = []
  unfoldedE : unfolded.contents.entries = []
  rulesE : rules.contents.entries = []
  inferR : TableClearable infer
  inferE : ∀ k v, ¬ TableHas infer k v
  typesE : types.contents.entries = []
  checkedR : TableClearable checked
  checkedE : ∀ k v, ¬ TableHas checked k v
  propsE : props.contents.entries = []
  closedE : closed.val = []
  equal0R : TableClearable (equal.val[0]'(array2_zero_lt equal))
  equal0E : ∀ k v, ¬ TableHas (equal.val[0]'(array2_zero_lt equal)) k v
  equal1R : TableClearable (equal.val[1]'(array2_one_lt equal))
  equal1E : ∀ k v, ¬ TableHas (equal.val[1]'(array2_one_lt equal)) k v
  unequal0R : TableClearable (unequal.val[0]'(array2_zero_lt unequal))
  unequal0E : ∀ k v, ¬ TableHas (unequal.val[0]'(array2_zero_lt unequal)) k v
  unequal1R : TableClearable (unequal.val[1]'(array2_one_lt unequal))
  unequal1E : ∀ k v, ¬ TableHas (unequal.val[1]'(array2_one_lt unequal)) k v
  incongruent0R : TableClearable (incongruent.val[0]'(array2_zero_lt incongruent))
  incongruent0E : ∀ k v, ¬ TableHas (incongruent.val[0]'(array2_zero_lt incongruent)) k v
  incongruent1R : TableClearable (incongruent.val[1]'(array2_one_lt incongruent))
  incongruent1E : ∀ k v, ¬ TableHas (incongruent.val[1]'(array2_one_lt incongruent)) k v
  scopesE : scopes.contents.entries = []

private def mkPreInitStore (p1 : StorePreInit1) (p2 : StorePreInit2)
    (lastScope : alloc.vec.Vec U32 × Bool × Bool × U32)
    (native : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (signatures : std.collections.hash.map.HashMap U32 nbe.Signature rustc_hash.FxBuildHasher alloc.alloc.Global)
    (generation : Option U64) (verdictKnown : nbe.Known) : nbe.Store :=
  { u := p1.u, level_eqs := p1.level_eqs, imported := p1.imported, vals := p1.vals,
    spines := p1.spines, spine_args := p1.spine_args, envs := p1.envs,
    frame_values := p1.frame_values, frame_ids := p1.frame_ids, pruned_cache := p1.pruned_cache,
    exact_vars := p1.exact_vars, sparse_envs := p1.sparse_envs, sparse_keys := p1.sparse_keys,
    complete_envs := p1.complete_envs, sparse_bytes := 0#usize, lists := p1.lists,
    lists_bytes := 0#usize, list1 := p1.list1, list2 := p1.list2, list_ids := p1.list_ids,
    nats := p1.nats, nats_bytes := 0#usize, nat_ids := p1.nat_ids, substs := p1.substs, locals := p1.locals,
    neus := p1.neus, heads := p1.heads, vars := p1.vars, insts := p1.insts, sorts := p1.sorts,
    prop_val := nbe.UNUSED, extended := p2.extended, subst_ids := p2.subst_ids,
    local_ids := p2.local_ids, context := 0#u32, literals := p2.literals,
    subst_levels := p2.subst_levels, subst_lists := p2.subst_lists, eval := p2.eval,
    consts := p2.consts, const_infer := p2.const_infer, const_lists := p2.const_lists,
    const_subst_lists := p2.const_subst_lists, const_types := p2.const_types,
    unfolded := p2.unfolded, rules := p2.rules, infer := p2.infer, types := p2.types,
    checked := p2.checked, props := p2.props, closed := p2.closed, equal := p2.equal,
    unequal := p2.unequal, incongruent := p2.incongruent, scopes := p2.scopes,
    last_scope := lastScope, native := native, signatures := signatures,
    generation := generation, verdict_known := verdictKnown }

private theorem store_preInit_clearable (p1 : StorePreInit1) (p2 : StorePreInit2)
    (lastScope native signatures generation verdictKnown) :
    StoreClearable (mkPreInitStore p1 p2 lastScope native signatures generation verdictKnown) :=
  ⟨p1.importedR, p1.frame_idsR, p1.sparse_keysR, p1.complete_envsR, p1.list1R, p1.list2R, p1.neusR,
   p1.headsR, p1.varsR, p1.instsR, p1.sortsR, p2.extendedR, p2.subst_idsR, p2.subst_levelsR,
   p2.subst_listsR, p2.evalR, p2.constsR, p2.const_inferR, p2.const_listsR, p2.const_subst_listsR,
   p2.inferR, p2.checkedR, p2.equal0R, p2.equal1R, p2.unequal0R, p2.unequal1R,
   p2.incongruent0R, p2.incongruent1R,
   by simp [mkPreInitStore, p1.valsE], by simp [mkPreInitStore, p1.envsE],
   by simp [mkPreInitStore, p1.listsE], by simp [mkPreInitStore, p1.substsE],
   fun hs => (hs p1.spinesE).elim, p1.uFlat⟩

private theorem store_preInit_empty (p1 : StorePreInit1) (p2 : StorePreInit2)
    (lastScope : alloc.vec.Vec U32 × Bool × Bool × U32) (hls : lastScope.2.2.2 = 0#u32)
    (native signatures generation verdictKnown) :
    StoreCachesEmpty (mkPreInitStore p1 p2 lastScope native signatures generation verdictKnown) :=
  ⟨p1.level_eqsE, p1.importedE, p1.frame_idsE, p1.exact_varsE, p1.sparse_envsE, p1.sparse_keysE,
   p1.complete_envsE, rfl, p1.list1E, p1.list2E, p1.nat_idsE, p1.neusE, p1.headsE, p1.varsE,
   p1.instsE, p1.sortsE, rfl, p2.extendedE, p2.subst_idsE, p2.local_idsE, rfl, p2.literalsE,
   p2.subst_levelsE, p2.subst_listsE, p2.evalE, p2.constsE, p2.const_inferE, p2.const_listsE,
   p2.const_subst_listsE, p2.const_typesE, p2.unfoldedE, p2.rulesE, p2.inferE, p2.typesE,
   p2.checkedE, p2.propsE, p2.closedE, p2.equal0E, p2.equal1E, p2.unequal0E, p2.unequal1E,
   p2.incongruent0E, p2.incongruent1E, p2.scopesE, hls⟩

private theorem store_preInit_init (p1 : StorePreInit1) (p2 : StorePreInit2)
    {lastScope : alloc.vec.Vec U32 × Bool × Bool × U32} (hls : lastScope.2.2.2 = 0#u32)
    {native signatures generation verdictKnown s'}
    (h : nbe.Store.init (mkPreInitStore p1 p2 lastScope native signatures generation verdictKnown) = ok s') :
    StorePostInit s' ∧ s'.signatures = signatures ∧ s'.native = native ∧ s'.generation = generation :=
  store_init_spec
    (store_preInit_clearable p1 p2 lastScope native signatures generation verdictKnown)
    (store_preInit_empty p1 p2 lastScope hls native signatures generation verdictKnown)
    p1.valsE p1.spinesE p1.spine_argsE p1.envsE p1.frame_valuesE
    p1.listsE p1.natsE p1.substsE p1.localsE p1.list_idsE h

private theorem store_default_part1
    {k : term.Universes →
      std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table U32 → alloc.vec.Vec nbe.Slot → alloc.vec.Vec nbe.Spine → alloc.vec.Vec nbe.V →
      alloc.vec.Vec nbe.EnvNode → alloc.vec.Vec nbe.V → nbe.env_index.IdIndex nbe.EnvId →
      nbe.PrunedCache →
      std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap (U32 × alloc.vec.Vec (U32 × nbe.V)) nbe.EnvId rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table nbe.EnvId → table.Table Unit → alloc.vec.Vec (Slice U32) → table.Table nbe.List → table.Table nbe.List →
      std.collections.hash.map.HashMap (Slice U32) nbe.List rustc_hash.FxBuildHasher alloc.alloc.Global →
      alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint) →
      std.collections.hash.map.HashMap (alloc.sync.Arc num_bigint.biguint.BigUint) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      alloc.vec.Vec nbe.Subst → alloc.vec.Vec nbe.LocalInfo → nbe.env_index.IdIndex nbe.V →
      table.Table nbe.V → table.Table nbe.V → table.Lossy 16#u32 → table.Table nbe.V →
      Result nbe.Store}
    {s : nbe.Store}
    (h : (do
      let u ← term.Universes.Insts.CoreDefaultDefault.default
      let level_eqs ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (U32 × U32) Bool rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let imported ← table.Table.Insts.CoreDefaultDefault.default core.marker.CopyU32 core.default.DefaultU32
      let vals ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.Slot
      let spines ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.Spine
      let spine_args ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.V
      let envs ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.EnvNode
      let frame_values ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.V
      let frame_ids ← nbe.env_index.IdIndex.Insts.CoreDefaultDefault.default nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
      let frame_scratch ← nbe.PrunedCache.Insts.CoreDefaultDefault.default
      let exact_vars ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let sparse_envs ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (U32 × alloc.vec.Vec (U32 × nbe.V)) nbe.EnvId rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let sparse_keys ← table.Table.Insts.CoreDefaultDefault.default nbe.EnvId.Insts.CoreMarkerCopy nbe.EnvId.Insts.CoreDefaultDefault
      let complete_envs ← table.Table.Insts.CoreDefaultDefault.default (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault
      let lists ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Slice U32)
      let list1 ← table.Table.Insts.CoreDefaultDefault.default nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault
      let list2 ← table.Table.Insts.CoreDefaultDefault.default nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault
      let list_ids ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (Slice U32) nbe.List rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let nats ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.sync.Arc num_bigint.biguint.BigUint)
      let nat_ids ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (alloc.sync.Arc num_bigint.biguint.BigUint) nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let substs ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.Subst
      let locals ← alloc.vec.Vec.Insts.CoreDefaultDefault.default nbe.LocalInfo
      let neus ← nbe.env_index.IdIndex.Insts.CoreDefaultDefault.default nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
      let heads ← table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      let vars ← table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      let insts ← table.Lossy.Insts.CoreDefaultDefault.default 16#u32
      let sorts ← table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      k u level_eqs imported vals spines spine_args envs frame_values frame_ids frame_scratch
        exact_vars sparse_envs sparse_keys complete_envs lists list1 list2 list_ids
        nats nat_ids substs locals neus heads vars insts sorts) = ok s) :
    ∃ p : StorePreInit1,
      k p.u p.level_eqs p.imported p.vals p.spines p.spine_args p.envs p.frame_values p.frame_ids p.pruned_cache
        p.exact_vars p.sparse_envs p.sparse_keys p.complete_envs p.lists p.list1 p.list2 p.list_ids
        p.nats p.nat_ids p.substs p.locals p.neus p.heads p.vars p.insts p.sorts = ok s := by
  obtain ⟨u, hU, h⟩ := bind_eq_ok h
  obtain ⟨level_eqs, hLevelEqs, h⟩ := bind_eq_ok h
  obtain ⟨imported, hImported, h⟩ := bind_eq_ok h
  obtain ⟨vals, hVals, h⟩ := bind_eq_ok h
  obtain ⟨spines, hSpines, h⟩ := bind_eq_ok h
  obtain ⟨spine_args, hSpineArgs, h⟩ := bind_eq_ok h
  obtain ⟨envs, hEnvs, h⟩ := bind_eq_ok h
  obtain ⟨frame_values, hFrameValues, h⟩ := bind_eq_ok h
  obtain ⟨frame_ids, hFrameIds, h⟩ := bind_eq_ok h
  obtain ⟨frame_scratch, _, h⟩ := bind_eq_ok h
  obtain ⟨exact_vars, hExactVars, h⟩ := bind_eq_ok h
  obtain ⟨sparse_envs, hSparseEnvs, h⟩ := bind_eq_ok h
  obtain ⟨sparse_keys, hSparseKeys, h⟩ := bind_eq_ok h
  obtain ⟨complete_envs, hCompleteEnvs, h⟩ := bind_eq_ok h
  obtain ⟨lists, hLists, h⟩ := bind_eq_ok h
  obtain ⟨list1, hList1, h⟩ := bind_eq_ok h
  obtain ⟨list2, hList2, h⟩ := bind_eq_ok h
  obtain ⟨list_ids, hListIds, h⟩ := bind_eq_ok h
  obtain ⟨nats, hNats, h⟩ := bind_eq_ok h
  obtain ⟨nat_ids, hNatIds, h⟩ := bind_eq_ok h
  obtain ⟨substs, hSubsts, h⟩ := bind_eq_ok h
  obtain ⟨locals, hLocals, h⟩ := bind_eq_ok h
  obtain ⟨neus, hNeus, h⟩ := bind_eq_ok h
  obtain ⟨heads, hHeads, h⟩ := bind_eq_ok h
  obtain ⟨vars, hVars, h⟩ := bind_eq_ok h
  obtain ⟨insts, hInsts, h⟩ := bind_eq_ok h
  obtain ⟨sorts, hSorts, h⟩ := bind_eq_ok h
  obtain ⟨hFrameIdsReady, hFrameIdsEmpty⟩ := id_index_default_empty envIdCodec hFrameIds
  obtain ⟨hNeusReady, hNeusEmpty⟩ := id_index_default_empty vCodec hNeus
  obtain ⟨hInstsReady, hInstsEmpty⟩ := lossy_default_empty hInsts
  exact ⟨⟨u, level_eqs, imported, vals, spines, spine_args, envs, frame_values, frame_ids, frame_scratch,
    exact_vars, sparse_envs, sparse_keys, complete_envs, lists, list1, list2, list_ids,
    nats, nat_ids, substs, locals, neus, heads, vars, insts, sorts,
    universes_default_uFlat hU, hashmap_default_entries hLevelEqs,
    TableClearable.default hImported, table_default_empty hImported,
    vec_default_val hVals, vec_default_val hSpines, vec_default_val hSpineArgs,
    vec_default_val hEnvs, vec_default_val hFrameValues,
    hFrameIdsReady, hFrameIdsEmpty,
    hashmap_default_entries hExactVars, hashmap_default_entries hSparseEnvs,
    TableClearable.default hSparseKeys, table_default_empty hSparseKeys,
    TableClearable.default hCompleteEnvs, table_default_empty hCompleteEnvs,
    vec_default_val hLists,
    TableClearable.default hList1, table_default_empty hList1,
    TableClearable.default hList2, table_default_empty hList2,
    hashmap_default_entries hListIds, vec_default_val hNats, hashmap_default_entries hNatIds,
    vec_default_val hSubsts, vec_default_val hLocals,
    hNeusReady, hNeusEmpty,
    TableClearable.default hHeads, table_default_empty hHeads,
    TableClearable.default hVars, table_default_empty hVars,
    hInstsReady, hInstsEmpty,
    TableClearable.default hSorts, table_default_empty hSorts⟩, h⟩

private theorem store_default_part2
    {k : nbe.env_index.IdIndex nbe.EnvId → table.Table U32 →
      std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap U32 nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table U32 → table.Table nbe.List → table.Table nbe.V → table.Table nbe.V →
      table.Table (nbe.V × nbe.List × U32) → table.Table nbe.List → table.Table nbe.List →
      std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap (U32 × U32 × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table (nbe.V × U32) →
      std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table nbe.V →
      std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global →
      alloc.vec.Vec (Option Bool) →
      Array (table.Table Unit) 2#usize → Array (table.Table Unit) 2#usize → Array (table.Table Unit) 2#usize →
      std.collections.hash.map.HashMap (alloc.vec.Vec U32 × Bool × Bool) U32 rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap U32 nbe.Signature rustc_hash.FxBuildHasher alloc.alloc.Global →
      Result nbe.Store}
    {s : nbe.Store}
    (h : (do
      let extended ← nbe.env_index.IdIndex.Insts.CoreDefaultDefault.default nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
      let subst_ids ← table.Table.Insts.CoreDefaultDefault.default core.marker.CopyU32 core.default.DefaultU32
      let local_ids ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (U32 × U32 × U32 × Option U32) nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let literals ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let subst_levels ← table.Table.Insts.CoreDefaultDefault.default core.marker.CopyU32 core.default.DefaultU32
      let subst_lists ← table.Table.Insts.CoreDefaultDefault.default nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault
      let eval ← table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      let consts ← table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      let const_infer ← table.Table.Insts.CoreDefaultDefault.default (BuiltinCopy (nbe.V × nbe.List × U32))
        (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
      let const_lists ← table.Table.Insts.CoreDefaultDefault.default nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault
      let const_subst_lists ← table.Table.Insts.CoreDefaultDefault.default nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault
      let const_types ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let unfolded ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let rules ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (U32 × U32 × U32) nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let infer ← table.Table.Insts.CoreDefaultDefault.default (BuiltinCopy (nbe.V × U32))
        (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32)
      let types ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default nbe.V nbe.V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let checked ← table.Table.Insts.CoreDefaultDefault.default nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      let props ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default nbe.V Bool rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let closed ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Option Bool)
      let equal ← core.default.DefaultArray.default 2#usize (table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault)
      let unequal ← core.default.DefaultArray.default 2#usize (table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault)
      let incongruent ← core.default.DefaultArray.default 2#usize (table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault)
      let scopes ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (alloc.vec.Vec U32 × Bool × Bool) U32 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let native ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 Bool rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let signatures ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 nbe.Signature rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      k extended subst_ids local_ids literals subst_levels subst_lists eval consts const_infer
        const_lists const_subst_lists const_types unfolded rules infer types checked props
        closed equal unequal incongruent scopes native signatures) = ok s) :
    ∃ (p : StorePreInit2) (native : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
      (signatures : std.collections.hash.map.HashMap U32 nbe.Signature rustc_hash.FxBuildHasher alloc.alloc.Global),
      native.contents.entries = [] ∧ signatures.contents.entries = [] ∧
      k p.extended p.subst_ids p.local_ids p.literals p.subst_levels p.subst_lists p.eval p.consts p.const_infer
        p.const_lists p.const_subst_lists p.const_types p.unfolded p.rules p.infer p.types p.checked p.props
        p.closed p.equal p.unequal p.incongruent p.scopes native signatures = ok s := by
  obtain ⟨extended, hExtended, h⟩ := bind_eq_ok h
  obtain ⟨subst_ids, hSubstIds, h⟩ := bind_eq_ok h
  obtain ⟨local_ids, hLocalIds, h⟩ := bind_eq_ok h
  obtain ⟨literals, hLiterals, h⟩ := bind_eq_ok h
  obtain ⟨subst_levels, hSubstLevels, h⟩ := bind_eq_ok h
  obtain ⟨subst_lists, hSubstLists, h⟩ := bind_eq_ok h
  obtain ⟨eval, hEval, h⟩ := bind_eq_ok h
  obtain ⟨consts, hConsts, h⟩ := bind_eq_ok h
  obtain ⟨const_infer, hConstInfer, h⟩ := bind_eq_ok h
  obtain ⟨const_lists, hConstLists, h⟩ := bind_eq_ok h
  obtain ⟨const_subst_lists, hConstSubstLists, h⟩ := bind_eq_ok h
  obtain ⟨const_types, hConstTypes, h⟩ := bind_eq_ok h
  obtain ⟨unfolded, hUnfolded, h⟩ := bind_eq_ok h
  obtain ⟨rules, hRules, h⟩ := bind_eq_ok h
  obtain ⟨infer, hInfer, h⟩ := bind_eq_ok h
  obtain ⟨types, hTypes, h⟩ := bind_eq_ok h
  obtain ⟨checked, hChecked, h⟩ := bind_eq_ok h
  obtain ⟨props, hProps, h⟩ := bind_eq_ok h
  obtain ⟨closed, hClosed, h⟩ := bind_eq_ok h
  obtain ⟨equal, hEqual, h⟩ := bind_eq_ok h
  obtain ⟨unequal, hUnequal, h⟩ := bind_eq_ok h
  obtain ⟨incongruent, hIncongruent, h⟩ := bind_eq_ok h
  obtain ⟨scopes, hScopes, h⟩ := bind_eq_ok h
  obtain ⟨native, hNative, h⟩ := bind_eq_ok h
  obtain ⟨signatures, hSignatures, h⟩ := bind_eq_ok h
  obtain ⟨hExtendedReady, hExtendedEmpty⟩ := id_index_default_empty envIdCodec hExtended
  obtain ⟨⟨hEqual0R, hEqual0E⟩, ⟨hEqual1R, hEqual1E⟩⟩ := array2_default_tables hEqual
  obtain ⟨⟨hUnequal0R, hUnequal0E⟩, ⟨hUnequal1R, hUnequal1E⟩⟩ := array2_default_tables hUnequal
  obtain ⟨⟨hIncongruent0R, hIncongruent0E⟩, ⟨hIncongruent1R, hIncongruent1E⟩⟩ := array2_default_tables hIncongruent
  exact ⟨⟨extended, subst_ids, local_ids, literals, subst_levels, subst_lists, eval, consts, const_infer,
    const_lists, const_subst_lists, const_types, unfolded, rules, infer, types, checked, props,
    closed, equal, unequal, incongruent, scopes,
    hExtendedReady, hExtendedEmpty,
    TableClearable.default hSubstIds, table_default_empty hSubstIds,
    hashmap_default_entries hLocalIds, hashmap_default_entries hLiterals,
    TableClearable.default hSubstLevels, table_default_empty hSubstLevels,
    TableClearable.default hSubstLists, table_default_empty hSubstLists,
    TableClearable.default hEval, table_default_empty hEval,
    TableClearable.default hConsts, table_default_empty hConsts,
    TableClearable.default hConstInfer, table_default_empty hConstInfer,
    TableClearable.default hConstLists, table_default_empty hConstLists,
    TableClearable.default hConstSubstLists, table_default_empty hConstSubstLists,
    hashmap_default_entries hConstTypes, hashmap_default_entries hUnfolded, hashmap_default_entries hRules,
    TableClearable.default hInfer, table_default_empty hInfer,
    hashmap_default_entries hTypes,
    TableClearable.default hChecked, table_default_empty hChecked,
    hashmap_default_entries hProps, vec_default_val hClosed,
    hEqual0R, hEqual0E, hEqual1R, hEqual1E, hUnequal0R, hUnequal0E, hUnequal1R, hUnequal1E,
    hIncongruent0R, hIncongruent0E, hIncongruent1R, hIncongruent1E,
    hashmap_default_entries hScopes⟩, native, signatures,
    hashmap_default_entries hNative, hashmap_default_entries hSignatures, h⟩

/-- `nbe.Store.default` produces a `StorePostInit` store with empty `signatures`, empty `native`,
and `generation = none`. -/
theorem store_default_spec {s : nbe.Store}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    StorePostInit s ∧
    s.signatures.contents.entries = [] ∧ s.native.contents.entries = [] ∧ s.generation = none := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at h
  obtain ⟨p1, h⟩ := store_default_part1 h
  obtain ⟨p2, native, signatures, hNativeE, hSignaturesE, h⟩ := store_default_part2 h
  have hinit := store_preInit_init p1 p2 (lastScope := (alloc.vec.Vec.new _, false, false, 0#u32)) rfl h
  exact ⟨hinit.1, hinit.2.1 ▸ hSignaturesE, hinit.2.2.1 ▸ hNativeE, hinit.2.2.2⟩

private theorem store_clear_part1 {s s' : nbe.Store} (hcl : StoreClearable s)
    {k : term.Universes →
      std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table U32 → alloc.vec.Vec nbe.Slot → alloc.vec.Vec nbe.Spine → alloc.vec.Vec nbe.V →
      alloc.vec.Vec nbe.EnvNode → alloc.vec.Vec nbe.V → nbe.env_index.IdIndex nbe.EnvId →
      nbe.PrunedCache →
      std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher alloc.alloc.Global →
      std.collections.hash.map.HashMap (U32 × alloc.vec.Vec (U32 × nbe.V)) nbe.EnvId rustc_hash.FxBuildHasher alloc.alloc.Global →
      table.Table nbe.EnvId → table.Table Unit → alloc.vec.Vec (Slice U32) → table.Table nbe.List → table.Table nbe.List →
      std.collections.hash.map.HashMap (Slice U32) nbe.List rustc_hash.FxBuildHasher alloc.alloc.Global →
      alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint) →
      std.collections.hash.map.HashMap (alloc.sync.Arc num_bigint.biguint.BigUint) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global →
      alloc.vec.Vec nbe.Subst → alloc.vec.Vec nbe.LocalInfo → nbe.env_index.IdIndex nbe.V →
      table.Table nbe.V → table.Table nbe.V → table.Lossy 16#u32 → table.Table nbe.V →
      Result nbe.Store}
    (h : (do
      let u ← term.Universes.Insts.CoreDefaultDefault.default
      let level_eqs ← std.collections.hash.map.HashMap.clear s.level_eqs
      let imported ← table.Table.clear core.marker.CopyU32 core.default.DefaultU32 s.imported
      let vals ← alloc.vec.Vec.clear alloc.alloc.Global s.vals
      let spines ← alloc.vec.Vec.clear alloc.alloc.Global s.spines
      let spine_args ← alloc.vec.Vec.clear alloc.alloc.Global s.spine_args
      let envs ← alloc.vec.Vec.clear alloc.alloc.Global s.envs
      let frame_values ← alloc.vec.Vec.clear alloc.alloc.Global s.frame_values
      let frame_ids ← nbe.env_index.IdIndex.clear nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId s.frame_ids
      let pruned_cache ← nbe.PrunedCache.clear s.pruned_cache
      let exact_vars ← std.collections.hash.map.HashMap.clear s.exact_vars
      let sparse_envs ← std.collections.hash.map.HashMap.clear s.sparse_envs
      let sparse_keys ← table.Table.clear nbe.EnvId.Insts.CoreMarkerCopy nbe.EnvId.Insts.CoreDefaultDefault s.sparse_keys
      let complete_envs ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault s.complete_envs
      let lists ← alloc.vec.Vec.clear alloc.alloc.Global s.lists
      let list1 ← table.Table.clear nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault s.list1
      let list2 ← table.Table.clear nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault s.list2
      let list_ids ← std.collections.hash.map.HashMap.clear s.list_ids
      let nats ← alloc.vec.Vec.clear alloc.alloc.Global s.nats
      let nat_ids ← std.collections.hash.map.HashMap.clear s.nat_ids
      let substs ← alloc.vec.Vec.clear alloc.alloc.Global s.substs
      let locals ← alloc.vec.Vec.clear alloc.alloc.Global s.locals
      let neus ← nbe.env_index.IdIndex.clear nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId s.neus
      let heads ← table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault s.heads
      let vars ← table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault s.vars
      let insts ← table.Lossy.clear s.insts
      let sorts ← table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault s.sorts
      k u level_eqs imported vals spines spine_args envs frame_values frame_ids pruned_cache
        exact_vars sparse_envs sparse_keys complete_envs lists list1 list2 list_ids
        nats nat_ids substs locals neus heads vars insts sorts) = ok s') :
    ∃ p : StorePreInit1,
      k p.u p.level_eqs p.imported p.vals p.spines p.spine_args p.envs p.frame_values p.frame_ids p.pruned_cache
        p.exact_vars p.sparse_envs p.sparse_keys p.complete_envs p.lists p.list1 p.list2 p.list_ids
        p.nats p.nat_ids p.substs p.locals p.neus p.heads p.vars p.insts p.sorts = ok s' := by
  obtain ⟨u, hU, h⟩ := bind_eq_ok h
  obtain ⟨level_eqs, hlevel_eqs, h⟩ := bind_eq_ok h
  obtain ⟨imported, himported, h⟩ := bind_eq_ok h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  obtain ⟨spines, hspines, h⟩ := bind_eq_ok h
  obtain ⟨spine_args, hspine_args, h⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
  obtain ⟨frame_values, hframe_values, h⟩ := bind_eq_ok h
  obtain ⟨frame_ids, hframe_ids, h⟩ := bind_eq_ok h
  obtain ⟨pruned_cache, _, h⟩ := bind_eq_ok h
  obtain ⟨exact_vars, hexact_vars, h⟩ := bind_eq_ok h
  obtain ⟨sparse_envs, hsparse_envs, h⟩ := bind_eq_ok h
  obtain ⟨sparse_keys, hsparse_keys, h⟩ := bind_eq_ok h
  obtain ⟨complete_envs, hcomplete_envs, h⟩ := bind_eq_ok h
  obtain ⟨lists, hlists, h⟩ := bind_eq_ok h
  obtain ⟨list1, hlist1, h⟩ := bind_eq_ok h
  obtain ⟨list2, hlist2, h⟩ := bind_eq_ok h
  obtain ⟨list_ids, hlist_ids, h⟩ := bind_eq_ok h
  obtain ⟨nats, hnats, h⟩ := bind_eq_ok h
  obtain ⟨nat_ids, hnat_ids, h⟩ := bind_eq_ok h
  obtain ⟨substs, hsubsts, h⟩ := bind_eq_ok h
  obtain ⟨locals, hlocals, h⟩ := bind_eq_ok h
  obtain ⟨neus, hneus, h⟩ := bind_eq_ok h
  obtain ⟨heads, hheads, h⟩ := bind_eq_ok h
  obtain ⟨vars, hvars, h⟩ := bind_eq_ok h
  obtain ⟨insts, hinsts, h⟩ := bind_eq_ok h
  obtain ⟨sorts, hsorts, h⟩ := bind_eq_ok h
  obtain ⟨hfiR, hfiE⟩ := id_index_clear_empty envIdCodec hcl.frame_ids hframe_ids
  obtain ⟨hneuR, hneuE⟩ := id_index_clear_empty vCodec hcl.neus hneus
  obtain ⟨hinstR, hinstE⟩ := lossy_clear_empty hcl.insts hinsts
  exact ⟨⟨u, level_eqs, imported, vals, spines, spine_args, envs, frame_values, frame_ids, pruned_cache,
    exact_vars, sparse_envs, sparse_keys, complete_envs, lists, list1, list2, list_ids,
    nats, nat_ids, substs, locals, neus, heads, vars, insts, sorts,
    universes_default_uFlat hU, hashmap_clear_entries hlevel_eqs,
    hcl.imported.clear himported, table_clear_empty hcl.imported himported,
    vec_clear_val hvals, vec_clear_val hspines, vec_clear_val hspine_args,
    vec_clear_val henvs, vec_clear_val hframe_values,
    hfiR, hfiE,
    hashmap_clear_entries hexact_vars, hashmap_clear_entries hsparse_envs,
    hcl.sparse_keys.clear hsparse_keys, table_clear_empty hcl.sparse_keys hsparse_keys,
    hcl.complete_envs.clear hcomplete_envs, table_clear_empty hcl.complete_envs hcomplete_envs,
    vec_clear_val hlists,
    hcl.list1.clear hlist1, table_clear_empty hcl.list1 hlist1,
    hcl.list2.clear hlist2, table_clear_empty hcl.list2 hlist2,
    hashmap_clear_entries hlist_ids, vec_clear_val hnats, hashmap_clear_entries hnat_ids,
    vec_clear_val hsubsts, vec_clear_val hlocals,
    hneuR, hneuE,
    hcl.heads.clear hheads, table_clear_empty hcl.heads hheads,
    hcl.vars.clear hvars, table_clear_empty hcl.vars hvars,
    hinstR, hinstE,
    hcl.sorts.clear hsorts, table_clear_empty hcl.sorts hsorts⟩, h⟩

private theorem store_clear_part2 {s s' : nbe.Store} (hcl : StoreClearable s) (p1 : StorePreInit1)
    (h : (do
      let extended ← nbe.env_index.IdIndex.clear nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId s.extended
      let subst_ids ← table.Table.clear core.marker.CopyU32 core.default.DefaultU32 s.subst_ids
      let local_ids ← std.collections.hash.map.HashMap.clear s.local_ids
      let literals ← std.collections.hash.map.HashMap.clear s.literals
      let subst_levels ← table.Table.clear core.marker.CopyU32 core.default.DefaultU32 s.subst_levels
      let subst_lists ← table.Table.clear nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault s.subst_lists
      let eval ← table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault s.eval
      let consts ← table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault s.consts
      let const_infer ← table.Table.clear (BuiltinCopy (nbe.V × nbe.List × U32))
        (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
        s.const_infer
      let const_lists ← table.Table.clear nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault s.const_lists
      let const_subst_lists ← table.Table.clear nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault s.const_subst_lists
      let const_types ← std.collections.hash.map.HashMap.clear s.const_types
      let unfolded ← std.collections.hash.map.HashMap.clear s.unfolded
      let rules ← std.collections.hash.map.HashMap.clear s.rules
      let infer ← table.Table.clear (BuiltinCopy (nbe.V × U32))
        (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32) s.infer
      let types ← std.collections.hash.map.HashMap.clear s.types
      let checked ← table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault s.checked
      let props ← std.collections.hash.map.HashMap.clear s.props
      let closed ← alloc.vec.Vec.clear alloc.alloc.Global s.closed
      let (t, index_mut_back) ← Array.index_mut_usize s.equal 0#usize
      let t1 ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t
      let equal := index_mut_back t1
      let (t2, index_mut_back1) ← Array.index_mut_usize equal 1#usize
      let t3 ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t2
      let (t4, index_mut_back2) ← Array.index_mut_usize s.unequal 0#usize
      let t5 ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t4
      let unequal := index_mut_back2 t5
      let (t6, index_mut_back3) ← Array.index_mut_usize unequal 1#usize
      let t7 ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t6
      let (t8, index_mut_back4) ← Array.index_mut_usize s.incongruent 0#usize
      let t9 ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t8
      let incongruent := index_mut_back4 t9
      let (t10, index_mut_back5) ← Array.index_mut_usize incongruent 1#usize
      let t11 ← table.Table.clear (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t10
      let scopes ← std.collections.hash.map.HashMap.clear s.scopes
      let (v, b, b1, _) := s.last_scope
      let equal1 := index_mut_back1 t3
      let unequal1 := index_mut_back3 t7
      let incongruent1 := index_mut_back5 t11
      nbe.Store.init
        { s with
          u := p1.u, level_eqs := p1.level_eqs, imported := p1.imported, vals := p1.vals,
          spines := p1.spines, spine_args := p1.spine_args, envs := p1.envs,
          frame_values := p1.frame_values, frame_ids := p1.frame_ids, pruned_cache := p1.pruned_cache,
          exact_vars := p1.exact_vars, sparse_envs := p1.sparse_envs, sparse_keys := p1.sparse_keys,
          complete_envs := p1.complete_envs, sparse_bytes := 0#usize, lists := p1.lists,
          lists_bytes := 0#usize, list1 := p1.list1, list2 := p1.list2, list_ids := p1.list_ids,
          nats := p1.nats, nats_bytes := 0#usize, nat_ids := p1.nat_ids, substs := p1.substs, locals := p1.locals,
          neus := p1.neus, heads := p1.heads, vars := p1.vars, insts := p1.insts, sorts := p1.sorts,
          prop_val := nbe.UNUSED, extended, subst_ids, local_ids, context := 0#u32, literals,
          subst_levels, subst_lists, eval, consts, const_infer, const_lists, const_subst_lists,
          const_types, unfolded, rules, infer, types, checked, props, closed, equal := equal1,
          unequal := unequal1, incongruent := incongruent1, scopes, last_scope := (v, b, b1, 0#u32) }) = ok s') :
    StorePostInit s' ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨extended, hextended, h⟩ := bind_eq_ok h
  obtain ⟨subst_ids, hsubst_ids, h⟩ := bind_eq_ok h
  obtain ⟨local_ids, hlocal_ids, h⟩ := bind_eq_ok h
  obtain ⟨literals, hliterals, h⟩ := bind_eq_ok h
  obtain ⟨subst_levels, hsubst_levels, h⟩ := bind_eq_ok h
  obtain ⟨subst_lists, hsubst_lists, h⟩ := bind_eq_ok h
  obtain ⟨eval, heval, h⟩ := bind_eq_ok h
  obtain ⟨consts, hconsts, h⟩ := bind_eq_ok h
  obtain ⟨const_infer, hconst_infer, h⟩ := bind_eq_ok h
  obtain ⟨const_lists, hconst_lists, h⟩ := bind_eq_ok h
  obtain ⟨const_subst_lists, hconst_subst_lists, h⟩ := bind_eq_ok h
  obtain ⟨const_types, hconst_types, h⟩ := bind_eq_ok h
  obtain ⟨unfolded, hunfolded, h⟩ := bind_eq_ok h
  obtain ⟨rules, hrules, h⟩ := bind_eq_ok h
  obtain ⟨infer, hinfer, h⟩ := bind_eq_ok h
  obtain ⟨types, htypes, h⟩ := bind_eq_ok h
  obtain ⟨checked, hchecked, h⟩ := bind_eq_ok h
  obtain ⟨props, hprops, h⟩ := bind_eq_ok h
  obtain ⟨closed, hclosed, h⟩ := bind_eq_ok h
  obtain ⟨⟨te0, be0⟩, hme0, h⟩ := bind_eq_ok h
  obtain ⟨te0', hce0, h⟩ := bind_eq_ok h
  obtain ⟨⟨te1, be1⟩, hme1, h⟩ := bind_eq_ok h
  obtain ⟨te1', hce1, h⟩ := bind_eq_ok h
  obtain ⟨⟨tu0, bu0⟩, hmu0, h⟩ := bind_eq_ok h
  obtain ⟨tu0', hcu0, h⟩ := bind_eq_ok h
  obtain ⟨⟨tu1, bu1⟩, hmu1, h⟩ := bind_eq_ok h
  obtain ⟨tu1', hcu1, h⟩ := bind_eq_ok h
  obtain ⟨⟨ti0, bi0⟩, hmi0, h⟩ := bind_eq_ok h
  obtain ⟨ti0', hci0, h⟩ := bind_eq_ok h
  obtain ⟨⟨ti1, bi1⟩, hmi1, h⟩ := bind_eq_ok h
  obtain ⟨ti1', hci1, h⟩ := bind_eq_ok h
  obtain ⟨scopes, hscopes, h⟩ := bind_eq_ok h
  rcases hls : s.last_scope with ⟨ls_v, ls_b, ls_b1, ls_id⟩
  rw [hls] at h
  dsimp only at h
  obtain ⟨hextR, hextE⟩ := id_index_clear_empty envIdCodec hcl.extended hextended
  obtain ⟨⟨he0R, he0E⟩, ⟨he1R, he1E⟩⟩ := array2_clear_tables hcl.equal0 hcl.equal1 hme0 hce0 hme1 hce1 rfl
  obtain ⟨⟨hu0R, hu0E⟩, ⟨hu1R, hu1E⟩⟩ := array2_clear_tables hcl.unequal0 hcl.unequal1 hmu0 hcu0 hmu1 hcu1 rfl
  obtain ⟨⟨hi0R, hi0E⟩, ⟨hi1R, hi1E⟩⟩ := array2_clear_tables hcl.incongruent0 hcl.incongruent1 hmi0 hci0 hmi1 hci1 rfl
  let p2 : StorePreInit2 :=
    ⟨extended, subst_ids, local_ids, literals, subst_levels, subst_lists, eval, consts, const_infer,
     const_lists, const_subst_lists, const_types, unfolded, rules, infer, types, checked, props,
     closed, be1 te1', bu1 tu1', bi1 ti1', scopes,
     hextR, hextE,
     hcl.subst_ids.clear hsubst_ids, table_clear_empty hcl.subst_ids hsubst_ids,
     hashmap_clear_entries hlocal_ids, hashmap_clear_entries hliterals,
     hcl.subst_levels.clear hsubst_levels, table_clear_empty hcl.subst_levels hsubst_levels,
     hcl.subst_lists.clear hsubst_lists, table_clear_empty hcl.subst_lists hsubst_lists,
     hcl.eval.clear heval, table_clear_empty hcl.eval heval,
     hcl.consts.clear hconsts, table_clear_empty hcl.consts hconsts,
     hcl.const_infer.clear hconst_infer, table_clear_empty hcl.const_infer hconst_infer,
     hcl.const_lists.clear hconst_lists, table_clear_empty hcl.const_lists hconst_lists,
     hcl.const_subst_lists.clear hconst_subst_lists, table_clear_empty hcl.const_subst_lists hconst_subst_lists,
     hashmap_clear_entries hconst_types, hashmap_clear_entries hunfolded, hashmap_clear_entries hrules,
     hcl.infer.clear hinfer, table_clear_empty hcl.infer hinfer,
     hashmap_clear_entries htypes,
     hcl.checked.clear hchecked, table_clear_empty hcl.checked hchecked,
     hashmap_clear_entries hprops, vec_clear_val hclosed,
     he0R, he0E, he1R, he1E, hu0R, hu0E, hu1R, hu1E, hi0R, hi0E, hi1R, hi1E,
     hashmap_clear_entries hscopes⟩
  exact store_preInit_init p1 p2 (lastScope := (ls_v, ls_b, ls_b1, 0#u32)) rfl
    (native := s.native) (signatures := s.signatures) (generation := s.generation)
    (verdictKnown := s.verdict_known) h

/-- `nbe.Store.clear` on a clearable store re-establishes `StorePostInit` while preserving
`signatures`, `native`, and `generation` verbatim (generation-scoped cache retention). -/
theorem store_clear_spec {s s' : nbe.Store} (hcl : StoreClearable s)
    (h : nbe.Store.clear s = ok s') :
    StorePostInit s' ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.clear at h
  obtain ⟨p1, h⟩ := store_clear_part1 hcl h
  exact store_clear_part2 hcl p1 h

private theorem option_name_eq (x y : Option U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y =
      ok (decide (x = y)) := by
  cases x <;> cases y <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      liftFun2, core.cmp.impls.PartialEqU32.eq]

private theorem and_then_decide (p q : Prop) [Decidable p] [Decidable q] :
    (if p then ok (decide q) else ok false) = ok (decide (p ∧ q)) := by
  by_cases hp : p <;> simp [hp]

/-- The extracted cache-key comparison examines every field of the resolved builtins. -/
theorem verdict_known_eq (a b : nbe.Known) :
    nbe.Known.Insts.CoreCmpPartialEqKnown.eq a b =
      ok (@decide (a = b) (Classical.propDecidable _)) := by
  classical
  cases a
  cases b
  simp only [nbe.Known.Insts.CoreCmpPartialEqKnown.eq, option_name_eq, bind_ok,
    decide_eq_true_eq, and_then_decide, nbe.Known.mk.injEq]

theorem keep_verdicts_for_spec (s : nbe.Store) (k : nbe.Known) :
    nbe.Store.keep_verdicts_for s k =
      @ite _ (s.verdict_known = k) (Classical.propDecidable _) (ok s)
        (do let vs ← std.collections.hash.map.HashMap.clear s.native
            ok { s with native := vs, verdict_known := k }) := by
  classical
  unfold nbe.Store.keep_verdicts_for core.cmp.PartialEq.ne.trait_default
  change (do let b ← (do let same ← nbe.Known.Insts.CoreCmpPartialEqKnown.eq s.verdict_known k
                         ok (!same))
             if b then _ else _) = _
  rw [verdict_known_eq]
  by_cases hk : s.verdict_known = k <;> simp [hk]

/-- The key selects the native map independently of the generation that selected the value store. -/
theorem store_for_context_spec {s s' : nbe.Store} {ctx : synthetic.Context}
    (h : nbe.Store.for_context s ctx = ok s') :
    ∃ k base vs, synthetic.Context.impl.known ctx = ok k ∧
      ((s.generation = none ∨ s.generation = some ctx.generation) → base = s) ∧
      (∀ g, s.generation = some g → g ≠ ctx.generation →
        ∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
          base = { fresh with native := s.native, verdict_known := s.verdict_known }) ∧
      (s.verdict_known = k → vs = s.native) ∧
      (s.verdict_known ≠ k → std.collections.hash.map.HashMap.clear s.native = ok vs) ∧
      s' = { base with native := vs, generation := some ctx.generation, verdict_known := k } := by
  classical
  suffices hbase : ∃ base, ((s.generation = none ∨ s.generation = some ctx.generation) → base = s) ∧
      (∀ g, s.generation = some g → g ≠ ctx.generation →
        ∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
          base = { fresh with native := s.native, verdict_known := s.verdict_known }) ∧
      base.native = s.native ∧ base.verdict_known = s.verdict_known ∧
      (do let k ← synthetic.Context.impl.known ctx
          let out ← nbe.Store.keep_verdicts_for base k
          ok { out with generation := some ctx.generation }) = ok s' by
    obtain ⟨base, same, reset, hn, hk, tail⟩ := hbase
    obtain ⟨k, hctx, tail⟩ := bind_eq_ok tail
    obtain ⟨out, hout, tail⟩ := bind_eq_ok tail
    cases Result.ok_injective tail
    rw [keep_verdicts_for_spec, hk] at hout
    by_cases eq : s.verdict_known = k
    · simp only [eq, ↓reduceIte] at hout
      cases Result.ok_injective hout
      exact ⟨k, base, base.native, hctx, same, reset, fun _ => hn, fun ne => (ne eq).elim,
        by rw [← eq, ← hk]⟩
    · simp only [ite_eq_right eq] at hout
      obtain ⟨vs, hm, hout⟩ := bind_eq_ok hout
      cases Result.ok_injective hout
      exact ⟨k, base, vs, hctx, same, reset, fun he => (eq he).elim, fun _ => hn ▸ hm, rfl⟩
  unfold nbe.Store.for_context at h
  obtain ⟨changed, hc, h⟩ := bind_eq_ok h
  unfold core.option.Option.is_some_and at hc
  by_cases retained : s.generation = none ∨ s.generation = some ctx.generation
  · have noChange : changed = false := by
      rcases retained with hg | hg <;> rw [hg] at hc
      · exact (Result.ok_injective hc).symm
      · simpa [nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool,
          nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once] using
          (Result.ok_injective hc).symm
    subst changed
    refine ⟨s, fun _ => rfl, ?_, rfl, rfl, h⟩
    intro g hg hne
    rcases retained with he | he <;> rw [hg] at he
    · cases he
    · exact (hne (Option.some.inj he)).elim
  · cases hg : s.generation with
    | none => exact (retained (.inl hg)).elim
    | some g =>
      have hne : g ≠ ctx.generation := fun he => retained (.inr (he ▸ hg))
      rw [hg] at hc
      unfold nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
        nbe.Store.for_context.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once at hc
      cases Result.ok_injective hc
      simp only [bne_iff_ne, ite_eq_left hne] at h
      obtain ⟨⟨map, _⟩, htake, h⟩ := bind_eq_ok h
      unfold core.mem.take at htake
      obtain ⟨_, _, htake⟩ := bind_eq_ok htake
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htake)
      obtain ⟨fresh, hf, h⟩ := bind_eq_ok h
      exact ⟨_, fun hd => (retained (hg ▸ hd)).elim, fun _ _ _ => ⟨fresh, hf, rfl⟩, rfl, rfl, h⟩

/-- `nbe.Store.new_local_context` bumps `context` by 1 and clears `insts`, preserving
`StoreClearable`, `StoreExtends` on every reading, `signatures`, `native`, and `generation`. -/
theorem store_new_local_context_spec {s s' : nbe.Store} (hcl : StoreClearable s)
    (h : nbe.Store.new_local_context s = ok s') :
    StoreClearable s' ∧
    (∀ k v, ¬ LossyHas s'.insts k v) ∧
    s'.context.val = s.context.val + 1 ∧
    (∀ env, StoreExtends ⟨s, env⟩ ⟨s', env⟩) ∧
    s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.new_local_context at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hlR, hlE⟩ := lossy_clear_empty hcl.insts hl
  have hadd : i.val = s.context.val + 1 := by
    simpa using Leap.Refinement.Models.uscalar_checked_add_expect_val hi
  refine ⟨{ hcl with insts := hlR }, hlE, hadd, fun env => ?_, rfl, rfl, rfl⟩
  exact ⟨fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx,
    fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx,
    fun _ _ hx => hx, fun _ _ hx => hx⟩

/-! ### Scratch index reset

Each frame is born with empty indices. A checkpoint reuses their buffers
after clearing every occupied entry, before reassigning any arena ID. -/

namespace Physical.Region

structure ScratchReady (s : nbe.region.ScratchTables) : Prop where
  neus : IdIndexReady s.neus
  extended : IdIndexReady s.extended
  frame_ids : IdIndexReady s.frame_ids
  sorts : TableClearable s.sorts
  vars : TableClearable s.vars
  heads : TableClearable s.heads
  subst_ids : TableClearable s.subst_ids
  eval : TableClearable s.eval
  whnf : TableClearable s.whnf
  unfolded : TableClearable s.unfolded
  infer : TableClearable s.infer
  checked : TableClearable s.checked
  equal0 : TableClearable (s.equal.val[0]'(array2_zero_lt s.equal))
  equal1 : TableClearable (s.equal.val[1]'(array2_one_lt s.equal))
  unequal0 : TableClearable (s.unequal.val[0]'(array2_zero_lt s.unequal))
  unequal1 : TableClearable (s.unequal.val[1]'(array2_one_lt s.unequal))
  incongruent0 : TableClearable (s.incongruent.val[0]'(array2_zero_lt s.incongruent))
  incongruent1 : TableClearable (s.incongruent.val[1]'(array2_one_lt s.incongruent))

structure ScratchEmpty (s : nbe.region.ScratchTables) : Prop where
  neus : ∀ id, ¬ IdIndexHas vCodec s.neus id
  extended : ∀ id, ¬ IdIndexHas envIdCodec s.extended id
  frame_ids : ∀ id, ¬ IdIndexHas envIdCodec s.frame_ids id
  sorts : ∀ key v, ¬ TableHas s.sorts key v
  vars : ∀ key v, ¬ TableHas s.vars key v
  heads : ∀ key v, ¬ TableHas s.heads key v
  nat_ids : s.nat_ids.contents.entries = []
  subst_ids : ∀ key v, ¬ TableHas s.subst_ids key v
  literals : s.literals.contents.entries = []
  closures : s.closures.contents.entries = []
  sparse_envs : s.sparse_envs.contents.entries = []
  eval : ∀ key v, ¬ TableHas s.eval key v
  whnf : ∀ key v, ¬ TableHas s.whnf key v
  unfolded : ∀ key v, ¬ TableHas s.unfolded key v
  infer : ∀ key v, ¬ TableHas s.infer key v
  types : s.types.contents.entries = []
  checked : ∀ key v, ¬ TableHas s.checked key v
  props : s.props.contents.entries = []
  equal0 : ∀ key v, ¬ TableHas (s.equal.val[0]'(array2_zero_lt s.equal)) key v
  equal1 : ∀ key v, ¬ TableHas (s.equal.val[1]'(array2_one_lt s.equal)) key v
  unequal0 : ∀ key v, ¬ TableHas (s.unequal.val[0]'(array2_zero_lt s.unequal)) key v
  unequal1 : ∀ key v, ¬ TableHas (s.unequal.val[1]'(array2_one_lt s.unequal)) key v
  incongruent0 : ∀ key v, ¬ TableHas (s.incongruent.val[0]'(array2_zero_lt s.incongruent)) key v
  incongruent1 : ∀ key v, ¬ TableHas (s.incongruent.val[1]'(array2_one_lt s.incongruent)) key v
  expensive_whnf : s.expensive_whnf.val = []

theorem scratch_default {out : nbe.region.ScratchTables}
    (call : nbe.region.ScratchTables.Insts.CoreDefaultDefault.default = ok out) : ScratchReady out ∧ ScratchEmpty out := by
  unfold nbe.region.ScratchTables.Insts.CoreDefaultDefault.default at call
  obtain ⟨_, call_neus, call⟩ := bind_eq_ok call
  obtain ⟨_, call_extended, call⟩ := bind_eq_ok call
  obtain ⟨_, call_frame_ids, call⟩ := bind_eq_ok call
  obtain ⟨_, call_sorts, call⟩ := bind_eq_ok call
  obtain ⟨_, call_vars, call⟩ := bind_eq_ok call
  obtain ⟨_, call_heads, call⟩ := bind_eq_ok call
  obtain ⟨_, call_nat_ids, call⟩ := bind_eq_ok call
  obtain ⟨_, call_subst_ids, call⟩ := bind_eq_ok call
  obtain ⟨_, call_literals, call⟩ := bind_eq_ok call
  obtain ⟨_, call_closures, call⟩ := bind_eq_ok call
  obtain ⟨_, call_sparse_envs, call⟩ := bind_eq_ok call
  obtain ⟨_, call_eval, call⟩ := bind_eq_ok call
  obtain ⟨_, call_whnf, call⟩ := bind_eq_ok call
  obtain ⟨_, call_unfolded, call⟩ := bind_eq_ok call
  obtain ⟨_, call_infer, call⟩ := bind_eq_ok call
  obtain ⟨_, call_types, call⟩ := bind_eq_ok call
  obtain ⟨_, call_checked, call⟩ := bind_eq_ok call
  obtain ⟨_, call_props, call⟩ := bind_eq_ok call
  obtain ⟨_, call_equal, call⟩ := bind_eq_ok call
  obtain ⟨_, call_unequal, call⟩ := bind_eq_ok call
  obtain ⟨_, call_incongruent, call⟩ := bind_eq_ok call
  obtain ⟨_, call_expensive_whnf, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have neus := id_index_default_empty vCodec call_neus
  have extended := id_index_default_empty envIdCodec call_extended
  have frame_ids := id_index_default_empty envIdCodec call_frame_ids
  obtain ⟨equal0, equal1⟩ := array2_default_tables call_equal
  obtain ⟨unequal0, unequal1⟩ := array2_default_tables call_unequal
  obtain ⟨incongruent0, incongruent1⟩ := array2_default_tables call_incongruent
  constructor
  · exact ⟨neus.1,
      extended.1,
      frame_ids.1,
      TableClearable.default call_sorts,
      TableClearable.default call_vars,
      TableClearable.default call_heads,
      TableClearable.default call_subst_ids,
      TableClearable.default call_eval,
      TableClearable.default call_whnf,
      TableClearable.default call_unfolded,
      TableClearable.default call_infer,
      TableClearable.default call_checked,
      equal0.1,
      equal1.1,
      unequal0.1,
      unequal1.1,
      incongruent0.1,
      incongruent1.1⟩
  · exact ⟨neus.2,
      extended.2,
      frame_ids.2,
      table_default_empty call_sorts,
      table_default_empty call_vars,
      table_default_empty call_heads,
      hashmap_default_entries call_nat_ids,
      table_default_empty call_subst_ids,
      hashmap_default_entries call_literals,
      hashmap_default_entries call_closures,
      hashmap_default_entries call_sparse_envs,
      table_default_empty call_eval,
      table_default_empty call_whnf,
      table_default_empty call_unfolded,
      table_default_empty call_infer,
      hashmap_default_entries call_types,
      table_default_empty call_checked,
      hashmap_default_entries call_props,
      equal0.2,
      equal1.2,
      unequal0.2,
      unequal1.2,
      incongruent0.2,
      incongruent1.2,
      vec_default_val call_expensive_whnf⟩

theorem scratch_clear {s out : nbe.region.ScratchTables}
    (ready : ScratchReady s)
    (call : nbe.region.ScratchTables.clear s = ok out) : ScratchReady out ∧ ScratchEmpty out := by
  unfold nbe.region.ScratchTables.clear at call
  obtain ⟨_, call_neus, call⟩ := bind_eq_ok call
  obtain ⟨_, call_extended, call⟩ := bind_eq_ok call
  obtain ⟨_, call_frame_ids, call⟩ := bind_eq_ok call
  obtain ⟨_, call_sorts, call⟩ := bind_eq_ok call
  obtain ⟨_, call_vars, call⟩ := bind_eq_ok call
  obtain ⟨_, call_heads, call⟩ := bind_eq_ok call
  obtain ⟨_, call_nat_ids, call⟩ := bind_eq_ok call
  obtain ⟨_, call_subst_ids, call⟩ := bind_eq_ok call
  obtain ⟨_, call_literals, call⟩ := bind_eq_ok call
  obtain ⟨_, call_closures, call⟩ := bind_eq_ok call
  obtain ⟨_, call_sparse_envs, call⟩ := bind_eq_ok call
  obtain ⟨_, call_eval, call⟩ := bind_eq_ok call
  obtain ⟨_, call_whnf, call⟩ := bind_eq_ok call
  obtain ⟨_, call_unfolded, call⟩ := bind_eq_ok call
  obtain ⟨_, call_infer, call⟩ := bind_eq_ok call
  obtain ⟨_, call_types, call⟩ := bind_eq_ok call
  obtain ⟨_, call_checked, call⟩ := bind_eq_ok call
  obtain ⟨_, call_props, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, equalRead0, call⟩ := bind_eq_ok call
  obtain ⟨_, equalClear0, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, equalRead1, call⟩ := bind_eq_ok call
  obtain ⟨_, equalClear1, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, unequalRead0, call⟩ := bind_eq_ok call
  obtain ⟨_, unequalClear0, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, unequalRead1, call⟩ := bind_eq_ok call
  obtain ⟨_, unequalClear1, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, incongruentRead0, call⟩ := bind_eq_ok call
  obtain ⟨_, incongruentClear0, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, incongruentRead1, call⟩ := bind_eq_ok call
  obtain ⟨_, incongruentClear1, call⟩ := bind_eq_ok call
  obtain ⟨_, call_expensive_whnf, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have neus := id_index_clear_empty vCodec ready.neus call_neus
  have extended := id_index_clear_empty envIdCodec ready.extended call_extended
  have frame_ids := id_index_clear_empty envIdCodec ready.frame_ids call_frame_ids
  obtain ⟨equal0, equal1⟩ := array2_clear_tables ready.equal0 ready.equal1
    equalRead0 equalClear0 equalRead1 equalClear1 rfl
  obtain ⟨unequal0, unequal1⟩ := array2_clear_tables ready.unequal0 ready.unequal1
    unequalRead0 unequalClear0 unequalRead1 unequalClear1 rfl
  obtain ⟨incongruent0, incongruent1⟩ := array2_clear_tables ready.incongruent0 ready.incongruent1
    incongruentRead0 incongruentClear0 incongruentRead1 incongruentClear1 rfl
  constructor
  · exact ⟨neus.1,
      extended.1,
      frame_ids.1,
      ready.sorts.clear call_sorts,
      ready.vars.clear call_vars,
      ready.heads.clear call_heads,
      ready.subst_ids.clear call_subst_ids,
      ready.eval.clear call_eval,
      ready.whnf.clear call_whnf,
      ready.unfolded.clear call_unfolded,
      ready.infer.clear call_infer,
      ready.checked.clear call_checked,
      equal0.1,
      equal1.1,
      unequal0.1,
      unequal1.1,
      incongruent0.1,
      incongruent1.1⟩
  · exact ⟨neus.2,
      extended.2,
      frame_ids.2,
      table_clear_empty ready.sorts call_sorts,
      table_clear_empty ready.vars call_vars,
      table_clear_empty ready.heads call_heads,
      hashmap_clear_entries call_nat_ids,
      table_clear_empty ready.subst_ids call_subst_ids,
      hashmap_clear_entries call_literals,
      hashmap_clear_entries call_closures,
      hashmap_clear_entries call_sparse_envs,
      table_clear_empty ready.eval call_eval,
      table_clear_empty ready.whnf call_whnf,
      table_clear_empty ready.unfolded call_unfolded,
      table_clear_empty ready.infer call_infer,
      hashmap_clear_entries call_types,
      table_clear_empty ready.checked call_checked,
      hashmap_clear_entries call_props,
      equal0.2,
      equal1.2,
      unequal0.2,
      unequal1.2,
      incongruent0.2,
      incongruent1.2,
      vec_clear_val call_expensive_whnf⟩

end Physical.Region

end Layered.Nbe
