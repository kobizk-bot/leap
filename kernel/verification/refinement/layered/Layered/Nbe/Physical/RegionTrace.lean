import Layered.Nbe.Physical.RegionIndex
import Layered.Nbe.IdIndex

/-! # Source witnesses for the region copy plan

The installation loop reads items in order. Each item records a source
slot and dependencies that can be resolved using the preceding items.
The numeral payload vector grows independently of the item sequence. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

abbrev Payload := alloc.sync.Arc num_bigint.biguint.BigUint
abbrev SubstKeys := std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global

structure Input where
  store : nbe.Store
  keys : SubstKeys
  vals : Usize
  envs : Usize
  substs : Usize
  frames : nbe.env_index.IdIndex nbe.EnvId

inductive Head (s : Input) (xs : List Source) : nbe.Head → nbe.region.EvacHead → Prop where
  | var {lv ty vr} : Planned s.vals (ValueAt xs) ty vr → Head s xs (.Var lv ty) (.Var lv vr)
  | proj {n i r vr} : Planned s.vals (ValueAt xs) r vr → Head s xs (.Proj n i r) (.Proj n i vr)
  | stuck {f vf} : Planned s.vals (ValueAt xs) f vf → Head s xs (.Stuck f) (.Stuck vf)
  | letVal {v tv rv rtv} : Planned s.vals (ValueAt xs) v rv → Planned s.vals (ValueAt xs) tv rtv →
      Head s xs (.Let v tv) (.Let rv rtv)
  | localHead {i} : Head s xs (.Local i) (.Local i)
  | const {n ls c} : Head s xs (.Const n ls c) (.Const n ls c)

inductive Value (s : Input) (xs : List Source) (ns : List Payload) :
    nbe.Val → nbe.region.EvacVal → Prop where
  | neutral {h sp k args node last vs} :
    Head s xs h k →
    s.store.spines.val[sp.val]? = some node → nbe.Spine.«end» node = ok last →
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V) s.store.spine_args
      { start := UScalar.cast .Usize node.start, «end» := last } = ok vs →
    List.Forall₂ (Planned s.vals (ValueAt xs)) vs.val args.val →
    Value s xs ns (.Neutral h sp) (.Neutral k args)
  | lam {d e b er} : PlannedEnv s.envs xs e er → Value s xs ns (.Lam d e b) (.Lam d er b)
  | pi {d e b er} : PlannedEnv s.envs xs e er → Value s xs ns (.Pi d e b) (.Pi d er b)
  | lamType {d e b vr er} : Planned s.vals (ValueAt xs) d vr → PlannedEnv s.envs xs e er →
    Value s xs ns (.LamType d e b) (.LamType vr er b)
  | sort {l} : Value s xs ns (.Sort l) (.Sort l)
  | nat {i j n} : s.store.nats.val[i.val]? = some n → ns[j.val]? = some (alloc.sync.Arc.clone n) →
    Value s xs ns (.Nat i) (.Nat j)
  | str {e} : Value s xs ns (.Str e) (.Str e)

def Cells (s : Input) (xs : List Source) (node : nbe.EnvNode) (count : U32)
    (refs : alloc.vec.Vec nbe.region.ValRef) : Prop :=
  ∃ start values, nbe.EnvNode.frame_start node = ok start ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V) s.store.frame_values
      { start := UScalar.cast .Usize start, «end» := Usize.wrapping_add
          (UScalar.cast .Usize start) (UScalar.cast .Usize count) } = ok values ∧
    List.Forall₂ (Planned s.vals (ValueAt xs)) values.val refs.val

inductive SparseCells (s : Input) (xs : List Source) (node : nbe.EnvNode)
    (refs : alloc.vec.Vec nbe.region.ValRef) : Prop where
  | single {vr} : core.num.U64.is_power_of_two node.presence = ok true →
    Planned s.vals (ValueAt xs) node.value vr → refs.val = [vr] → SparseCells s xs node refs
  | empty : node.presence = 0#u64 → refs.val = [] → SparseCells s xs node refs
  | packed {count} : core.num.U64.is_power_of_two node.presence = ok false →
    node.presence ≠ 0#u64 → core.num.U64.count_ones node.presence = ok count →
    Cells s xs node count refs → SparseCells s xs node refs

inductive Env (s : Input) (xs : List Source) (e : nbe.EnvId) (node : nbe.EnvNode)
    (sr : nbe.region.SubstRef) : nbe.region.EvacItem → Prop where
  | cons {er vr} : nbe.EnvNode.is_cons node = ok true →
    PlannedEnv s.envs xs node.parent er → Planned s.vals (ValueAt xs) node.value vr →
    Env s xs e node sr (.EnvCons er vr node.len sr)
  | dense {refs} : nbe.EnvNode.is_cons node = ok false → nbe.EnvNode.is_dense node = ok true →
    Cells s xs node node.len refs → Env s xs e node sr (.EnvDense node.len sr refs)
  | pruned {er refs indexed} : nbe.EnvNode.is_cons node = ok false → nbe.EnvNode.is_dense node = ok false →
    PlannedEnv s.envs xs node.parent er → SparseCells s xs node refs →
    (indexed = true → EnvIndexHas s.frames e) →
    Env s xs e node sr (.EnvPruned indexed er node.len sr node.presence refs)

inductive Item (s : Input) (ns : List Payload) (xs : List Source) :
    Source → nbe.region.EvacItem → Prop where
  | val {v slot ev stuck} : ¬ UScalar.cast .Usize v < s.vals →
    s.store.vals.val[v.val]? = some slot → Value s xs ns slot.val ev →
    nbe.STUCK = ok stuck →
    Item s ns xs (.value v) (.Val ev (decide (slot.red = stuck)))
  | env {e node sr item} : ¬ UScalar.cast .Usize e < s.envs →
    s.store.envs.val[e.val]? = some node → PlannedSubst s.substs xs node.subst sr →
    Env s xs e node sr item → Item s ns xs (.environment e) item
  | subst {k sb key} : ¬ UScalar.cast .Usize k < s.substs →
    s.store.substs.val[k.val]? = some sb → (k, key) ∈ s.keys.contents.entries →
    Item s ns xs (.substitution k sb.root)
      (.SubstRoot key (alloc.sync.Arc.clone sb.params) sb.levels)

inductive Trace (s : Input) (ns : List Payload) :
    List Source → List nbe.region.EvacItem → List Source → Prop where
  | done {xs} : Trace s ns xs [] xs
  | step {xs ys x i is} : Item s ns xs x i → Trace s ns (xs ++ [x]) is ys →
    Trace s ns xs (i :: is) ys

theorem Trace.length {s ns xs is ys} (tr : Trace s ns xs is ys) :
    ys.length = xs.length + is.length := by
  induction tr with
  | done => rfl
  | step _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

theorem Trace.append {s ns xs is ys x i} (tr : Trace s ns xs is ys) (item : Item s ns ys x i) :
    Trace s ns xs (is ++ [i]) (ys ++ [x]) := by
  induction tr with
  | done => exact .step item .done
  | step head _ ih => exact .step head (ih item)

theorem Value.mono {s ns ns' xs v ev} (value : Value s xs ns v ev) (grow : ns <+: ns') :
    Value s xs ns' v ev := by
  cases value with
  | neutral head spine last args refs => exact .neutral head spine last args refs
  | lam e => exact .lam e
  | pi e => exact .pi e
  | lamType d e => exact .lamType d e
  | sort => exact .sort
  | str => exact .str
  | nat old copied =>
    refine .nat old ?_
    obtain ⟨suffix, rfl⟩ := grow
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp copied).1]
    exact copied

theorem Item.mono {s ns ns' xs x i} (h : Item s ns xs x i) (grow : ns <+: ns') :
    Item s ns' xs x i := by
  cases h with
  | val after read value stuck =>
    exact .val after read (value.mono grow) stuck
  | env after read subst env => exact .env after read subst env
  | subst after read key => exact .subst after read key

theorem Trace.mono {s ns ns' xs is ys} (h : Trace s ns xs is ys) (grow : ns <+: ns') :
    Trace s ns' xs is ys := by
  induction h with
  | done => exact .done
  | step head _ ih => exact .step (head.mono grow) ih

def Edge (s : Input) (v w : nbe.V) : Prop :=
  ∃ slot, s.store.vals.val[v.val]? = some slot ∧ slot.whnf_or_domain ≠ nbe.NONE ∧
    w = slot.whnf_or_domain

def Built (s : Input) (items : alloc.vec.Vec nbe.region.EvacItem)
    (nats : alloc.vec.Vec Payload) (values envs substs : Index)
    (pending : alloc.vec.Vec (nbe.V × nbe.V)) : Prop :=
  ∃ xs, Trace s nats.val [] items.val xs ∧ Indexed (ValueAt xs) values ∧
    Indexed (EnvAt xs) envs ∧ Indexed (SubstAt xs) substs ∧
    ∀ p ∈ pending.val, Edge s p.1 p.2

/-- Chasing dense frame cells can only add work. The borrowed store is returned intact. -/
theorem dense_store
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
    live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals
    seen_envs pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 e b5 i7
    en start «end» s2 i8} :
    ∀ iter work out after,
      nbe.region.Engine.evacuate_loop0_loop0_loop0_loop1 iter t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2
      i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count vals_mark envs_mark substs_mark frames items
      nats val_map env_map subst_map seen_vals seen_envs pending_stamps work evacuated_vals s1 pass_roots
      extra_roots pass collect_stamps root i6 e b5 i7 en start «end» s2 i8 = ok (out, after) → after = s1
      := by
  partial_induct nbe.region.Engine.evacuate_loop0_loop0_loop0_loop1
  intro loop ih iter work out after call
  dsimp only at call
  obtain ⟨⟨item, next⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  | some v =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · exact ih _ _ _ _ call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        exact ih _ _ _ _ call
    · exact ih _ _ _ _ call

/-- The same read-only guarantee holds for a multi-cell sparse frame. -/
theorem pruned_store
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
    live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals
    seen_envs pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 e b5 i7
    en start «end» s2 ei i8} :
    ∀ iter work out after,
      nbe.region.Engine.evacuate_loop0_loop0_loop0_loop2 iter t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2
      i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count vals_mark envs_mark substs_mark frames items
      nats val_map env_map subst_map seen_vals seen_envs pending_stamps work evacuated_vals s1 pass_roots
      extra_roots pass collect_stamps root i6 e b5 i7 en start «end» s2 ei i8 = ok (out, after) → after =
      s1 := by
  partial_induct nbe.region.Engine.evacuate_loop0_loop0_loop0_loop2
  intro loop ih iter work out after call
  dsimp only at call
  obtain ⟨⟨item, next⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  | some v =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · exact ih _ _ _ _ call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        exact ih _ _ _ _ call
    · exact ih _ _ _ _ call

end Layered.Nbe.Physical.Region
