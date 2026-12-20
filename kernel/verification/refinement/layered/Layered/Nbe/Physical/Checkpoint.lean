import Layered.Nbe.Physical.RegionFrame
import Layered.Nbe.Physical.Inv

/-!
# Checkpoint Rollback, Trial-Eval Drain, and WHNF Trail Stamping (`Checkpoint`)

Proves the three structural state-transition theorems needed by `whnf` / `scoped_whnf`:
1. **`checkpoint_new_spec` & `checkpoint_restore_spec`**: `ReductionCheckpoint.{new, restore}`
   rolls back value/env/spine/cache arenas to `en0` while keeping monotonic level/list/scope
   tables from `en1` and stamping `v.whnf_or_domain := out`, preserving `EnginePost W G Δ en0 en2 G1`.
2. **`scoped_whnf_loop_spec`**: draining `trial_evals` into `s.eval` preserves `EnginePost`
   on both commit (`Ok`) and error (`Err`) exits.
3. **`whnf_walk_loop0_spec`**: stamping `whnf_or_domain := cur` along a neutral trail preserves
   `EnginePost`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Exact-Identity Clone Helpers -/

private theorem list_take_eq_of_prefix {α : Type} {xs ys : List α}
    (h : ∀ (i : Nat) (x : α), xs[i]? = some x → ys[i]? = some x) :
    ys.take xs.length = xs := by
  have hlen : xs.length ≤ ys.length := by
    by_cases h0 : xs.length = 0
    · omega
    · have hlt : xs.length - 1 < xs.length := by omega
      have hget := h (xs.length - 1) (xs[xs.length - 1]'hlt) (List.getElem?_eq_getElem hlt)
      have := (List.getElem?_eq_some_iff.mp hget).1
      omega
  apply List.ext_getElem
  · rw [List.length_take]; omega
  · intro i hi1 hi2
    rw [List.getElem_take]
    have h1 := h i (xs[i]'hi2) (List.getElem?_eq_getElem hi2)
    rw [List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1

/-- A vector is determined by the list of elements in its slice. -/
theorem vec_ext {α : Type} {v₁ v₂ : alloc.vec.Vec α} (h : v₁.val = v₂.val) : v₁ = v₂ := by
  cases v₁; cases v₂; congr 1; exact Slice.ext _ _ h

private theorem eq_ok_of_wp_eq {α : Type} {r : Result α} {a : α}
    (h : r ⦃ fun x => a = x ⦄) : r = ok a := by
  cases r with
  | ret x =>
    have hx : a = x := (WP.spec_ok _).mp h
    subst hx; rfl
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem vec_mk_val {α : Type} (s : Slice α) :
    ({ slice := s } : alloc.vec.Vec α).val = s.val := rfl

private theorem vec_index_mut_usize_spec {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x y : α} {back : α → alloc.vec.Vec α}
    (hget : v.val[i.val]? = some x)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (y, back)) :
    y = x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hlt : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [hz, WP.spec_ok] at hsp
  have hget' : v.val[i.val]? = some z := by
    rw [List.getElem?_eq_getElem hlt, ← hsp]
  exact ⟨Option.some.inj (hget'.symm.trans hget), rfl⟩

private theorem vec_truncate_eq_of_prefix {α : Type} {A : Type} {v0 v1 v' : alloc.vec.Vec α}
    (hpre : ∀ (i : Nat) (x : α), v0.val[i]? = some x → v1.val[i]? = some x)
    (h : alloc.vec.Vec.truncate A v1 (alloc.vec.Vec.len v0) = ok v') :
    v' = v0 := by
  unfold alloc.vec.Vec.truncate at h
  cases Result.ok_injective h
  apply vec_ext
  simpa [alloc.vec.Vec.from, alloc.vec.Vec.len, vec_mk_val, Slice.from_val] using
    list_take_eq_of_prefix hpre

private theorem vec_clone_id {α : Type} {inst : core.clone.Clone α}
    (hcl : ∀ x : α, inst.clone x = ok x) {v v' : alloc.vec.Vec α}
    (h : alloc.vec.CloneVec.clone inst v = ok v') : v' = v := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => hcl x)
  rw [hs, WP.spec_ok] at hsp
  cases v; congr 1; exact hsp.symm

private theorem vec_clone_eq {α : Type} {inst : core.clone.Clone α}
    (hcl : ∀ x : α, inst.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  have hsp := Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => hcl x)
  have hs : Slice.clone inst.clone v.slice = ok v.slice := eq_ok_of_wp_eq hsp
  unfold alloc.vec.CloneVec.clone
  rw [hs]
  simp

private theorem array_clone_eq {α : Type} {N : Usize} {inst : core.clone.Clone α}
    (hcl : ∀ x : α, inst.clone x = ok x) (a : Array α N) :
    core.array.CloneArray.clone inst a = ok a :=
  eq_ok_of_wp_eq (core.array.CloneArray.clone_spec inst a (fun x _ => hcl x))

private theorem array_clone_id {α : Type} {N : Usize} {inst : core.clone.Clone α}
    (hcl : ∀ x : α, inst.clone x = ok x) {a a' : Array α N}
    (h : core.array.CloneArray.clone inst a = ok a') : a' = a := by
  have hsp := core.array.CloneArray.clone_spec inst a (fun x _ => hcl x)
  rw [h, WP.spec_ok] at hsp
  exact hsp.symm

private theorem cloneEntries_id {K V : Type} {ck : core.clone.Clone K} {cv : core.clone.Clone V}
    (hk : ∀ k : K, ck.clone k = ok k) (hv : ∀ v : V, cv.clone v = ok v) :
    ∀ xs : List (K × V), KernelModel.cloneEntries ck cv xs = ok xs
  | [] => rfl
  | (k, v) :: xs => by
    simp only [KernelModel.cloneEntries, hk, hv, cloneEntries_id hk hv xs, bind_ok]

private theorem hashmap_clone_id {K V S A : Type}
    {ck : core.clone.Clone K} {cv : core.clone.Clone V}
    {cs : core.clone.Clone S} {ca : core.clone.Clone A}
    (hk : ∀ k : K, ck.clone k = ok k) (hv : ∀ v : V, cv.clone v = ok v)
    {m m' : std.collections.hash.map.HashMap K V S A}
    (h : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca m = ok m') :
    m' = m := by
  unfold std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone at h
  rw [cloneEntries_id hk hv m.contents.entries] at h
  simp only [bind_ok] at h
  unfold KernelModel.clonedContents at h
  rw [dite_eq_left_of_eq_true (eq_true m.contents.unique)] at h
  simp only [bind_ok] at h
  rw [dite_eq_left_of_eq_true (eq_true m.sizeBound)] at h
  exact (Result.ok_injective h).symm

private theorem slot_clone_eq {T : Type} {ck : core.clone.Clone T}
    (hcl : ∀ x : T, ck.clone x = ok x) (s : table.Slot T) :
    (table.Slot.Insts.CoreCloneClone ck).clone s = ok s := by
  unfold table.Slot.Insts.CoreCloneClone table.Slot.Insts.CoreCloneClone.clone
  dsimp only
  rw [array_clone_eq (fun _ => rfl) s.key, bind_ok, hcl s.value, bind_ok]

private theorem table_clone_eq {T : Type} {ck : core.clone.Clone T} {cp : core.marker.Copy T}
    (hcl : ∀ x : T, ck.clone x = ok x) (t : table.Table T) :
    table.Table.Insts.CoreCloneClone.clone ck cp t = ok t := by
  unfold table.Table.Insts.CoreCloneClone.clone
  rw [vec_clone_eq (slot_clone_eq hcl) t.slots]
  simp only [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU32.clone, hcl, bind_ok]

private theorem table_clone_id {T : Type} {ck : core.clone.Clone T} {cp : core.marker.Copy T}
    (hcl : ∀ x : T, ck.clone x = ok x) {t t' : table.Table T}
    (h : table.Table.Insts.CoreCloneClone.clone ck cp t = ok t') : t' = t := by
  rw [table_clone_eq hcl t] at h
  exact (Result.ok_injective h).symm

private theorem id_index_clone_id {I : Type} {ck : core.clone.Clone I} {inst : nbe.env_index.NonZeroId I}
    {x x' : nbe.env_index.IdIndex I}
    (h : nbe.env_index.IdIndex.Insts.CoreCloneClone.clone ck inst x = ok x') : x' = x := by
  unfold nbe.env_index.IdIndex.Insts.CoreCloneClone.clone at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hvEq := vec_clone_id (fun _ => rfl) hv
  subst hvEq
  simp only [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU32.clone,
    core.marker.PhantomData.Insts.CoreCloneClone.clone, bind_ok] at h
  exact (Result.ok_injective h).symm

private theorem clone_v_id (v : nbe.V) : nbe.V.Insts.CoreCloneClone.clone v = ok v := rfl
private theorem clone_envId_id (e : nbe.EnvId) : nbe.EnvId.Insts.CoreCloneClone.clone e = ok e := rfl
private theorem clone_list_id (l : nbe.List) : nbe.List.Insts.CoreCloneClone.clone l = ok l := rfl
private theorem clone_u32_id (x : U32) : core.clone.CloneU32.clone x = ok x := rfl
private theorem clone_bool_id (x : Bool) : core.clone.CloneBool.clone x = ok x := rfl
private theorem clone_slot_id (s : nbe.Slot) : nbe.Slot.Insts.CoreCloneClone.clone s = ok s := rfl
private theorem clone_envNode_id (n : nbe.EnvNode) : nbe.EnvNode.Insts.CoreCloneClone.clone n = ok n := rfl
private theorem clone_builtin_id {α : Type} (x : α) : (BuiltinClone α).clone x = ok x := rfl
private theorem clone_arc_biguint_id (a : alloc.sync.Arc num_bigint.biguint.BigUint) :
    (core.clone.CloneArc num_bigint.biguint.BigUint).clone a = ok a := rfl

/-! ### 2. `ReductionCheckpoint.new` Specification -/

/-- `ReductionCheckpoint.new en` snapshots every rolled-back arena length and table
with exact equality. -/
theorem checkpoint_new_spec {en : nbe.Engine} {cp : nbe.reduction.ReductionCheckpoint}
    (h : nbe.reduction.ReductionCheckpoint.new en = ok cp) :
    cp.vals = en.s.vals ∧
    cp.spines = alloc.vec.Vec.len en.s.spines ∧
    cp.spine_args = alloc.vec.Vec.len en.s.spine_args ∧
    cp.envs = en.s.envs ∧
    cp.frame_values = alloc.vec.Vec.len en.s.frame_values ∧
    cp.frame_ids = en.s.frame_ids ∧
    cp.exact_vars = en.s.exact_vars ∧
    cp.sparse_envs = en.s.sparse_envs ∧
    cp.sparse_keys = en.s.sparse_keys ∧
    cp.complete_envs = en.s.complete_envs ∧
    cp.nats = alloc.vec.Vec.len en.s.nats ∧
    cp.nat_ids = en.s.nat_ids ∧
    cp.substs = alloc.vec.Vec.len en.s.substs ∧
    cp.locals = alloc.vec.Vec.len en.s.locals ∧
    cp.neus = en.s.neus ∧
    cp.heads = en.s.heads ∧
    cp.vars = en.s.vars ∧
    cp.sorts = en.s.sorts ∧
    cp.extended = en.s.extended ∧
    cp.subst_ids = en.s.subst_ids ∧
    cp.local_ids = en.s.local_ids ∧
    cp.literals = en.s.literals ∧
    cp.subst_levels = en.s.subst_levels ∧
    cp.subst_lists = en.s.subst_lists ∧
    cp.eval = en.s.eval ∧
    cp.consts = en.s.consts ∧
    cp.const_infer = en.s.const_infer ∧
    cp.const_subst_lists = en.s.const_subst_lists ∧
    cp.const_types = en.s.const_types ∧
    cp.unfolded = en.s.unfolded ∧
    cp.rules = en.s.rules ∧
    cp.infer = en.s.infer ∧
    cp.types = en.s.types ∧
    cp.checked = en.s.checked ∧
    cp.props = en.s.props ∧
    cp.closed = en.s.closed ∧
    cp.equal = en.s.equal ∧
    cp.unequal = en.s.unequal ∧
    cp.incongruent = en.s.incongruent ∧
    cp.local_infer = en.local_infer ∧
    cp.local_eval = en.local_eval ∧
    cp.local_values = en.local_values := by
  unfold nbe.reduction.ReductionCheckpoint.new at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨ei, hei, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨hm1, hhm1, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨hm2, hhm2, h⟩ := bind_eq_ok h
  obtain ⟨ni, hni, h⟩ := bind_eq_ok h
  obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
  obtain ⟨t3, ht3, h⟩ := bind_eq_ok h
  obtain ⟨t4, ht4, h⟩ := bind_eq_ok h
  obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
  obtain ⟨t5, ht5, h⟩ := bind_eq_ok h
  obtain ⟨hm3, hhm3, h⟩ := bind_eq_ok h
  obtain ⟨hm4, hhm4, h⟩ := bind_eq_ok h
  obtain ⟨t6, ht6, h⟩ := bind_eq_ok h
  obtain ⟨t7, ht7, h⟩ := bind_eq_ok h
  obtain ⟨t8, ht8, h⟩ := bind_eq_ok h
  obtain ⟨t9, ht9, h⟩ := bind_eq_ok h
  obtain ⟨t10, ht10, h⟩ := bind_eq_ok h
  obtain ⟨t11, ht11, h⟩ := bind_eq_ok h
  obtain ⟨hm5, hhm5, h⟩ := bind_eq_ok h
  obtain ⟨hm6, hhm6, h⟩ := bind_eq_ok h
  obtain ⟨hm7, hhm7, h⟩ := bind_eq_ok h
  obtain ⟨t12, ht12, h⟩ := bind_eq_ok h
  obtain ⟨hm8, hhm8, h⟩ := bind_eq_ok h
  obtain ⟨t13, ht13, h⟩ := bind_eq_ok h
  obtain ⟨hm10, hhm10, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  obtain ⟨t14, ht14, h⟩ := bind_eq_ok h
  obtain ⟨t15, ht15, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have htabUnit : ∀ x : table.Table Unit,
      (table.Table.Insts.CoreCloneClone (BuiltinClone Unit) (BuiltinCopy Unit)).clone x = ok x := fun x =>
    table_clone_eq (cp := BuiltinCopy Unit) clone_builtin_id x
  have hcloneOptV : ∀ x : Option nbe.V, (core.option.Option.Insts.CoreCloneClone nbe.V.Insts.CoreCloneClone).clone x = ok x := by
    intro x; cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, nbe.V.Insts.CoreCloneClone.clone]
  have hcloneOptBool : ∀ x : Option Bool, (core.option.Option.Insts.CoreCloneClone core.clone.CloneBool).clone x = ok x := by
    intro x; cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone]
  exact
    ⟨vec_clone_id clone_slot_id hv, rfl, rfl, vec_clone_id clone_envNode_id hv1, rfl,
     id_index_clone_id hei,
     hashmap_clone_id clone_u32_id (vec_clone_eq clone_u32_id) hhm,
     hashmap_clone_id clone_builtin_id clone_envId_id hhm1,
     table_clone_id clone_envId_id ht, table_clone_id clone_builtin_id ht1,
     rfl, hashmap_clone_id clone_arc_biguint_id clone_v_id hhm2, rfl, rfl,
     id_index_clone_id hni, table_clone_id clone_v_id ht2, table_clone_id clone_v_id ht3,
     table_clone_id clone_v_id ht4, id_index_clone_id hei1, table_clone_id clone_u32_id ht5,
     hashmap_clone_id clone_builtin_id clone_v_id hhm3,
     hashmap_clone_id clone_u32_id clone_v_id hhm4, table_clone_id clone_u32_id ht6,
     table_clone_id clone_list_id ht7, table_clone_id clone_v_id ht8, table_clone_id clone_v_id ht9,
     table_clone_id clone_builtin_id ht10, table_clone_id clone_list_id ht11,
     hashmap_clone_id clone_builtin_id clone_v_id hhm5,
     hashmap_clone_id clone_builtin_id clone_v_id hhm6,
     hashmap_clone_id clone_builtin_id clone_v_id hhm7,
     table_clone_id clone_builtin_id ht12, hashmap_clone_id clone_v_id clone_v_id hhm8,
     table_clone_id clone_v_id ht13,
     hashmap_clone_id clone_v_id clone_bool_id hhm10,
     vec_clone_id hcloneOptBool hv2,
     array_clone_id htabUnit ha, array_clone_id htabUnit ha1, array_clone_id htabUnit ha2,
     table_clone_id clone_v_id ht14, table_clone_id clone_v_id ht15,
     vec_clone_id hcloneOptV hv3⟩

/-! ### 3. `match_capacity` Specifications (`Table`, `NeuIndex`, `EnvIndex`) -/

theorem table_match_capacity_spec {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}
    {working : table.Table T} :
    ∀ {t t' : table.Table T},
      TableClearable t →
      table.Table.match_capacity C D t working = ok t' →
      TableClearable t' ∧ ∀ k v, TableHas t' k v → TableHas t k v := by
  unfold table.Table.match_capacity
  partial_induct table.Table.match_capacity_loop
  intro loop ih t t' hcl h
  dsimp only at h
  split at h
  · obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨hcl1, hsub1⟩ := ih (hcl.grow ht1) h
    exact ⟨hcl1, fun k v hk => grow_has ht1 (hsub1 k v hk)⟩
  · cases Result.ok_injective h
    exact ⟨hcl, fun _ _ hk => hk⟩

private theorem pruned_cache_clear_spec {pc pc' : nbe.PrunedCache}
    (h : nbe.PrunedCache.clear pc = ok pc') :
    ∀ sl ∈ pc'.slots.val, sl.env = nbe.ROOT ∧ sl.pruned = nbe.ROOT := by
  unfold nbe.PrunedCache.clear at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · rename_i h0
    cases Result.ok_injective h
    have hnil : pc.slots.val = [] := List.isEmpty_iff.mp h0
    intro sl hmem
    rw [hnil] at hmem
    cases hmem
  · simp only [lift, bind_ok] at h
    obtain ⟨ps, hps, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hfill := core.slice.Slice.fill.spec nbe.PrunedSlot.Insts.CoreCloneClone pc.slots.slice
      ps (by exact (WP.spec_ok _).mpr rfl)
    rw [hs1, WP.spec_ok] at hfill
    unfold nbe.PrunedSlot.Insts.CoreDefaultDefault.default
      nbe.EnvId.Insts.CoreDefaultDefault.default at hps
    simp only [bind_ok] at hps
    cases Result.ok_injective hps
    intro sl hmem
    simp only [vec_mk_val] at hmem
    have heq := (List.mem_replicate.mp (hfill.2 ▸ hmem)).2
    subst heq
    refine ⟨?_, ?_⟩ <;> (apply UScalar.eq_of_val_eq; unfold nbe.ROOT core.default.DefaultU32.default; rfl)

/-! ### 4. `ReductionCheckpoint.restore` Specification (`scoped_whnf` Rollback) -/

theorem checkpoint_restore_extra {W G G1 Δ} {en0 en1 en2 : nbe.Engine}
    (hinv0 : Inv W G Δ en0) (hpost1 : EnginePost W G Δ en0 en1 G1)
    (hx02 : StoreExtends (EngineRd en0) (EngineRd en2))
    (hslotEq : ∀ u, (EngineRd en2).slotVal u = (EngineRd en0).slotVal u)
    (hGloc : G1.locals = G.locals) (hlocs1 : en2.locals = en0.locals)
    (hcpLocIds : en2.s.local_ids = en0.s.local_ids)
    (hcpLocVals : en2.local_values = en0.local_values)
    (hnative : en2.s.native = en1.s.native) (hcpRules : en2.s.rules = en0.s.rules)
    (hstr1 : en2.string_expansion_supported = en1.string_expansion_supported)
    (hcpLocInf : en2.local_infer = en0.local_infer)
    (hcpConstInf : en2.s.const_infer = en0.s.const_infer)
    (closed : ClosedCacheOK (EngineRd en2)) (hsigs : en2.s.signatures = en1.s.signatures)
    (hscopes : en2.s.scopes = en1.s.scopes) (hlast : en2.s.last_scope = en1.s.last_scope)
    (hcontext : en2.s.context = en1.s.context) :
    LocalsAndExtraOK W G1 Δ en2 :=
  { localIds := fun ctx idx ty val v hmem => by
      rw [hcpLocIds] at hmem
      obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl, hgl, hGv⟩ :=
        hinv0.extra.localIds ctx idx ty val v hmem
      exact ⟨lid, info, T, hx02.locals _ _ hinf, h1, h2, h3, hx02.vals v _ hsv, hT.mono hx02,
        hcl, hpost1.ghost.locals _ _ _ hgl, (hpost1.ghost.vals v _ hsv).trans hGv⟩
    localsBacked := fun c i l hgl => by
      rw [hGloc] at hgl
      obtain ⟨lid, info, hlid, hinf, hidx, hty, hval, hsv, hhd⟩ :=
        hinv0.extra.localsBacked c i l hgl
      exact ⟨lid, info, hlid, hx02.locals _ _ hinf, hidx, hty.mono hx02, hval,
        hx02.vals info.head _ hsv, (hpost1.ghost.vals info.head _ hsv).trans hhd⟩
    localValues := fun i v hget => by
      rw [hcpLocVals] at hget
      obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := hinv0.extra.localValues i v hget
      exact ⟨lid, l, hpost1.ghost.locals _ _ _ hgl, hidx, hr.mono hx02, hcl,
        (hpost1.ghost.valOrigin hr).trans hGv⟩
    openLocals := fun lid l hgl => by
      have hL := hlocs1
      rw [hL]
      rw [hGloc] at hgl ⊢
      exact hinv0.extra.openLocals lid l hgl
    native := fun n yes hmem ht => hpost1.inv.extra.native n yes (by rw [hnative] at hmem; exact hmem) ht
    rules := fun n rhs l v hmem => by
      rw [hcpRules] at hmem
      obtain ⟨d, us, σ₀, a0, hd, hl, hlen, hroot, ha0, hcl, hGv, hev0⟩ :=
        hinv0.extra.rules n rhs l v hmem
      exact ⟨d, us, σ₀, a0, hd, hx02.lvls hl, hlen, hroot, ha0.mono hx02, hcl,
        (hpost1.ghost.valOrigin ha0).trans hGv, Evidence.mono_locals hpost1.ghost.locals hev0⟩
    strSupported := fun hsup => hpost1.inv.extra.strSupported (hstr1 ▸ hsup)
    valsStr := fun u e hsv => hinv0.extra.valsStr u e (hslotEq u ▸ hsv)
    localInferClearable := by rw [hcpLocInf]; exact hinv0.extra.localInferClearable
    localInfer := fun k v hk => by
      rw [hcpLocInf] at hk
      obtain ⟨root, e, σ, τ, hkVal, hrep, hτ, hsc, hu, hev0⟩ := hinv0.extra.localInfer k v hk
      exact ⟨root, e, σ, τ, hkVal, hrep.mono hx02, hτ.mono hx02, hsc,
        (hpost1.ghost.valOrigin hτ).symm ▸ hu,
        hev0.mono hpost1.ghost.locals hpost1.ghost.scopes⟩
    constInfer := fun k ent hk => by
      rw [hcpConstInf] at hk
      obtain ⟨sub, e, n, us, ls, f, d, τ, hkVal, hnd, hargs, hsub, hlvls, hsrc, hd, hlen,
        hτ, hcl, hGv, hct, hchk⟩ := hinv0.extra.constInfer k ent hk
      exact ⟨sub, e, n, us, ls, f, d, τ, hkVal, hnd, hargs, hx02.subst hsub, hx02.lvls hlvls,
        fun h0 => (hsrc h0).mono hx02, hd, hlen, hτ.mono hx02, hcl,
        (hpost1.ghost.valOrigin hτ).trans hGv, Evidence.mono_locals hpost1.ghost.locals hct,
        fun hne => let ⟨info, hsc, hs, ha, hu⟩ := hchk hne
          ⟨info, hpost1.ghost.scopes _ _ hsc, hs, ha, hu⟩⟩
    closed := closed
    unused0 := ⟨hx02.vals _ _ hinv0.extra.unused0.1,
      (hpost1.ghost.vals _ _ hinv0.extra.unused0.1).trans hinv0.extra.unused0.2⟩
    signatures := fun n sig hmem => by
      rw [hsigs] at hmem; exact hpost1.inv.extra.signatures n sig hmem
    scopeStore := hpost1.inv.extra.scopeStore.of_eq hscopes hlast hcontext rfl rfl }

/-- Rollback theorem for `scoped_whnf`: restoring a checkpoint `cp` taken at `en0` into
an evolved engine `en1` (after `whnf_walk` returns `out < cp.vals.len` with unchanged
`locals.len`) stamps `input.whnf_or_domain := out` and preserves `EnginePost W G Δ en0 en2 G1`
while retaining monotonic level/list/scope tables from `en1`! -/
theorem checkpoint_restore_spec {W G G1 Δ} {en0 en1 en1' en2 : nbe.Engine}
    {cp : nbe.reduction.ReductionCheckpoint} {input out : nbe.V}
    {slot : nbe.Slot} {hd : nbe.Head} {sp : U32} {a b : CVal}
    (hinv0 : Inv W G Δ en0)
    (idle : en0.region = none) (outside : en0.in_whnf = false)
    (inactive : en1'.region = none) (unchanged : en1'.closures = en0.closures)
    (hcp : nbe.reduction.ReductionCheckpoint.new en0 = ok cp)
    (hpost1 : EnginePost W G Δ en0 en1 G1)
    (hen1' : en1'.s = en1.s ∧ en1'.env = en1.env ∧ en1'.t = en1.t ∧ en1'.packed = en1.packed ∧
             en1'.extra = en1.extra ∧ en1'.decl_meta = en1.decl_meta ∧
             en1'.known = en1.known ∧ en1'.locals = en1.locals ∧
             en1'.params = en1.params ∧ en1'.scope = en1.scope ∧ en1'.unsafe_ = en1.unsafe_ ∧
             en1'.context = en1.context ∧ en1'.d = en1.d ∧
             en1'.string_expansion_supported = en1.string_expansion_supported ∧
             en1'.trial_evals.val = [])
    (hgetIn : en0.s.vals.val[input.val]? = some slot)
    (hneuIn : slot.val = .Neutral hd sp)
    (haIn : ReadsVal (EngineRd en0) input a)
    (houtLt : out.val < cp.vals.val.length)
    (hlocLen : en1.s.locals.val.length = cp.locals.val)
    (hbOut : ReadsVal (EngineRd en1) out b)
    (hsc : ScopedBy a.Below b)
    (hu : UsableBy (G1.handles.val input) (G1.handles.val out))
    (hev : Evidence W G1.locals (G1.handles.val input) (.whnf a b))
    (hrest : nbe.reduction.ReductionCheckpoint.restore cp en1' input out = ok en2) :
    EnginePost W G Δ en0 en2 G1 ∧ ReadsVal (EngineRd en2) out b := by
  obtain ⟨hcpVals, hcpSpines, hcpSpineArgs, hcpEnvs, hcpFv, hcpFids, hcpExVars, hcpSpEnvs,
    hcpSpKeys, hcpCompEnvs,
    hcpNats, hcpNatIds, hcpSubsts, hcpLocals, hcpNeus, hcpHeads, hcpVars, hcpSorts, hcpExt,
    hcpSubIds, hcpLocIds, hcpLits, hcpSubLev, hcpSubList, hcpEval, hcpConsts, hcpConstInf, hcpConstSubL,
    hcpCt, hcpUnf, hcpRules, hcpInf, hcpTypes, hcpChecked, hcpProps, hcpClosed,
    hcpEq, hcpUneq, hcpIncong, hcpLocInf, hcpLocEval, hcpLocVals⟩ := checkpoint_new_spec hcp
  obtain ⟨hs1, henv1, ht1, hpacked1, hextra1, hdm1, hknown1, hlocs1, hpar1, hsc1, huns1, hctx1, hd1, hstr1, htrial1⟩ := hen1'
  unfold nbe.reduction.ReductionCheckpoint.restore at hrest
  obtain ⟨ni, hni, hrest⟩ := bind_eq_ok hrest
  obtain ⟨tEval, htEval, hrest⟩ := bind_eq_ok hrest
  obtain ⟨eiExt, heiExt, hrest⟩ := bind_eq_ok hrest
  obtain ⟨eiFids, heiFids, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vValsTrunc, hvValsTrunc, hrest⟩ := bind_eq_ok hrest
  simp only [lift, bind_ok] at hrest
  obtain ⟨s2, hs2, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vSpines, hvSpines, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vSpineArgs, hvSpineArgs, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vEnvsTrunc, hvEnvsTrunc, hrest⟩ := bind_eq_ok hrest
  obtain ⟨s5, hs5, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vFv, hvFv, hrest⟩ := bind_eq_ok hrest
  obtain ⟨pc, hpc, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vNats, hvNats, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vSubsts, hvSubsts, hrest⟩ := bind_eq_ok hrest
  obtain ⟨vLocals, hvLocals, hrest⟩ := bind_eq_ok hrest
  obtain ⟨lInsts, hlInsts, hrest⟩ := bind_eq_ok hrest
  obtain ⟨⟨s6, index_mut_back⟩, hidxMut, hrest⟩ := bind_eq_ok hrest
  cases Result.ok_injective hrest
  -- Exact recovery of every rolled-back arena:
  have hniR : IdIndexReady ni := (id_index_match_capacity_spec vCodec _ _ _ _ _ hni (hcpNeus ▸ hinv0.clearable.neus)).1
  obtain ⟨htEvalCl, htEvalSub⟩ := table_match_capacity_spec (hcpEval ▸ hinv0.clearable.eval) htEval
  obtain ⟨heiExtR, heiExtSub⟩ := id_index_match_capacity_spec envIdCodec _ _ _ _ _ heiExt (hcpExt ▸ hinv0.clearable.extended)
  obtain ⟨heiFidsR, heiFidsSub⟩ := id_index_match_capacity_spec envIdCodec _ _ _ _ _ heiFids (hcpFids ▸ hinv0.clearable.frame_ids)
  have hspEq : vSpines = en0.s.spines :=
    vec_truncate_eq_of_prefix (fun i x hx => by rw [hs1]; exact hpost1.ext.spines i x hx) (hcpSpines ▸ hvSpines)
  have hspaEq : vSpineArgs = en0.s.spine_args :=
    vec_truncate_eq_of_prefix (fun i x hx => by rw [hs1]; exact hpost1.ext.spine_args i x hx) (hcpSpineArgs ▸ hvSpineArgs)
  have hfvEq : vFv = en0.s.frame_values :=
    vec_truncate_eq_of_prefix (fun i x hx => by rw [hs1]; exact hpost1.ext.frame_values i x hx) (hcpFv ▸ hvFv)
  have hnatsEq : vNats = en0.s.nats :=
    vec_truncate_eq_of_prefix (fun i x hx => by rw [hs1]; exact hpost1.ext.nats i x hx) (hcpNats ▸ hvNats)
  have hsubsEq : vSubsts = en0.s.substs :=
    vec_truncate_eq_of_prefix (fun i x hx => by rw [hs1]; exact hpost1.ext.substs i x hx) (hcpSubsts ▸ hvSubsts)
  have hlocsEq : vLocals = en0.s.locals :=
    vec_truncate_eq_of_prefix (fun i x hx => by rw [hs1]; exact hpost1.ext.locals i x hx) (hcpLocals ▸ hvLocals)
  have hs2Eq : s2 = en0.s.vals.deref := by
    unfold core.slice.Slice.copy_from_slice at hs2
    split at hs2
    · cases Result.ok_injective hs2; rw [hcpVals]
    · simp at hs2
  have hs5Eq : s5 = en0.s.envs.deref := by
    unfold core.slice.Slice.copy_from_slice at hs5
    split at hs5
    · cases Result.ok_injective hs5; rw [hcpEnvs]
    · simp at hs5
  have hv8Eq : ({ slice := s2 } : alloc.vec.Vec nbe.Slot) = en0.s.vals := by
    rw [hs2Eq]
    apply vec_ext
    simp only [vec_mk_val, alloc.vec.Vec.deref, Slice.from_val]
  have hv10Eq : ({ slice := s5 } : alloc.vec.Vec nbe.EnvNode) = en0.s.envs := by
    rw [hs5Eq]
    apply vec_ext
    simp only [vec_mk_val, alloc.vec.Vec.deref, Slice.from_val]
  dsimp only [alloc.vec.Vec.deref_mut] at hidxMut ⊢
  change alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot)
    ({ slice := s2 } : alloc.vec.Vec nbe.Slot) (UScalar.cast UScalarTy.Usize input) =
    ok (s6, index_mut_back) at hidxMut
  rw [hv8Eq] at hidxMut
  rw [hv10Eq]
  have hiVal : (UScalar.cast .Usize input).val = input.val := cast_u32_usize_val input
  have hgetInI : en0.s.vals.val[(UScalar.cast .Usize input).val]? = some slot := hiVal ▸ hgetIn
  obtain ⟨hs6, rfl⟩ := vec_index_mut_usize_spec hgetInI hidxMut
  rw [hs6]
  -- Recover `ReadsVal (EngineRd en0) out b` via `ValsReadOK.of_prefix`!
  have hbOut0 : ReadsVal (EngineRd en0) out b :=
    hinv0.valsRead.of_prefix hpost1.ext (hcpVals ▸ houtLt) hbOut
  -- Restore the checkpoint before stamping the neutral slot.
  let restored : nbe.Engine :=
      { en1' with
        s := { en1'.s with
          vals := en0.s.vals,
          spines := vSpines, spine_args := vSpineArgs, envs := en0.s.envs,
          frame_values := vFv, frame_ids := eiFids, pruned_cache := pc, exact_vars := cp.exact_vars,
          sparse_envs := cp.sparse_envs, sparse_keys := cp.sparse_keys,
          complete_envs := cp.complete_envs, sparse_bytes := cp.sparse_bytes,
          nats := vNats, nats_bytes := cp.nats_bytes, nat_ids := cp.nat_ids, substs := vSubsts, locals := vLocals,
          neus := ni, heads := cp.heads, vars := cp.vars, insts := lInsts, sorts := cp.sorts,
          prop_val := nbe.UNUSED, extended := eiExt, subst_ids := cp.subst_ids,
          local_ids := cp.local_ids, literals := cp.literals, subst_levels := cp.subst_levels,
          subst_lists := cp.subst_lists, eval := tEval, consts := cp.consts,
          const_infer := cp.const_infer, const_subst_lists := cp.const_subst_lists,
          const_types := cp.const_types, unfolded := cp.unfolded, rules := cp.rules,
          infer := cp.infer, types := cp.types, checked := cp.checked,
          props := cp.props, closed := cp.closed,
          equal := cp.equal, unequal := cp.unequal, incongruent := cp.incongruent },
        local_infer := cp.local_infer, local_eval := cp.local_eval,
        local_values := cp.local_values }
  have hx02 : StoreExtends (EngineRd en0) (EngineRd restored) := by
    unfold restored
    exact
      { levels := fun j x hj => by rw [hs1]; exact hpost1.ext.levels j x hj
        vals := fun _ _ hu => hu
        envs := fun _ _ he => he
        spines := fun i x hi => by rw [hspEq]; exact hi
        spine_args := fun i x hi => by rw [hspaEq]; exact hi
        frame_values := fun i x hi => by rw [hfvEq]; exact hi
        lists := fun i x hi => by rw [hs1]; exact hpost1.ext.lists i x hi
        nats := fun i x hi => by rw [hnatsEq]; exact hi
        substs := fun i x hi => by rw [hsubsEq]; exact hi
        locals := fun i x hi => by rw [hlocsEq]; exact hi }
  have hcl1 := hpost1.inv.clearable
  rw [← hs1] at hcl1
  obtain ⟨hinstReady, hinstEmpty⟩ :=
    lossy_clear_empty hcl1.insts hlInsts
  have hcl2 : StoreClearable restored.s := by
    unfold restored
    exact
      { imported := hcl1.imported
        frame_ids := heiFidsR
        sparse_keys := hcpSpKeys ▸ hinv0.clearable.sparse_keys
        complete_envs := hcpCompEnvs ▸ hinv0.clearable.complete_envs
        list1 := hcl1.list1
        list2 := hcl1.list2
        neus := hniR
        heads := hcpHeads ▸ hinv0.clearable.heads
        vars := hcpVars ▸ hinv0.clearable.vars
        insts := hinstReady
        sorts := hcpSorts ▸ hinv0.clearable.sorts
        extended := heiExtR
        subst_ids := hcpSubIds ▸ hinv0.clearable.subst_ids
        subst_levels := hcpSubLev ▸ hinv0.clearable.subst_levels
        subst_lists := hcpSubList ▸ hinv0.clearable.subst_lists
        eval := htEvalCl
        consts := hcpConsts ▸ hinv0.clearable.consts
        const_infer := hcpConstInf ▸ hinv0.clearable.const_infer
        const_lists := hcl1.const_lists
        const_subst_lists := hcpConstSubL ▸ hinv0.clearable.const_subst_lists
        infer := hcpInf ▸ hinv0.clearable.infer
        checked := hcpChecked ▸ hinv0.clearable.checked
        equal0 := hcpEq ▸ hinv0.clearable.equal0
        equal1 := hcpEq ▸ hinv0.clearable.equal1
        unequal0 := hcpUneq ▸ hinv0.clearable.unequal0
        unequal1 := hcpUneq ▸ hinv0.clearable.unequal1
        uFlat := hcl1.uFlat
        incongruent0 := hcpIncong ▸ hinv0.clearable.incongruent0
        incongruent1 := hcpIncong ▸ hinv0.clearable.incongruent1
        valsBound := hinv0.clearable.valsBound
        envsBound := hinv0.clearable.envsBound
        listsBound := hcl1.listsBound
        substsBound := hsubsEq.symm ▸ hinv0.clearable.substsBound
        initialized := by
          rw [hspEq]
          intro hs
          exact hinv0.clearable.initialized hs }
  have hCache2 : CacheOK W G1 (EngineRd restored) := by
    unfold restored
    -- Notice: `en1`'s `u.levels`, `lists`, `list1/2/ids`, `imported`, `const_lists`, `scopes` are kept!
    -- Every other cache/table comes from `en0` (transported along `hx02` and `hpost1.ghost`)!
    have hSameEnv : en1'.env = en0.env := henv1.trans hpost1.sameEnv
    have hListMono : ∀ l us, (EngineRd en1).LvlsReads l us →
        (EngineRd restored).LvlsReads l us := by
      unfold restored
      intro l us ⟨sl, hsl, hfor⟩
      exact ⟨sl, by rw [hs1]; exact hsl, by
        have : ∀ {xs us}, List.Forall₂ (EngineRd en1).LvlReads xs us →
            List.Forall₂ (EngineRd _).LvlReads xs us := fun h => by
          induction h with
          | nil => exact .nil
          | cons hx' _ ih => exact .cons (by simp only [Rd.LvlReads] at hx' ⊢; rw [hs1]; exact hx') ih
        exact this hfor⟩
    refine
      { propVal := fun hne => absurd rfl hne
        whnf := same_vals_whnf hinv0.cache hx02 hpost1.ghost rfl
        domain := same_vals_dom hinv0.cache hx02 hpost1.ghost rfl
        red := same_vals_red hinv0.cache hx02 hpost1.ghost rfl
        props := fun u b0 hlk => by
          rw [hcpProps] at hlk
          obtain ⟨a0, ha0, h3⟩ := hinv0.cache.props u b0 hlk
          exact ⟨a0, ha0.mono hx02, by rw [hpost1.ghost.valOrigin ha0]; exact Evidence.mono_locals hpost1.ghost.locals h3⟩
        eval := fun k u hk => by
          have hk0 : TableHas en0.s.eval k u := hcpEval ▸ htEvalSub k u hk
          obtain ⟨envId, e, σ, a0, h0, henv0, ha0, h1, h2, h3⟩ := hinv0.cache.eval k u hk0
          exact ⟨envId, e, σ, a0, h0, henv0.mono hx02, ha0.mono hx02, h1,
            by rw [hpost1.ghost.envOrigin henv0, hpost1.ghost.valOrigin ha0]; exact h2,
            by rw [hpost1.ghost.envOrigin henv0]; exact Evidence.mono_locals hpost1.ghost.locals h3⟩
        consts := fun k u hk => by
          rw [hcpConsts] at hk
          obtain ⟨s0, e, f, a0, h0, hsub0, ha0, h1, h2, h3⟩ := hinv0.cache.consts k u hk
          exact ⟨s0, e, f, a0, h0, hx02.subst hsub0, ha0.mono hx02, h1,
            (hpost1.ghost.valOrigin ha0).trans h2, fun σ hσ => Evidence.mono_locals hpost1.ghost.locals (h3 σ hσ)⟩
        types := fun u t0 hlk => by
          rw [hcpTypes] at hlk
          obtain ⟨a0, τ, ha0, hτ, h1, h2, h3⟩ := hinv0.cache.types u t0 hlk
          exact ⟨a0, τ, ha0.mono hx02, hτ.mono hx02, h1,
            by rw [hpost1.ghost.valOrigin ha0, hpost1.ghost.valOrigin hτ]; exact h2,
            by rw [hpost1.ghost.valOrigin ha0]; exact Evidence.mono_locals hpost1.ghost.locals h3⟩
        checked := fun k t0 hk => by
          rw [hcpChecked] at hk
          obtain ⟨sc, u, a0, τ, h0, ha0, hτ, h1, h2, h3⟩ := hinv0.cache.checked k t0 hk
          exact ⟨sc, u, a0, τ, h0, ha0.mono hx02, hτ.mono hx02, h1,
            by rw [hpost1.ghost.valOrigin ha0, hpost1.ghost.valOrigin hτ]; exact h2,
            by rw [hpost1.ghost.valOrigin ha0]; exact h3.mono hpost1.ghost.locals hpost1.ghost.scopes⟩
        infer := fun k entry hk => by
          rw [hcpInf] at hk
          obtain ⟨envId, e, σ, τ, h0, henv0, hτ, h1, h2, h3⟩ := hinv0.cache.infer k entry hk
          exact ⟨envId, e, σ, τ, h0, henv0.mono hx02, hτ.mono hx02, h1,
            by rw [hpost1.ghost.envOrigin henv0, hpost1.ghost.valOrigin hτ]; exact h2,
            by rw [hpost1.ghost.envOrigin henv0]; exact h3.mono hpost1.ghost.locals hpost1.ghost.scopes⟩
        constTypes := fun n l t0 hlk => by
          rw [hcpCt] at hlk
          obtain ⟨us, τ, hl, hτ, h1, h2, h3⟩ := hinv0.cache.constTypes n l t0 hlk
          exact ⟨us, τ, hx02.lvls hl, hτ.mono hx02, h1,
            (hpost1.ghost.valOrigin hτ).trans h2, Evidence.mono_locals hpost1.ghost.locals h3⟩
        unfolded := fun n l u hlk => by
          rw [hcpUnf] at hlk
          obtain ⟨us, d, val, hints, a0, σ₀, hl, hd, hk, hsafe, hlen, ha0, h1, h2, hroot, h3⟩ := hinv0.cache.unfolded n l u hlk
          exact ⟨us, d, val, hints, a0, σ₀, hx02.lvls hl, hd, hk, hsafe, hlen, ha0.mono hx02, h1,
            (hpost1.ghost.valOrigin ha0).trans h2, hroot, Evidence.mono_locals hpost1.ghost.locals h3⟩
        equal := fun idx tbl htbl k u hk => by
          rw [hcpEq] at htbl
          obtain ⟨x, y, a0, b0, h0, ha0, hb0, h1⟩ := hinv0.cache.equal idx tbl htbl k u hk
          exact ⟨x, y, a0, b0, h0, ha0.mono hx02, hb0.mono hx02,
            by rw [hpost1.ghost.valOrigin ha0, hpost1.ghost.valOrigin hb0]; exact ConversionEvidence.mono_locals hpost1.ghost.locals h1⟩
        insts := fun k u hk => False.elim (hinstEmpty k u hk)
        sorts := hinv0.cache.sorts.mono hx02 (fun _ _ hk => hcpSorts ▸ hk)
        sortsOrigin := hinv0.cache.sortsOrigin_mono hpost1.ghost (fun _ _ hk => hcpSorts ▸ hk)
        vars := hinv0.cache.vars.mono hx02 (fun _ _ hk => hcpVars ▸ hk)
        varsOrigin := hinv0.cache.varsOrigin_mono hx02 hpost1.ghost (fun _ _ hk => hcpVars ▸ hk)
        heads := hinv0.cache.heads.mono hx02 hSameEnv (fun _ _ hk => hcpHeads ▸ hk)
        headsOrigin := hinv0.cache.headsOrigin_mono hx02 hpost1.ghost (fun _ _ hk => hcpHeads ▸ hk)
        literals := hinv0.cache.literals.mono hx02 (fun _ _ hk => hcpLits ▸ hk)
        literalsOrigin := hinv0.cache.literalsOrigin_mono hpost1.ghost (fun _ _ hk => hcpLits ▸ hk)
        natIds := hinv0.cache.natIds.mono hx02 (fun _ _ hk => hcpNatIds ▸ hk)
        natIdsOrigin := hinv0.cache.natIdsOrigin_mono hpost1.ghost (fun _ _ hk => hcpNatIds ▸ hk)
        listTables :=
          { empty := by rw [hs1]; exact hpost1.inv.cache.listTables.empty
            list1 := fun k l a0 ha0 hk => by
              rw [hs1] at hk ⊢; exact hpost1.inv.cache.listTables.list1 k l a0 ha0 hk
            list2 := fun k l a0 b0 hp hk => by
              rw [hs1] at hk ⊢; exact hpost1.inv.cache.listTables.list2 k l a0 b0 hp hk
            list_ids := fun k l hm => by
              rw [hs1] at hm ⊢; exact hpost1.inv.cache.listTables.list_ids k l hm }
        imported := fun k r hk => by
          rw [hs1] at hk
          obtain ⟨l0, u0, h0, h1, h2, h3⟩ := hpost1.inv.cache.imported k r hk
          exact ⟨l0, u0, h0, h1, by simp only [Rd.LvlReads] at h2 ⊢; rw [hs1]; exact h2,
            by rw [hs1]; exact h3⟩
        constLists := fun k r hk => by
          rw [hs1] at hk
          obtain ⟨e0, n0, tus, ls, h0, h1, h2, h3, h4⟩ := hpost1.inv.cache.constLists k r hk
          exact ⟨e0, n0, tus, ls, h0, h1, h2, hListMono r ls h3, by
            obtain ⟨sl, hsl, hfor⟩ := h4
            exact ⟨sl, by rw [hs1]; exact hsl, by rw [hs1]; exact hfor⟩⟩
        constSubstLists := hinv0.cache.constSubstLists.mono hx02 (fun _ _ hk => hcpConstSubL ▸ hk)
        substLevels := hinv0.cache.substLevels.mono hx02 hcpSubLev
        substLists := hinv0.cache.substLists.mono hx02 hcpSubList
        extended := hinv0.cache.extended.mono hx02 (fun e he => hcpExt ▸ heiExtSub e he)
        extendedOrigin := hinv0.cache.extendedOrigin_mono hx02 hpost1.ghost (fun e he => hcpExt ▸ heiExtSub e he)
        envChain := hinv0.cache.envChain.mono_same_envs rfl
        substRoots := (hinv0.cache.substRoots_mono hx02 hpost1.ghost hsubsEq).1
        substRootsOrigin := (hinv0.cache.substRoots_mono hx02 hpost1.ghost hsubsEq).2
        scopes := fun key sc hlk => by
          rw [hs1] at hlk; exact hpost1.inv.cache.scopes key sc hlk
        keyEnv := hinv0.cache.keyEnv.mono hx02 hpost1.ghost
          (fun _ _ h => hcpExVars ▸ h)
          (fun f hf => hcpFids ▸ heiFidsSub f hf)
          (fun _ _ h => .inl h)
          (fun sl hmem hne => by
            obtain ⟨h1, h2⟩ := pruned_cache_clear_spec hpc sl hmem
            exact hne.elim (absurd h1) (absurd h2))
          (fun _ _ _ h => hcpSpEnvs ▸ h)
          (fun _ _ h => hcpSpKeys ▸ h)
        levelEqs := fun a' b' r' hlk => by
          rw [hs1] at hlk
          obtain ⟨u, v, hu, hv, ht, hf⟩ := hpost1.inv.cache.levelEqs a' b' r' hlk
          exact ⟨u, v, by simpa [Rd.LvlReads, hs1] using hu, by simpa [Rd.LvlReads, hs1] using hv, ht, hf⟩
        substIds := hinv0.cache.substIds.mono hx02 (fun _ _ h => hcpSubIds ▸ h)
        lists0 := by rw [hs1]; exact hpost1.inv.cache.lists0
        spines0 := by rw [hspEq]; exact hinv0.cache.spines0 }
  have rollback : EnginePost W G Δ en0 restored G1 := by
    unfold restored
    refine ⟨?_, hx02, hpost1.ghost,
      henv1.trans hpost1.sameEnv, ht1.trans hpost1.sameT, hpacked1.trans hpost1.samePacked,
      hextra1.trans hpost1.sameExtra, hdm1.trans hpost1.sameDeclMeta,
      hknown1.trans hpost1.sameKnown, hlocs1.trans hpost1.sameLocalsVec,
      by rw [hs1]; exact hpost1.sameContext, by rw [hs1]; exact hpost1.sameGeneration,
      hpar1.trans hpost1.sameParams,
      hsc1.trans hpost1.sameScope, huns1.trans hpost1.sameUnsafe,
      hctx1.trans hpost1.sameSynContext, hd1.trans hpost1.sameD,
      (congrArg nbe.Store.native hs1).trans hpost1.sameNative,
      (congrArg nbe.Store.verdict_known hs1).trans hpost1.sameVerdictKnown,
      .base idle inactive (trial := by intro h; rw [outside] at h; cases h)⟩
    exact
      { world := hinv0.world.of_same_static (ht1.trans hpost1.sameT) (hpacked1.trans hpost1.samePacked)
          (hextra1.trans hpost1.sameExtra) (hdm1.trans hpost1.sameDeclMeta)
          (henv1.trans hpost1.sameEnv) (hknown1.trans hpost1.sameKnown)
          (hlocs1.trans hpost1.sameLocalsVec) (hctx1.trans hpost1.sameSynContext)
        binders := hinv0.binders.mono hx02 hpost1.ghost unchanged
        reverseKeys := by
          intro m active
          change en1'.region.map _ = some m at active
          rw [inactive] at active
          cases active
        intern := by
          intro f active
          change en1'.region = some f at active
          rw [inactive] at active
          cases active
        levels := by rw [hs1]; exact hpost1.inv.levels
        clearable := hcl2
        localEvalClearable := hcpLocEval ▸ hinv0.localEvalClearable
        cache := hCache2
        valsRead := valsRead_same_vals hinv0.valsRead hx02 rfl
        envsRead := envsRead_same_envs hinv0.envsRead hx02 rfl
        envOrigin := envOrigin_same_envs hinv0.envOrigin hinv0.envsRead hx02 hpost1.ghost rfl
        valsClass := hinv0.valsClass
        closureOrigin := closureOrigin_same_vals hinv0.closureOrigin hinv0.valsRead hpost1.ghost rfl
        neuOrigin := neuOrigin_same_vals hinv0.neuOrigin hinv0.valsRead hinv0.localHead hx02 hpost1.ghost rfl
        localHead := localHead_mono hinv0.localHead hx02 hpost1.ghost hlocsEq
        frame := frame_mono hinv0.frame hpost1.ghost
          (by rw [hs1]; exact hpost1.sameContext) (hpar1.trans hpost1.sameParams)
          (hsc1.trans hpost1.sameScope) (huns1.trans hpost1.sameUnsafe)
        localEval := localEval_mono hinv0.localEval hx02 hpost1.ghost hcpLocEval
        trialEvals := fun entry hmem => by rw [htrial1] at hmem; cases hmem
        spinesPos := fun idx nd hget hzero => hinv0.spinesPos idx nd (by rw [hspEq] at hget; exact hget) hzero
        extra :=
          have hlocLen0 : en1.s.locals.val.length = en0.s.locals.val.length := by
            simpa [hcpLocals, alloc.vec.Vec.len] using hlocLen
          have hGloc : G1.locals = G.locals :=
            locals_eq_of_same_len hinv0.localHead hpost1.inv.extra.localsBacked
              hpost1.ext hpost1.ghost hlocLen0
          checkpoint_restore_extra hinv0 hpost1 hx02 (fun _ => rfl) hGloc (hlocs1.trans hpost1.sameLocalsVec)
            hcpLocIds hcpLocVals (by rw [hs1]) hcpRules hstr1 hcpLocInf hcpConstInf
            (fun v hv => by
              rw [hcpClosed] at hv
              obtain ⟨a0, ha0, hcl⟩ := hinv0.extra.closed v hv
              exact ⟨a0, ha0.mono hx02, hcl⟩) (by rw [hs1]) (by rw [hs1])
            (by rw [hs1]) (by rw [hs1]) }
  have stamp := rollback.inv.setWhnf (by intro f hf; change en1'.region = some f at hf; rw [inactive] at hf; cases hf)
    hgetIn hneuIn (haIn.mono hx02) (hbOut0.mono hx02) hsc hu hev
  exact ⟨rollback.trans stamp, hbOut0.mono (hx02.trans stamp.ext)⟩

/-! ### 5. `scoped_whnf_loop` Specification (`trial_evals` Drain) -/

/-- Draining `trial_evals` into `s.eval` preserves `Inv` and `EnginePost` on both
commit (`Ok`) and error (`Err`) exits. -/
theorem scoped_whnf_loop_spec {W G Δ} :
    ∀ {iter : alloc.vec.drain.Drain nbe.reduction.Evaluation alloc.alloc.Global}
      {en : nbe.Engine} {s' : nbe.Store},
      Inv W G Δ en → en.region = none →
      (∀ entry, entry ∈ iter.remaining → entry.env ≠ nbe.NONE →
        ∃ σ a, EnvRep (EngineRd en) entry.env σ ∧ ReadsVal (EngineRd en) entry.value a ∧
          ScopedBy σ.Below a ∧ UsableBy (G.handles.env entry.env) (G.handles.val entry.value) ∧
          Evidence W G.locals (G.handles.env entry.env) (.eval σ entry.expr a)) →
      nbe.reduction.Engine.scoped_whnf_loop iter en.s = ok s' →
      EnginePost W G Δ en { en with s := s' } G := by
  partial_induct nbe.reduction.Engine.scoped_whnf_loop
  intro loop ih iter en s' hinv idle hrem h
  dsimp only at h
  unfold alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.drainIterator StdModel.drainNext at h
  dsimp only at h
  cases hlist : iter.remaining with
  | nil =>
    rw [hlist] at h; simp only [bind_ok] at h
    cases Result.ok_injective h
    exact EnginePost.refl hinv
  | cons entry rest =>
    rw [hlist] at h; simp only [bind_ok] at h
    have hrest : ∀ e0, e0 ∈ rest → e0.env ≠ nbe.NONE →
        ∃ σ a, EnvRep (EngineRd en) e0.env σ ∧ ReadsVal (EngineRd en) e0.value a ∧
          ScopedBy σ.Below a ∧ UsableBy (G.handles.env e0.env) (G.handles.val e0.value) ∧
          Evidence W G.locals (G.handles.env e0.env) (.eval σ e0.expr a) :=
      fun e0 hm hne => hrem e0 (by rw [hlist]; exact List.mem_cons_of_mem _ hm) hne
    change (if (entry.env != nbe.NONE) = true then _ else _) = ok s' at h
    split at h
    · rename_i hne
      have hne' : entry.env ≠ nbe.NONE := by simpa [bne_iff_ne] using hne
      obtain ⟨k, hk, h⟩ := bind_eq_ok h
      obtain ⟨t', ht', h⟩ := bind_eq_ok h
      obtain ⟨σ, a, henv, hv, hsc, hu, hev⟩ :=
        hrem entry (by rw [hlist]; exact List.mem_cons_self ..) hne'
      have hp1 : EnginePost W G Δ en { en with s := { en.s with eval := t' } } G :=
        hinv.setEval idle ht' (pack_val hk) henv hv hsc hu hev
      have hp2 : EnginePost W G Δ { en with s := { en.s with eval := t' } }
          { en with s := s' } G :=
        ih (iter := ⟨rest⟩) (en := { en with s := { en.s with eval := t' } }) (s' := s')
          hp1.inv idle
          (fun e0 hm hne0 => by
            obtain ⟨σ0, a0, he0, hv0, h1, h2, h3⟩ := hrest e0 hm hne0
            exact ⟨σ0, a0, he0.mono hp1.ext, hv0.mono hp1.ext, h1, h2, h3⟩) h
      exact hp1.trans hp2
    · exact ih (iter := ⟨rest⟩) hinv idle hrest h

/-! ### 6. Trail stamps and retained reduction roots -/

def TrailOK (W : World) (G : Ghost) (en : nbe.Engine) (cur : nbe.V) (aCur : CVal)
    (trail : List nbe.V) : Prop :=
  ∀ node ∈ trail,
    ∃ sl h0 sp0 a0, en.s.vals.val[node.val]? = some sl ∧ sl.val = .Neutral h0 sp0 ∧
      ReadsVal (EngineRd en) node a0 ∧ ScopedBy a0.Below aCur ∧
      UsableBy (G.handles.val node) (G.handles.val cur) ∧
      Evidence W G.locals (G.handles.val node) (.whnf a0 aCur)

theorem Inv.of_region {W G Δ} {en : nbe.Engine} {region : Option nbe.region.RegionFrame}
    (hinv : Inv W G Δ en) (route : Region.SameMarks en.region region)
    (mark : SameSubstMark en.region region)
    (valid : InternState W G Δ.context { en with region }) :
    EnginePost W G Δ en { en with region } G := by
  refine ⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, .growth (.refl _) route⟩
  exact {
    world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
    intern := valid
    binders := hinv.binders
    reverseKeys := hinv.reverseKeys.same (.refl _) rfl rfl mark
    levels := hinv.levels
    clearable := hinv.clearable
    localEvalClearable := hinv.localEvalClearable
    cache := hinv.cache
    valsRead := hinv.valsRead
    envsRead := hinv.envsRead
    envOrigin := hinv.envOrigin
    valsClass := hinv.valsClass
    closureOrigin := hinv.closureOrigin
    neuOrigin := hinv.neuOrigin
    localHead := hinv.localHead
    frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
    localEval := localEval_mono hinv.localEval (.refl _) (.refl _ _) rfl
    trialEvals := trialEvals_mono hinv.trialEvals (.refl _) (.refl _ _) rfl
    spinesPos := hinv.spinesPos
    extra := hinv.extra.mono (.refl _) (.refl _ _) }

theorem Inv.of_scratch {W G Δ} {en : nbe.Engine} {region : Option nbe.region.RegionFrame}
    (hinv : Inv W G Δ en) (edit : ScratchEdit en.region region (fun _ _ => True))
    (valid : InternState W G Δ.context { en with region }) :
    EnginePost W G Δ en { en with region } G :=
  hinv.of_region (.edit edit) edit.mark valid

/-- The guarded red write can skip an older slot. A write that goes through
requires exactly one step, even during a scanning walk. -/
theorem Inv.recordStep {W G Δ} {en out : nbe.Engine} {v : nbe.V} {r : U32}
    (hinv : Inv W G Δ en)
    (call : nbe.region.Engine.set_red en v r = ok out)
    (hr : r ≠ nbe.NONE → r ≠ STUCK_VAL →
      ∃ a b, ReadsVal (EngineRd en) v a ∧ ReadsVal (EngineRd en) r b ∧
        ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.step a b)) :
    EnginePost W G Δ en out G := by
  rcases Region.set_red call with rfl | ⟨guard, slot, read, rfl⟩
  · exact .refl hinv
  · rw [cast_u32_usize_val] at read
    exact hinv.setRed guard read hr

/-- A protected neutral uses a side stamp. A suffix neutral can be stamped
directly. The side table stores the same semantic judgment as a slot. -/
theorem Inv.stamp {W G Δ} {en out : nbe.Engine} {v w : nbe.V}
    {slot : nbe.Slot} {h : nbe.Head} {sp : U32} {a b : CVal}
    (hinv : Inv W G Δ en)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hneu : slot.val = .Neutral h sp)
    (ha : ReadsVal (EngineRd en) v a)
    (hb : ReadsVal (EngineRd en) w b)
    (hsc : ScopedBy a.Below b)
    (hu : UsableBy (G.handles.val v) (G.handles.val w))
    (hev : Evidence W G.locals (G.handles.val v) (.whnf a b))
    (call : nbe.region.Engine.set_whnf en v w = ok out) :
    EnginePost W G Δ en out G := by
  rcases Region.set_whnf call with rfl | write | ⟨f, table, active, below, inserted, rfl⟩
  · exact .refl hinv
  · obtain ⟨guard, sl, read, rfl⟩ := write
    rw [cast_u32_usize_val, hget] at read
    cases read
    exact hinv.setWhnf guard hget hneu ha hb hsc hu hev
  · apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    refine { old with
      ready := { old.ready with whnf := old.ready.whnf.insert (table_key_u32_live v) inserted }
      whnf := ?_ }
    intro key target mem
    rcases table_insert_has inserted mem with ⟨rfl, rfl⟩ | keep
    · have lt : v.val < f.vals_mark.val := by
        rw [← cast_u32_usize_val v]
        exact below
      exact ⟨v, h, sp, a, b, from_u64_u32_val v, lt, by simp [Rd.slotVal, hget, hneu],
        ha, hb, hsc, hu, hev⟩
    · exact (hinv.intern f active).whnf key target keep

theorem whnf_walk_loop0_spec {W G Δ} {cur : nbe.V} {b : CVal} :
    ∀ (iter : core.slice.iter.Iter nbe.V) (en out : nbe.Engine),
      nbe.Engine.whnf_walk_loop0 iter en cur = ok out →
      Inv W G Δ en → ReadsVal (EngineRd en) cur b →
      TrailOK W G en cur b (iter.slice.val.drop iter.i) →
      EnginePost W G Δ en out G := by
  partial_induct nbe.Engine.whnf_walk_loop0
  intro loop ih iter en out call inv current trail
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold core.slice.iter.IteratorSliceIter.next at step
  split at step
  · rename_i bound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    have lt : iter.i < iter.slice.val.length := by simpa [Slice.len] using bound
    rw [List.drop_eq_getElem_cons lt] at trail
    obtain ⟨mid, stamp, call⟩ := bind_eq_ok call
    obtain ⟨slot, hd, sp, a, hit, neu, read, sc, usable, ev⟩ :=
      trail _ (List.mem_cons_self ..)
    have post := inv.stamp hit neu read current sc usable ev stamp
    apply post.trans
    apply ih _ _ _ call post.inv (current.mono post.ext)
    intro v member
    obtain ⟨sl, h, spine, val, raw, head, hv, bound, valid, evidence⟩ :=
      trail v (List.mem_cons_of_mem _ member)
    have seen := post.ext.vals v (.Neutral h spine) (by simp [Rd.slotVal, raw, head])
    unfold Rd.slotVal at seen
    cases read' : mid.s.vals.val[v.val]? with
    | none => simp [read'] at seen
    | some new =>
      simp [read'] at seen
      exact ⟨new, h, spine, val, rfl, seen, hv.mono post.ext, bound, valid, evidence⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    exact .refl inv

/-- A fingerprint can retain a live handle. It never certifies a reduction. -/
theorem Inv.record_expensive {W G Δ} {en out : nbe.Engine} {v : nbe.V}
    (inv : Inv W G Δ en) (live : ((EngineRd en).slotVal v).isSome)
    (call : nbe.region.Engine.record_expensive_whnf en v = ok out) :
    EnginePost W G Δ en out G := by
  cases mode : en.region with
  | none =>
    simp only [nbe.region.Engine.record_expensive_whnf, core.option.Option.as_ref, mode, bind_ok] at call
    cases Result.ok_injective call
    exact .refl inv
  | some f =>
    simp only [nbe.region.Engine.record_expensive_whnf, core.option.Option.as_ref, mode, lift, bind_ok] at call
    split at call
    · split at call
      · obtain ⟨fp, _, call⟩ := bind_eq_ok call
        obtain ⟨roots, push, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        apply inv.of_scratch (by rw [mode]; exact ⟨_, rfl, trivial⟩)
        intro g hg
        cases hg
        refine { inv.intern f mode with ready := { (inv.intern f mode).ready with }, redo := ?_ }
        intro p hp
        change p ∈ roots.val at hp
        rw [vec_push_eq push] at hp
        rcases List.mem_append.mp hp with old | new
        · exact (inv.intern f mode).redo p old
        · rw [List.mem_singleton] at new
          subst p
          exact live
      · cases Result.ok_injective call
        exact .refl inv
    · cases Result.ok_injective call
      exact .refl inv

theorem whnf_walk_loop1_spec {W G Δ} :
    ∀ (iter : core.slice.iter.Iter nbe.V) (en out : nbe.Engine),
      nbe.Engine.whnf_walk_loop1 iter en = ok out →
      Inv W G Δ en → (∀ v ∈ iter.slice.val.drop iter.i, ((EngineRd en).slotVal v).isSome) →
      EnginePost W G Δ en out G := by
  partial_induct nbe.Engine.whnf_walk_loop1
  intro loop ih iter en out call inv live
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold core.slice.iter.IteratorSliceIter.next at step
  split at step
  · rename_i bound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    have lt : iter.i < iter.slice.val.length := by simpa [Slice.len] using bound
    rw [List.drop_eq_getElem_cons lt] at live
    obtain ⟨mid, add, call⟩ := bind_eq_ok call
    have post := inv.record_expensive (live _ (List.mem_cons_self ..)) add
    apply post.trans
    apply ih _ _ _ call post.inv
    intro v mem
    obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp (live v (List.mem_cons_of_mem _ mem))
    exact Option.isSome_iff_exists.mpr ⟨_, post.ext.vals _ _ read⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    exact .refl inv

end Layered.Nbe.Physical
