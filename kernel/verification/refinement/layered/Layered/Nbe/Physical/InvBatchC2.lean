import Layered.Nbe.Physical.InvBatchC1

/-!
# Batch C2 Store, Level, Iterator, and Composition Helpers (`InvBatchC2`)

Proves preservation of `Inv` / `EnginePost` and pure model specifications for all outside-`Core`
primitives called by Batch C2 (`IotaHelpers`, `IotaQuot`):
- `s.rules` `HashMap (U32 × U32 × U32)` lookup/insert and `Inv.setRules`
- `Range Usize` and `Enumerate (Slice.Iter α)` iterator step specs, `Slice` / `SmallVec` slicing,
  and `Iter.find` on recursor rules
- `view_is_constructor_spec`, `view_is_pi_spec`, `view_levels_spec`
- `Inv.of_levels_eq` (`nbe.Engine.levels_eq` → `us₁ = us₂`)
- `universes_positive_sound`, `terms_positive_sound`, `positive_instance_sound`
- `Inv.of_nat_constructor` (`NatCtor W k c`) and `Inv.of_major_function_expected`
- Pure `Derives` composition lemmas (`applySpine_split_append`, `etaFields_of_applySpine`,
  `instMany_trans`, `convArgs_append`, `applySpine_cons_inv`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
  Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Nbe.Physical

private theorem vec_index_usize_eq_c2 {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v[i.val]? with
  | none => rw [hg] at h; simp at h
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

private theorem view_val_spec_c2 {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {val : nbe.Val}
    (hvw : nbe.Engine.view en = ok vw) (hval : nbe.View.val vw v = ok val) :
    ∃ slot, en.s.vals.val[v.val]? = some slot ∧ slot.val = val ∧ (EngineRd en).slotVal v = some val := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.val at hval
  simp only [lift, bind_ok] at hval
  obtain ⟨slot, hslot, hval⟩ := bind_eq_ok hval
  cases Result.ok_injective hval
  have hget := vec_index_usize_eq_c2 hslot
  rw [hs, cast_u32_usize_val] at hget
  exact ⟨slot, hget, rfl, by simp [Rd.slotVal, hget]⟩

private theorem view_nat_value_spec_c2 {en : nbe.Engine} {vw : nbe.View} {v : nbe.V}
    {a : CVal} {bu : num_bigint.biguint.BigUint}
    (hvw : nbe.Engine.view en = ok vw) (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok (some bu)) :
    a = .nat bu.val := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨_, _, _, hsv⟩ := view_val_spec_c2 hvw hv1
  cases v1 with
  | Nat idx =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨arc, harc, hnat⟩ := bind_eq_ok hnat
    cases Option.some.inj (Result.ok_injective hnat)
    have hget := vec_index_usize_eq_c2 harc
    rw [hs, cast_u32_usize_val] at hget
    cases hread with
    | nat hv0 hnatAt =>
      rw [hsv] at hv0; cases hv0
      obtain ⟨b, hb, hbv⟩ := hnatAt
      rw [hget] at hb; cases hb
      subst hbv; rfl
    | sort hv0 | str hv0 | neutral hv0 _ _ | lam hv0 _ | pi hv0 _ | lamType hv0 _ _ | unused hv0 =>
      rw [hsv] at hv0; cases hv0
  | _ => cases Result.ok_injective hnat

private theorem arena_index_c2 {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : U32} {x : α}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a (UScalar.cast .Usize i) = ok x)
    (_hw : ArenaWF a) :
    arenaCell a i.val = some x := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at h
  simp only [lift, bind_ok, alloc.sync.Arc.deref] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ho' : verified_arena.Arena.try_get ArenaRecord.record a (UScalar.cast .Usize i) = ok o := by
    unfold verified_arena.Arena.try_get
    simp only [lift, bind_ok, alloc.sync.Arc.deref]
    exact ho
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some y =>
    simp only [core.option.Option.expect] at h
    cases Result.ok_injective h
    have hg := arenaCell_of_try_get ho'
    rw [cast_u32_usize_val] at hg
    exact hg

/-! ### 1. `HashMap (U32 × U32 × U32)` and `Inv.setRules` -/

private theorem eq_spec_u32_3_c2 :
    KernelModel.EqSpec (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32) := by
  intro k q
  rcases k with ⟨k1, k2, k3⟩; rcases q with ⟨q1, q2, q3⟩
  by_cases h1 : k1 = q1 <;> by_cases h2 : k2 = q2 <;> by_cases h3 : k3 = q3 <;>
    simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, liftFun2,
      core.cmp.impls.PartialEqU32.eq, h1, h2, h3]

theorem hashmap_get_mem_u32_3 {V : Type}
    {m : std.collections.hash.map.HashMap (U32 × U32 × U32) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32 × U32} {v : V}
    (h : std.collections.hash.map.HashMap.get
      (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
      (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32 × U32))
      (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
      m k = ok (some v)) :
    (k, v) ∈ m.contents.entries := by
  obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_u32_3_c2⟩ h
  cases hk0; exact hmem

theorem hashmap_insert_mem_u32_3 {V : Type}
    {m m' : std.collections.hash.map.HashMap (U32 × U32 × U32) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32 × U32} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert
      (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
      (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem eq_spec_u32_3_c2 h

theorem Inv.setRules {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap (U32 × U32 × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n rhs l : U32} {v : nbe.V} {d : DeclInfo} {us : List Lvl} {σ₀ : CEnv} {a : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hins : ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = (n, rhs, l) ∧ v' = v) ∨ (k', v') ∈ en.s.rules.contents.entries)
    (hd : W.decl n = some d) (hl : (EngineRd en).LvlsReads l us)
    (hlen : d.params.length = us.length) (hroot : σ₀.IsRoot d.params us)
    (ha : ReadsVal (EngineRd en) v a) (hcl : Closed a) (ho : G.handles.val v = .independent)
    (hev : Evidence W G.locals .independent (.eval σ₀ rhs a)) :
    EnginePost W G Δ en { en with s := { en.s with rules := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with rules := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with rules := m' } }) :=
    hinv.cache.of_growth hx (.refl _ _) rfl
      (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
      (same_vals_dom hinv.cache hx (.refl _ _) rfl)
      (same_vals_red hinv.cache hx (.refl _ _) rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
      hinv.cache.envChain (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
      rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hCache
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra :=
        { localIds := fun ctx idx ty val v0 hmem => by
            obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl0, hgl, hGv⟩ :=
              hinv.extra.localIds ctx idx ty val v0 hmem
            exact ⟨lid, info, T, hx.locals _ _ hinf, h1, h2, h3, hx.vals v0 _ hsv, hT.mono hx, hcl0, hgl, hGv⟩
          localsBacked := fun c i l0 hgl => by
            obtain ⟨lid, info, hlid, hinf, hidx, hty, hval, hsv, hhd⟩ :=
              hinv.extra.localsBacked c i l0 hgl
            exact ⟨lid, info, hlid, hx.locals _ _ hinf, hidx, hty.mono hx, hval, hx.vals info.head _ hsv, hhd⟩
          localValues := fun i v0 hget => by
            obtain ⟨lid, l0, hgl, hidx, hr, hcl0, hGv⟩ := hinv.extra.localValues i v0 hget
            exact ⟨lid, l0, hgl, hidx, hr.mono hx, hcl0, hGv⟩
          openLocals := hinv.extra.openLocals
          native := hinv.extra.native
          rules := fun n' rhs' l' v' hmem => by
            rcases hins (n', rhs', l') v' hmem with ⟨hkEq, rfl⟩ | hold
            · cases hkEq
              exact ⟨d, us, σ₀, a, hd, hx.lvls hl, hlen, hroot, ha.mono hx, hcl, ho, hev⟩
            · obtain ⟨d0, us0, σ0, a0, hd0, hl0, hlen0, hroot0, ha0, hcl0, ho0, hev0⟩ :=
                hinv.extra.rules n' rhs' l' v' hold
              exact ⟨d0, us0, σ0, a0, hd0, hx.lvls hl0, hlen0, hroot0, ha0.mono hx, hcl0, ho0, hev0⟩
          strSupported := hinv.extra.strSupported
          valsStr := hinv.extra.valsStr
          localInferClearable := hinv.extra.localInferClearable
          localInfer := fun k v0 hk => by
            obtain ⟨root, e0, σ, τ, hkVal, hroot, hτ, hsc, hu, hev⟩ := hinv.extra.localInfer k v0 hk
            exact ⟨root, e0, σ, τ, hkVal, hroot.mono hx, hτ.mono hx, hsc, hu, hev⟩
          constInfer := fun k entry hk => by
            obtain ⟨sub, e0, n0, us, ls, f, d, τ, hkVal, hnd, hargs, hsub, hlvls, hsrc, hd, hlen, hτ, hcl0, ho, hev, hchk⟩ :=
              hinv.extra.constInfer k entry hk
            exact ⟨sub, e0, n0, us, ls, f, d, τ, hkVal, hnd, hargs, hx.subst hsub, hx.lvls hlvls,
              fun hs => (hsrc hs).mono hx, hd, hlen, hτ.mono hx, hcl0, ho, hev, hchk⟩
          closed := fun v0 hv0 => by
            obtain ⟨a0, ha0, hcl0⟩ := hinv.extra.closed v0 hv0
            exact ⟨a0, ha0.mono hx, hcl0⟩
          unused0 := hinv.extra.unused0
          signatures := hinv.extra.signatures
          scopeStore := hinv.extra.scopeStore.of_eq } }

/-! ### 2. `Range`, `Enumerate`, `Slice`, `SmallVec`, and `Iter.find` Helpers -/

theorem enumerate_slice_next_spec {α : Type}
    {iter iter' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)}
    {o : Option (Usize × α)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) iter = ok (o, iter')) :
    (iter.iter.i < iter.iter.slice.val.length →
      ∃ x, iter.iter.slice.val[iter.iter.i]? = some x ∧
        o = some (iter.count, x) ∧
        iter'.iter.slice = iter.iter.slice ∧
        iter'.iter.i = iter.iter.i + 1 ∧
        iter'.count.val = iter.count.val + 1) ∧
    (iter.iter.slice.val.length ≤ iter.iter.i → o = none) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  dsimp only [core.iter.traits.iterator.IteratorSliceIter] at h
  obtain ⟨⟨o1, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  constructor
  · intro hlt
    have hltl : iter.iter.i < iter.iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨cnt1, hcnt1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hcntVal : cnt1.val = iter.count.val + 1 := by
      have hadd : UScalar.add iter.count 1#usize = ok cnt1 := hcnt1
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    exact ⟨iter.iter.slice[iter.iter.i], List.getElem?_eq_getElem hlt, rfl, rfl, rfl, hcntVal⟩
  · intro hge
    have hnot : ¬ (iter.iter.i < iter.iter.slice.len) := by simpa [Slice.len] using Nat.not_lt.mpr hge
    simp only [hnot, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl

theorem slice_range_to_val {α : Type} {s s1 : Slice α} {k : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = ok s1) :
    s1.val = s.val.take k.val ∧ k.val ≤ s.val.length := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    exact ⟨Slice.from_val _ _, hle⟩
  · simp at h

theorem slice_range_from_val {α : Type} {s s1 : Slice α} {k : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := k } = ok s1) :
    s1.val = s.val.drop k.val ∧ k.val ≤ s.val.length := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    exact ⟨Slice.from_val _ _, hle⟩
  · simp at h

theorem smallvec_new_val {A α : Type} {inst : smallvec.Array A α} {sv : smallvec.SmallVec A α}
    (h : smallvec.SmallVec.new inst = ok sv) : sv.data.val = [] := by
  unfold smallvec.SmallVec.new at h
  cases Result.ok_injective h; rfl

theorem smallvec_with_capacity_val_c2 {A α : Type} {inst : smallvec.Array A α} {cap : Usize}
    {sv : smallvec.SmallVec A α}
    (h : smallvec.SmallVec.with_capacity inst cap = ok sv) : sv.data.val = [] := by
  unfold smallvec.SmallVec.with_capacity at h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

theorem smallvec_from_slice_val {A α : Type} {inst : smallvec.Array A α}
    {copy : core.marker.Copy α} {s : Slice α} {sv : smallvec.SmallVec A α}
    (h : smallvec.SmallVec.from_slice inst copy s = ok sv) : sv.data.val = s.val := by
  unfold smallvec.SmallVec.from_slice at h
  cases Result.ok_injective h; rfl

theorem smallvec_extend_from_slice_val {A α : Type} {inst : smallvec.Array A α}
    {copy : core.marker.Copy α} {sv sv' : smallvec.SmallVec A α} {s : Slice α}
    (h : smallvec.SmallVec.extend_from_slice inst copy sv s = ok sv') :
    sv'.data.val = sv.data.val ++ s.val := by
  unfold smallvec.SmallVec.extend_from_slice at h
  split at h
  · cases Result.ok_injective h
    exact alloc.vec.Vec.from_val _ _
  · simp at h

theorem smallvec_push_val_c2 {A α : Type} {inst : smallvec.Array A α}
    {sv sv' : smallvec.SmallVec A α} {x : α}
    (h : smallvec.SmallVec.push inst sv x = ok sv') :
    sv'.data.val = sv.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨data, hpush, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_eq hpush

theorem smallvec_deref_val {A α : Type} {inst : smallvec.Array A α}
    {sv : smallvec.SmallVec A α} {s : Slice α}
    (h : smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref inst sv = ok s) :
    s.val = sv.data.val := by
  unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at h
  cases Result.ok_injective h; rfl

theorem slice_first_spec {α : Type} {s : Slice α} {o : Option α}
    (h : core.slice.Slice.first s = ok o) : o = s.val.head? := by
  unfold core.slice.Slice.first at h
  exact (Result.ok_injective h).symm

private theorem stdmodel_find_rule_spec (c : U32) :
    ∀ {it it' : core.slice.iter.Iter env.Rule} {o : Option env.Rule},
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter env.Rule)
        nbe.Engine.iota.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RuleBool
        it c = ok (o, it') →
      o = (it.slice.val.drop it.i).find? (fun r => r.ctor == c) := by
  partial_induct StdModel.find
  intro loop ih it it' o h
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : it.i < it.slice.val.length
  · have hltl : it.i < it.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hdrop : it.slice.val.drop it.i = it.slice[it.i] :: it.slice.val.drop (it.i + 1) :=
      List.drop_eq_getElem_cons hlt
    obtain ⟨⟨keep, p1⟩, hpred, h⟩ := bind_eq_ok h
    unfold nbe.Engine.iota.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RuleBool.call_mut at hpred
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpred)
    rw [hdrop, List.find?_cons]
    by_cases hct : it.slice[it.i].ctor = c
    · have hdec : decide (it.slice[it.i].ctor = c) = true := decide_eq_true hct
      have hbeq : (it.slice[it.i].ctor == c) = true := beq_iff_eq.mpr hct
      simp only [hdec] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      simp [hbeq]
    · have hdec : decide (it.slice[it.i].ctor = c) = false := decide_eq_false hct
      have hbeq : (it.slice[it.i].ctor == c) = false := beq_false_of_ne hct
      simp only [hdec] at h
      simp only [hbeq]
      exact ih h
  · have hnot : ¬ (it.i < it.slice.len) := by simpa [Slice.len] using hlt
    simp only [hnot, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hnil : it.slice.val.drop it.i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)
    rw [hnil]; rfl

theorem slice_iter_find_rule_spec {rules : alloc.vec.Vec env.Rule} {c : U32}
    {it it' : core.slice.iter.Iter env.Rule} {o : Option env.Rule}
    (hit : core.slice.Slice.iter (alloc.vec.Vec.deref rules) = ok it)
    (hfind : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
      nbe.Engine.iota.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RuleBool it c = ok (o, it')) :
    o = rules.val.find? (fun r => r.ctor == c) := by
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  simpa [alloc.vec.Vec.deref] using stdmodel_find_rule_spec c hfind

/-! ### 3. `View.is_constructor`, `View.is_pi`, and `View.levels` Specs -/

theorem view_is_constructor_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal} {b : Bool}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_constructor vw v = ok b) :
    b = true ↔ IsCtorV a := by
  unfold nbe.View.is_constructor at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec_c2 hvw hv1
  cases hr with
  | neutral hv hh _ =>
    rw [hsv] at hv; cases hv
    cases hh with
    | @const _ _ c _ _ =>
      cases c <;> dsimp only at h <;> cases Result.ok_injective h <;> simp [IsCtorV]
    | rigid _ => cases Result.ok_injective h; simp [IsCtorV]
    | loc _ _ => cases Result.ok_injective h; simp [IsCtorV]
    | proj _ => cases Result.ok_injective h; simp [IsCtorV]
    | stuck _ _ => cases Result.ok_injective h; simp [IsCtorV]
    | letVal _ _ => cases Result.ok_injective h; simp [IsCtorV]
  | lam hv _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]
  | pi hv _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]
  | lamType hv _ _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]
  | sort hv _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]
  | nat hv => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]
  | str hv => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]
  | unused hv => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsCtorV]

theorem view_is_pi_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal} {b : Bool}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_pi vw v = ok b) :
    b = true ↔ IsPi a := by
  unfold nbe.View.is_pi at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec_c2 hvw hv1
  cases hr with
  | pi hv _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | lamType hv _ _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | lam hv _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | sort hv _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | nat hv => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | str hv => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | unused hv => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]
  | neutral hv _ _ => rw [hsv] at hv; cases hv; cases Result.ok_injective h; simp [IsPi]

theorem view_levels_spec {en : nbe.Engine} {vw : nbe.View} {l : nbe.List} {us : List Lvl} {sl : Slice U32}
    (hvw : nbe.Engine.view en = ok vw) (hl : (EngineRd en).LvlsReads l us)
    (hsl : nbe.View.levels vw l = ok sl) :
    List.Forall₂ (EngineRd en).LvlReads sl.val us := by
  obtain ⟨sl0, hsl0, hfor0⟩ := hl
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.levels at hsl
  simp only [lift, bind_ok] at hsl
  have hg := vec_index_usize_eq_c2 hsl
  rw [hs, cast_u32_usize_val, hsl0] at hg
  have heq : sl = sl0 := (Option.some.inj hg).symm
  exact heq ▸ hfor0

/-! ### 4. `Inv.of_levels_eq` -/

private theorem levels_eq_loop_spec {W Δ a b slA slB usA usB}
    (hlen : slA.val.length = slB.val.length) :
    ∀ {iter : core.ops.range.Range Usize} {en : nbe.Engine}
      {res : _root_.Sum nbe.Engine nbe.Engine} {G : Ghost},
      Inv W G Δ en →
      iter.end.val = slA.val.length →
      iter.start.val ≤ slA.val.length →
      en.s.lists.val[a.val]? = some slA → List.Forall₂ (EngineRd en).LvlReads slA.val usA →
      en.s.lists.val[b.val]? = some slB → List.Forall₂ (EngineRd en).LvlReads slB.val usB →
      nbe.Engine.levels_eq_loop iter en a b = ok res →
      match res with
      | .inl en' => EnginePost W G Δ en en' G ∧ usA.drop iter.start.val = usB.drop iter.start.val
      | .inr en' => EnginePost W G Δ en en' G := by
  partial_induct nbe.Engine.levels_eq_loop
  intro loop ih iter en res G hinv hend hle hslA hforA hslB hforB h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  have hnx := Leap.Refinement.Models.range_next_usize_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hnx.1 hlt
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    simp only [hvw, bind_ok] at h
    obtain ⟨sA, hsA, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    obtain ⟨sB, hsB, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨⟨b1, self1⟩, hleq, h⟩ := bind_eq_ok h
    have hsAEq : sA = slA := by
      obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
      unfold nbe.View.levels at hsA; simp only [lift, bind_ok] at hsA
      have hg := vec_index_usize_eq_c2 hsA; rw [hs, cast_u32_usize_val, hslA] at hg
      exact (Option.some.inj hg).symm
    have hsBEq : sB = slB := by
      obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
      unfold nbe.View.levels at hsB; simp only [lift, bind_ok] at hsB
      have hg := vec_index_usize_eq_c2 hsB; rw [hs, cast_u32_usize_val, hslB] at hg
      exact (Option.some.inj hg).symm
    subst sA; subst sB
    have hltA : iter.start.val < slA.val.length := hend ▸ hlt
    have hltB : iter.start.val < slB.val.length := hlen ▸ hltA
    have huEq : u = slA.val[iter.start.val]'hltA := by
      have hsp := Slice.index_usize_spec slA iter.start hltA
      rw [hu, WP.spec_ok] at hsp; exact hsp
    have hvEq : v1 = slB.val[iter.start.val]'hltB := by
      have hsp := Slice.index_usize_spec slB iter.start hltB
      rw [hv1, WP.spec_ok] at hsp; exact hsp
    have hltUsA : iter.start.val < usA.length := hforA.length_eq ▸ hltA
    have hltUsB : iter.start.val < usB.length := hforB.length_eq ▸ hltB
    have huR : (EngineRd en).LvlReads u (usA[iter.start.val]'hltUsA) := by
      rw [huEq]; exact List.forall₂_iff_get.mp hforA |>.2 iter.start.val hltA hltUsA
    have hvR : (EngineRd en).LvlReads v1 (usB[iter.start.val]'hltUsB) := by
      rw [hvEq]; exact List.forall₂_iff_get.mp hforB |>.2 iter.start.val hltB hltUsB
    obtain ⟨hp1, hsound, _⟩ := Inv.of_level_eq hinv huR hvR hleq
    cases b1 with
    | false =>
      cases Result.ok_injective h
      exact hp1
    | true =>
      have hhdEq : usA[iter.start.val]'hltUsA = usB[iter.start.val]'hltUsB := hsound rfl
      have hrec := ih hp1.inv (hend1.symm ▸ hend) (by omega)
        (hp1.ext.lists _ _ hslA) (hforA.imp (fun _ _ hr => hp1.ext.lvl hr))
        (hp1.ext.lists _ _ hslB) (hforB.imp (fun _ _ hr => hp1.ext.lvl hr)) h
      cases res with
      | inr en' => exact hp1.trans hrec
      | inl en' =>
        obtain ⟨hp2, htail⟩ := hrec
        refine ⟨hp1.trans hp2, ?_⟩
        rw [List.drop_eq_getElem_cons hltUsA, List.drop_eq_getElem_cons hltUsB, hhdEq, ← hst1, htail]
  · obtain ⟨ho, hiter1⟩ := hnx.2 (Nat.le_of_not_lt hlt)
    subst o; subst iter1
    cases Result.ok_injective h
    have hgeA : usA.length ≤ iter.start.val := by rw [← hforA.length_eq, ← hend]; omega
    have hgeB : usB.length ≤ iter.start.val := by rw [← hforB.length_eq, ← hlen, ← hend]; omega
    exact ⟨EnginePost.refl hinv, by rw [List.drop_eq_nil_of_le hgeA, List.drop_eq_nil_of_le hgeB]⟩

theorem Inv.of_levels_eq {W G Δ} {en en' : nbe.Engine} {a b : nbe.List} {res : Bool}
    {usA usB : List Lvl}
    (hinv : Inv W G Δ en)
    (ha : (EngineRd en).LvlsReads a usA) (hb : (EngineRd en).LvlsReads b usB)
    (h : nbe.Engine.levels_eq en a b = ok (res, en')) :
    EnginePost W G Δ en en' G ∧ (res = true → usA = usB) := by
  unfold nbe.Engine.levels_eq at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hab : a = b := by
      unfold nbe.List.Insts.CoreCmpPartialEqList.eq at hb1
      simpa [core.cmp.impls.PartialEqU32.eq] using Result.ok_injective hb1
    subst hab
    have heq : usA = usB := by
      obtain ⟨sl1, hsl1, hf1⟩ := ha
      obtain ⟨sl2, hsl2, hf2⟩ := hb
      rw [hsl1] at hsl2; cases hsl2
      generalize hslv : sl1.val = ls at hf1 hf2; clear hslv
      induction hf1 generalizing usB with
      | nil => cases hf2; rfl
      | cons h1 _ ih => cases hf2 with | cons h2 hr => rw [h1.functional h2, ih hr]
    exact ⟨EnginePost.refl hinv, fun _ => heq⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    simp only [hvw, bind_ok] at h
    obtain ⟨sA, hsA, h⟩ := bind_eq_ok h
    obtain ⟨sB, hsB, h⟩ := bind_eq_ok h
    by_cases hne : (Slice.len sA != Slice.len sB) = true
    · simp only [hne, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hlen : sA.val.length = sB.val.length := by simpa [bne_iff_ne] using hne
      obtain ⟨slA, hslA, hforA⟩ := ha
      obtain ⟨slB, hslB, hforB⟩ := hb
      have hsAEq : sA = slA := by
        obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
        unfold nbe.View.levels at hsA; simp only [lift, bind_ok] at hsA
        have hg := vec_index_usize_eq_c2 hsA; rw [hs, cast_u32_usize_val, hslA] at hg
        exact (Option.some.inj hg).symm
      have hsBEq : sB = slB := by
        obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
        unfold nbe.View.levels at hsB; simp only [lift, bind_ok] at hsB
        have hg := vec_index_usize_eq_c2 hsB; rw [hs, cast_u32_usize_val, hslB] at hg
        exact (Option.some.inj hg).symm
      subst sA; subst sB
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hlp := levels_eq_loop_spec hlen hinv (by simp [Slice.len]) (Nat.zero_le _)
        hslA hforA hslB hforB hs2
      cases s2 with
      | inl e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hlp.1, fun _ => by simpa using hlp.2⟩
      | inr self1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hlp, fun ht => nomatch ht⟩

/-! ### 5. Universe Positivity and `positive_instance_sound` -/

theorem universes_positive_sound {en : nbe.Engine} {l : U32} {u : Lvl}
    (hl : (EngineRd en).LvlReads l u)
    (h : term.Universes.positive en.s.u l = ok true) : u.Positive := by
  unfold term.Universes.positive at h
  exact definitely_positive_lvlEval hl h

theorem terms_positive_sound {W G Δ} {en : nbe.Engine} {l : U32} {u : Lvl}
    (hinv : Inv W G Δ en) (hlt : l.val < arenaLen en.t.u.levels) (hl : W.level l = some u)
    (h : term.Terms.positive en.t l = ok true) : u.Positive := by
  unfold term.Terms.positive term.Universes.positive at h
  exact definitely_positive_lvlEval (hinv.world.srcLevels.2.2 l u hlt hl) h

private theorem lvl_positive_under {u : Lvl} {σ : CEnv} (h : u.Positive) :
    (u.under σ).Positive := fun φ => h (σ.subst φ)

private theorem substOf_find_eq (ps : List U32) (us : List Lvl) (p : U32)
    (hlen : ps.length = us.length) :
    ∀ (k : Nat) (hk : k < ps.length),
      (∀ j < k, ps[j]? ≠ some p) →
      ps[k]? = some p →
      ∀ φ, substOf ps us φ p = (us[k]'(hlen ▸ hk)) φ := by
  induction ps generalizing us with
  | nil => intro k hk; simp at hk
  | cons p0 ps ih =>
    cases us with
    | nil => simp at hlen
    | cons u0 us =>
      intro k hk hprev hcur φ
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hcur
        subst hcur
        simp [substOf]
      | succ k =>
        have hne : p0 ≠ p := by
          have := hprev 0 (Nat.zero_lt_succ k)
          simpa using this
        have hbeq : (p0 == p) = false := beq_false_of_ne hne
        simp only [substOf, List.zip_cons_cons, List.find?_cons, hbeq]
        exact ih us (by simpa using hlen) k (by simpa using hk)
          (fun j hj => by simpa using hprev (j + 1) (Nat.succ_lt_succ hj))
          (by simpa using hcur) φ

private theorem positive_under_loop_sound {en : nbe.Engine}
    {params args : Slice U32} {us : List Lvl} {p : U32}
    (hlen : params.val.length = args.val.length)
    (hfor : List.Forall₂ (EngineRd en).LvlReads args.val us) :
    ∀ {i : Usize} {res : _root_.Sum Bool Unit},
      (∀ j < i.val, params.val[j]? ≠ some p) →
      nbe.Engine.positive_under_loop params args en.s p i = ok res →
      res = .inl true →
      ((Lvl.param p).under (CEnv.root params.val us)).Positive := by
  partial_induct nbe.Engine.positive_under_loop
  intro loop ih i res hprev h htrue
  dsimp only at h
  by_cases hlt : i.val < params.val.length
  · have hltU : i < Slice.len params := by simpa [Slice.len, UScalar.lt_equiv] using hlt
    rw [ite_eq_left hltU] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2Eq : i2 = params.val[i.val]'hlt := by
      have hsp := Slice.index_usize_spec params i hlt
      rw [hi2, WP.spec_ok] at hsp; exact hsp
    by_cases hp : i2 = p
    · rw [ite_eq_left hp] at h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      cases htrue
      have hltA : i.val < args.val.length := hlen ▸ hlt
      have hltUs : i.val < us.length := hfor.length_eq ▸ hltA
      have hi3Eq : i3 = args.val[i.val]'hltA := by
        have hsp := Slice.index_usize_spec args i hltA
        rw [hi3, WP.spec_ok] at hsp; exact hsp
      have hi3R : (EngineRd en).LvlReads i3 (us[i.val]'hltUs) := by
        rw [hi3Eq]; exact (List.forall₂_iff_get.mp hfor).2 i.val hltA hltUs
      have hpos : (us[i.val]'hltUs).Positive := universes_positive_sound hi3R hb
      intro φ
      have hsub := substOf_find_eq params.val us p (hlen.trans hfor.length_eq) i.val hlt hprev
        (by rw [List.getElem?_eq_getElem hlt, ← hi2Eq, hp]) φ
      change substOf params.val us φ p > 0
      rw [hsub]
      exact hpos φ
    · rw [ite_eq_right hp] at h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hi3Val : i3.val = i.val + 1 := by
        rw [← Result.ok_injective hi3]
        exact usize_wrapping_succ_val i hlt params.property
      have hprev' : ∀ j < i3.val, params.val[j]? ≠ some p := fun j hj => by
        rw [hi3Val] at hj
        by_cases hjeq : j = i.val
        · subst hjeq
          rw [List.getElem?_eq_getElem hlt, ← hi2Eq]
          intro heq; exact hp (Option.some.inj heq)
        · exact hprev j (by omega)
      exact ih hprev' h htrue
  · have hnot : ¬ (i < Slice.len params) := by simpa [Slice.len, UScalar.lt_equiv] using hlt
    rw [ite_eq_right hnot] at h
    cases Result.ok_injective h
    cases htrue

private theorem positive_under_sound {W G Δ} {en : nbe.Engine}
    {params args : Slice U32} {us : List Lvl}
    (hinv : Inv W G Δ en) (hlen : params.val.length = args.val.length)
    (hfor : List.Forall₂ (EngineRd en).LvlReads args.val us) :
    ∀ {l : U32} {lv : Lvl},
      LvlEval (arenaCell en.t.u.levels) l lv →
      nbe.Engine.positive_under en l params args = ok true →
      (lv.under (CEnv.root params.val us)).Positive := by
  intro l lv hev
  induction hev with
  | zero hi =>
    intro h; rw [nbe.Engine.positive_under] at h
    simp only [lift, bind_ok] at h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    have huEq : u = .Zero := by
      have hsp := arena_index_c2 hu hinv.world.srcLevels.1
      rw [hi] at hsp; exact (Option.some.inj hsp).symm
    subst huEq; cases Result.ok_injective h
  | @param l p hi =>
    intro h; rw [nbe.Engine.positive_under] at h
    simp only [lift, bind_ok] at h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    have huEq : u = .Param p := by
      have hsp := arena_index_c2 hu hinv.world.srcLevels.1
      rw [hi] at hsp; exact (Option.some.inj hsp).symm
    subst huEq
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr _ => cases Result.ok_injective h
    | inl b =>
      have hb : b = true := Result.ok_injective h
      subst hb
      exact positive_under_loop_sound hlen hfor (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) hs rfl
  | succ _ _ _ =>
    intro _ φ; exact Nat.succ_pos _
  | @max l a b ua ub hi _ _ iha ihb =>
    intro h; rw [nbe.Engine.positive_under] at h
    simp only [lift, bind_ok] at h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    have huEq : u = .Max a b := by
      have hsp := arena_index_c2 hu hinv.world.srcLevels.1
      rw [hi] at hsp; exact (Option.some.inj hsp).symm
    subst huEq
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | true =>
      intro φ
      have := iha hb1 φ
      exact Nat.lt_of_lt_of_le this (Nat.le_max_left _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro φ
      have := ihb h φ
      exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
  | @imax l a b ua ub hi _ _ _ ihb =>
    intro h; rw [nbe.Engine.positive_under] at h
    simp only [lift, bind_ok] at h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    have huEq : u = .IMax a b := by
      have hsp := arena_index_c2 hu hinv.world.srcLevels.1
      rw [hi] at hsp; exact (Option.some.inj hsp).symm
    subst huEq
    intro φ
    have hb := ihb h φ
    change Lvl.imax (ua.under (CEnv.root params.val us)) (ub.under (CEnv.root params.val us)) φ > 0
    unfold Lvl.imax
    have hne : ub.under (CEnv.root params.val us) φ ≠ 0 := Nat.ne_of_gt hb
    simp only [hne, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hb (Nat.le_max_right _ _)

theorem positive_instance_sound {W G Δ} {en : nbe.Engine}
    {l : U32} {params : Slice U32} {ls : nbe.List} {lv : Lvl} {us : List Lvl}
    (hinv : Inv W G Δ en) (hlt : l.val < arenaLen en.t.u.levels) (hlv : W.level l = some lv)
    (hls : (EngineRd en).LvlsReads ls us)
    (h : nbe.Engine.positive_instance en l params ls = ok true) :
    (lv.under (CEnv.root params.val us)).Positive := by
  unfold nbe.Engine.positive_instance at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
  have hfor := view_levels_spec hvw hls hs
  have hargsVal : args.val = s.val := by
    have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s (fun _ _ => rfl)
    rw [hargs, WP.spec_ok] at hsp
    exact congrArg Slice.val hsp.symm
  by_cases hne : (Slice.len params != alloc.vec.Vec.len args) = true
  · simp only [hne, ↓reduceIte] at h
    exact lvl_positive_under (terms_positive_sound hinv hlt hlv h)
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have hlen : params.val.length = (alloc.vec.Vec.deref args).val.length := by
      have : params.val.length = args.val.length := by simpa [bne_iff_ne] using hne
      simpa [alloc.vec.Vec.deref] using this
    have hfor' : List.Forall₂ (EngineRd en).LvlReads (alloc.vec.Vec.deref args).val us := by
      simpa [alloc.vec.Vec.deref, hargsVal] using hfor
    exact positive_under_sound hinv hlen hfor' (hinv.world.srcLevels.2.2 l lv hlt hlv) h

/-! ### 6. `Inv.of_nat_constructor` and `Inv.of_major_function_expected` -/

private theorem array_empty_to_slice_val_c2 :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem array_one_to_slice_val_c2 (x : nbe.V) :
    (Array.to_slice (Array.make 1#usize [x])).val = [x] := by
  simp [Array.to_slice, Array.make]

def NatCtorPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine) (k : Nat)
    (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok out =>
      ∃ c, ReadsVal (EngineRd en') out c ∧ Closed c ∧
        G'.handles.val out = .independent ∧ NatCtor W k c

theorem Inv.of_nat_constructor {W G Δ} {en en' : nbe.Engine} {v : nbe.V} {k : Nat}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) v (.nat k))
    (h : nbe.Engine.nat_constructor en v = ok (r, en')) :
    NatCtorPost W G Δ en en' k r := by
  unfold nbe.Engine.nat_constructor at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    unfold core.option.Option.unwrap at h; simp at h
  | some bu =>
    have hkEq : k = bu.val := CVal.nat.inj (view_nat_value_spec_c2 hvw hRead ho)
    subst hkEq
    unfold core.option.Option.unwrap at h
    simp only [ofOption, bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    simp only [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone_spec, Result.ok.injEq] at hn
    subst hn
    obtain ⟨bz, hbz, h⟩ := bind_eq_ok h
    simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero_spec,
      Result.ok.injEq] at hbz
    subst hbz
    by_cases h0 : bu.val = 0
    · simp only [h0, decide_true, ↓reduceIte] at h
      obtain ⟨⟨r0, self0⟩, hr0, h⟩ := bind_eq_ok h
      obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
      cases r0 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, hp0, (by receipt)⟩
      | Ok z =>
        have hself0 : self0 = en := hok0 z rfl
        subst self0
        simp only [lift, bind_ok] at h
        obtain ⟨⟨v2, self1⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hRes := hinv.world.knownReserved en.known.nat_zero (toStr "Nat.zero") z en
          (Or.inr (Or.inl ⟨rfl, rfl⟩)) hr0
        rw [hinv.world.known] at hRes
        obtain ⟨G1, cZ, hp1, hFitsZ, hv2R, hv2O⟩ :=
          Inv.of_named_empty hinv array_empty_to_slice_val_c2 hnm
        refine ⟨G1, hp1, .neutral (.const z [] cZ) [], hv2R,
          fun _ => .neutral .const (fun _ h => by cases h), hv2O, ?_⟩
        rw [h0]; exact ⟨z, hRes, cZ, hFitsZ, rfl⟩
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨r0, self0⟩, hr0, h⟩ := bind_eq_ok h
      obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
      cases r0 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, hp0, (by receipt)⟩
      | Ok s =>
        have hself0 : self0 = en := hok0 s rfl
        subst self0
        simp only [lift, bind_ok] at h
        obtain ⟨⟨succV, self1⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨bu1, hbu1, h⟩ := bind_eq_ok h
        simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec,
          Result.ok.injEq] at hbu1
        subst hbu1
        obtain ⟨bu2, hbu2, h⟩ := bind_eq_ok h
        have hge1 : 1 ≤ bu.val := Nat.pos_of_ne_zero h0
        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec,
          hge1, ↓reduceIte, Result.ok.injEq] at hbu2
        subst hbu2
        obtain ⟨⟨predV, self2⟩, hnat, h⟩ := bind_eq_ok h
        have hRes := hinv.world.knownReserved en.known.nat_succ (toStr "Nat.succ") s en
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr0
        rw [hinv.world.known] at hRes
        obtain ⟨G1, cS, hp1, hFitsS, hSuccR, hSuccO⟩ :=
          Inv.of_named_empty hinv array_empty_to_slice_val_c2 hnm
        obtain ⟨G2, hp2, hPredR, hPredO⟩ := Inv.of_nat hp1.inv hnat
        have hp12 := hp1.trans hp2
        -- Unfold `neutral_apply self2 succV predV`
        obtain ⟨⟨v2, self3⟩, hna, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold nbe.Engine.neutral_apply at hna
        obtain ⟨vw2, hvw2, hna⟩ := bind_eq_ok hna
        obtain ⟨⟨hd2, sp2⟩, hsp2, hnas⟩ := bind_eq_ok hna
        simp only [lift, bind_ok] at hnas
        have hSuccR2 := hSuccR.mono hp2.ext
        cases hSuccR2 with
        | neutral hsv2 hh2 hspR2 =>
          cases hh2 with
          | const hlvls2 =>
            rename_i spV l2
            -- `nbe.View.spine vw2 succV = ok (hd2, sp2)` gives `hd2 = .Const s l2 cS` and `sp2` reads `[]`
            unfold nbe.View.spine at hsp2
            obtain ⟨val2, hval2, hsp2⟩ := bind_eq_ok hsp2
            obtain ⟨_, _, _, hsv2'⟩ := view_val_spec_c2 hvw2 hval2
            rw [hsv2] at hsv2'; cases hsv2'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp2)
            obtain ⟨bvs2, hbvs2, hfor2⟩ := SpineHandles.of_reads hspR2
            have hbvsNil : bvs2 = [] := by cases hfor2; rfl
            subst hbvsNil
            have hextra : List.Forall₂ (ReadsVal (EngineRd self2))
                (Array.to_slice (Array.make 1#usize [predV])).val [.nat (bu.val - 1)] := by
              rw [array_one_to_slice_val_c2]
              exact List.Forall₂.cons hPredR List.Forall₂.nil
            have hcompat : ∀ u ∈ [] ++ (Array.to_slice (Array.make 1#usize [predV])).val,
                UsableBy (((headOrigin G2 (EngineRd self2) (.Const s l2 cS)).join
                  (LocalOrigin.joinList ([].map G2.handles.val))).join
                  (LocalOrigin.joinList ((Array.to_slice (Array.make 1#usize [predV])).val.map G2.handles.val)))
                  (G2.handles.val u) := fun u hu => by
              rw [List.nil_append, array_one_to_slice_val_c2] at hu
              simp only [List.mem_singleton] at hu; subst hu
              rw [hPredO]; exact fun _ _ => trivial
            obtain ⟨G3, hp3, hv2R, hv2O⟩ := Inv.of_neutral_apply_slice hp2.inv
              (.const hlvls2) hspR2 hbvs2 hextra
              (fun _ _ _ heq => by cases heq; exact hFitsS) trivial hcompat hnas
            have hv2OIndep : G3.handles.val v2 = .independent := by
              rw [hv2O, array_one_to_slice_val_c2]
              simp [headOrigin, LocalOrigin.joinList, LocalOrigin.join, hPredO]
            have hbuSucc : bu.val = (bu.val - 1) + 1 := by omega
            refine ⟨G3, hp12.trans hp3, .neutral (.const s [] cS) [.nat (bu.val - 1)],
              by simpa using hv2R,
              fun _ => .neutral .const (fun x hx => by simp at hx; subst hx; exact .nat),
              hv2OIndep, ?_⟩
            rw [hbuSucc]
            exact ⟨s, hRes, cS, hFitsS, rfl⟩

theorem Inv.of_major_function_expected {W G Δ} {en en' : nbe.Engine}
    {n : U32} {lvls : nbe.List} {args : Slice nbe.V} {f : nbe.Fail}
    {us : List Lvl} {argVals : List CVal}
    (hinv : Inv W G Δ en) (hl : (EngineRd en).LvlsReads lvls us)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argVals)
    (hallow : ∀ u ∈ args.val, (G.handles.val u).Allows Δ) (hbelow : ∀ a ∈ argVals, a.Below en.d.val)
    (h : nbe.Engine.major_function_expected en n lvls args = ok (f, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ FailureIn W G' Δ en' f := by
  unfold nbe.Engine.major_function_expected at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨value, self1⟩, hconst, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hd⟩ := bind_eq_ok h
    obtain ⟨G1, _, hp1, _, hvR, hvO⟩ := Inv.of_constant hinv hl hconst
    refine ⟨G1, hp1.trans (EnginePost.of_diagnostic hp1.inv hd), diagnostic_failureIn ?_ hd⟩
    simp only [KindAt, ExprAt]
    exact ⟨_, hvR, .neutral .const (fun _ ha => by cases ha), by rw [hvO]; trivial⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨value, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hd⟩ := bind_eq_ok h
    have hcEq : c = W.cls n := hinv.world.cls vw n c hvw hc
    have hsp0 : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero hinv.cache.spines0
    have hbvs0 : SpineHandles (EngineRd en) 0#u32 [] := SpineHandles.zero hinv.cache.spines0
    have hcompat : ∀ u ∈ [] ++ args.val,
        UsableBy (((headOrigin G (EngineRd en) (.Const n lvls c)).join
          (LocalOrigin.joinList ([].map G.handles.val))).join
          (LocalOrigin.joinList (args.val.map G.handles.val))) (G.handles.val u) := fun u hu => by
      simp only [List.nil_append, headOrigin, List.map_nil, LocalOrigin.joinList,
        LocalOrigin.join_independent_left] at hu ⊢
      have hjoinList_compat : ∀ (l : List nbe.V),
          (∀ x ∈ l, (G.handles.val x).Allows Δ) → u ∈ l →
          UsableBy (LocalOrigin.joinList (l.map G.handles.val)) (G.handles.val u) := by
        intro l hlAll huL
        have hjoinAllow : (LocalOrigin.joinList (l.map G.handles.val)).Allows Δ := by
          clear huL
          induction l with
          | nil => trivial
          | cons x xs ih =>
            exact (LocalOrigin.join_allows_refines
              (hlAll x (List.mem_cons_self ..))
              (ih (fun y hy => hlAll y (List.mem_cons_of_mem _ hy)))).1
        intro Δ' hΔ'
        cases hGu : G.handles.val u with
        | independent => trivial
        | dependent ctx =>
          have hctx : Δ.context = ctx := by have := hlAll u huL; rwa [hGu] at this
          have hDep : ∃ c0, LocalOrigin.joinList (l.map G.handles.val) = .dependent c0 := by
            clear hjoinAllow hΔ'
            induction l with
            | nil => cases huL
            | cons x xs ih =>
              simp only [List.map_cons, LocalOrigin.joinList]
              rcases List.mem_cons.mp huL with rfl | hmem
              · rw [hGu]; cases LocalOrigin.joinList (xs.map G.handles.val) <;> exact ⟨ctx, rfl⟩
              · obtain ⟨c0, hc0⟩ := ih (fun y hy => hlAll y (List.mem_cons_of_mem _ hy)) hmem
                rw [hc0]; cases G.handles.val x with
                | independent => exact ⟨c0, rfl⟩
                | dependent c1 => exact ⟨c1, rfl⟩
          obtain ⟨c0, hc0⟩ := hDep
          rw [hc0] at hjoinAllow hΔ'
          have : ctx = c0 := hctx.symm.trans hjoinAllow
          exact hΔ'.trans this.symm
      exact hjoinList_compat args.val hallow hu
    obtain ⟨G1, hp1, hvR, hvO⟩ := Inv.of_neutral_apply_slice hinv (.const hl) hsp0 hbvs0 hargs
      (fun _ _ _ heq => by cases heq; exact Or.inl hcEq) trivial hcompat hnas
    refine ⟨G1, hp1.trans (EnginePost.of_diagnostic hp1.inv hd), diagnostic_failureIn ?_ hd⟩
    simp only [KindAt, ExprAt]
    refine ⟨_, hvR, by rw [hp1.sameD]; exact .neutral .const (fun a ha => hbelow a (by simpa using ha)), ?_⟩
    rw [hvO]
    simp only [headOrigin, List.map_nil, LocalOrigin.joinList, LocalOrigin.join_independent_left,
      LocalOrigin.join_independent_right]
    exact origin_joinList_allows (fun y hy => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact hallow u hu)

/-! ### 7. Pure `Derives` Composition Lemmas for Batch C2 -/

theorem Derives.applySpine_cons_inv {W : World} {Δ : Ctx} {f a : CVal} {rest : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine f (a :: rest) r)) :
    ∃ r1, Derives W Δ (.apply f a r1) ∧ Derives W Δ (.applySpine r1 rest r) := by
  cases h with
  | applySpineCons ha hs => exact ⟨_, ha, hs⟩

theorem Derives.applySpine_split_append {W : World} {Δ : Ctx} {f : CVal} {ps fs : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine f (ps ++ fs) r)) :
    ∃ r0, Derives W Δ (.applySpine f ps r0) ∧ Derives W Δ (.applySpine r0 fs r) := by
  induction ps generalizing f with
  | nil => exact ⟨f, .applySpineNil, h⟩
  | cons p ps ih =>
    cases h with
    | applySpineCons ha hs =>
      obtain ⟨r0, hps, hfs⟩ := ih hs
      exact ⟨r0, .applySpineCons ha hps, hfs⟩

theorem Derives.etaFields_of_applySpine {W : World} {Δ : Ctx} {m : CVal} {induct : U32} :
    ∀ {k : Nat} {fs : List CVal} {acc r : CVal},
      (∀ (j : Nat) (hj : j < fs.length), Derives W Δ (.project m induct (k + j) (fs[j]'hj))) →
      Derives W Δ (.applySpine acc fs r) →
      Derives W Δ (.etaFields m induct k (k + fs.length) acc r) := by
  intro k fs
  induction fs generalizing k with
  | nil =>
    intro acc r _ hs
    cases hs with
    | applySpineNil => simpa using Derives.etaFieldsDone
  | cons p ps ih =>
    intro acc r hproj hs
    cases hs with
    | applySpineCons ha hs' =>
      have hp0 : Derives W Δ (.project m induct k p) := by
        simpa using hproj 0 (Nat.zero_lt_succ _)
      have hrest := ih (k := k + 1) (fun j hj => by
        have := hproj (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this) hs'
      have hlen : k + (p :: ps).length = (k + 1) + ps.length := by simp; omega
      rw [hlen]
      exact .etaFieldsNext (by omega) hp0 ha hrest

theorem Derives.instMany_trans {W : World} {Δ : Ctx} {T T' R : CVal} {xs ys : List CVal}
    (h1 : Derives W Δ (.instMany T xs T')) (h2 : Derives W Δ (.instMany T' ys R)) :
    Derives W Δ (.instMany T (xs ++ ys) R) := by
  generalize hj : Form.instMany T xs T' = j at h1
  induction h1 generalizing T xs T' with
  | instManyNil => cases hj; exact h2
  | instManyCons hw hpi hi _ _ _ ih =>
    cases hj
    exact .instManyCons hw hpi hi (ih h2 rfl)
  | _ => cases hj

theorem Derives.convArgs_append {W : World} {Δ : Ctx} {xs ys xs' ys' : List CVal}
    (h1 : Derives W Δ (.convArgs xs ys)) (h2 : Derives W Δ (.convArgs xs' ys')) :
    Derives W Δ (.convArgs (xs ++ xs') (ys ++ ys')) := by
  generalize hj : Form.convArgs xs ys = j at h1
  induction h1 generalizing xs ys with
  | convArgsNil => cases hj; exact h2
  | convArgsCons ht hf _ _ _ ih =>
    cases hj
    exact .convArgsCons ht hf (ih h2 rfl)
  | _ => cases hj

end Layered.Nbe.Physical
