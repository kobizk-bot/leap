import Layered.Nbe.Physical.Checkpoint
import Layered.Nbe.Physical.InvBatchB
import Layered.Nbe.Physical.KeyEnvFrames
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L002_1
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.Twin.Bodies.L015_1

/-!
# Batch C1 Store, String, Native-Arithmetic, and Increment-Chain Helpers (`InvBatchC1`)

Proves preservation of `Inv` / `EnginePost` and pure model specifications for all outside-`Core`
primitives called by Batch C1 (`Locals`, `StringsNats`, `DeltaArith`):
- Cache updates: `Inv.setUnfolded`, `Inv.setLocalValues`,
  `Inv.setClosed`
- Pure/control primitives: `Inv.of_closed`, `Inv.of_charge_probe`, `Inv.of_string_expansion_supported`,
  `Inv.of_string_parts`, `Inv.of_list`, `Inv.of_named`
- `HashMap` helpers: `hashmap_contains_key_mem_u32_u32`, `hashmap_get_mem_u32`, `hashmap_insert_mem_u32`
- `Rev Chars` UTF-8 reverse iteration: `rev_chars_init`, `rev_chars_next`
- `Derives` / `Evidence` WHNF + `asNat` composition helpers
- `nbe.native_count` and `verified_shift.shift_right` arithmetic soundness
- `PendingChain` invariant and `finish_increment_pending_spec`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Nbe.Physical

/-! ### 1. HashMap Lookup/Contains/Insert Helpers -/

private theorem eq_spec_pair_u32_u32_c1 :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := fun k q => by
  rcases k with ⟨k1, k2⟩; rcases q with ⟨q1, q2⟩
  by_cases h1 : k1 = q1 <;> by_cases h2 : k2 = q2 <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2, core.cmp.impls.PartialEqU32.eq, h1, h2]

theorem hashmap_contains_key_mem_u32_u32 {V : Type}
    {m : std.collections.hash.map.HashMap (U32 × U32) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32}
    (h : std.collections.hash.map.HashMap.contains_key
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) m k = ok true) :
    ∃ v, (k, v) ∈ m.contents.entries := by
  have hsp := KernelModel.map_contains_spec
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket (U32 × U32))
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    id ⟨fun _ => rfl, eq_spec_pair_u32_u32_c1⟩ m k
  rw [h, WP.spec_ok] at hsp
  simp only [id_eq] at hsp
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsp.symm
  have hmem : p ∈ m.contents.entries := List.mem_of_find?_eq_some hp
  have hdec := List.find?_some hp
  have hp1 : p.1 = k := by simpa using hdec
  exact ⟨p.2, by rcases p with ⟨pk, pv⟩; simp only at hp1; subst hp1; exact hmem⟩

theorem hashmap_get_mem_u32 {V : Type}
    {m : std.collections.hash.map.HashMap U32 V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : V}
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k = ok (some v)) :
    (k, v) ∈ m.contents.entries := by
  obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem borrow_spec_u32 h
  exact hk0 ▸ hmem

theorem hashmap_insert_mem_u32 {V : Type}
    {m m' : std.collections.hash.map.HashMap U32 V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem Leap.Refinement.Models.eqSpec_u32 h

/-! ### 2. Batch C1 Cache and Store Update Lemmas -/

theorem Inv.setUnfolded {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {l : nbe.List} {v : nbe.V} {us : List Lvl} {d : DeclInfo} {val : U32}
    {hints : Kernel.env.Hints} {a : CVal} {σ₀ : CEnv}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hins : ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = (n, l) ∧ v' = v) ∨ (k', v') ∈ en.s.unfolded.contents.entries)
    (hl : (EngineRd en).LvlsReads l us) (hd : W.decl n = some d)
    (hkind : d.kind = .Definition val hints) (hsafe : d.Safe) (hlen : d.params.length = us.length)
    (ha : ReadsVal (EngineRd en) v a) (hcl : Closed a) (ho : G.handles.val v = .independent)
    (hroot : σ₀.IsRoot d.params us)
    (hev : Evidence W G.locals .independent (.eval σ₀ val a)) :
    EnginePost W G Δ en { en with s := { en.s with unfolded := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with unfolded := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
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
      cache := hinv.cache.setUnfolded hins hl hd hkind hsafe hlen ha hcl ho hroot hev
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
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.lookupUnfolded {W G Δ} {en : nbe.Engine} {n l v}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_unfolded en (n, l) = ok (some v)) :
    UnfoldedEntry W (EngineRd en) G n l v := by
  unfold nbe.region.Engine.lookup_unfolded at get
  obtain ⟨o, base, get⟩ := bind_eq_ok get
  cases o with
  | some _ =>
    cases Result.ok_injective get
    exact hinv.cache.unfolded _ _ _ (hashmap_get_mem_u32_list base)
  | none =>
    dsimp only at get
    split at get
    · cases Result.ok_injective get
    · rename_i f active
      obtain ⟨k, packed, get⟩ := bind_eq_ok get
      obtain ⟨n', l', packed', valid⟩ := (hinv.intern f active).unfolded k v (table_get_has' get)
      obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val packed').symm.trans (pack_val packed))
      exact valid

theorem Inv.insertUnfolded {W G Δ} {en out : nbe.Engine} {n l v}
    (hinv : Inv W G Δ en) (insert : nbe.region.Engine.insert_unfolded en (n, l) v = ok out)
    (entry : UnfoldedEntry W (EngineRd en) G n l v) : EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_unfolded at insert
  split at insert
  · obtain ⟨⟨_, _⟩, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    obtain ⟨_, _, _, _, _, _, hl, hd, kind, safe, len, read, closed, origin, root, ev⟩ := entry
    exact hinv.setUnfolded (by assumption) (hashmap_insert_mem_u32_list write) hl hd kind safe len read closed origin root ev
  · rename_i f active
    obtain ⟨k, packed, insert⟩ := bind_eq_ok insert
    obtain ⟨_, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    have live : k ≠ core.num.U64.MAX := by
      obtain ⟨_, _, _, _, _, _, read, _⟩ := entry
      exact pack_ne_empty_right packed (list_read_lt_max hinv.clearable read)
    refine { old with
      ready := { old.ready with unfolded := old.ready.unfolded.insert live write }
      unfolded := ?_ }
    intro key val hit
    rcases table_insert_has write hit with ⟨rfl, rfl⟩ | keep
    · exact ⟨n, l, packed, entry⟩
    exact old.unfolded key val keep

theorem Inv.setClosed {W G Δ} {en : nbe.Engine} {c' : alloc.vec.Vec (Option Bool)}
    (hinv : Inv W G Δ en)
    (hcl : ClosedCacheOK (EngineRd { en with s := { en.s with closed := c' } })) :
    EnginePost W G Δ en { en with s := { en.s with closed := c' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with closed := c' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with closed := c' } }) :=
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
    .growth hx⟩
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
          rules := fun n0 rhs l v0 hmem => by
            obtain ⟨d, us, σ₀, a, hd, hl, hlen, hroot, ha, hcl0, hGv, hev⟩ :=
              hinv.extra.rules n0 rhs l v0 hmem
            exact ⟨d, us, σ₀, a, hd, hx.lvls hl, hlen, hroot, ha.mono hx, hcl0, hGv, hev⟩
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
          closed := hcl
          unused0 := hinv.extra.unused0
          signatures := hinv.extra.signatures
          scopeStore := hinv.extra.scopeStore.of_eq } }

theorem Inv.setLocalValues {W G Δ} {en : nbe.Engine} {lv' : alloc.vec.Vec (Option nbe.V)}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hlv : LocalValuesOK G Δ { en with local_values := lv' }) :
    EnginePost W G Δ en { en with local_values := lv' } G := by
  refine ⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { intern := hinv.intern
      binders := hinv.binders
      reverseKeys := hinv.reverseKeys
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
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
      localEval := hinv.localEval
      trialEvals := hinv.trialEvals
      spinesPos := hinv.spinesPos
      extra := { hinv.extra with localValues := hlv } }

/-! ### 3. `closed`, `charge_probe`, `string_expansion_supported`, `string_parts`, `list`, `named` -/

private theorem vec_pop_spec_c1 {α : Type} {v v' : alloc.vec.Vec α} {o : Option α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = ok (o, v')) :
    (o = none → v.val = [] ∧ v'.val = []) ∧
    (∀ x, o = some x → v.val = v'.val ++ [x]) := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨ho, hv'⟩ := Prod.mk.inj (Result.ok_injective h)
  constructor
  · intro hn
    rw [hn] at ho
    have hnil : v.val = [] := List.getLast?_eq_none_iff.mp ho
    refine ⟨hnil, ?_⟩
    rw [← hv']; simp [hnil]
  · intro x hs
    rw [hs] at ho
    have hne : v.val ≠ [] := by
      intro hnil; simp [hnil] at ho
    have hlast : v.val = v.val.dropLast ++ [x] := by
      have h1 := List.dropLast_append_getLast hne
      have h2 : v.val.getLast hne = x := by
        have h3 := List.getLast?_eq_some_getLast hne
        rw [ho] at h3; exact Option.some.inj h3.symm
      rw [h2] at h1; exact h1.symm
    have hdl : v'.val = v.val.dropLast := by
      rw [← hv', alloc.vec.Vec.from_val, List.dropLast_eq_take]
    rw [hdl]; exact hlast

private theorem vec_index_mut_usize_c1 {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    i.val < v.val.length ∧ v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.vec.Vec.index_usize at hx0
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx0; exact absurd hx0 (by simp)
  | some y =>
    rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx0
    cases Result.ok_injective hx0
    exact ⟨(List.getElem?_eq_some_iff.mp hg).1, rfl, fun z => alloc.vec.Vec.set_val_eq v i z⟩

private theorem vec_index_usize_eq_c1 {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

private theorem countOnes_eq_bitsBelow_c1 (k n : Nat) :
    StdModel.countOnes k n = bitsBelow n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [StdModel.countOnes, bitsBelow, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have hmap : ((List.range k).filter (fun x => n.testBit (Nat.succ x))).length =
        ((List.range k).filter (fun x => (n / 2).testBit x)).length := by
      congr 1; apply List.filter_congr; intro x _
      simp [Nat.testBit_succ]
    have hih := ih (n / 2)
    simp only [bitsBelow] at hih
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp only [h, Nat.testBit_zero, show (0 : Nat) ≠ 1 by decide, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_map, Function.comp_def, hmap, hih, Nat.zero_add]
    · simp only [h, Nat.testBit_zero, decide_true, ↓reduceIte, List.length_cons,
        List.length_map, Function.comp_def, hmap, hih]
      omega

private theorem u64_count_ones_eq_bitsBelow_c1 {m : U64} {r : U32}
    (h : core.num.U64.count_ones m = ok r) : r.val = bitsBelow m.val 64 := by
  have hEq := countOnes_eq_bitsBelow_c1 64 m.val
  unfold core.num.U64.count_ones at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simpa using hEq
  · simp at h

private theorem bitsBelow_lt_of_testBit {m : Nat} {i k : Nat}
    (hik : i < k) (hb : m.testBit i = true) : bitsBelow m i < bitsBelow m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold bitsBelow
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases heq : i = k
    · subst heq
      simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
      omega
    · have hlt : i < k := by omega
      have h1 := ih hlt
      unfold bitsBelow at h1; omega

private theorem push_spine_args_loop_spec :
    ∀ {iter : core.slice.iter.Iter nbe.V} {todo todo' : alloc.vec.Vec (nbe.V × Bool)},
      nbe.View.push_spine_args_loop iter todo = ok todo' →
      todo'.val = todo.val ++ (iter.slice.val.drop iter.i).map (·, false) := by
  partial_induct nbe.View.push_spine_args_loop
  intro loop ih iter todo todo' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : iter.i < iter.slice.val.length
  · have hltl : iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
    have hp := vec_push_eq hpush
    have h1 := ih h; dsimp only at h1
    rw [h1, hp, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons hlt, List.map_cons]
    rfl
  · have hnot : ¬ (iter.i < iter.slice.len) := by simpa [Slice.len] using hlt
    simp only [hnot, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)]
    simp

private theorem push_closed_frame_loop_spec :
    ∀ {iter : core.slice.iter.Iter nbe.V} {todo todo' : alloc.vec.Vec (nbe.V × Bool)},
      nbe.View.push_closed_frame_loop iter todo = ok todo' →
      todo'.val = todo.val ++ (iter.slice.val.drop iter.i).map (·, false) := by
  partial_induct nbe.View.push_closed_frame_loop
  intro loop ih iter todo todo' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : iter.i < iter.slice.val.length
  · have hltl : iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
    have hp := vec_push_eq hpush
    have h1 := ih h; dsimp only at h1
    rw [h1, hp, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons hlt, List.map_cons]
    rfl
  · have hnot : ¬ (iter.i < iter.slice.len) := by simpa [Slice.len] using hlt
    simp only [hnot, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)]
    simp

private theorem push_env_values_loop0_loop0_spec :
    ∀ {iter : core.slice.iter.Iter nbe.V} {todo todo' : alloc.vec.Vec (nbe.V × Bool)},
      nbe.View.push_env_values_loop0_loop0 iter todo = ok todo' →
      todo'.val = todo.val ++ (iter.slice.val.drop iter.i).map (·, false) := by
  partial_induct nbe.View.push_env_values_loop0_loop0
  intro loop ih iter todo todo' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : iter.i < iter.slice.val.length
  · have hltl : iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
    have hp := vec_push_eq hpush
    have h1 := ih h; dsimp only at h1
    rw [h1, hp, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons hlt, List.map_cons]
    rfl
  · have hnot : ¬ (iter.i < iter.slice.len) := by simpa [Slice.len] using hlt
    simp only [hnot, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)]
    simp

private theorem push_closed_frame_spec {vw : nbe.View} {start : U32} {mask : U64}
    {todo todo' : alloc.vec.Vec (nbe.V × Bool)}
    (h : nbe.View.push_closed_frame vw start mask todo = ok todo') :
    ∃ added, todo'.val = todo.val ++ added ∧
      (∀ x d, (x, d) ∈ added → d = false) ∧
      (start.val < DENSE_FRAME_MASK.val → ∀ (j : Nat) (v : nbe.V), j < bitsBelow mask.val 64 →
        vw.s.frame_values.val[start.val + j]? = some v → (v, false) ∈ added) := by
  unfold nbe.View.push_closed_frame at h
  simp only [lift, bind_ok] at h
  obtain ⟨cnt, hcnt, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  have hcntVal := u64_count_ones_eq_bitsBelow_c1 hcnt
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hloop := push_closed_frame_loop_spec h
  refine ⟨(sl.val.drop 0).map (·, false), hloop, ?_, ?_⟩
  · intro x d hm
    simp only [List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨_, _, _, rfl⟩ := hm; rfl
  · intro hstart j v hj hget
    have hcntLe : cnt.val ≤ 64 := by
      rw [hcntVal]
      simpa only [bitsBelow, List.length_range] using
        List.length_filter_le (mask.val.testBit ·) (List.range 64)
    have hsum : start.val + cnt.val ≤ Usize.max := by
      have half : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
      rw [half] at hstart
      rcases System.Platform.numBits_eq with hbits | hbits <;>
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits, hbits] <;> omega
    have hfit : (UScalar.cast .Usize start).val + (UScalar.cast .Usize cnt).val ≤ Usize.max := by
      simpa only [cast_u32_usize_val] using hsum
    obtain ⟨_, _, hslVal⟩ := vec_index_range_spec hsl
    rw [usize_wrapping_add_val _ _ hfit, cast_u32_usize_val, cast_u32_usize_val] at hslVal
    have hjc : j < cnt.val := hcntVal ▸ hj
    have hmemSl : v ∈ sl.val := by
      rw [hslVal]
      have htake : ((vw.s.frame_values.val.drop start.val).take (start.val + cnt.val - start.val))[j]? = some v := by
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hget]
      exact List.mem_of_getElem? htake
    simpa using List.mem_map_of_mem (f := (·, false)) hmemSl

private theorem pow2_eq_of_testBit {m i : Nat} (hp : m.isPowerOfTwo)
    (hb : m.testBit i = true) : m = 2 ^ i := by
  obtain ⟨k, rfl⟩ := hp
  rw [Nat.testBit_two_pow] at hb
  have hik : k = i := by simpa using hb
  subst hik; rfl

private theorem ne_pow2_of_not_isPowerOfTwo {m i : Nat} (hp : ¬ m.isPowerOfTwo) :
    m ≠ 2 ^ i := fun heq => hp ⟨i, heq⟩

private theorem push_env_values_loop0_extends {self : nbe.View} {t : term.Terms}
    {s : nbe.Store} {e : env.Environment} {k : nbe.Known} :
    ∀ {e1 : nbe.EnvId} {todo todo' : alloc.vec.Vec (nbe.V × Bool)},
      nbe.View.push_env_values_loop0 self t s e k e1 todo = ok todo' →
      ∃ added, todo'.val = todo.val ++ added ∧ ∀ x d, (x, d) ∈ added → d = false := by
  partial_induct nbe.View.push_env_values_loop0
  intro loop ih e1 todo todo' h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨en, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b1, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨i2, _, h⟩ := bind_eq_ok h
        obtain ⟨s1, _, h⟩ := bind_eq_ok h
        obtain ⟨iter, _, h⟩ := bind_eq_ok h
        refine ⟨_, push_env_values_loop0_loop0_spec h, fun x d hm => ?_⟩
        simp only [List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨_, _, _, rfl⟩ := hm; rfl
      · obtain ⟨b2, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨a2, h2, hf2⟩ := ih h
          refine ⟨(node.value, false) :: a2, by rw [h2, vec_push_eq hpush, List.append_assoc]; rfl,
            fun x d hm => ?_⟩
          rcases List.mem_cons.mp hm with heq | hmem
          · cases heq; rfl
          · exact hf2 x d hmem
        · obtain ⟨i2, _, h⟩ := bind_eq_ok h
          obtain ⟨todo1, hcf, h⟩ := bind_eq_ok h
          obtain ⟨a1, h1, hf1, _⟩ := push_closed_frame_spec hcf
          obtain ⟨a2, h2, hf2⟩ := ih h
          refine ⟨a1 ++ a2, by rw [h2, h1, List.append_assoc], fun x d hm => ?_⟩
          rcases List.mem_append.mp hm with hmem | hmem
          · exact hf1 x d hmem
          · exact hf2 x d hmem
    · obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨a2, h2, hf2⟩ := ih h
      refine ⟨(node.value, false) :: a2, by rw [h2, vec_push_eq hpush, List.append_assoc]; rfl,
        fun x d hm => ?_⟩
      rcases List.mem_cons.mp hm with heq | hmem
      · cases heq; rfl
      · exact hf2 x d hmem
  · cases Result.ok_injective h
    exact ⟨[], by simp, fun _ _ hm => nomatch hm⟩

private theorem push_env_values_loop0_spec_aux {R₀ : Rd} {self : nbe.View}
    {t : term.Terms} {s : nbe.Store} {e : env.Environment} {k : nbe.Known}
    (henvs : s.envs = R₀.s.envs) (hfv : s.frame_values = R₀.s.frame_values)
    {rk : RKind} {h0 : rk.Handle} {c0 : rk.Code} (hrep : Reads R₀ rk h0 c0) :
    match rk, h0, c0 with
    | .env, e1, σ =>
      ∀ {todo todo' : alloc.vec.Vec (nbe.V × Bool)},
        nbe.View.push_env_values_loop0 self t s e k e1 todo = ok todo' →
        ∃ added, todo'.val = todo.val ++ added ∧
          (∀ x d, (x, d) ∈ added → d = false) ∧
          ∀ (i : Nat) (a : CVal), σ.cells[i]? = some (some a) →
            ∃ v, ReadsVal R₀ v a ∧ (v, false) ∈ added
    | _, _, _ => True := by
  induction hrep with
  | root he hf hl _ =>
    intro todo todo' h
    rw [nbe.View.push_env_values_loop0.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hget := vec_index_usize_eq_c1 hen
    rw [henvs, cast_u32_usize_val] at hget
    unfold Rd.envAt at he
    rw [hget] at he; cases he
    dsimp only [Rd.EnvCore.ofNode] at *
    simp only [hl, show ¬ (0#u32 > 0#u32) by decide, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨[], by simp, fun _ _ hm => by simp at hm, fun _ _ hc => by dsimp only [CEnv.cells] at hc; simp at hc⟩
  | @cons env0 node f g a cells he hf hl hs ha hp _ ihp =>
    intro todo todo' h
    rw [nbe.View.push_env_values_loop0.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hget := vec_index_usize_eq_c1 hen
    rw [henvs, cast_u32_usize_val] at hget
    unfold Rd.envAt at he
    rw [hget] at he; cases he
    dsimp only [Rd.EnvCore.ofNode] at *
    have hpos : en.len > 0#u32 := by
      change (0 : Nat) < en.len.val; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    have hget2 := vec_index_usize_eq_c1 hnd
    rw [henvs, cast_u32_usize_val] at hget2
    rw [hget] at hget2; cases hget2
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbFalse : b = false := by
      rw [env_node_is_frame_spec hb, hf]; simp
    subst hbFalse
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨added, htodo', hfalse, hcov⟩ := ihp h
    refine ⟨(en.value, false) :: added, by rw [htodo', vec_push_eq hpush, List.append_assoc]; rfl, ?_, ?_⟩
    · intro x d hm
      rcases List.mem_cons.mp hm with heq | hmem
      · cases heq; rfl
      · exact hfalse x d hmem
    · intro i x hx
      dsimp only [CEnv.cells] at hx
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        cases hx
        exact ⟨en.value, ha, by simp⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hx
        obtain ⟨v, hv, hmem⟩ := hcov i x hx
        exact ⟨v, hv, List.mem_cons_of_mem _ hmem⟩
  | @dense env0 node f vs vals he hne hdense hge _ hvlen hlen hvals hreads hfit =>
    intro todo todo' h
    rw [nbe.View.push_env_values_loop0.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hget := vec_index_usize_eq_c1 hen
    rw [henvs, cast_u32_usize_val] at hget
    unfold Rd.envAt at he
    rw [hget] at he; cases he
    dsimp only [Rd.EnvCore.ofNode] at *
    by_cases hpos : en.len > 0#u32
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
      have hget2 := vec_index_usize_eq_c1 hnd
      rw [henvs, cast_u32_usize_val] at hget2
      rw [hget] at hget2; cases hget2
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hbTrue : b = true := by
        rw [env_node_is_frame_spec hb]; exact decide_eq_true hne
      subst hbTrue
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      have hb1True : b1 = true := (env_node_is_dense_spec hb1).trans hdense
      subst hb1True
      simp only [↓reduceIte] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi2Eq : i2 = frameWord en.link &&& ~~~DENSE_FRAME_MASK :=
        env_node_frame_start_spec hi2 hdense
      have hi2Val : i2.val = (frameWord en.link).val - DENSE_FRAME_MASK.val := by
        rw [hi2Eq]; exact dense_word_clear_mask hge
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
      cases Result.ok_injective hiter
      have hloop := push_env_values_loop0_loop0_spec h
      have hsum : (UScalar.cast .Usize i2).val + (UScalar.cast .Usize en.len).val ≤ Usize.max := by
        rw [cast_u32_usize_val, cast_u32_usize_val, hi2Val]
        have half : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
        rw [half] at hfit ⊢
        rcases System.Platform.numBits_eq with hbits | hbits <;>
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits, hbits] <;> omega
      obtain ⟨_, _, hs1Val⟩ := vec_index_range_spec hs1
      rw [usize_wrapping_add_val _ _ hsum, cast_u32_usize_val, cast_u32_usize_val, hi2Val] at hs1Val
      refine ⟨(s1.val.drop 0).map (·, false), hloop, ?_, ?_⟩
      · intro x d hm
        simp only [List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨_, _, _, rfl⟩ := hm; rfl
      · intro i a ha
        dsimp only [CEnv.cells] at ha
        rw [List.getElem?_map] at ha
        cases hvi : vals[i]? with
        | none => rw [hvi] at ha; cases ha
        | some a0 =>
          rw [hvi] at ha; cases ha
          have hi : i < vals.length := (List.getElem?_eq_some_iff.mp hvi).1
          have hvs : i < vs.length := by omega
          have haEq : vals[i]'hi = a := by rw [List.getElem?_eq_getElem hi] at hvi; exact Option.some.inj hvi
          have hfvI := hvals i hvs
          unfold denseFrameValue at hfvI
          have hmemS1 : vs[i]'hvs ∈ s1.val := by
            rw [hs1Val]
            have htake : ((s.frame_values.val.drop ((frameWord en.link).val - DENSE_FRAME_MASK.val)).take
                (((frameWord en.link).val - DENSE_FRAME_MASK.val) + en.len.val -
                  ((frameWord en.link).val - DENSE_FRAME_MASK.val)))[i]? = some (vs[i]'hvs) := by
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hfv, hfvI]
            exact List.mem_of_getElem? htake
          refine ⟨vs[i]'hvs, haEq ▸ hreads i hvs, ?_⟩
          simpa using List.mem_map_of_mem (f := (·, false)) hmemS1
    · simp only [hpos, ↓reduceIte] at h
      cases Result.ok_injective h
      have hlen0 : en.len.val = 0 := by
        have hnot : ¬ (0 < en.len.val) := hpos; omega
      have hvals0 : vals.length = 0 := by omega
      exact ⟨[], by simp, fun _ _ hm => by simp at hm, fun i a ha => by
        dsimp only [CEnv.cells] at ha
        rw [List.getElem?_eq_none (by simp [hvals0])] at ha; cases ha⟩
  | @frame env0 node fr f cells he hne hdense hfr _ _ hclen hnone hsome hfvReads _ _ =>
    intro todo todo' h
    rw [nbe.View.push_env_values_loop0.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hget := vec_index_usize_eq_c1 hen
    rw [henvs, cast_u32_usize_val] at hget
    unfold Rd.envAt at he
    rw [hget] at he; cases he
    dsimp only [Rd.EnvCore.ofNode] at *
    by_cases hpos : en.len > 0#u32
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
      have hget2 := vec_index_usize_eq_c1 hnd
      rw [henvs, cast_u32_usize_val] at hget2
      rw [hget] at hget2; cases hget2
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hbTrue : b = true := by
        rw [env_node_is_frame_spec hb]; exact decide_eq_true hne
      subst hbTrue
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      have hb1False : b1 = false := (env_node_is_dense_spec hb1).trans hdense
      subst hb1False
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      have hb2Eq : (b2 = true) = en.presence.val.isPowerOfTwo := by
        have hsp := core.num.U64.is_power_of_two.spec en.presence
        rw [hb2, WP.spec_ok] at hsp
        exact hsp
      have hfrStart : frameWord en.link = fr.start := congrArg FrameRegion.start hfr
      have hfrMask : en.presence = fr.mask := congrArg FrameRegion.mask hfr
      have hfrInline : en.value = fr.inlineVal := congrArg FrameRegion.inlineVal hfr
      cases b2 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, hf2⟩ := push_env_values_loop0_extends h
        refine ⟨(en.value, false) :: a2, by rw [ha2, vec_push_eq hpush, List.append_assoc]; rfl, ?_, ?_⟩
        · intro x d hm
          rcases List.mem_cons.mp hm with heq | hmem
          · cases heq; rfl
          · exact hf2 x d hmem
        · intro i a ha
          dsimp only [CEnv.cells] at ha
          have hi : i < cells.length := (List.getElem?_eq_some_iff.mp ha).1
          have hbit : fr.mask.val.testBit i = true := by
            cases htb : fr.mask.val.testBit i with
            | true => rfl
            | false =>
              have hn := (hnone i hi).mpr htb
              rw [ha] at hn; cases hn
          have hpow : fr.mask.val = 2 ^ i := pow2_eq_of_testBit (hfrMask ▸ (hb2Eq ▸ rfl)) hbit
          have hfvI : frameValue R₀.s fr i = some en.value := by
            unfold frameValue; simp [hpow, hfrInline]
          exact ⟨en.value, hfvReads i a ha en.value hfvI, by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        have hi2Eq : i2 = fr.start := (env_node_sparse_frame_start_spec hi2 hne hdense).trans hfrStart
        obtain ⟨todo1, hcf, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, hf1, hcov1⟩ := push_closed_frame_spec hcf
        obtain ⟨a2, ha2, hf2⟩ := push_env_values_loop0_extends h
        refine ⟨a1 ++ a2, by rw [ha2, ha1, List.append_assoc], ?_, ?_⟩
        · intro x d hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hf1 x d h1
          · exact hf2 x d h2
        · intro i a ha
          dsimp only [CEnv.cells] at ha
          have hi : i < cells.length := (List.getElem?_eq_some_iff.mp ha).1
          have hbit : fr.mask.val.testBit i = true := by
            cases htb : fr.mask.val.testBit i with
            | true => rfl
            | false =>
              have hn := (hnone i hi).mpr htb
              rw [ha] at hn; cases hn
          have hi64 : i < 64 := by
            by_contra hge
            have hlt : fr.mask.val < 2 ^ 64 := fr.mask.hBounds
            have hfalse : fr.mask.val.testBit i = false :=
              Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hfalse] at hbit; cases hbit
          have hbb : bitsBelow fr.mask.val i < bitsBelow fr.mask.val 64 :=
            bitsBelow_lt_of_testBit hi64 hbit
          have hnePow : fr.mask.val ≠ 2 ^ i := ne_pow2_of_not_isPowerOfTwo (hfrMask ▸ (hb2Eq ▸ Bool.false_ne_true))
          have hisSome := hsome i a ha
          cases hfvI : frameValue R₀.s fr i with
          | none => rw [hfvI] at hisSome; simp at hisSome
          | some v =>
            have hvRead := hfvReads i a ha v hfvI
            have hfvI' : R₀.s.frame_values.val[fr.start.val + bitsBelow fr.mask.val i]? = some v := by
              unfold frameValue at hfvI; simp only [hnePow, ↓reduceIte] at hfvI; exact hfvI
            have hgetS : s.frame_values.val[i2.val + bitsBelow en.presence.val i]? = some v := by
              rw [hfv, hi2Eq, hfrMask]; exact hfvI'
            have hmem1 := hcov1 (hi2Eq ▸ hfrStart ▸ sparse_word_lt_mask hne hdense)
              (bitsBelow en.presence.val i) v (hfrMask ▸ hbb) hgetS
            exact ⟨v, hvRead, List.mem_append_left _ hmem1⟩
    · simp only [hpos, ↓reduceIte] at h
      cases Result.ok_injective h
      have hlen0 : en.len.val = 0 := by
        have hnot : ¬ (0 < en.len.val) := hpos; omega
      exact ⟨[], by simp, fun _ _ hm => by simp at hm, fun i a ha => by
        dsimp only [CEnv.cells] at ha
        rw [List.getElem?_eq_none (by omega)] at ha; cases ha⟩
  | @chain env0 node fr f g cells tail width he hne hdense hfr h64 _ hp htailPos hclen hndLen hnone hsome hfvReads ihp _ =>
    intro todo todo' h
    rw [nbe.View.push_env_values_loop0.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hget := vec_index_usize_eq_c1 hen
    rw [henvs, cast_u32_usize_val] at hget
    unfold Rd.envAt at he
    rw [hget] at he; cases he
    dsimp only [Rd.EnvCore.ofNode] at *
    have hpos : en.len > 0#u32 := by change (0 : Nat) < en.len.val; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    have hget2 := vec_index_usize_eq_c1 hnd
    rw [henvs, cast_u32_usize_val] at hget2
    rw [hget] at hget2; cases hget2
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbTrue : b = true := by
      rw [env_node_is_frame_spec hb]; exact decide_eq_true hne
    subst hbTrue
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have hb1False : b1 = false := (env_node_is_dense_spec hb1).trans hdense
    subst hb1False
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    have hb2Eq : (b2 = true) = en.presence.val.isPowerOfTwo := by
      have hsp := core.num.U64.is_power_of_two.spec en.presence
      rw [hb2, WP.spec_ok] at hsp
      exact hsp
    have hfrStart : frameWord en.link = fr.start := congrArg FrameRegion.start hfr
    have hfrMask : en.presence = fr.mask := congrArg FrameRegion.mask hfr
    have hfrInline : en.value = fr.inlineVal := congrArg FrameRegion.inlineVal hfr
    cases b2 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨todo1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨a2, ha2, hf2, hcov2⟩ := ihp h
      refine ⟨(en.value, false) :: a2, by rw [ha2, vec_push_eq hpush, List.append_assoc]; rfl, ?_, ?_⟩
      · intro x d hm
        rcases List.mem_cons.mp hm with heq | hmem
        · cases heq; rfl
        · exact hf2 x d hmem
      · intro i a ha
        dsimp only [CEnv.cells] at ha
        by_cases hi : i < cells.length
        · rw [List.getElem?_append_left hi] at ha
          have hbit : fr.mask.val.testBit i = true := by
            cases htb : fr.mask.val.testBit i with
            | true => rfl
            | false =>
              have hn := (hnone i hi).mpr htb
              rw [ha] at hn; cases hn
          have hpow : fr.mask.val = 2 ^ i := pow2_eq_of_testBit (hfrMask ▸ (hb2Eq ▸ rfl)) hbit
          have hfvI : frameValue R₀.s fr i = some en.value := by
            unfold frameValue; simp [hpow, hfrInline]
          exact ⟨en.value, hfvReads i a ha en.value hfvI, by simp⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at ha
          obtain ⟨v, hv, hmem⟩ := hcov2 (i - cells.length) a ha
          exact ⟨v, hv, List.mem_cons_of_mem _ hmem⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi2Eq : i2 = fr.start := (env_node_sparse_frame_start_spec hi2 hne hdense).trans hfrStart
      obtain ⟨todo1, hcf, h⟩ := bind_eq_ok h
      obtain ⟨a1, ha1, hf1, hcov1⟩ := push_closed_frame_spec hcf
      obtain ⟨a2, ha2, hf2, hcov2⟩ := ihp h
      refine ⟨a1 ++ a2, by rw [ha2, ha1, List.append_assoc], ?_, ?_⟩
      · intro x d hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hf1 x d h1
        · exact hf2 x d h2
      · intro i a ha
        dsimp only [CEnv.cells] at ha
        by_cases hi : i < cells.length
        · rw [List.getElem?_append_left hi] at ha
          have hbit : fr.mask.val.testBit i = true := by
            cases htb : fr.mask.val.testBit i with
            | true => rfl
            | false =>
              have hn := (hnone i hi).mpr htb
              rw [ha] at hn; cases hn
          have hi64 : i < 64 := by
            by_contra hge
            have hlt : fr.mask.val < 2 ^ 64 := fr.mask.hBounds
            have hfalse : fr.mask.val.testBit i = false :=
              Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hfalse] at hbit; cases hbit
          have hbb : bitsBelow fr.mask.val i < bitsBelow fr.mask.val 64 :=
            bitsBelow_lt_of_testBit hi64 hbit
          have hnePow : fr.mask.val ≠ 2 ^ i := ne_pow2_of_not_isPowerOfTwo (hfrMask ▸ (hb2Eq ▸ Bool.false_ne_true))
          have hisSome := hsome i a ha
          cases hfvI : frameValue R₀.s fr i with
          | none => rw [hfvI] at hisSome; simp at hisSome
          | some v =>
            have hvRead := hfvReads i a ha v hfvI
            have hfvI' : R₀.s.frame_values.val[fr.start.val + bitsBelow fr.mask.val i]? = some v := by
              unfold frameValue at hfvI; simp only [hnePow, ↓reduceIte] at hfvI; exact hfvI
            have hgetS : s.frame_values.val[i2.val + bitsBelow en.presence.val i]? = some v := by
              rw [hfv, hi2Eq, hfrMask]; exact hfvI'
            have hmem1 := hcov1 (hi2Eq ▸ hfrStart ▸ sparse_word_lt_mask hne hdense)
              (bitsBelow en.presence.val i) v (hfrMask ▸ hbb) hgetS
            exact ⟨v, hvRead, List.mem_append_left _ hmem1⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at ha
          obtain ⟨v, hv, hmem⟩ := hcov2 (i - cells.length) a ha
          exact ⟨v, hv, List.mem_append_right _ hmem⟩
  | _ => trivial

private theorem push_env_values_loop0_spec {R₀ : Rd} {vw : nbe.View} {e1 : nbe.EnvId} {σ : CEnv}
    {todo todo' : alloc.vec.Vec (nbe.V × Bool)}
    (henvs : vw.s.envs = R₀.s.envs) (hfv : vw.s.frame_values = R₀.s.frame_values)
    (hrep : EnvRep R₀ e1 σ)
    (h : nbe.View.push_env_values vw e1 todo = ok todo') :
    ∃ added, todo'.val = todo.val ++ added ∧
      (∀ x d, (x, d) ∈ added → d = false) ∧
      ∀ (i : Nat) (a : CVal), σ.cells[i]? = some (some a) →
        ∃ v, ReadsVal R₀ v a ∧ (v, false) ∈ added := by
  unfold nbe.View.push_env_values at h
  exact push_env_values_loop0_spec_aux henvs hfv hrep h

private theorem push_spine_args_spec {R₀ : Rd} {vw : nbe.View} {sp : U32}
    {todo todo' : alloc.vec.Vec (nbe.V × Bool)}
    (hsp : vw.s.spines = R₀.s.spines) (hsa : vw.s.spine_args = R₀.s.spine_args)
    (h : nbe.View.push_spine_args vw sp todo = ok todo') :
    ∃ added, todo'.val = todo.val ++ added ∧
      (∀ x d, (x, d) ∈ added → d = false) ∧
      ∀ args, Reads R₀ .spine sp args →
        ∀ a ∈ args, ∃ v, ReadsVal R₀ v a ∧ (v, false) ∈ added := by
  unfold nbe.View.push_spine_args at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hloop := push_spine_args_loop_spec h
  unfold nbe.View.args at hsl
  simp only [lift, bind_ok] at hsl
  obtain ⟨node, hnode, hsl⟩ := bind_eq_ok hsl
  have hgetN := vec_index_usize_eq_c1 hnode
  rw [hsp, cast_u32_usize_val] at hgetN
  obtain ⟨iEnd, hiEnd, hsl⟩ := bind_eq_ok hsl
  have hiEndVal := spine_end_val hiEnd
  obtain ⟨_, _, hslVal⟩ := vec_index_range_spec hsl
  rw [cast_u32_usize_val, hiEndVal, hsa] at hslVal
  refine ⟨(sl.val.drop 0).map (·, false), hloop, ?_, ?_⟩
  · intro x d hm
    simp only [List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨_, _, _, rfl⟩ := hm; rfl
  · intro args hargs a ha
    cases hargs with
    | @spine _ nd vs _ hnd hvlen hlen hvsAt hreads =>
      rw [hgetN] at hnd; cases hnd
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have hidxVs : idx < vs.length := by omega
      have hgetA := hvsAt idx hidxVs
      have hmemSl : vs[idx]'hidxVs ∈ sl.val := by
        rw [hslVal]
        have htake : ((R₀.s.spine_args.val.drop node.start.val).take
            (node.start.val + node.len.val - node.start.val))[idx]? = some (vs[idx]'hidxVs) := by
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hgetA]
        exact List.mem_of_getElem? htake
      refine ⟨vs[idx]'hidxVs, hreads idx hidxVs, ?_⟩
      simpa using List.mem_map_of_mem (f := (·, false)) hmemSl

private def ClosedListOK (R₀ : Rd) (cl : List (Option Bool)) : Prop :=
  ∀ (v : nbe.V), cl[v.val]? = some (some true) → ∃ a, ReadsVal R₀ v a ∧ Closed a

private def ChildCovered (cl : List (Option Bool)) (rest : List (nbe.V × Bool)) (c : nbe.V) : Prop :=
  cl[c.val]? = some (some true) ∨ ∃ b, (c, b) ∈ rest

private def EnvCovered (R₀ : Rd) (cl : List (Option Bool)) (rest : List (nbe.V × Bool)) (e : nbe.EnvId) : Prop :=
  ∀ σ, EnvRep R₀ e σ →
    ∀ (i : Nat) (a : CVal), σ.cells[i]? = some (some a) →
      ∃ c, ReadsVal R₀ c a ∧ ChildCovered cl rest c

@[reducible]
private def PendingBody (R₀ : Rd) (cl : List (Option Bool)) (rest : List (nbe.V × Bool))
    (val : nbe.Val) : Prop :=
  match val with
  | .Neutral h sp =>
      (match h with
       | .Var _ _ => False
       | .Let val0 ty0 => ChildCovered cl rest val0 ∧ ChildCovered cl rest ty0
       | .Proj _ _ s4 => ChildCovered cl rest s4
       | .Stuck s4 => ChildCovered cl rest s4
       | _ => True) ∧
      (∀ args, Reads R₀ .spine sp args →
        ∀ a ∈ args, ∃ c, ReadsVal R₀ c a ∧ ChildCovered cl rest c)
  | .Lam _ env1 _ => EnvCovered R₀ cl rest env1
  | .Pi _ env1 _ => EnvCovered R₀ cl rest env1
  | .LamType dom env1 _ =>
      ChildCovered cl rest dom ∧ EnvCovered R₀ cl rest env1
  | _ => True

private def PendingOK (R₀ : Rd) (cl : List (Option Bool)) (todo : List (nbe.V × Bool)) : Prop :=
  ∀ (j : Nat) (v : nbe.V),
    todo[j]? = some (v, true) →
    ∃ val, R₀.slotVal v = some val ∧ PendingBody R₀ cl (todo.drop (j + 1)) val

private theorem childCovered_mono {cl cl' : List (Option Bool)} {r1 r2 : List (nbe.V × Bool)} {c : nbe.V}
    (hcl : ∀ (u : nbe.V), cl[u.val]? = some (some true) → cl'[u.val]? = some (some true))
    (hr : ∀ x b, (x, b) ∈ r1 → ChildCovered cl' r2 x)
    (h : ChildCovered cl r1 c) : ChildCovered cl' r2 c := by
  rcases h with h1 | ⟨b, h2⟩
  · exact .inl (hcl c h1)
  · exact hr c b h2

private theorem pendingOK_step {R₀ : Rd} {cl cl' : List (Option Bool)}
    {todo1 extra : List (nbe.V × Bool)} {v5 : nbe.V} {done1 : Bool}
    (hpend : PendingOK R₀ cl (todo1 ++ [(v5, done1)]))
    (hcl : ∀ (u : nbe.V), cl[u.val]? = some (some true) → cl'[u.val]? = some (some true))
    (hv5 : ChildCovered cl' extra v5) :
    ∀ j v, j < todo1.length → (todo1 ++ extra)[j]? = some (v, true) →
      ∃ val, R₀.slotVal v = some val ∧ PendingBody R₀ cl' ((todo1 ++ extra).drop (j + 1)) val := by
  intro j v hj hget
  rw [List.getElem?_append_left hj] at hget
  have hgetOld : (todo1 ++ [(v5, done1)])[j]? = some (v, true) := by
    rw [List.getElem?_append_left hj]; exact hget
  obtain ⟨val, hsv, hbody⟩ := hpend j v hgetOld
  have hdropOld : (todo1 ++ [(v5, done1)]).drop (j + 1) = todo1.drop (j + 1) ++ [(v5, done1)] := by
    rw [List.drop_append_of_le_length (by omega)]
  have hdropNew : (todo1 ++ extra).drop (j + 1) = todo1.drop (j + 1) ++ extra := by
    rw [List.drop_append_of_le_length (by omega)]
  have hlift : ∀ x b, (x, b) ∈ (todo1 ++ [(v5, done1)]).drop (j + 1) →
      ChildCovered cl' ((todo1 ++ extra).drop (j + 1)) x := by
    intro x b hmem
    rw [hdropOld, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact .inr ⟨b, by rw [hdropNew]; exact List.mem_append_left _ h1⟩
    · cases h2
      rcases hv5 with hc | ⟨b', hb'⟩
      · exact .inl hc
      · exact .inr ⟨b', by rw [hdropNew]; exact List.mem_append_right _ hb'⟩
  refine ⟨val, hsv, ?_⟩
  cases val with
  | Neutral h sp =>
    refine ⟨?_, fun args hargs a ha => ?_⟩
    · cases h with
      | Var _ _ => exact hbody.1
      | Let _ _ => exact ⟨childCovered_mono hcl hlift hbody.1.1, childCovered_mono hcl hlift hbody.1.2⟩
      | Proj _ _ s4 => exact childCovered_mono hcl hlift hbody.1
      | Stuck s4 => exact childCovered_mono hcl hlift hbody.1
      | _ => trivial
    · obtain ⟨c, hc, hcov⟩ := hbody.2 args hargs a ha
      exact ⟨c, hc, childCovered_mono hcl hlift hcov⟩
  | Lam _ env1 _ =>
    intro σ hσ i a ha
    obtain ⟨c, hc, hcov⟩ := hbody σ hσ i a ha
    exact ⟨c, hc, childCovered_mono hcl hlift hcov⟩
  | Pi _ env1 _ =>
    intro σ hσ i a ha
    obtain ⟨c, hc, hcov⟩ := hbody σ hσ i a ha
    exact ⟨c, hc, childCovered_mono hcl hlift hcov⟩
  | LamType dom env1 _ =>
    refine ⟨childCovered_mono hcl hlift hbody.1, fun σ hσ i a ha => ?_⟩
    obtain ⟨c, hc, hcov⟩ := hbody.2 σ hσ i a ha
    exact ⟨c, hc, childCovered_mono hcl hlift hcov⟩
  | _ => trivial

private theorem closed_of_pending_top {W G Δ} {en : nbe.Engine}
    (hinv : Inv W G Δ en) {cl : List (Option Bool)} {todo1 : List (nbe.V × Bool)} {v5 : nbe.V}
    (hcl : ClosedListOK (EngineRd en) cl)
    (hpend : PendingOK (EngineRd en) cl (todo1 ++ [(v5, true)])) :
    ∃ a, ReadsVal (EngineRd en) v5 a ∧ Closed a := by
  have htop : (todo1 ++ [(v5, true)])[todo1.length]? = some (v5, true) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨val, hsv, hbody⟩ := hpend todo1.length v5 htop
  have hdrop : (todo1 ++ [(v5, true)]).drop (todo1.length + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  have hcov_closed : ∀ {c a}, ReadsVal (EngineRd en) c a → ChildCovered cl [] c → Closed a := by
    intro c a hrc hc
    rcases hc with h1 | ⟨_, h2⟩
    · obtain ⟨a', ha', hcl'⟩ := hcl c h1
      rw [Reads.functional hrc ha']; exact hcl'
    · cases h2
  have hslot : ∃ sl, en.s.vals.val[v5.val]? = some sl ∧ sl.val = val := by
    unfold Rd.slotVal at hsv
    cases hg : en.s.vals.val[v5.val]? with
    | none => rw [hg] at hsv; simp at hsv
    | some sl => rw [hg] at hsv; exact ⟨sl, rfl, Option.some.inj (by simpa using hsv)⟩
  obtain ⟨sl, hsl, hvalEq⟩ := hslot
  obtain ⟨a, ha⟩ := hinv.valsRead v5 sl hsl
  refine ⟨a, ha, fun k => ?_⟩
  cases ha with
  | neutral hv hh hsp =>
    rw [hsv] at hv; cases hv
    rw [hdrop] at hbody
    refine .neutral ?_ ?_
    · cases hh with
      | rigid _ => exact False.elim hbody.1
      | @loc lid info τ hloc hty =>
        obtain ⟨_, ty0, hty0, hcl0, _⟩ := hinv.localHead lid info hloc
        rw [Reads.functional hty hty0]
        exact .loc (hcl0 k)
      | const _ => exact .const
      | letVal hv hty => exact .letVal (hcov_closed hv hbody.1.1 k) (hcov_closed hty hbody.1.2 k)
      | proj hr => exact .proj (hcov_closed hr hbody.1 k)
      | stuck hf _ => exact .stuck (hcov_closed hf hbody.1 k)
    · intro arg hmem
      obtain ⟨c, hrc, hcov⟩ := hbody.2 _ hsp arg hmem
      exact hcov_closed hrc hcov k
  | lam hv henv =>
    rw [hsv] at hv; cases hv
    rw [hdrop] at hbody
    cases ‹CEnv› with
    | mk f cells =>
      exact .lam (CEnv.Below.mk fun a ha => by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
        obtain ⟨c, hrc, hcov⟩ := hbody _ henv i a (List.getElem?_eq_getElem hi ▸ congrArg some hget)
        exact hcov_closed hrc hcov k)
  | pi hv henv =>
    rw [hsv] at hv; cases hv
    rw [hdrop] at hbody
    cases ‹CEnv› with
    | mk f cells =>
      exact .pi (CEnv.Below.mk fun a ha => by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
        obtain ⟨c, hrc, hcov⟩ := hbody _ henv i a (List.getElem?_eq_getElem hi ▸ congrArg some hget)
        exact hcov_closed hrc hcov k)
  | lamType hv hdom henv =>
    rw [hsv] at hv; cases hv
    rw [hdrop] at hbody
    cases ‹CEnv› with
    | mk f cells =>
      exact .lamType (hcov_closed hdom hbody.1 k) (CEnv.Below.mk fun a ha => by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
        obtain ⟨c, hrc, hcov⟩ := hbody.2 _ henv i a (List.getElem?_eq_getElem hi ▸ congrArg some hget)
        exact hcov_closed hrc hcov k)
  | sort _ _ => exact .sort
  | nat _ _ => exact .nat
  | str _ => exact .str
  | unused _ => exact .unused

private theorem closed_set_false {en₀ : nbe.Engine} : ∀ (clA : alloc.vec.Vec (Option Bool)) (idx : Usize) (x : Option Bool)
    (back : Option Bool → alloc.vec.Vec (Option Bool)),
    ClosedListOK (EngineRd en₀) clA.val →
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option Bool)) clA idx = ok (x, back) →
    ClosedListOK (EngineRd en₀) (back (some false)).val := by
  intro clA idx x back hok hm u hu
  obtain ⟨_, _, hback⟩ := vec_index_mut_usize_c1 hm
  rw [hback] at hu
  by_cases heq : u.val = idx.val
  · rw [heq, List.getElem?_set_self (by obtain ⟨hlt, _, _⟩ := vec_index_mut_usize_c1 hm; exact hlt)] at hu
    cases hu
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hu
    exact hok u hu

private theorem closed_set_true {en₀ : nbe.Engine} {cl0 : alloc.vec.Vec (Option Bool)}
    {v5 : nbe.V} (hclOK : ClosedListOK (EngineRd en₀) cl0.val) : ∀ (x : Option Bool) (back : Option Bool → alloc.vec.Vec (Option Bool)),
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option Bool))
      cl0 (UScalar.cast .Usize v5) = ok (x, back) →
    (∃ a0, ReadsVal (EngineRd en₀) v5 a0 ∧ Closed a0) →
    ClosedListOK (EngineRd en₀) (back (some true)).val ∧
    (back (some true)).val[v5.val]? = some (some true) ∧
    (∀ (u : nbe.V), cl0.val[u.val]? = some (some true) → (back (some true)).val[u.val]? = some (some true)) := by
  intro x back hm hclV5
  obtain ⟨hlt, _, hback⟩ := vec_index_mut_usize_c1 hm
  rw [cast_u32_usize_val] at hlt
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [hback, cast_u32_usize_val] at hu
    by_cases heq : u.val = v5.val
    · have huv : u = v5 := UScalar.eq_of_val_eq heq
      subst huv; exact hclV5
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hu
      exact hclOK u hu
  · rw [hback, cast_u32_usize_val, List.getElem?_set_self hlt]
  · intro u hu
    rw [hback, cast_u32_usize_val]
    by_cases heq : u.val = v5.val
    · rw [heq, List.getElem?_set_self hlt]
    · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hu

private theorem closed_env_read {R : Rd} {v5 : nbe.V} {v7 : nbe.Val} {env1 : nbe.EnvId}
    (hvr : ValsReadOK R) (hv7Slot : R.slotVal v5 = some v7)
    (hshape : (∃ d b, v7 = .Lam d env1 b) ∨ (∃ d b, v7 = .Pi d env1 b) ∨
      (∃ dom b, v7 = .LamType dom env1 b)) : ∃ σ, EnvRep R env1 σ := by
  obtain ⟨sl0, hsl0, _⟩ := Option.map_eq_some_iff.mp hv7Slot
  obtain ⟨aV5, haV5⟩ := hvr v5 sl0 hsl0
  rcases hshape with ⟨d, b, rfl⟩ | ⟨d, b, rfl⟩ | ⟨dom, b, rfl⟩
  · cases haV5 with
    | lam hv he => rw [hv7Slot] at hv; cases hv; exact ⟨_, he⟩
    | neutral hv _ _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
      rw [hv7Slot] at hv; cases hv
  · cases haV5 with
    | pi hv he => rw [hv7Slot] at hv; cases hv; exact ⟨_, he⟩
    | neutral hv _ _ | lam hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
      rw [hv7Slot] at hv; cases hv
  · cases haV5 with
    | lamType hv _ he => rw [hv7Slot] at hv; cases hv; exact ⟨_, he⟩
    | neutral hv _ _ | lam hv _ | pi hv _ | sort hv _ | nat hv _ | str hv | unused hv =>
      rw [hv7Slot] at hv; cases hv

private theorem closed_leaf_read {R : Rd} {u : nbe.V} {v : nbe.Val}
    (hvr : ValsReadOK R) (hv : R.slotVal u = some v)
    (hleaf : match v with
      | .Sort _ | .Nat _ | .Str _ | .Unused => True
      | _ => False) :
    ∃ a, ReadsVal R u a ∧ Closed a := by
  obtain ⟨sl, hsl, _⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨a, ha⟩ := hvr u sl hsl
  refine ⟨a, ha, fun _ => ?_⟩
  cases ha with
  | sort _ _ => exact .sort
  | nat _ _ => exact .nat
  | str _ => exact .str
  | unused _ => exact .unused
  | neutral h _ _ | lam h _ | pi h _ | lamType h _ _ =>
    rw [hv] at h
    cases h
    contradiction

private theorem pending_pop {R : Rd} {cl cl' : List (Option Bool)}
    {todo : List (nbe.V × Bool)} {v : nbe.V} {done : Bool}
    (hpend : PendingOK R cl (todo ++ [(v, done)]))
    (hmono : ∀ (u : nbe.V), cl[u.val]? = some (some true) → cl'[u.val]? = some (some true))
    (hv : cl'[v.val]? = some (some true)) : PendingOK R cl' todo := by
  intro j u hget
  have hj := (List.getElem?_eq_some_iff.mp hget).1
  simpa using pendingOK_step (extra := []) hpend hmono (.inl hv) j u hj (by simpa using hget)

private theorem pending_push {R : Rd} {cl : List (Option Bool)}
    {todo1 extra : List (nbe.V × Bool)} {v5 : nbe.V} {v7 : nbe.Val}
    (hpendOK : PendingOK R cl (todo1 ++ [(v5, false)]))
    (hv7Slot : R.slotVal v5 = some v7)
    (hextraFalse : ∀ x d, (x, d) ∈ extra → d = false)
    (htopBody : PendingBody R cl extra v7) :
    PendingOK R cl (todo1 ++ (v5, true) :: extra) := by
  intro j u hget
  by_cases hj : j < todo1.length
  · exact pendingOK_step (todo1 := todo1) (extra := (v5, true) :: extra)
      hpendOK (fun _ hx => hx) (.inr ⟨true, by simp⟩) j u hj hget
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hget
    by_cases hjeq : j = todo1.length
    · subst hjeq
      rw [Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      obtain ⟨rfl, _⟩ := hget
      have hdrop2 : List.drop (todo1.length + 1) (todo1 ++ (v5, true) :: extra) = extra := by
        rw [List.drop_append]; simp
      rw [hdrop2]
      exact ⟨v7, hv7Slot, htopBody⟩
    · have hgt : ∃ k, j - todo1.length = k + 1 := ⟨j - todo1.length - 1, by omega⟩
      obtain ⟨k, hk⟩ := hgt
      rw [hk, List.getElem?_cons_succ] at hget
      have hmem := List.mem_of_getElem? hget
      have hfalse := hextraFalse u true hmem
      cases hfalse

private theorem closed_loop_neutral_case {en₀ : nbe.Engine}
    {v6 : nbe.View} {cl0 : alloc.vec.Vec (Option Bool)}
    {todo1 : alloc.vec.Vec (nbe.V × Bool)} {v5 root : nbe.V} {hd : nbe.Head} {sp : U32}
    {s2 : Sum (alloc.vec.Vec (nbe.V × Bool) × nbe.EnvId)
      (Sum (alloc.vec.Vec (Option Bool) × alloc.vec.Vec (nbe.V × Bool))
        (Bool × nbe.Store))}
    (hv6S : v6.s = { en₀.s with closed := cl0 })
    (hclOK : ClosedListOK (EngineRd en₀) cl0.val)
    (hrun : (do
      let s3 ←
        match hd with
        | nbe.Head.Var _ _ => do
          let i7 ← lift (UScalar.cast .Usize v5)
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Option Bool))
              cl0 i7
          let v8 := index_mut_back (some false)
          let i8 ← lift (UScalar.cast .Usize root)
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Option Bool)) v8
              i8
          let v9 := index_mut_back1 (some false)
          ok (Sum.inr (Sum.inr (false, { en₀.s with closed := v9 })))
        | nbe.Head.Let val ty => do
          let todo2 ← todo1.push (v5, true)
          let todo3 ← todo2.push (val, false)
          let todo4 ← todo3.push (ty, false)
          let todo5 ← v6.push_spine_args sp todo4
          ok (Sum.inr (Sum.inl todo5))
        | nbe.Head.Proj _ _ s4 => ok (Sum.inl (todo1, s4))
        | nbe.Head.Stuck s4 => ok (Sum.inl (todo1, s4))
        | _ => do
          let todo2 ← todo1.push (v5, true)
          let todo3 ← v6.push_spine_args sp todo2
          ok (Sum.inr (Sum.inl todo3))
      let s4 ←
        match s3 with
        | Sum.inl p1 => do
          let (todo2, s5) := p1
          let todo3 ← todo2.push (v5, true)
          let todo4 ← todo3.push (s5, false)
          let todo5 ← v6.push_spine_args sp todo4
          ok (Sum.inl todo5)
        | Sum.inr s5 => ok s5
      match s4 with
      | Sum.inl todo2 => ok (Sum.inr (Sum.inl (cl0, todo2)))
      | Sum.inr p1 => ok (Sum.inr (Sum.inr p1))) = ok s2) :
    (∃ cl', s2 = Sum.inr (Sum.inr (false, { en₀.s with closed := cl' })) ∧
      ClosedListOK (EngineRd en₀) cl'.val) ∨
    (∃ todo5 extra, s2 = Sum.inr (Sum.inl (cl0, todo5)) ∧
      todo5.val = todo1.val ++ ((v5, true) :: extra) ∧
      (∀ x d, (x, d) ∈ extra → d = false) ∧
      PendingBody (EngineRd en₀) cl0.val extra (.Neutral hd sp)) := by
  obtain ⟨s3', hs3', hrun⟩ := bind_eq_ok hrun
  obtain ⟨s4', hs4', hrun⟩ := bind_eq_ok hrun
  cases hd with
  | Var a b =>
    obtain ⟨⟨_, bA⟩, hmA, hs3'⟩ := bind_eq_ok hs3'
    obtain ⟨⟨_, bB⟩, hmB, hs3'⟩ := bind_eq_ok hs3'
    cases Result.ok_injective hs3'
    cases Result.ok_injective hs4'
    cases Result.ok_injective hrun
    have hclA := closed_set_false cl0 _ _ bA hclOK hmA
    have hclB := closed_set_false (bA (some false)) _ _ bB hclA hmB
    exact .inl ⟨bB (some false), rfl, hclB⟩
  | Let val ty =>
    obtain ⟨todo2, hpush2, hs3'⟩ := bind_eq_ok hs3'
    obtain ⟨todo3, hpush3, hs3'⟩ := bind_eq_ok hs3'
    obtain ⟨todo4, hpush4, hs3'⟩ := bind_eq_ok hs3'
    obtain ⟨todo5, hpushSp, hs3'⟩ := bind_eq_ok hs3'
    cases Result.ok_injective hs3'
    cases Result.ok_injective hs4'
    cases Result.ok_injective hrun
    obtain ⟨added, htodo5, hfalseA, hcovSp⟩ :=
      push_spine_args_spec (R₀ := EngineRd en₀) (by rw [hv6S]) (by rw [hv6S]) hpushSp
    refine .inr ⟨todo5, (val, false) :: (ty, false) :: added, rfl,
      by rw [htodo5, vec_push_eq hpush4, vec_push_eq hpush3, vec_push_eq hpush2,
        List.append_assoc, List.append_assoc, List.append_assoc]; rfl,
      fun x d hm => by
        rcases List.mem_cons.mp hm with heq | hm
        · cases heq; rfl
        · rcases List.mem_cons.mp hm with heq | hm
          · cases heq; rfl
          · exact hfalseA x d hm,
      ⟨.inr ⟨false, by simp⟩, .inr ⟨false, by simp⟩⟩, fun args hargs a ha => ?_⟩
    obtain ⟨c, hrc, hmem⟩ := hcovSp args hargs a ha
    exact ⟨c, hrc, .inr ⟨false, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩⟩
  | Proj _ _ s4 | Stuck s4 =>
    cases Result.ok_injective hs3'
    obtain ⟨todo3, hpush3, hs4'⟩ := bind_eq_ok hs4'
    obtain ⟨todo4, hpush4, hs4'⟩ := bind_eq_ok hs4'
    obtain ⟨todo5, hpushSp, hs4'⟩ := bind_eq_ok hs4'
    cases Result.ok_injective hs4'
    cases Result.ok_injective hrun
    obtain ⟨added, htodo5, hfalseA, hcovSp⟩ :=
      push_spine_args_spec (R₀ := EngineRd en₀) (by rw [hv6S]) (by rw [hv6S]) hpushSp
    refine .inr ⟨todo5, (s4, false) :: added, rfl,
      by rw [htodo5, vec_push_eq hpush4, vec_push_eq hpush3,
        List.append_assoc, List.append_assoc]; rfl,
      fun x d hm => by
        rcases List.mem_cons.mp hm with heq | hm
        · cases heq; rfl
        · exact hfalseA x d hm,
      .inr ⟨false, by simp⟩, fun args hargs a ha => ?_⟩
    obtain ⟨c, hrc, hmem⟩ := hcovSp args hargs a ha
    exact ⟨c, hrc, .inr ⟨false, List.mem_cons_of_mem _ hmem⟩⟩
  | Local _ | Const _ _ _ =>
    obtain ⟨todo2, hpush2, hs3'⟩ := bind_eq_ok hs3'
    obtain ⟨todo3, hpushSp, hs3'⟩ := bind_eq_ok hs3'
    cases Result.ok_injective hs3'
    cases Result.ok_injective hs4'
    cases Result.ok_injective hrun
    obtain ⟨added, htodo3, hfalseA, hcovSp⟩ :=
      push_spine_args_spec (R₀ := EngineRd en₀) (by rw [hv6S]) (by rw [hv6S]) hpushSp
    refine .inr ⟨todo3, added, rfl,
      by rw [htodo3, vec_push_eq hpush2, List.append_assoc]; rfl,
      hfalseA, trivial, fun args hargs a ha => ?_⟩
    obtain ⟨c, hrc, hmem⟩ := hcovSp args hargs a ha
    exact ⟨c, hrc, .inr ⟨false, hmem⟩⟩

private theorem closed_loop_loop_spec {W G Δ} {en₀ : nbe.Engine}
    (hinv : Inv W G Δ en₀) {self : nbe.Engine} :
    ∀ {todo : alloc.vec.Vec (nbe.V × Bool)} {t : term.Terms}
      {e : env.Environment} {c : synthetic.Context} {s : nbe.Store}
      {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec (U32 × Option U32)}
      {v2 : alloc.vec.Vec (U32 × U32)} {t1 t2 : table.Table nbe.V}
      {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known} {cf : limits.Config}
      {o : Option Bool} {b1 : Bool} {mode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget}
      {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
      {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {threshold : Usize} {region : Option nbe.region.RegionFrame}
      {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
      {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
      {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
      {o1 : Option U32} {b4 : Bool}
      {oFail : Option nbe.Failure} {root : nbe.V} {res : Bool} {s' : nbe.Store},
      nbe.Engine.closed_loop_loop self todo t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2
        a b3 i4 v4 threshold region fps keys closures o1 b4 oFail root = ok (res, s') →
      (∃ cl0, s = { en₀.s with closed := cl0 }) →
      ClosedListOK (EngineRd en₀) s.closed.val →
      PendingOK (EngineRd en₀) s.closed.val todo.val →
      (∃ cl', s' = { en₀.s with closed := cl' } ∧ ClosedListOK (EngineRd en₀) cl'.val ∧
        (res = true →
          (∀ (u : nbe.V), s.closed.val[u.val]? = some (some true) → cl'.val[u.val]? = some (some true)) ∧
          (∀ u d, (u, d) ∈ todo.val → cl'.val[u.val]? = some (some true)))) := by
  partial_induct nbe.Engine.closed_loop_loop
  intro loop ih todo t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o1 b4 oFail root res s'
    h hsEq hclOK hpendOK
  obtain ⟨cl0, rfl⟩ := hsEq
  dsimp only at h
  obtain ⟨⟨o2, todo1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨hpopNone, hpopSome⟩ := vec_pop_spec_c1 hpop
  cases o2 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hnil, _⟩ := hpopNone rfl
    exact ⟨cl0, rfl, hclOK, fun _ => ⟨fun _ h => h, fun _ _ hm => by rw [hnil] at hm; cases hm⟩⟩
  | some p =>
    obtain ⟨v5, done1⟩ := p
    have htodoEq : todo.val = todo1.val ++ [(v5, done1)] := hpopSome (v5, done1) rfl
    simp only [lift, bind_ok] at h
    obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
    have ho3Get := vec_index_usize_eq_c1 ho3
    rw [cast_u32_usize_val] at ho3Get
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases o3 with
    | none =>
      cases done1 with
      | true =>
        simp only [↓reduceIte] at hs1
        obtain ⟨⟨_, back⟩, hm, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        have hclV5 := closed_of_pending_top hinv hclOK (htodoEq ▸ hpendOK)
        obtain ⟨hcl1, hv5True, hmono⟩ := closed_set_true (cl0 := cl0) hclOK _ _ hm hclV5
        have hpend1 : PendingOK (EngineRd en₀) (back (some true)).val todo1.val :=
          pending_pop (htodoEq ▸ hpendOK) hmono hv5True
        obtain ⟨cl', hs', hcl', hres⟩ := ih h ⟨back (some true), rfl⟩ hcl1 hpend1
        refine ⟨cl', hs', hcl', fun htrue => ?_⟩
        obtain ⟨hkeep, hall⟩ := hres htrue
        refine ⟨fun u hu => hkeep u (hmono u hu), fun u d hmem => ?_⟩
        rw [htodoEq, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hall u d h1
        · cases h2; exact hkeep v5 hv5True
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨v6, hv6, hs1⟩ := bind_eq_ok hs1
        simp only [hv6, bind_ok] at hs1
        obtain ⟨v7, hv7, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
        have hv6Eq : v6.s = { en₀.s with closed := cl0 } := by
          unfold nbe.Engine.view at hv6; cases Result.ok_injective hv6; rfl
        have hv7Slot : (EngineRd en₀).slotVal v5 = some v7 := by
          unfold nbe.View.val at hv7
          simp only [lift, bind_ok] at hv7
          obtain ⟨sl, hsl, hv7⟩ := bind_eq_ok hv7
          cases Result.ok_injective hv7
          have hget := vec_index_usize_eq_c1 hsl
          rw [hv6Eq, cast_u32_usize_val] at hget
          simp [Rd.slotVal, hget]
        -- Helper for the leaf case (Sort/Nat/Str/Unused) which marks `v5` as `some true`:
        have hleaf : ∀ (cl1 : alloc.vec.Vec (Option Bool)),
            s2 = .inr (.inl (cl1, todo1)) →
            ClosedListOK (EngineRd en₀) cl1.val →
            cl1.val[v5.val]? = some (some true) →
            (∀ (u : nbe.V), cl0.val[u.val]? = some (some true) → cl1.val[u.val]? = some (some true)) →
            ∃ cl', s' = { en₀.s with closed := cl' } ∧ ClosedListOK (EngineRd en₀) cl'.val ∧
              (res = true →
                (∀ (u : nbe.V), cl0.val[u.val]? = some (some true) → cl'.val[u.val]? = some (some true)) ∧
                (∀ u d, (u, d) ∈ todo.val → cl'.val[u.val]? = some (some true))) := by
          intro cl1 hs2Eq hcl1 hv5T hmono
          subst hs2Eq
          cases Result.ok_injective hs3
          cases Result.ok_injective hs1
          have hpend1 : PendingOK (EngineRd en₀) cl1.val todo1.val :=
            pending_pop (htodoEq ▸ hpendOK) hmono hv5T
          obtain ⟨cl', hs', hcl', hres⟩ := ih h ⟨cl1, rfl⟩ hcl1 hpend1
          refine ⟨cl', hs', hcl', fun htrue => ?_⟩
          obtain ⟨hkeep, hall⟩ := hres htrue
          refine ⟨fun u hu => hkeep u (hmono u hu), fun u d hmem => ?_⟩
          rw [htodoEq, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact hall u d h1
          · cases h2; exact hkeep v5 hv5T
        -- Helper for the non-leaf push-and-continue case (Neutral non-Var / Lam / Pi / LamType):
        have hpushContinue : ∀ (todo2 : alloc.vec.Vec (nbe.V × Bool)) (extra : List (nbe.V × Bool)),
            s3 = .inl (cl0, todo2) →
            todo2.val = todo1.val ++ ((v5, true) :: extra) →
            (∀ x d, (x, d) ∈ extra → d = false) →
            PendingBody (EngineRd en₀) cl0.val extra v7 →
            ∃ cl', s' = { en₀.s with closed := cl' } ∧ ClosedListOK (EngineRd en₀) cl'.val ∧
              (res = true →
                (∀ (u : nbe.V), cl0.val[u.val]? = some (some true) → cl'.val[u.val]? = some (some true)) ∧
                (∀ u d, (u, d) ∈ todo.val → cl'.val[u.val]? = some (some true))) := by
          intro todo2 extra hs3Eq htodo2 hextraFalse htopBody
          subst hs3Eq
          cases Result.ok_injective hs1
          have hpend2 : PendingOK (EngineRd en₀) cl0.val todo2.val := by
            rw [htodo2]
            exact pending_push (htodoEq ▸ hpendOK) hv7Slot hextraFalse htopBody
          obtain ⟨cl', hs', hcl', hres⟩ := ih h ⟨cl0, rfl⟩ hclOK hpend2
          refine ⟨cl', hs', hcl', fun htrue => ?_⟩
          obtain ⟨hkeep, hall⟩ := hres htrue
          refine ⟨hkeep, fun u d hmem => ?_⟩
          rw [htodoEq, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact hall u d (by rw [htodo2]; exact List.mem_append_left _ h1)
          · cases h2
            exact hall v5 true (by rw [htodo2]; exact List.mem_append_right _ (by simp))
        -- Helper for closure branches (Lam / Pi / LamType) where `s2 = .inl (todo1, env1)`:
        have hclosureCase : ∀ (env1 : nbe.EnvId),
            s2 = .inl (todo1, env1) →
            (∃ sl, en₀.s.vals.val[v5.val]? = some sl ∧ sl.val = v7) →
            ((∃ d b, v7 = .Lam d env1 b) ∨ (∃ d b, v7 = .Pi d env1 b) ∨ (∃ dom b, v7 = .LamType dom env1 b)) →
            ∃ cl', s' = { en₀.s with closed := cl' } ∧ ClosedListOK (EngineRd en₀) cl'.val ∧
              (res = true →
                (∀ (u : nbe.V), cl0.val[u.val]? = some (some true) → cl'.val[u.val]? = some (some true)) ∧
                (∀ u d, (u, d) ∈ todo.val → cl'.val[u.val]? = some (some true))) := by
          intro env1 hs2Eq hslotV5 hshape
          subst hs2Eq
          obtain ⟨todo3, hpush3, hs3⟩ := bind_eq_ok hs3
          obtain ⟨todo4, hpushEnv, hs3⟩ := bind_eq_ok hs3
          obtain ⟨v8, hv8, hs3⟩ := bind_eq_ok hs3
          have hv8Eq : v8 = v7 := by
            unfold nbe.View.val at hv8
            simp only [lift, bind_ok] at hv8
            obtain ⟨sl8, hsl8, hv8⟩ := bind_eq_ok hv8
            cases Result.ok_injective hv8
            have hget8 := vec_index_usize_eq_c1 hsl8
            rw [hv6Eq, cast_u32_usize_val] at hget8
            obtain ⟨sl0, hsl0, hval0⟩ := hslotV5
            rw [hsl0] at hget8; cases hget8; exact hval0
          subst hv8Eq
          have hpush3Val : todo3.val = todo1.val ++ [(v5, true)] := vec_push_eq hpush3
          obtain ⟨σ0, hσ0⟩ := closed_env_read hinv.valsRead hv7Slot hshape
          have hv6Envs : v6.s.envs = (EngineRd en₀).s.envs := by rw [hv6Eq]
          have hv6Fv : v6.s.frame_values = (EngineRd en₀).s.frame_values := by rw [hv6Eq]
          obtain ⟨added, htodo4, hfalseA, hcovA⟩ :=
            push_env_values_loop0_spec hv6Envs hv6Fv hσ0 hpushEnv
          have henvCov : ∀ (extra : List (nbe.V × Bool)), (∀ x, x ∈ added → x ∈ extra) →
              EnvCovered (EngineRd en₀) cl0.val extra env1 := by
            intro extra hsub σ hσ i a ha
            have hσEq := Reads.functional hσ hσ0; subst hσEq
            obtain ⟨c, hrc, hmem⟩ := hcovA i a ha
            exact ⟨c, hrc, .inr ⟨false, hsub _ hmem⟩⟩
          rcases hshape with ⟨d, b, rfl⟩ | ⟨d, b, rfl⟩ | ⟨dom, b, rfl⟩
          · cases Result.ok_injective hs3
            exact hpushContinue todo4 added rfl
              (by rw [htodo4, hpush3Val, List.append_assoc]; rfl) hfalseA
              (henvCov added (fun _ hx => hx))
          · cases Result.ok_injective hs3
            exact hpushContinue todo4 added rfl
              (by rw [htodo4, hpush3Val, List.append_assoc]; rfl) hfalseA
              (henvCov added (fun _ hx => hx))
          · obtain ⟨todo5, hpush5, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            have htodo5Val : todo5.val = todo1.val ++ ((v5, true) :: (added ++ [(dom, false)])) := by
              rw [vec_push_eq hpush5, htodo4, hpush3Val, List.append_assoc, List.append_assoc]; rfl
            exact hpushContinue todo5 (added ++ [(dom, false)]) rfl htodo5Val
              (fun x d hm => by
                rcases List.mem_append.mp hm with h1 | h2
                · exact hfalseA x d h1
                · rw [List.mem_singleton] at h2; cases h2; rfl)
              ⟨.inr ⟨false, by simp⟩, henvCov (added ++ [(dom, false)]) (fun _ hx => List.mem_append_left _ hx)⟩
        have hslotV5 : ∃ sl, en₀.s.vals.val[v5.val]? = some sl ∧ sl.val = v7 :=
          Option.map_eq_some_iff.mp hv7Slot
        have hleafSolve : ∀ (hclV5 : ∃ a0, ReadsVal (EngineRd en₀) v5 a0 ∧ Closed a0)
            (hbody : (do
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option Bool)) cl0
                  (UScalar.cast .Usize v5)
              ok (Sum.inr (Sum.inl (index_mut_back (some true), todo1)))) = ok s2),
            ∃ cl', s' = { en₀.s with closed := cl' } ∧ ClosedListOK (EngineRd en₀) cl'.val ∧
              (res = true →
                (∀ (u : nbe.V), cl0.val[u.val]? = some (some true) → cl'.val[u.val]? = some (some true)) ∧
                (∀ u d, (u, d) ∈ todo.val → cl'.val[u.val]? = some (some true))) := by
          intro hclV5 hbody
          obtain ⟨⟨_, back⟩, hm, hbody⟩ := bind_eq_ok hbody
          cases Result.ok_injective hbody
          obtain ⟨hcl1, hv5T, hmono⟩ := closed_set_true (cl0 := cl0) hclOK _ _ hm hclV5
          exact hleaf (back (some true)) rfl hcl1 hv5T hmono
        cases v7 with
        | Neutral hd sp =>
          rcases closed_loop_neutral_case hv6Eq hclOK hs2 with ⟨cl', hs2Eq, hcl'⟩ | ⟨todo5, extra, hs2Eq, htodo5Val, hfalseA, hbody⟩
          · subst hs2Eq
            cases Result.ok_injective hs3
            cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨cl', rfl, hcl', fun hc => nomatch hc⟩
          · subst hs2Eq
            exact hpushContinue todo5 extra (Result.ok_injective hs3).symm htodo5Val hfalseA hbody
        | Lam d env1 b =>
          cases Result.ok_injective hs2
          exact hclosureCase env1 rfl hslotV5 (.inl ⟨d, b, rfl⟩)
        | Pi d env1 b =>
          cases Result.ok_injective hs2
          exact hclosureCase env1 rfl hslotV5 (.inr (.inl ⟨d, b, rfl⟩))
        | LamType dom env1 b =>
          cases Result.ok_injective hs2
          exact hclosureCase env1 rfl hslotV5 (.inr (.inr ⟨dom, b, rfl⟩))
        | «Sort» _ | Nat _ | Str _ | Unused =>
          exact hleafSolve (closed_leaf_read hinv.valsRead hv7Slot trivial) (by dsimp only at hs2; exact hs2)
    | some clVal =>
      cases clVal with
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        have hpend1 : PendingOK (EngineRd en₀) cl0.val todo1.val :=
          pending_pop (htodoEq ▸ hpendOK) (fun _ hx => hx) ho3Get
        obtain ⟨cl', hs', hcl', hres⟩ := ih h ⟨cl0, rfl⟩ hclOK hpend1
        refine ⟨cl', hs', hcl', fun htrue => ?_⟩
        obtain ⟨hkeep, hall⟩ := hres htrue
        refine ⟨hkeep, fun u d hmem => ?_⟩
        rw [htodoEq, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hall u d h1
        · cases h2; exact hkeep v5 ho3Get
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨⟨_, back⟩, hm, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨back (some false), rfl, closed_set_false cl0 _ _ back hclOK hm, fun hc => nomatch hc⟩

private theorem list_resize_none_some_true {l : List (Option Bool)} {n i : Nat}
    (h : (l.resize n none)[i]? = some (some true)) : l[i]? = some (some true) := by
  simp only [List.resize, Nat.zero_le, ↓reduceIte] at h
  by_cases hi : i < (l.take n).length
  · rw [List.getElem?_append_left hi, List.getElem?_take_of_lt (by simp at hi; omega)] at h
    exact h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_replicate] at h
    split at h <;> cases h

theorem Inv.of_closed {W G Δ} {en en' : nbe.Engine} {root : nbe.V} {b : Bool}
    (hinv : Inv W G Δ en) (h : nbe.Engine.closed en root = ok (b, en')) :
    EnginePost W G Δ en en' G ∧
      (∃ cl', en' = { en with s := { en.s with closed := cl' } }) ∧
      (b = true → ∃ a, ReadsVal (EngineRd en) root a ∧ Closed a) := by
  unfold nbe.Engine.closed at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hresizeOK : ∀ v0, alloc.vec.Vec.resize
      (core.option.Option.Insts.CoreCloneClone core.clone.CloneBool)
      en.s.closed en.s.vals.len none = ok v0 →
      ClosedListOK (EngineRd en) v0.val := by
    intro v0 hres
    have hsp := alloc.vec.Vec.resize_spec
      (core.option.Option.Insts.CoreCloneClone core.clone.CloneBool)
      en.s.closed en.s.vals.len none
      (by simp [core.option.Option.Insts.CoreCloneClone.clone])
    rw [hres, WP.spec_ok] at hsp
    intro u hu
    rw [hsp] at hu
    exact hinv.extra.closed u (list_resize_none_some_true hu)
  have hloop : ∀ v0, ClosedListOK (EngineRd en) v0.val →
      nbe.Engine.closed_loop { en with s := { en.s with closed := v0 } } root = ok (b, en') →
      EnginePost W G Δ en en' G ∧
        (∃ cl', en' = { en with s := { en.s with closed := cl' } }) ∧
        (b = true → ∃ a, ReadsVal (EngineRd en) root a ∧ Closed a) := by
    intro v0 hcl0 hl
    unfold nbe.Engine.closed_loop at hl
    simp only [lift, bind_ok] at hl
    obtain ⟨⟨b0, s'⟩, hll, hl⟩ := bind_eq_ok hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    have hpend0 : PendingOK (EngineRd en) v0.val
        (alloc.slice.Slice.into_vec (Std.Array.to_slice
          (Array.make 1#usize [ (root, false) ] : Array (nbe.V × Bool) 1#usize))).val := by
      intro j u hget
      have hlist : (alloc.slice.Slice.into_vec (Std.Array.to_slice
          (Array.make 1#usize [ (root, false) ] : Array (nbe.V × Bool) 1#usize))).val = [(root, false)] := rfl
      rw [hlist] at hget
      cases j with
      | zero => simp at hget
      | succ j => simp at hget
    obtain ⟨cl', hs', hcl', hres⟩ := closed_loop_loop_spec hinv hll ⟨v0, rfl⟩ hcl0 hpend0
    have hEq : ({ en with s := s' } : nbe.Engine) = { en with s := { en.s with closed := cl' } } := by
      rw [hs']
    have hxCl : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with closed := cl' } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨hEq ▸ Inv.setClosed hinv (fun u hu => by
      obtain ⟨a, ha, hcl⟩ := hcl' u hu
      exact ⟨a, ha.mono hxCl, hcl⟩),
      ⟨cl', hEq⟩, fun htrue => ?_⟩
    have hmemRoot : (root, false) ∈ (alloc.slice.Slice.into_vec (Std.Array.to_slice
        (Array.make 1#usize [ (root, false) ] : Array (nbe.V × Bool) 1#usize))).val := by
      change (root, false) ∈ [(root, false)]; simp
    exact hcl' root ((hres htrue).2 root false hmemRoot)
  cases o with
  | none =>
    obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
    exact hloop v0 (hresizeOK v0 hv0) h
  | some o1 =>
    cases o1 with
    | none =>
      obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
      exact hloop v0 (hresizeOK v0 hv0) h
    | some cl =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨EnginePost.refl hinv, ⟨en.s.closed, rfl⟩, fun htrue => ?_⟩
      subst htrue
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at ho
      dsimp only at ho
      have hget : en.s.closed.val[root.val]? = some (some true) := by
        simpa [alloc.vec.Vec.deref, cast_u32_usize_val] using Result.ok_injective ho
      exact hinv.extra.closed root hget

theorem Inv.of_charge_probe {W G Δ} {en en' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.charge_probe en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, self1⟩, hhb, h⟩ := bind_eq_ok h
  have h1 : EnginePost W G Δ en self1 G := hinv.of_heartbeat hhb
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | Ok u =>
    change (match self1.probe with | none => _ | some left => _) = ok (r, en') at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact h1
    · split at h
      · obtain ⟨d, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨f, self2⟩, hf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have h1' : EnginePost W G Δ en { self1 with aborted := true } G :=
          h1.trans (h1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h1.inv.trialEvals)
        exact h1'.trans (EnginePost.of_fail h1'.inv hf)
      · obtain ⟨i, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact h1.trans (h1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h1.inv.trialEvals)

theorem Inv.of_string_expansion_supported {W G Δ} {en en' : nbe.Engine} {b : Bool}
    (hinv : Inv W G Δ en) (h : nbe.Engine.impl.string_expansion_supported en = ok (b, en')) :
    EnginePost W G Δ en en' G ∧
      (b = true →
        (∀ e s, W.node e = some (.Str s) → W.StringTypeSchema e) ∧
        (∀ ol, W.known.string_of_list = some ol → W.StringWrapper ol)) := by
  unfold nbe.Engine.impl.string_expansion_supported at h
  cases hcur : en.string_expansion_supported with
  | some sup =>
    rw [hcur] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun hb => hinv.extra.strSupported (hb ▸ hcur) W (.refl W)⟩
  | none =>
    rw [hcur] at h
    obtain ⟨sup, hsup, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hImp : sup = true →
        (∀ e s, W.node e = some (.Str s) → W.StringTypeSchema e) ∧
        (∀ ol, W.known.string_of_list = some ol → W.StringWrapper ol) := fun hb =>
      hinv.world.stringSchemaSupported (hb ▸ hsup) W (.refl W)
    refine ⟨⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth (.refl _)⟩, hImp⟩
    exact
      { intern := hinv.intern
        binders := hinv.binders
        reverseKeys := hinv.reverseKeys
        world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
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
        localEval := hinv.localEval
        trialEvals := hinv.trialEvals
        spinesPos := hinv.spinesPos
        extra := { hinv.extra with strSupported := fun hs => hinv.world.stringSchemaSupported (Option.some.inj hs ▸ hsup) } }

/-- A successful string type lookup supplies the schema for every string cell in the world.
The support test uses `Inv.extra.strSupported` on a cached true result and
`WorldMatches.stringSchemaSupported` when it computes the result. A new engine starts with an empty flag. -/
theorem string_type_step {W G Δ} {en en' : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.string_type en = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t => ∃ n τ, W.Known W.known.string n ∧ W.Named n [] τ ∧
          ReadsVal (EngineRd en') t τ ∧ Closed τ ∧ G'.handles.val t = .independent ∧
          ∀ e text, W.node e = some (.Str text) → W.StringTypeSchema e := by
  unfold nbe.Engine.string_type at h
  obtain ⟨⟨supported, tested⟩, htest, h⟩ := bind_eq_ok h
  obtain ⟨frame, schema⟩ := Inv.of_string_expansion_supported hinv htest
  cases supported with
  | false =>
    obtain ⟨⟨f, self2⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, frame.trans (EnginePost.of_fail_str frame.inv hf), (by receipt)⟩
  | true =>
    obtain ⟨⟨nameResult, self2⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨hpKnown, hKnownOk⟩ := frame.inv.of_known hr
    cases nameResult with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, frame.trans hpKnown, (by receipt)⟩
    | Ok n =>
      have hself2Eq : self2 = tested := hKnownOk n rfl
      subst self2
      simp only [lift, bind_ok] at h
      obtain ⟨⟨v, built⟩, hnamed, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have known : W.Known W.known.string n :=
        frame.inv.world.known ▸ frame.inv.world.knownDecl tested.known.string _ n tested (by simp) hr
      obtain ⟨G', cls, post, fits, read, origin⟩ := Inv.of_named_empty frame.inv
        (by simp [Array.to_slice, Std.Array.empty]) hnamed
      exact ⟨G', frame.trans post, n, _, known, ⟨cls, fits, rfl⟩, read,
        fun _ => .neutral .const (by simp), origin, (schema rfl).1⟩


theorem Inv.of_string_parts {W G Δ} {en en' : nbe.Engine}
    {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.string_parts en = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (∀ x, r = .Ok x → en' = en) ∧
      match r with
      | .Err f => FailureIn W G Δ en' f
      | .Ok (ch, ni, co, cn, ol) =>
        W.Known W.known.char_ ch ∧ W.Known W.known.list_nil ni ∧
        W.Known W.known.list_cons co ∧ W.Known W.known.char_of_nat cn ∧
        W.Known W.known.string_of_list ol := by
  unfold nbe.Engine.string_parts at h
  obtain ⟨⟨r0, self1⟩, hr0, h⟩ := bind_eq_ok h
  obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hp0, (fun _ hc => by cases hc), (by receipt)⟩
  | Ok ch =>
    have hself1 : self1 = en := hok0 ch rfl
    subst self1
    obtain ⟨⟨r1, self2⟩, hr1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, hok1⟩ := hinv.of_known hr1
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hp1, (fun _ hc => by cases hc), (by receipt)⟩
    | Ok ni =>
      have hself2 : self2 = en := hok1 ni rfl
      subst self2
      obtain ⟨⟨r2, self3⟩, hr2, h⟩ := bind_eq_ok h
      obtain ⟨hp2, hok2⟩ := hinv.of_known hr2
      cases r2 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hp2, (fun _ hc => by cases hc), (by receipt)⟩
      | Ok co =>
        have hself3 : self3 = en := hok2 co rfl
        subst self3
        obtain ⟨⟨r3, self4⟩, hr3, h⟩ := bind_eq_ok h
        obtain ⟨hp3, hok3⟩ := hinv.of_known hr3
        cases r3 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hp3, (fun _ hc => by cases hc), (by receipt)⟩
        | Ok cn =>
          have hself4 : self4 = en := hok3 cn rfl
          subst self4
          obtain ⟨⟨r4, self5⟩, hr4, h⟩ := bind_eq_ok h
          obtain ⟨hp4, hok4⟩ := hinv.of_known hr4
          cases r4 with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨hp4, (fun _ hc => by cases hc), (by receipt)⟩
          | Ok ol =>
            have hself5 : self5 = en := hok4 ol rfl
            subst self5
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hkn := hinv.world.known
            exact ⟨EnginePost.refl hinv, (fun _ _ => rfl),
              hkn ▸ hinv.world.knownDecl en.known.char_ _ ch en (by simp) hr0,
              hkn ▸ hinv.world.knownDecl en.known.list_nil _ ni en (by simp) hr1,
              hkn ▸ hinv.world.knownDecl en.known.list_cons _ co en (by simp) hr2,
              hkn ▸ hinv.world.knownDecl en.known.char_of_nat _ cn en (by simp) hr3,
              hkn ▸ hinv.world.knownDecl en.known.string_of_list _ ol en (by simp) hr4⟩

theorem Inv.of_list {W G Δ} {en en' : nbe.Engine} {levels : Slice U32} {l : nbe.List} {us : List Lvl}
    (hinv : Inv W G Δ en)
    (hr : List.Forall₂ (EngineRd en).LvlReads levels.val us)
    (h : nbe.Engine.list en levels = ok (l, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlsReads l us := by
  obtain ⟨⟨sl, hsl, hslVal⟩, hx, hcl', hlt', _, _, _, _⟩ :=
    list_spec hinv.clearable hinv.cache.listTables h
  have heq := list_engine_eq h
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
      (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      hlt'
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx (.refl _ _)
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  refine ⟨⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq] at hx ⊢; exact .growth hx⟩,
    ⟨sl, hsl, hslVal ▸ hr.imp fun _ _ h0 => hx.lvl h0⟩⟩
  exact
    { intern := hinv.intern.same hx (.refl _ _) (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      levels := by rw [heq]; exact hinv.levels
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
      valsClass := by rw [heq]; exact hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
      localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
      frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _)
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_named {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32} {v : nbe.V}
    {us : List Lvl}
    (hinv : Inv W G Δ en) (hr : List.Forall₂ (EngineRd en).LvlReads s.val us)
    (h : nbe.Engine.named en n s = ok (v, en')) :
    ∃ G' c, EnginePost W G Δ en en' G' ∧
      W.ClassFits n c ∧
      ReadsVal (EngineRd en') v (.neutral (.const n us c) []) ∧
      G'.handles.val v = .independent := by
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, e1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨hp1, hlvls⟩ := Inv.of_list hinv hr hl
  obtain ⟨G', c, hp2, hfits, hread, hGv⟩ := Inv.of_constant hp1.inv hlvls h
  exact ⟨G', c, hp1.trans hp2, hfits, hread, hGv⟩

theorem Inv.of_named_one_zero {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32} {v : nbe.V}
    (hinv : Inv W G Δ en) (hs : s.val = [0#u32])
    (h : nbe.Engine.named en n s = ok (v, en')) :
    ∃ G' c, EnginePost W G Δ en en' G' ∧
      W.ClassFits n c ∧
      ReadsVal (EngineRd en') v (.neutral (.const n [Lvl.zero] c) []) ∧
      G'.handles.val v = .independent := by
  have h0 : (EngineRd en).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hinv.levels
  exact Inv.of_named hinv (hs ▸ List.Forall₂.cons h0 .nil) h

/-! ### 5. `Derives` / `Evidence` WHNF + `asNat` Composition Helpers -/

theorem Derives.whnf_trans {W Δ v1 v2 v3}
    (h1 : Derives W Δ (.whnf v1 v2)) (h2 : Derives W Δ (.whnf v2 v3)) :
    Derives W Δ (.whnf v1 v3) := by
  generalize hj : Form.whnf v1 v2 = j at h1
  induction h1 generalizing v1 v2 with
  | whnfRefl => cases hj; exact h2
  | whnfStep hstep _ _ ih2 => cases hj; exact .whnfStep hstep (ih2 h2 rfl)
  | _ => cases hj

theorem Derives.asNat_of_whnf {W Δ v1 v2 k}
    (h1 : Derives W Δ (.whnf v1 v2)) (h2 : Derives W Δ (.asNat v2 k)) :
    Derives W Δ (.asNat v1 k) := by
  cases h2 with
  | asNatLit hw => exact .asNatLit (Derives.whnf_trans h1 hw)
  | asNatZero hw hr => exact .asNatZero (Derives.whnf_trans h1 hw) hr
  | asNatSucc hw hr ha => exact .asNatSucc (Derives.whnf_trans h1 hw) hr ha

theorem Evidence.whnf_trans {W L o v1 v2 v3}
    (h1 : Evidence W L o (.whnf v1 v2)) (h2 : Evidence W L o (.whnf v2 v3)) :
    Evidence W L o (.whnf v1 v3) := fun Δ hL hO =>
  Derives.whnf_trans (h1 Δ hL hO) (h2 Δ hL hO)

theorem Evidence.asNat_of_whnf {W L o v1 v2 k}
    (h1 : Evidence W L o (.whnf v1 v2)) (h2 : Evidence W L o (.asNat v2 k)) :
    Evidence W L o (.asNat v1 k) := fun Δ hL hO =>
  Derives.asNat_of_whnf (h1 Δ hL hO) (h2 Δ hL hO)

/-! ### 6. `native_count` and `verified_shift.shift_right` Arithmetic Soundness -/

theorem native_count_spec {en en' : nbe.Engine} {n : num_bigint.biguint.BigUint} {op : Str} {u : U32}
    (h : nbe.Engine.native_count en n op = ok (.Ok u, en')) : en' = en ∧ u.val = n.val := by
  unfold nbe.Engine.native_count at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some u0 =>
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1
    exact ⟨rfl, num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32_value n u ho⟩

private theorem digitsValue_set_tail (ds : List U32) (i : Nat) (x : U32) (hlt : i < ds.length) :
    num_bigint.biguint.BigUint.digitsValue ((ds.set i x).drop i) =
      x.val + 4294967296 * num_bigint.biguint.BigUint.digitsValue (ds.drop (i + 1)) := by
  induction ds generalizing i with
  | nil => simp at hlt
  | cons d ds ih =>
    cases i with
    | zero => simp [num_bigint.biguint.BigUint.digitsValue_cons]
    | succ i =>
      simp only [List.set_cons_succ, List.drop_succ_cons]
      exact ih i (by simpa using hlt)

private theorem digitsValue_drop_eq (ds : List U32) (i : Nat) (hlt : i < ds.length) :
    num_bigint.biguint.BigUint.digitsValue (ds.drop i) =
      (ds[i]'hlt).val + 4294967296 * num_bigint.biguint.BigUint.digitsValue (ds.drop (i + 1)) := by
  have hcons : ds.drop i = (ds[i]'hlt) :: ds.drop (i + 1) := List.drop_eq_getElem_cons hlt
  rw [hcons, num_bigint.biguint.BigUint.digitsValue_cons]

private theorem shift_one_loop_spec :
    ∀ {digits : Slice U32} {index : Usize} {digits' : Slice U32},
      verified_shift.shift_one_loop digits index = ok digits' →
      digits'.val.length = digits.val.length ∧
      digits'.val.take index.val = digits.val.take index.val ∧
      num_bigint.biguint.BigUint.digitsValue (digits'.val.drop index.val) =
        num_bigint.biguint.BigUint.digitsValue (digits.val.drop index.val) / 2 := by
  partial_induct verified_shift.shift_one_loop
  intro loop ih digits index digits' h
  dsimp only at h
  split at h
  · rename_i hltU
    have hlt : index.val < digits.val.length := by simpa [Slice.len, UScalar.lt_equiv] using hltU
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨low, hlow, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨carry, hcarry, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hi1Eq : i1 = digits.val[index.val]'hlt := by
      have hsp := Slice.index_usize_spec digits index hlt
      rw [hi1, WP.spec_ok] at hsp; exact hsp
    have hlowVal : low.val = i1.val / 2 := by
      obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (x := i1) (y := 2#u32) (by decide)
      rw [hlow] at hz; cases Result.ok_injective hz; exact hzv
    have hi2Val : i2.val = index.val + 1 := by
      rw [← Result.ok_injective hi2]
      exact usize_wrapping_succ_val index hlt digits.property
    have hcarryVal : carry.val = 2147483648 * (num_bigint.biguint.BigUint.digitsValue (digits.val.drop (index.val + 1)) % 2) := by
      split at hcarry
      · rename_i hlt2U
        have hlt2 : index.val + 1 < digits.val.length := by
          simpa [Slice.len, UScalar.lt_equiv, hi2Val] using hlt2U
        rw [Result.ok_injective hi2] at hcarry
        simp only [lift, bind_ok] at hcarry
        obtain ⟨d2, hd2, hcarry⟩ := bind_eq_ok hcarry
        obtain ⟨rem, hrem, hcarry⟩ := bind_eq_ok hcarry
        have hd2Eq : d2 = digits.val[index.val + 1]'hlt2 := by
          have hsp := Slice.index_usize_spec digits i2 (by rw [hi2Val]; exact hlt2)
          rw [hd2, WP.spec_ok] at hsp
          simpa [hi2Val] using hsp
        have hremVal : rem.val = d2.val % 2 := by
          have hsp := UScalar.rem_spec (x := d2) (y := 2#u32) (by decide)
          rw [hrem, WP.spec_ok] at hsp; exact hsp
        have hmod : num_bigint.biguint.BigUint.digitsValue (digits.val.drop (index.val + 1)) % 2 = d2.val % 2 := by
          rw [digitsValue_drop_eq digits.val (index.val + 1) hlt2, ← hd2Eq]
          omega
        rw [hmod]
        split at hcarry
        · rename_i hrem1
          cases Result.ok_injective hcarry
          have : d2.val % 2 = 1 := by rw [← hremVal, hrem1]; rfl
          rw [this]; rfl
        · rename_i hrem0
          cases Result.ok_injective hcarry
          have : rem.val ≠ 1 := fun hv => hrem0 (UScalar.eq_of_val_eq hv)
          have : d2.val % 2 = 0 := by omega
          rw [this]; rfl
      · rename_i hge2U
        cases Result.ok_injective hcarry
        have hge2 : digits.val.length ≤ index.val + 1 := by
          simp only [Slice.len, UScalar.lt_equiv, hi2Val, not_lt] at hge2U; exact hge2U
        rw [List.drop_eq_nil_of_le hge2]
        rfl
    have hi4Val : i4.val = low.val + carry.val := by
      rw [← Result.ok_injective hi4]
      apply u32_wrapping_add_val
      have hbound : i1.val < 2 ^ 32 := i1.hBounds
      rw [hlowVal, hcarryVal]
      have hmod := Nat.mod_lt (num_bigint.biguint.BigUint.digitsValue
        (digits.val.drop (index.val + 1))) (by decide : 0 < 2)
      omega
    have hsVal : s.val = digits.val.set index.val i4 := by
      have hsp := Slice.update_spec digits index i4 hlt
      rw [hs, WP.spec_ok] at hsp
      simpa [Slice.set_val_eq] using congrArg Slice.val hsp
    simp only [lift, bind_ok] at h
    rw [Result.ok_injective hi2] at h
    obtain ⟨hlen', htake', hdrop'⟩ := ih h
    have hdropS : s.val.drop (index.val + 1) = digits.val.drop (index.val + 1) := by
      rw [hsVal, List.drop_set_of_lt (by omega)]
    have hidx' : digits'.val[index.val]? = some i4 := by
      have htake1 := congrArg (fun l => l[index.val]?) htake'
      rw [hi2Val] at htake1
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at htake1
      rw [hsVal, List.getElem?_set_self hlt] at htake1
      exact htake1
    refine ⟨by rw [hlen', hsVal, List.length_set], ?_, ?_⟩
    · have htake2 := congrArg (List.take index.val) htake'
      rw [hi2Val, List.take_take, List.take_take, Nat.min_eq_left (by omega), hsVal,
        List.take_set_of_le (le_refl _)] at htake2
      exact htake2
    · have hlt' : index.val < digits'.val.length := by rw [hlen', hsVal, List.length_set]; exact hlt
      have hget' : digits'.val[index.val]'hlt' = i4 := by
        have h1 := List.getElem?_eq_getElem hlt'
        rw [hidx'] at h1; exact Option.some.inj h1.symm
      rw [digitsValue_drop_eq digits'.val index.val hlt', hget', ← hi2Val, hdrop', hi2Val, hdropS,
        digitsValue_drop_eq digits.val index.val hlt, ← hi1Eq, hi4Val, hlowVal, hcarryVal]
      have hlt1 : i1.val < 4294967296 := by simpa [UScalarTy.numBits] using i1.hBounds
      omega
  · rename_i hgeU
    cases Result.ok_injective h
    have hge : digits.val.length ≤ index.val := by
      simp only [Slice.len, UScalar.lt_equiv, not_lt] at hgeU; exact hgeU
    rw [List.drop_eq_nil_of_le hge]
    exact ⟨rfl, rfl, rfl⟩

private theorem shift_bits_loop_spec {bits : U32} :
    ∀ {digits : Slice U32} {count : U32} {digits' : Slice U32},
      count.val ≤ bits.val →
      verified_shift.shift_bits_loop digits bits count = ok digits' →
      num_bigint.biguint.BigUint.digitsValue digits'.val =
        num_bigint.biguint.BigUint.digitsValue digits.val / 2 ^ (bits.val - count.val) := by
  partial_induct verified_shift.shift_bits_loop
  intro loop ih digits count digits' hle h
  dsimp only at h
  split at h
  · rename_i hltU
    have hlt : count.val < bits.val := by simpa [UScalar.lt_equiv] using hltU
    obtain ⟨digits1, hd1, h⟩ := bind_eq_ok h
    obtain ⟨count1, hc1, h⟩ := bind_eq_ok h
    have hc1Val : count1.val = count.val + 1 := by
      rw [← Result.ok_injective hc1]
      apply u32_wrapping_add_val
      have hbound : bits.val < 2 ^ 32 := bits.hBounds
      change count.val + 1 < 2 ^ 32
      omega
    have hd1Val : num_bigint.biguint.BigUint.digitsValue digits1.val =
        num_bigint.biguint.BigUint.digitsValue digits.val / 2 := by
      have h0 := (shift_one_loop_spec hd1).2.2
      simpa using h0
    have hrec := ih (by omega) h
    rw [hrec, hd1Val, hc1Val, Nat.div_div_eq_div_mul]
    have hpow : 2 * 2 ^ (bits.val - (count.val + 1)) = 2 ^ (bits.val - count.val) := by
      have hsub : bits.val - count.val = (bits.val - (count.val + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
  · rename_i hgeU
    cases Result.ok_injective h
    have hge : bits.val ≤ count.val := by simpa [UScalar.lt_equiv] using hgeU
    have : bits.val - count.val = 0 := by omega
    rw [this, Nat.pow_zero, Nat.div_one]

private theorem digitsValue_drop_words (ds : List U32) (w : Nat) :
    num_bigint.biguint.BigUint.digitsValue (ds.drop w) =
      num_bigint.biguint.BigUint.digitsValue ds / 4294967296 ^ w := by
  induction ds generalizing w with
  | nil => simp
  | cons d ds ih =>
    cases w with
    | zero => simp
    | succ w =>
      simp only [List.drop_succ_cons, num_bigint.biguint.BigUint.digitsValue_cons]
      rw [ih w, Nat.pow_succ, Nat.mul_comm (4294967296 ^ w) 4294967296, ← Nat.div_div_eq_div_mul]
      have hdlt : d.val < 4294967296 := by simpa [UScalarTy.numBits] using d.hBounds
      have hdiv : (d.val + 4294967296 * num_bigint.biguint.BigUint.digitsValue ds) / 4294967296 =
          num_bigint.biguint.BigUint.digitsValue ds := by omega
      rw [hdiv]

private theorem digits_length_bound (n : Nat) : n < 4294967296 ^ (num_bigint.biguint.BigUint.digits n).length := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [num_bigint.biguint.BigUint.digits]
    split
    · rename_i h0; subst h0; simp
    · rename_i hne
      simp only [List.length_cons, Nat.pow_succ]
      have hrec := ih (n / 4294967296) (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide))
      omega

theorem verified_shift_right_spec {a b r : num_bigint.biguint.BigUint}
    (h : verified_shift.shift_right a b = ok r) : r.val = a.val >>> b.val := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold verified_shift.shift_right at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨bz, hbz, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    have hb0 : b.val = 0 := by
      cases o with
      | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hbz; simp [hbz] at *
      | some u =>
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
          core.cmp.impls.PartialEqU64.eq, Result.ok.injEq] at hbz
        have hu0 : u = 0#u64 := by simpa [← hbz] using (by assumption : bz = true)
        have hv := num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_value b u ho
        rw [← hv, hu0]; rfl
    rw [hb0, Nat.pow_zero, Nat.div_one]
  · obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨bits, hbits, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨q3, hq3, h⟩ := bind_eq_ok h
    obtain ⟨digits, hdigits, h⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨hq1Digits, hq1Val⟩ := num_bigint.biguint.BigUint.to_u32_digits_value b q1 hq1
    obtain ⟨hdDigits, hdVal⟩ := num_bigint.biguint.BigUint.to_u32_digits_value a digits hdigits
    have hbitsVal : bits.val = b.val % 32 := by
      unfold alloc.vec.Vec.is_empty at hb1
      cases Result.ok_injective hb1
      split at hbits
      · rename_i hemp
        cases Result.ok_injective hbits
        have hnil : q1.val = [] := List.isEmpty_iff.mp hemp
        rw [← hq1Val, hnil]; rfl
      · rename_i hne
        obtain ⟨d0, hd0, hbits⟩ := bind_eq_ok hbits
        have hpos : 0 < q1.val.length := by
          cases hqv : q1.val with
          | nil => simp [hqv] at hne
          | cons _ _ => simp
        have hd0Eq : d0 = q1.val[0]'hpos := by
          rw [alloc.vec.Vec.index_slice_index] at hd0
          have hsp := alloc.vec.Vec.index_usize_spec q1 0#usize hpos
          rw [hd0, WP.spec_ok] at hsp; exact hsp
        have hrem : bits.val = d0.val % 32 := by
          have hsp := UScalar.rem_spec (x := d0) (y := 32#u32) (by decide)
          rw [hbits, WP.spec_ok] at hsp; exact hsp
        have hdrop0 := digitsValue_drop_eq q1.val 0 hpos
        simp only [List.drop_zero] at hdrop0
        rw [hrem, ← hq1Val, hdrop0, ← hd0Eq]; omega
    have hq3Val : q3.val = b.val / 32 := by
      have hs1Val := shift_bits_loop_spec (by decide : (0#u32).val ≤ (5#u32).val) hs1
      change num_bigint.biguint.BigUint.digitsValue s1.val =
        num_bigint.biguint.BigUint.digitsValue q1.val / 2 ^ (5 - 0) at hs1Val
      simp only [num_bigint.biguint.BigUint.new_spec, Result.ok.injEq] at hq3
      subst hq3
      change num_bigint.biguint.BigUint.digitsValue s1.val = b.val / 32
      rw [hs1Val, hq1Val]; rfl
    have hdecomp : 2 ^ b.val = 4294967296 ^ q3.val * 2 ^ bits.val := by
      have h4 : (4294967296 : Nat) = 2 ^ 32 := by decide
      rw [h4, ← Nat.pow_mul, ← Nat.pow_add, hq3Val, hbitsVal]
      congr 1; omega
    have hcastMax : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
      simp only [core.num.Usize.MAX, Usize.max, UScalar.cast, UScalar.val, Usize.numBits,
        UScalarTy.numBits, BitVec.toNat_setWidth]
      cases System.Platform.numBits_eq <;> rename_i hb <;> simp [hb]
    cases o1 with
    | none =>
      simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
        Result.ok.injEq] at h
      subst h
      -- `as_usize q3 = none` implies `q3.val > Usize.max ≥ digits.val.length`!
      have hqGt : digits.val.length ≤ q3.val := by
        unfold verified_shift.as_usize at ho1
        obtain ⟨o2, ho2, ho1⟩ := bind_eq_ok ho1
        have hlenLe : digits.val.length ≤ Usize.max := digits.property
        cases o2 with
        | none =>
          have hbig := (num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_none_iff q3).mp ho2
          have huMax : Usize.max ≤ 18446744073709551615 := by
            simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
            cases System.Platform.numBits_eq <;> rename_i hb <;> rw [hb] <;> decide
          omega
        | some u64 =>
          simp only [lift, bind_ok] at ho1
          split at ho1
          · rename_i hgt
            have huVal := num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_value q3 u64 ho2
            have hgtN : Usize.max < u64.val := by simpa [UScalar.lt_equiv, hcastMax] using hgt
            omega
          · simp at ho1
      have haLt : a.val < 4294967296 ^ q3.val :=
        Nat.lt_of_lt_of_le (hdDigits ▸ digits_length_bound a.val) (Nat.pow_le_pow_right (by decide) hqGt)
      have haLt2 : a.val < 2 ^ b.val := by
        rw [hdecomp]
        have hpos : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
        exact Nat.lt_of_lt_of_le haLt (Nat.le_mul_of_pos_right _ hpos)
      exact (Nat.div_eq_of_lt haLt2).symm
    | some words =>
      have hwVal : words.val = q3.val := by
        unfold verified_shift.as_usize at ho1
        obtain ⟨o2, ho2, ho1⟩ := bind_eq_ok ho1
        cases o2 with
        | none => cases Result.ok_injective ho1
        | some u64 =>
          simp only [lift, bind_ok] at ho1
          split at ho1
          · cases Result.ok_injective ho1
          · rename_i hle
            cases Option.some.inj (Result.ok_injective ho1)
            have huVal := num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_value q3 u64 ho2
            have hleN : u64.val ≤ Usize.max := by
              simpa [UScalar.lt_equiv, hcastMax, not_lt] using hle
            have hltPow : u64.val < 2 ^ System.Platform.numBits := by
              simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at hleN
              have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
              omega
            change (BitVec.setWidth System.Platform.numBits u64.bv).toNat = q3.val
            rw [BitVec.toNat_setWidth]
            change u64.val % 2 ^ System.Platform.numBits = q3.val
            rw [Nat.mod_eq_of_lt hltPow]
            exact huVal
      dsimp only at h
      split at h
      · rename_i hgeU
        simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
          Result.ok.injEq] at h
        subst h
        have hge : digits.val.length ≤ q3.val := by
          simpa [alloc.vec.Vec.len, UScalar.le_equiv, hwVal] using hgeU
        have haLt : a.val < 4294967296 ^ q3.val :=
          Nat.lt_of_lt_of_le (hdDigits ▸ digits_length_bound a.val) (Nat.pow_le_pow_right (by decide) hge)
        have haLt2 : a.val < 2 ^ b.val := by
          rw [hdecomp]
          exact Nat.lt_of_lt_of_le haLt (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
        exact (Nat.div_eq_of_lt haLt2).symm
      · rename_i hltU
        obtain ⟨⟨suffix, _⟩, hsp, h⟩ := bind_eq_ok h
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        simp only [num_bigint.biguint.BigUint.new_spec, Result.ok.injEq] at h
        subst h
        have hsufVal : suffix.val = digits.val.drop words.val := by
          unfold alloc.vec.Vec.split_off at hsp
          have hleW : words.val ≤ digits.val.length := by
            have h1 : ¬ (digits.val.length ≤ words.val) := by
              change ¬ (digits.len ≤ words) at hltU
              rw [UScalar.le_equiv] at hltU
              exact hltU
            omega
          rw [ite_eq_left hleW] at hsp
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hsp)
          exact alloc.vec.Vec.from_val _ _
        have hs3Val := shift_bits_loop_spec (Nat.zero_le _) hs3
        change num_bigint.biguint.BigUint.digitsValue s3.val =
          num_bigint.biguint.BigUint.digitsValue suffix.val / 2 ^ (bits.val - 0) at hs3Val
        rw [Nat.sub_zero] at hs3Val
        change num_bigint.biguint.BigUint.digitsValue s3.val = a.val / 2 ^ b.val
        rw [hs3Val, hdecomp, ← Nat.div_div_eq_div_mul]
        rw [hsufVal, digitsValue_drop_words, hdVal, hwVal]

/-! ### 7. `PendingChain` Invariant and `finish_increment_pending_spec` -/

/-- Stack of pending `(operand, application)` frames collected by `increment_operand_loop`,
indexed in pop order (`revPending = pending.val.reverse`). -/
inductive PendingChain (W : World) (G : Ghost) (en : nbe.Engine) (add : U32) (one : nbe.V)
    (vOne : CVal) (origRoot : nbe.V) (aOrig : CVal) :
    nbe.V → CVal → List (nbe.V × nbe.V) → Prop where
  | nil :
      PendingChain W G en add one vOne origRoot aOrig origRoot aOrig []
  | cons {curRoot aCur operand aOp application ls sp us rest} :
      (∃ sl hdOp spOp, en.s.vals.val[operand.val]? = some sl ∧ sl.val = .Neutral hdOp spOp) →
      ReadsVal (EngineRd en) operand aOp →
      (∃ slApp, en.s.vals.val[application.val]? = some slApp ∧
        slApp.val = .Neutral (.Const add ls .Definition) sp) →
      (EngineRd en).LvlsReads ls us →
      SpineHandles (EngineRd en) sp [curRoot, one] →
      ReadsVal (EngineRd en) application (.neutral (.const add us .Definition) [aCur, vOne]) →
      UsableBy (G.handles.val operand) (G.handles.val application) →
      ScopedBy aOp.Below (.neutral (.const add us .Definition) [aCur, vOne]) →
      Evidence W G.locals (G.handles.val operand)
        (.whnf aOp (.neutral (.const add us .Definition) [aCur, vOne])) →
      PendingChain W G en add one vOne origRoot aOrig operand aOp rest →
      PendingChain W G en add one vOne origRoot aOrig curRoot aCur ((operand, application) :: rest)

theorem PendingChain.mono {W G G' en en' add one vOne origRoot aOrig curRoot aCur revP}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en)) :
    PendingChain W G' en' add one vOne origRoot aOrig curRoot aCur revP := by
  induction h with
  | nil => exact .nil
  | @cons cR aC op aOp app ls sp us rest hOpNeu hOpR hAppNeu hls hsp hAppR hu hsc hev _ ih =>
    obtain ⟨sl, hdOp, spOp, hgetOp, hslOp⟩ := hOpNeu
    have hsvOp : (EngineRd en).slotVal op = some (.Neutral hdOp spOp) := by
      simp [Rd.slotVal, hgetOp, hslOp]
    have hsvOp' := hx.vals op _ hsvOp
    have hOpNeu' : ∃ sl' hd' sp', en'.s.vals.val[op.val]? = some sl' ∧ sl'.val = .Neutral hd' sp' := by
      unfold Rd.slotVal at hsvOp'
      cases hg' : en'.s.vals.val[op.val]? with
      | none => simp [hg'] at hsvOp'
      | some sl' => simp [hg'] at hsvOp'; exact ⟨sl', hdOp, spOp, rfl, hsvOp'⟩
    obtain ⟨slApp, hgetApp, hslApp⟩ := hAppNeu
    have hsvApp : (EngineRd en).slotVal app = some (.Neutral (.Const add ls .Definition) sp) := by
      simp [Rd.slotVal, hgetApp, hslApp]
    have hsvApp' := hx.vals app _ hsvApp
    have hAppNeu' : ∃ slApp', en'.s.vals.val[app.val]? = some slApp' ∧
        slApp'.val = .Neutral (.Const add ls .Definition) sp := by
      unfold Rd.slotVal at hsvApp'
      cases hg' : en'.s.vals.val[app.val]? with
      | none => simp [hg'] at hsvApp'
      | some sl' => simp [hg'] at hsvApp'; exact ⟨sl', rfl, hsvApp'⟩
    exact .cons hOpNeu' (hOpR.mono hx) hAppNeu' (hx.lvls hls) (hsp.mono hx) (hAppR.mono hx)
      (by rw [hg.valOrigin hOpR, hg.valOrigin hAppR]; exact hu) hsc
      (by rw [hg.valOrigin hOpR]; exact Evidence.mono_locals hg.locals hev) ih

theorem vec_index_mut_u32_ok {α : Type} {v : alloc.vec.Vec α} {u : U32} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize u) = ok (x, back)) :
    v.val[u.val]? = some x ∧ back = v.set (UScalar.cast .Usize u) := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.vec.Vec.index_usize at hz
  rw [cast_u32_usize_val] at hz
  cases hg : v[u.val]? with
  | none => rw [hg] at hz; simp at hz
  | some y =>
    rw [hg] at hz
    cases Result.ok_injective hz
    exact ⟨rfl, rfl⟩

private theorem PendingChain.origRoot_reads {W G en add one vOne origRoot aOrig curRoot aCur revP}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hCur : ReadsVal (EngineRd en) curRoot aCur) :
    ReadsVal (EngineRd en) origRoot aOrig := by
  induction h with
  | nil => exact hCur
  | cons _ hOpR _ _ _ _ _ _ _ _ ih => exact ih hOpR

theorem finish_increment_pending_loop_spec {W Δ add one vOne origRoot aOrig}
    {byN : num_bigint.biguint.BigUint} {isOne : Bool}
    (hcls : W.ClassIs add .Definition) (hop : W.natOp add = some .Add) (hauth : W.authorized add)
    (hIsOne : isOne = decide (byN.val = 1)) :
    ∀ {pending : alloc.vec.Vec (nbe.V × nbe.V)} {en : nbe.Engine}
      {number : num_bigint.biguint.BigUint} {number' : num_bigint.biguint.BigUint}
      {en' : nbe.Engine} {pending' : alloc.vec.Vec (nbe.V × nbe.V)}
      {G : Ghost} {curRoot : nbe.V} {aCur : CVal},
      Inv W G Δ en →
      ReadsVal (EngineRd en) one vOne →
      Evidence W G.locals (G.handles.val one) (.asNat vOne byN.val) →
      ReadsVal (EngineRd en) curRoot aCur →
      Evidence W G.locals (G.handles.val curRoot) (.asNat aCur number.val) →
      PendingChain W G en add one vOne origRoot aOrig curRoot aCur pending.val.reverse →
      nbe.Engine.finish_increment_pending_loop pending en number byN isOne = ok (number', en', pending') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        Evidence W G'.locals (G.handles.val origRoot) (.asNat aOrig number'.val) := by
  partial_induct nbe.Engine.finish_increment_pending_loop
  intro loop ih pending en number number' en' pending' G curRoot aCur hinv hone hOneNat hCur hCurNat hchain h
  dsimp only at h
  obtain ⟨⟨o, pending1⟩, hpop, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.pop at hpop
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
  cases hrev : pending.val.reverse with
  | nil =>
    have hnil : pending.val = [] := List.reverse_eq_nil_iff.mp hrev
    simp only [hnil, List.getLast?_nil] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [hrev] at hchain
    cases hchain with
    | nil => exact ⟨G, EnginePost.refl hinv, hCurNat⟩
  | cons p rest =>
    have hpVal : pending.val = rest.reverse ++ [p] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_cons] using this
    have hlast : pending.val.getLast? = some p := by rw [hpVal, List.getLast?_concat]
    have hp1Rev : (alloc.vec.Vec.from (pending.val.take (pending.val.length - 1))
        (by have := pending.property; simp; omega)).val.reverse = rest := by
      simp [hpVal]
    rw [hlast] at h
    rcases p with ⟨operand, application⟩
    rw [hrev] at hchain
    cases hchain with
    | @cons _ _ _ aOp _ ls sp us _ hOpNeu hOpR hAppNeu hls hsp hAppR huOpApp hscOpApp hevOpApp hrest =>
      obtain ⟨number1, hnum1, h⟩ := bind_eq_ok h
      obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
      obtain ⟨⟨result, self1⟩, hnat, h⟩ := bind_eq_ok h
      obtain ⟨en2, red, h⟩ := bind_eq_ok h
      obtain ⟨en3, stamp, h⟩ := bind_eq_ok h
      have hnum1Val : number1.val = number.val + byN.val := by
        cases isOne with
        | true =>
          have hby : byN.val = 1 := of_decide_eq_true hIsOne.symm
          simp only [↓reduceIte] at hnum1
          unfold num_bigint.biguint.BigUint.Insts.CoreOpsArithAddAssignU32.add_assign at hnum1
          cases Result.ok_injective hnum1; simp [hby]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hnum1
          simp only [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone_spec, bind_ok,
            num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hnum1
          cases Result.ok_injective hnum1; rfl
      have hbuEq : bu = number1 := by
        simpa using (Result.ok_injective hbu).symm
      subst hbuEq
      obtain ⟨G1, hp1, hresR, hGres⟩ := Inv.of_nat hinv hnat
      obtain ⟨slApp, hgetApp0, hslApp0⟩ := hAppNeu
      have hsvApp0 : (EngineRd en).slotVal application = some (.Neutral (.Const add ls .Definition) sp) := by
        simp [Rd.slotVal, hgetApp0, hslApp0]
      have huAppCur : UsableBy (G.handles.val application) (G.handles.val curRoot) :=
        (hinv.neuOrigin application (.Const add ls .Definition) sp [curRoot, one] hsvApp0 hsp).2.1 curRoot (by simp)
      have huAppOne : UsableBy (G.handles.val application) (G.handles.val one) :=
        (hinv.neuOrigin application (.Const add ls .Definition) sp [curRoot, one] hsvApp0 hsp).2.1 one (by simp)
      have hstepApp : Evidence W G1.locals (G1.handles.val application)
          (.step (.neutral (.const add us .Definition) [aCur, vOne]) (.nat bu.val)) := by
        rw [hp1.ghost.valOrigin hAppR]
        have hCur1 : Evidence W G1.locals (G.handles.val application) (.asNat aCur number.val) :=
          fun Δ0 hL hO => Evidence.mono_locals hp1.ghost.locals hCurNat Δ0 hL (huAppCur Δ0 hO)
        have hOne1 : Evidence W G1.locals (G.handles.val application) (.asNat vOne byN.val) :=
          fun Δ0 hL hO => Evidence.mono_locals hp1.ghost.locals hOneNat Δ0 hL (huAppOne Δ0 hO)
        intro Δ0 hL hO
        exact .stepNative hcls hop hauth (hCur1 Δ0 hL hO) (hOne1 Δ0 hL hO)
          (by simp [NativeResult, hnum1Val])
      have hp2 := hp1.inv.recordStep red (fun _ _ =>
          ⟨.neutral (.const add us .Definition) [aCur, vOne], .nat bu.val,
            hAppR.mono hp1.ext, hresR, fun _ _ => .nat,
            by rw [hGres]; exact fun _ _ => trivial, hstepApp⟩)
      have hp12 : EnginePost W G Δ en en2 G1 := hp1.trans hp2
      obtain ⟨slOp, hdOp, spOp, hgetOp0, hslOp0⟩ := hOpNeu
      have hsvOp0 : (EngineRd en).slotVal operand = some (.Neutral hdOp spOp) := by
        simp [Rd.slotVal, hgetOp0, hslOp0]
      have hneu := hp12.ext.vals operand _ hsvOp0
      simp only [Rd.slotVal, Option.map_eq_some_iff] at hneu
      obtain ⟨sOp, hgetOp2, hslOp2⟩ := hneu
      have hwhnfOp : Evidence W G1.locals (G1.handles.val operand) (.whnf aOp (.nat bu.val)) := by
        have hOp1 : Evidence W G1.locals (G1.handles.val operand)
            (.whnf aOp (.neutral (.const add us .Definition) [aCur, vOne])) := by
          rw [hp12.ghost.valOrigin hOpR]
          exact Evidence.mono_locals hp12.ghost.locals hevOpApp
        have hStepOp : Evidence W G1.locals (G1.handles.val operand)
            (.step (.neutral (.const add us .Definition) [aCur, vOne]) (.nat bu.val)) := by
          intro Δ0 hL hO
          apply hstepApp Δ0 hL
          rw [hp1.ghost.valOrigin hAppR]
          exact huOpApp Δ0 (by rw [← hp12.ghost.valOrigin hOpR]; exact hO)
        exact hOp1.whnf_trans (fun Δ0 hL hO => .whnfStep (hStepOp Δ0 hL hO) .whnfRefl)
      have hp3 := hp2.inv.stamp hgetOp2 hslOp2 (hOpR.mono hp12.ext) (hresR.mono hp2.ext)
        (fun _ _ => .nat) (by rw [hGres]; exact fun _ _ => trivial) hwhnfOp stamp
      have hp13 := hp12.trans hp3
      have hOpNat : Evidence W G1.locals (G1.handles.val operand) (.asNat aOp bu.val) :=
        fun Δ0 hL hO => .asNatLit (hwhnfOp Δ0 hL hO)
      have hrest1 := hrest.mono hp13.ext hp13.ghost
      obtain ⟨G2, hpRec, hOut⟩ := ih hp3.inv (hone.mono hp13.ext)
        (by rw [hp13.ghost.valOrigin hone]; exact Evidence.mono_locals hp13.ghost.locals hOneNat)
        (hOpR.mono hp13.ext) hOpNat (hp1Rev ▸ hrest1) h
      have hOrigEq : G1.handles.val origRoot = G.handles.val origRoot :=
        hp13.ghost.valOrigin (hrest.origRoot_reads hOpR)
      exact ⟨G2, hp13.trans hpRec, hOrigEq ▸ hOut⟩

theorem finish_increment_pending_spec {W G Δ add one vOne origRoot aOrig curRoot aCur}
    {pending pending' : alloc.vec.Vec (nbe.V × nbe.V)} {en en' : nbe.Engine}
    {number number' byN : num_bigint.biguint.BigUint}
    (hcls : W.ClassIs add .Definition) (hop : W.natOp add = some .Add) (hauth : W.authorized add)
    (hinv : Inv W G Δ en)
    (hone : ReadsVal (EngineRd en) one vOne)
    (hOneNat : Evidence W G.locals (G.handles.val one) (.asNat vOne byN.val))
    (hCur : ReadsVal (EngineRd en) curRoot aCur)
    (hCurNat : Evidence W G.locals (G.handles.val curRoot) (.asNat aCur number.val))
    (hchain : PendingChain W G en add one vOne origRoot aOrig curRoot aCur pending.val.reverse)
    (h : nbe.Engine.finish_increment_pending en number byN pending = ok (number', en', pending')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      Evidence W G'.locals (G.handles.val origRoot) (.asNat aOrig number'.val) := by
  unfold nbe.Engine.finish_increment_pending at h
  rw [Leap.Refinement.Models.bigUint_is_one_iff, bind_ok] at h
  exact finish_increment_pending_loop_spec hcls hop hauth rfl hinv hone hOneNat hCur hCurNat hchain h

end Layered.Nbe.Physical
