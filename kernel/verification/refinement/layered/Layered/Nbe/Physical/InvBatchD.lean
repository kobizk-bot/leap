import Layered.Nbe.Physical.InvBatchC2
import Layered.Nbe.LookupPeelBE

/-!
# Batch D Store, Level-Scope, Constant-Check, Peel-Apps, and `Derives` Helpers (`InvBatchD`)

Proves preservation of `Inv` / `EnginePost` and pure model specifications for all outside-`Core`
primitives called by Batch D (`SpineType`, `CheckedType`, `ProjectionType`, `Infer`):
- Engine/cache updates: `Inv.withEager`, `Inv.setChecked`, `Inv.setInfer`, `Inv.setConstInfer`,
  `Inv.setLocalInfer`
- Level & constant checking: `verified_level_scope_allowed_sound`, `Inv.of_level_allowed`,
  `Inv.of_check_constant`, `subst_level_noSubst`, `subst_list_noSubst`,
  `Inv.of_terms_level_eq_zero` (`ProjectionOwnerSort`)
- View & pure helpers: `projection_error_spec`, `view_mask_zero_avoids`, `binds_unused_spec`,
  `pi_uses_binder_spec`, `view_root_of_spec`, `infer_compound_loop1_loop0_eq`,
  `AppChain` / `view_peel_apps_spec`, `enumerate_rev_slice_next_spec`
- `Derives` inversion & lifting: `Derives.headTy_const_inv`, `Derives.vtype_sort_inv`,
  `Derives.vtype_sort_full`, `Derives.vtype_nat_full`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
  Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Nbe.Physical

/-! ### 1. Small Low-Level Helpers -/

private theorem vec_index_usize_eq_d {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

private theorem view_val_spec_d {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {val : nbe.Val}
    (hvw : nbe.Engine.view en = ok vw) (hval : nbe.View.val vw v = ok val) :
    ∃ slot, en.s.vals.val[v.val]? = some slot ∧ slot.val = val ∧ (EngineRd en).slotVal v = some val := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.val at hval
  simp only [lift, bind_ok] at hval
  obtain ⟨slot, hslot, hval⟩ := bind_eq_ok hval
  cases Result.ok_injective hval
  have hget := vec_index_usize_eq_d hslot
  rw [hs, cast_u32_usize_val] at hget
  exact ⟨slot, hget, rfl, by simp [Rd.slotVal, hget]⟩

/-! ### 2. `Inv` Mutations (`withEager`, `setChecked`, `setInfer`, `setConstInfer`, `setLocalInfer`) -/

theorem Inv.withEager {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) (e : Bool) :
    EnginePost W G Δ en { en with eager := e } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with eager := e }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx⟩
  exact
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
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
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setChecked {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {k : U64} {v tv : nbe.V} {sc : U32} {a τ : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.checked k tv = ok t')
    (hkVal : k.val = v.val * 2 ^ 32 + sc.val)
    (ha : ReadsVal (EngineRd en) v a) (hτ : ReadsVal (EngineRd en) tv τ)
    (hsc : ScopedBy a.Below τ) (hu : UsableBy (G.handles.val v) (G.handles.val tv))
    (hev : ScopedEvidence W G (G.handles.val v) sc.val (.vtype .full a τ)) :
    EnginePost W G Δ en { en with s := { en.s with checked := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with checked := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with
        checked := hinv.clearable.checked.insert
          (table_key_pair_live hkVal (.inl (val_read_lt_max hinv.clearable ha))) ht' }
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setChecked (fun _ _ hk => table_insert_has ht' hk) hkVal ha hτ hsc hu hev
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

theorem Inv.setInfer {W G Δ} {en : nbe.Engine}
    {t' : table.Table (nbe.V × U32)} {k : U64} {root : nbe.EnvId} {e : U32}
    {v : nbe.V} {stamp : U32} {σ : CEnv} {τ : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert (BuiltinCopy (nbe.V × U32))
      (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32)
      en.s.infer k (v, stamp) = ok t')
    (hkVal : k.val = root.val * 2 ^ 32 + e.val)
    (hroot : EnvRep (EngineRd en) root σ) (hτ : ReadsVal (EngineRd en) v τ)
    (hsc : ScopedBy σ.Below τ)
    (hu : UsableBy (G.handles.env root) (G.handles.val v))
    (hev : InferEvidence W G (G.handles.env root) stamp.val σ e τ) :
    EnginePost W G Δ en { en with s := { en.s with infer := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with infer := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with
        infer := by
          obtain ⟨_, found, _, _⟩ := hroot.node
          exact hinv.clearable.infer.insert
            (table_key_pair_live hkVal (.inl (env_slot_lt_max hinv.clearable found))) ht' }
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setInfer (fun _ _ hk => table_insert_has ht' hk) hkVal hroot hτ hsc hu hev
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

theorem Inv.lookupChecked {W G Δ} {en : nbe.Engine} {k : U64} {v : nbe.V}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_checked en k = ok (some v)) :
    CheckedEntry W (EngineRd en) G k v := by
  unfold nbe.region.Engine.lookup_checked at get
  obtain ⟨hit, base, get⟩ := bind_eq_ok get
  cases hit with
  | some _ =>
    cases Result.ok_injective get
    exact hinv.cache.checked _ _ (table_get_has' base)
  | none =>
    dsimp only at get
    split at get
    · cases Result.ok_injective get
    · rename_i f active
      obtain ⟨hit, scratch, get⟩ := bind_eq_ok get
      cases hit with
      | none => cases Result.ok_injective get
      | some _ =>
        cases Result.ok_injective get
        exact (hinv.intern f active).checked _ _ (table_get_has' scratch)

theorem Inv.insertChecked {W G Δ} {en out : nbe.Engine} {k : U64} {v : nbe.V}
    (hinv : Inv W G Δ en) (insert : nbe.region.Engine.insert_checked en k v = ok out)
    (entry : CheckedEntry W (EngineRd en) G k v) : EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_checked at insert
  split at insert
  · obtain ⟨_, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    obtain ⟨sc, v, a, τ, key, read, ty, bound, usable, ev⟩ := entry
    exact hinv.setChecked (by assumption) write key read ty bound usable ev
  · rename_i f active
    obtain ⟨_, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    have live : k ≠ core.num.U64.MAX := by
      obtain ⟨_, _, _, _, key, read, _⟩ := entry
      exact table_key_pair_live key (.inl (val_read_lt_max hinv.clearable read))
    refine { old with
      ready := { old.ready with checked := old.ready.checked.insert live write }
      checked := ?_ }
    intro k' v' mem
    rcases table_insert_has write mem with ⟨rfl, rfl⟩ | keep
    · exact entry
    · exact old.checked _ _ keep

theorem Inv.lookupInfer {W G Δ} {en : nbe.Engine} {k : U64} {v : nbe.V × U32}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_infer en k = ok (some v)) :
    InferEntry W (EngineRd en) G k v := by
  unfold nbe.region.Engine.lookup_infer at get
  obtain ⟨hit, base, get⟩ := bind_eq_ok get
  cases hit with
  | some _ =>
    cases Result.ok_injective get
    exact hinv.cache.infer _ _ (table_get_has' base)
  | none =>
    dsimp only at get
    split at get
    · cases Result.ok_injective get
    · rename_i f active
      obtain ⟨hit, scratch, get⟩ := bind_eq_ok get
      cases hit with
      | none => cases Result.ok_injective get
      | some _ =>
        cases Result.ok_injective get
        exact (hinv.intern f active).infer _ _ (table_get_has' scratch)

theorem Inv.insertInfer {W G Δ} {en out : nbe.Engine} {k : U64} {v : nbe.V × U32}
    (hinv : Inv W G Δ en) (insert : nbe.region.Engine.insert_infer en k v = ok out)
    (entry : InferEntry W (EngineRd en) G k v) : EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_infer at insert
  split at insert
  · obtain ⟨_, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    rcases v with ⟨_, _⟩
    obtain ⟨env, e, σ, τ, key, read, ty, bound, usable, ev⟩ := entry
    exact hinv.setInfer (by assumption) write key read ty bound usable ev
  · rename_i f active
    obtain ⟨_, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    have live : k ≠ core.num.U64.MAX := by
      obtain ⟨_, _, _, _, key, read, _⟩ := entry
      exact table_key_pair_live key (.inl (env_slot_lt_max hinv.clearable read.node.choose_spec.1))
    refine { old with
      ready := { old.ready with infer := old.ready.infer.insert live write }
      infer := ?_ }
    intro k' v' mem
    rcases table_insert_has write mem with ⟨rfl, rfl⟩ | keep
    · exact entry
    · exact old.infer _ _ keep

theorem Inv.lookupType {W G Δ} {en : nbe.Engine} {k : nbe.V} {v : nbe.V}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_type en k = ok (some v)) :
    TypeEntry W (EngineRd en) G k v := by
  unfold nbe.region.Engine.lookup_type at get
  obtain ⟨hit, base, get⟩ := bind_eq_ok get
  cases hit with
  | some _ =>
    cases Result.ok_injective get
    exact hinv.cache.types _ _ (hashmap_get_mem_v base)
  | none =>
    dsimp only at get
    split at get
    · cases Result.ok_injective get
    · rename_i f active
      obtain ⟨hit, scratch, get⟩ := bind_eq_ok get
      cases hit with
      | none => cases Result.ok_injective get
      | some _ =>
        cases Result.ok_injective get
        exact (hinv.intern f active).types _ _ (hashmap_get_mem_v scratch)

theorem Inv.insertType {W G Δ} {en out : nbe.Engine} {k : nbe.V} {v : nbe.V}
    (hinv : Inv W G Δ en) (insert : nbe.region.Engine.insert_type en k v = ok out)
    (entry : TypeEntry W (EngineRd en) G k v) : EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_type at insert
  split at insert
  · obtain ⟨⟨_, _⟩, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    obtain ⟨a, τ, read, ty, bound, usable, ev⟩ := entry
    exact hinv.setTypes (by assumption) (hashmap_insert_mem_v write) read ty bound usable ev
  · rename_i f active
    obtain ⟨⟨_, _⟩, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    refine { old with ready := { (old).ready with }, types := ?_ }
    intro k' v' mem
    rcases hashmap_insert_mem_v write k' v' mem with ⟨rfl, rfl⟩ | keep
    · exact entry
    · exact old.types _ _ keep

theorem Inv.lookupProp {W G Δ} {en : nbe.Engine} {k : nbe.V} {v : Bool}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_prop en k = ok (some v)) :
    PropEntry W (EngineRd en) G k v := by
  unfold nbe.region.Engine.lookup_prop at get
  obtain ⟨hit, base, get⟩ := bind_eq_ok get
  cases hit with
  | some _ =>
    cases Result.ok_injective get
    exact hinv.cache.props _ _ (hashmap_get_mem_v base)
  | none =>
    dsimp only at get
    split at get
    · cases Result.ok_injective get
    · rename_i f active
      obtain ⟨hit, scratch, get⟩ := bind_eq_ok get
      cases hit with
      | none => cases Result.ok_injective get
      | some _ =>
        cases Result.ok_injective get
        exact (hinv.intern f active).props _ _ (hashmap_get_mem_v scratch)

theorem Inv.insertProp {W G Δ} {en out : nbe.Engine} {k : nbe.V} {v : Bool}
    (hinv : Inv W G Δ en) (insert : nbe.region.Engine.insert_prop en k v = ok out)
    (entry : PropEntry W (EngineRd en) G k v) : EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_prop at insert
  split at insert
  · obtain ⟨⟨_, _⟩, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    obtain ⟨a, read, ev⟩ := entry
    exact hinv.setProps (by assumption) (hashmap_insert_mem_v write) read ev
  · rename_i f active
    obtain ⟨⟨_, _⟩, write, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    refine { old with ready := { (old).ready with }, props := ?_ }
    intro k' v' mem
    rcases hashmap_insert_mem_v write k' v' mem with ⟨rfl, rfl⟩ | keep
    · exact entry
    · exact old.props _ _ keep

theorem Inv.setConstInfer {W G Δ} {en : nbe.Engine}
    {t' : table.Table (nbe.V × nbe.List × U32)} {k : U64}
    {sub e n : U32} {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl}
    {f : Assign → Assign} {d : DeclInfo} {ty : nbe.V} {lvls : nbe.List} {stamp : U32} {τ : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert (BuiltinCopy (nbe.V × nbe.List × U32))
      (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault
        nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
      en.s.const_infer k (ty, lvls, stamp) = ok t')
    (hkVal : k.val = sub.val * 2 ^ 32 + e.val)
    (hnode : W.node e = some (.Const n us)) (hargs : W.args us = some ls)
    (hsub : (EngineRd en).SubstReads sub f)
    (hlvls : (EngineRd en).LvlsReads lvls (ls.map (fun u φ => u (f φ))))
    (hsrc : sub = nbe.NONE → LvlsMatchesSrc W (EngineRd en) lvls (Leap.EndStatement.UniverseArgs.toList us))
    (hd : W.decl n = some d) (hlen : d.params.length = ls.length)
    (hτ : ReadsVal (EngineRd en) ty τ) (hcl : Closed τ) (ho : G.handles.val ty = .independent)
    (hev : Evidence W G.locals .independent (.constType n (ls.map (fun u φ => u (f φ))) τ))
    (hchk : stamp ≠ 0#u32 →
      ∃ info, G.scopes stamp.val = some info ∧
        (info.unsafe_ = false → d.Safe) ∧
        (∀ u ∈ ls.map (fun u φ => u (f φ)), Lvl.AllowedIn info.params u) ∧
        (sub = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j info.params)) :
    EnginePost W G Δ en { en with s := { en.s with const_infer := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with const_infer := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with const_infer := t' } }) :=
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
      clearable := { hinv.clearable with
        const_infer := hinv.clearable.const_infer.insert
          (table_key_pair_live hkVal (.inr (hinv.world.nodeBound hnode))) ht' }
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
        { localIds := fun ctx idx ty0 val0 v0 hmem => by
            obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl0, hgl, hGv⟩ :=
              hinv.extra.localIds ctx idx ty0 val0 v0 hmem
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
            obtain ⟨d0, us0, σ₀, a, hd0, hl, hlen0, hroot, ha, hcl0, hGv, hev0⟩ :=
              hinv.extra.rules n0 rhs l v0 hmem
            exact ⟨d0, us0, σ₀, a, hd0, hx.lvls hl, hlen0, hroot, ha.mono hx, hcl0, hGv, hev0⟩
          strSupported := hinv.extra.strSupported
          valsStr := hinv.extra.valsStr
          localInferClearable := hinv.extra.localInferClearable
          localInfer := fun k0 v0 hk0 => by
            obtain ⟨root, e0, σ, τ0, hkV, hroot, hτ0, hsc, hu, hev0⟩ := hinv.extra.localInfer k0 v0 hk0
            exact ⟨root, e0, σ, τ0, hkV, hroot.mono hx, hτ0.mono hx, hsc, hu, hev0⟩
          constInfer := fun k0 entry hk0 => by
            rcases table_insert_has ht' hk0 with ⟨rfl, rfl⟩ | hold
            · exact ⟨sub, e, n, us, ls, f, d, τ, hkVal, hnode, hargs, hx.subst hsub, hx.lvls hlvls,
                fun hs => (hsrc hs).mono hx, hd, hlen, hτ.mono hx, hcl, ho, hev, hchk⟩
            · obtain ⟨sub0, e0, n0, us0, ls0, f0, d0, τ0, hkV, hnd0, ha0, hs0, hl0, hsr0, hd0, hln0,
                hτ0, hcl0, ho0, hev0, hck0⟩ := hinv.extra.constInfer k0 entry hold
              exact ⟨sub0, e0, n0, us0, ls0, f0, d0, τ0, hkV, hnd0, ha0, hx.subst hs0, hx.lvls hl0,
                fun hs => (hsr0 hs).mono hx, hd0, hln0, hτ0.mono hx, hcl0, ho0, hev0, hck0⟩
          closed := fun v0 hv0 => by
            obtain ⟨a0, ha0, hcl0⟩ := hinv.extra.closed v0 hv0
            exact ⟨a0, ha0.mono hx, hcl0⟩
          unused0 := hinv.extra.unused0
          signatures := hinv.extra.signatures
          scopeStore := hinv.extra.scopeStore.of_eq } }

theorem Inv.setLocalInfer {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {k : U64} {root : nbe.EnvId} {e : U32}
    {v : nbe.V} {σ : CEnv} {τ : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.local_infer k v = ok t')
    (hkVal : k.val = root.val * 2 ^ 32 + e.val)
    (hroot : EnvRep (EngineRd en) root σ) (hτ : ReadsVal (EngineRd en) v τ)
    (hsc : ScopedBy σ.Below τ)
    (hu : UsableBy (.dependent Δ.context) (G.handles.val v))
    (hev : ScopedEvidence W G (.dependent Δ.context) Δ.scope (.infer .full σ e τ)) :
    EnginePost W G Δ en { en with local_infer := t' } G := by
  refine ⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { intern := hinv.intern.same (.refl _) (.refl _ _) rfl rfl
      binders := hinv.binders.mono (.refl _) (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same (.refl _) rfl rfl rfl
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
      extra :=
        { hinv.extra with
          localInferClearable := by
            obtain ⟨_, found, _, _⟩ := hroot.node
            exact hinv.extra.localInferClearable.insert
              (table_key_pair_live hkVal (.inl (env_slot_lt_max hinv.clearable found))) ht'
          localInfer := fun k0 v0 hk0 => by
            rcases table_insert_has ht' hk0 with ⟨rfl, rfl⟩ | hold
            · exact ⟨root, e, σ, τ, hkVal, hroot, hτ, hsc, hu, hev⟩
            · exact hinv.extra.localInfer k0 v0 hold } }

/-! ### 3. Level Scope Checking and Constant Checking -/

private theorem slice_contains_u32_true {s : Slice U32} {x : U32}
    (h : core.slice.Slice.contains core.cmp.PartialEqU32 s x = ok true) :
    x ∈ s.val := by
  unfold core.slice.Slice.contains at h
  have haux : ∀ (xs : List U32), List.anyM (core.cmp.PartialEqU32.eq x) xs = ok true → x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro h0; unfold List.anyM at h0; cases Result.ok_injective h0
    | cons y ys ih =>
      intro h0
      unfold List.anyM at h0
      obtain ⟨b, hb, h0⟩ := bind_eq_ok h0
      have hbEq : b = decide (x = y) := by
        unfold core.cmp.PartialEqU32 core.cmp.impls.PartialEqU32.eq at hb
        exact (Result.ok_injective hb).symm
      subst hbEq
      by_cases hxy : x = y
      · subst hxy; simp
      · have hdec : decide (x = y) = false := decide_eq_false hxy
        rw [hdec] at h0
        exact List.mem_cons_of_mem _ (ih h0)
  exact haux s.val h

theorem verified_level_scope_allowed_sound {W : World}
    {source : verified_arena.Arena level_ast.Univ} {params : Slice U32} :
    ∀ {idx : U32},
      verified_level_scope.allowed source idx params = ok true →
      (∀ u, LvlEval (arenaCell source) idx u → Lvl.AllowedIn params.val u) ∧
      (∀ srcL, LvlMatchesSrc W source idx srcL → W.LevelUsesOnly srcL params.val) := by
  partial_induct verified_level_scope.allowed
  intro loop ih idx h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq : o = arenaCell source idx.val := by
    have h1 := (arenaCell_of_try_get ho).symm
    rw [cast_u32_usize_val] at h1
    exact h1
  subst hoEq
  cases hcell : arenaCell source idx.val with
  | none =>
    rw [hcell] at h; cases Result.ok_injective h
  | some node =>
    rw [hcell] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases node with
    | Zero =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      refine ⟨fun u hu => ?_, fun srcL hsrc => ?_⟩
      · cases hu with
        | zero _ => intro _ _ _; rfl
        | param hp | succ hp _ | max hp _ _ | imax hp _ _ => rw [hcell] at hp; cases hp
      · cases hsrc with
        | zero _ hws => exact .zero hws
        | param hp _ | succ hp _ _ | max hp _ _ _ | imax hp _ _ _ => rw [hcell] at hp; cases hp
    | Param nm =>
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hbT : b = true := Result.ok_injective h
      subst hbT
      have hmem : nm ∈ params.val := slice_contains_u32_true hb
      refine ⟨fun u hu => ?_, fun srcL hsrc => ?_⟩
      · cases hu with
        | param hp =>
          rw [hcell] at hp; cases hp
          intro φ₁ φ₂ hagree; exact hagree nm hmem
        | zero hp | succ hp _ | max hp _ _ | imax hp _ _ => rw [hcell] at hp; cases hp
      · cases hsrc with
        | param hp hws =>
          rw [hcell] at hp; cases hp
          exact .param hws hmem
        | zero hp _ | succ hp _ _ | max hp _ _ _ | imax hp _ _ _ => rw [hcell] at hp; cases hp
    | Succ a =>
      by_cases hlt : a < idx
      · simp only [hlt, ↓reduceIte] at hs
        obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hbT : b = true := Result.ok_injective h
        subst hbT
        obtain ⟨ihU, ihS⟩ := ih hb
        refine ⟨fun u hu => ?_, fun srcL hsrc => ?_⟩
        · cases hu with
          | succ hp ha =>
            rw [hcell] at hp; cases hp
            intro φ₁ φ₂ hagree; simp [Lvl.succ, ihU _ ha φ₁ φ₂ hagree]
          | zero hp | param hp | max hp _ _ | imax hp _ _ => rw [hcell] at hp; cases hp
        · cases hsrc with
          | succ hp hws ha =>
            rw [hcell] at hp; cases hp
            exact .succ hws (ihS _ ha)
          | zero hp _ | param hp _ | max hp _ _ _ | imax hp _ _ _ => rw [hcell] at hp; cases hp
      · simp only [hlt, ↓reduceIte] at hs
        cases Result.ok_injective hs
        cases Result.ok_injective h
    | Max a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else ok false)
        else ok false else ok false) = ok true at h
      by_cases ha : a < idx
      · simp only [ha, ↓reduceIte] at h
        by_cases hb : b < idx
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1 with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨ihUa, ihSa⟩ := ih hb1
            obtain ⟨ihUb, ihSb⟩ := ih h
            refine ⟨fun u hu => ?_, fun srcL hsrc => ?_⟩
            · cases hu with
              | max hp hua hub =>
                rw [hcell] at hp; cases hp
                intro φ₁ φ₂ hagree
                simp [Lvl.max, ihUa _ hua φ₁ φ₂ hagree, ihUb _ hub φ₁ φ₂ hagree]
              | zero hp | param hp | succ hp _ | imax hp _ _ => rw [hcell] at hp; cases hp
            · cases hsrc with
              | max hp hws hsa hsb =>
                rw [hcell] at hp; cases hp
                exact .max hws (ihSa _ hsa) (ihSb _ hsb)
              | zero hp _ | param hp _ | succ hp _ _ | imax hp _ _ _ => rw [hcell] at hp; cases hp
        · simp only [hb, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h; cases Result.ok_injective h
    | IMax a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else ok false)
        else ok false else ok false) = ok true at h
      by_cases ha : a < idx
      · simp only [ha, ↓reduceIte] at h
        by_cases hb : b < idx
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1 with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨ihUa, ihSa⟩ := ih hb1
            obtain ⟨ihUb, ihSb⟩ := ih h
            refine ⟨fun u hu => ?_, fun srcL hsrc => ?_⟩
            · cases hu with
              | imax hp hua hub =>
                rw [hcell] at hp; cases hp
                intro φ₁ φ₂ hagree
                simp [Lvl.imax, ihUa _ hua φ₁ φ₂ hagree, ihUb _ hub φ₁ φ₂ hagree]
              | zero hp | param hp | succ hp _ | max hp _ _ => rw [hcell] at hp; cases hp
            · cases hsrc with
              | imax hp hws hsa hsb =>
                rw [hcell] at hp; cases hp
                exact .imax hws (ihSa _ hsa) (ihSb _ hsb)
              | zero hp _ | param hp _ | succ hp _ _ | max hp _ _ _ => rw [hcell] at hp; cases hp
        · simp only [hb, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h; cases Result.ok_injective h

theorem Inv.of_level_allowed {W G Δ} {en : nbe.Engine} {l : U32} {u : Lvl}
    (hinv : Inv W G Δ en) (hu : (EngineRd en).LvlReads l u)
    (h : term.Universes.level_allowed en.s.u l en.params.deref = ok true) :
    Δ.Allows u ∧ (∀ srcL, LvlMatchesSrc W en.s.u.levels l srcL → W.LevelUsesOnly srcL Δ.params) := by
  unfold term.Universes.level_allowed at h
  obtain ⟨hU, hS⟩ := verified_level_scope_allowed_sound (W := W) h
  have hps : en.params.deref.val = Δ.params := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hinv.frame.params
  refine ⟨?_, fun srcL hsrc => hps ▸ hS srcL hsrc⟩
  simpa [Ctx.Allows, hps] using hU u hu

private theorem stdmodel_any_check_constant_false (u : term.Universes) (params : alloc.vec.Vec U32) :
    ∀ {it it' : core.slice.iter.Iter U32},
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
        nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool
        it (u, params) = ok (false, it') →
      ∀ l ∈ it.slice.val.drop it.i, term.Universes.level_allowed u l params.deref = ok true := by
  partial_induct StdModel.any
  intro loop ih it it' h l hl
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : it.i < it.slice.val.length
  · have hltl : it.i < it.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨⟨keep, p1⟩, hpred, h⟩ := bind_eq_ok h
    unfold nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut at hpred
    obtain ⟨allowed, hall, hpred⟩ := bind_eq_ok hpred
    obtain ⟨hkeep, hp1⟩ := Prod.mk.inj (Result.ok_injective hpred)
    change (if keep = true then ok (true, { slice := it.slice, i := it.i + 1 })
      else loop { slice := it.slice, i := it.i + 1 } p1) = ok (false, it') at h
    cases allowed with
    | false =>
      have hk : keep = true := by simpa using hkeep.symm
      subst hk
      simp only [↓reduceIte] at h
      obtain ⟨hc, _⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hc
    | true =>
      have hk : keep = false := by simpa using hkeep.symm
      subst hk
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hloop : loop { slice := it.slice, i := it.i + 1 } (u, params) = ok (false, it') := by
        simpa [hp1] using h
      rw [List.drop_eq_getElem_cons hlt, List.mem_cons] at hl
      rcases hl with rfl | htail
      · exact hall
      · exact ih hloop l htail
  · have hnot : ¬ (it.i < it.slice.len) := by simpa [Slice.len] using hlt
    simp only [hnot, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)] at hl
    cases hl

theorem Inv.of_check_constant {W G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List}
    {us : List Lvl} {res : core.result.Result Unit nbe.Fail}
    (hinv : Inv W G Δ en) (hlvls : (EngineRd en).LvlsReads lvls us)
    (h : nbe.Engine.check_constant en n lvls = ok (res, en')) :
    EnginePost W G Δ en en' G ∧ (res = .Ok () → en' = en) ∧
      (res = .Ok () →
        ∃ d, W.decl n = some d ∧ d.params.length = us.length ∧
          (Δ.unsafe_ = false → d.Safe) ∧
          (∀ u ∈ us, Δ.Allows u) ∧
          (∀ srcLs, LvlsMatchesSrc W (EngineRd en) lvls srcLs →
            ∀ j ∈ srcLs, W.LevelUsesOnly j Δ.params)) := by
  unfold nbe.Engine.check_constant at h
  obtain ⟨⟨r, self1⟩, hr, h1⟩ := bind_eq_ok h
  obtain ⟨hpDecl, hDeclOk⟩ := hinv.of_decl hr
  cases r with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact ⟨hpDecl, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩
  | Ok val =>
    have ⟨hself1Eq, hgetDecl⟩ := hDeclOk val rfl
    subst self1
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h1
    have hvd : nbe.View.decl vw n = ok (some val) := by
      have ⟨_, _, _, _, henv, _, _⟩ := view_spec hvw
      unfold nbe.View.decl; rw [henv]; exact hgetDecl
    obtain ⟨d, hd, hdParams, _, _, hdUnsafe, hdPartial⟩ := hinv.world.decl vw n val hvw hvd
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    have hslVal : (EngineRd en).s.lists.val[lvls.val]? = some sl := by
      obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
      unfold nbe.View.levels at hsl
      simp only [lift, bind_ok] at hsl
      have hget := vec_index_usize_eq_d hsl
      rw [hs, cast_u32_usize_val] at hget
      exact hget
    obtain ⟨sl0, hsl0, hfor⟩ := hlvls
    rw [hslVal] at hsl0; cases hsl0
    by_cases hne : (val.params.len != sl.len) = true
    · simp only [hne, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨f, self2⟩, hf, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨EnginePost.of_fail hinv hf, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hlenEq : d.params.length = us.length := by
        have hlen1 : val.params.val.length = sl.val.length := by simpa [bne_iff_ne] using hne
        rw [hdParams, hlen1, hfor.length_eq]
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hs1Spec : (s1 = .inl () ∧ (val.unsafe_ = true → en.unsafe_ = true)) ∨
          (∃ f self2, s1 = .inr (.Err f, self2) ∧ EnginePost W G Δ en self2 G) := by
        cases hvu : val.unsafe_ with
        | false =>
          simp only [hvu, Bool.false_eq_true, ↓reduceIte] at hs1
          cases Result.ok_injective hs1
          exact .inl ⟨rfl, fun hc => nomatch hc⟩
        | true =>
          simp only [hvu, ↓reduceIte] at hs1
          cases heu : en.unsafe_ with
          | true =>
            simp only [heu, ↓reduceIte] at hs1
            cases Result.ok_injective hs1
            exact .inl ⟨rfl, fun _ => rfl⟩
          | false =>
            simp only [heu, Bool.false_eq_true, ↓reduceIte] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨f, self2⟩, hf, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact .inr ⟨f, self2, rfl, EnginePost.of_fail hinv hf⟩
      rcases hs1Spec with ⟨rfl, hsafe1⟩ | ⟨f, self2, rfl, hpF⟩
      · obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        have hs2Spec : (s2 = .inl () ∧ (val.«partial» = true → en.unsafe_ = true)) ∨
            (∃ f self2, s2 = .inr (.Err f, self2) ∧ EnginePost W G Δ en self2 G) := by
          cases hvp : val.«partial» with
          | false =>
            simp only [hvp, Bool.false_eq_true, ↓reduceIte] at hs2
            cases Result.ok_injective hs2
            exact .inl ⟨rfl, fun hc => nomatch hc⟩
          | true =>
            simp only [hvp, ↓reduceIte] at hs2
            cases heu : en.unsafe_ with
            | true =>
              simp only [heu, ↓reduceIte] at hs2
              cases Result.ok_injective hs2
              exact .inl ⟨rfl, fun _ => rfl⟩
            | false =>
              simp only [heu, Bool.false_eq_true, ↓reduceIte] at hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨f, self2⟩, hf, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
              exact .inr ⟨f, self2, rfl, EnginePost.of_fail hinv hf⟩
        rcases hs2Spec with ⟨rfl, hsafe2⟩ | ⟨f, self2, rfl, hpF⟩
        · obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
          have hvw1Eq : vw1 = vw := Result.ok_injective (hvw1.symm.trans hvw)
          rw [hvw1Eq] at h
          obtain ⟨sl3, hsl3, h⟩ := bind_eq_ok h
          have hsl3Eq : sl3 = sl := Result.ok_injective (hsl3.symm.trans hsl)
          rw [hsl3Eq] at h
          obtain ⟨it, hit, h⟩ := bind_eq_ok h
          unfold core.slice.Slice.iter at hit
          cases Result.ok_injective hit
          obtain ⟨⟨b, it'⟩, hany, hfin⟩ := bind_eq_ok h
          change (if b = true then _ else _) = ok (res, en') at hfin
          cases b with
          | true =>
            simp only [↓reduceIte] at hfin
            obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            obtain ⟨⟨f, self2⟩, hf, hfin⟩ := bind_eq_ok hfin
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
            exact ⟨EnginePost.of_fail hinv hf, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hfin
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
            refine ⟨EnginePost.refl hinv, (fun _ => rfl), fun _ => ⟨d, hd, hlenEq, ?_, ?_, ?_⟩⟩
            · intro hsafeΔ
              have heuF : en.unsafe_ = false := hinv.frame.unsafe_.trans hsafeΔ
              have hduF : d.unsafe_ = false := by
                rw [hdUnsafe]
                cases hvu : val.unsafe_ with
                | false => rfl
                | true => rw [hsafe1 hvu] at heuF; cases heuF
              have hdpF : d.partial_ = false := by
                rw [hdPartial]
                cases hvp : val.«partial» with
                | false => rfl
                | true => rw [hsafe2 hvp] at heuF; cases heuF
              exact ⟨hduF, hdpF⟩
            · intro u hu
              have hall := stdmodel_any_check_constant_false en.s.u en.params hany
              have haux : ∀ {ls : List U32} {us' : List Lvl},
                  List.Forall₂ (EngineRd en).LvlReads ls us' →
                  (∀ l ∈ ls, term.Universes.level_allowed en.s.u l en.params.deref = ok true) →
                  ∀ u' ∈ us', Δ.Allows u' := by
                intro ls us' hF hA
                induction hF with
                | nil => intro _ hmem; cases hmem
                | cons hr _ ih =>
                  intro u' hmem
                  rcases List.mem_cons.mp hmem with rfl | htail
                  · exact (Inv.of_level_allowed hinv hr (hA _ (.head _))).1
                  · exact ih (fun l hl => hA l (.tail _ hl)) _ htail
              exact haux hfor (fun l hl => hall l (by simpa using hl)) u hu
            · intro srcLs hsrc j hj
              have hall := stdmodel_any_check_constant_false en.s.u en.params hany
              obtain ⟨slS, hslS, hforS⟩ := hsrc
              rw [hslVal] at hslS; cases hslS
              have haux : ∀ {ls : List U32} {us' : List Lvl} {srcs : List U32},
                  List.Forall₂ (EngineRd en).LvlReads ls us' →
                  List.Forall₂ (LvlMatchesSrc W en.s.u.levels) ls srcs →
                  (∀ l ∈ ls, term.Universes.level_allowed en.s.u l en.params.deref = ok true) →
                  ∀ s ∈ srcs, W.LevelUsesOnly s Δ.params := by
                intro ls us' srcs hF1 hF2 hA
                induction hF1 generalizing srcs with
                | nil => cases hF2; intro _ hmem; cases hmem
                | cons hr _ ih =>
                  cases hF2 with
                  | cons hm hF2' =>
                    intro s hmem
                    rcases List.mem_cons.mp hmem with rfl | htail
                    · exact (Inv.of_level_allowed hinv hr (hA _ (.head _))).2 _ hm
                    · exact ih hF2' (fun l hl => hA l (.tail _ hl)) _ htail
              exact haux hfor hforS (fun l hl => hall l (by simpa using hl)) j hj
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hpF, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hpF, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩

private theorem envRep_noSubst_eq_none {R : Rd} {env1 : nbe.EnvId} {σ : CEnv}
    (hrep : EnvRep R env1 σ) (hns : σ.noSubst = true) :
    ∃ nd, R.s.envs.val[env1.val]? = some nd ∧ nd.subst = nbe.NONE := by
  have hsubNone : ∀ {s : U32}, R.SubstOptReads s none → s = nbe.NONE := by
    intro s hs
    rcases hs with ⟨h, _⟩ | ⟨_, _, _, _, _, h⟩
    · exact h
    · cases h
  have hσNone : σ.substOpt = none := by
    cases hso : σ.substOpt with
    | none => rfl
    | some _ => simp [CEnv.noSubst, hso] at hns
  cases hrep with
  | root he _ _ hs | cons he _ _ hs _ _ | dense he _ _ _ hs _ _ _ _ | frame he _ _ _ _ hs _ _ _ _ _ | chain he _ _ _ _ hs _ _ _ _ _ _ _ =>
    unfold Rd.envAt at he
    cases hg : R.s.envs.val[env1.val]? with
    | none => rw [hg] at he; simp at he
    | some nd =>
      rw [hg] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨nd, rfl, hsubNone (hσNone ▸ hs)⟩

theorem subst_level_noSubst {en en' : nbe.Engine} {env1 : nbe.EnvId} {l r : U32} {σ : CEnv}
    (hrep : EnvRep (EngineRd en) env1 σ) (hns : σ.noSubst = true)
    (h : nbe.Engine.subst_level en env1 l = ok (r, en')) :
    r = l ∧ en' = en := by
  obtain ⟨nd, hnd, hsub⟩ := envRep_noSubst_eq_none hrep hns
  unfold nbe.Engine.subst_level at h
  simp only [lift, bind_ok] at h
  obtain ⟨nd', hnd', h⟩ := bind_eq_ok h
  have hget := vec_index_usize_eq_d hnd'
  rw [cast_u32_usize_val] at hget
  rw [hnd] at hget; cases hget
  simp only [hsub, ↓reduceIte] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

theorem subst_list_noSubst {en en' : nbe.Engine} {env1 : nbe.EnvId} {lvls r : nbe.List} {σ : CEnv}
    (hrep : EnvRep (EngineRd en) env1 σ) (hns : σ.noSubst = true)
    (h : nbe.Engine.subst_list en env1 lvls = ok (r, en')) :
    r = lvls ∧ en' = en := by
  obtain ⟨nd, hnd, hsub⟩ := envRep_noSubst_eq_none hrep hns
  unfold nbe.Engine.subst_list at h
  simp only [lift, bind_ok] at h
  obtain ⟨nd', hnd', h⟩ := bind_eq_ok h
  have hget := vec_index_usize_eq_d hnd'
  rw [cast_u32_usize_val] at hget
  rw [hnd] at hget; cases hget
  simp only [hsub, ↓reduceIte] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

private theorem lvlEval_eval_one_zero_iff {levels : Nat → Option level_ast.Univ} {l : U32} {u : Lvl}
    (h : LvlEval levels l u) : u (fun _ => 1) = 0 ↔ u = Lvl.zero := by
  induction h with
  | zero _ => simp [Lvl.zero]
  | param _ =>
    constructor
    · intro h1; simp [Lvl.param] at h1
    · intro h1; have := congrFun h1 (fun _ => 1); simp [Lvl.param, Lvl.zero] at this
  | succ _ _ _ =>
    constructor
    · intro h1; simp [Lvl.succ] at h1
    · intro h1; have := congrFun h1 (fun _ => 1); simp [Lvl.succ, Lvl.zero] at this
  | @max _ _ _ ua ub _ _ _ iha ihb =>
    constructor
    · intro h1
      simp only [Lvl.max, max_def] at h1
      have ha0 : ua (fun _ => 1) = 0 := by split at h1 <;> omega
      have hb0 : ub (fun _ => 1) = 0 := by split at h1 <;> omega
      rw [iha.mp ha0, ihb.mp hb0]; funext φ; simp [Lvl.max, Lvl.zero]
    · intro h1; rw [h1]; rfl
  | @imax _ _ _ ua ub _ _ _ _ ihb =>
    constructor
    · intro h1
      simp only [Lvl.imax] at h1
      split at h1
      · rename_i hb0
        rw [ihb.mp hb0]; funext φ; simp [Lvl.imax, Lvl.zero]
      · simp only [max_def] at h1; split at h1 <;> omega
    · intro h1; rw [h1]; rfl

theorem Inv.of_terms_level_eq_zero {W G Δ} {en : nbe.Engine} {n : U32} {d : DeclInfo}
    {np ni : Usize} {ctors : alloc.vec.Vec U32} {rec refl : Bool} {nst : Usize}
    {all : alloc.vec.Vec U32} {resLvl idx : U32} {b : Bool}
    (hinv : Inv W G Δ en)
    (hd : W.decl n = some d)
    (hkind : d.kind = .Inductive np ni ctors rec refl nst all resLvl idx)
    (h : universe.Terms.level_eq en.t resLvl 0#u32 = ok b) :
    ProjectionOwnerSort W n b := by
  unfold universe.Terms.level_eq term.Universes.level_eq at h
  obtain ⟨hreslt, hresSome⟩ := hinv.world.indResLevel n d np ni ctors rec refl nst all resLvl idx hd hkind
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hresSome
  have huEval : LvlEval (arenaCell en.t.u.levels) resLvl u := hinv.world.srcLevels.2.2 resLvl u hreslt hu
  have h0Eval : LvlEval (arenaCell en.t.u.levels) 0#u32 Lvl.zero :=
    .zero hinv.world.srcLevelArenaWF.zeroAt0
  refine ⟨d, np, ni, ctors, rec, refl, nst, all, resLvl, idx, u, hd, hkind, hu, ?_⟩
  cases b with
  | true =>
    have hu0 := verified_universe_equivalent_sound_lvlEval huEval h0Eval h
    simp [hu0, Lvl.zero]
  | false =>
    have hne := verified_universe_equivalent_zero_complete hinv.world.srcLevelArenaWF huEval h0Eval h (.inr rfl)
    simp only [Bool.false_eq_true, iff_false]
    intro h1
    exact hne ((lvlEval_eval_one_zero_iff huEval).mp h1)

/-! ### 4. View, Mask, Binder, Root-Of, Peel-Apps, and Reverse-Enumerate Helpers -/

theorem view_mask_zero_avoids {W G Δ} {en : nbe.Engine} {vw : nbe.View} {b : U32} {bits : U64}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hmask : nbe.View.mask vw b = ok bits) (hbit0 : (bits &&& 1#u64) = 0#u64) :
    Avoids W b 0 := by
  have hneAll : bits ≠ scope_backend.ALL_VARIABLES := by
    intro heq
    have h1 : (scope_backend.ALL_VARIABLES &&& 1#u64) = 0#u64 := heq ▸ hbit0
    have h2 : (scope_backend.ALL_VARIABLES &&& 1#u64).val = 1 := by
      unfold scope_backend.ALL_VARIABLES; decide
    have h3 : (scope_backend.ALL_VARIABLES &&& 1#u64).val = 0 := congrArg UScalar.val h1
    omega
  have htb0 : bits.val.testBit 0 = false := by
    have hv0 : (bits &&& 1#u64).val = 0 := congrArg UScalar.val hbit0
    have htbAnd : (bits &&& 1#u64).val.testBit 0 = false := by rw [hv0]; decide
    have hbitEq : (bits &&& 1#u64).val.testBit 0 = (bits.val.testBit 0 && (1#u64).val.testBit 0) := by
      simp only [UScalar.val_and, Nat.testBit_and]
    rw [hbitEq] at htbAnd
    have h1 : (1#u64).val.testBit 0 = true := by decide
    rw [h1, Bool.and_true] at htbAnd
    exact htbAnd
  have hiff := hinv.world.viewMask vw b bits hvw hmask hneAll 0
  by_contra hnot
  have htrue := (hiff.mpr hnot).2
  rw [htb0] at htrue
  exact Bool.false_ne_true htrue

theorem binds_unused_spec {W G Δ} {en en' : nbe.Engine} {p : nbe.V} {P : CVal} {res : Bool}
    (hinv : Inv W G Δ en) (hp : ReadsVal (EngineRd en) p P)
    (h : nbe.Engine.binds_unused en p = ok (res, en')) :
    en' = en ∧ (res = true → PiAvoids W P) := by
  unfold nbe.Engine.binds_unused at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec_d hvw hv1
  cases v1 with
  | Pi d env1 body =>
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, fun htrue => ?_⟩
    have h0 : (m &&& 1#u64) = 0#u64 := of_decide_eq_true htrue
    cases hp with
    | pi hv _ =>
      rw [hsv] at hv; cases hv
      exact view_mask_zero_avoids hinv hvw hm h0
    | neutral hv _ _ | lam hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
      rw [hsv] at hv; cases hv
  | LamType d env1 body =>
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, fun htrue => ?_⟩
    have h0 : (m &&& 1#u64) = 0#u64 := of_decide_eq_true htrue
    cases hp with
    | lamType hv _ _ =>
      rw [hsv] at hv; cases hv
      exact view_mask_zero_avoids hinv hvw hm h0
    | neutral hv _ _ | lam hv _ | pi hv _ | sort hv _ | nat hv _ | str hv | unused hv =>
      rw [hsv] at hv; cases hv
  | Neutral _ _ | Lam _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun hc => nomatch hc⟩

theorem pi_uses_binder_spec {W G Δ} {en en' : nbe.Engine} {pi : nbe.Pi} {uses : Bool}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.pi_uses_binder en pi = ok (uses, en')) :
    en' = en ∧
      match pi with
      | .Term _ _ b => uses = false → Avoids W b 0
      | .Closure _ _ b => uses = false → Avoids W b 0
      | .Value p => ∀ P, ReadsVal (EngineRd en) p P → uses = false → PiAvoids W P := by
  unfold nbe.Engine.pi_uses_binder at h
  cases pi with
  | Term d e b =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, fun hf => ?_⟩
    have h0 : (m &&& 1#u64) = 0#u64 := by simpa [bne_iff_ne] using hf
    exact view_mask_zero_avoids hinv hvw hm h0
  | Closure d e b =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, fun hf => ?_⟩
    have h0 : (m &&& 1#u64) = 0#u64 := by simpa [bne_iff_ne] using hf
    exact view_mask_zero_avoids hinv hvw hm h0
  | Value p =>
    obtain ⟨⟨bu, e1⟩, hbu, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have he1 : e1 = en := by
      unfold nbe.Engine.binds_unused at hbu
      obtain ⟨_, hvw, hbu⟩ := bind_eq_ok hbu
      simp only [hvw, bind_ok] at hbu
      obtain ⟨v1, _, hbu⟩ := bind_eq_ok hbu
      cases v1 with
      | Pi _ _ _ | LamType _ _ _ =>
        obtain ⟨_, _, hbu⟩ := bind_eq_ok hbu
        simp only [lift, bind_ok] at hbu
        exact (Prod.mk.inj (Result.ok_injective hbu)).2.symm
      | _ => exact (Prod.mk.inj (Result.ok_injective hbu)).2.symm
    refine ⟨he1, fun P hP hf => ?_⟩
    have hbuT : bu = true := by cases bu <;> simp_all
    exact (binds_unused_spec hinv hP hbu).2 hbuT

theorem view_root_of_spec_restrict {W G Δ} {en : nbe.Engine} {vw : nbe.View}
    {env1 root : nbe.EnvId} {σ : CEnv}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (h : nbe.View.root_of vw env1 = ok root) :
    EnvRep (EngineRd en) root (CEnv.mk σ.substOpt []) ∧
      G.handles.env root = .independent ∧
      (CEnv.mk σ.substOpt []).Restricts σ := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.root_of at h
  simp only [lift, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hget := vec_index_usize_eq_d hnd
  rw [hs, cast_u32_usize_val] at hget
  have hsubRead : (EngineRd en).SubstOptReads nd.subst σ.substOpt := by
    cases hrep with
    | root he _ _ hsr | cons he _ _ hsr _ _ | dense he _ _ _ hsr _ _ _ _
    | frame he _ _ _ _ hsr _ _ _ _ _ | chain he _ _ _ _ hsr _ _ _ _ _ _ _ =>
      unfold Rd.envAt at he; rw [hget] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he; exact hsr
  have hrestrict : (CEnv.mk σ.substOpt []).Restricts σ :=
    ⟨rfl, fun i a ha => by
      change Option.join (([] : List (Option CVal))[i]?) = some a at ha
      simp at ha⟩
  split at h
  · rename_i heq
    have hnone : nd.subst = nbe.NONE := by
      unfold nbe.NONE; exact heq
    cases Result.ok_injective h
    obtain ⟨⟨rn0, hrn0, hf0, hl0, hs0⟩, _⟩ := hinv.cache.substRoots
    have hσNone : σ.substOpt = none := by
      rcases hsubRead with ⟨_, heq0⟩ | ⟨hne, _⟩
      · exact heq0
      · exact absurd hnone hne
    rw [hσNone]
    refine ⟨.root hrn0 hf0 hl0 (.inl ⟨hs0, rfl⟩),
      hinv.cache.substRootsOrigin.1, hσNone ▸ hrestrict⟩
  · obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hgetSb := vec_index_usize_eq_d hsb
    rw [hs, cast_u32_usize_val] at hgetSb
    obtain ⟨_, hsrAll⟩ := hinv.cache.substRoots
    obtain ⟨rn, hrn, hf, hl, hsubEq⟩ := hsrAll nd.subst.val sb hgetSb
    have hsubEqU32 : rn.subst = nd.subst := UScalar.eq_of_val_eq hsubEq
    exact ⟨.root hrn hf hl (hsubEqU32.symm ▸ hsubRead),
      hinv.cache.substRootsOrigin.2 nd.subst.val sb hgetSb, hrestrict⟩

theorem infer_compound_loop1_loop0_eq
    {self : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {first_f first_a head : U32}
    {hp : scope_backend.PackedNode} {args : Slice U32} {head_env : nbe.EnvId}
    {args_len : Usize} {t : nbe.Ty} {idx : Usize} {i : U32}
    {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta}
    {e3 : env.Environment} {c2 : synthetic.Context} :
    ∀ {iter : core.ops.range.Range Usize} {function : U32} {en' : nbe.Engine} {e' : U32},
      nbe.Engine.infer_compound_loop1_loop0 iter self check1 env1 e p first_f first_a head hp
        args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 =
        ok (en', e') →
      en' = self := by
  partial_induct nbe.Engine.infer_compound_loop1_loop0
  intro loop ih iter function en' e' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => exact (Prod.mk.inj (Result.ok_injective h)).1.symm
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      exact ih h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

/-- `AppChain W head args e` means `e` is `head` applied to `args` in left-to-right order. -/
inductive AppChain (W : World) : U32 → List U32 → U32 → Prop where
  | nil {e} : AppChain W e [] e
  | snoc {head args f a e} :
      AppChain W head args f → W.node e = some (.App f a) →
      AppChain W head (args ++ [a]) e

theorem AppChain.nil_eq {W : World} {h e : U32} (hc : AppChain W h [] e) : h = e := by
  generalize hxs : ([] : List U32) = xs at hc
  cases hc with
  | nil => rfl
  | snoc _ _ => exact absurd hxs (by simp)

theorem AppChain.uncons {W : World} {h a e : U32} {rest : List U32}
    (hc : AppChain W h (a :: rest) e) :
    ∃ e1, W.node e1 = some (.App h a) ∧ AppChain W e1 rest e := by
  generalize hxs : a :: rest = xs at hc
  induction hc generalizing a rest with
  | nil => cases hxs
  | snoc hprev hnd ih =>
    rename_i args f b e0
    cases args with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      cases hprev.nil_eq
      exact ⟨e0, hnd, .nil⟩
    | cons a0 args0 =>
      simp only [List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      obtain ⟨e1, hnd1, hrest⟩ := ih rfl
      exact ⟨e1, hnd1, .snoc hrest hnd⟩

theorem AppChain.hasFree {W : World} {h e : U32} {args : List U32}
    (hc : AppChain W h args e) :
    (HasFree W h → HasFree W e) ∧ (∀ a ∈ args, HasFree W a → HasFree W e) := by
  induction hc with
  | nil => exact ⟨id, fun _ hm => nomatch hm⟩
  | snoc _ hnd ih =>
    refine ⟨fun hh => .appL hnd (ih.1 hh), fun x hx hfx => ?_⟩
    rcases List.mem_append.mp hx with hL | hR
    · exact .appL hnd (ih.2 x hL hfx)
    · rw [List.mem_singleton] at hR; subst hR
      exact .appR hnd hfx

theorem AppChain.of_peelApps {W : World} {e head : U32} {args : List U32}
    (h : PeelApps W e head args) : AppChain W head args.reverse e := by
  induction h with
  | refl _ => exact .nil
  | step hnd _ ih => rw [List.reverse_cons]; exact .snoc ih hnd

theorem view_peel_apps_from_appChain {W G Δ} {en : nbe.Engine} {vw : nbe.View}
    {e head : U32} {n : Usize} {p : scope_backend.PackedNode}
    {buf buf1 : Array U32 16#usize} {spill spill1 : alloc.vec.Vec U32}
    {args : Slice U32}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hspNil : spill.val = []) (hn : n.val ≤ 16)
    (h : nbe.View.peel_apps_from vw e n buf spill = ok ((head, p, args), (buf1, spill1))) :
    ∃ extra : List U32,
      args.val = buf.val.take n.val ++ extra ∧
      AppChain W head extra.reverse e ∧
      nbe.View.impl.packed vw head = ok p ∧
      p.kind ≠ .App ∧
      (∃ nd, W.node head = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  have hpacked : ∀ x pn, nbe.View.impl.packed vw x = ok pn →
      ∃ nd, W.node x = some nd ∧
        (pn.kind = .App → nd = .App pn.a pn.b) ∧
        (pn.kind ≠ .App → ∀ f a, nd ≠ .App f a) := by
    intro x pn hpn
    obtain ⟨nd, hnd, hB, hF, hS, hC, hA, hL, hP, hLt, hPr, hN, hSt⟩ :=
      hinv.world.packed vw x pn hvw hpn
    refine ⟨nd, hnd, hA, fun hne f a hApp => ?_⟩
    cases hk : pn.kind with
    | App => exact hne hk
    | Bound => rw [hB hk] at hApp; cases hApp
    | Free => rw [hF hk] at hApp; cases hApp
    | «Sort» => rw [hS hk] at hApp; cases hApp
    | Const => obtain ⟨_, hEq, -⟩ := hC hk; rw [hEq] at hApp; cases hApp
    | Lam => rw [hL hk] at hApp; cases hApp
    | Pi => rw [hP hk] at hApp; cases hApp
    | Let => obtain ⟨_, _, hEq, -⟩ := hLt hk; rw [hEq] at hApp; cases hApp
    | Proj => obtain ⟨_, _, hEq, -⟩ := hPr hk; rw [hEq] at hApp; cases hApp
    | Nat => obtain ⟨_, hEq, -⟩ := hN hk; rw [hEq] at hApp; cases hApp
    | Str => obtain ⟨_, hEq, -⟩ := hSt hk; rw [hEq] at hApp; cases hApp
  obtain ⟨extra, hargs, hpeel, hheadP, hneApp, hheadNd⟩ :=
    view_peel_apps_from_spec hpacked hspNil hn h
  exact ⟨extra, hargs, AppChain.of_peelApps hpeel, hheadP, hneApp, hheadNd⟩

end Layered.Nbe.Physical
