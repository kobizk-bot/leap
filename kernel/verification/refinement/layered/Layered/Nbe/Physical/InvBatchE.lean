import Layered.Nbe.Physical.InvBatchD
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.KeyEnvFrames

/-!
# Batch E Auxiliary Helpers (`InvBatchE`)

Outside-`Core` specifications and `Inv`/`EnginePost` preservation lemmas for the 36 Batch E
conversion components (plus standalone `conv_loop`):
1. Field-update helpers (`Inv.withProbe`, `Inv.withAborted`, `Inv.withDepth`, `Inv.withD`,
   `Inv.setEqual`, `Inv.setUnequal`, `Inv.setIncongruent`, `Inv.setSignature`).
2. `record_congruence_spec`, `conv_loop_spec`, `is_equal_spec`.
3. `charge_probe_spec`, `guarded_spec`.
4. `Inv.of_same_head`, `env_agree_spec`, `Inv.of_same_closure`.
5. `Inv.of_absent_arguments`, `Inv.of_param_levels`.
6. `view_is_type_spec`, `view_is_type_or_literal_spec`, `view_nat_zero_spec`,
   `view_has_nat_predecessor_spec`, `Inv.of_nat_predecessor`.
7. `Derives` reflexivity / spine / congruence helpers.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
  Leap.Refinement.Terms Leap.EndStatement

namespace Layered.Nbe.Physical

private theorem vec_index_usize_get {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp
  · simp at h

private theorem i32_bv_toNat {k : I32} (hk : 0 ≤ k.val) :
    k.bv.toNat = k.val.toNat := by
  have h := BitVec.toNat_toInt_of_sle (x := k.bv)
    (BitVec.sle_iff_toInt_le.mpr (by simpa only [BitVec.toInt_zero, IScalar.bv_toInt_eq] using hk))
  simpa only [IScalar.bv_toInt_eq] using h.symm

private theorem u64_shiftRight_i32_val {m r : U64} {k : I32} (hge : 0 ≤ k.val)
    (hlt : k.val < 64) (h : lift (UScalar.wrapping_shr_IScalar m k) = ok r) :
    r.val = m.val >>> k.val.toNat := by
  rw [← Result.ok_injective h]
  change (UScalar.wrapping_shr_IScalar m k).bv.toNat = _
  rw [UScalar.wrapping_shr_IScalar_bv_eq, i32_bv_toNat hge]
  have hmod : k.val.toNat % 64 = k.val.toNat := Nat.mod_eq_of_lt (by omega)
  change (m.bv >>> (k.val.toNat % 64)).toNat = _
  rw [hmod, BitVec.toNat_ushiftRight]
  rfl

private theorem u64_shiftLeft_i32_val (k : I32) (hge : 0 ≤ k.val) (hlt : k.val < 64) :
    (UScalar.wrapping_shl_IScalar 1#u64 k).val = (1 <<< k.val.toNat) % 2 ^ 64 := by
  change (UScalar.wrapping_shl_IScalar 1#u64 k).bv.toNat = _
  rw [UScalar.wrapping_shl_IScalar_bv_eq, i32_bv_toNat hge]
  have hmod : k.val.toNat % 64 = k.val.toNat := Nat.mod_eq_of_lt (by omega)
  change (((1#u64).bv) <<< (k.val.toNat % 64)).toNat = _
  rw [hmod, BitVec.toNat_shiftLeft]
  rfl

private theorem i32_add_val {a b r : I32} (h : lift (I32.wrapping_add a b) = ok r)
    (hge : 0 ≤ a.val + b.val) (hlt : a.val + b.val ≤ 64) : r.val = a.val + b.val := by
  rw [← Result.ok_injective h]
  rw [I32.wrapping_add_val_eq]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i32_sub_val {a b r : I32} (h : lift (I32.wrapping_sub a b) = ok r)
    (hge : 0 ≤ a.val - b.val) (hlt : a.val - b.val ≤ 64) : r.val = a.val - b.val := by
  rw [← Result.ok_injective h]
  rw [I32.wrapping_sub_val_eq]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ### 1. Pure Field-Update Helpers (`probe`, `aborted`, `depth`, `d`) -/

theorem Inv.withProbe {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) (p : Option U32) :
    EnginePost W G Δ en { en with probe := p } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with probe := p }) :=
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

theorem Inv.withAborted {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) (ab : Bool) :
    EnginePost W G Δ en { en with aborted := ab } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with aborted := ab }) :=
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

theorem Inv.withProbeAborted {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en)
    (p : Option U32) (ab : Bool) :
    EnginePost W G Δ en { en with probe := p, aborted := ab } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with probe := p, aborted := ab }) :=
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

theorem Inv.withDepth {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) (dp : U32) :
    EnginePost W G Δ en { en with depth := dp } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with depth := dp }) :=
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

theorem Inv.withD {W G Δ} {en : nbe.Engine} (hinv : Inv W G Δ en) (d' : U32) :
    Inv W G Δ { en with d := d' } := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with d := d' }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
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

/-! ### 2. `s.equal`, `s.unequal`, `s.incongruent`, `s.signatures` Updates -/

theorem array2_index_usize_get {α : Type} {a : Array α 2#usize} {i : Usize} {x : α}
    (h : Array.index_usize a i = ok x) :
    i.val < 2 ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by
    unfold Array.index_usize at h
    by_contra hge
    have hnone : a.val[i.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    change (match a.val[i.val]? with | none => fail _ | some x => ok x) = ok x at h
    rw [hnone] at h; simp at h
  have hsp := Array.index_usize_spec a i hlt
  rw [h, WP.spec_ok] at hsp
  have hlen : a.val.length = 2 := a.property
  exact ⟨by omega, by rw [List.getElem?_eq_getElem hlt, hsp]⟩

theorem array2_index_mut_usize_spec {α : Type} {a : Array α 2#usize} {i : Usize} {x : α}
    {back : α → Array α 2#usize}
    (h : Array.index_mut_usize a i = ok (x, back)) :
    i.val < 2 ∧ a.val[i.val]? = some x ∧
    ∀ (y : α) (j : Nat),
      (back y).val[j]? = if j = i.val then some y else a.val[j]? := by
  have hlt : i.val < a.val.length := by
    unfold Array.index_mut_usize Array.index_usize at h
    by_contra hge
    have hnone : a.val[i.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    simp [hnone] at h
  have hsp := Array.index_mut_usize_spec a i hlt
  rw [h, WP.spec_ok] at hsp
  have hget : a.val[i.val]? = some x := by
    rw [List.getElem?_eq_getElem hlt, hsp.1]
  have hlen : a.val.length = 2 := a.property
  refine ⟨by omega, hget, fun y j => ?_⟩
  rw [hsp.2]
  by_cases hj : j = i.val
  · subst hj
    simp only [↓reduceIte, Array.set_val_eq]
    exact List.getElem?_set_self hlt
  · simp only [hj, ↓reduceIte, Array.set_val_eq]
    exact List.getElem?_set_ne (Ne.symm hj)

private theorem pair_insert_clearable {tables : Array (table.Table Unit) 2#usize}
    {eager : Usize} {tbl tbl' : table.Table Unit}
    {back : table.Table Unit → Array (table.Table Unit) 2#usize} {key : U64}
    (hc0 : TableClearable tables.val[0]) (hc1 : TableClearable tables.val[1])
    (live : key ≠ core.num.U64.MAX)
    (hidx : Array.index_mut_usize tables eager = ok (tbl, back))
    (ht' : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key () = ok tbl') :
    TableClearable (back tbl').val[0] ∧ TableClearable (back tbl').val[1] := by
  obtain ⟨hlt, hget, hback⟩ := array2_index_mut_usize_spec hidx
  have hclTbl : TableClearable tbl := by
    have heq01 : eager.val = 0 ∨ eager.val = 1 := by omega
    rcases heq01 with h0 | h1
    · rw [h0] at hget
      have hlen : 0 < tables.val.length := by simp [tables.property]
      rw [List.getElem?_eq_getElem hlen] at hget
      cases hget; exact hc0
    · rw [h1] at hget
      have hlen : 1 < tables.val.length := by simp [tables.property]
      rw [List.getElem?_eq_getElem hlen] at hget
      cases hget; exact hc1
  have hclTbl' : TableClearable tbl' := hclTbl.insert
    live ht'
  have hclEq0 : TableClearable (back tbl').val[0] := by
    have hlen : (back tbl').val.length = 2 := (back tbl').property
    have h0 := hback tbl' 0
    rw [List.getElem?_eq_getElem (by omega)] at h0
    by_cases he : 0 = eager.val
    · rw [ite_eq_left he] at h0; rw [Option.some.inj h0]; exact hclTbl'
    · rw [ite_eq_right he] at h0
      rw [List.getElem?_eq_getElem (by simp [tables.property])] at h0
      rw [Option.some.inj h0]; exact hc0
  have hclEq1 : TableClearable (back tbl').val[1] := by
    have hlen : (back tbl').val.length = 2 := (back tbl').property
    have h1 := hback tbl' 1
    rw [List.getElem?_eq_getElem (by omega)] at h1
    by_cases he : 1 = eager.val
    · rw [ite_eq_left he] at h1; rw [Option.some.inj h1]; exact hclTbl'
    · rw [ite_eq_right he] at h1
      rw [List.getElem?_eq_getElem (by simp [tables.property])] at h1
      rw [Option.some.inj h1]; exact hc1
  exact ⟨hclEq0, hclEq1⟩

theorem Inv.setEqual {W G Δ} {en : nbe.Engine}
    {eager : Usize} {tbl tbl' : table.Table Unit}
    {back : table.Table Unit → Array (table.Table Unit) 2#usize}
    {key : U64} {x y : nbe.V} {a b : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hidx : Array.index_mut_usize en.s.equal eager = ok (tbl, back))
    (ht' : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key () = ok tbl')
    (hkVal : key.val = x.val * 2 ^ 32 + y.val)
    (hxR : ReadsVal (EngineRd en) x a) (hyR : ReadsVal (EngineRd en) y b)
    (hev : ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b) :
    EnginePost W G Δ en { en with s := { en.s with equal := back tbl' } } G := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { en with s := { en.s with equal := back tbl' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hclEq0, hclEq1⟩ := pair_insert_clearable
    hinv.clearable.equal0 hinv.clearable.equal1 (table_key_pair_live hkVal (.inl (val_read_lt_max hinv.clearable hxR))) hidx ht'
  obtain ⟨_, hget, hback⟩ := array2_index_mut_usize_spec hidx
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with equal := back tbl' } }) :=
    hinv.cache.setEqual fun idx t0 ht0 k0 u hk0 => by
      rw [hback tbl' idx] at ht0
      by_cases hi : idx = eager.val
      · simp only [hi, ↓reduceIte] at ht0; cases ht0
        rcases table_insert_has ht' hk0 with ⟨rfl, rfl⟩ | hold
        · exact ⟨x, y, a, b, hkVal, hxR, hyR, hev⟩
        · exact hinv.cache.equal eager.val tbl hget k0 u hold
      · simp only [hi, ↓reduceIte] at ht0
        exact hinv.cache.equal idx t0 ht0 k0 u hk0
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with equal0 := hclEq0, equal1 := hclEq1 }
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
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setUnequal {W G Δ} {en : nbe.Engine}
    {eager : Usize} {tbl tbl' : table.Table Unit}
    {back : table.Table Unit → Array (table.Table Unit) 2#usize}
    {key : U64}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (live : key ≠ core.num.U64.MAX)
    (hidx : Array.index_mut_usize en.s.unequal eager = ok (tbl, back))
    (ht' : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key () = ok tbl') :
    EnginePost W G Δ en { en with s := { en.s with unequal := back tbl' } } G := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { en with s := { en.s with unequal := back tbl' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hclUn0, hclUn1⟩ := pair_insert_clearable
    hinv.clearable.unequal0 hinv.clearable.unequal1 live hidx ht'
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with unequal := back tbl' } }) :=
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
      clearable := { hinv.clearable with unequal0 := hclUn0, unequal1 := hclUn1 }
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
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setIncongruent {W G Δ} {en : nbe.Engine}
    {eager : Usize} {tbl tbl' : table.Table Unit}
    {back : table.Table Unit → Array (table.Table Unit) 2#usize}
    {key : U64}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (live : key ≠ core.num.U64.MAX)
    (hidx : Array.index_mut_usize en.s.incongruent eager = ok (tbl, back))
    (ht' : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key () = ok tbl') :
    EnginePost W G Δ en { en with s := { en.s with incongruent := back tbl' } } G := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { en with s := { en.s with incongruent := back tbl' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hclInc0, hclInc1⟩ := pair_insert_clearable
    hinv.clearable.incongruent0 hinv.clearable.incongruent1 live hidx ht'
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with incongruent := back tbl' } }) :=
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
      clearable := { hinv.clearable with incongruent0 := hclInc0, incongruent1 := hclInc1 }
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
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setSignature {W G Δ} {en : nbe.Engine}
    {hm : std.collections.hash.map.HashMap U32 nbe.Signature rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o : Option nbe.Signature} {n : U32} {sig : nbe.Signature}
    (hinv : Inv W G Δ en)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en.s.signatures n sig = ok (o, hm))
    (hprops : ∀ i : Nat, i < 64 → sig.argument_props.val.testBit i = true →
      Evidence W G.locals .independent (.sigArg n i))
    (habs : ∀ i : Nat, i < 64 → sig.absent.val.testBit i = true → AbsentArg W n i) :
    EnginePost W G Δ en { en with s := { en.s with signatures := hm } } G := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { en with s := { en.s with signatures := hm } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with signatures := hm } }) :=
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
        { localIds := fun ctx idx ty val v hmem => by
            obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl, hgl, hGv⟩ :=
              hinv.extra.localIds ctx idx ty val v hmem
            exact ⟨lid, info, T, hx.locals _ _ hinf, h1, h2, h3, hx.vals v _ hsv,
              hT.mono hx, hcl, hgl, hGv⟩
          localsBacked := fun c i l hl => by
            obtain ⟨lid, info, hlid, hinf, hidx, hty, hval, hsv, hhd⟩ :=
              hinv.extra.localsBacked c i l hl
            exact ⟨lid, info, hlid, hx.locals _ _ hinf, hidx, hty.mono hx, hval,
              hx.vals info.head _ hsv, hhd⟩
          localValues := fun idx v hv => by
            obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := hinv.extra.localValues idx v hv
            exact ⟨lid, l, hgl, hidx, hr.mono hx, hcl, hGv⟩
          openLocals := hinv.extra.openLocals
          native := hinv.extra.native
          rules := fun n0 rhs l0 v hmem => by
            obtain ⟨d, us, σ₀, a, hd, hl, hlen, hroot, ha, hcl, hGv, hev⟩ :=
              hinv.extra.rules n0 rhs l0 v hmem
            exact ⟨d, us, σ₀, a, hd, hx.lvls hl, hlen, hroot, ha.mono hx, hcl, hGv, hev⟩
          strSupported := hinv.extra.strSupported
          valsStr := hinv.extra.valsStr
          localInferClearable := hinv.extra.localInferClearable
          localInfer := fun k tv hk => by
            obtain ⟨root, e, σ, τ, hkVal, hrep, hτ, hsc, hu, hev⟩ :=
              hinv.extra.localInfer k tv hk
            exact ⟨root, e, σ, τ, hkVal, hrep.mono hx, hτ.mono hx, hsc, hu, hev⟩
          constInfer := fun k ent hk => by
            obtain ⟨sub, e, n0, us, ls, f, d, τ, hkVal, hnd, hargs, hsub, hlvls, hsrc, hd, hlen,
              hτ, hcl, hGv, hct, hchk⟩ := hinv.extra.constInfer k ent hk
            exact ⟨sub, e, n0, us, ls, f, d, τ, hkVal, hnd, hargs, hx.subst hsub, hx.lvls hlvls,
              fun h0 => (hsrc h0).mono hx, hd, hlen, hτ.mono hx, hcl, hGv, hct, hchk⟩
          closed := fun v hv => by
            obtain ⟨a0, ha0, hcl0⟩ := hinv.extra.closed v hv
            exact ⟨a0, ha0.mono hx, hcl0⟩
          unused0 := ⟨hx.vals _ _ hinv.extra.unused0.1, hinv.extra.unused0.2⟩
          signatures := fun n' sig' hmem => by
            rcases hashmap_insert_mem_u32 hins n' sig' hmem with ⟨rfl, rfl⟩ | hold
            · exact ⟨hprops, habs⟩
            · exact hinv.extra.signatures n' sig' hold
          scopeStore := hinv.extra.scopeStore.of_eq } }

/-! ### 3. `record_congruence`, `conv_loop`, and `s.equal` Lookup -/

private theorem equal_hit {W G Δ} {en : nbe.Engine} {eager : Usize} {key : U64}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.is_equal en eager key = ok true) :
    EqualEntry W (EngineRd en) G key := by
  have base {tbl u} (idx : Array.index_usize en.s.equal eager = ok tbl)
      (hit : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key = ok (some u)) :
      EqualEntry W (EngineRd en) G key :=
    hinv.cache.equal eager.val tbl (array2_index_usize_get idx).2 key u (table_get_has' hit)
  unfold nbe.region.Engine.is_equal at get
  split at get
  · obtain ⟨tbl, idx, get⟩ := bind_eq_ok get
    obtain ⟨o, hit, get⟩ := bind_eq_ok get
    cases o with
    | none => cases Result.ok_injective get
    | some u => exact base idx hit
  · rename_i f active
    have scratch {tbl u} (idx : Array.index_usize f.scratch.equal eager = ok tbl)
        (hit : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key = ok (some u)) :
        EqualEntry W (EngineRd en) G key :=
      (hinv.intern f active).equal eager.val tbl (array2_index_usize_get idx).2 key u (table_get_has' hit)
    simp only [lift, bind_ok] at get
    split at get
    · obtain ⟨tbl, idx, get⟩ := bind_eq_ok get
      obtain ⟨o, hit, get⟩ := bind_eq_ok get
      cases o with
      | none => cases Result.ok_injective get
      | some u => exact scratch idx hit
    split at get
    · obtain ⟨tbl, idx, get⟩ := bind_eq_ok get
      obtain ⟨o, hit, get⟩ := bind_eq_ok get
      cases o with
      | none => cases Result.ok_injective get
      | some u => exact scratch idx hit
    obtain ⟨tbl, idx, get⟩ := bind_eq_ok get
    obtain ⟨o, hit, get⟩ := bind_eq_ok get
    cases o with
    | some u => exact scratch idx hit
    | none =>
      simp only [core.option.Option.is_some] at get
      obtain ⟨tbl, idx, get⟩ := bind_eq_ok get
      obtain ⟨o, hit, get⟩ := bind_eq_ok get
      cases o with
      | none => cases Result.ok_injective get
      | some u => exact base idx hit

theorem is_equal_spec {W G Δ} {en : nbe.Engine}
    {eager : Usize} {key : U64} {x y : nbe.V} {a b : CVal}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.is_equal en eager key = ok true)
    (hkVal : key.val = x.val * 2 ^ 32 + y.val)
    (hx : ReadsVal (EngineRd en) x a) (hy : ReadsVal (EngineRd en) y b) :
    ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b := by
  obtain ⟨x0, y0, a0, b0, hk0, hx0, hy0, hev⟩ := equal_hit hinv get
  have hpack := pack_inj (hk0.symm.trans hkVal)
  have hxEq : x0 = x := hpack.1
  have hyEq : y0 = y := hpack.2
  subst hxEq; subst hyEq
  have haEq : a0 = a := Reads.functional hx0 hx
  have hbEq : b0 = b := Reads.functional hy0 hy
  subst haEq; subst hbEq
  exact hev

theorem conv_evidence_comm {W : World} {T : LocalTable} {Δ : Ctx} {ox oy : LocalOrigin} {a b : CVal}
    (hox : ox.Allows Δ) (hoy : oy.Allows Δ)
    (h : ConversionEvidence W T (ox.join oy) a b) :
    ConversionEvidence W T (oy.join ox) b a := by
  intro Δ' hc hallow
  have h1 : (ox.join oy).Allows Δ' := by
    have hsplit := LocalOrigin.join_allows_refines hoy hox
    exact (LocalOrigin.join_allows_refines (hsplit.2.2 Δ' hallow) (hsplit.2.1 Δ' hallow)).1
  rcases h Δ' hc h1 with h12 | h21
  · exact .inr h12
  · exact .inl h21

theorem pack_ordered_spec {x y : nbe.V} {b : Bool} {key : U64}
    (hb : core.cmp.PartialOrd.lt.trait_default nbe.V.Insts.CoreCmpPartialOrdV x y = ok b)
    (hk : (if b then table.pack x y else table.pack y x) = ok key) :
    (b = true ∧ key.val = x.val * 2 ^ 32 + y.val) ∨
    (b = false ∧ key.val = y.val * 2 ^ 32 + x.val) := by
  cases b with
  | true =>
    simp only [↓reduceIte] at hk
    exact .inl ⟨rfl, pack_val hk⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    exact .inr ⟨rfl, pack_val hk⟩

theorem record_congruence_spec {W G Δ} {en : nbe.Engine}
    {eager : Usize} {key : U64} {eq dec : Bool} {s' : nbe.Store}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (live : key ≠ core.num.U64.MAX)
    (h : nbe.Store.record_congruence en.s eager key eq dec = ok s')
    (heq : eq = true →
      ∃ (x y : nbe.V) (a b : CVal), key.val = x.val * 2 ^ 32 + y.val ∧
        ReadsVal (EngineRd en) x a ∧ ReadsVal (EngineRd en) y b ∧
        ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b) :
    EnginePost W G Δ en { en with s := s' } G := by
  unfold nbe.Store.record_congruence at h
  cases eq with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨t, back⟩, hidx, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨x, y, a, b, hkVal, hx, hy, hev⟩ := heq rfl
    exact Inv.setEqual hinv idle hidx ht1 hkVal hx hy hev
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases dec with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨t, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact Inv.setIncongruent hinv idle live hidx ht1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact EnginePost.refl hinv

private theorem Inv.scratchEqual {W G Δ} {en : nbe.Engine} {f : nbe.region.RegionFrame}
    {eager : Usize} {tbl tbl' : table.Table Unit}
    {back : table.Table Unit → Array (table.Table Unit) 2#usize} {key : U64}
    (hinv : Inv W G Δ en) (active : en.region = some f)
    (idx : Array.index_mut_usize f.scratch.equal eager = ok (tbl, back))
    (insert : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault tbl key () = ok tbl')
    (entry : EqualEntry W (EngineRd en) G key) :
    EnginePost W G Δ en
      { en with region := some { f with scratch := { f.scratch with equal := back tbl' } } } G := by
  apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
  intro g hg
  cases hg
  have valid := hinv.intern f active
  have live : key ≠ core.num.U64.MAX := by
    obtain ⟨_, _, _, _, k, x, _⟩ := entry
    exact table_key_pair_live k (.inl (val_read_lt_max hinv.clearable x))
  obtain ⟨zero, one⟩ := pair_insert_clearable valid.ready.equal0 valid.ready.equal1 live idx insert
  refine { valid with
    ready := { valid.ready with equal0 := zero, equal1 := one }
    equal := ?_ }
  obtain ⟨_, read, update⟩ := array2_index_mut_usize_spec idx
  intro i t atIndex k u mem
  rw [update tbl' i] at atIndex
  split at atIndex
  · cases atIndex
    rcases table_insert_has insert mem with ⟨rfl, rfl⟩ | keep
    · exact entry
    · exact valid.equal _ _ read _ _ keep
  · exact valid.equal _ _ atIndex _ _ mem

theorem Inv.insertVerdict {W G Δ} {en out : nbe.Engine} {eager : Usize} {key : U64} {verdict : Bool}
    (hinv : Inv W G Δ en) (live : key ≠ core.num.U64.MAX)
    (positive : verdict = true → EqualEntry W (EngineRd en) G key)
    (call : nbe.region.Engine.insert_conv_verdict en eager key verdict = ok out) :
    EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_conv_verdict at call
  split at call
  · split at call <;>
      obtain ⟨⟨_, _⟩, idx, call⟩ := bind_eq_ok call <;>
      obtain ⟨_, insert, call⟩ := bind_eq_ok call <;>
      cases Result.ok_injective call
    · obtain ⟨_, _, _, _, k, x, y, ev⟩ := positive (by assumption)
      exact hinv.setEqual (by assumption) idx insert k x y ev
    · exact hinv.setUnequal (by assumption) live idx insert
  · rename_i f active
    split at call
    · obtain ⟨⟨_, _⟩, idx, call⟩ := bind_eq_ok call
      obtain ⟨_, insert, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact hinv.scratchEqual active idx insert (positive (by assumption))
    · obtain ⟨⟨_, _⟩, idx, call⟩ := bind_eq_ok call
      obtain ⟨_, insert, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
      intro g hg
      cases hg
      have valid := hinv.intern f active
      obtain ⟨zero, one⟩ := pair_insert_clearable valid.ready.unequal0 valid.ready.unequal1 live idx insert
      exact { valid with ready := { valid.ready with unequal0 := zero, unequal1 := one } }

theorem record_congruence_region_spec {W G Δ} {en out : nbe.Engine}
    {eager : Usize} {key : U64} {eq dec : Bool}
    (hinv : Inv W G Δ en) (live : key ≠ core.num.U64.MAX)
    (h : nbe.region.Engine.record_congruence_region en eager key eq dec = ok out)
    (positive : eq = true → EqualEntry W (EngineRd en) G key) :
    EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.record_congruence_region at h
  split at h
  · obtain ⟨_, write, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact record_congruence_spec hinv (by assumption) live write positive
  · rename_i f active
    split at h
    · obtain ⟨⟨_, _⟩, idx, h⟩ := bind_eq_ok h
      obtain ⟨_, insert, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hinv.scratchEqual active idx insert (positive (by assumption))
    · split at h
      · obtain ⟨⟨_, _⟩, idx, h⟩ := bind_eq_ok h
        obtain ⟨_, insert, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
        intro g hg
        cases hg
        have valid := hinv.intern f active
        obtain ⟨zero, one⟩ := pair_insert_clearable valid.ready.incongruent0 valid.ready.incongruent1 live idx insert
        exact { valid with ready := { valid.ready with incongruent0 := zero, incongruent1 := one } }
      · cases Result.ok_injective h
        exact .refl hinv

theorem conv_loop_spec {W G Δ} {eager : Usize} {verdict : Bool} :
    ∀ {iter : smallvec.IntoIter (Array U64 4#usize) U64} {en en' : nbe.Engine},
      Inv W G Δ en →
      (∀ key ∈ iter.remaining, key ≠ core.num.U64.MAX) →
      (verdict = true → ∀ key ∈ iter.remaining,
        ∃ (x y : nbe.V) (a b : CVal), key.val = x.val * 2 ^ 32 + y.val ∧
          ReadsVal (EngineRd en) x a ∧ ReadsVal (EngineRd en) y b ∧
          ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b) →
      nbe.Engine.conv_loop iter en eager verdict = ok en' →
      EnginePost W G Δ en en' G := by
  have hP : ∀ (iter : smallvec.IntoIter (Array U64 4#usize) U64) (en en' : nbe.Engine),
      nbe.Engine.conv_loop iter en eager verdict = ok en' →
      Inv W G Δ en →
      (∀ key ∈ iter.remaining, key ≠ core.num.U64.MAX) →
      (verdict = true → ∀ key ∈ iter.remaining,
        ∃ (x y : nbe.V) (a b : CVal), key.val = x.val * 2 ^ 32 + y.val ∧
          ReadsVal (EngineRd en) x a ∧ ReadsVal (EngineRd en) y b ∧
          ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b) →
      EnginePost W G Δ en en' G := by
    partial_induct nbe.Engine.conv_loop
    · intro loop ih iter en en' h hinv live hkeys
      dsimp only at h
      obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
      unfold smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
      cases hrem : iter.remaining with
      | nil =>
        rw [hrem] at hnext
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases Result.ok_injective h
        exact EnginePost.refl hinv
      | cons key rest =>
        rw [hrem] at hnext
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        have keyLive : key ≠ core.num.U64.MAX := live key (by rw [hrem]; exact List.mem_cons_self)
        have tailLive : ∀ k ∈ rest, k ≠ core.num.U64.MAX := fun k hk =>
          live k (by rw [hrem]; exact List.mem_cons_of_mem _ hk)
        obtain ⟨_, write, h⟩ := bind_eq_ok h
        have post := hinv.insertVerdict keyLive
          (fun yes => hkeys yes key (by rw [hrem]; exact List.mem_cons_self)) write
        exact post.trans (ih ⟨rest⟩ _ en' h post.inv tailLive (fun yes k mem =>
          EqualEntry.mono (hkeys yes k (by rw [hrem]; exact List.mem_cons_of_mem _ mem)) post.ext post.ghost))
  intro iter en en' hinv live hkeys h
  exact hP iter en en' h hinv live hkeys

/-! ### 4. `charge_probe` and `guarded` -/

theorem charge_probe_step_spec {W G Δ} {en en' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.charge_probe en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, en1⟩, hhb, h⟩ := bind_eq_ok h
  have hp1 := Inv.of_heartbeat hinv hhb
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hp1
  | Ok _ =>
    change (match en1.probe with
      | none => ok (core.result.Result.Ok (), en1)
      | some left => _) = ok (r, en') at h
    cases hp : en1.probe with
    | none =>
      rw [hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hp1
    | some left =>
      rw [hp] at h
      by_cases h0 : left = 0#u32
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨d, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨f, en2⟩, hf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hpa := hp1.trans (hp1.inv.withProbeAborted (some 0#u32) true)
        exact hpa.trans (EnginePost.of_fail hpa.inv hf)
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨i, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hp1.trans (hp1.inv.withProbe (some i))

theorem guarded_step_spec {T T2 : Type}
    {inst : core.ops.function.FnOnce T2 nbe.Engine ((core.result.Result T nbe.Fail) × nbe.Engine)}
    {W G Δ} {en en' : nbe.Engine} {f : T2} {r : core.result.Result T nbe.Fail}
    {P : Ghost → nbe.Engine → T → Prop}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.guarded inst en f = ok (r, en'))
    (hf : ∀ {dp : U32} {r1 : core.result.Result T nbe.Fail} {en1 : nbe.Engine},
      inst.call_once f { en with depth := dp } = ok (r1, en1) →
      ∃ G', EnginePost W G Δ { en with depth := dp } en1 G' ∧
        (∀ val, r1 = .Ok val → P G' en1 val) ∧ (∀ e, r1 = .Err e → FailureIn W G' Δ en1 e))
    (hPdepth : ∀ G' en1 val dp', P G' en1 val → P G' { en1 with depth := dp' } val) :
    ∃ G', EnginePost W G Δ en en' G' ∧ (∀ val, r = .Ok val → P G' en' val) ∧
      (∀ e, r = .Err e → FailureIn W G' Δ en' e) := by
  unfold nbe.Engine.guarded at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  by_cases hgt : i > en.depth_limit
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨f1, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hp0 := hinv.withDepth i1
    exact ⟨G, hp0.trans (EnginePost.of_fail_depth_limit hp0.inv hf), (fun _ hc => nomatch hc),
      (fun _ _ => FailureIn.of_plain (fail_depth_limit_plain hf))⟩
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨⟨r1, en1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G', hp1, hP1, hE1⟩ := hf hcall
    have hp0 := hinv.withDepth i
    have hp2 := hp1.inv.withDepth i1
    exact ⟨G', (hp0.trans hp1).trans hp2, (fun val hv => hPdepth G' en1 val i1 (hP1 val hv)), hE1⟩

/-! ### 5. `same_head` and `same_closure` (`env_agree`) -/

theorem head_eq_spec {hx hy : nbe.Head} {b : Bool}
    (h : nbe.Head.Insts.CoreCmpPartialEqHead.eq hx hy = ok b) :
    b = true → hx = hy := by
  intro hb; subst hb
  unfold nbe.Head.Insts.CoreCmpPartialEqHead.eq at h
  cases hx <;> cases hy <;>
    simp only [core.cmp.impls.PartialEqU32.eq, nbe.V.Insts.CoreCmpPartialEqV.eq,
      nbe.List.Insts.CoreCmpPartialEqList.eq, nbe.Class.Insts.CoreCmpPartialEqClass.eq,
      lift, bind_ok] at h <;>
    split at h <;>
    try (simp at h; done)
  · -- Var / Var
    split at h
    · rename_i h0
      have heq0 := of_decide_eq_true h0
      have heq1 := of_decide_eq_true (Result.ok_injective h)
      subst heq0; subst heq1; rfl
    · cases Result.ok_injective h
  · -- Local / Local
    have heq0 := of_decide_eq_true (Result.ok_injective h)
    subst heq0; rfl
  · -- Let / Let
    split at h
    · rename_i h0
      have heq0 := of_decide_eq_true h0
      have heq1 := of_decide_eq_true (Result.ok_injective h)
      subst heq0; subst heq1; rfl
    · cases Result.ok_injective h
  · -- Proj / Proj
    rename_i n1 i1 v1 n2 i2 v2 _
    split at h
    · rename_i h0
      have heq0 := of_decide_eq_true h0
      split at h
      · rename_i h1
        have heq1 := of_decide_eq_true h1
        have heq2 : v1 = v2 := of_decide_eq_true (Result.ok_injective h)
        subst heq0; subst heq1; subst heq2; rfl
      · cases Result.ok_injective h
    · cases Result.ok_injective h
  · -- Stuck / Stuck
    have heq0 := of_decide_eq_true (Result.ok_injective h)
    subst heq0; rfl
  · -- Const / Const
    rename_i n1 l1 c1 n2 l2 c2 _
    split at h
    · rename_i h0
      have heq0 := of_decide_eq_true h0
      split at h
      · rename_i h1
        have heq1 := of_decide_eq_true h1
        have heq2 : c1 = c2 := by
          have hd := congrArg IScalar.val (of_decide_eq_true (Result.ok_injective h))
          cases c1 <;> cases c2 <;> first | rfl | (simp [nbe.Class.read_discriminant] at hd)
        subst heq0; subst heq1; subst heq2; rfl
      · cases Result.ok_injective h
    · cases Result.ok_injective h

theorem Inv.of_same_head {W G Δ} {en en' : nbe.Engine} {x y : nbe.V} {b : Bool}
    {vx vy : CVal}
    (hinv : Inv W G Δ en)
    (hxR : ReadsVal (EngineRd en) x vx) (hyR : ReadsVal (EngineRd en) y vy)
    (h : nbe.Engine.same_head en x y = ok (b, en')) :
    EnginePost W G Δ en en' G ∧
    (b = true → ∃ hx hy xs ys, vx = .neutral hx xs ∧ vy = .neutral hy ys ∧ SameHead W hx hy) := by
  unfold nbe.Engine.same_head at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hsx := view_val_slot hvw hv1
  have hsy := view_val_slot hvw hv2
  cases v1 with
  | Neutral hx spx =>
    cases v2 with
    | Neutral hy spy =>
      cases hxR with
      | neutral hslotX hhX hspX =>
        rw [hsx] at hslotX; cases hslotX
        cases hyR with
        | neutral hslotY hhY hspY =>
          rw [hsy] at hslotY; cases hslotY
          rename_i chx cxs chy cys
          cases hx with
          | Var a ta =>
            cases hy with
            | Var b0 tb =>
              by_cases hab : a = b0
              · simp only [hab, ↓reduceIte, nbe.V.Insts.CoreCmpPartialEqV.eq, lift, bind_ok] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                refine ⟨EnginePost.refl hinv, fun ht => ?_⟩
                subst hab; have htab := of_decide_eq_true ht; subst htab
                have hchEq : chx = chy := Reads.functional hhX hhY; subst hchEq
                cases chx with
                | rigid _ _ => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
                | _ => cases hhX
              · simp only [hab, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
          | Local a =>
            cases hy with
            | Local b0 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              refine ⟨EnginePost.refl hinv, fun ht => ?_⟩
              have hab := of_decide_eq_true ht; subst hab
              have hchEq : chx = chy := Reads.functional hhX hhY; subst hchEq
              cases chx with
              | loc _ _ _ _ => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
              | _ => cases hhX
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
          | Let va ta =>
            cases hy with
            | Let vb tb =>
              simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, lift, bind_ok] at h
              by_cases hv : va = vb
              · simp only [hv, decide_true, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                refine ⟨EnginePost.refl hinv, fun ht => ?_⟩
                subst hv; have htab := of_decide_eq_true ht; subst htab
                have hchEq : chx = chy := Reads.functional hhX hhY; subst hchEq
                cases chx with
                | letVal _ _ => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
                | _ => cases hhX
              · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
          | Proj na ia sa =>
            cases hy with
            | Proj nb ib sb =>
              by_cases hna : na = nb
              · simp only [hna, ↓reduceIte] at h
                by_cases hia : ia = ib
                · simp only [hia, ↓reduceIte, nbe.V.Insts.CoreCmpPartialEqV.eq, lift, bind_ok] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  refine ⟨EnginePost.refl hinv, fun ht => ?_⟩
                  subst hna; subst hia; have hsab := of_decide_eq_true ht; subst hsab
                  have hchEq : chx = chy := Reads.functional hhX hhY; subst hchEq
                  cases chx with
                  | proj _ _ _ => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
                  | _ => cases hhX
                · simp only [hia, ↓reduceIte] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
              · simp only [hna, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
          | Stuck a =>
            cases hy with
            | Stuck b0 =>
              simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, lift, bind_ok] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              refine ⟨EnginePost.refl hinv, fun ht => ?_⟩
              have hab := of_decide_eq_true ht; subst hab
              have hchEq : chx = chy := Reads.functional hhX hhY; subst hchEq
              cases chx with
              | stuck _ => exact ⟨_, _, _, _, rfl, rfl, rfl⟩
              | _ => cases hhX
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
          | Const a la ca =>
            cases hy with
            | Const b0 lb cb =>
              by_cases hab : a = b0
              · simp only [hab, ↓reduceIte] at h
                subst hab
                cases hhX with
                | const hla =>
                  cases hhY with
                  | const hlb =>
                    obtain ⟨hp, heq⟩ := Inv.of_levels_eq hinv hla hlb h
                    refine ⟨hp, fun ht => ?_⟩
                    have hfitA := hinv.valsClass x (.Const a la ca) spx a la ca hsx rfl
                    have hfitB := hinv.valsClass y (.Const a lb cb) spy a lb cb hsy rfl
                    exact ⟨_, _, _, _, rfl, rfl, rfl, heq ht, hfitA, hfitB⟩
              · simp only [hab, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
        | nat ht _ | sort ht _ | str ht | lam ht _ | pi ht _ | lamType ht _ _ | unused ht => rw [hsy] at ht; cases ht
      | nat ht _ | sort ht _ | str ht | lam ht _ | pi ht _ | lamType ht _ _ | unused ht => rw [hsx] at ht; cases ht
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun ht => nomatch ht⟩

private theorem envRep_cons_cell {R : Rd} {e : nbe.EnvId} {nd : nbe.EnvNode} {σ : CEnv}
    (hnd : R.s.envs.val[e.val]? = some nd) (hfs : frameWord nd.link = nbe.NONE)
    (hlen : nd.len ≠ 0#u32) (hrep : EnvRep R e σ) :
    ∃ (a : CVal) (σp : CEnv),
      ReadsVal R nd.value a ∧ EnvRep R nd.parent σp ∧
      σ.cell 0 = some a ∧ ∀ i, σ.cell (i + 1) = σp.cell i := by
  have hat : R.envAt e = some (Rd.EnvCore.ofNode nd) := by simp [Rd.envAt, hnd]
  cases hrep with
  | root h1 _ hlen0 _ => rw [hat] at h1; cases h1; exact absurd hlen0 hlen
  | cons h1 _ _ _ hval hpar =>
    rw [hat] at h1; cases h1
    exact ⟨_, _, hval, hpar, rfl, fun _ => rfl⟩
  | dense h1 hfs' _ _ _ => rw [hat] at h1; cases h1; exact absurd hfs hfs'
  | frame h1 hfs' _ _ _ _ => rw [hat] at h1; cases h1; exact absurd hfs hfs'
  | chain h1 hfs' _ _ _ _ _ => rw [hat] at h1; cases h1; exact absurd hfs hfs'

private theorem envChain_parent_len {R : Rd} {e : nbe.EnvId} {nd pnd : nbe.EnvNode}
    (hch : EnvChainOK R)
    (hnd : R.s.envs.val[e.val]? = some nd)
    (hfs : frameWord nd.link = nbe.NONE) (hlen : nd.len ≠ 0#u32)
    (hpnd : R.s.envs.val[nd.parent.val]? = some pnd) :
    pnd.len.val + 1 = nd.len.val := by
  have hat : R.envAt e = some (Rd.EnvCore.ofNode nd) := by simp [Rd.envAt, hnd]
  have hpat : R.envAt nd.parent = some (Rd.EnvCore.ofNode pnd) := by simp [Rd.envAt, hpnd]
  obtain ⟨bn, hbn, _, _, ⟨hpeq, hblen⟩ | ⟨pn, hpn, _, _, hplen, _⟩⟩ := hch e _ hat hfs hlen
  · simp only [Rd.EnvCore.ofNode] at hbn hpeq hblen
    rw [hpeq] at hpat; rw [hpat] at hbn; cases hbn; exact hblen
  · simp only [Rd.EnvCore.ofNode] at hpn hplen
    rw [hpat] at hpn; cases hpn; exact hplen

private theorem env_agree_loop0_spec {R : Rd} (hch : EnvChainOK R) :
    ∀ {t s e k} {e1 e2 : nbe.EnvId} {bits : U64}
      {en0 en1 c1 c2 : nbe.EnvNode} {needed : U32}
      {res : Sum Bool (U32 × U32 × U64 × nbe.EnvNode × nbe.EnvNode)}
      {σ1 σ2 : CEnv},
      R.s = s →
      R.s.envs.val[e1.val]? = some c1 →
      R.s.envs.val[e2.val]? = some c2 →
      frameWord c1.link = nbe.NONE →
      frameWord c2.link = nbe.NONE →
      bits.val < 2 ^ c1.len.val →
      bits.val < 2 ^ c2.len.val →
      EnvRep R e1 σ1 →
      EnvRep R e2 σ2 →
      nbe.View.env_agree_loop0 t s e k e1 e2 bits en0 en1 needed c1 c2 = ok res →
      (res = .inl true → ∀ j < 64, bits.val.testBit j = true → σ1.cell j = σ2.cell j) ∧
      (∀ e1' e2' bits' en0' en1', res = .inr (e1', e2', bits', en0', en1') →
        ∃ (koff : Nat) (σ1' σ2' : CEnv),
          EnvRep R e1' σ1' ∧ EnvRep R e2' σ2' ∧
          (∀ j < koff, bits.val.testBit j = true → σ1.cell j = σ2.cell j) ∧
          (∀ j, j < 64 → koff ≤ j → bits.val.testBit j = true →
            bits'.val.testBit (j - koff) = true ∧ σ1.cell j = σ1'.cell (j - koff) ∧
            σ2.cell j = σ2'.cell (j - koff))) := by
  have hP : ∀ (t : term.Terms) (s : nbe.Store) (e : env.Environment)
      (k : nbe.Known) (e1 e2 : U32) (bits : U64)
      (en0 en1 : nbe.EnvNode) (needed : U32) (c1 c2 : nbe.EnvNode)
      (res : Sum Bool (U32 × U32 × U64 × nbe.EnvNode × nbe.EnvNode)),
      nbe.View.env_agree_loop0 t s e k e1 e2 bits en0 en1 needed c1 c2 = ok res →
      ∀ (σ1 σ2 : CEnv),
        R.s = s →
        R.s.envs.val[e1.val]? = some c1 →
        R.s.envs.val[e2.val]? = some c2 →
        frameWord c1.link = nbe.NONE →
        frameWord c2.link = nbe.NONE →
        bits.val < 2 ^ c1.len.val →
        bits.val < 2 ^ c2.len.val →
        EnvRep R e1 σ1 →
        EnvRep R e2 σ2 →
        (res = .inl true → ∀ j < 64, bits.val.testBit j = true → σ1.cell j = σ2.cell j) ∧
        (∀ e1' e2' bits' en0' en1', res = .inr (e1', e2', bits', en0', en1') →
          ∃ (koff : Nat) (σ1' σ2' : CEnv),
            EnvRep R e1' σ1' ∧ EnvRep R e2' σ2' ∧
            (∀ j < koff, bits.val.testBit j = true → σ1.cell j = σ2.cell j) ∧
            (∀ j, j < 64 → koff ≤ j → bits.val.testBit j = true →
              bits'.val.testBit (j - koff) = true ∧ σ1.cell j = σ1'.cell (j - koff) ∧
              σ2.cell j = σ2'.cell (j - koff))) := by
    partial_induct nbe.View.env_agree_loop0
    · intro loop ih t s e k e1 e2 bits en0 en1 needed c1 c2 res h σ1 σ2
        hs hc1 hc2 hfs1 hfs2 hlt1 hlt2 hr1 hr2
      dsimp only at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      by_cases hb0 : bits = 0#u64
      · subst hb0
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        refine ⟨fun _ j _ hbit => by simp at hbit, fun _ _ _ _ _ heq => nomatch heq⟩
      · have hbne : (bits != 0#u64) = true := by simp [hb0]
        simp only [hbne, ↓reduceIte, lift, bind_ok] at hs1
        have hpos : 0 < bits.val := by
          by_contra hle; exact hb0 (UScalar.eq_of_val_eq (by change bits.val = 0; omega))
        have hlen1ne : c1.len ≠ 0#u32 := by
          intro h0; rw [h0] at hlt1; change bits.val < 2 ^ 0 at hlt1; omega
        have hlen2ne : c2.len ≠ 0#u32 := by
          intro h0; rw [h0] at hlt2; change bits.val < 2 ^ 0 at hlt2; omega
        obtain ⟨a1, σ1p, hva1, hr1p, hcell10, hcell1s⟩ := envRep_cons_cell hc1 hfs1 hlen1ne hr1
        obtain ⟨a2, σ2p, hva2, hr2p, hcell20, hcell2s⟩ := envRep_cons_cell hc2 hfs2 hlen2ne hr2
        obtain ⟨sbit, hsbit, hs1⟩ := bind_eq_ok hs1
        have hsbitP : ∀ q, sbit = .inl q → q = (c1, c2) := by
          intro q hq
          subst hq
          split at hsbit
          · obtain ⟨bneV, _, hsbit⟩ := bind_eq_ok hsbit
            split at hsbit
            · cases Result.ok_injective hsbit
            · exact (Sum.inl.inj (Result.ok_injective hsbit)).symm
          · exact (Sum.inl.inj (Result.ok_injective hsbit)).symm
        have hbit0 : sbit = .inl (c1, c2) → bits.val.testBit 0 = true → σ1.cell 0 = σ2.cell 0 := by
          intro hsbl htb0
          have h1ne : ((bits &&& 1#u64) != 0#u64) = true := by
            have : (bits &&& 1#u64).val = 1 := by
              rw [UScalar.val_and]; change bits.val &&& 1 = 1
              rw [Nat.and_one_is_mod]; simp [Nat.testBit_zero] at htb0; exact htb0
            simp only [bne_iff_ne, ne_eq]
            intro hz; have := congrArg UScalar.val hz; change (bits &&& 1#u64).val = 0 at this; omega
          simp only [h1ne, ↓reduceIte] at hsbit
          obtain ⟨bneV, hbneV, hsbit⟩ := bind_eq_ok hsbit
          cases bneV with
          | true =>
            simp only [↓reduceIte] at hsbit; rw [hsbl] at hsbit; cases Result.ok_injective hsbit
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hsbit
            unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hbneV
            have hvEq : c1.value = c2.value := by
              by_contra hne
              simp [nbe.V.Insts.CoreCmpPartialEqV.eq, hne] at hbneV
            rw [hvEq] at hva1
            have haEq : a1 = a2 := Reads.functional hva1 hva2
            rw [hcell10, hcell20, haEq]
        cases sbit with
        | inr b =>
          simp only [bind_ok] at hs1
          cases Result.ok_injective hs1
          cases Result.ok_injective hs2
          cases Result.ok_injective h
          have hbFalse : b = false := by
            split at hsbit
            · obtain ⟨bneV, _, hsbit⟩ := bind_eq_ok hsbit
              split at hsbit
              · exact (Sum.inr.inj (Result.ok_injective hsbit)).symm
              · cases Result.ok_injective hsbit
            · cases Result.ok_injective hsbit
          subst hbFalse
          exact ⟨(fun heq => by cases heq), (fun _ _ _ _ _ heq => by cases heq)⟩
        | inl q =>
          obtain rfl := hsbitP q rfl
          have h0Eq := hbit0 rfl
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          let bits1 := UScalar.wrapping_shr_IScalar bits 1#i32
          have hb1Val : bits1.val = bits.val / 2 := by
            rw [u64_shiftRight_i32_one_val (rfl : lift (UScalar.wrapping_shr_IScalar bits 1#i32) = ok bits1),
              Nat.shiftRight_eq_div_pow]
          have hb1Test : ∀ j, bits1.val.testBit j = bits.val.testBit (j + 1) := fun j => by
            rw [hb1Val, ← Nat.testBit_succ]
          by_cases hb10 : bits1 = 0#u64
          · dsimp only [bits1] at hb10
            simp only [hb10, ↓reduceIte] at hs3
            cases Result.ok_injective hs3
            cases Result.ok_injective hs1
            cases Result.ok_injective hs2
            cases Result.ok_injective h
            refine ⟨fun _ j hj htb => ?_, fun _ _ _ _ _ heq => nomatch heq⟩
            cases j with
            | zero => exact h0Eq htb
            | succ j' =>
              have hshift := hb1Test j'
              have hzero : bits1 = 0#u64 := hb10
              rw [hzero] at hshift
              simp at hshift
              rw [hshift] at htb
              cases htb
          · dsimp only [bits1] at hb10
            simp only [hb10, ↓reduceIte] at hs3
            obtain ⟨bpar, hbpar, hs3⟩ := bind_eq_ok hs3
            cases bpar with
            | true =>
              simp only [↓reduceIte] at hs3
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs2
              cases Result.ok_injective h
              unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hbpar
              have hpEq : c1.parent = c2.parent := of_decide_eq_true (Result.ok_injective hbpar)
              rw [hpEq] at hr1p
              have hσpEq : σ1p = σ2p := Reads.functional hr1p hr2p
              refine ⟨fun _ j _ htb => ?_, fun _ _ _ _ _ heq => nomatch heq⟩
              cases j with
              | zero => exact h0Eq htb
              | succ j' => rw [hcell1s, hcell2s, hσpEq]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs3
              obtain ⟨c1', hc1', hs3⟩ := bind_eq_ok hs3
              obtain ⟨c2', hc2', hs3⟩ := bind_eq_ok hs3
              have hc1'Get : R.s.envs.val[c1.parent.val]? = some c1' := by
                rw [hs]; have := vec_index_usize_get hc1'
                rwa [cast_u32_usize_val] at this
              have hc2'Get : R.s.envs.val[c2.parent.val]? = some c2' := by
                rw [hs]; have := vec_index_usize_get hc2'
                rwa [cast_u32_usize_val] at this
              obtain ⟨bf1, hbf1, hs3⟩ := bind_eq_ok hs3
              have hbf1Eq := env_node_is_frame_spec hbf1
              by_cases hfs1' : frameWord c1'.link ≠ nbe.NONE
              · have hne1 : bf1 = true := by simp [hbf1Eq, hfs1']
                subst hne1
                simp only [↓reduceIte] at hs3
                cases Result.ok_injective hs3
                cases Result.ok_injective hs1
                change (if bits1 = 0#u64 then ok (Sum.inl true) else
                  ok (Sum.inr (Sum.inr (c1.parent, c2.parent, bits1, en0, en1)))) = ok s2 at hs2
                rw [ite_eq_right hb10] at hs2
                cases Result.ok_injective hs2
                cases Result.ok_injective h
                refine ⟨(fun heq => by cases heq), fun e1' e2' bits' en0' en1' heq => ?_⟩
                cases heq
                refine ⟨1, σ1p, σ2p, hr1p, hr2p, fun j hj htb => ?_, fun j _ hge htb => ?_⟩
                · have hj0 : j = 0 := by omega
                  subst hj0; exact h0Eq htb
                · cases j with
                  | zero => omega
                  | succ j' =>
                    simp only [Nat.add_sub_cancel]
                    exact ⟨(hb1Test j').trans htb, hcell1s j', hcell2s j'⟩
              · push Not at hfs1'
                have heq1 : bf1 = false := by simp [hbf1Eq, hfs1']
                subst heq1
                simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                obtain ⟨bf2, hbf2, hs3⟩ := bind_eq_ok hs3
                have hbf2Eq := env_node_is_frame_spec hbf2
                by_cases hfs2' : frameWord c2'.link ≠ nbe.NONE
                · have hne2 : bf2 = true := by simp [hbf2Eq, hfs2']
                  subst hne2
                  simp only [↓reduceIte] at hs3
                  cases Result.ok_injective hs3
                  cases Result.ok_injective hs1
                  change (if bits1 = 0#u64 then ok (Sum.inl true) else
                    ok (Sum.inr (Sum.inr (c1.parent, c2.parent, bits1, en0, en1)))) = ok s2 at hs2
                  rw [ite_eq_right hb10] at hs2
                  cases Result.ok_injective hs2
                  cases Result.ok_injective h
                  refine ⟨(fun heq => by cases heq), fun e1' e2' bits' en0' en1' heq => ?_⟩
                  cases heq
                  refine ⟨1, σ1p, σ2p, hr1p, hr2p, fun j hj htb => ?_, fun j _ hge htb => ?_⟩
                  · have hj0 : j = 0 := by omega
                    subst hj0; exact h0Eq htb
                  · cases j with
                    | zero => omega
                    | succ j' =>
                      simp only [Nat.add_sub_cancel]
                      exact ⟨(hb1Test j').trans htb, hcell1s j', hcell2s j'⟩
                · push Not at hfs2'
                  have heq2 : bf2 = false := by simp [hbf2Eq, hfs2']
                  subst heq2
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                  cases Result.ok_injective hs3
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs2
                  have hlt1' : bits1.val < 2 ^ c1'.len.val := by
                    have hparLen := envChain_parent_len hch hc1 hfs1 hlen1ne hc1'Get
                    rw [hb1Val]; rw [← hparLen, Nat.pow_succ] at hlt1; omega
                  have hlt2' : bits1.val < 2 ^ c2'.len.val := by
                    have hparLen := envChain_parent_len hch hc2 hfs2 hlen2ne hc2'Get
                    rw [hb1Val]; rw [← hparLen, Nat.pow_succ] at hlt2; omega
                  have hrec := ih t s e k c1.parent c2.parent bits1 en0 en1 needed c1' c2' res h
                    σ1p σ2p hs hc1'Get hc2'Get hfs1' hfs2' hlt1' hlt2' hr1p hr2p
                  refine ⟨fun heq j hj htb => ?_, fun e1' e2' bits' en0' en1' heq => ?_⟩
                  · cases j with
                    | zero => exact h0Eq htb
                    | succ j' =>
                      rw [hcell1s, hcell2s]
                      exact hrec.1 heq j' (by omega) ((hb1Test j').trans htb)
                  · obtain ⟨koff, σ1', σ2', hr1', hr2', hlo, hhi⟩ := hrec.2 e1' e2' bits' en0' en1' heq
                    refine ⟨koff + 1, σ1', σ2', hr1', hr2', fun j hj htb => ?_, fun j hj hge htb => ?_⟩
                    · cases j with
                      | zero => exact h0Eq htb
                      | succ j' =>
                        rw [hcell1s, hcell2s]
                        exact hlo j' (by omega) ((hb1Test j').trans htb)
                    · cases j with
                      | zero => omega
                      | succ j' =>
                        have ⟨hb', hs1', hs2'⟩ := hhi j' (by omega) (by omega) ((hb1Test j').trans htb)
                        have hsub : j' + 1 - (koff + 1) = j' - koff := by omega
                        rw [hsub]
                        exact ⟨hb', (hcell1s j').trans hs1', (hcell2s j').trans hs2'⟩
  intro t s e k e1 e2 bits en0 en1 c1 c2 needed res σ1 σ2 hs hc1 hc2 hfs1 hfs2 hlt1 hlt2 hr1 hr2 h
  exact hP t s e k e1 e2 bits en0 en1 needed c1 c2 res h σ1 σ2 hs hc1 hc2 hfs1 hfs2 hlt1 hlt2 hr1 hr2

private theorem env_agree_loop1_spec {en : nbe.Engine} {vw : nbe.View}
    (hvw : nbe.Engine.view en = ok vw)
    (hch : EnvChainOK (EngineRd en)) :
    ∀ {e1 e2 : nbe.EnvId} {bits : U64} {n1 n2 : nbe.EnvNode} {needed : U32}
      {res : Sum (core.result.Result Bool nbe.LookupErr) Unit} {σ1 σ2 : CEnv},
      EnvRep (EngineRd en) e1 σ1 →
      EnvRep (EngineRd en) e2 σ2 →
      nbe.View.env_agree_loop1 vw en.t en.s en.env en.known e1 e2 bits n1 n2 needed = ok res →
      (res = .inr () ∨ res = .inl (.Ok true)) →
      ∀ j < 64, bits.val.testBit j = true → σ1.cell j = σ2.cell j := by
  have hP : ∀ (t : term.Terms) (s : nbe.Store) (e : env.Environment)
      (k : nbe.Known) (e1 e2 : U32) (bits : U64)
      (n1 n2 : nbe.EnvNode) (needed : U32)
      (res : Sum (core.result.Result Bool nbe.LookupErr) Unit),
      nbe.View.env_agree_loop1 vw t s e k e1 e2 bits n1 n2 needed = ok res →
      ∀ (σ1 σ2 : CEnv),
        t = en.t → s = en.s → e = en.env → k = en.known →
        EnvRep (EngineRd en) e1 σ1 →
        EnvRep (EngineRd en) e2 σ2 →
        (res = .inr () ∨ res = .inl (.Ok true)) →
        ∀ j < 64, bits.val.testBit j = true → σ1.cell j = σ2.cell j := by
    partial_induct nbe.View.env_agree_loop1
    · intro loop ih t s e k e1 e2 bits n1 n2 needed res h σ1 σ2
        ht hs he hk hr1 hr2 hok j hj htb
      dsimp only at h
      subst ht; subst hs; subst he; subst hk
      by_cases hb0 : bits = 0#u64
      · subst hb0; simp at htb
      · have hbne : (bits != 0#u64) = true := by simp [hb0]
        simp only [hbne, ↓reduceIte] at h
        obtain ⟨tz, htz, h⟩ := bind_eq_ok h
        obtain ⟨r1, hr1lk, h⟩ := bind_eq_ok h
        have hvwEq : { vw with t := en.t, s := en.s, env := en.env, known := en.known } = vw := by
          cases Result.ok_injective hvw; rfl
        rw [hvwEq] at hr1lk
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ =>
          cases Result.ok_injective hs1
          simp only [bind_ok] at h; cases Result.ok_injective h
          rcases hok with h' | h' <;> cases h'
        | Ok v1 =>
          obtain ⟨r2, hr2lk, hs1⟩ := bind_eq_ok hs1
          rw [hvwEq] at hr2lk
          cases r2 with
          | Err _ =>
            cases Result.ok_injective hs1
            simp only [bind_ok] at h; cases Result.ok_injective h
            rcases hok with h' | h' <;> cases h'
          | Ok v2 =>
            obtain ⟨bneV, hbneV, hs1⟩ := bind_eq_ok hs1
            cases bneV with
            | true =>
              simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1
              simp only [bind_ok] at h; cases Result.ok_injective h
              rcases hok with h' | h' <;> cases h'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
              simp only [lift, bind_ok] at hs1
              cases Result.ok_injective hs1
              simp only [bind_ok] at h
              unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hbneV
              have hvEq : v1 = v2 := by
                by_contra hne
                simp [nbe.V.Insts.CoreCmpPartialEqV.eq, hne] at hbneV
              obtain ⟨_, a1, hc1, hva1⟩ := view_lookup_spec hvw hch hr1 hr1lk
              obtain ⟨_, a2, hc2, hva2⟩ := view_lookup_spec hvw hch hr2 hr2lk
              rw [hvEq] at hva1
              have haEq : a1 = a2 := Reads.functional hva1 hva2
              have htzEq : σ1.cell tz.val = σ2.cell tz.val := by rw [hc1, hc2, haEq]
              have htzVal := u64_trailing_zeros_val htz
              have hpos : 0 < bits.val := by
                by_contra hle; exact hb0 (UScalar.eq_of_val_eq (by change bits.val = 0; omega))
              have hbitsLt : bits.val < 2 ^ 64 := by simpa [UScalarTy.U64_numBits_eq] using bits.hBounds
              have hclearVal := u64_sub_one_and_val hb0 hi3 rfl
              have hmem : j ∈ maskIndices 64 bits.val := maskIndices_mem.mpr ⟨hj, htb⟩
              rw [maskIndices_clear hbitsLt hpos] at hmem
              rcases List.mem_cons.mp hmem with rfl | hrest
              · rw [← htzVal]; exact htzEq
              · have hrest' : j ∈ maskIndices 64 (bits &&& i3).val := hclearVal ▸ hrest
                have htb' := (maskIndices_mem.mp hrest').2
                exact ih en.t en.s en.env en.known e1 e2 (bits &&& i3) n1 n2 needed res h
                  σ1 σ2 rfl rfl rfl rfl hr1 hr2 hok j hj htb'
  intro e1 e2 bits n1 n2 needed res σ1 σ2 hr1 hr2 h hok j hj htb
  exact hP en.t en.s en.env en.known e1 e2 bits n1 n2 needed res h σ1 σ2
    rfl rfl rfl rfl hr1 hr2 hok j hj htb

private theorem is_cons_frameWord {n : nbe.EnvNode} {b : Bool}
    (h : nbe.EnvNode.is_cons n = ok b) (hb : b = true) : frameWord n.link = nbe.NONE := by
  unfold nbe.EnvNode.is_cons at h
  rw [env_pruned_val, bind_ok] at h
  cases Result.ok_injective h
  have hlt : n.link < 1073741824#u32 := of_decide_eq_true hb
  exact frameWord_of_lt (by change n.link.val < 1073741824 at hlt; omega)

theorem view_env_agree_spec {W G Δ} {en : nbe.Engine} {vw : nbe.View}
    {e1 e2 : nbe.EnvId} {bits : U64} {σ1 σ2 : CEnv}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hr1 : EnvRep (EngineRd en) e1 σ1) (hr2 : EnvRep (EngineRd en) e2 σ2)
    (h : nbe.View.env_agree vw e1 e2 bits = ok (.Ok true)) :
    ∀ j < 64, bits.val.testBit j = true → σ1.cell j = σ2.cell j := by
  unfold nbe.View.env_agree at h
  obtain ⟨beq, hbeq, h⟩ := bind_eq_ok h
  cases beq with
  | true =>
    unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hbeq
    have heEq : e1 = e2 := of_decide_eq_true (Result.ok_injective hbeq)
    subst heEq
    have hσEq : σ1 = σ2 := Reads.functional hr1 hr2
    subst hσEq; intro _ _ _; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hvwFields := view_spec hvw
    have hn1Get : en.s.envs.val[e1.val]? = some n1 := by
      have := vec_index_usize_get hn1
      rw [hvwFields.2.1, cast_u32_usize_val] at this; exact this
    have hn2Get : en.s.envs.val[e2.val]? = some n2 := by
      have := vec_index_usize_get hn2
      rw [hvwFields.2.1, cast_u32_usize_val] at this; exact this
    have hneedBnd := u64_leading_zeros_bound bits
    cases s with
    | inr r =>
      have hrTrue : r = .Ok true := Result.ok_injective h
      subst hrTrue
      -- Must have come from `env_agree_loop0` returning `Sum.inl true`!
      split at hs
      · split at hs
        · rename_i hle1 hle2
          obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
          split at hs
          · rename_i hb1T
            obtain ⟨b2, hb2, hs⟩ := bind_eq_ok hs
            split at hs
            · rename_i hb2T
              have hfs1 := is_cons_frameWord hb1 hb1T
              have hfs2 := is_cons_frameWord hb2 hb2T
              obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
              cases s1 with
              | inl b =>
                have hbT : b = true := by
                  have := Sum.inr.inj (Result.ok_injective hs)
                  cases this; rfl
                subst hbT
                have hlt1 : bits.val < 2 ^ n1.len.val :=
                  Nat.lt_of_lt_of_le hneedBnd.2 (Nat.pow_le_pow_right (by decide) hle1)
                have hlt2 : bits.val < 2 ^ n2.len.val :=
                  Nat.lt_of_lt_of_le hneedBnd.2 (Nat.pow_le_pow_right (by decide) hle2)
                exact (env_agree_loop0_spec hinv.cache.envChain hvwFields.2.1.symm
                  hn1Get hn2Get hfs1 hfs2 hlt1 hlt2 hr1 hr2 hs1).1 rfl
              | inr t => cases Result.ok_injective hs
            · cases Result.ok_injective hs
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      · cases Result.ok_injective hs
    | inl t =>
      rcases t with ⟨i3, i4, bits1, en0, n21, needed1⟩
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hs1Ok : s1 = .inr () ∨ s1 = .inl (.Ok true) := by
        cases s1 with
        | inr _ => exact .inl rfl
        | inl r => cases Result.ok_injective h; exact .inr rfl
      rw [hvwFields.1, hvwFields.2.1, hvwFields.2.2.2.2.1, hvwFields.2.2.2.2.2.2] at hs1
      have hlp1 := fun {σ1' σ2'} (hr1' : EnvRep (EngineRd en) i3 σ1') (hr2' : EnvRep (EngineRd en) i4 σ2') =>
        env_agree_loop1_spec hvw hinv.cache.envChain hr1' hr2' hs1 hs1Ok
      split at hs
      · split at hs
        · rename_i hle1 hle2
          obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
          split at hs
          · rename_i hb1T
            obtain ⟨b2, hb2, hs⟩ := bind_eq_ok hs
            split at hs
            · rename_i hb2T
              have hfs1 := is_cons_frameWord hb1 hb1T
              have hfs2 := is_cons_frameWord hb2 hb2T
              obtain ⟨s0, hs0, hs⟩ := bind_eq_ok hs
              cases s0 with
              | inl _ => cases Result.ok_injective hs
              | inr t0 =>
                rcases t0 with ⟨j3, j4, b1, en0', en1'⟩
                cases Sum.inl.inj (Result.ok_injective hs)
                have hlt1 : bits.val < 2 ^ n1.len.val :=
                  Nat.lt_of_lt_of_le hneedBnd.2 (Nat.pow_le_pow_right (by decide) hle1)
                have hlt2 : bits.val < 2 ^ n2.len.val :=
                  Nat.lt_of_lt_of_le hneedBnd.2 (Nat.pow_le_pow_right (by decide) hle2)
                obtain ⟨koff, σ1', σ2', hr1', hr2', hlo, hhi⟩ :=
                  (env_agree_loop0_spec hinv.cache.envChain hvwFields.2.1.symm
                    hn1Get hn2Get hfs1 hfs2 hlt1 hlt2 hr1 hr2 hs0).2 _ _ _ _ _ rfl
                intro j hj htb
                by_cases hjk : j < koff
                · exact hlo j hjk htb
                · obtain ⟨hb', hs1', hs2'⟩ := hhi j hj (by omega) htb
                  rw [hs1', hs2']
                  exact hlp1 hr1' hr2' (j - koff) (by omega) hb'
            · cases Sum.inl.inj (Result.ok_injective hs); exact hlp1 hr1 hr2
          · cases Sum.inl.inj (Result.ok_injective hs); exact hlp1 hr1 hr2
        · cases Sum.inl.inj (Result.ok_injective hs); exact hlp1 hr1 hr2
      · cases Sum.inl.inj (Result.ok_injective hs); exact hlp1 hr1 hr2

private theorem envRep_substOpt_reads_e {R : Rd} {e : nbe.EnvId} {nd : Rd.EnvCore} {σ : CEnv}
    (hr : EnvRep R e σ) (hat : R.envAt e = some nd) :
    R.SubstOptReads nd.subst σ.substOpt := by
  cases hr with
  | root h1 _ _ hs => rw [hat] at h1; cases h1; exact hs
  | cons h1 _ _ hs _ _ => rw [hat] at h1; cases h1; exact hs
  | dense h1 _ _ _ hs => rw [hat] at h1; cases h1; exact hs
  | frame h1 _ _ _ _ hs => rw [hat] at h1; cases h1; exact hs
  | chain h1 _ _ _ _ hs _ => rw [hat] at h1; cases h1; exact hs

private theorem envRep_subst_eq_of_same_subst {R : Rd} {e1 e2 : nbe.EnvId}
    {nd1 nd2 : nbe.EnvNode} {σ1 σ2 : CEnv}
    (h1 : R.s.envs.val[e1.val]? = some nd1) (h2 : R.s.envs.val[e2.val]? = some nd2)
    (hsub : nd1.subst = nd2.subst)
    (hr1 : EnvRep R e1 σ1) (hr2 : EnvRep R e2 σ2) :
    σ1.subst = σ2.subst := by
  have hat1 : R.envAt e1 = some (Rd.EnvCore.ofNode nd1) := by simp [Rd.envAt, h1]
  have hat2 : R.envAt e2 = some (Rd.EnvCore.ofNode nd2) := by simp [Rd.envAt, h2]
  have hs1 := envRep_substOpt_reads_e hr1 hat1
  have hs2 := envRep_substOpt_reads_e hr2 hat2
  simp only [Rd.EnvCore.ofNode] at hs1 hs2
  rw [hsub] at hs1
  have heq := Rd.SubstOptReads.functional hs1 hs2
  cases σ1; cases σ2; simp only [CEnv.substOpt] at heq; subst heq; rfl

private theorem view_mask_not_all_avoids {W G Δ} {en : nbe.Engine} {vw : nbe.View}
    {e : U32} {bits : U64}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hm : nbe.View.mask vw e = ok bits) (hne : bits ≠ scope_backend.ALL_VARIABLES) :
    ∀ i, ¬ Avoids W e i → i < 64 ∧ bits.val.testBit i = true := by
  exact fun i hna => (hinv.world.viewMask vw e bits hvw hm hne i).mpr hna

private theorem sameClosure_unchanged {W G Δ} {en : nbe.Engine} {b : Bool} {P : Prop}
    (hinv : Inv W G Δ en) (hP : b = true → P) :
    EnginePost W G Δ en en G ∧
      (∀ b', (core.result.Result.Ok b : core.result.Result Bool nbe.Fail) = .Ok b' → en = en) ∧
      (∀ f, (core.result.Result.Ok b : core.result.Result Bool nbe.Fail) = .Err f → FailureIn W G Δ en f) ∧
      ((core.result.Result.Ok b : core.result.Result Bool nbe.Fail) = .Ok true → P) :=
  ⟨EnginePost.refl hinv, (fun _ _ => rfl), (fun _ hc => by cases hc), (fun hc => hP (by cases hc; rfl))⟩

theorem Inv.of_same_closure {W G Δ} {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool nbe.Fail} {vx vy : CVal}
    (hinv : Inv W G Δ en)
    (hxR : ReadsVal (EngineRd en) x vx) (hyR : ReadsVal (EngineRd en) y vy)
    (h : nbe.Engine.same_closure en x y = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (∀ b, r = .Ok b → en' = en) ∧ (∀ f, r = .Err f → FailureIn W G Δ en' f) ∧
      (r = .Ok true → SameClosure W vx vy) := by
  unfold nbe.Engine.same_closure at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsx := view_val_slot hvw hv1
  have hsy := view_val_slot hvw hv2
  cases s with
  | inr q =>
    have hqFalse : q = (core.result.Result.Ok false, en) := by
      cases v1 <;> cases v2 <;> try (exact (Sum.inr.inj (Result.ok_injective hs)).symm)
      all_goals (cases Result.ok_injective hs)
    subst hqFalse
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact sameClosure_unchanged hinv (fun ht => nomatch ht)
  | inl t =>
    rcases t with ⟨a, e1, b, c, e2, d⟩
    change (if (a != c) = true then ok (core.result.Result.Ok false, en) else
      if (b != d) = true then ok (core.result.Result.Ok false, en) else _) = ok (r, en') at h
    have hshape : (∃ σ1 σ2,
        vx = .lam a σ1 b ∧ vy = .lam c σ2 d ∧
        EnvRep (EngineRd en) e1 σ1 ∧ EnvRep (EngineRd en) e2 σ2) ∨
        (∃ σ1 σ2,
        vx = .pi a σ1 b ∧ vy = .pi c σ2 d ∧
        EnvRep (EngineRd en) e1 σ1 ∧ EnvRep (EngineRd en) e2 σ2) := by
      cases v1 <;> cases v2
      case Lam.Lam =>
        cases Sum.inl.inj (Result.ok_injective hs)
        cases hxR with
        | lam hs1 hr1 =>
          rw [hsx] at hs1; cases hs1
          cases hyR with
          | lam hs2 hr2 =>
            rw [hsy] at hs2; cases hs2
            exact .inl ⟨_, _, rfl, rfl, hr1, hr2⟩
          | neutral hs2 _ _ | pi hs2 _ | lamType hs2 _ _ | sort hs2 | nat hs2 _ | str hs2 | unused hs2 =>
            rw [hsy] at hs2; cases hs2
        | neutral hs1 _ _ | pi hs1 _ | lamType hs1 _ _ | sort hs1 | nat hs1 _ | str hs1 | unused hs1 =>
          rw [hsx] at hs1; cases hs1
      case Pi.Pi =>
        cases Sum.inl.inj (Result.ok_injective hs)
        cases hxR with
        | pi hs1 hr1 =>
          rw [hsx] at hs1; cases hs1
          cases hyR with
          | pi hs2 hr2 =>
            rw [hsy] at hs2; cases hs2
            exact .inr ⟨_, _, rfl, rfl, hr1, hr2⟩
          | neutral hs2 _ _ | lam hs2 _ | lamType hs2 _ _ | sort hs2 | nat hs2 _ | str hs2 | unused hs2 =>
            rw [hsy] at hs2; cases hs2
        | neutral hs1 _ _ | lam hs1 _ | lamType hs1 _ _ | sort hs1 | nat hs1 _ | str hs1 | unused hs1 =>
          rw [hsx] at hs1; cases hs1
      all_goals cases Result.ok_injective hs
    by_cases hac : a ≠ c
    · have hne : (a != c) = true := by simp [hac]
      simp only [hne, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact sameClosure_unchanged hinv (fun ht => nomatch ht)
    · push Not at hac; subst hac
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hbd : b ≠ d
      · have hne : (b != d) = true := by simp [hbd]
        simp only [hne, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact sameClosure_unchanged hinv (fun ht => nomatch ht)
      · push Not at hbd; subst hbd
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨be12, hbe12, h⟩ := bind_eq_ok h
        cases be12 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hbe12
          have heEq : e1 = e2 := of_decide_eq_true (Result.ok_injective hbe12)
          subst heEq
          refine sameClosure_unchanged hinv (fun _ => ?_)
          rcases hshape with ⟨σ1, σ2, rfl, rfl, hr1, hr2⟩ | ⟨σ1, σ2, rfl, rfl, hr1, hr2⟩
          · have hσ := Reads.functional hr1 hr2; subst hσ
            exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
          · have hσ := Reads.functional hr1 hr2; subst hσ
            exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
          obtain ⟨nd1, hnd1, h⟩ := bind_eq_ok h
          obtain ⟨nd2, hnd2, h⟩ := bind_eq_ok h
          by_cases hsub : nd1.subst ≠ nd2.subst
          · have hne : (nd1.subst != nd2.subst) = true := by simp [hsub]
            simp only [hne, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact sameClosure_unchanged hinv (fun ht => nomatch ht)
          · push Not at hsub
            have hne : (nd1.subst != nd2.subst) = false := by simp [hsub]
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨md, hmd, h⟩ := bind_eq_ok h
            obtain ⟨mb, hmb, h⟩ := bind_eq_ok h
            by_cases hmdAll : md = scope_backend.ALL_VARIABLES
            · simp only [hmdAll, ↓reduceIte] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact sameClosure_unchanged hinv (fun ht => nomatch ht)
            · simp only [hmdAll, ↓reduceIte] at h
              by_cases hmbAll : mb = scope_backend.ALL_VARIABLES
              · simp only [hmbAll, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact sameClosure_unchanged hinv (fun ht => nomatch ht)
              · simp only [hmbAll, ↓reduceIte] at h
                let mbSh := UScalar.wrapping_shr_IScalar mb 1#i32
                obtain ⟨rAgr, hAgr, h⟩ := bind_eq_ok h
                cases rAgr
                case Err err =>
                  obtain ⟨⟨f1, self1⟩, hf, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨EnginePost.of_fail_lookup hinv hf, (fun _ hc => by cases hc),
                    (fun _ _ => FailureIn.of_plain (fail_lookup_plain hf)), (fun hc => by cases hc)⟩
                rename_i yes
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                refine sameClosure_unchanged hinv (fun hOk => ?_)
                cases hOk
                have hnd1Get : en.s.envs.val[e1.val]? = some nd1 := by
                  have := vec_index_usize_get hnd1; rwa [cast_u32_usize_val] at this
                have hnd2Get : en.s.envs.val[e2.val]? = some nd2 := by
                  have := vec_index_usize_get hnd2; rwa [cast_u32_usize_val] at this
                have hmbShVal : mbSh.val = mb.val / 2 := by
                  rw [u64_shiftRight_i32_one_val (rfl : lift (UScalar.wrapping_shr_IScalar mb 1#i32) = ok mbSh),
                    Nat.shiftRight_eq_div_pow]
                have hmdAv := view_mask_not_all_avoids hinv hvw hmd hmdAll
                have hmbAv := view_mask_not_all_avoids hinv hvw hmb hmbAll
                rcases hshape with ⟨σ1, σ2, rfl, rfl, hr1, hr2⟩ | ⟨σ1, σ2, rfl, rfl, hr1, hr2⟩
                · have hcells := view_env_agree_spec hinv hvw hr1 hr2 hAgr
                  have hsubEq := envRep_subst_eq_of_same_subst hnd1Get hnd2Get hsub hr1 hr2
                  refine ⟨rfl, rfl, ?_, ?_, hsubEq⟩
                  · intro i hna
                    obtain ⟨hi64, hbit⟩ := hmdAv i hna
                    exact hcells i hi64 (by rw [UScalar.val_or, Nat.testBit_or, hbit]; rfl)
                  · intro i hna
                    obtain ⟨hi64, hbit⟩ := hmbAv (i + 1) hna
                    have hshBit : mbSh.val.testBit i = true := by
                      rw [hmbShVal, ← Nat.testBit_succ]; exact hbit
                    exact hcells i (by omega) (by rw [UScalar.val_or, Nat.testBit_or, hshBit]; simp)
                · have hcells := view_env_agree_spec hinv hvw hr1 hr2 hAgr
                  have hsubEq := envRep_subst_eq_of_same_subst hnd1Get hnd2Get hsub hr1 hr2
                  refine ⟨rfl, rfl, ?_, ?_, hsubEq⟩
                  · intro i hna
                    obtain ⟨hi64, hbit⟩ := hmdAv i hna
                    exact hcells i hi64 (by rw [UScalar.val_or, Nat.testBit_or, hbit]; rfl)
                  · intro i hna
                    obtain ⟨hi64, hbit⟩ := hmbAv (i + 1) hna
                    have hshBit : mbSh.val.testBit i = true := by
                      rw [hmbShVal, ← Nat.testBit_succ]; exact hbit
                    exact hcells i (by omega) (by rw [UScalar.val_or, Nat.testBit_or, hshBit]; simp)

/-! ### 6. `absent_arguments` and `term.Universes.param_levels` -/

private theorem lamsTo_snoc {W : World} {e0 e1 d b : U32} {k : Nat}
    (hl : LamsTo W e0 k e1) (hnd : W.node e1 = some (.Lam d b)) :
    LamsTo W e0 (k + 1) b := by
  induction hl with
  | zero => exact .succ hnd .zero
  | succ h _ ih => exact .succ h (ih hnd)

private theorem pisTo_snoc {W : World} {e0 e1 d b : U32} {k : Nat}
    (hp : PisTo W e0 k e1) (hnd : W.node e1 = some (.Pi d b)) :
    PisTo W e0 (k + 1) b := by
  induction hp with
  | zero => exact .succ hnd .zero
  | succ h _ ih => exact .succ h (ih hnd)

private theorem packedKind_ne_false {k k' : scope_backend.PackedKind} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind k k' = ok b)
    (hb : b = false) : k = k' := by
  subst hb
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  have heT : e = true := by cases e <;> simp_all
  subst heT
  change scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true at he
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at he
  have := Result.ok_injective he
  cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)

private theorem packed_lam_node {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {p : scope_backend.PackedNode} (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hp : nbe.View.impl.packed vw e = ok p) (hk : p.kind = .Lam) : W.node e = some (.Lam p.a p.b) := by
  obtain ⟨nd, hW, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw e p hvw hp
  rw [hL hk] at hW; exact hW

theorem packed_pi_node {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {p : scope_backend.PackedNode} (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hp : nbe.View.impl.packed vw e = ok p) (hk : p.kind = .Pi) : W.node e = some (.Pi p.a p.b) := by
  obtain ⟨nd, hW, -, -, -, -, -, -, hP, -⟩ := hinv.world.packed vw e p hvw hp
  rw [hP hk] at hW; exact hW

private theorem absent_arguments_loop0_spec {W G Δ} {en : nbe.Engine}
    (hinv : Inv W G Δ en) {val0 : U32} :
    ∀ {body : U32} {arity : I32} {body' : U32} {arity' : I32},
      0 ≤ arity.val → arity.val ≤ 64 →
      LamsTo W val0 arity.val.toNat body →
      nbe.Engine.absent_arguments_loop0 en en.t en.env en.context en.s en.params en.locals
        en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_
        en.known en.config en.string_expansion_supported en.eager en.native en.wanted en.d en.depth en.depth_limit
        en.budget en.admission en.in_whnf en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe
        en.aborted en.failure body arity = ok (body', arity') →
      0 ≤ arity'.val ∧ arity'.val ≤ 64 ∧ LamsTo W val0 arity'.val.toNat body' := by
  have hP : ∀ (body : U32) (arity : I32) (res : U32 × I32),
      nbe.Engine.absent_arguments_loop0 en en.t en.env en.context en.s en.params en.locals
        en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_
        en.known en.config en.string_expansion_supported en.eager en.native en.wanted en.d en.depth en.depth_limit
        en.budget en.admission en.in_whnf en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe
        en.aborted en.failure body arity = ok res →
      0 ≤ arity.val → arity.val ≤ 64 →
      LamsTo W val0 arity.val.toNat body →
      0 ≤ res.2.val ∧ res.2.val ≤ 64 ∧ LamsTo W val0 res.2.val.toNat res.1 := by
    partial_induct nbe.Engine.absent_arguments_loop0
    intro loop ih body arity res h hge hle hlams
    dsimp only at h
    by_cases hlt : arity < 64#i32
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      obtain ⟨p, hp, h⟩ := bind_eq_ok h
      obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
      unfold scope_backend.PackedNode.impl.kind at hpk
      cases Result.ok_injective hpk
      obtain ⟨bk, hbk, h⟩ := bind_eq_ok h
      cases bk with
      | true =>
        simp only [↓reduceIte] at h
        cases Result.ok_injective h
        exact ⟨hge, hle, hlams⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hWnd := packed_lam_node hinv hvw hp (packedKind_ne_false hbk rfl)
        obtain ⟨⟨dm, bd⟩, hbin, h⟩ := bind_eq_ok h
        unfold scope_backend.PackedNode.binary at hbin
        obtain ⟨hda, hrb⟩ := Prod.mk.inj (Result.ok_injective hbin)
        rw [hda, hrb] at hWnd
        obtain ⟨arity1, har1, h⟩ := bind_eq_ok h
        have harLt : arity.val < 64 := hlt
        have har1Val : arity1.val = arity.val + 1 :=
          i32_add_val har1 (by change 0 ≤ arity.val + 1; omega) (by change arity.val + 1 ≤ 64; omega)
        have hlams' : LamsTo W val0 arity1.val.toNat bd := by
          have htn : arity1.val.toNat = arity.val.toNat + 1 := by omega
          rw [htn]; exact lamsTo_snoc hlams hWnd
        exact ih bd arity1 res h (by omega) (by have : arity.val < 64 := hlt; omega) hlams'
    · simp only [hlt, ↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨hge, hle, hlams⟩
  intro body arity body' arity' hge hle hlams h
  exact hP body arity (body', arity') h hge hle hlams

private theorem range_next_i32_spec {iter iter' : core.ops.range.Range I32} {o : Option I32}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (o, iter')) :
    (iter.start.val < iter.«end».val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end») ∧
    (iter.«end».val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepI32 core.iter.range.IScalarStep
    core.cmp.PartialOrdI32 core.cmp.impls.PartialOrdI32.lt
    core.clone.CloneI32 core.clone.impls.CloneI32.clone at h
  constructor
  · intro hlt
    simp only [liftFun2, liftFun1, hlt, decide_true, ↓reduceIte, bind_ok] at h
    obtain ⟨nxtOpt, hnxtOpt, h⟩ := bind_eq_ok h
    cases nxtOpt with
    | none => simp at h
    | some nxt =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨rfl, ?_, rfl⟩
      unfold core.iter.range.IScalarStep.forward_checked at hnxtOpt
      split at hnxtOpt
      · have heq := Option.some.inj (Result.ok_injective hnxtOpt)
        subst heq; simp
      · cases Option.some_ne_none _ (Result.ok_injective hnxtOpt).symm
  · intro hge
    have hnlt : ¬ (iter.start.val < iter.«end».val) := by omega
    simp only [liftFun2, hnlt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl⟩

private theorem absent_arguments_loop1_spec {W G Δ} {en : nbe.Engine}
    (hinv : Inv W G Δ en) {n : U32} {d : DeclInfo} {value : U32} {hints : env.Hints}
    {body : U32} {arity : I32} {used : U64}
    (hd : W.decl n = some d) (hkind : d.kind = .Definition value hints) (hsafe : d.Safe)
    (harGe : 0 ≤ arity.val) (harLe : arity.val ≤ 64)
    (hlams : LamsTo W value arity.val.toNat body)
    (husedAv : ∀ m < 64, used.val.testBit m = false → Avoids W body m) :
    ∀ {ty1 : U32} {absent absent' : U64} {iter : core.ops.range.Range I32}
      {i5 : U32} {v5 : alloc.vec.Vec U32} {ty : U32} {b5 b6 : Bool}
      {o2 : Option (alloc.sync.Arc env.Identity)} {i6 : U64},
      0 ≤ iter.start.val → iter.end = arity →
      PisTo W d.ty iter.start.val.toNat ty1 →
      (∀ i < 64, absent.val.testBit i = true → AbsentArg W n i) →
      nbe.Engine.absent_arguments_loop1 en en.t en.env en.context en.s en.params en.locals
        en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_
        en.known en.config en.string_expansion_supported en.eager en.native en.wanted en.d en.depth en.depth_limit
        en.budget en.admission en.in_whnf en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe
        en.aborted en.failure n i5 v5 ty value hints b5 b6 o2 value body arity used ty1 absent iter i6
        en.packed en.extra en.decl_meta en.env = ok absent' →
      ∀ i < 64, absent'.val.testBit i = true → AbsentArg W n i := by
  have hP : ∀ (t : term.Terms) (e : env.Environment)
      (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
      (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
      (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32)
      (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32)
      (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i4 : U32)
      (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (threshold : Usize) (region : Option nbe.region.RegionFrame)
      (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
      (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
      (o1 : Option U32) (b4 : Bool)
      (fo : Option nbe.Failure) (n0 i5 : U32) (v5 : alloc.vec.Vec U32) (ty0 val0 : U32) (h0 : env.Hints)
      (b5 b6 : Bool) (o2 : Option (alloc.sync.Arc env.Identity)) (val1 bd : U32)
      (ar : I32) (us : U64) (ty1 : U32) (absent : U64) (iter : core.ops.range.Range I32)
      (i6 : U64) (s1 : Slice scope_backend.PackedNode) (s2 : Slice (Array U32 2#usize))
      (s3 : Slice env.DeclMeta) (e1 : env.Environment) (absent' : U64),
      nbe.Engine.absent_arguments_loop1 en t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o1 b4 fo n0 i5 v5 ty0 val0 h0 b5 b6 o2 val1 bd ar us ty1 absent iter i6
        s1 s2 s3 e1 = ok absent' →
      t = en.t → e = en.env → c = en.context → s = en.s → v = en.params →
      v1 = en.locals → v2 = en.local_binders → t1 = en.local_infer → t2 = en.local_eval →
      v3 = en.local_values → i = en.scope → b = en.unsafe_ → k = en.known → cf = en.config →
      o = en.string_expansion_supported → b1 = en.eager → mode = en.native → wanted = en.wanted → i1 = en.d → i2 = en.depth →
      i3 = en.depth_limit → b2 = en.budget → a = en.admission → b3 = en.in_whnf →
      i4 = en.first_trial_env → v4 = en.trial_evals → threshold = en.region_at → region = en.region →
      fps = en.dropped_whnf_fps → keys = en.region_subst_keys → closures = en.closures → o1 = en.probe → b4 = en.aborted →
      fo = en.failure → n0 = n → val0 = value → h0 = hints → val1 = value → bd = body → ar = arity → us = used →
      s1 = en.packed → s2 = en.extra → s3 = en.decl_meta → e1 = en.env →
      0 ≤ iter.start.val → iter.end = arity →
      PisTo W d.ty iter.start.val.toNat ty1 →
      (∀ idx < 64, absent.val.testBit idx = true → AbsentArg W n idx) →
      ∀ idx < 64, absent'.val.testBit idx = true → AbsentArg W n idx := by
    partial_induct nbe.Engine.absent_arguments_loop1
    · intro loop ih t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o1 b4
        fo n0 i5 v5 ty0 val0 h0 b5 b6 o2 val1 bd ar us ty1 absent iter i6 s1 s2 s3 e1 absent'
        h ht he hc hs hv hv1 hv2 ht1 ht2 hv3 hi hb hk hcf ho hb1 hmode hwanted hi1 hi2 hi3 hb2 ha hb3
        hi4 hv4 hth hreg hfps hkeys hclosures ho1 hb4 hfo hn0 hval0 hh0 hval1 hbd har hus hs1 hs2 hs3 he1
        hge hend hpis habs
      dsimp only at h
      subst ht; subst he; subst hc; subst hs; subst hv; subst hv1; subst hv2
      subst ht1; subst ht2; subst hv3; subst hi; subst hb; subst hk; subst hcf; subst ho; subst hb1; subst hmode; subst hwanted
      subst hi1; subst hi2; subst hi3; subst hb2; subst ha; subst hb3; subst hi4; subst hv4
      subst hth; subst hreg; subst hfps; subst hkeys; subst hclosures
      subst ho1; subst hb4; subst hfo; subst n0; subst val0; subst h0; subst val1; subst bd
      subst ar; subst us; subst hs1; subst hs2; subst hs3; subst he1
      obtain ⟨⟨o3, iter1⟩, hnext, h⟩ := bind_eq_ok h
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
      have hnx := range_next_i32_spec hnext
      cases o3 with
      | none =>
        cases Result.ok_injective hs3
        cases Result.ok_injective h
        exact habs
      | some i7 =>
        have hlt : iter.start.val < iter.end.val := by
          by_contra hnot
          have ⟨hnone, _⟩ := hnx.2 (by omega)
          cases hnone
        obtain ⟨hstartEq, hst1, hend1⟩ := hnx.1 hlt
        cases hstartEq
        obtain ⟨vw, hvw, hs3⟩ := bind_eq_ok hs3
        simp only [hvw, bind_ok] at hs3
        obtain ⟨p, hp, hs3⟩ := bind_eq_ok hs3
        obtain ⟨pk, hpk, hs3⟩ := bind_eq_ok hs3
        unfold scope_backend.PackedNode.impl.kind at hpk
        cases Result.ok_injective hpk
        obtain ⟨bk, hbk, hs3⟩ := bind_eq_ok hs3
        cases bk with
        | true =>
          simp only [↓reduceIte] at hs3
          cases Result.ok_injective hs3
          cases Result.ok_injective h
          exact habs
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          have hWnd := packed_pi_node hinv hvw hp (packedKind_ne_false hbk rfl)
          obtain ⟨⟨dom, rest⟩, hbin, hs3⟩ := bind_eq_ok hs3
          unfold scope_backend.PackedNode.binary at hbin
          obtain ⟨hda, hrb⟩ := Prod.mk.inj (Result.ok_injective hbin)
          rw [hda, hrb] at hWnd
          obtain ⟨i8, hi8, hs3⟩ := bind_eq_ok hs3
          obtain ⟨i9, hi9, hs3⟩ := bind_eq_ok hs3
          obtain ⟨i10, hi10, hs3⟩ := bind_eq_ok hs3
          simp only [lift, bind_ok] at hs3
          have hi7Ge : 0 ≤ iter.start.val := hge
          have hi7Lt : iter.start.val < arity.val := by rw [← hend]; exact hlt
          have hpis' : PisTo W d.ty iter1.start.val.toNat rest := by
            have htn : iter1.start.val.toNat = iter.start.val.toNat + 1 := by omega
            rw [htn]; exact pisTo_snoc hpis hWnd
          by_cases hb0 : (i10 &&& 1#u64) = 0#u64
          · simp only [hb0, ↓reduceIte] at hs3
            obtain ⟨i12, hi12, hs3⟩ := bind_eq_ok hs3
            by_cases hb1 : (i12 &&& 1#u64) = 0#u64
            · simp only [hb1, ↓reduceIte] at hs3
              let i14 := UScalar.wrapping_shl_IScalar 1#u64 iter.start
              cases Result.ok_injective hs3
              have habs' : ∀ idx < 64, (absent ||| i14).val.testBit idx = true → AbsentArg W n idx := by
                intro idx hidx htb
                rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true] at htb
                rcases htb with h1 | h2
                · exact habs idx hidx h1
                · have hi14Spec : i14.val = (1 <<< iter.start.val.toNat) % 2 ^ 64 :=
                    u64_shiftLeft_i32_val iter.start hi7Ge (by omega)
                  have hidxEq : idx = iter.start.val.toNat := by
                    rw [hi14Spec] at h2
                    change ((1 <<< iter.start.val.toNat) % 2 ^ 64).testBit idx = true at h2
                    have hsh : (1 <<< iter.start.val.toNat) % 2 ^ 64 = 1 <<< iter.start.val.toNat := by
                      rw [Nat.shiftLeft_eq, Nat.one_mul]
                      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
                    rw [hsh, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h2
                    exact (decide_eq_true_eq.mp h2).symm
                  subst hidxEq
                  have hi8Val : i8.val = arity.val - 1 :=
                    i32_sub_val hi8 (by change 0 ≤ arity.val - 1; omega)
                      (by change arity.val - 1 ≤ 64; omega)
                  have hi9Val : i9.val = arity.val - 1 - iter.start.val := by
                    rw [i32_sub_val hi9 (by omega) (by omega), hi8Val]
                  have hi10Val := u64_shiftRight_i32_val (by omega) (by omega) hi10
                  have husedBit : used.val.testBit (arity.val.toNat - 1 - iter.start.val.toNat) = false := by
                    have h0v : (i10 &&& 1#u64).val = 0 := congrArg UScalar.val hb0
                    rw [UScalar.val_and] at h0v
                    change i10.val &&& 1 = 0 at h0v
                    rw [Nat.and_one_is_mod] at h0v
                    have htb0 : i10.val.testBit 0 = false := by simp [Nat.testBit_zero, h0v]
                    rw [hi10Val, Nat.testBit_shiftRight] at htb0
                    simpa [show i9.val.toNat + 0 = arity.val.toNat - 1 - iter.start.val.toNat by omega] using htb0
                  have havBody : Avoids W body (arity.val.toNat - 1 - iter.start.val.toNat) :=
                    husedAv (arity.val.toNat - 1 - iter.start.val.toNat) (by omega) husedBit
                  have havRest : Avoids W rest 0 := view_mask_zero_avoids hinv hvw hi12 hb1
                  exact ⟨d, value, hints, arity.val.toNat, body, ty1, dom, rest,
                    hd, hkind, hsafe, hlams, by omega, havBody, hpis, hWnd, havRest⟩
              exact ih en.t en.env en.context en.s en.params en.locals en.local_binders
                en.local_infer en.local_eval en.local_values en.scope en.unsafe_ en.known
                en.config en.string_expansion_supported en.eager en.native en.wanted en.d en.depth en.depth_limit en.budget
                en.admission en.in_whnf en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe en.aborted en.failure
                n i5 v5 ty0 value hints b5 b6 o2 value body arity used rest (absent ||| i14) iter1 i6
                en.packed en.extra en.decl_meta en.env absent' h rfl rfl rfl rfl rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                (by omega) (hend1.trans hend) hpis' habs'
            · simp only [hb1, ↓reduceIte] at hs3
              cases Result.ok_injective hs3
              exact ih en.t en.env en.context en.s en.params en.locals en.local_binders
                en.local_infer en.local_eval en.local_values en.scope en.unsafe_ en.known
                en.config en.string_expansion_supported en.eager en.native en.wanted en.d en.depth en.depth_limit en.budget
                en.admission en.in_whnf en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe en.aborted en.failure
                n i5 v5 ty0 value hints b5 b6 o2 value body arity used rest absent iter1 i6
                en.packed en.extra en.decl_meta en.env absent' h rfl rfl rfl rfl rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                (by omega) (hend1.trans hend) hpis' habs
          · simp only [hb0, ↓reduceIte] at hs3
            cases Result.ok_injective hs3
            exact ih en.t en.env en.context en.s en.params en.locals en.local_binders
              en.local_infer en.local_eval en.local_values en.scope en.unsafe_ en.known
              en.config en.string_expansion_supported en.eager en.native en.wanted en.d en.depth en.depth_limit en.budget
              en.admission en.in_whnf en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe en.aborted en.failure
              n i5 v5 ty0 value hints b5 b6 o2 value body arity used rest absent iter1 i6
              en.packed en.extra en.decl_meta en.env absent' h rfl rfl rfl rfl rfl
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by omega) (hend1.trans hend) hpis' habs
  intro ty1 absent absent' iter i5 v5 ty b5 b6 o2 i6 hge hend hpis habs h
  exact hP en.t en.env en.context en.s en.params en.locals en.local_binders en.local_infer
    en.local_eval en.local_values en.scope en.unsafe_ en.known en.config en.string_expansion_supported
    en.eager en.native en.wanted en.d en.depth en.depth_limit en.budget en.admission en.in_whnf en.first_trial_env
    en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures en.probe en.aborted en.failure n i5 v5 ty value hints b5 b6 o2 value body arity used
    ty1 absent iter i6 en.packed en.extra en.decl_meta en.env absent' h rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hge hend hpis habs

theorem Inv.of_absent_arguments {W G Δ} {en en' : nbe.Engine} {n : U32} {mask : U64}
    (hinv : Inv W G Δ en) (h : nbe.Engine.absent_arguments en n = ok (mask, en')) :
    en' = en ∧ ∀ i < 64, mask.val.testBit i = true → AbsentArg W n i := by
  unfold nbe.Engine.absent_arguments at h
  obtain ⟨hidden, _, h⟩ := bind_eq_ok h
  by_cases hide : hidden = true
  · simp only [hide, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun i _ htb => by simp at htb⟩
  simp only [hide] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun i _ htb => by simp at htb⟩
  | some d =>
    obtain ⟨di, hdi, _, hdiTy, hdiKind, hdiUns, hdiPar⟩ := hinv.world.decl vw n d hvw hr
    cases hk : d.kind with
    | Definition value hints =>
      simp only [hk] at h hdiKind
      cases hu : d.unsafe_ with
      | true =>
        simp only [hu, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, fun i _ htb => by simp at htb⟩
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        cases hp : d.«partial» with
        | true =>
          simp only [hp, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, fun i _ htb => by simp at htb⟩
        | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨⟨body, arity⟩, hlp0, h⟩ := bind_eq_ok h
          obtain ⟨used, hused, h⟩ := bind_eq_ok h
          by_cases hall : used = scope_backend.ALL_VARIABLES
          · simp only [hall, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨rfl, fun i _ htb => by simp at htb⟩
          · simp only [hall, ↓reduceIte] at h
            obtain ⟨absent, hlp1, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨harGe, harLe, hlams⟩ := absent_arguments_loop0_spec hinv (val0 := value)
              (by decide) (by decide) .zero hlp0
            have hsafe : di.Safe := ⟨hdiUns.trans hu, hdiPar.trans hp⟩
            have husedAv : ∀ m < 64, used.val.testBit m = false → Avoids W body m := by
              intro m hm hbf
              by_contra hna
              have ⟨_, hbt⟩ := view_mask_not_all_avoids hinv hvw hused hall m hna
              rw [hbf] at hbt; cases hbt
            have hvwF := view_spec hvw
            rw [hvwF.2.2.1, hvwF.2.2.2.1, hvwF.2.2.2.2.2.1, hvwF.2.2.2.2.1] at hlp1
            refine ⟨rfl, absent_arguments_loop1_spec hinv hdi hdiKind hsafe harGe harLe hlams husedAv
              (by decide : (0 : Int) ≤ (0#i32).val) rfl (hdiTy ▸ .zero) (fun _ _ htb => by simp at htb) hlp1⟩
    | _ =>
      simp only [hk] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, fun i _ htb => by simp at htb⟩

private theorem forall₂_append_e {α β : Type} {R : α → β → Prop}
    {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) :
    List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private theorem param_levels_loop_spec :
    ∀ {iter : core.slice.iter.Iter U32} {u0 u1 : term.Universes}
      {acc levels : alloc.vec.Vec U32} {pre : List U32},
      LevelArenaWF u0.levels →
      LevelMapFlatOK u0 →
      List.Forall₂ (LvlEval (arenaCell u0.levels)) acc.val (paramLevels pre) →
      term.Universes.param_levels_loop iter u0 acc = ok (levels, u1) →
      LevelArenaWF u1.levels ∧ ArenaExtends u0.levels u1.levels ∧ LevelMapFlatOK u1 ∧
      List.Forall₂ (LvlEval (arenaCell u1.levels)) levels.val
        (paramLevels (pre ++ iter.slice.val.drop iter.i)) := by
  have hP : ∀ (iter : core.slice.iter.Iter U32) (u0 : term.Universes) (acc : alloc.vec.Vec U32)
      (res : alloc.vec.Vec U32 × term.Universes),
      term.Universes.param_levels_loop iter u0 acc = ok res →
      ∀ (pre : List U32),
        LevelArenaWF u0.levels →
        LevelMapFlatOK u0 →
        List.Forall₂ (LvlEval (arenaCell u0.levels)) acc.val (paramLevels pre) →
        LevelArenaWF res.2.levels ∧ ArenaExtends u0.levels res.2.levels ∧ LevelMapFlatOK res.2 ∧
        List.Forall₂ (LvlEval (arenaCell res.2.levels)) res.1.val
          (paramLevels (pre ++ iter.slice.val.drop iter.i)) := by
    partial_induct term.Universes.param_levels_loop
    · intro loop ih iter u0 acc res h pre hwf hflat hfor
      dsimp only at h
      obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
      unfold core.slice.iter.IteratorSliceIter.next at hnext
      split at hnext
      · rename_i hlt
        have ⟨ho, hit⟩ := Prod.mk.inj (Result.ok_injective hnext)
        subst ho; subst hit
        have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
        set p := iter.slice[iter.i]'hlt
        obtain ⟨⟨lv, uMid⟩, hlv, h⟩ := bind_eq_ok h
        obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
        obtain ⟨hwf1, hext1, hcell1⟩ := universes_level_spec hwf hlv
        have hflat1 : LevelMapFlatOK uMid := universes_level_uFlat hflat hlv
        have hfor1 : List.Forall₂ (LvlEval (arenaCell uMid.levels)) acc1.val (paramLevels (pre ++ [p])) := by
          rw [vec_push_val hpush, paramLevels, List.map_append]
          exact forall₂_append_e (hfor.imp fun _ _ he => he.mono hext1) (.cons (.param hcell1) .nil)
        obtain ⟨hwf2, hext2, hflat2, hfor2⟩ := ih _ uMid acc1 res h (pre ++ [p]) hwf1 hflat1 hfor1
        have hdropEq : pre ++ [p] ++ iter.slice.val.drop (iter.i + 1) =
            pre ++ iter.slice.val.drop iter.i := by
          rw [List.append_assoc, List.singleton_append, ← List.cons_getElem_drop_succ (h := hlt')]
          rfl
        rw [hdropEq] at hfor2
        exact ⟨hwf2, hext1.trans hext2, hflat2, hfor2⟩
      · rename_i hnlt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        have hresEq : (acc, u0) = res := Result.ok_injective h
        subst hresEq
        have hge : iter.slice.val.length ≤ iter.i := by
          have : ¬ (iter.i < iter.slice.val.length) := by simpa [Slice.len] using hnlt
          omega
        rw [List.drop_eq_nil_of_le hge, List.append_nil]
        exact ⟨hwf, .refl _, hflat, hfor⟩
  intro iter u0 u1 acc levels pre hwf hflat hfor h
  exact hP iter u0 acc (levels, u1) h pre hwf hflat hfor

theorem Inv.of_param_levels {W G Δ} {en : nbe.Engine} {ps : Slice U32}
    {levels : alloc.vec.Vec U32} {u' : term.Universes}
    (hinv : Inv W G Δ en)
    (h : term.Universes.param_levels en.s.u ps = ok (levels, u')) :
    EnginePost W G Δ en { en with s := { en.s with u := u' } } G ∧
    List.Forall₂ (EngineRd { en with s := { en.s with u := u' } }).LvlReads
      levels.val (paramLevels ps.val) := by
  unfold term.Universes.param_levels at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hwf', hext', hflat', hfor'⟩ :=
    param_levels_loop_spec (pre := []) hinv.levels hinv.clearable.uFlat .nil h
  exact ⟨Inv.of_univ_growth hinv hwf' hext' hflat', hfor'.imp fun _ _ h => h⟩

/-! ### 7. `View` Predicates (`is_type`, `is_type_or_literal`, `nat_zero`, `nat_predecessor`) -/

theorem view_is_type_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_type vw v = ok false) : ¬ IsTypeV a := by
  unfold nbe.View.is_type at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hsv := view_val_slot hvw hv1
  cases hr <;> rw [hsv] at * <;> cases ‹some _ = some _› <;> simp [IsTypeV] at h ⊢

theorem view_is_type_or_literal_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_type_or_literal vw v = ok false) : ¬ IsTypeOrLit a := by
  unfold nbe.View.is_type_or_literal at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hsv := view_val_slot hvw hv1
  cases hr <;> rw [hsv] at * <;> cases ‹some _ = some _› <;> simp [IsTypeOrLit] at h ⊢

private theorem nat_zero_match_ne_zero (sp c : U32) (cls : nbe.Class) (kz : Option U32) :
    sp ≠ 0#u32 →
    (match sp with
      | 0#32#uscalar =>
        match cls with
        | nbe.Class.Constructor =>
          core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 (some c) kz
        | _ => ok false
      | _ => ok false) = ok false := by
  split
  · intro hsp0; exact absurd rfl hsp0
  · intro _; rfl

theorem view_nat_zero_spec {W G Δ} {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.nat_zero vw v = ok true) : NatZeroV W a := by
  unfold nbe.View.nat_zero at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hsv := view_val_slot hvw hv1
  have hvwF := view_spec hvw
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c ls cls =>
      by_cases hsp0 : sp = 0#u32
      · subst hsp0
        cases cls with
        | Constructor =>
          have hkn : some c = vw.known.nat_zero := by
            change core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32
              (some c) vw.known.nat_zero = ok true at h
            unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq
              core.cmp.PartialEqU32 core.cmp.impls.PartialEqU32.eq at h
            cases hkz : vw.known.nat_zero with
            | none => rw [hkz] at h; simp at h
            | some z =>
              rw [hkz] at h; simp only [ok.injEq] at h
              congr 1; exact of_decide_eq_true h
          rw [hvwF.2.2.2.2.2.2, hinv.world.known] at hkn
          cases hr with
          | neutral hslot hh hspR =>
            rw [hsv] at hslot; cases hslot
            cases hh with
            | const _ =>
              have hnil : _ = [] := Reads.functional hspR (Reads.spine_zero hinv.cache.spines0)
              rw [hnil]; exact hkn.symm
          | nat ht _ | sort ht _ | str ht | lam ht _ | pi ht _ | lamType ht _ _ | unused ht => rw [hsv] at ht; cases ht
        | Definition | Inductive | Opaque | QuotMk | QuotLift | QuotInd | Recursor =>
          change ok false = ok true at h; cases Result.ok_injective h
      · dsimp only at h
        have hfalse := nat_zero_match_ne_zero sp c cls vw.known.nat_zero hsp0
        exact absurd (Result.ok_injective (hfalse.symm.trans h)) (by decide)
    | _ => simp at h
  | Nat i =>
    simp only [lift, bind_ok] at h
    obtain ⟨arc, harc, h⟩ := bind_eq_ok h
    have hget : en.s.nats.val[i.val]? = some arc := by
      have := vec_index_usize_get harc; rw [hvwF.2.1, cast_u32_usize_val] at this; exact this
    unfold num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero at h
    have hz : arc.val = 0 := of_decide_eq_true (Result.ok_injective h)
    cases hr with
    | nat hslot hn =>
      rw [hsv] at hslot; cases hslot
      obtain ⟨b, hb, hbv⟩ := hn
      rw [hget] at hb; cases hb
      subst hbv; rw [hz]; trivial
    | neutral ht _ _ | sort ht _ | str ht | lam ht _ | pi ht _ | lamType ht _ _ | unused ht => rw [hsv] at ht; cases ht
  | _ => simp at h

theorem Inv.of_nat_predecessor {W G Δ} {en en' : nbe.Engine} {vw : nbe.View}
    {v pv : nbe.V} {a : CVal}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hr : ReadsVal (EngineRd en) v a)
    (hhas : nbe.View.has_nat_predecessor vw v = ok true)
    (hpred : nbe.Engine.nat_predecessor en v = ok (pv, en')) :
    ∃ G' pa, EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') pv pa ∧ NatPredV W a pa ∧
      ScopedBy a.Below pa ∧ UsableBy (G.handles.val v) (G'.handles.val pv) := by
  unfold nbe.View.has_nat_predecessor at hhas
  obtain ⟨v1, hv1, hhas⟩ := bind_eq_ok hhas
  have hsv := view_val_slot hvw hv1
  have hvwF := view_spec hvw
  unfold nbe.Engine.nat_predecessor at hpred
  obtain ⟨vw2, hvw2, hpred⟩ := bind_eq_ok hpred
  simp only [hvw2, bind_ok] at hpred
  obtain ⟨v2, hv2, hpred⟩ := bind_eq_ok hpred
  have hsv2 := view_val_slot hvw2 hv2
  rw [hsv] at hsv2; cases hsv2
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c ls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨b, hb, hhas⟩ := bind_eq_ok hhas
        cases b with
        | false => simp at hhas
        | true =>
          simp only [↓reduceIte] at hhas
          obtain ⟨slen, hslen, hhas⟩ := bind_eq_ok hhas
          have hsl1 : slen = 1#u32 := of_decide_eq_true (Result.ok_injective hhas)
          subst hsl1
          have hkn : some c = W.known.nat_succ := by
            unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq
              core.cmp.PartialEqU32 core.cmp.impls.PartialEqU32.eq at hb
            cases hks : vw.known.nat_succ with
            | none => rw [hks] at hb; simp at hb
            | some s =>
              rw [hks] at hb; simp only [ok.injEq] at hb
              rw [hvwF.2.2.2.2.2.2, hinv.world.known] at hks
              rw [hks]; congr 1; exact of_decide_eq_true hb
          obtain ⟨sl, hsl, hpred⟩ := bind_eq_ok hpred
          obtain ⟨v3, hv3, hpred⟩ := bind_eq_ok hpred
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpred)
          cases hr with
          | neutral hslot hh hspR =>
            rw [hsv] at hslot; cases hslot
            cases hh with
            | const _ =>
              obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
              have hlen1 : vs.length = 1 := by
                obtain ⟨nd, hnd, hvsLen, _⟩ := hspH
                unfold nbe.View.spine_len at hslen
                simp only [lift, bind_ok] at hslen
                obtain ⟨nd2, hnd2, hslen⟩ := bind_eq_ok hslen
                have hndLen : nd2.len = 1#u32 := Result.ok_injective hslen
                have hget := vec_index_usize_get hnd2
                rw [hvwF.2.1, cast_u32_usize_val, hnd] at hget; cases hget
                rw [hndLen] at hvsLen; exact hvsLen
              cases vs with
              | nil => simp at hlen1
              | cons u0 rest =>
                cases rest with
                | cons _ _ => simp at hlen1
                | nil =>
                  cases hfor with
                  | cons hu0 hnil =>
                    cases hnil with
                    | nil =>
                      have hv3Eq : v3 = u0 := by
                        obtain ⟨nd, hnd, hvsLen, hgetA⟩ := hspH
                        obtain ⟨nd2, hnd2, hslLen, hslAt⟩ := view_args_spec hsl
                        have hvw2F := view_spec hvw2
                        rw [hvw2F.2.1] at hnd2 hslAt
                        rw [hnd] at hnd2; cases hnd2
                        have hlenPos : 0 < sl.val.length := by rw [hslLen, ← hvsLen]; simp
                        have hspIdx := Slice.index_usize_spec sl 0#usize hlenPos
                        rw [hv3, WP.spec_ok] at hspIdx
                        have h0 := hslAt 0 hlenPos
                        have h1 := hgetA 0 (by simp)
                        simp only [Nat.add_zero] at h0 h1
                        rw [h1] at h0
                        exact hspIdx.trans (Option.some.inj h0).symm
                      subst hv3Eq
                      have hne := (hinv.neuOrigin v _ sp [v3] hsv hspH).2.1 v3 List.mem_cons_self
                      exact ⟨G, _, EnginePost.refl hinv, hu0, ⟨hkn.symm, rfl⟩,
                        fun k hk => CVal.Below.neutral_arg hk (i := 0) rfl, hne⟩
          | nat ht _ | sort ht _ | str ht | lam ht _ | pi ht _ | lamType ht _ _ | unused ht => rw [hsv] at ht; cases ht
      | _ => simp at hhas
    | _ => simp at hhas
  | Nat i =>
    simp only [lift, bind_ok] at hhas hpred
    obtain ⟨arc, harc, hhas⟩ := bind_eq_ok hhas
    obtain ⟨bz, hbz, hhas⟩ := bind_eq_ok hhas
    have hbzF : bz = false := by
      have := Result.ok_injective hhas; cases bz <;> simp at this ⊢
    subst hbzF
    obtain ⟨arc2, harc2, hpred⟩ := bind_eq_ok hpred
    obtain ⟨one, hone, hpred⟩ := bind_eq_ok hpred
    obtain ⟨sub, hsub, hnatCall⟩ := bind_eq_ok hpred
    have hget : en.s.nats.val[i.val]? = some arc := by
      have := vec_index_usize_get harc; rw [hvwF.2.1, cast_u32_usize_val] at this; exact this
    have hget2 : en.s.nats.val[i.val]? = some arc2 := by
      have := vec_index_usize_get harc2; rw [cast_u32_usize_val] at this; exact this
    rw [hget] at hget2; cases hget2
    unfold num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero at hbz
    have hnz : arc.val ≠ 0 := by
      intro h0
      have hdv : arc.deref.val = 0 := by simpa [alloc.sync.Arc.deref] using h0
      rw [hdv] at hbz; simp at hbz
    have honeV : one.val = 1 := by
      unfold num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one at hone
      cases Result.ok_injective hone; rfl
    have hsubV : sub.val = arc.val - 1 := by
      unfold Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub at hsub
      split at hsub
      · cases Result.ok_injective hsub; rw [honeV]; simp [alloc.sync.Arc.deref]
      · simp at hsub
    obtain ⟨G', hp, hpvR, hGv⟩ := Inv.of_nat hinv hnatCall
    cases hr with
    | nat hslot hn =>
      rw [hsv] at hslot; cases hslot
      obtain ⟨b, hb, hbv⟩ := hn
      rw [hget] at hb; cases hb
      subst hbv
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnz
      have hsubK : sub.val = k := by omega
      rw [hsubK] at hpvR
      refine ⟨G', .nat k, hp, hpvR, ?_, fun _ _ => .nat, by rw [hGv]; exact LocalOrigin.Refines.independent _⟩
      rw [hk]; rfl
    | neutral ht _ _ | sort ht _ | str ht | lam ht _ | pi ht _ | lamType ht _ _ | unused ht => rw [hsv] at ht; cases ht
  | _ => simp at hhas

/-! ### 8. `Derives` Spine and Congruence Reflexivity / Append Helpers -/

theorem Derives.spines_refl {W : World} {Δ : Ctx} {h : CHead} :
    ∀ (xs : List CVal), Derives W Δ (.spines h xs xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => exact .spinesNil
  | append_singleton xs a ih =>
    exact .spinesApp (dir := true) ih (fun _ => .convRefl) (fun hf => nomatch hf)

theorem Derives.congArgs_refl {W : World} {Δ : Ctx} :
    ∀ (xs : List CVal), Derives W Δ (.congArgs xs xs)
  | [] => .congArgsNil
  | _ :: rest => .congArgsCons (dir := true) (fun _ => .congRefl) (fun hf => nomatch hf)
      (Derives.congArgs_refl rest)

theorem Derives.congArgs_append {W : World} {Δ : Ctx} {xs ys : List CVal} {a b : CVal} {dir : Bool}
    (hpre : Derives W Δ (.congArgs xs ys))
    (h1 : dir = true → Derives W Δ (.cong a b))
    (h2 : dir = false → Derives W Δ (.cong b a)) :
    Derives W Δ (.congArgs (xs ++ [a]) (ys ++ [b])) := by
  generalize hf : Form.congArgs xs ys = f at hpre
  induction hpre generalizing xs ys with
  | congArgsNil =>
    cases hf
    exact .congArgsCons h1 h2 .congArgsNil
  | congArgsCons hc1 hc2 _ _ _ ihRest =>
    cases hf
    exact .congArgsCons hc1 hc2 (ihRest h1 h2 rfl)
  | _ => cases hf

end Layered.Nbe.Physical

