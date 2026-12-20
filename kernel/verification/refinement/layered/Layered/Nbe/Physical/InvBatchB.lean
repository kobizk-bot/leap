import Layered.Nbe.Physical.Inv
import Layered.Nbe.Physical.FailureTac
import LeapRefinement.Levels.Universe

/-!
# Batch B Physical Invariant Helpers (`InvBatchB`)

Provides all `Inv` preservation lemmas and helper specifications needed by Batch B
(`Domains`, `ValueType`, `SortProp`):
- `Derives.whnfTrans`, `Derives.isProp_of_whnf`, `Derives.headConst_io`
- `Inv.setDomain`, `Inv.setInsts`, `Inv.setConstTypes`, `Inv.setTypes`, `Inv.setLevelEqs`
- `Inv.of_push_lamType`, `Inv.of_named_empty`, `Inv.of_fresh`, `under_spec`
- `Inv.of_univ_succ`, `Inv.of_univ_imax`, `Inv.of_subst_root`, `Inv.of_level_eq`
  (including both soundness for `true` and zero-completeness for `false`)
- `value_type_expected_spec`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Terms
open Leap.Refinement.Models

namespace Layered.Nbe.Physical

/-! ### 1. Small `Derives` and `Below` Utilities -/

theorem Derives.whnfTrans {W Δ a b c}
    (h1 : Derives W Δ (.whnf a b)) (h2 : Derives W Δ (.whnf b c)) :
    Derives W Δ (.whnf a c) := by
  generalize hJ : Form.whnf a b = J at h1
  induction h1 generalizing a b with
  | whnfRefl =>
    cases hJ; exact h2
  | whnfStep hs _ _ ih =>
    cases hJ; exact .whnfStep hs (ih h2 rfl)
  | _ => cases hJ

theorem Derives.isProp_of_whnf {W Δ a b r}
    (hw : Derives W Δ (.whnf a b)) (hp : Derives W Δ (.isProp b r)) :
    Derives W Δ (.isProp a r) := by
  cases hp with
  | propSort h => exact .propSort (Derives.whnfTrans hw h)
  | propPi h hpi hdom hbp hbd hinst hpr =>
    exact .propPi (Derives.whnfTrans hw h) hpi hdom hbp hbd hinst hpr
  | propYes h hvt hws h0 => exact .propYes (Derives.whnfTrans hw h) hvt hws h0
  | propNo h hvt hws hne => exact .propNo (Derives.whnfTrans hw h) hvt hws hne

theorem Derives.headConst_io {W Δ n us c T}
    (h : Derives W Δ (.constType n us T)) :
    Derives W Δ (.headTy .io (.const n us c) T) := by
  cases h with
  | constType hd hlen hroot hev =>
    exact .headConst hd hlen (fun hc => nomatch hc) (.constType hd hlen hroot hev)

theorem CVal.Below.rigidVar {k : Nat} {D : CVal} (hD : D.Below k) :
    (CVal.rigidVar k D).Below (k + 1) :=
  .neutral (.rigid (Nat.lt_succ_self k) (CVal.Below.mono (Nat.le_succ k) hD))
    (fun _ h => nomatch h)

theorem CVal.Below.lamType_inv {k : Nat} {D : CVal} {σ : CEnv} {b : U32}
    (h : (CVal.lamType D σ b).Below k) : D.Below k ∧ σ.Below k := by
  cases h with
  | lamType hD hσ => exact ⟨hD, hσ⟩

theorem CVal.Below.pi_inv {k : Nat} {d : U32} {σ : CEnv} {b : U32}
    (h : (CVal.pi d σ b).Below k) : σ.Below k := by
  cases h with
  | pi hσ => exact hσ

theorem CVal.Below.lam_inv {k : Nat} {d : U32} {σ : CEnv} {b : U32}
    (h : (CVal.lam d σ b).Below k) : σ.Below k := by
  cases h with
  | lam hσ => exact hσ

theorem CVal.Below.neutral_inv {k : Nat} {h : CHead} {args : List CVal}
    (hb : (CVal.neutral h args).Below k) : h.Below k ∧ ∀ a ∈ args, a.Below k := by
  cases hb with
  | neutral hh ha => exact ⟨hh, ha⟩

theorem value_type_expected_spec {W G Δ} {en en' : nbe.Engine} {v : nbe.V} {f : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.value_type_expected en v = ok (f, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.value_type_expected at h
  exact EnginePost.of_diagnostic hinv h

private theorem slotVal_none_of_ge_b {R : Rd} {v : nbe.V}
    (hge : R.s.vals.val.length ≤ v.val) : R.slotVal v = none := by
  simp [Rd.slotVal, List.getElem?_eq_none hge]

private theorem vec_index_usize_eq_b {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  have hlt : i.val < v.val.length := by
    unfold alloc.vec.Vec.index_usize at h
    cases hg : v.val[i.val]? with
    | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

private theorem readsVal_slotVal_isSome {R : Rd} {v : nbe.V} {a : CVal}
    (h : ReadsVal R v a) : (R.slotVal v).isSome := by
  cases h <;> simp_all

/-! ### 2. `Inv` Cache Setters (`setDomain`, `setInsts`, `setConstTypes`, `setTypes`, `setLevelEqs`) -/

private theorem eq_spec_v_b : KernelModel.EqSpec nbe.V.Insts.CoreCmpEq := fun k q => by
  by_cases h : k = q <;>
    simp [nbe.V.Insts.CoreCmpPartialEqV.eq, h]

private theorem eq_spec_list_b : KernelModel.EqSpec nbe.List.Insts.CoreCmpEq := fun k q => by
  by_cases h : k = q <;>
    simp [nbe.List.Insts.CoreCmpPartialEqList.eq, h]

private theorem eq_spec_pair_u32_u32 :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2, core.cmp.impls.PartialEqU32.eq, ha, hb]

private theorem eq_spec_pair_u32_list :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2, core.cmp.impls.PartialEqU32.eq,
      nbe.List.Insts.CoreCmpPartialEqList.eq, ha, hb]

theorem hashmap_get_mem_v {V : Type}
    {m : std.collections.hash.map.HashMap nbe.V V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : nbe.V} {v : V}
    (h : std.collections.hash.map.HashMap.get nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket nbe.V) nbe.V.Insts.CoreHashHash nbe.V.Insts.CoreCmpEq
      m k = ok (some v)) :
    (k, v) ∈ m.contents.entries := by
  obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_v_b⟩ h
  cases hk0; exact hmem

theorem hashmap_insert_mem_v {V : Type}
    {m m' : std.collections.hash.map.HashMap nbe.V V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : nbe.V} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem eq_spec_v_b h

theorem hashmap_get_mem_u32_list {V : Type}
    {m : std.collections.hash.map.HashMap (U32 × nbe.List) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × nbe.List} {v : V}
    (h : std.collections.hash.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × nbe.List))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq)
      m k = ok (some v)) :
    (k, v) ∈ m.contents.entries := by
  obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_pair_u32_list⟩ h
  cases hk0; exact hmem

theorem hashmap_insert_mem_u32_list {V : Type}
    {m m' : std.collections.hash.map.HashMap (U32 × nbe.List) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × nbe.List} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem eq_spec_pair_u32_list h

theorem hashmap_get_mem_u32_u32 {V : Type}
    {m : std.collections.hash.map.HashMap (U32 × U32) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32} {v : V}
    (h : std.collections.hash.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      m k = ok (some v)) :
    (k, v) ∈ m.contents.entries := by
  obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_pair_u32_u32⟩ h
  cases hk0; exact hmem

theorem hashmap_insert_mem_u32_u32 {V : Type}
    {m m' : std.collections.hash.map.HashMap (U32 × U32) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem eq_spec_pair_u32_u32 h

theorem Inv.setNonNeutral {W G Δ} {en : nbe.Engine}
    {v d : nbe.V} {slot : nbe.Slot}
    (hinv : Inv W G Δ en)
    (guard : ∀ f, en.region = some f → ¬ UScalar.cast .Usize v < f.vals_mark)
    (hget : en.s.vals.val[v.val]? = some slot)
    (other : ∀ h sp, slot.val ≠ .Neutral h sp)
    (domain : slot.val.usesDomainMemo = true →
      ∃ a D, ReadsVal (EngineRd en) v a ∧ ReadsVal (EngineRd en) d D ∧ ScopedBy a.Below D ∧
        UsableBy (G.handles.val v) (G.handles.val d) ∧
        Evidence W G.locals (G.handles.val v) (.dom a D)) :
    let i := UScalar.cast .Usize v
    EnginePost W G Δ en
      { en with s := { en.s with vals := en.s.vals.set i { slot with whnf_or_domain := d } } } G := by
  intro i
  obtain ⟨a, ha⟩ := hinv.valsRead v slot hget
  have hiVal : i.val = v.val := cast_u32_usize_val v
  have hgetI : en.s.vals.val[i.val]? = some slot := hiVal ▸ hget
  have hx := StoreExtends.set_whnf (env := en.env) (w := d) hgetI
  have hlt : i.val < en.s.vals.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
  have hslotEq : ∀ u, (EngineRd { en with s := { en.s with vals := en.s.vals.set i { slot with whnf_or_domain := d } } }).slotVal u =
      (EngineRd en).slotVal u := by
    intro u
    simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt, hgetI]; rfl
    · rw [List.getElem?_set_ne (Ne.symm heq)]
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx (vals := Region.write_slot guard) (fresh := .same hslotEq)⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := hinv.clearable.set_val
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setNonNeutral hget other domain
      valsRead := fun u sl hgetU => by
        rw [alloc.vec.Vec.set_val_eq] at hgetU
        by_cases heq : u.val = i.val
        · have huv : u = v := UScalar.eq_of_val_eq (heq.trans hiVal)
          subst huv; exact ⟨a, ha.mono hx⟩
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
          obtain ⟨a0, ha0⟩ := hinv.valsRead u sl hgetU
          exact ⟨a0, ha0.mono hx⟩
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := fun u h0 sp0 n ls c hsv hh => hinv.valsClass u h0 sp0 n ls c (hslotEq u ▸ hsv) hh
      closureOrigin := closureOrigin_same_slots hinv.closureOrigin hinv.valsRead (.refl _ _) hslotEq
      neuOrigin := fun u h0 sp0 vs hsv hsp =>
        neuOrigin_existing hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (hslotEq u ▸ hsv) hsp
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (hvalsStr := .inr (fun u e hsv => hinv.extra.valsStr u e (hslotEq u ▸ hsv))) }

theorem Inv.setDomain {W G Δ} {en : nbe.Engine}
    {v d : nbe.V} {slot : nbe.Slot} {a D : CVal}
    (hinv : Inv W G Δ en)
    (guard : ∀ f, en.region = some f → ¬ UScalar.cast .Usize v < f.vals_mark)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hdomSlot : slot.val.usesDomainMemo = true)
    (ha : ReadsVal (EngineRd en) v a)
    (hD : ReadsVal (EngineRd en) d D)
    (hsc : ScopedBy a.Below D)
    (hu : UsableBy (G.handles.val v) (G.handles.val d))
    (hev : Evidence W G.locals (G.handles.val v) (.dom a D)) :
    let i := UScalar.cast .Usize v
    EnginePost W G Δ en
      { en with s := { en.s with vals := en.s.vals.set i { slot with whnf_or_domain := d } } } G := by
  exact hinv.setNonNeutral guard hget
    (by intro h sp eq; rw [eq] at hdomSlot; cases hdomSlot)
    (fun _ => ⟨a, D, ha, hD, hsc, hu, hev⟩)

theorem Inv.setInsts {W G Δ} {en : nbe.Engine}
    {l' : table.Lossy 16#u32} {k : U64} {p a v : nbe.V} {vp va vr : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hl' : table.Lossy.insert en.s.insts k v = ok l')
    (hkVal : k.val = p.val * 2 ^ 32 + a.val)
    (hp : ReadsVal (EngineRd en) p vp) (ha : ReadsVal (EngineRd en) a va) (hv : ReadsVal (EngineRd en) v vr)
    (hsc : ScopedBy (fun lvl => vp.Below lvl ∧ va.Below lvl) vr)
    (hu : UsableBy ((G.handles.val p).join (G.handles.val a)) (G.handles.val v))
    (hev : Evidence W G.locals ((G.handles.val p).join (G.handles.val a)) (.inst vp va vr)) :
    EnginePost W G Δ en { en with s := { en.s with insts := l' } } G := by
  obtain ⟨hready', hins⟩ := lossy_insert_spec hinv.clearable.insts hl'
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with insts := l' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setInsts hins hkVal hp ha hv hsc hu hev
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

theorem Inv.setConstTypes {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {l : nbe.List} {t : nbe.V} {us : List Lvl} {τ : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hins : ∀ k' t', (k', t') ∈ m'.contents.entries →
      (k' = (n, l) ∧ t' = t) ∨ (k', t') ∈ en.s.const_types.contents.entries)
    (hl : (EngineRd en).LvlsReads l us) (hτ : ReadsVal (EngineRd en) t τ)
    (hcl : Closed τ) (ho : G.handles.val t = .independent)
    (hev : Evidence W G.locals .independent (.constType n us τ)) :
    EnginePost W G Δ en { en with s := { en.s with const_types := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with const_types := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setConstTypes hins hl hτ hcl ho hev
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

theorem Inv.setTypes {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {v t : nbe.V} {a τ : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hins : ∀ v' t', (v', t') ∈ m'.contents.entries →
      (v' = v ∧ t' = t) ∨ (v', t') ∈ en.s.types.contents.entries)
    (ha : ReadsVal (EngineRd en) v a) (hτ : ReadsVal (EngineRd en) t τ)
    (hsc : ScopedBy a.Below τ)
    (hu : UsableBy (G.handles.val v) (G.handles.val t))
    (hev : Evidence W G.locals (G.handles.val v) (.vtype .io a τ)) :
    EnginePost W G Δ en { en with s := { en.s with types := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with types := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setTypes hins ha hτ hsc hu hev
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

theorem Inv.setLevelEqs {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {a b : U32} {r : Bool} {u v : Lvl}
    (hinv : Inv W G Δ en)
    (hins : ∀ k' r', (k', r') ∈ m'.contents.entries →
      (k' = (a, b) ∧ r' = r) ∨ (k', r') ∈ en.s.level_eqs.contents.entries)
    (hu : (EngineRd en).LvlReads a u) (hv : (EngineRd en).LvlReads b v)
    (ht : r = true → u = v)
    (hf : r = false → (a = 0#u32 ∨ b = 0#u32) → u ≠ v) :
    EnginePost W G Δ en { en with s := { en.s with level_eqs := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with level_eqs := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setLevelEqs hins hu hv ht hf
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

/-! ### 3. `push_lamType`, `named_empty`, `fresh`, `under` -/

theorem Inv.of_push_lamType {W G Δ} {en en' : nbe.Engine}
    {d : nbe.V} {env1 : nbe.EnvId} {b : U32} {v : nbe.V} {D : CVal} {σ : CEnv} {oNew : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hD : ReadsVal (EngineRd en) d D)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hpush : nbe.Engine.push en (.LamType d env1 b) = ok (v, en'))
    (hud : UsableBy oNew (G.handles.val d))
    (hue : UsableBy oNew (G.handles.env env1))
    (hfree : HasFree W b → ∃ c, oNew = .dependent c) (hbW : ∃ N, Avoids W b N) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.lamType D σ b) ∧
      G'.handles.val v = oNew := by
  obtain ⟨hvLen, hvalsEq, hslot, heq, hx, hcl1⟩ := push_spec hpush
  let G' := G.withVal v oNew
  have hg : GhostExtends G G' (EngineRd en) :=
    Ghost.withVal_extends (slotVal_none_of_ge_b (Nat.le_of_eq hvLen.symm))
  have hGv : G'.handles.val v = oNew := by simp [G', Ghost.withVal]
  have hread : ReadsVal (EngineRd en') v (.lamType D σ b) :=
    .lamType hslot (hD.mono hx) (hrep.mono hx)
  have hc' : CacheOK W G' (EngineRd en') :=
    hinv.cache.of_growth hx hg (by rw [heq])
      (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
      (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
      (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.listTables.mono hx
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx hg (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  refine ⟨G', ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx
        (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
        (fresh := .other hvalsEq (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))⟩,
    hread, hGv⟩
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.same hx hg (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx hg (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      levels := by rw [heq]; exact hinv.levels
      clearable := hcl1 hinv.clearable
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hread
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
      valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun _ _ _ _ h' => by cases h')
      closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq
        (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen
        (fun d' env' body' h' => by
          cases h'
          rw [hGv, hg.valOrigin hD, hg.envOrigin hrep]
          exact ⟨hud, hue, hfree⟩)
        (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h'; exact hbW)
      neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen
        (fun _ _ _ h' _ => by cases h')
      localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
      frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')))
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

/-- `nbe.Engine.named` with an empty universe-level slice simply calls `nbe.Engine.constant`
with list `0#u32`. -/
theorem Inv.of_named_empty {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32} {v : nbe.V}
    (hinv : Inv W G Δ en) (hs : s.val = [])
    (h : nbe.Engine.named en n s = ok (v, en')) :
    ∃ G' c, EnginePost W G Δ en en' G' ∧
      W.ClassFits n c ∧
      ReadsVal (EngineRd en') v (.neutral (.const n [] c) []) ∧
      G'.handles.val v = .independent := by
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, e1⟩, hl, h⟩ := bind_eq_ok h
  unfold nbe.Engine.list at hl
  have hlen : Slice.len s = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hs])
  simp only [hlen, ↓reduceIte] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
  have hlvls : (EngineRd en).LvlsReads 0#u32 [] := ⟨emptyU32Slice, hinv.cache.lists0, .nil⟩
  exact Inv.of_constant hinv hlvls h


private theorem fresh_shape {en en' : nbe.Engine} {lv : U32} {ty v : nbe.V}
    (bound : ty.val < U32.max) (h : nbe.Engine.fresh en lv ty = ok (v, en')) :
    (∃ t, en' = { en with s := { en.s with vars := t } } ∧
      (∀ f, en.region = some f → t = en.s.vars) ∧
      ∀ k w, TableHas t k w → TableHas en.s.vars k w) ∨
    (en' = { en with s := { en.s with vars := en'.s.vars, vals := en'.s.vals }, region := en'.region } ∧
      v.val = en.s.vals.val.length ∧
      en'.s.vals.val = en.s.vals.val ++ [⟨.Neutral (.Var lv ty) 0#u32, nbe.NONE, nbe.NONE⟩] ∧
      (∀ k w, TableHas en'.s.vars k w → (k.val = lv.val * 2 ^ 32 + ty.val ∧ w = v) ∨
        TableHas en.s.vars k w) ∧
      ScratchEdit en.region en'.region (fun t u =>
        en'.s.vars = en.s.vars ∧ u = { t with vars := u.vars } ∧
        (TableClearable t.vars → TableClearable u.vars) ∧
        ∀ k w, TableHas u.vars k w → (k.val = lv.val * 2 ^ 32 + ty.val ∧ w = v) ∨ TableHas t.vars k w)) := by
  unfold nbe.Engine.fresh at h
  obtain ⟨⟨⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  simp only [nbe.region.Engine.in_region, bind_ok] at h
  split at h
  · rename_i active
    obtain ⟨f, frame⟩ : ∃ f, en.region = some f := by
      cases eq : en.region with
      | none => rw [eq] at active; cases active
      | some f => exact ⟨f, rfl⟩
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some w =>
      cases Result.ok_injective h
      exact .inl ⟨_, rfl, fun _ _ => rfl, fun _ _ mem => mem⟩
    | none =>
      obtain ⟨⟨_, e1⟩, pushed, h⟩ := bind_eq_ok h
      obtain ⟨_, inserted, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨len, vals, _, eq, _, _⟩ := push_spec pushed
      have present : e1.region = some f := by rw [eq]; exact frame
      simp only [nbe.region.Engine.insert_var, core.option.Option.as_mut, present, bind_ok] at inserted
      obtain ⟨_, ins, inserted⟩ := bind_eq_ok inserted
      cases Result.ok_injective inserted
      refine .inr ⟨by rw [eq], len, vals, fun _ _ mem => .inr (by rw [eq] at mem; exact mem), ?_⟩
      rw [frame]
      refine ⟨_, rfl, by rw [eq], rfl, fun ready => ready.insert (pack_ne_empty_right hkey bound) ins, ?_⟩
      intro k w hit
      rcases table_insert_has ins hit with ⟨rfl, rfl⟩ | keep
      · exact .inl ⟨pack_val hkey, rfl⟩
      · exact .inr keep
  rename_i inactive
  obtain ⟨⟨p, t⟩, hprobe, h⟩ := bind_eq_ok h
  have htSub : ∀ k w, TableHas t k w → TableHas en.s.vars k w := (probe_has hprobe).1
  cases p with
  | Found v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨t, rfl, fun f hf => False.elim (inactive (by rw [hf]; rfl)), htSub⟩
  | Vacant slot =>
    obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hvLen, hvalsEq, hslot, he1, hx1, hcl1⟩ := push_spec hpush
    refine .inr ⟨by rw [he1], hvLen, hvalsEq, ?_, ?_⟩
    · intro k w hit
      rcases insert_at_has ht1 hit with ⟨rfl, rfl⟩ | keep
      · exact .inl ⟨pack_val hkey, rfl⟩
      · rw [he1] at keep; exact .inr (htSub k w keep)
    · have frame : en.region = none := by
        cases eq : en.region with
        | none => rfl
        | some f => rw [eq] at inactive; exact absurd rfl inactive
      rw [he1, frame]
      rfl

/-- `nbe.Engine.fresh` interns a rigid variable `Val.Neutral (.Var lv ty) 0#u32` with origin
`G.handles.val ty`, preserving `Inv` and `EnginePost`. -/
theorem Inv.of_fresh {W G Δ} {en en' : nbe.Engine} {lv : U32} {ty v : nbe.V} {D : CVal}
    (hinv : Inv W G Δ en) (hD : ReadsVal (EngineRd en) ty D)
    (h : nbe.Engine.fresh en lv ty = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.rigidVar lv.val D) ∧
      G'.handles.val v = G.handles.val ty := by
  obtain ⟨hslot, hx, hcl', hvarsOk', _, _, _, _⟩ :=
    fresh_spec hinv.clearable hinv.cache.vars hinv.intern.vars (val_read_lt_max hinv.clearable hD) h
  rcases fresh_shape (val_read_lt_max hinv.clearable hD) h with ⟨t, rfl, pres, htSub⟩ | ⟨he1, hvLen, hvalsEq, hvars, edit⟩
  · have hsp0 : SpineHandles (EngineRd en) 0#u32 [] := SpineHandles.zero hinv.cache.spines0
    have hGv : G.handles.val v = G.handles.val ty := by
      have h1 := (hinv.neuOrigin v (.Var lv ty) 0#u32 [] hslot hsp0).1
      simpa [headOrigin, LocalOrigin.joinList, LocalOrigin.join_independent_right] using h1
    have hread : ReadsVal (EngineRd { en with s := { en.s with vars := t } }) v (.rigidVar lv.val D) :=
      .neutral (hx.vals v _ hslot) (.rigid (hD.mono hx)) (.spine_zero (hx.spines _ _ hinv.cache.spines0))
    have hc' : CacheOK W G (EngineRd { en with s := { en.s with vars := t } }) :=
      hinv.cache.of_growth hx (.refl _ _) rfl
        (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
        (same_vals_dom hinv.cache hx (.refl _ _) rfl)
        (same_vals_red hinv.cache hx (.refl _ _) rfl)
        rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
        rfl rfl rfl (fun _ _ h => h)
        ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
        ⟨hinv.cache.vars.mono hx htSub, hinv.cache.varsOrigin_mono hx (.refl _ _) htSub⟩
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
    refine ⟨G, ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .growth hx (tables := by intro f hf _; rw [pres f hf])⟩,
      hread, hGv⟩
    exact
      { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
        intern := hinv.intern.same hx (.refl _ _) rfl rfl
        binders := hinv.binders.mono hx (.refl _ _) rfl
        reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
        levels := hinv.levels
        clearable := hcl'
        localEvalClearable := hinv.localEvalClearable
        cache := hc'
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
  · let G' := G.withVal v (G.handles.val ty)
    have hg : GhostExtends G G' (EngineRd en) :=
      Ghost.withVal_extends (slotVal_none_of_ge_b (Nat.le_of_eq hvLen.symm))
    have hGv : G'.handles.val v = G.handles.val ty := by simp [G', Ghost.withVal]
    have hGty : G'.handles.val ty = G.handles.val ty := hg.valOrigin hD
    have hread : ReadsVal (EngineRd en') v (.rigidVar lv.val D) :=
      .neutral hslot (.rigid (hD.mono hx)) (.spine_zero (hx.spines _ _ hinv.cache.spines0))
    have hvarsOrig' : ∀ (k : U64) (w : nbe.V), TableHas en'.s.vars k w →
        ∃ (l0 : U32) (ty0 : nbe.V), k.val = l0.val * 2 ^ 32 + ty0.val ∧
          ((EngineRd en').slotVal w).isSome ∧ ((EngineRd en').slotVal ty0).isSome ∧
          UsableBy (G'.handles.val ty0) (G'.handles.val w) := by
      intro k w hhas
      rcases hvars k w hhas with ⟨key, rfl⟩ | hold'
      · exact ⟨lv, ty, key, by simp [hslot], readsVal_slotVal_isSome (hD.mono hx), by rw [hGv, hGty]; exact .refl _⟩
      · obtain ⟨l0, ty0, hk0, hw0, hty0, hu0⟩ := hinv.cache.varsOrigin k w hold'
        obtain ⟨xw, hxw⟩ := Option.isSome_iff_exists.mp hw0
        obtain ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp hty0
        exact ⟨l0, ty0, hk0, by rw [hx.vals w xw hxw]; rfl, by rw [hx.vals ty0 xt hxt]; rfl,
          by rw [hg.vals ty0 xt hxt, hg.vals w xw hxw]; exact hu0⟩
    have hEq' : en'.s = { en.s with vars := en'.s.vars, vals := en'.s.vals } ∧
        en'.env = en.env ∧ en'.t = en.t ∧ en'.packed = en.packed ∧ en'.extra = en.extra ∧
        en'.decl_meta = en.decl_meta ∧
        en'.known = en.known ∧ en'.locals = en.locals ∧ en'.context = en.context ∧ en'.d = en.d ∧
        en'.params = en.params ∧ en'.scope = en.scope ∧ en'.unsafe_ = en.unsafe_ ∧
        en'.local_eval = en.local_eval ∧ en'.trial_evals = en.trial_evals := by
      rw [he1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hEs, hEenv, hEt, hEpacked, hEextra, hEdm, hEknown, hElocs, hEctx, hEd, hEpar, hEsc, hEuns, hEle, hEtrial⟩ := hEq'
    have hRdS : (EngineRd en').s = { en.s with vars := en'.s.vars, vals := en'.s.vals } := hEs
    have hc' : CacheOK W G' (EngineRd en') :=
      hinv.cache.of_growth hx hg (by rw [hRdS])
        (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
        (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
        (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
        (by rw [hRdS])
        (fun _ _ hk => by rw [hRdS] at hk; exact hk)
        (fun _ _ hk => by rw [hRdS] at hk; exact hk)
        (by rw [hRdS])
        (fun _ _ hk => by rw [hRdS] at hk; exact hk)
        (fun _ _ hk => by rw [hRdS] at hk; exact hk)
        (by rw [hRdS]) (by rw [hRdS]) (by rw [hRdS])
        (fun _ _ hk => by rw [hRdS] at hk; exact hk)
        ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [hRdS] at hk; exact hk),
          hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [hRdS] at hk; exact hk)⟩
        ⟨hvarsOk', hvarsOrig'⟩
        ⟨hinv.cache.heads.mono hx hEenv (fun _ _ hk => by rw [hRdS] at hk; exact hk),
          hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [hRdS] at hk; exact hk)⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [hRdS] at hk; exact hk),
          hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [hRdS] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [hRdS] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [hRdS] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [hRdS] at hk; exact hk)
          (fun _ _ hk => by rw [hRdS] at hk; exact hk)
          (fun _ _ hk => by rw [hRdS] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [hRdS]))
        (hinv.cache.constLists.mono hx (by rw [hRdS]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [hRdS] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [hRdS]))
        (hinv.cache.substLists.mono hx (by rw [hRdS]))
        ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [hRdS] at hk; exact hk),
          hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [hRdS] at hk; exact hk)⟩
        (hinv.cache.envChain.mono_same_envs (by rw [hRdS]))
        (hinv.cache.substRoots_mono hx hg (by rw [hRdS]))
        (by rw [hRdS])
        (hinv.cache.keyEnv.mono_same hx hg
          (by rw [hRdS]) (by rw [hRdS]) (by rw [hRdS]) (by rw [hRdS]) (by rw [hRdS]) (by rw [hRdS]))
        (by rw [hRdS])
        (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [hRdS] at hk; exact hk))
    refine ⟨G', ⟨?_, hx, hg, hEenv, hEt, hEpacked, hEextra, hEdm, hEknown, hElocs,
      by rw [hEs], by rw [hEs], hEpar, hEsc, hEuns, hEctx, hEd, by rw [hEs], by rw [hEs],
      by
        rw [he1] at hx ⊢
        exact Region.Effect.growth hx (.edit edit)
          (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
          (fresh := .other hvalsEq (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
          (tables := by intro f hf _; rw [Region.edited_table edit hf]; rfl)⟩,
      hread, hGv⟩
    have scratch : InternState W G' Δ.context en' := by
      apply hinv.intern.update hx hg hEenv edit
      rintro t u ⟨_, shape, preserve, mem⟩ mark old
      rw [shape]
      refine { old with ready := { old.ready with vars := preserve old.ready.vars }, vars := ?_ }
      intro k w hit
      rcases mem k w hit with ⟨key, rfl⟩ | keep
      · exact ⟨lv, ty, key, hslot, readsVal_slotVal_isSome (hD.mono hx), by rw [hGv, hGty]; exact .refl _⟩
      · exact old.vars k w keep
    exact
      { intern := scratch
        binders := hinv.binders.mono hx hg (by rw [he1])
        reverseKeys := hinv.reverseKeys.same hx (by rw [he1]) (by rw [he1]) edit.mark
        world := hinv.world.of_same_static hEt hEpacked hEextra hEdm hEenv hEknown hElocs hEctx
        levels := by rw [hEs]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := hEle ▸ hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hread
        envsRead := envsRead_same_envs hinv.envsRead hx (by rw [hRdS])
        envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [hRdS])
        valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun _ _ _ _ h' => by cases h')
        closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq
          (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h')
          (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
        neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen
          (fun h0 sp0 vs h' hsp0 => by
            cases h'
            have hvs : vs = [] := hsp0.functional (SpineHandles.zero (hx.spines _ _ hinv.cache.spines0))
            subst hvs
            refine ⟨?_, (fun _ hm => nomatch hm), trivial⟩
            simp [headOrigin, hGv, hGty, LocalOrigin.joinList, LocalOrigin.join_independent_right])
        localHead := localHead_mono hinv.localHead hx hg (by rw [hRdS])
        frame := frame_mono hinv.frame hg (by rw [hEs]) hEpar
          hEsc hEuns
        localEval := localEval_mono hinv.localEval hx hg hEle
        trialEvals := trialEvals_mono hinv.trialEvals hx hg hEtrial
        spinesPos := by rw [hEs]; exact hinv.spinesPos
        extra := hinv.extra.mono hx hg (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) rfl
          (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')))
          (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) (by rw [he1]) }

/-- `nbe.Engine.under` allocates a fresh rigid variable at depth `en.d`, increments `d` by 1,
calls `f`, and decrements `d` back to `en.d` on both `Ok` and `Err` exits; a refusal of `f` leaves with the
binder recorded at the restored depth. -/
theorem under_spec {T T2 : Type}
    {inst : core.ops.function.FnOnce T2 (nbe.Engine × nbe.V) ((core.result.Result T nbe.Fail) × nbe.Engine)}
    {W G Δ} {en en' : nbe.Engine} {dom : nbe.V} {D : CVal} {f : T2}
    {r : core.result.Result T nbe.Fail}
    (hinv : Inv W G Δ en) (hD : ReadsVal (EngineRd en) dom D)
    (h : nbe.Engine.under inst en dom f = ok (r, en')) :
    ∃ G1 en1 x d1 r0 en2,
      EnginePost W G Δ en en1 G1 ∧
      ReadsVal (EngineRd en1) x (.rigidVar en.d.val D) ∧
      G1.handles.val x = G.handles.val dom ∧
      d1.val = en.d.val + 1 ∧
      Inv W G1 Δ { en1 with d := d1 } ∧
      inst.call_once f ({ en1 with d := d1 }, x) = ok (r0, en2) ∧
      (∀ G2, EnginePost W G1 Δ { en1 with d := d1 } en2 G2 →
        EnginePost W G Δ en en' G2 ∧
        EngineRd en' = EngineRd en2 ∧
        match r0 with
        | .Ok v => r = .Ok v
        | .Err _ => ∃ f, r = .Err f ∧ nbe.diagnostic.Engine.binder_failure { en2 with d := en.d } dom = ok (f, en')) := by
  unfold nbe.Engine.under at h
  obtain ⟨⟨x, self1⟩, hfr, h⟩ := bind_eq_ok h
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, self2⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hxRead, hGx⟩ := Inv.of_fresh hinv hD hfr
  have hd1Val : d1.val = en.d.val + 1 := by
    rw [← Result.ok_injective hd1]
    change (self1.d.wrapping_add 1#u32).val = _
    rw [hp1.sameD]
    exact u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr)
  have hinv1d : Inv W G1 Δ { self1 with d := d1 } :=
    { world := hp1.inv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hp1.inv.intern
      binders := hp1.inv.binders
      reverseKeys := hp1.inv.reverseKeys
      levels := hp1.inv.levels
      clearable := hp1.inv.clearable
      localEvalClearable := hp1.inv.localEvalClearable
      cache := hp1.inv.cache
      valsRead := hp1.inv.valsRead
      envsRead := hp1.inv.envsRead
      envOrigin := hp1.inv.envOrigin
      valsClass := hp1.inv.valsClass
      closureOrigin := hp1.inv.closureOrigin
      neuOrigin := hp1.inv.neuOrigin
      localHead := hp1.inv.localHead
      frame := frame_mono hp1.inv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := hp1.inv.localEval
      trialEvals := hp1.inv.trialEvals
      spinesPos := hp1.inv.spinesPos
      extra := hp1.inv.extra.mono (.refl _) (.refl _ _) }
  refine ⟨G1, self1, x, d1, r0, self2, hp1, hxRead, hGx, hd1Val, hinv1d, hcall, fun G2 hp2 => ?_⟩
  have hd2Eq : d2 = en.d := by
    have hsd : self2.d = d1 := hp2.sameD
    have hge1 : (1#u32 : U32).val ≤ self2.d.val := by
      change 1 ≤ self2.d.val; rw [hsd, hd1Val]; omega
    rw [← Result.ok_injective hd2]
    apply UScalar.eq_of_val_eq
    change (UScalar.wrapping_sub self2.d 1#u32).val = en.d.val
    rw [uscalar_wrapping_sub_val _ _ hge1, hsd, hd1Val]
    change en.d.val + 1 - 1 = en.d.val
    omega
  have hp2Full : EnginePost W G Δ en { self2 with d := d2 } G2 := by
    have hinv2d : Inv W G2 Δ { self2 with d := d2 } :=
      { world := hp2.inv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
        intern := hp2.inv.intern
        binders := hp2.inv.binders
        reverseKeys := hp2.inv.reverseKeys
        levels := hp2.inv.levels
        clearable := hp2.inv.clearable
        localEvalClearable := hp2.inv.localEvalClearable
        cache := hp2.inv.cache
        valsRead := hp2.inv.valsRead
        envsRead := hp2.inv.envsRead
        envOrigin := hp2.inv.envOrigin
        valsClass := hp2.inv.valsClass
        closureOrigin := hp2.inv.closureOrigin
        neuOrigin := hp2.inv.neuOrigin
        localHead := hp2.inv.localHead
        frame := frame_mono hp2.inv.frame (.refl _ _) rfl rfl rfl rfl
        localEval := hp2.inv.localEval
        trialEvals := hp2.inv.trialEvals
        spinesPos := hp2.inv.spinesPos
        extra := hp2.inv.extra.mono (.refl _) (.refl _ _) }
    exact
      { inv := hinv2d
        ext := hp1.ext.trans hp2.ext
        ghost := hp1.ghost.trans hp2.ghost hp1.ext
        sameEnv := hp2.sameEnv.trans hp1.sameEnv
        sameT := hp2.sameT.trans hp1.sameT
        samePacked := hp2.samePacked.trans hp1.samePacked
        sameExtra := hp2.sameExtra.trans hp1.sameExtra
        sameDeclMeta := hp2.sameDeclMeta.trans hp1.sameDeclMeta
        sameKnown := hp2.sameKnown.trans hp1.sameKnown
        sameLocalsVec := hp2.sameLocalsVec.trans hp1.sameLocalsVec
        sameContext := hp2.sameContext.trans hp1.sameContext
        sameGeneration := hp2.sameGeneration.trans hp1.sameGeneration
        sameParams := hp2.sameParams.trans hp1.sameParams
        sameScope := hp2.sameScope.trans hp1.sameScope
        sameUnsafe := hp2.sameUnsafe.trans hp1.sameUnsafe
        sameSynContext := hp2.sameSynContext.trans hp1.sameSynContext
        sameD := hd2Eq
        sameNative := hp2.sameNative.trans hp1.sameNative
        sameVerdictKnown := hp2.sameVerdictKnown.trans hp1.sameVerdictKnown
        effect := hp1.effect.trans
          ⟨hp2.effect.idle, hp2.effect.wasIdle, hp2.effect.trial, hp2.effect.active, hp2.effect.fresh⟩ hp1.ext hp2.ext hp2.ghost }
  cases r0 with
  | Ok v0 =>
    unfold core.result.Result.is_err at h
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hp2Full, rfl, rfl⟩
  | Err e0 =>
    unfold core.result.Result.is_err at h
    simp only [bind_ok, ↓reduceIte] at h
    obtain ⟨⟨f1, self3⟩, hbf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hbfPost := EnginePost.of_binder_failure hp2Full.inv hbf
    obtain ⟨_, hself3Eq⟩ := binder_failure_engine_eq hbf
    exact ⟨hp2Full.trans hbfPost, by rw [hself3Eq], ⟨f1, rfl, hd2Eq ▸ hbf⟩⟩

/-! ### 4. Universe Level Construction (`term.Universes.succ` & `term.Universes.imax`) -/

theorem Inv.of_univ_growth {W G Δ} {en : nbe.Engine} {u' : term.Universes}
    (hinv : Inv W G Δ en)
    (hw' : LevelArenaWF u'.levels)
    (hext : ArenaExtends en.s.u.levels u'.levels)
    (huFlat : LevelMapFlatOK u') :
    EnginePost W G Δ en { en with s := { en.s with u := u' } } G := by
  let en' := { en with s := { en.s with u := u' } }
  have hx : StoreExtends (EngineRd en) (EngineRd en') :=
    { levels := hext
      vals := fun _ _ h => h
      envs := fun _ _ h => h
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun _ _ h => h
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hc' : CacheOK W G (EngineRd en') :=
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
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hw'
      clearable := { hinv.clearable with uFlat := huFlat }
      localEvalClearable := hinv.localEvalClearable
      cache := hc'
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

theorem Inv.of_univ_succ {W G Δ} {en : nbe.Engine} {l l' : U32} {u' : term.Universes} {ul : Lvl}
    (hinv : Inv W G Δ en) (hl : (EngineRd en).LvlReads l ul)
    (h : term.Universes.succ en.s.u l = ok (l', u')) :
    EnginePost W G Δ en { en with s := { en.s with u := u' } } G ∧
      (EngineRd { en with s := { en.s with u := u' } }).LvlReads l' ul.succ := by
  unfold term.Universes.succ at h
  obtain ⟨hw', hext, hcell⟩ := universes_level_spec hinv.levels h
  exact ⟨Inv.of_univ_growth hinv hw' hext (universes_level_uFlat hinv.clearable.uFlat h), .succ hcell (hl.mono hext)⟩

theorem Inv.of_univ_imax {W G Δ} {en : nbe.Engine} {a b l' : U32} {u' : term.Universes} {ua ub : Lvl}
    (hinv : Inv W G Δ en)
    (ha : (EngineRd en).LvlReads a ua) (hb : (EngineRd en).LvlReads b ub)
    (h : term.Universes.imax en.s.u a b = ok (l', u')) :
    EnginePost W G Δ en { en with s := { en.s with u := u' } } G ∧
      (EngineRd { en with s := { en.s with u := u' } }).LvlReads l' (ua.imax ub) := by
  unfold term.Universes.imax at h
  obtain ⟨⟨o, a1, m1⟩, hmk, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect, ofOption] at hi1
  | some idx =>
    simp only [core.option.Option.expect, ofOption] at hi1
    have hidx : idx = i1 := Result.ok_injective hi1
    subst hidx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hw', hext, hev⟩ := make_imax_lvlEval hinv.levels ha hb hmk
    exact ⟨Inv.of_univ_growth hinv hw' hext (make_imax_uFlat hinv.clearable.uFlat hmk), hev⟩

/-! ### 5. `identity_levels` and `subst_root` -/

private theorem substOf_map_param (ps : List U32) :
    substOf ps (ps.map Lvl.param) = id := by
  funext φ p
  simp only [substOf, id_eq]
  cases hfind : (ps.zip (ps.map Lvl.param)).find? (·.1 == p) with
  | none => rfl
  | some q =>
    have hpred := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hqp : q.1 = p := by simpa using hpred
    have hzip : ∀ {xs : List U32} {x : U32 × Lvl}, x ∈ xs.zip (xs.map Lvl.param) → x.2 = Lvl.param x.1 := by
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons a xs' ih =>
        intro x hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · rfl
        · exact ih hm'
    simp only [hzip hmem, hqp, Lvl.param]

private theorem identity_levels_loop_spec {s : nbe.Store} :
    ∀ {ps ls : List U32} {us : List Lvl}
      (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter U32)),
      iter.fst.slice.val.drop iter.fst.i = ps →
      iter.snd.slice.val.drop iter.snd.i = ls →
      ps.length = ls.length →
      List.Forall₂ (LvlEval (arenaCell s.u.levels)) ls us →
      nbe.View.identity_levels_loop iter s = ok (Sum.inl ()) →
      us = ps.map Lvl.param := by
  partial_induct nbe.View.identity_levels_loop
  intro loop ih ps ls us iter ha hb hlen hfor h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
  dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  cases ps with
  | nil =>
    cases ls with
    | nil =>
      cases hfor; rfl
    | cons _ _ => simp at hlen
  | cons p ps' =>
    cases ls with
    | nil => simp at hlen
    | cons l ls' =>
      cases hfor with
      | @cons _ u _ us' hl hfor' =>
        have hltA : iter.fst.i < iter.fst.slice.val.length := by
          have := congrArg List.length ha; simp at this; omega
        have hltB : iter.snd.i < iter.snd.slice.val.length := by
          have := congrArg List.length hb; simp at this; omega
        have hltAl : iter.fst.i < iter.fst.slice.len := by simpa [Slice.len] using hltA
        have hltBl : iter.snd.i < iter.snd.slice.len := by simpa [Slice.len] using hltB
        simp only [hltAl, hltBl, ↓reduceDIte, bind_ok] at hnext
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        have hgetA : iter.fst.slice[iter.fst.i] = p := by
          have h0 : (iter.fst.slice.val.drop iter.fst.i)[0]? = some p := by rw [ha]; rfl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hltA] at h0
          exact Option.some.inj h0
        have hgetB : iter.snd.slice[iter.snd.i] = l := by
          have h0 : (iter.snd.slice.val.drop iter.snd.i)[0]? = some l := by rw [hb]; rfl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hltB] at h0
          exact Option.some.inj h0
        rw [hgetA, hgetB] at h
        simp only [lift, bind_ok] at h
        obtain ⟨u0, hu0, h1⟩ := bind_eq_ok h
        obtain ⟨b0, hb0, h2⟩ := bind_eq_ok h1
        have hcell : arenaCell s.u.levels l.val = some u0 := by
          unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index at hu0
          have hg := arenaCell_of_get hu0
          rw [cast_u32_usize_val] at hg; exact hg
        cases b0 with
        | false => simp at h2
        | true =>
          simp only [↓reduceIte] at h2
          have huParam : u0 = .Param p := by
            cases u0 with
            | Param q =>
              simp only at hb0
              split at hb0
              · rename_i hqp; subst hqp; rfl
              · cases Result.ok_injective hb0
            | Zero | Succ _ | Max _ _ | IMax _ _ => cases Result.ok_injective hb0
          have hcell' : arenaCell s.u.levels l.val = some (.Param p) := huParam ▸ hcell
          have huEq : u = Lvl.param p := hl.functional (.param hcell')
          have hdropA : iter.fst.slice.val.drop (iter.fst.i + 1) = ps' := by
            rw [← List.drop_drop, ha]; rfl
          have hdropB : iter.snd.slice.val.drop (iter.snd.i + 1) = ls' := by
            rw [← List.drop_drop, hb]; rfl
          have htail := ih ⟨⟨iter.fst.slice, iter.fst.i + 1⟩, ⟨iter.snd.slice, iter.snd.i + 1⟩⟩
            hdropA hdropB (by simpa using hlen) hfor' h2
          rw [huEq, htail]; rfl

theorem identity_levels_spec {en : nbe.Engine} {vw : nbe.View}
    {params : Slice U32} {levels : nbe.List} {us : List Lvl}
    (hvw : nbe.Engine.view en = ok vw)
    (hl : (EngineRd en).LvlsReads levels us)
    (hid : nbe.View.identity_levels vw params levels = ok true) :
    us = params.val.map Lvl.param ∧ params.val.length = us.length := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.identity_levels at hid
  obtain ⟨lvls1, hlvls1, hid⟩ := bind_eq_ok hid
  cases hlenNe : (Slice.len params != Slice.len lvls1) with
  | true =>
    simp only [hlenNe, ↓reduceIte] at hid; cases Result.ok_injective hid
  | false =>
    simp only [hlenNe, Bool.false_eq_true, ↓reduceIte] at hid
    have hlenVal : params.val.length = lvls1.val.length := by
      have h1 : Slice.len params = Slice.len lvls1 := by
        simpa [bne_iff_ne] using hlenNe
      exact congrArg UScalar.val h1
    obtain ⟨it0, hit0, hid⟩ := bind_eq_ok hid
    obtain ⟨itZ, hitZ, hid⟩ := bind_eq_ok hid
    obtain ⟨res, hloop, hid⟩ := bind_eq_ok hid
    cases res with
    | inr _ => cases Result.ok_injective hid
    | inl u =>
      cases u
      obtain ⟨sl, hsl, hfor⟩ := hl
      have hslEq : lvls1 = sl := by
        unfold nbe.View.levels at hlvls1
        simp only [lift, bind_ok] at hlvls1
        have hget := vec_index_usize_eq_b hlvls1
        rw [hs, cast_u32_usize_val, hsl] at hget
        exact (Option.some.inj hget).symm
      subst hslEq
      unfold core.slice.Slice.iter at hit0
      cases Result.ok_injective hit0
      simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        bind_ok] at hitZ
      cases Result.ok_injective hitZ
      have hus := identity_levels_loop_spec (s := en.s)
        (iter := { fst := { slice := params, i := 0 }, snd := { slice := lvls1, i := 0 } })
        (by simp) (by simp) hlenVal hfor (by rw [← hs]; exact hloop)
      exact ⟨hus, by rw [hus, List.length_map]⟩

private theorem nbe_id_spec_b {len : Usize} {out : U32} (h : nbe.id len = ok out) :
    out.val = len.val ∧ out ≠ nbe.NONE := by
  obtain ⟨hval, hlt⟩ := nbe_id_spec h
  refine ⟨hval, fun heq => ?_⟩
  have hmax : nbe.NONE.val = 4294967295 := by unfold nbe.NONE; decide
  have hU32 : U32.max = 4294967295 := by scalar_tac
  have : out.val = 4294967295 := (congrArg UScalar.val heq).trans hmax
  omega

private theorem vec_clone_u32_val_b {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact congrArg Slice.val hsp.symm

/-- Allocate the substitution and its root together. A root reconstructed from a
captured key uses the same allocation as a fresh declaration lookup. -/
theorem Inv.allocateSubst {W G Δ} {en result : nbe.Engine} {n : U32} {levels : nbe.List}
    {d : DeclInfo} {us : List Lvl} {key : U64} {s1 i2 : U32} {aArc : alloc.sync.Arc (Slice U32)}
    {v1 : alloc.vec.Vec nbe.EnvNode} {v3 : alloc.vec.Vec nbe.Subst}
    (hinv : Inv W G Δ en) (hd : W.decl n = some d) (hl : (EngineRd en).LvlsReads levels us)
    (hkey : table.pack n levels = ok key) (haArcVal : aArc.val = d.params)
    (hs1 : nbe.id (alloc.vec.Vec.len en.s.substs) = ok s1)
    (hi2 : nbe.env_id (alloc.vec.Vec.len en.s.envs) = ok i2)
    (hv1 : alloc.vec.Vec.push en.s.envs ⟨i2, 0#u32, 0#u32, s1, i2, nbe.ROOT, 0#u64⟩ = ok v1)
    (hv3 : alloc.vec.Vec.push en.s.substs ⟨aArc, levels, i2⟩ = ok v3)
    (htSub : nbe.region.Engine.insert_subst_id
      { en with s := { en.s with envs := v1, substs := v3 } } key s1 = ok result) :
    ∃ G', EnginePost W G Δ en result G' ∧ result.first_trial_env = en.first_trial_env ∧
      SubstEntry W (EngineRd result) key s1 ∧
      EnvRep (EngineRd result) i2
        (.mk (some (if d.params.length = us.length then substOf d.params us else id)) []) ∧
      G'.handles.env i2 = .independent := by
  obtain ⟨shape, clear, appended, edit, put⟩ := insert_subst_effect
    (e := { en with s := { en.s with envs := v1, substs := v3 } })
    hinv.clearable.subst_ids (pack_ne_empty_right hkey (list_read_lt_max hinv.clearable hl)) htSub
  rw [shape]
  have hs1Props : s1.val = en.s.substs.val.length ∧ s1 ≠ nbe.NONE := nbe_id_spec_b hs1
  have hi2Env := env_id_spec hi2
  have hi2Props : i2.val = en.s.envs.val.length ∧ i2 ≠ nbe.NONE :=
    ⟨hi2Env.1, fun heq => by
      have h1 : i2.val = nbe.NONE.val := congrArg UScalar.val heq
      have h2 : nbe.NONE.val = U32.max := by
        simp [nbe.NONE, core.num.U32.MAX, U32.max, U32.numBits, U32.rMax]
      have h3 : U32.max = 2 ^ 32 - 1 := by
        simp [U32.max, U32.numBits]
      omega⟩
  have hi2Fw : frameWord i2 = nbe.NONE := frameWord_of_lt hi2Env.2
  let newEnvNode : nbe.EnvNode :=
    { parent := i2, value := 0#u32, len := 0#u32, subst := s1,
      link := i2, pruned := nbe.ROOT, presence := 0#u64 }
  let newSubst : nbe.Subst := { params := aArc, levels := levels, root := i2 }
  have hv1Val : v1.val = en.s.envs.val ++ [newEnvNode] := by
    unfold alloc.vec.Vec.push at hv1
    dsimp only at hv1
    split at hv1
    · cases Result.ok_injective hv1; simp [newEnvNode]
    · simp at hv1
  have hv3Val : v3.val = en.s.substs.val ++ [newSubst] := by
    unfold alloc.vec.Vec.push at hv3
    dsimp only at hv3
    split at hv3
    · cases Result.ok_injective hv3; simp [newSubst]
    · simp at hv3
  let en1 : nbe.Engine :=
    { en with s := { en.s with envs := v1, substs := v3, subst_ids := result.s.subst_ids },
              region := result.region, region_subst_keys := result.region_subst_keys }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun e nd hnd => by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd ⊢
        obtain ⟨raw, hraw, rfl⟩ := hnd
        have hlt := (List.getElem?_eq_some_iff.mp hraw).1
        exact ⟨raw, by change v1.val[e.val]? = some raw; rw [hv1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun _ _ h => h
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun idx sb hsb => by
        have hlt := (List.getElem?_eq_some_iff.mp hsb).1
        change v3.val[idx]? = some sb
        rw [hv3Val, List.getElem?_append_left hlt]; exact hsb
      locals := fun _ _ h => h }
  let G' := G.withEnv i2 .independent
  have hi2Fresh : (EngineRd en).envAt i2 = none := by
    simp [Rd.envAt, List.getElem?_eq_none (Nat.le_of_eq hi2Props.1.symm)]
  have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hi2Fresh
  have hGi2 : G'.handles.env i2 = .independent := by simp [G', Ghost.withEnv]
  have hnewEnvAt : (EngineRd en1).envAt i2 = some (Rd.EnvCore.ofNode newEnvNode) := by
    simp only [Rd.envAt, Option.map_eq_some_iff]
    refine ⟨newEnvNode, ?_, rfl⟩
    change v1.val[i2.val]? = some newEnvNode
    rw [hv1Val, hi2Props.1, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hnewSubstAt : en1.s.substs.val[s1.val]? = some newSubst := by
    change v3.val[s1.val]? = some newSubst
    rw [hv3Val, hs1Props.1, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hrepNew : EnvRep (EngineRd en1) i2 (CEnv.mk (some (if d.params.length = us.length then substOf d.params us else id)) []) :=
    .root hnewEnvAt (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) rfl
      (.inr ⟨hs1Props.2, newSubst, us, hnewSubstAt, hx.lvls hl,
        by simp [newSubst, haArcVal]⟩)
  have hch1 : EnvChainOK (EngineRd en1) := by
    intro e nd he hfs hne0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he
    obtain ⟨raw, hraw, rfl⟩ := he
    change v1.val[e.val]? = some raw at hraw
    rw [hv1Val] at hraw
    by_cases hlt : e.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      obtain ⟨bn, hbn, h1, h2, hpar⟩ := hinv.cache.envChain e _ (by simp [Rd.envAt, hraw]) hfs hne0
      refine ⟨bn, hx.envs _ _ hbn, h1, h2, ?_⟩
      rcases hpar with h3 | ⟨pn, hpn, h4, h5, h6, h7⟩
      · exact .inl h3
      · exact .inr ⟨pn, hx.envs _ _ hpn, h4, h5, h6, h7⟩
    · have hle := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_append, List.length_singleton] at hle
      have heLen : e.val = en.s.envs.val.length := by omega
      rw [heLen, List.getElem?_append_right (Nat.le_refl _)] at hraw
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw; exact absurd (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) hne0
  have hsroots1 : SubstRootsOK (EngineRd en1) ∧ G'.handles.env nbe.ROOT = .independent ∧
      ∀ (idx : Nat) (sb : nbe.Subst), en1.s.substs.val[idx]? = some sb →
        G'.handles.env sb.root = .independent := by
    obtain ⟨⟨rn0, hrn0, h1, h2, h3⟩, hsr⟩ := hinv.cache.substRoots
    refine ⟨⟨⟨rn0, hx.envs _ _ hrn0, h1, h2, h3⟩, fun idx sb hsb => ?_⟩,
      (hg.envs _ _ hrn0).trans hinv.cache.substRootsOrigin.1, fun idx sb hsb => ?_⟩
    · change v3.val[idx]? = some sb at hsb
      rw [hv3Val] at hsb
      by_cases hlt : idx < en.s.substs.val.length
      · rw [List.getElem?_append_left hlt] at hsb
        obtain ⟨rn, hrn, ha', hb', hc'⟩ := hsr idx sb hsb
        exact ⟨rn, hx.envs _ _ hrn, ha', hb', hc'⟩
      · have hle := (List.getElem?_eq_some_iff.mp hsb).1
        simp only [List.length_append, List.length_singleton] at hle
        have hidxEq : idx = en.s.substs.val.length := by omega
        rw [hidxEq, List.getElem?_append_right (Nat.le_refl _)] at hsb
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hsb
        subst hsb
        exact ⟨Rd.EnvCore.ofNode newEnvNode, hnewEnvAt,
          by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw], rfl, hs1Props.1.trans hidxEq.symm⟩
    · change v3.val[idx]? = some sb at hsb
      rw [hv3Val] at hsb
      by_cases hlt : idx < en.s.substs.val.length
      · rw [List.getElem?_append_left hlt] at hsb
        obtain ⟨rn, hrn, _, _, _⟩ := hsr idx sb hsb
        exact (hg.envs _ _ hrn).trans (hinv.cache.substRootsOrigin.2 idx sb hsb)
      · have hle := (List.getElem?_eq_some_iff.mp hsb).1
        simp only [List.length_append, List.length_singleton] at hle
        have hidxEq : idx = en.s.substs.val.length := by omega
        rw [hidxEq, List.getElem?_append_right (Nat.le_refl _)] at hsb
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hsb
        subst hsb; exact hGi2
  have hkey1 : KeyEnvCacheOK W G' (EngineRd en1) :=
    hinv.cache.keyEnv.mono hx hg (fun _ _ h => h) (fun _ h => h)
      (fun e raw hraw => by
        change v1.val[e.val]? = some raw at hraw
        rw [hv1Val] at hraw
        by_cases hlt : e.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
        · have hle := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_append, List.length_singleton] at hle
          have heLen : e.val = en.s.envs.val.length := by omega
          rw [heLen, List.getElem?_append_right (Nat.le_refl _)] at hraw
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw; exact .inr ⟨rfl, .inl hi2Fw⟩)
      (fun _ h _ => h) (fun _ _ _ h => h) (fun _ _ h => h)
  have entry : SubstEntry W (EngineRd en1) key s1 :=
    ⟨n, levels, d, newSubst, pack_val hkey, hs1Props.2, hd, hnewSubstAt, haArcVal, rfl⟩
  have hsids1 : SubstIdsOK W (EngineRd en1) := by
    intro k s0 hhas
    rcases appended k s0 hhas with ⟨rfl, rfl⟩ | hold
    · exact entry
    · exact SubstEntry.mono (hinv.cache.substIds k s0 hold) hx
  have hcl1 : StoreClearable en1.s := by
    have envBound : v1.val.length ≤ U32.max := by
      rw [hv1Val, List.length_append, List.length_singleton, ← hi2Props.1]
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
    have substBound : v3.val.length ≤ U32.max := by
      rw [hv3Val, List.length_append, List.length_singleton, ← hs1Props.1]
      exact Nat.succ_le_of_lt (nbe_id_spec hs1).2
    exact { hinv.clearable with
      subst_ids := clear
      envsBound := envBound
      substsBound := substBound
      initialized := fun hs => ⟨(hinv.clearable.initialized hs).1, by
        change v1.val ≠ []
        simp [hv1Val]⟩ }
  have hc' : CacheOK W G' (EngineRd en1) :=
    hinv.cache.of_growth hx hg rfl
      (same_vals_whnf hinv.cache hx hg rfl)
      (same_vals_dom hinv.cache hx hg rfl)
      (same_vals_red hinv.cache hx hg rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono hg (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx hg (fun _ h => h)⟩
      hch1 hsroots1 rfl hkey1 rfl hsids1
  have henvsRead1 : EnvsReadOK (EngineRd en1) := by
    refine ⟨fun e0 nd he0 => ?_, ?_⟩
    · simp only [Rd.envAt, Option.map_eq_some_iff] at he0
      obtain ⟨raw, hraw, rfl⟩ := he0
      change v1.val[e0.val]? = some raw at hraw
      rw [hv1Val] at hraw
      by_cases hlt : e0.val < en.s.envs.val.length
      · rw [List.getElem?_append_left hlt] at hraw
        obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw])
        exact ⟨σ0, hσ0.mono hx⟩
      · have hle := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_append, List.length_singleton] at hle
        have heEq : e0 = i2 := UScalar.eq_of_val_eq (by omega)
        subst heEq; exact ⟨_, hrepNew⟩
    · change v1.val[nbe.NONE.val]? = none
      rw [hv1Val]
      have hge : en.s.envs.val.length ≤ nbe.NONE.val :=
        List.getElem?_eq_none_iff.mp hinv.envsRead.2
      have hltNone : en.s.envs.val.length < nbe.NONE.val := by
        have : i2.val ≠ nbe.NONE.val := fun heq => hi2Props.2 (UScalar.eq_of_val_eq heq)
        omega
      exact List.getElem?_eq_none (by simp; omega)
  have henvOrigin1 : EnvOriginOK G' (EngineRd en1) := by
    intro e0 σ0 j v0 hrep0 hcell0
    obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
    by_cases heq : e0 = i2
    · subst heq
      cases hcell0 with
      | consZero he _ hne => rw [hnewEnvAt] at he; cases he; exact absurd (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) hne
      | consSucc he _ hne _ => rw [hnewEnvAt] at he; cases he; exact absurd (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) hne
      | dense he hne _ _ _ => rw [hnewEnvAt] at he; cases he; exact absurd (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) hne
      | frame he hne _ _ _ _ _ => rw [hnewEnvAt] at he; cases he; exact absurd (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) hne
      | chain he hne _ _ _ _ _ => rw [hnewEnvAt] at he; cases he; exact absurd (by simp [Rd.EnvCore.ofNode, newEnvNode, hi2Fw]) hne
    · have hndOld : (EngineRd en).envAt e0 = some nd0 := by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd0 ⊢
        obtain ⟨raw, hraw, rfl⟩ := hnd0
        change v1.val[e0.val]? = some raw at hraw
        rw [hv1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact ⟨raw, hraw, rfl⟩
        · have hle := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_append, List.length_singleton] at hle
          exact absurd (UScalar.eq_of_val_eq (by omega)) heq
      obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hndOld
      have hcellOld := hcell0.back_of_envRep hx hσOld
      rw [hg.envOrigin hσOld]
      exact hinv.envOrigin e0 σOld j v0 hσOld hcellOld
  refine ⟨G', ⟨?_, hx, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx (.edit edit)
      (envs := fun _ _ _ _ p => p.envs.trans ⟨_, hv1Val.symm⟩)
      (tables := by intro f hf _; rw [Region.edited_table edit hf]; rfl)⟩,
    rfl, entry, hrepNew, hGi2⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.addSubst hx hg rfl entry edit
      binders := hinv.binders.mono hx hg rfl
      reverseKeys := hinv.reverseKeys.insert hx edit.mark hs1Props.1
        (by change v3.val.length = _; rw [hv3Val, List.length_append, List.length_singleton, hs1Props.1])
        entry put
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := henvsRead1
      envOrigin := henvOrigin1
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead hg rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx hg rfl
      localHead := localHead_mono hinv.localHead hx hg rfl
      frame := frame_mono hinv.frame hg rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx hg rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx hg rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx hg }

/-- `nbe.Engine.subst_root` returns a root environment handle representing `CEnv.IsRoot d.params us`
with independent origin, preserving `Inv` and `EnginePost` on both `Ok` and `Err`. -/
theorem Inv.of_subst_root {W G Δ} {en en' : nbe.Engine} {n : U32} {levels : nbe.List}
    {d : DeclInfo} {us : List Lvl} {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en)
    (hd : W.decl n = some d) (hl : (EngineRd en).LvlsReads levels us)
    (hlen : d.params.length = us.length)
    (h : nbe.Engine.subst_root en n levels = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok root =>
        ∃ σ, EnvRep (EngineRd en') root σ ∧ σ.IsRoot d.params us ∧
          G'.handles.env root = .independent := by
  unfold nbe.Engine.subst_root at h
  obtain ⟨⟨rd, enDecl⟩, hrd, h1⟩ := bind_eq_ok h
  obtain ⟨hpDecl, hDeclOk⟩ := hinv.of_decl hrd
  cases rd with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact ⟨G, hpDecl, (by receipt)⟩
  | Ok declVal =>
    obtain ⟨henDecl, hgetDecl⟩ := hDeclOk declVal rfl
    subst enDecl
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h1
    have hvd : nbe.View.decl vw n = ok (some declVal) := by
      have ⟨_, _, _, _, henv, _, _⟩ := view_spec hvw
      unfold nbe.View.decl; rw [henv]; exact hgetDecl
    obtain ⟨di, hdi, hdiP, _, _, _, _⟩ := hinv.world.decl vw n declVal hvw hvd
    rw [hd] at hdi; cases hdi
    obtain ⟨bid, hbid, h⟩ := bind_eq_ok h
    cases bid with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hus, _⟩ := identity_levels_spec hvw hl hbid
      have hderef : (alloc.vec.Vec.deref declVal.params).val = d.params := by
        simp [alloc.vec.Vec.deref, hdiP]
      rw [hderef] at hus
      have hrootRep : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := by
        obtain ⟨⟨rn, hrn, hfs, hln, hsub⟩, _⟩ := hinv.cache.substRoots
        exact .root hrn hfs hln (.inl ⟨hsub, rfl⟩)
      refine ⟨G, EnginePost.refl hinv, CEnv.empty, hrootRep,
        ⟨rfl, by rw [hus, substOf_map_param]; rfl⟩, hinv.cache.substRootsOrigin.1⟩
    | false =>
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some s1 =>
        simp only [lift, bind_ok] at h
        obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨n0, ls0, d0, sb0, hk0, hs1Ne, hd0, hsb0, hpar0, hls0⟩ :=
          hinv.intern.substId hinv.cache.substIds ho
        obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val hkey).symm.trans hk0)
        rw [hd] at hd0; cases hd0
        have hsbGet := vec_index_usize_eq_b hsb
        rw [cast_u32_usize_val, hsb0] at hsbGet
        cases hsbGet
        obtain ⟨rn, hrn, hfs, hln, hsubEq⟩ := hinv.cache.substRoots.2 s1.val sb hsb0
        have hsubEq' : rn.subst = s1 := UScalar.eq_of_val_eq hsubEq
        have hsr : (EngineRd en).SubstOptReads rn.subst (some (substOf d.params us)) :=
          .inr ⟨hsubEq'.symm ▸ hs1Ne, sb, us, hsubEq'.symm ▸ hsb0, hls0.symm ▸ hl,
            by rw [hpar0, ite_eq_left hlen]⟩
        refine ⟨G, EnginePost.refl hinv, CEnv.mk (some (substOf d.params us)) [],
          .root hrn hfs hln hsr, ⟨rfl, rfl⟩, hinv.cache.substRootsOrigin.2 s1.val sb hsb0⟩
      | none =>
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
        obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
        obtain ⟨aArc, haArc, h⟩ := bind_eq_ok h
        obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
        obtain ⟨result, htSub, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have haArcVal : aArc.val = d.params := by
          have hv2Val : v2.val = declVal.params.val := vec_clone_u32_val_b hv2
          unfold core.convert.IntoFrom.into core.convert.FromArcSliceVec at haArc
          cases Result.ok_injective haArc
          change v2.val = d.params
          rw [hv2Val, hdiP]
        obtain ⟨G', post, _, _, read, origin⟩ :=
          hinv.allocateSubst hd hl hkey haArcVal hs1 hi2 hv1 hv3 htSub
        rw [ite_eq_left hlen] at read
        exact ⟨G', post, _, read, ⟨rfl, rfl⟩, origin⟩

/-! ### 6. `level_eq` Soundness (`true → u = v`) and Zero-Completeness (`false → u ≠ 0`) -/

theorem lvlEval_to_valueReads {source : verified_arena.Arena level_ast.Univ}
    {a : U32} {u : Lvl} (h : LvlEval (arenaCell source) a u) (ρ : Assign) :
    ValueReads source ρ a (u ρ) := by
  induction h with
  | zero hi => exact .zero hi
  | param hi => exact .param hi
  | succ hi _ ih => exact .succ hi ih
  | max hi _ _ ih₁ ih₂ => exact .max hi ih₁ ih₂
  | imax hi _ _ ih₁ ih₂ =>
    simpa only [Lvl.imax] using ValueReads.imax hi ih₁ ih₂

theorem verified_universe_equivalent_sound_lvlEval
    {source : verified_arena.Arena level_ast.Univ} {a b : U32} {u v : Lvl}
    (hu : LvlEval (arenaCell source) a u) (hv : LvlEval (arenaCell source) b v)
    (h : verified_universe.equivalent source a b = ok true) :
    u = v := by
  unfold verified_universe.equivalent at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  cases b1 with
  | false => simp at h
  | true =>
    have hc1 := compare_sound source a b _ hb1
    have hc2 := compare_sound source b a _ h
    funext ρ
    have hempty : assignment [] ρ = ρ := by funext p; rfl
    have hle1 : u ρ ≤ v ρ := by
      apply hc1 ρ (u ρ) (v ρ)
      · simpa [alloc.vec.Vec.deref, hempty] using lvlEval_to_valueReads hu ρ
      · simpa [alloc.vec.Vec.deref, hempty] using lvlEval_to_valueReads hv ρ
    have hle2 : v ρ ≤ u ρ := by
      apply hc2 ρ (v ρ) (u ρ)
      · simpa [alloc.vec.Vec.deref, hempty] using lvlEval_to_valueReads hv ρ
      · simpa [alloc.vec.Vec.deref, hempty] using lvlEval_to_valueReads hu ρ
    omega

theorem verified_universe_less_or_equal_sound_lvlEval
    {source : verified_arena.Arena level_ast.Univ} {a b : U32} {u v : Lvl}
    (hu : LvlEval (arenaCell source) a u) (hv : LvlEval (arenaCell source) b v)
    (h : verified_universe.less_or_equal source a b = ok true) :
    ∀ ρ, u ρ ≤ v ρ := by
  have hc := compare_sound source a b _ h
  intro ρ
  have hempty : assignment [] ρ = ρ := by funext p; rfl
  apply hc ρ (u ρ) (v ρ)
  · simpa [alloc.vec.Vec.deref, hempty] using lvlEval_to_valueReads hu ρ
  · simpa [alloc.vec.Vec.deref, hempty] using lvlEval_to_valueReads hv ρ

private def zeroPoly : alloc.vec.Vec (Option U32 × U32) :=
  alloc.slice.Slice.into_vec
    (Std.Array.to_slice (Array.make 1#usize [ (none, 0#u32) ] : Array (Option U32 × U32) 1#usize))

private theorem zeroPoly_val : zeroPoly.val = [(none, 0#u32)] := rfl

private theorem arena_try_get_of_cell {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {x : α}
    (hc : arenaCell a i.val = some x) : verified_arena.Arena.try_get ArenaRecord.record a i = ok (some x) := by
  unfold arenaCell at hc
  split at hc
  · dsimp only at hc
    split at hc
    · rename_i hle hex
      have hspec := Classical.choose_spec hex
      rw [hc] at hspec
      have hEq : Usize.ofNatCore i.val _ = i := UScalar.eq_of_val_eq rfl
      simpa [hEq] using hspec
    · cases hc
  · cases hc

private theorem usize_zero_add_one : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
  apply UScalar.eq_of_val_eq
  have fits : 1 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with hbits | hbits <;>
      simp [Usize.max, Usize.numBits, hbits]
  exact usize_wrapping_succ_val 0#usize (len := 1) (by decide) fits

private theorem zeroPoly_len : alloc.vec.Vec.len zeroPoly = 1#usize :=
  UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, zeroPoly_val])

private theorem zeroPoly_deref_len : Slice.len (alloc.vec.Vec.deref zeroPoly) = 1#usize :=
  UScalar.eq_of_val_eq (by simp [Slice.len, alloc.vec.Vec.deref, zeroPoly_val])

private theorem zeroPoly_deref_idx0 :
    Slice.index_usize (alloc.vec.Vec.deref zeroPoly) 0#usize = ok (none, 0#u32) := by
  simp [Slice.index_usize, alloc.vec.Vec.deref, zeroPoly_val]

private theorem zeroPoly_idx0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option U32 × U32))
      zeroPoly 0#usize = ok (none, 0#u32) := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, zeroPoly_val]

private theorem merge_zeroPoly :
    verified_universe.merge zeroPoly (alloc.vec.Vec.deref zeroPoly) = ok (some (), zeroPoly) := by
  have hlt0 : (0#usize : Usize) < 1#usize := by decide
  have hfk : verified_universe.find_key (alloc.vec.Vec.deref zeroPoly) none = ok (some 0#usize) := by
    unfold verified_universe.find_key
    rw [verified_universe.find_key_loop.eq_def]
    simp [zeroPoly_deref_len, hlt0, zeroPoly_deref_idx0, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have hins : verified_universe.insert zeroPoly (none, 0#u32) = ok (some (), zeroPoly) := by
    unfold verified_universe.insert
    change (do
      let o1 ← verified_universe.find_key (alloc.vec.Vec.deref zeroPoly) none
      match o1 with
      | none => _
      | some index => do
        let (_, i1) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option U32 × U32)) zeroPoly index
        if i1 < 0#u32 then do
          let (_, b) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option U32 × U32)) zeroPoly index
          ok (some (), b (none, 0#u32))
        else ok (some (), zeroPoly)) = ok (some (), zeroPoly)
    rw [hfk, bind_ok]
    change (do
      let (_, i1) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option U32 × U32)) zeroPoly 0#usize
      if i1 < 0#u32 then do
        let (_, b) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option U32 × U32)) zeroPoly 0#usize
        ok (some (), b (none, 0#u32))
      else ok (some (), zeroPoly)) = ok (some (), zeroPoly)
    rw [zeroPoly_idx0, bind_ok]
    change (if (0#u32 : U32) < 0#u32 then _ else ok (some (), zeroPoly)) = ok (some (), zeroPoly)
    rw [ite_eq_right (by decide)]
  unfold verified_universe.merge
  rw [verified_universe.merge_loop.eq_def]
  change (if (0#usize : Usize) < Slice.len (alloc.vec.Vec.deref zeroPoly) then do
    let m ← Slice.index_usize (alloc.vec.Vec.deref zeroPoly) 0#usize
    let (o, lhs1) ← verified_universe.insert zeroPoly m
    match o with
    | some _ => do
      let index1 ← lift (Usize.wrapping_add 0#usize 1#usize)
      verified_universe.merge_loop (alloc.vec.Vec.deref zeroPoly) lhs1 index1
    | none => ok (none, lhs1)
  else ok (some (), zeroPoly)) = ok (some (), zeroPoly)
  rw [zeroPoly_deref_len, ite_eq_left hlt0, zeroPoly_deref_idx0, bind_ok, hins, bind_ok]
  change (do
    let index1 ← lift (Usize.wrapping_add 0#usize 1#usize)
    verified_universe.merge_loop (alloc.vec.Vec.deref zeroPoly) zeroPoly index1) = ok (some (), zeroPoly)
  rw [usize_zero_add_one, lift, bind_ok]
  rw [verified_universe.merge_loop.eq_def]
  simp [zeroPoly_deref_len]

private theorem classify_zeroPoly :
    verified_universe.classify (alloc.vec.Vec.deref zeroPoly) = ok verified_universe.Classification.Zero := by
  have hlt0 : (0#usize : Usize) < 1#usize := by decide
  have hloop1 : verified_universe.classify_loop (alloc.vec.Vec.deref zeroPoly) none 1#usize =
      ok (Sum.inr none) := by
    rw [verified_universe.classify_loop.eq_def]
    simp [zeroPoly_deref_len]
  have hloop0 : verified_universe.classify_loop (alloc.vec.Vec.deref zeroPoly) none 0#usize =
      ok (Sum.inr none) := by
    rw [verified_universe.classify_loop.eq_def]
    simp only [zeroPoly_deref_len, ite_eq_left hlt0, zeroPoly_deref_idx0, bind_ok]
    change (if (0#u32 : U32) > 0#u32 then ok (Sum.inl ())
      else do
        let variable1 ← if core.option.Option.is_some (none : Option U32) = true then ok none else ok none
        let index1 ← lift (Usize.wrapping_add 0#usize 1#usize)
        verified_universe.classify_loop (alloc.vec.Vec.deref zeroPoly) variable1 index1) = ok (Sum.inr none)
    rw [ite_eq_right (by decide), ite_eq_right (by decide), bind_ok, usize_zero_add_one, lift, bind_ok]
    exact hloop1
  unfold verified_universe.classify
  rw [hloop0, bind_ok]

private theorem polynomial_le_zeroPoly :
    verified_level.polynomial_le zeroPoly zeroPoly 0#usize = ok true := by
  have hdom : verified_level.has_dominator none 0#u32 zeroPoly 0#usize = ok true := by
    rw [verified_level.has_dominator.eq_def]
    simp [alloc.vec.Vec.index_usize, zeroPoly_val, verified_level.monomial_le]
  have hle1 : verified_level.polynomial_le zeroPoly zeroPoly 1#usize = ok true := by
    rw [verified_level.polynomial_le.eq_def]
    simp [zeroPoly_len]
  rw [verified_level.polynomial_le.eq_def]
  change (if (0#usize : Usize) = alloc.vec.Vec.len zeroPoly then ok true
    else do
      let (key, value) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option U32 × U32)) zeroPoly 0#usize
      let head ← verified_level.has_dominator key value zeroPoly 0#usize
      if head = true then do
        let i1 ← lift (Usize.wrapping_add 0#usize 1#usize)
        verified_level.polynomial_le zeroPoly zeroPoly i1
      else ok false) = ok true
  rw [zeroPoly_len, ite_eq_right (by decide), zeroPoly_idx0, bind_ok]
  change (do
    let head ← verified_level.has_dominator none 0#u32 zeroPoly 0#usize
    if head = true then do
      let i1 ← lift (Usize.wrapping_add 0#usize 1#usize)
      verified_level.polynomial_le zeroPoly zeroPoly i1
    else ok false) = ok true
  rw [hdom, bind_ok, ite_eq_left rfl, usize_zero_add_one, lift, bind_ok]
  exact hle1

private theorem normalize_of_zero {source : verified_arena.Arena level_ast.Univ}
    (hw : LevelArenaWF source) (choices : Slice (U32 × Bool)) :
    ∀ {a : U32} {u : Lvl}, LvlEval (arenaCell source) a u → u = Lvl.zero →
      verified_universe.normalize source a choices = ok (some (.Ok zeroPoly)) := by
  intro a u h hu0
  induction h with
  | @zero l hi =>
    rw [verified_universe.normalize.eq_def]
    simp only [lift, bind_ok]
    have hget : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord source (UScalar.cast .Usize l) = ok (some _) := arena_try_get_of_cell (i := UScalar.cast .Usize l) (by rw [cast_u32_usize_val]; exact hi)
    rw [hget]
    simp only [bind_ok]
    rfl
  | @param l p _ =>
    have h1 := congrFun hu0 (fun _ => 1)
    simp [Lvl.param, Lvl.zero] at h1
  | @succ l a ua _ _ _ =>
    have h1 := congrFun hu0 (fun _ => 1)
    simp [Lvl.succ, Lvl.zero] at h1
  | @max l a b ua ub hi ha hb iha ihb =>
    have hua0 : ua = Lvl.zero := by
      funext φ
      have h0 := congrFun hu0 φ
      simp only [Lvl.max, Lvl.zero, max_def] at h0 ⊢
      split at h0 <;> omega
    have hub0 : ub = Lvl.zero := by
      funext φ
      have h0 := congrFun hu0 φ
      simp only [Lvl.max, Lvl.zero, max_def] at h0 ⊢
      split at h0 <;> omega
    have hearl := hw.earlier l.val _ hi
    dsimp only [UnivNodeEarlier] at hearl
    have hna : ¬ a ≥ l := by scalar_tac
    have hnb : ¬ b ≥ l := by scalar_tac
    rw [verified_universe.normalize.eq_def]
    simp only [lift, bind_ok]
    have hget : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord source (UScalar.cast .Usize l) = ok (some _) := arena_try_get_of_cell (i := UScalar.cast .Usize l) (by rw [cast_u32_usize_val]; exact hi)
    rw [hget]
    simp only [bind_ok, hna, hnb, ↓reduceIte, iha hua0, ihb hub0, merge_zeroPoly]
    rfl
  | @imax l a b ua ub hi ha hb _ ihb =>
    have hub0 : ub = Lvl.zero := by
      funext φ
      have h0 := congrFun hu0 φ
      simp only [Lvl.imax, Lvl.zero] at h0 ⊢
      split at h0
      · assumption
      · simp only [Nat.max_def] at h0; split at h0 <;> omega
    have hearl := hw.earlier l.val _ hi
    dsimp only [UnivNodeEarlier] at hearl
    have hna : ¬ a ≥ l := by scalar_tac
    have hnb : ¬ b ≥ l := by scalar_tac
    rw [verified_universe.normalize.eq_def]
    simp only [lift, bind_ok]
    have hget : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord source (UScalar.cast .Usize l) = ok (some _) := arena_try_get_of_cell (i := UScalar.cast .Usize l) (by rw [cast_u32_usize_val]; exact hi)
    rw [hget]
    simp only [bind_ok, hna, hnb, ↓reduceIte, ihb hub0, classify_zeroPoly]
    rfl

theorem verified_universe_equivalent_zero_complete
    {source : verified_arena.Arena level_ast.Univ} {a b : U32} {u v : Lvl}
    (hw : LevelArenaWF source)
    (hu : LvlEval (arenaCell source) a u) (hv : LvlEval (arenaCell source) b v)
    (h : verified_universe.equivalent source a b = ok false)
    (hz : a = 0#u32 ∨ b = 0#u32) :
    u ≠ v := by
  intro huv
  subst huv
  have hu0 : u = Lvl.zero := by
    rcases hz with rfl | rfl
    · exact hu.functional (.zero_of_wf hw)
    · exact hv.functional (.zero_of_wf hw)
  have hle : ∀ x y, LvlEval (arenaCell source) x Lvl.zero → LvlEval (arenaCell source) y Lvl.zero →
      verified_universe.less_or_equal source x y = ok true := by
    intro x y hx hy
    unfold verified_universe.less_or_equal
    rw [verified_universe.compare.eq_def]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, normalize_of_zero hw _ hx rfl, normalize_of_zero hw _ hy rfl,
        bind_ok, polynomial_le_zeroPoly]
  rw [hu0] at hu hv
  have heqTrue : verified_universe.equivalent source a b = ok true := by
    unfold verified_universe.equivalent
    rw [hle a b hu hv, bind_ok, ite_eq_left rfl, hle b a hv hu]
  rw [heqTrue] at h; cases Result.ok_injective h

/-- `nbe.Engine.level_eq` is sound for `true` (`u = v`) and complete against `0#u32` for `false`
(`u ≠ v`), preserving `Inv` and `EnginePost`. -/
theorem Inv.of_level_eq {W G Δ} {en en' : nbe.Engine} {a b : U32} {res : Bool} {u v : Lvl}
    (hinv : Inv W G Δ en)
    (hu : (EngineRd en).LvlReads a u) (hv : (EngineRd en).LvlReads b v)
    (h : nbe.Engine.level_eq en a b = ok (res, en')) :
    EnginePost W G Δ en en' G ∧
      (res = true → u = v) ∧
      (res = false → (a = 0#u32 ∨ b = 0#u32) → u ≠ v) := by
  unfold nbe.Engine.level_eq at h
  split at h
  · rename_i hab
    subst hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun _ => hu.functional hv, fun hf => nomatch hf⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    set i := core.cmp.impls.OrdU32.min a b
    set i1 := core.cmp.impls.OrdU32.max a b
    have hpair : (i = a ∧ i1 = b) ∨ (i = b ∧ i1 = a) := by
      simp only [i, i1, core.cmp.impls.OrdU32.min, core.cmp.impls.OrdU32.max]
      by_cases hba : b < a
      · right; exact ⟨ite_eq_left hba, ite_eq_left hba⟩
      · left; exact ⟨ite_eq_right hba, ite_eq_right hba⟩
    cases o with
    | some r0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hmem := hashmap_get_mem_u32_u32 ho
      obtain ⟨u0, v0, hu0, hv0, ht0, hf0⟩ := hinv.cache.levelEqs i i1 r0 hmem
      rcases hpair with ⟨hi, hi1⟩ | ⟨hi, hi1⟩
      · rw [hi] at hu0; rw [hi1] at hv0
        have heqU := hu0.functional hu
        have heqV := hv0.functional hv
        subst heqU; subst heqV
        exact ⟨EnginePost.refl hinv, ht0, fun hf hz => hf0 hf (by rwa [hi, hi1])⟩
      · rw [hi] at hu0; rw [hi1] at hv0
        have heqU := hu0.functional hv
        have heqV := hv0.functional hu
        subst heqU; subst heqV
        exact ⟨EnginePost.refl hinv, fun ht => (ht0 ht).symm,
          fun hf hz => Ne.symm (hf0 hf (by rw [hi, hi1]; exact hz.symm))⟩
    | none =>
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hsound : r0 = true → u = v := fun ht => by
        subst ht; exact verified_universe_equivalent_sound_lvlEval hu hv hr0
      have hzero : r0 = false → (a = 0#u32 ∨ b = 0#u32) → u ≠ v := fun hf hz => by
        subst hf; exact verified_universe_equivalent_zero_complete hinv.levels hu hv hr0 hz
      have hinsMem := hashmap_insert_mem_u32_u32 hins
      rcases hpair with ⟨hi, hi1⟩ | ⟨hi, hi1⟩
      · have hpost := Inv.setLevelEqs hinv hinsMem (hi ▸ hu) (hi1 ▸ hv) hsound
          (fun hf hz => hzero hf (by rwa [hi, hi1] at hz))
        exact ⟨hpost, hsound, hzero⟩
      · have hpost := Inv.setLevelEqs hinv hinsMem (hi ▸ hv) (hi1 ▸ hu) (fun ht => (hsound ht).symm)
          (fun hf hz => Ne.symm (hzero hf (by rw [hi, hi1] at hz; exact hz.symm)))
        exact ⟨hpost, hsound, hzero⟩

end Layered.Nbe.Physical
