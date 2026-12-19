import Layered.Terms.MetaCell

/-!
# Term Hint-Chain Invariant (`scope_backend::TermHints`)

Defines `HintMapsOK` and `HintChainsOK` for the mutable hint interners (`heads`, `previous`) of
`scope_backend::Storage`. `HintChainsOK` records:
- both interners' base maps are unflat (`flat = none`) and unjournaled (`undo = none`);
- `heads` and `previous` form disjoint strictly descending chains of in-bounds node handles
  (`< termLen s`) whose tags match `Storage::fingerprint_packed`, every `previous` key is reachable
  from a head or another `previous` entry, and every handle is in `[min_id, U32.max)`;
- on forked stores (`base_len > 0`), both interners and `TermHints` are `private` and their base
  maps satisfy the same chain invariant below `base_len` (for `Storage::rewind`'s `clear_local`
  fast path).

Proves preservation across `TermHints::default`, `TermHints::insert`, `TermHints::clear_all_if_above`,
`TermHints::pop`, `Storage::rewind_loop`, `Interner::{freeze, fork_leased, retire, clear_local}`,
and `Interner::entries` (`headsListed`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### 1. Pure `HashMap` and `Interner U32 U32` lookup/update lemmas -/

/-- A hint-chain read: `Interner::get` on one of the term hints' interners. -/
noncomputable abbrev hintGet (m : verified_interner.Interner U32 U32) (k : U32) :
    Result (Option U32) :=
  verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
    PairU32U32.Insts.Leap_kernelStoragePageRecord m k

/-- Pure lookup in a `flat = none` `verified_interner.Interner U32 U32`. -/
noncomputable def internerLookup (m : verified_interner.Interner U32 U32) (k : U32) : Option U32 :=
  match m.tail.contents.lookup k with
  | some v => some v
  | none => m.base.local.contents.lookup k

private theorem hm_get_u32
    {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (k : U32) :
    std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k =
      ok (m.contents.lookup k) := by
  exact hashMap_get_spec _ _ _ eqSpec_u32 m k

private theorem hm_contains_u32
    {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (k : U32) :
    std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k =
      ok (m.contents.lookup k).isSome := by
  exact hashMap_contains_key_spec _ _ _ eqSpec_u32 m k

private theorem hm_insert_u32
    {m m' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k v : U32} {old : Option U32}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ x, m'.contents.lookup x = if x = k then some v else m.contents.lookup x := by
  obtain ⟨_, hsame, hother⟩ := hashMap_insert_spec _ _ _ eqSpec_u32 m m' k v old h
  intro x
  by_cases hxk : x = k
  · subst hxk; simp [hsame]
  · simp [hxk, hother x hxk]

private theorem hm_remove_u32
    {m m' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {old : Option U32}
    (h : std.collections.hash.map.HashMap.remove core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k = ok (old, m')) :
    (∀ x, m'.contents.lookup x = if x = k then none else m.contents.lookup x) ∧
    old = m.contents.lookup k := by
  obtain ⟨m1, hm1, hsame, hother⟩ := hashMap_remove_spec _ _ _ eqSpec_u32 m k
  have heq : (old, m') = (m.contents.lookup k, m1) := Result.ok_injective (h.symm.trans hm1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨fun x => ?_, rfl⟩
  by_cases hxk : x = k
  · subst hxk; simp [hsame]
  · simp [hxk, hother x hxk]

private theorem arc_exclusive_mut_spec {T : Type} {a : alloc.sync.Arc T} {v : T}
    {back : T → alloc.sync.Arc T}
    (h : verified_exclusive.arc_exclusive_mut a = ok (v, back)) :
    v = a ∧ ∀ x, back x = x := by
  unfold verified_exclusive.arc_exclusive_mut at h
  obtain ⟨⟨o, gmBack⟩, hgm, h⟩ := bind_eq_ok h
  rcases alloc.sync.Arc.get_mut.law _ a o gmBack hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok h
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · obtain ⟨⟨t0, expBack⟩, hexp, h⟩ := bind_eq_ok h
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hexp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun x => hback x⟩

private theorem map_get_unflat {m : storage.Map U32 U32} (hflat : m.flat = none) (k : U32) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m k =
      ok (m.local.contents.lookup k) := by
  unfold storage.Map.get
  rw [hm_get_u32 k, bind_ok]
  cases m.local.contents.lookup k with
  | none => simp [hflat, core.option.Option.is_none]
  | some v => rfl

private theorem map_insert_unflat {m m' : storage.Map U32 U32} {k v : U32}
    (hflat : m.flat = none) (hundo : m.undo = none)
    (h : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord m k v = ok m') :
    m'.flat = none ∧ m'.undo = none ∧
    ∀ x, m'.local.contents.lookup x = if x = k then some v else m.local.contents.lookup x := by
  unfold storage.Map.insert at h
  simp only [hflat, hundo, core.option.Option.is_none] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, hm⟩, hins, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  cases Result.ok_injective h
  exact ⟨rfl, rfl, hm_insert_u32 hins⟩

private theorem map_remove_unflat {m m' : storage.Map U32 U32} {k : U32} {b : Bool}
    (hflat : m.flat = none) (hundo : m.undo = none)
    (h : storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord m k = ok (b, m')) :
    m'.flat = none ∧ m'.undo = none ∧
    ∀ x, m'.local.contents.lookup x = if x = k then none else m.local.contents.lookup x := by
  unfold storage.Map.remove at h
  simp only [hflat, hundo, core.option.Option.is_none] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, hm⟩, hrem, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl, (hm_remove_u32 hrem).1⟩

theorem interner_default_spec {m : verified_interner.Interner U32 U32}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default U32 U32 = ok m) :
    m.base.flat = none ∧ m.base.undo = none ∧ m.private = false ∧
    m.base.local.contents.entries = [] ∧ m.tail.contents.entries = [] ∧
    ∀ k, internerLookup m k = none := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨base, hbase, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨tail, htail, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold storage.Map.Insts.CoreDefaultDefault.default at hbase
  obtain ⟨loc, hloc, hbase⟩ := bind_eq_ok hbase
  obtain ⟨_, -, hbase⟩ := bind_eq_ok hbase
  cases Result.ok_injective hbase
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hloc htail
  obtain ⟨_, -, hloc⟩ := bind_eq_ok hloc
  cases Result.ok_injective hloc
  obtain ⟨_, -, htail⟩ := bind_eq_ok htail
  cases Result.ok_injective htail
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k => ?_⟩
  simp [internerLookup, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty]

theorem interner_get_eq {m : verified_interner.Interner U32 U32} (hflat : m.base.flat = none) (k : U32) :
    hintGet m k = ok (internerLookup m k) := by
  unfold hintGet verified_interner.Interner.get internerLookup
  rw [hm_get_u32 k, bind_ok]
  cases m.tail.contents.lookup k with
  | none => simp only [lift, alloc.sync.Arc.deref, bind_ok]; exact map_get_unflat hflat k
  | some v => rfl

theorem interner_insert_spec {m m' : verified_interner.Interner U32 U32} {k v : U32}
    (hflat : m.base.flat = none) (hundo : m.base.undo = none)
    (h : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m k v = ok m') :
    m'.base.flat = none ∧ m'.base.undo = none ∧ m'.private = m.private ∧
    (∀ x, internerLookup m' x = if x = k then some v else internerLookup m x) ∧
    (m.private = true → m'.base = m.base) := by
  unfold verified_interner.Interner.insert at h
  by_cases hpriv : m.private = true
  · simp only [hpriv, ↓reduceIte] at h
    obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hlu := hm_insert_u32 hins
    refine ⟨hflat, hundo, hpriv.symm, fun x => ?_, fun _ => rfl⟩
    unfold internerLookup; simp only [hlu x]
    by_cases hxk : x = k
    · subst hxk; simp
    · simp [hxk]
  · have hpf : m.private = false := Bool.eq_false_iff.mpr hpriv
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    unfold std.collections.hash.map.HashMap.is_empty at hb
    cases Result.ok_injective hb
    by_cases hemp : m.tail.contents.entries.isEmpty = true
    · simp only [hemp, ↓reduceIte] at h
      have hnil : m.tail.contents.entries = [] := List.isEmpty_iff.mp hemp
      by_cases hle : m.leases > 0#usize
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hlu := hm_insert_u32 hins
        refine ⟨hflat, hundo, hpf.symm, fun x => ?_, fun hp => by simp [hpf] at hp⟩
        unfold internerLookup; simp only [hlu x]
        by_cases hxk : x = k
        · subst hxk; simp
        · simp [hxk]
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨⟨b0, back⟩, hex, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_spec hex
        obtain ⟨b1, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hf1, hu1, hlu1⟩ := map_insert_unflat hflat hundo hins
        refine ⟨by rw [hback]; exact hf1, by rw [hback]; exact hu1, hpf.symm, fun x => ?_,
          fun hp => by simp [hpf] at hp⟩
        unfold internerLookup
        simp only [hback, KernelModel.FiniteMap.lookup, hnil, List.find?_nil, Option.map_none]
        exact hlu1 x
    · simp only [hemp] at h
      obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hlu := hm_insert_u32 hins
      refine ⟨hflat, hundo, hpf.symm, fun x => ?_, fun hp => by simp [hpf] at hp⟩
      unfold internerLookup; simp only [hlu x]
      by_cases hxk : x = k
      · subst hxk; simp
      · simp [hxk]

theorem interner_remove_exact_spec {m m' : verified_interner.Interner U32 U32} {k : U32}
    (hflat : m.base.flat = none) (hundo : m.base.undo = none)
    (h : verified_interner.Interner.remove_exact U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m k = ok (true, m')) :
    m'.base.flat = none ∧ m'.base.undo = none ∧ m'.private = m.private ∧
    (∀ x, internerLookup m' x = if x = k then none else internerLookup m x) ∧
    (m.private = true → m'.base = m.base) := by
  unfold verified_interner.Interner.remove_exact at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases hown : m.private = false ∧ m.leases = 0#usize
  · obtain ⟨hpf, hl0⟩ := hown
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, hl0] at hs
    obtain ⟨⟨_, hm⟩, hrem, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨b0, back⟩, hex, hs⟩ := bind_eq_ok hs
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_spec hex
    obtain ⟨⟨_, b1⟩, hmb, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hf1, hu1, hluB⟩ := map_remove_unflat hflat hundo hmb
    have hluT := (hm_remove_u32 hrem).1
    refine ⟨by rw [hback]; exact hf1, by rw [hback]; exact hu1, hpf.symm, fun x => ?_,
      fun hp => by simp [hpf] at hp⟩
    unfold internerLookup
    simp only [hback, hluT x, hluB x]
    by_cases hxk : x = k
    · subst hxk; simp
    · simp [hxk]
  · have hsl : s = Sum.inl () := by
      by_cases hp : m.private = true
      · simp only [hp, ↓reduceIte] at hs; exact (Result.ok_injective hs).symm
      · have hpf : m.private = false := Bool.eq_false_iff.mpr hp
        have hlne : ¬ m.leases = 0#usize := fun h0 => hown ⟨hpf, h0⟩
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, hlne] at hs
        exact (Result.ok_injective hs).symm
    subst hsl
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    rw [map_get_unflat hflat k, bind_ok] at h
    cases hbk : m.base.local.contents.lookup k with
    | some v =>
      simp only [hbk, core.option.Option.is_some] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | none =>
      simp only [hbk, core.option.Option.is_some] at h
      obtain ⟨⟨old, hm⟩, hrem, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hluT := (hm_remove_u32 hrem).1
      refine ⟨hflat, hundo, rfl, fun x => ?_, fun _ => rfl⟩
      unfold internerLookup
      simp only [hluT x]
      by_cases hxk : x = k
      · subst hxk; simp [hbk]
      · simp [hxk]

theorem interner_clear_local_spec {m m' : verified_interner.Interner U32 U32}
    (h : verified_interner.Interner.clear_local U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 m = ok m') :
    m'.base = m.base ∧ m'.private = m.private ∧ m'.tail.contents.entries = [] ∧
    ∀ x, internerLookup m' x = m.base.local.contents.lookup x := by
  unfold verified_interner.Interner.clear_local at h
  obtain ⟨cap, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMap.clear at hcl
    cases Result.ok_injective hcl
    refine ⟨rfl, rfl, rfl, fun x => ?_⟩
    simp [internerLookup, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty]
  · obtain ⟨hm, hdef, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdef
    obtain ⟨_, _, hdef⟩ := bind_eq_ok hdef
    cases Result.ok_injective hdef
    refine ⟨rfl, rfl, rfl, fun x => ?_⟩
    simp [internerLookup, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty]

private theorem entries_key_unique_of_nodup {K V : Type} {l : List (K × V)}
    (hnd : (l.map Prod.fst).Nodup) {p q : K × V} (hp : p ∈ l) (hq : q ∈ l) (hk : p.1 = q.1) :
    p = q := by
  induction l with
  | nil => cases hp
  | cons a rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (hk ▸ List.mem_map_of_mem hq') hnot
    · exact absurd (hk.symm ▸ List.mem_map_of_mem hp') hnot
    · exact ih hnd' hp' hq'

private theorem freeze_loop_spec
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (i : Usize) :
    ∀ (base : storage.Map U32 U32) (remaining : Usize) (entries : std.collections.hash.map.Iter U32 U32)
      (base' : storage.Map U32 U32),
      base.flat = none → base.undo = none →
      remaining.val = entries.remaining.length →
      (entries.remaining.map Prod.fst).Nodup →
      verified_interner.Interner.freeze_loop U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord hm b i base remaining entries = ok base' →
      base'.flat = none ∧ base'.undo = none ∧
      ∀ x, base'.local.contents.lookup x =
        match entries.remaining.find? (fun p => decide (p.1 = x)) with
        | some p => some p.2
        | none => base.local.contents.lookup x := by
  partial_induct verified_interner.Interner.freeze_loop
  intro loop ih base remaining entries base' hflat hundo hrem hnd h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases hpos : remaining > 0#usize
  · simp only [hpos, ↓reduceIte] at hs
    obtain ⟨⟨o, entries1⟩, hnext, hs⟩ := bind_eq_ok hs
    unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
    cases hlist : entries.remaining with
    | nil =>
      have : remaining.val = 0 := by rw [hrem, hlist]; rfl
      have : remaining.val > 0 := hpos
      omega
    | cons p rest =>
      rw [hlist] at hnext
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
      obtain ⟨k, v⟩ := p
      simp only [core.clone.CloneU32, bind_ok] at hs
      obtain ⟨base1, hins, hs⟩ := bind_eq_ok hs
      obtain ⟨rem1, hsub, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨hf1, hu1, hlu1⟩ := map_insert_unflat hflat hundo hins
      have hrem1 : rem1.val = rest.length := by
        have hgt : remaining.val > 0 := hpos
        have h1v : (1#usize).val = 1 := rfl
        have hsubv : rem1.val = remaining.val - 1 := by
          have hEq := Result.ok_injective hsub
          subst hEq
          have := Leap.Refinement.Models.uscalar_wrapping_sub_val remaining 1#usize (by omega)
          simpa [h1v] using this
        rw [hlist] at hrem; simp at hrem; omega
      have hndCons : k ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        rw [hlist] at hnd; exact List.nodup_cons.mp hnd
      obtain ⟨hf', hu', hlu'⟩ := ih base1 rem1 ⟨rest⟩ base' hf1 hu1 hrem1 hndCons.2 h
      refine ⟨hf', hu', fun x => ?_⟩
      rw [hlu' x, hlu1 x]
      simp only [List.find?_cons]
      by_cases hkx : k = x
      · subst hkx
        have hnone : rest.find? (fun p => decide (p.1 = k)) = none := by
          cases hf : rest.find? (fun p => decide (p.1 = k)) with
          | none => rfl
          | some q =>
            have hqmem := List.mem_of_find?_eq_some hf
            have hqk : q.1 = k := by simpa using List.find?_some hf
            exact absurd (hqk ▸ List.mem_map_of_mem hqmem) hndCons.1
        simp [hnone]
      · have hne : (decide (k = x)) = false := by simp [hkx]
        have hne' : x ≠ k := Ne.symm hkx
        simp [hne, hne']
  · simp only [hpos, ↓reduceIte] at hs
    cases Result.ok_injective hs
    cases Result.ok_injective h
    have hnil : entries.remaining = [] := by
      have : remaining.val = 0 := by
        have hle : ¬ 0 < remaining.val := hpos
        omega
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨hflat, hundo, fun x => by simp [hnil]⟩

theorem interner_freeze_spec {m m' : verified_interner.Interner U32 U32}
    (hflat : m.base.flat = none) (hundo : m.base.undo = none)
    (h : verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m = ok (true, m')) :
    m'.base.flat = none ∧ m'.base.undo = none ∧ m'.private = m.private ∧
    m'.tail.contents.entries = [] ∧
    (∀ x, internerLookup m' x = internerLookup m x) ∧
    (m.private = true → m' = m) := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.is_empty at hb
  cases Result.ok_injective hb
  by_cases hemp : m.tail.contents.entries.isEmpty = true
  · simp only [hemp, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hflat, hundo, rfl, List.isEmpty_iff.mp hemp, fun _ => rfl, fun _ => rfl⟩
  · simp only [hemp] at h
    by_cases hpriv : m.private = true
    · simp only [hpriv, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · have hpf : m.private = false := Bool.eq_false_iff.mpr hpriv
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hle : m.leases > 0#usize
      · simp only [hle, ↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨⟨b0, back⟩, hex, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_spec hex
        obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
        obtain ⟨entries, hent, h⟩ := bind_eq_ok h
        obtain ⟨base1, hloop, h⟩ := bind_eq_ok h
        obtain ⟨hm, hdef, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold std.collections.hash.map.HashMap.len at hrem
        have hremv : rem.val = m.tail.contents.entries.length := by
          have := Result.ok_injective hrem
          subst this
          rfl
        unfold std.collections.hash.map.HashMap.iter at hent
        cases Result.ok_injective hent
        have hperm := KernelModel.mapOrder_perm m.tail
        have hremLen : rem.val = (KernelModel.mapOrder m.tail).length := by
          rw [hremv, hperm.length_eq]
        have hnd : ((KernelModel.mapOrder m.tail).map Prod.fst).Nodup :=
          (hperm.map Prod.fst).nodup_iff.mpr m.tail.contents.unique
        obtain ⟨hf1, hu1, hlu1⟩ := freeze_loop_spec m.tail false m.leases m.base rem
          ⟨KernelModel.mapOrder m.tail⟩ base1 hflat hundo hremLen hnd hloop
        unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdef
        obtain ⟨_, _, hdef⟩ := bind_eq_ok hdef
        cases Result.ok_injective hdef
        refine ⟨by rw [hback]; exact hf1, by rw [hback]; exact hu1, hpf.symm, rfl, fun x => ?_,
          fun hp => by simp [hpf] at hp⟩
        unfold internerLookup
        simp only [hback]
        rw [hlu1 x]
        dsimp only
        have hnilL : (KernelModel.FiniteMap.empty : KernelModel.FiniteMap U32 U32).lookup x = none := rfl
        rw [hnilL]
        cases hf1' : (KernelModel.mapOrder m.tail).find? (fun p => decide (p.1 = x)) with
        | none =>
          have hnone2 : m.tail.contents.lookup x = none := by
            unfold KernelModel.FiniteMap.lookup
            cases hf2 : m.tail.contents.entries.find? (fun p => decide (p.1 = x)) with
            | none => convert congrArg (Option.map Prod.snd) hf2; rfl
            | some q =>
              have hqmem : q ∈ KernelModel.mapOrder m.tail := hperm.symm.subset (List.mem_of_find?_eq_some hf2)
              have hqx : decide (q.1 = x) = true := by simpa using List.find?_some hf2
              have := List.find?_eq_none.mp hf1' q hqmem
              simp [hqx] at this
          rw [hnone2]
        | some p =>
          have hpmem : p ∈ m.tail.contents.entries := hperm.subset (List.mem_of_find?_eq_some hf1')
          have hpx : p.1 = x := by simpa using List.find?_some hf1'
          have hfound2 : m.tail.contents.lookup x = some p.2 := by
            unfold KernelModel.FiniteMap.lookup
            cases hf2 : m.tail.contents.entries.find? (fun q => decide (q.1 = x)) with
            | none =>
              have := List.find?_eq_none.mp hf2 p hpmem
              simp [hpx] at this
            | some q =>
              have hqmem := List.mem_of_find?_eq_some hf2
              have hqx : q.1 = x := by simpa using List.find?_some hf2
              have hqp : q = p := entries_key_unique_of_nodup m.tail.contents.unique hqmem hpmem (by rw [hqx, hpx])
              subst hqp
              convert congrArg (Option.map Prod.snd) hf2
              rfl
          rw [hfound2]

private theorem entries_cloned_loop1_val :
    ∀ (iter : std.collections.hash.map.Iter U32 U32) (acc out : alloc.vec.Vec (U32 × U32)),
      storage.producer.Map.entries_cloned_loop1 core.clone.CloneU32 core.clone.CloneU32 iter acc = ok out →
      out.val = acc.val ++ iter.remaining := by
  partial_induct storage.producer.Map.entries_cloned_loop1
  intro loop ih iter acc out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hrem : iter.remaining with
  | nil =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    simp
  | cons p rest =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    have hacc1 : acc1.val = acc.val ++ [p] := vec_push_val hpush
    rw [ih ⟨rest⟩ acc1 out h, hacc1, List.append_assoc]
    rfl

private theorem interner_entries_loop0_val (m : verified_interner.Interner U32 U32) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × U32)) (acc out : alloc.vec.Vec (U32 × U32)),
      verified_interner.Interner.entries_loop0 U32.Insts.CoreHashHash core.cmp.EqU32 iter m acc = ok out →
      out.val = acc.val ++ iter.val.filter (fun p => !(m.tail.contents.lookup p.1).isSome) := by
  partial_induct verified_interner.Interner.entries_loop0
  intro loop ih iter acc out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hnil
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    simp [hnil]
  · rename_i p rest hcons
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rcases p with ⟨key, val⟩
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    rw [hm_contains_u32 key] at hb
    cases Result.ok_injective hb
    obtain ⟨acc1, hstep, h⟩ := bind_eq_ok h
    rw [ih _ acc1 out h]
    have hfilt : iter.val.filter (fun p => !(m.tail.contents.lookup p.1).isSome) =
        ((key, val) :: rest).filter (fun p => !(m.tail.contents.lookup p.1).isSome) := by
      rw [hcons]
    rw [hfilt]
    have hrest : (alloc.vec.Vec.from rest (by
      have := iter.property; rw [hcons] at this; exact Nat.le_of_succ_le this)).val = rest :=
      Slice.from_val rest _
    cases hlk : m.tail.contents.lookup key with
    | some v =>
      simp only [hlk, Option.isSome_some, ↓reduceIte] at hstep
      cases Result.ok_injective hstep
      simp [hlk, hrest]
    | none =>
      simp only [hlk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hstep
      have hacc1 : acc1.val = acc.val ++ [(key, val)] := vec_push_val hstep
      rw [hacc1]
      simp [hlk, hrest, List.append_assoc]

private theorem interner_entries_loop1_val :
    ∀ (iter : std.collections.hash.map.Iter U32 U32) (acc out : alloc.vec.Vec (U32 × U32)),
      verified_interner.Interner.entries_loop1 core.clone.CloneU32 core.clone.CloneU32 iter acc = ok out →
      out.val = acc.val ++ iter.remaining := by
  partial_induct verified_interner.Interner.entries_loop1
  intro loop ih iter acc out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hrem : iter.remaining with
  | nil =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    simp
  | cons p rest =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    have hacc1 : acc1.val = acc.val ++ [p] := vec_push_val hpush
    rw [ih ⟨rest⟩ acc1 out h, hacc1, List.append_assoc]
    rfl

private theorem lookup_of_mem_entries {m : KernelModel.FiniteMap U32 U32} {p : U32 × U32}
    (hp : p ∈ m.entries) : m.lookup p.1 = some p.2 := by
  unfold KernelModel.FiniteMap.lookup
  cases hf : m.entries.find? (fun q => decide (q.1 = p.1)) with
  | none =>
    have := List.find?_eq_none.mp hf p hp
    simp at this
  | some q =>
    have hqmem := List.mem_of_find?_eq_some hf
    have hqk : q.1 = p.1 := by simpa using List.find?_some hf
    have hqp : q = p := entries_key_unique_of_nodup m.unique hqmem hp hqk
    subst hqp
    convert congrArg (Option.map Prod.snd) hf
    rfl

theorem interner_entries_spec {m : verified_interner.Interner U32 U32}
    (hflat : m.base.flat = none) {v : alloc.vec.Vec (U32 × U32)}
    (h : verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m = ok v) :
    (v.val.map Prod.fst).Nodup ∧ ∀ e ∈ v.val, hintGet m e.1 = ok (some e.2) := by
  unfold verified_interner.Interner.entries at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
  obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
  obtain ⟨e0, he0, h⟩ := bind_eq_ok h
  obtain ⟨it1, hit1, h⟩ := bind_eq_ok h
  have hv0val : v0.val = KernelModel.mapOrder m.base.local := by
    unfold storage.producer.Map.entries_cloned at hv0
    obtain ⟨_, -, hv0⟩ := bind_eq_ok hv0
    rw [hflat] at hv0
    simp only [bind_ok] at hv0
    obtain ⟨itB, hitB, hv0⟩ := bind_eq_ok hv0
    unfold SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
      std.collections.hash.map.HashMap.iter at hitB
    cases Result.ok_injective hitB
    have hl := entries_cloned_loop1_val _ _ _ hv0
    simpa [alloc.vec.Vec.with_capacity] using hl
  unfold alloc.vec.IntoIteratorVec.into_iter at hit0
  cases Result.ok_injective hit0
  unfold SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
    std.collections.hash.map.HashMap.iter at hit1
  cases Result.ok_injective hit1
  have he0val : e0.val = (KernelModel.mapOrder m.base.local).filter
      (fun p => !(m.tail.contents.lookup p.1).isSome) := by
    have hl := interner_entries_loop0_val m _ _ _ he0
    simpa [hv0val, alloc.vec.Vec.new] using hl
  have hvval : v.val = (KernelModel.mapOrder m.base.local).filter
      (fun p => !(m.tail.contents.lookup p.1).isSome) ++ KernelModel.mapOrder m.tail := by
    have hl := interner_entries_loop1_val _ _ _ h
    simpa [he0val] using hl
  have hpermB := KernelModel.mapOrder_perm m.base.local
  have hpermT := KernelModel.mapOrder_perm m.tail
  have hndB : ((KernelModel.mapOrder m.base.local).map Prod.fst).Nodup :=
    (hpermB.map Prod.fst).nodup_iff.mpr m.base.local.contents.unique
  have hndT : ((KernelModel.mapOrder m.tail).map Prod.fst).Nodup :=
    (hpermT.map Prod.fst).nodup_iff.mpr m.tail.contents.unique
  refine ⟨?_, ?_⟩
  · rw [hvval, List.map_append, List.nodup_append]
    refine ⟨?_, hndT, ?_⟩
    · have hsub := List.filter_sublist (l := KernelModel.mapOrder m.base.local)
        (p := fun p => !(m.tail.contents.lookup p.1).isSome)
      exact hndB.sublist (hsub.map Prod.fst)
    · intro k1 hk1 k2 hk2 hEq
      subst hEq
      obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hk1
      obtain ⟨p2, hp2, hk2eq⟩ := List.mem_map.mp hk2
      rw [List.mem_filter] at hp1
      have hp2mem : p2 ∈ m.tail.contents.entries := hpermT.subset hp2
      have hlu2 := lookup_of_mem_entries hp2mem
      rw [hk2eq] at hlu2
      simp [hlu2] at hp1
  · intro e he
    rw [interner_get_eq hflat e.1]
    rw [hvval, List.mem_append] at he
    rcases he with heB | heT
    · rw [List.mem_filter] at heB
      have hnone : m.tail.contents.lookup e.1 = none := by
        cases hl : m.tail.contents.lookup e.1 with
        | none => rfl
        | some _ => simp [hl] at heB
      have heBmem : e ∈ m.base.local.contents.entries := hpermB.subset heB.1
      simp [internerLookup, hnone, lookup_of_mem_entries heBmem]
    · have heTmem : e ∈ m.tail.contents.entries := hpermT.subset heT
      simp [internerLookup, lookup_of_mem_entries heTmem]

theorem interner_fork_leased_spec {m mFork mOwn : verified_interner.Interner U32 U32}
    {lease : verified_interner.InternerLease}
    (h : verified_interner.Interner.fork_leased U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 m = ok ((mFork, lease), mOwn)) :
    m.tail.contents.entries = [] ∧ m.private = false ∧
    mFork.base = m.base ∧ mFork.tail.contents.entries = [] ∧ mFork.private = true ∧
    mOwn.base = m.base ∧ mOwn.tail = m.tail ∧ mOwn.private = m.private := by
  unfold verified_interner.Interner.fork_leased at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.is_empty at hb
  cases Result.ok_injective hb
  have h1 : m.tail.contents.entries.isEmpty = true ∧ m.private = false := by
    by_cases hemp : m.tail.contents.entries.isEmpty = true
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, hm, _⟩ := bind_eq_ok h
      have hmp := massert_ok hm
      cases hpr : m.private with
      | false => exact ⟨hemp, rfl⟩
      | true => simp [hpr] at hmp
    · obtain ⟨_, hm, _⟩ := bind_eq_ok h
      exact absurd (massert_ok hm) hemp
  obtain ⟨hemp, hpf⟩ := h1
  simp only [hemp, hpf, massert, ↓reduceIte, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨hm, hdef, h⟩ := bind_eq_ok h
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hpair
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨_, _, hdef⟩ := bind_eq_ok hdef
  cases Result.ok_injective hdef
  exact ⟨List.isEmpty_iff.mp hemp, hpf, rfl, rfl, rfl, rfl, rfl, hpf.symm⟩

theorem interner_retire_spec {m m' : verified_interner.Interner U32 U32}
    {lease : verified_interner.InternerLease}
    (h : verified_interner.Interner.retire U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 m lease = ok m') :
    m'.base = m.base ∧ m'.tail = m.tail ∧ m'.private = m.private := by
  unfold verified_interner.Interner.retire at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-! ### 2. `Storage::fingerprint_packed` monotonicity, equality, and node agreement -/

private theorem cast_u64_eq_from (x : U32) :
    UScalar.cast .U64 x = core.convert.num.FromU64U32.from x := by
  rfl

private theorem cast_u64_u8_eq_from (x : U8) :
    UScalar.cast .U64 x = core.convert.num.FromU64U8.from x := by
  rfl

private theorem cast_usize_u32_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

private theorem usize_wrapping_add_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (a.wrapping_add b).val = a.val + b.val := by
  have hlt : a.val + b.val < 2 ^ System.Platform.numBits := by
    cases hnb : System.Platform.numBits_eq with
    | inl h32 =>
      rw [h32]
      have : Usize.max = 2 ^ 32 - 1 := by scalar_tac
      omega
    | inr h64 =>
      rw [h64]
      have : Usize.max = 2 ^ 64 - 1 := by scalar_tac
      omega
  have : (a.wrapping_add b).val = (a.val + b.val) % 2 ^ System.Platform.numBits := by
    change (a.bv + b.bv).toNat = _; simp [BitVec.toNat_add]
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem usize_max_ge_pow31 : 2 ^ 31 ≤ Usize.max := by
  scalar_tac

private theorem fingerprint_packed_loop0_extends (s s' : scope_backend.Storage)
    (hwLA : ArenaWF s.level_args) (hwLA' : ArenaWF s'.level_args)
    (hLA : ArenaExtends s.level_args s'.level_args)
    (off len : Usize) :
    ∀ (hash : U64) (i : Usize) (res : U64),
      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok res →
      scope_backend.Storage.fingerprint_packed_loop0 s' hash off len i = ok res := by
  let tgt := scope_backend.Storage.fingerprint_packed_loop0 s'
  suffices h : ∀ (hash : U64) (i : Usize) (res : U64),
      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok res →
      tgt hash off len i = ok res from h
  partial_induct scope_backend.Storage.fingerprint_packed_loop0
  intro loop ih hash i res h
  change scope_backend.Storage.fingerprint_packed_loop0 s' hash off len i = ok res
  rw [scope_backend.Storage.fingerprint_packed_loop0]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv' : scope_backend.Storage.level_args_uncached s'
        ((off.wrapping_add 1#usize).wrapping_add i) = ok v :=
      hwLA'.level_args_uncached_of_arenaCell (hLA _ _ (hwLA.arenaCell_of_level_args_uncached hv))
    rw [hv', bind_ok]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    exact ih hash1 (i.wrapping_add 1#usize) res h
  · rename_i hge
    simp only [hge, ↓reduceIte] at h ⊢
    exact h

theorem fingerprint_packed_with_hints_iff (s : scope_backend.Storage) (th : scope_backend.TermHints)
    (id : U32) (w : U64) :
    scope_backend.Storage.fingerprint_packed { s with hints := th } id = ok w ↔
      scope_backend.Storage.fingerprint_packed s id = ok w := by
  have h1 : ∀ (hash : U64) (off len i res : Usize) (r : U64),
      scope_backend.Storage.fingerprint_packed_loop0 { s with hints := th } hash off len i = ok r →
      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok r := by
    intro hash off len i _
    let tgt := scope_backend.Storage.fingerprint_packed_loop0 s
    suffices hs : ∀ (hash : U64) (i : Usize) (r : U64),
        scope_backend.Storage.fingerprint_packed_loop0 { s with hints := th } hash off len i = ok r →
        tgt hash off len i = ok r from hs hash i
    partial_induct scope_backend.Storage.fingerprint_packed_loop0
    intro loop ih hash i r h
    change scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok r
    rw [scope_backend.Storage.fingerprint_packed_loop0]
    dsimp only at h ⊢
    split at h
    · rename_i hlt
      simp only [hlt, ↓reduceIte, lift, bind_ok, scope_backend.Storage.level_args_uncached] at h ⊢
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      rw [hv, bind_ok]
      obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
      rw [hh1, bind_ok]
      exact ih hash1 (i.wrapping_add 1#usize) r h
    · rename_i hge
      simp only [hge, ↓reduceIte] at h ⊢
      exact h
  have h2 : ∀ (hash : U64) (off len i : Usize) (r : U64),
      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok r →
      scope_backend.Storage.fingerprint_packed_loop0 { s with hints := th } hash off len i = ok r := by
    intro hash off len i
    let tgt := scope_backend.Storage.fingerprint_packed_loop0 { s with hints := th }
    suffices hs : ∀ (hash : U64) (i : Usize) (r : U64),
        scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok r →
        tgt hash off len i = ok r from hs hash i
    partial_induct scope_backend.Storage.fingerprint_packed_loop0
    intro loop ih hash i r h
    change scope_backend.Storage.fingerprint_packed_loop0 { s with hints := th } hash off len i = ok r
    rw [scope_backend.Storage.fingerprint_packed_loop0]
    dsimp only at h ⊢
    split at h
    · rename_i hlt
      simp only [hlt, ↓reduceIte, lift, bind_ok, scope_backend.Storage.level_args_uncached] at h ⊢
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      rw [hv, bind_ok]
      obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
      rw [hh1, bind_ok]
      exact ih hash1 (i.wrapping_add 1#usize) r h
    · rename_i hge
      simp only [hge, ↓reduceIte] at h ⊢
      exact h
  constructor <;> intro h <;> unfold scope_backend.Storage.fingerprint_packed at h ⊢ <;>
    simp only [lift, bind_ok, scope_backend.Storage.packed_uncached, scope_backend.Storage.level_args_uncached,
      scope_backend.Storage.extra_uncached] at h ⊢ <;>
    obtain ⟨p, hp, h⟩ := bind_eq_ok h <;>
    rw [hp, bind_ok] <;>
    cases hk : p.kind <;> simp only [hk] at h ⊢
  · exact h
  · exact h
  · exact h
  · obtain ⟨hash, hh, h⟩ := bind_eq_ok h; rw [hh, bind_ok]
    obtain ⟨clt, hclt, h⟩ := bind_eq_ok h; rw [hclt, bind_ok]
    cases clt with
    | Empty => exact h
    | Single l => exact h
    | Pooled off =>
      dsimp only at h ⊢
      obtain ⟨len32, hlen32, h⟩ := bind_eq_ok h; rw [hlen32, bind_ok]
      exact h1 _ _ _ _ 0#usize _ h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · obtain ⟨hash, hh, h⟩ := bind_eq_ok h; rw [hh, bind_ok]
    obtain ⟨clt, hclt, h⟩ := bind_eq_ok h; rw [hclt, bind_ok]
    cases clt with
    | Empty => exact h
    | Single l => exact h
    | Pooled off =>
      dsimp only at h ⊢
      obtain ⟨len32, hlen32, h⟩ := bind_eq_ok h; rw [hlen32, bind_ok]
      exact h2 _ _ _ _ _ h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h

theorem fingerprint_packed_mono {s s' : scope_backend.Storage}
    (hw : TermStoreWF s) (hw' : TermStoreWF s')
    (hx : TermArenasExtend s s') {id : U32} {w : U64}
    (h : scope_backend.Storage.fingerprint_packed s id = ok w) :
    scope_backend.Storage.fingerprint_packed s' id = ok w := by
  unfold scope_backend.Storage.fingerprint_packed at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hp' : scope_backend.Storage.packed_uncached s' (UScalar.cast .Usize id) = ok p :=
    hw'.packed.packed_uncached_of_arenaCell (hx.packed _ _ (hw.packed.arenaCell_of_packed_uncached hp))
  rw [hp', bind_ok]
  cases hk : p.kind <;> simp only [hk] at h ⊢
  · exact h
  · exact h
  · exact h
  · obtain ⟨hash, hh, h⟩ := bind_eq_ok h
    rw [hh, bind_ok]
    obtain ⟨clt, hclt, h⟩ := bind_eq_ok h
    rw [hclt, bind_ok]
    cases clt with
    | Empty => exact h
    | Single l => exact h
    | Pooled off =>
      dsimp only at h ⊢
      obtain ⟨len32, hlen32, h⟩ := bind_eq_ok h
      have hlen32' : scope_backend.Storage.level_args_uncached s' off = ok len32 :=
        hw'.level_args.level_args_uncached_of_arenaCell
          (hx.level_args _ _ (hw.level_args.arenaCell_of_level_args_uncached hlen32))
      rw [hlen32', bind_ok]
      exact fingerprint_packed_loop0_extends s s' hw.level_args hw'.level_args hx.level_args _ _ _ _ _ h
  · exact h
  · exact h
  · exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : scope_backend.Storage.extra_uncached s' (UScalar.cast .Usize p.b) = ok a :=
      hw'.extra.extra_uncached_of_arenaCell (hx.extra _ _ (hw.extra.arenaCell_of_extra_uncached ha))
    rw [ha', bind_ok]; exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : scope_backend.Storage.extra_uncached s' (UScalar.cast .Usize p.b) = ok a :=
      hw'.extra.extra_uncached_of_arenaCell (hx.extra _ _ (hw.extra.arenaCell_of_extra_uncached ha))
    rw [ha', bind_ok]; exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord s'.nats (UScalar.cast .Usize p.a) = ok a :=
      arena_index_of_cell (hx.nats _ _ (arenaCell_of_index ha))
    rw [ha', bind_ok]; exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord s'.strs (UScalar.cast .Usize p.a) = ok a :=
      arena_index_of_cell (hx.strs _ _ (arenaCell_of_index ha))
    rw [ha', bind_ok]; exact h

private theorem fp_loop0_eq_node {s : scope_backend.Storage} {off : Usize} {ls : List U32} {sl : Slice U32}
    (hwLA : ArenaWF s.level_args)
    (hsl : sl.val = ls)
    (hoff : off.val + 1 + ls.length ≤ arenaLen s.level_args)
    (hbound : arenaLen s.level_args < 2 ^ 31)
    (hcells : ∀ j, j < ls.length → arenaCell s.level_args (off.val + 1 + j) = ls[j]?) :
    ∀ (hash : U64) (i : Usize) (res : U64),
      i.val ≤ ls.length →
      verified_node_eq.fingerprint_loop0 sl hash i = ok res →
      scope_backend.Storage.fingerprint_packed_loop0 s hash off ⟨BitVec.ofNat UScalarTy.Usize.numBits ls.length⟩ i = ok res := by
  partial_induct verified_node_eq.fingerprint_loop0
  intro loop ih hash i res hi h
  rw [scope_backend.Storage.fingerprint_packed_loop0]
  have hmax := usize_max_ge_pow31
  let nLen : Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits ls.length⟩
  have hlenv : nLen.val = ls.length := by
    have hlt : ls.length < 2 ^ System.Platform.numBits := by
      cases System.Platform.numBits_eq <;> simp [*] <;> omega
    simpa [nLen, UScalar.val, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt
  have hlenSl : (Slice.len sl).val = ls.length := by
    change sl.val.length = ls.length; rw [hsl]
  by_cases hlt : i.val < ls.length
  · have hlt1 : i < Slice.len sl := by rw [UScalar.lt_equiv, hlenSl]; exact hlt
    have hlt2 : i < nLen := by rw [UScalar.lt_equiv, hlenv]; exact hlt
    simp only [hlt1, ↓reduceIte, lift, bind_ok] at h
    change (if i < nLen then _ else _) = ok res
    simp only [hlt2, ↓reduceIte, lift, bind_ok]
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv' : ls[i.val]? = some v := by
      unfold Slice.index_usize at hv
      cases hg : sl.val[i.val]? with
      | none => simp [hg] at hv
      | some w =>
        simp [hg] at hv
        subst hv
        simpa [hsl] using hg
    have hcell : arenaCell s.level_args ((off.wrapping_add 1#usize).wrapping_add i).val = some v := by
      have h1 : (off.wrapping_add 1#usize).val = off.val + 1 :=
        usize_wrapping_add_val off 1#usize (by have : (1#usize).val = 1 := rfl; omega)
      have h2 : ((off.wrapping_add 1#usize).wrapping_add i).val = off.val + 1 + i.val := by
        rw [usize_wrapping_add_val _ i (by rw [h1]; omega), h1]
      rw [h2, hcells i.val hlt, hv']
    have hidx : scope_backend.Storage.level_args_uncached s
        ((off.wrapping_add 1#usize).wrapping_add i) = ok v :=
      hwLA.level_args_uncached_of_arenaCell hcell
    rw [hidx, bind_ok]
    rw [← cast_u64_eq_from v]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    have hi1 : (i.wrapping_add 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by have : (1#usize).val = 1 := rfl; omega)
    exact ih hash1 (i.wrapping_add 1#usize) res (by omega) h
  · have hlt1 : ¬ i < Slice.len sl := by rw [UScalar.lt_equiv, hlenSl]; exact hlt
    have hlt2 : ¬ i < nLen := by rw [UScalar.lt_equiv, hlenv]; exact hlt
    dsimp only at h
    rw [ite_eq_right hlt1] at h
    change (if i < nLen then _ else _) = ok res
    rw [ite_eq_right hlt2]
    exact h

private theorem fp_loop1_eq_node (digits : alloc.vec.Vec U32) :
    ∀ (hash : U64) (i : Usize) (res : U64),
      verified_node_eq.fingerprint_loop1 digits hash i = ok res →
      scope_backend.Storage.fingerprint_packed_loop1 digits hash i = ok res := by
  partial_induct verified_node_eq.fingerprint_loop1
  intro loop ih hash i res h
  rw [scope_backend.Storage.fingerprint_packed_loop1]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    rw [hv, bind_ok, ← cast_u64_eq_from v]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    exact ih hash1 (i.wrapping_add 1#usize) res h
  · rename_i hge
    simp only [hge, ↓reduceIte] at h ⊢
    exact h

private theorem fp_loop2_eq_node (bytes : Slice U8) :
    ∀ (hash : U64) (i : Usize) (res : U64),
      verified_node_eq.fingerprint_loop2 bytes hash i = ok res →
      scope_backend.Storage.fingerprint_packed_loop2 bytes hash i = ok res := by
  partial_induct verified_node_eq.fingerprint_loop2
  intro loop ih hash i res h
  rw [scope_backend.Storage.fingerprint_packed_loop2]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    rw [hv, bind_ok, ← cast_u64_u8_eq_from v]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    exact ih hash1 (i.wrapping_add 1#usize) res h
  · rename_i hge
    simp only [hge, ↓reduceIte] at h ⊢
    exact h

private theorem mapM_range_len_cells {α : Type} {f : Nat → Option α} {n : Nat} {ls : List α}
    (h : (List.range n).mapM f = some ls) :
    ls.length = n ∧ ∀ j, j < n → f j = ls[j]? := by
  induction n generalizing ls with
  | zero =>
    simp at h; subst h; exact ⟨rfl, fun _ hj => by omega⟩
  | succ k ih =>
    rw [List.range_succ, List.mapM_append] at h
    cases hr : (List.range k).mapM f with
    | none => simp [hr] at h
    | some pre =>
      rw [hr] at h
      simp only [List.mapM_cons, List.mapM_nil] at h
      cases fk : f k with
      | none => simp [fk] at h
      | some v =>
        simp only [fk, Bind.bind, Pure.pure, Option.bind, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hcells⟩ := ih hr
        refine ⟨by simp [hlen], fun j hj => ?_⟩
        by_cases hjk : j < k
        · rw [hcells j hjk, List.getElem?_append_left (by omega)]
        · have hjeq : j = k := by omega
          subst hjeq
          rw [fk, List.getElem?_append_right (by omega)]
          simp [hlen]

private theorem universeArgsOfList_toList {ls : List U32} {us : expr_ast.universe_args.UniverseArgs}
    (h : universeArgsOfList ls = some us) : UniverseArgs.toList us = ls := by
  unfold universeArgsOfList at h
  split at h
  · subst_vars; cases h; rfl
  · split at h
    · cases h; exact Slice.from_val ls _
    · cases h

private theorem universeArgs_as_slice_val {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) :
    sl.val = UniverseArgs.toList us := by
  unfold expr_ast.universe_args.UniverseArgs.as_slice at h
  cases us with
  | none =>
    cases Result.ok_injective h
    rfl
  | some v =>
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    unfold alloc.vec.Vec.as_slice at h
    cases Result.ok_injective h
    rfl

private theorem wide_bit_val : scope_backend.WIDE_BIT = ok 0x80000000#u32 := by
  unfold scope_backend.WIDE_BIT; rfl

private theorem not_wide_bit_eq : (~~~ 0x80000000#u32) = 0x7fffffff#u32 := by decide

/-- If cell `id` in a well-formed store reads `old` with `NodeSame old node`, then
`Storage.fingerprint_packed s id` agrees with `verified_node_eq.fingerprint node`. -/
theorem fingerprint_packed_eq_node {s : scope_backend.Storage} {id : U32}
    {old node : expr_ast.Node} {w : U64}
    (hw : TermStoreWF s) (hcell : termCell s id.val = some old) (hsame : NodeSame old node)
    (hfp : verified_node_eq.fingerprint node = ok w) :
    scope_backend.Storage.fingerprint_packed s id = ok w := by
  unfold termCell at hcell
  cases hp : arenaCell s.packed id.val with
  | none => rw [hp] at hcell; cases hcell
  | some p =>
    rw [hp] at hcell
    simp only [Bind.bind, Option.bind] at hcell
    unfold scope_backend.Storage.fingerprint_packed
    simp only [lift, bind_ok]
    have hpIdx : scope_backend.Storage.packed_uncached s (UScalar.cast .Usize id) = ok p :=
      hw.packed.packed_uncached_of_arenaCell (by rw [cast_usize_u32_val]; exact hp)
    rw [hpIdx, bind_ok]
    cases hk : p.kind <;> simp only [hk] at hcell ⊢
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      subst hsame; simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      subst hsame; simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      subst hsame; simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases hcl : constLevels s p with
      | none => rw [hcl] at hcell; cases hcell
      | some ls =>
        rw [hcl] at hcell; dsimp only at hcell
        cases hua : universeArgsOfList ls with
        | none => rw [hua] at hcell; cases hcell
        | some us0 =>
          rw [hua] at hcell; dsimp only at hcell
          cases hcell
          cases node <;> simp [NodeSame] at hsame
          rename_i nm' us'
          obtain ⟨rfl, hus⟩ := hsame
          unfold verified_node_eq.fingerprint at hfp
          obtain ⟨sl, hsl, hfp⟩ := bind_eq_ok hfp
          simp only [lift, bind_ok] at hfp
          obtain ⟨hash, hh, hfp⟩ := bind_eq_ok hfp
          rw [← cast_u64_eq_from p.a, hh, bind_ok]
          have hslVal : sl.val = ls := by
            rw [universeArgs_as_slice_val hsl, ← hus, universeArgsOfList_toList hua]
          unfold constLevels at hcl
          unfold scope_backend.PackedNode.decode_const_levels
          by_cases h1 : p.b = 0#u32
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hcl
            subst hcl
            simp only [h1, ↓reduceIte, bind_ok]
            rw [verified_node_eq.fingerprint_loop0] at hfp
            have hlen0 : (Slice.len sl).val = 0 := by change sl.val.length = 0; rw [hslVal]; rfl
            have hnot : ¬ (0#usize < Slice.len sl) := by rw [UScalar.lt_equiv, hlen0]; omega
            simpa [hnot] using hfp
          · rw [ite_eq_right h1] at hcl ⊢
            rw [wide_bit_val, bind_ok]
            simp only [lift, bind_ok]
            by_cases h2 : (p.b &&& 0x80000000#u32) ≠ 0#u32
            · rw [ite_eq_left h2] at hcl
              cases hcl
              have h2b : ((p.b &&& 0x80000000#u32) != 0#u32) = true := by
                simp only [bne_iff_ne, ne_eq]; exact h2
              rw [ite_eq_left h2b]
              simp only [not_wide_bit_eq, bind_ok]
              rw [verified_node_eq.fingerprint_loop0] at hfp
              have hlen1 : (Slice.len sl).val = 1 := by change sl.val.length = 1; rw [hslVal]; rfl
              have h0v : (0#usize).val = 0 := rfl
              have h1v' : (1#usize).val = 1 := rfl
              have h0lt : 0#usize < Slice.len sl := by rw [UScalar.lt_equiv, hlen1, h0v]; omega
              change (if 0#usize < Slice.len sl then _ else _) = ok w at hfp
              rw [ite_eq_left h0lt] at hfp
              simp only [lift, bind_ok] at hfp
              have hget0 : Slice.index_usize sl 0#usize = ok (p.b &&& 0x7fffffff#u32) := by
                unfold Slice.index_usize
                have : sl.val[0]? = some (p.b &&& 0x7fffffff#u32) := by simp [hslVal]
                simp [this]
              rw [hget0, bind_ok] at hfp
              obtain ⟨h1', hh1', hfp⟩ := bind_eq_ok hfp
              rw [verified_node_eq.fingerprint_loop0] at hfp
              have h1val : ((0#usize).wrapping_add 1#usize).val = 1 := by
                exact usize_wrapping_add_val 0#usize 1#usize (by have := usize_max_ge_pow31; omega)
              have h1not : ¬ ((0#usize).wrapping_add 1#usize < Slice.len sl) := by
                rw [UScalar.lt_equiv, h1val, hlen1]; omega
              change (if (0#usize).wrapping_add 1#usize < Slice.len sl then _ else _) = ok w at hfp
              rw [ite_eq_right h1not] at hfp
              cases Result.ok_injective hfp
              rw [← cast_u64_eq_from]; exact hh1'
            · rw [ite_eq_right h2] at hcl
              have h2b : ((p.b &&& 0x80000000#u32) != 0#u32) = false := by
                simp only [bne_eq_false_iff_eq]; exact Classical.not_not.mp h2
              rw [ite_eq_right (by simp [h2b])]
              simp only [bind_ok]
              have hpbPos : 1 ≤ p.b.val := by
                by_contra h0
                exact h1 (UScalar.eq_of_val_eq (by change p.b.val = 0; omega))
              have hoffVal : (UScalar.cast .Usize (p.b.wrapping_sub 1#u32)).val = p.b.val - 1 := by
                rw [cast_usize_u32_val]
                have := Leap.Refinement.Models.uscalar_wrapping_sub_val p.b 1#u32 (by
                  show (1#u32).val ≤ p.b.val; exact hpbPos)
                simpa using this
              dsimp only at hcl
              cases hlenC : arenaCell s.level_args (p.b.val - 1) with
              | none => rw [hlenC] at hcl; cases hcl
              | some len32 =>
                rw [hlenC] at hcl
                simp only [Bind.bind, Option.bind] at hcl
                obtain ⟨hlenEq, hcells⟩ := mapM_range_len_cells hcl
                have hlenLt := hw.level_args.some_lt hlenC
                have hoff1 : (UScalar.cast .Usize (p.b.wrapping_sub 1#u32)).val + 1 + ls.length ≤
                    arenaLen s.level_args := by
                  rw [hoffVal]
                  cases hl0 : len32.val with
                  | zero => omega
                  | succ k =>
                    have hlast := hcells k (by omega)
                    cases hlastV : ls[k]? with
                    | none =>
                      have : k < ls.length := by omega
                      exact absurd hlastV (by simp [List.getElem?_eq_getElem this])
                    | some v =>
                      rw [hlastV] at hlast
                      have := hw.level_args.some_lt hlast
                      omega
                have hlenIdx : scope_backend.Storage.level_args_uncached s
                    (UScalar.cast .Usize (p.b.wrapping_sub 1#u32)) = ok len32 :=
                  hw.level_args.level_args_uncached_of_arenaCell (by rw [hoffVal]; exact hlenC)
                rw [hlenIdx, bind_ok]
                have hcast : UScalar.cast .Usize len32 = ⟨BitVec.ofNat UScalarTy.Usize.numBits ls.length⟩ := by
                  apply UScalar.eq_of_val_eq
                  have hlt : ls.length < 2 ^ System.Platform.numBits := by
                    have := hw.levelArgsBound
                    cases System.Platform.numBits_eq <;> simp [*] <;> omega
                  rw [cast_usize_u32_val, ← hlenEq]
                  simpa [UScalar.val, UScalarTy.numBits] using (Nat.mod_eq_of_lt (by omega)).symm
                rw [hcast]
                exact fp_loop0_eq_node hw.level_args hslVal hoff1 hw.levelArgsBound
                  (fun j hj => by rw [hoffVal]; exact hcells j (by omega))
                  hash 0#usize w (Nat.zero_le _) hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases he : arenaCell s.extra p.b.val with
      | none => rw [he] at hcell; cases hcell
      | some pair =>
        rw [he] at hcell; dsimp only at hcell
        have hl : pair.val.length = 2 := pair.property
        have h0p : pair.val[0]? = some (pair.val[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
        have h1p : pair.val[1]? = some (pair.val[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [h0p] at hcell; dsimp only at hcell
        rw [h1p] at hcell; dsimp only at hcell
        cases hcell
        cases node <;> simp [NodeSame] at hsame
        obtain ⟨rfl, rfl, rfl⟩ := hsame
        have heIdx : scope_backend.Storage.extra_uncached s (UScalar.cast .Usize p.b) = ok pair :=
          hw.extra.extra_uncached_of_arenaCell (by rw [cast_usize_u32_val]; exact he)
        rw [heIdx, bind_ok]
        have hi0 : Array.index_usize pair 0#usize = ok (pair.val[0]'(by omega)) := by
          unfold Array.index_usize; simp
        have hi1 : Array.index_usize pair 1#usize = ok (pair.val[1]'(by omega)) := by
          unfold Array.index_usize; simp
        rw [hi0, bind_ok, hi1, bind_ok]
        simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases he : arenaCell s.extra p.b.val with
      | none => rw [he] at hcell; cases hcell
      | some pair =>
        rw [he] at hcell; dsimp only at hcell
        have hl : pair.val.length = 2 := pair.property
        have h0p : pair.val[0]? = some (pair.val[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
        have h1p : pair.val[1]? = some (pair.val[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [h0p] at hcell; dsimp only at hcell
        rw [h1p] at hcell; dsimp only at hcell
        cases hcell
        cases node <;> simp [NodeSame] at hsame
        obtain ⟨rfl, rfl, rfl⟩ := hsame
        have heIdx : scope_backend.Storage.extra_uncached s (UScalar.cast .Usize p.b) = ok pair :=
          hw.extra.extra_uncached_of_arenaCell (by rw [cast_usize_u32_val]; exact he)
        rw [heIdx, bind_ok]
        have hi0 : Array.index_usize pair 0#usize = ok (pair.val[0]'(by omega)) := by
          unfold Array.index_usize; simp
        have hi1 : Array.index_usize pair 1#usize = ok (pair.val[1]'(by omega)) := by
          unfold Array.index_usize; simp
        rw [hi0, bind_ok, hi1, bind_ok]
        simpa [verified_node_eq.fingerprint, lift, bind_ok, cast_u64_eq_from] using hfp
    · cases hn : arenaCell s.nats p.a.val with
      | none => rw [hn] at hcell; cases hcell
      | some bu =>
        rw [hn] at hcell; dsimp only at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        rename_i bu'
        have hbeq : bu = bu' := by cases bu; cases bu'; simp at hsame; subst hsame; rfl
        subst hbeq
        have hnIdx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord s.nats (UScalar.cast .Usize p.a) = ok bu :=
          arena_index_of_cell (by rw [cast_usize_u32_val]; exact hn)
        rw [hnIdx, bind_ok]
        unfold verified_node_eq.fingerprint at hfp
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hfp ⊢
        obtain ⟨digits, hdig, hfp⟩ := bind_eq_ok hfp
        rw [hdig, bind_ok]
        exact fp_loop1_eq_node digits 10#u64 0#usize w hfp
    · cases hs : arenaCell s.strs p.a.val with
      | none => rw [hs] at hcell; cases hcell
      | some st =>
        rw [hs] at hcell; dsimp only at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        rename_i st'
        have hseq : st = st' := hsame
        subst hseq
        have hsIdx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord s.strs (UScalar.cast .Usize p.a) = ok st :=
          arena_index_of_cell (by rw [cast_usize_u32_val]; exact hs)
        rw [hsIdx, bind_ok]
        unfold verified_node_eq.fingerprint at hfp
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hfp ⊢
        obtain ⟨s2, hs2, hfp⟩ := bind_eq_ok hfp
        obtain ⟨bs, hbs, hfp⟩ := bind_eq_ok hfp
        have hbs' : alloc.string.String.as_bytes st = ok bs := by
          unfold core.str.Str.as_bytes at hbs
          cases Result.ok_injective hbs
          exact hs2
        rw [hbs', bind_ok]
        exact fp_loop2_eq_node bs 11#u64 0#usize w hfp

/-- Backwards transfer of `fingerprint_packed` to an earlier prefix `s₀` for any cell that already
decoded in `s₀` (used by `Storage::rewind`). -/
theorem fingerprint_packed_back_of_prefix {s₀ s : scope_backend.Storage} {id : U32}
    {nd : expr_ast.Node} {w : U64}
    (hw₀ : TermStoreWF s₀) (hw : TermStoreWF s) (hx : TermArenasExtend s₀ s)
    (hcell₀ : termCell s₀ id.val = some nd)
    (hfp : scope_backend.Storage.fingerprint_packed s id = ok w) :
    scope_backend.Storage.fingerprint_packed s₀ id = ok w := by
  unfold termCell at hcell₀
  cases hp₀ : arenaCell s₀.packed id.val with
  | none => rw [hp₀] at hcell₀; cases hcell₀
  | some p =>
    rw [hp₀] at hcell₀
    simp only [Bind.bind, Option.bind] at hcell₀
    unfold scope_backend.Storage.fingerprint_packed at hfp ⊢
    simp only [lift, bind_ok] at hfp ⊢
    obtain ⟨p', hp', hfp⟩ := bind_eq_ok hfp
    have hpEq : p' = p := by
      have h1 := hw.packed.arenaCell_of_packed_uncached hp'
      have h2 := hx.packed _ _ hp₀
      rw [cast_usize_u32_val] at h1
      rw [h2] at h1
      exact (Option.some.inj h1).symm
    cases hpEq
    have hp0Idx : scope_backend.Storage.packed_uncached s₀ (UScalar.cast .Usize id) = ok p :=
      hw₀.packed.packed_uncached_of_arenaCell (by rw [cast_usize_u32_val]; exact hp₀)
    rw [hp0Idx, bind_ok]
    cases hk : p.kind <;> simp only [hk] at hcell₀ hfp ⊢
    · exact hfp
    · exact hfp
    · exact hfp
    · cases hcl : constLevels s₀ p with
      | none => rw [hcl] at hcell₀; cases hcell₀
      | some ls =>
        obtain ⟨hash, hh, hfp⟩ := bind_eq_ok hfp
        rw [hh, bind_ok]
        obtain ⟨clt, hclt, hfp⟩ := bind_eq_ok hfp
        rw [hclt, bind_ok]
        cases clt with
        | Empty => exact hfp
        | Single l => exact hfp
        | Pooled off =>
          unfold scope_backend.PackedNode.decode_const_levels at hclt
          unfold constLevels at hcl
          by_cases h1 : p.b = 0#u32
          · simp [h1] at hclt
          · simp only [h1, ↓reduceIte, wide_bit_val, lift, bind_ok] at hclt hcl
            by_cases h2 : (p.b &&& 0x80000000#u32) ≠ 0#u32
            · have h2b : ((p.b &&& 0x80000000#u32) != 0#u32) = true := by simpa [bne] using h2
              simp [h2b] at hclt
            · have h2b : ((p.b &&& 0x80000000#u32) != 0#u32) = false := by
                simp only [bne_eq_false_iff_eq]; exact Classical.not_not.mp h2
              simp only [h2b, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
                scope_backend.ConstLevelsTag.Pooled.injEq] at hclt
              subst hclt
              simp only [h2, ↓reduceIte] at hcl
              have hpbPos : 1 ≤ p.b.val := by
                by_contra h0; exact h1 (UScalar.eq_of_val_eq (by change p.b.val = 0; omega))
              have hoffVal : (UScalar.cast .Usize (p.b.wrapping_sub 1#u32)).val = p.b.val - 1 := by
                rw [cast_usize_u32_val]
                have := Leap.Refinement.Models.uscalar_wrapping_sub_val p.b 1#u32 (by
                  show (1#u32).val ≤ p.b.val; exact hpbPos)
                simpa using this
              cases hlenC : arenaCell s₀.level_args (p.b.val - 1) with
              | none => rw [hlenC] at hcl; cases hcl
              | some len32 =>
                rw [hlenC] at hcl
                simp only [Bind.bind, Option.bind] at hcl
                obtain ⟨hlenEq, hcells⟩ := mapM_range_len_cells hcl
                obtain ⟨len32', hlen32', hfp⟩ := bind_eq_ok hfp
                have hlenEq' : len32' = len32 := by
                  have := hw.level_args.arenaCell_of_level_args_uncached hlen32'
                  rw [hoffVal, hx.level_args _ _ hlenC] at this
                  exact (Option.some.inj this).symm
                cases hlenEq'
                have hlen0Idx : scope_backend.Storage.level_args_uncached s₀
                    (UScalar.cast .Usize (p.b.wrapping_sub 1#u32)) = ok len32 :=
                  hw₀.level_args.level_args_uncached_of_arenaCell (by rw [hoffVal]; exact hlenC)
                dsimp only
                rw [hlen0Idx, bind_ok]
                have hbound0 : (p.b.val - 1) + 1 + len32.val ≤ arenaLen s₀.level_args := by
                  have hlenLt := hw₀.level_args.some_lt hlenC
                  cases hl0 : len32.val with
                  | zero => omega
                  | succ k =>
                    have hlast := hcells k (by omega)
                    cases hlastV : ls[k]? with
                    | none =>
                      have : k < ls.length := by omega
                      exact absurd hlastV (by simp [List.getElem?_eq_getElem this])
                    | some v =>
                      rw [hlastV] at hlast
                      have := hw₀.level_args.some_lt hlast
                      omega
                have hloopBack :
                    ∀ (off len : Usize), off.val = p.b.val - 1 → len.val = len32.val →
                    ∀ (hash : U64) (i : Usize) (res : U64),
                      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok res →
                      scope_backend.Storage.fingerprint_packed_loop0 s₀ hash off len i = ok res := by
                  intro off len hoffV hlenV
                  let tgt := scope_backend.Storage.fingerprint_packed_loop0 s₀
                  suffices hs : ∀ (hash : U64) (i : Usize) (res : U64),
                      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok res →
                      tgt hash off len i = ok res from hs
                  partial_induct scope_backend.Storage.fingerprint_packed_loop0
                  intro loop ih hash i res h
                  change scope_backend.Storage.fingerprint_packed_loop0 s₀ hash off len i = ok res
                  rw [scope_backend.Storage.fingerprint_packed_loop0]
                  dsimp only at h ⊢
                  split at h
                  · rename_i hlt
                    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
                    obtain ⟨v, hv, h⟩ := bind_eq_ok h
                    have hiLt : i.val < len32.val := by
                      have : i.val < len.val := hlt
                      omega
                    have hmax := usize_max_ge_pow31
                    have h1v' : (1#usize).val = 1 := rfl
                    have h1' : (off.wrapping_add 1#usize).val = (p.b.val - 1) + 1 := by
                      rw [usize_wrapping_add_val _ 1#usize (by rw [hoffV, h1v']; have := hw₀.levelArgsBound; omega),
                        hoffV, h1v']
                    have h2' : ((off.wrapping_add 1#usize).wrapping_add i).val = (p.b.val - 1) + 1 + i.val := by
                      rw [usize_wrapping_add_val _ i (by rw [h1']; have := hw₀.levelArgsBound; omega), h1']
                    have hcell0 : arenaCell s₀.level_args ((off.wrapping_add 1#usize).wrapping_add i).val = some v := by
                      rw [h2']
                      have hc0 := hcells i.val hiLt
                      cases hls : ls[i.val]? with
                      | none =>
                        have : i.val < ls.length := by omega
                        exact absurd hls (by simp [List.getElem?_eq_getElem this])
                      | some v0 =>
                        rw [hls] at hc0
                        have hv' := hw.level_args.arenaCell_of_level_args_uncached hv
                        rw [h2', hx.level_args _ _ hc0] at hv'
                        cases Option.some.inj hv'
                        exact hc0
                    have hv0Idx : scope_backend.Storage.level_args_uncached s₀
                        ((off.wrapping_add 1#usize).wrapping_add i) = ok v :=
                      hw₀.level_args.level_args_uncached_of_arenaCell hcell0
                    rw [hv0Idx, bind_ok]
                    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
                    rw [hh1, bind_ok]
                    exact ih hash1 (i.wrapping_add 1#usize) res h
                  · rename_i hge
                    simp only [hge, ↓reduceIte] at h ⊢
                    exact h
                exact hloopBack _ _ hoffVal (cast_usize_u32_val len32) hash 0#usize w hfp
    · exact hfp
    · exact hfp
    · exact hfp
    · cases he : arenaCell s₀.extra p.b.val with
      | none => rw [he] at hcell₀; cases hcell₀
      | some pair =>
        obtain ⟨pair', hp', hfp⟩ := bind_eq_ok hfp
        have hpeq : pair' = pair := by
          have := hw.extra.arenaCell_of_extra_uncached hp'
          rw [cast_usize_u32_val, hx.extra _ _ he] at this
          exact (Option.some.inj this).symm
        cases hpeq
        have he0Idx : scope_backend.Storage.extra_uncached s₀ (UScalar.cast .Usize p.b) = ok pair :=
          hw₀.extra.extra_uncached_of_arenaCell (by rw [cast_usize_u32_val]; exact he)
        rw [he0Idx, bind_ok]
        exact hfp
    · cases he : arenaCell s₀.extra p.b.val with
      | none => rw [he] at hcell₀; cases hcell₀
      | some pair =>
        obtain ⟨pair', hp', hfp⟩ := bind_eq_ok hfp
        have hpeq : pair' = pair := by
          have := hw.extra.arenaCell_of_extra_uncached hp'
          rw [cast_usize_u32_val, hx.extra _ _ he] at this
          exact (Option.some.inj this).symm
        cases hpeq
        have he0Idx : scope_backend.Storage.extra_uncached s₀ (UScalar.cast .Usize p.b) = ok pair :=
          hw₀.extra.extra_uncached_of_arenaCell (by rw [cast_usize_u32_val]; exact he)
        rw [he0Idx, bind_ok]
        exact hfp
    · cases hn : arenaCell s₀.nats p.a.val with
      | none => rw [hn] at hcell₀; cases hcell₀
      | some bu =>
        obtain ⟨bu', hb', hfp⟩ := bind_eq_ok hfp
        have hbeq : bu' = bu := by
          have := arenaCell_of_index hb'
          rw [cast_usize_u32_val, hx.nats _ _ hn] at this
          exact (Option.some.inj this).symm
        cases hbeq
        have hn0Idx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord s₀.nats (UScalar.cast .Usize p.a) = ok bu :=
          arena_index_of_cell (by rw [cast_usize_u32_val]; exact hn)
        rw [hn0Idx, bind_ok]
        exact hfp
    · cases hs : arenaCell s₀.strs p.a.val with
      | none => rw [hs] at hcell₀; cases hcell₀
      | some st =>
        obtain ⟨st', hs', hfp⟩ := bind_eq_ok hfp
        have hseq : st' = st := by
          have := arenaCell_of_index hs'
          rw [cast_usize_u32_val, hx.strs _ _ hs] at this
          exact (Option.some.inj this).symm
        cases hseq
        have hs0Idx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord s₀.strs (UScalar.cast .Usize p.a) = ok st :=
          arena_index_of_cell (by rw [cast_usize_u32_val]; exact hs)
        rw [hs0Idx, bind_ok]
        exact hfp

/-! ### 3. `HintMapsOK` and `HintChainsOK` -/

/-- Core disjointness, ordering, tag soundness, reachability, and lower-bound invariant for a pair
of hint maps `(heads, prev)` over a term store of length `bound` with packed fingerprint relation `fp`. -/
structure HintMapsOK (bound : Nat) (fp : U32 → U64 → Prop) (minId : U32)
    (heads prev : U32 → Option U32) : Prop where
  headsIn : ∀ k n, heads k = some n → n.val < bound
  prevDown : ∀ n p, prev n = some p → p.val < n.val
  prevKeysIn : ∀ n p, prev n = some p → n.val < bound
  prevInj : ∀ n n' p, prev n = some p → prev n' = some p → n = n'
  headNotPrev : ∀ k h n, heads k = some h → prev n ≠ some h
  headsInj : ∀ k k' h, heads k = some h → heads k' = some h → k = k'
  headsTag : ∀ k h, heads k = some h → ∃ hash, fp h hash ∧ UScalar.cast .U32 hash = k
  prevTag : ∀ n p, prev n = some p → ∃ wn wp, fp n wn ∧ fp p wp ∧ UScalar.cast .U32 wn = UScalar.cast .U32 wp
  prevParent : ∀ n p, prev n = some p → (∃ k, heads k = some n) ∨ (∃ n', prev n' = some n)
  headsMin : ∀ k n, heads k = some n → minId.val ≤ n.val ∧ n.val < U32.max
  prevMin : ∀ n p, prev n = some p → minId.val ≤ n.val ∧ n.val < U32.max
  prevValMin : ∀ n p, prev n = some p → minId.val ≤ p.val ∧ p.val < U32.max

theorem HintMapsOK.empty (bound : Nat) (fp : U32 → U64 → Prop) (minId : U32) :
    HintMapsOK bound fp minId (fun _ => none) (fun _ => none) where
  headsIn _ _ h := by cases h
  prevDown _ _ h := by cases h
  prevKeysIn _ _ h := by cases h
  prevInj _ _ _ h := by cases h
  headNotPrev _ _ _ h := by cases h
  headsInj _ _ _ h := by cases h
  headsTag _ _ h := by cases h
  prevTag _ _ h := by cases h
  prevParent _ _ h := by cases h
  headsMin _ _ h := by cases h
  prevMin _ _ h := by cases h
  prevValMin _ _ h := by cases h

theorem HintMapsOK.congr {bound bound' : Nat} {fp fp' : U32 → U64 → Prop} {minId minId' : U32}
    {heads heads' prev prev' : U32 → Option U32} (h : HintMapsOK bound fp minId heads prev)
    (hb : bound = bound') (hfp : ∀ id hash, id.val < bound → fp id hash → fp' id hash)
    (hmin : minId'.val ≤ minId.val)
    (hh : ∀ k, heads' k = heads k) (hp : ∀ n, prev' n = prev n) :
    HintMapsOK bound' fp' minId' heads' prev' where
  headsIn k n hn := hb ▸ h.headsIn k n (hh k ▸ hn)
  prevDown n p hnp := h.prevDown n p (hp n ▸ hnp)
  prevKeysIn n p hnp := hb ▸ h.prevKeysIn n p (hp n ▸ hnp)
  prevInj n n' p h1 h2 := h.prevInj n n' p (hp n ▸ h1) (hp n' ▸ h2)
  headNotPrev k id n hk hnp := h.headNotPrev k id n (hh k ▸ hk) (hp n ▸ hnp)
  headsInj k k' id h1 h2 := h.headsInj k k' id (hh k ▸ h1) (hh k' ▸ h2)
  headsTag k id hk := by
    obtain ⟨w, hw, ht⟩ := h.headsTag k id (hh k ▸ hk)
    exact ⟨w, hfp id w (h.headsIn k id (hh k ▸ hk)) hw, ht⟩
  prevTag n p hnp := by
    obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p (hp n ▸ hnp)
    have hltN := h.prevKeysIn n p (hp n ▸ hnp)
    have hltP := Nat.lt_trans (h.prevDown n p (hp n ▸ hnp)) hltN
    exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
  prevParent n p hnp := by
    rcases h.prevParent n p (hp n ▸ hnp) with ⟨k, hk⟩ | ⟨n', hn'⟩
    · left; exact ⟨k, by rw [hh k]; exact hk⟩
    · right; exact ⟨n', by rw [hp n']; exact hn'⟩
  headsMin k n hn := ⟨Nat.le_trans hmin (h.headsMin k n (hh k ▸ hn)).1, (h.headsMin k n (hh k ▸ hn)).2⟩
  prevMin n p hnp := ⟨Nat.le_trans hmin (h.prevMin n p (hp n ▸ hnp)).1, (h.prevMin n p (hp n ▸ hnp)).2⟩
  prevValMin n p hnp := ⟨Nat.le_trans hmin (h.prevValMin n p (hp n ▸ hnp)).1, (h.prevValMin n p (hp n ▸ hnp)).2⟩

theorem HintMapsOK.mono {bound bound' : Nat} {fp fp' : U32 → U64 → Prop} {minId minId' : U32}
    {heads prev : U32 → Option U32} (h : HintMapsOK bound fp minId heads prev)
    (hb : bound ≤ bound') (hfp : ∀ id hash, id.val < bound → fp id hash → fp' id hash)
    (hmin : minId'.val ≤ minId.val) :
    HintMapsOK bound' fp' minId' heads prev where
  headsIn k n hn := Nat.lt_of_lt_of_le (h.headsIn k n hn) hb
  prevDown := h.prevDown
  prevKeysIn n p hp := Nat.lt_of_lt_of_le (h.prevKeysIn n p hp) hb
  prevInj := h.prevInj
  headNotPrev := h.headNotPrev
  headsInj := h.headsInj
  headsTag k id hid := by
    obtain ⟨hash, hf, hk⟩ := h.headsTag k id hid
    exact ⟨hash, hfp id hash (h.headsIn k id hid) hf, hk⟩
  prevTag n p hp := by
    obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p hp
    have hltN := h.prevKeysIn n p hp
    have hltP := Nat.lt_trans (h.prevDown n p hp) hltN
    exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
  prevParent := h.prevParent
  headsMin k n hn := ⟨Nat.le_trans hmin (h.headsMin k n hn).1, (h.headsMin k n hn).2⟩
  prevMin n p hp := ⟨Nat.le_trans hmin (h.prevMin n p hp).1, (h.prevMin n p hp).2⟩
  prevValMin n p hp := ⟨Nat.le_trans hmin (h.prevValMin n p hp).1, (h.prevValMin n p hp).2⟩

theorem HintMapsOK.insert {bound bound' : Nat} {fp fp' : U32 → U64 → Prop} {minId minId' : U32}
    {heads prev : U32 → Option U32} {tag id : U32} {hash : U64}
    (h : HintMapsOK bound fp minId heads prev)
    (hge : bound ≤ id.val) (hlt : id.val < bound') (hmax : id.val < U32.max)
    (hfp : ∀ x w, x.val < bound → fp x w → fp' x w)
    (hfpNew : fp' id hash) (htag : UScalar.cast .U32 hash = tag)
    (hmin1 : minId'.val ≤ minId.val) (hmin2 : minId'.val ≤ id.val) :
    let heads' := fun k => if k = tag then some id else heads k
    let prev' := match heads tag with
      | some older => fun n => if n = id then some older else prev n
      | none => prev
    HintMapsOK bound' fp' minId' heads' prev' := by
  intro heads' prev'
  have hidNotHead : ∀ k, heads k ≠ some id := fun k hk => by
    have := h.headsIn k id hk; omega
  have hidNotPrevKey : prev id = none := by
    cases hp : prev id with
    | none => rfl
    | some p => have := h.prevKeysIn id p hp; omega
  have hidNotPrevVal : ∀ n, prev n ≠ some id := fun n hn => by
    have h1 := h.prevDown n id hn
    have h2 := h.prevKeysIn n id hn
    omega
  cases hOld : heads tag with
  | none =>
    have hprev' : prev' = prev := by simp [prev', hOld]
    rw [hprev']
    refine ⟨?_, h.prevDown, ?_, h.prevInj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact hlt
      · exact Nat.lt_of_lt_of_le (h.headsIn k n hn) (by omega)
    · intro n p hp
      exact Nat.lt_of_lt_of_le (h.prevKeysIn n p hp) (by omega)
    · intro k x n hx hp
      simp only [heads'] at hx
      split at hx
      · cases hx; exact hidNotPrevVal n hp
      · exact h.headNotPrev k x n hx hp
    · intro k k' x hx hx'
      simp only [heads'] at hx hx'
      split at hx <;> split at hx'
      · subst_vars; rfl
      · cases hx; exact absurd hx' (hidNotHead k')
      · cases hx'; exact absurd hx (hidNotHead k)
      · exact h.headsInj k k' x hx hx'
    · intro k x hx
      simp only [heads'] at hx
      split at hx
      · rename_i hkt; subst hkt; cases hx; exact ⟨hash, hfpNew, htag⟩
      · obtain ⟨w, hfw, hkw⟩ := h.headsTag k x hx
        exact ⟨w, hfp x w (h.headsIn k x hx) hfw, hkw⟩
    · intro n p hp
      obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p hp
      have hltN := h.prevKeysIn n p hp
      have hltP := Nat.lt_trans (h.prevDown n p hp) hltN
      exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
    · intro n p hp
      rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
      · left
        have hkne : k ≠ tag := fun heq => by subst heq; rw [hOld] at hk; cases hk
        exact ⟨k, by simp [heads', hkne, hk]⟩
      · right; exact ⟨n', hn'⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact ⟨hmin2, hmax⟩
      · exact ⟨Nat.le_trans hmin1 (h.headsMin k n hn).1, (h.headsMin k n hn).2⟩
    · intro n p hp
      exact ⟨Nat.le_trans hmin1 (h.prevMin n p hp).1, (h.prevMin n p hp).2⟩
    · intro n p hp
      exact ⟨Nat.le_trans hmin1 (h.prevValMin n p hp).1, (h.prevValMin n p hp).2⟩
  | some older =>
    have hprev' : prev' = fun n => if n = id then some older else prev n := by simp [prev', hOld]
    rw [hprev']
    have holderLt : older.val < bound := h.headsIn tag older hOld
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact hlt
      · exact Nat.lt_of_lt_of_le (h.headsIn k n hn) (by omega)
    · intro n p hp
      split at hp
      · rename_i hnid; subst hnid; cases hp; omega
      · exact h.prevDown n p hp
    · intro n p hp
      split at hp
      · rename_i hnid; subst hnid; exact hlt
      · exact Nat.lt_of_lt_of_le (h.prevKeysIn n p hp) (by omega)
    · intro n n' p hp hp'
      split at hp <;> split at hp'
      · rename_i h1 h2; subst h1 h2; rfl
      · rename_i h1 _; subst h1; cases hp; exact absurd hp' (h.headNotPrev tag older n' hOld)
      · rename_i _ h2; subst h2; cases hp'; exact absurd hp (h.headNotPrev tag older n hOld)
      · exact h.prevInj n n' p hp hp'
    · intro k x n hx hp
      simp only [heads'] at hx
      split at hx
      · cases hx
        split at hp
        · cases hp; omega
        · exact hidNotPrevVal n hp
      · rename_i hkne
        split at hp
        · cases hp
          exact hkne (h.headsInj k tag older hx hOld)
        · exact h.headNotPrev k x n hx hp
    · intro k k' x hx hx'
      simp only [heads'] at hx hx'
      split at hx <;> split at hx'
      · rename_i h1 h2; subst h1 h2; rfl
      · cases hx; exact absurd hx' (hidNotHead k')
      · cases hx'; exact absurd hx (hidNotHead k)
      · exact h.headsInj k k' x hx hx'
    · intro k x hx
      simp only [heads'] at hx
      split at hx
      · rename_i hkt; subst hkt; cases hx; exact ⟨hash, hfpNew, htag⟩
      · obtain ⟨w, hfw, hkw⟩ := h.headsTag k x hx
        exact ⟨w, hfp x w (h.headsIn k x hx) hfw, hkw⟩
    · intro n p hp
      split at hp
      · rename_i hnid; subst hnid; cases hp
        obtain ⟨wo, hfwo, hkwo⟩ := h.headsTag tag older hOld
        exact ⟨hash, wo, hfpNew, hfp older wo holderLt hfwo, by rw [htag, hkwo]⟩
      · obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p hp
        have hltN := h.prevKeysIn n p hp
        have hltP := Nat.lt_trans (h.prevDown n p hp) hltN
        exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
    · intro n p hp
      split at hp
      · rename_i hnid; subst hnid; left; exact ⟨tag, by simp [heads']⟩
      · rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
        · by_cases hkt : k = tag
          · subst hkt
            rw [hOld] at hk; cases hk
            right; exact ⟨id, by simp⟩
          · left; exact ⟨k, by simp [heads', hkt, hk]⟩
        · right
          have hn'ne : n' ≠ id := fun heq => by subst heq; rw [hidNotPrevKey] at hn'; cases hn'
          exact ⟨n', by simp [hn'ne, hn']⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact ⟨hmin2, hmax⟩
      · exact ⟨Nat.le_trans hmin1 (h.headsMin k n hn).1, (h.headsMin k n hn).2⟩
    · intro n p hp
      split at hp
      · rename_i hnid; subst hnid; exact ⟨hmin2, hmax⟩
      · exact ⟨Nat.le_trans hmin1 (h.prevMin n p hp).1, (h.prevMin n p hp).2⟩
    · intro n p hp
      split at hp
      · rename_i hnid; subst hnid; cases hp
        exact ⟨Nat.le_trans hmin1 (h.headsMin tag older hOld).1, (h.headsMin tag older hOld).2⟩
      · exact ⟨Nat.le_trans hmin1 (h.prevValMin n p hp).1, (h.prevValMin n p hp).2⟩

theorem HintMapsOK.pop {fp : U32 → U64 → Prop} {minId : U32}
    {heads prev : U32 → Option U32} {tag id : U32} {hash : U64}
    (h : HintMapsOK (id.val + 1) fp minId heads prev)
    (hfpDet : ∀ x w1 w2, fp x w1 → fp x w2 → w1 = w2)
    (hfp : fp id hash) (htag : UScalar.cast .U32 hash = tag) :
    let (heads', prev') :=
      if heads tag = some id then
        match prev id with
        | some older =>
          (fun k => if k = tag then some older else heads k,
           fun n => if n = id then none else prev n)
        | none =>
          (fun k => if k = tag then none else heads k, prev)
      else (heads, prev)
    HintMapsOK id.val fp minId heads' prev' := by
  have hnoParentOfId : ∀ n', prev n' ≠ some id := fun n' hn' => by
    have h1 := h.prevDown n' id hn'
    have h2 := h.prevKeysIn n' id hn'
    omega
  have hheadTagId : ∀ k, heads k = some id → k = tag := fun k hk => by
    obtain ⟨w, hfw, hkw⟩ := h.headsTag k id hk
    have hw := hfpDet id w hash hfw hfp
    rw [← hkw, hw, htag]
  by_cases hHit : heads tag = some id
  · cases hPrev : prev id with
    | none =>
      simp only [hHit, ↓reduceIte]
      refine ⟨?_, h.prevDown, ?_, h.prevInj, ?_, ?_, ?_, h.prevTag, ?_, ?_, h.prevMin, h.prevValMin⟩
      · intro k n hn
        split at hn
        · cases hn
        · rename_i hkne
          have hlt := h.headsIn k n hn
          have hne : n ≠ id := fun heq => by subst heq; exact hkne (hheadTagId k hn)
          have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          omega
      · intro n p hp
        have hlt := h.prevKeysIn n p hp
        have hne : n ≠ id := fun heq => by subst heq; rw [hPrev] at hp; cases hp
        have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        omega
      · intro k x n hx hp
        split at hx
        · cases hx
        · exact h.headNotPrev k x n hx hp
      · intro k k' x hx hx'
        split at hx <;> split at hx'
        · cases hx
        · cases hx
        · cases hx'
        · exact h.headsInj k k' x hx hx'
      · intro k x hx
        split at hx
        · cases hx
        · exact h.headsTag k x hx
      · intro n p hp
        rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
        · left
          have hkne : k ≠ tag := fun heq => by
            subst heq; rw [hHit] at hk; cases hk; rw [hPrev] at hp; cases hp
          exact ⟨k, by simp [hkne, hk]⟩
        · right; exact ⟨n', hn'⟩
      · intro k n hn
        split at hn
        · cases hn
        · exact h.headsMin k n hn
    | some older =>
      simp only [hHit, ↓reduceIte]
      have holderLt : older.val < id.val := h.prevDown id older hPrev
      have htagOlder : ∃ w, fp older w ∧ UScalar.cast .U32 w = tag := by
        obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag id older hPrev
        have hw := hfpDet id wn hash hfn hfp
        exact ⟨wp, hfp', by rw [← heq, hw, htag]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k n hn
        split at hn
        · cases hn; exact holderLt
        · rename_i hkne
          have hlt := h.headsIn k n hn
          have hne : n ≠ id := fun heq => by subst heq; exact hkne (hheadTagId k hn)
          have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          omega
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevDown n p hp
      · intro n p hp
        split at hp
        · cases hp
        · rename_i hne
          have hlt := h.prevKeysIn n p hp
          have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          omega
      · intro n n' p hp hp'
        split at hp <;> split at hp'
        · cases hp
        · cases hp
        · cases hp'
        · exact h.prevInj n n' p hp hp'
      · intro k x n hx hp
        split at hx
        · cases hx
          split at hp
          · cases hp
          · rename_i hne
            exact hne (h.prevInj n id older hp hPrev)
        · split at hp
          · cases hp
          · exact h.headNotPrev k x n hx hp
      · intro k k' x hx hx'
        split at hx <;> split at hx'
        · subst_vars; rfl
        · cases hx; exact absurd hPrev (h.headNotPrev k' older id hx')
        · cases hx'; exact absurd hPrev (h.headNotPrev k older id hx)
        · exact h.headsInj k k' x hx hx'
      · intro k x hx
        split at hx
        · subst_vars; cases hx; exact htagOlder
        · exact h.headsTag k x hx
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevTag n p hp
      · intro n p hp
        split at hp
        · cases hp
        · rename_i hne
          rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
          · left
            have hkne : k ≠ tag := fun heq => by subst heq; rw [hHit] at hk; cases hk; exact hne rfl
            exact ⟨k, by simp [hkne, hk]⟩
          · by_cases hn'id : n' = id
            · subst hn'id
              rw [hPrev] at hn'; cases hn'
              left; exact ⟨tag, by simp⟩
            · right; exact ⟨n', by simp [hn'id, hn']⟩
      · intro k n hn
        split at hn
        · cases hn; exact h.prevValMin id older hPrev
        · exact h.headsMin k n hn
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevMin n p hp
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevValMin n p hp
  · simp only [hHit, ↓reduceIte]
    refine ⟨?_, h.prevDown, ?_, h.prevInj, h.headNotPrev, h.headsInj, h.headsTag, h.prevTag,
      h.prevParent, h.headsMin, h.prevMin, h.prevValMin⟩
    · intro k n hn
      have hlt := h.headsIn k n hn
      have hne : n ≠ id := fun heq => by subst heq; exact hHit (hheadTagId k hn ▸ hn)
      have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      omega
    · intro n p hp
      have hlt := h.prevKeysIn n p hp
      have hne : n ≠ id := fun heq => by
        subst heq
        rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
        · exact hHit (hheadTagId k hk ▸ hk)
        · exact hnoParentOfId n' hn'
      have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      omega

/-- The term hints' chains (`heads` from a key to its newest node, `previous` from a node to the
next older node of its key) are disjoint and run down through nodes of the store, with unflat/unjournaled
base maps, tag soundness, reachability, `min_id` lower bound, and frozen base chains on forks. -/
structure HintChainsOK (s : scope_backend.Storage) : Prop where
  headsFlat : s.hints.heads.base.flat = none
  headsUndo : s.hints.heads.base.undo = none
  prevFlat : s.hints.previous.base.flat = none
  prevUndo : s.hints.previous.base.undo = none
  maps : HintMapsOK (termLen s) (fun h hash => scope_backend.Storage.fingerprint_packed s h = ok hash)
    s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous)
  baseChains : s.base_len.val > 0 →
    s.hints.private = true ∧ s.hints.heads.private = true ∧ s.hints.previous.private = true ∧
    HintMapsOK s.base_len.val (fun h hash => scope_backend.Storage.fingerprint_packed s h = ok hash)
      s.hints.min_id
      (fun k => s.hints.heads.base.local.contents.lookup k)
      (fun n => s.hints.previous.base.local.contents.lookup n)

/-! ### 4. Projections matching the writer's `HintChainsOK` interface -/

theorem HintChainsOK.headsIn {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ k n, hintGet s.hints.heads k = ok (some n) → n.val < termLen s := fun k n hk => by
  rw [interner_get_eq h.headsFlat] at hk
  exact h.maps.headsIn k n (Result.ok_injective hk)

theorem HintChainsOK.prevDown {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ n p, hintGet s.hints.previous n = ok (some p) → p.val < n.val := fun n p hp => by
  rw [interner_get_eq h.prevFlat] at hp
  exact h.maps.prevDown n p (Result.ok_injective hp)

theorem HintChainsOK.prevKeysIn {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ n p, hintGet s.hints.previous n = ok (some p) → n.val < termLen s := fun n p hp => by
  rw [interner_get_eq h.prevFlat] at hp
  exact h.maps.prevKeysIn n p (Result.ok_injective hp)

theorem HintChainsOK.prevInj {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ n n' p, hintGet s.hints.previous n = ok (some p) →
      hintGet s.hints.previous n' = ok (some p) → n = n' := fun n n' p h1 h2 => by
  rw [interner_get_eq h.prevFlat] at h1 h2
  exact h.maps.prevInj n n' p (Result.ok_injective h1) (Result.ok_injective h2)

theorem HintChainsOK.headNotPrev {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ k x n, hintGet s.hints.heads k = ok (some x) →
      hintGet s.hints.previous n ≠ ok (some x) := fun k x n hk hp => by
  rw [interner_get_eq h.headsFlat] at hk
  rw [interner_get_eq h.prevFlat] at hp
  exact h.maps.headNotPrev k x n (Result.ok_injective hk) (Result.ok_injective hp)

theorem HintChainsOK.headsInj {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ k k' x, hintGet s.hints.heads k = ok (some x) →
      hintGet s.hints.heads k' = ok (some x) → k = k' := fun k k' x h1 h2 => by
  rw [interner_get_eq h.headsFlat] at h1 h2
  exact h.maps.headsInj k k' x (Result.ok_injective h1) (Result.ok_injective h2)

theorem HintChainsOK.headsListed {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ v, verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads = ok v →
      (v.val.map Prod.fst).Nodup ∧ ∀ e ∈ v.val, hintGet s.hints.heads e.1 = ok (some e.2) :=
  fun _ hv => interner_entries_spec h.headsFlat hv

/-! ### 5. Establishment and preservation across every `Storage` operation -/

theorem HintChainsOK.of_default {s : scope_backend.Storage}
    (hbl : s.base_len = 0#usize)
    (hdef : scope_backend.TermHints.Insts.CoreDefaultDefault.default =
      ok { s.hints with packed := none }) : HintChainsOK s := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨h0, hh0, hdef⟩ := bind_eq_ok hdef
  obtain ⟨p0, hp0, hdef⟩ := bind_eq_ok hdef
  have eq := Result.ok_injective hdef
  have hhe : h0 = s.hints.heads := congrArg scope_backend.TermHints.heads eq
  have hpe : p0 = s.hints.previous := congrArg scope_backend.TermHints.previous eq
  subst hhe hpe
  obtain ⟨hf1, hu1, -, -, -, hlu1⟩ := interner_default_spec hh0
  obtain ⟨hf2, hu2, -, -, -, hlu2⟩ := interner_default_spec hp0
  exact {
    headsFlat := hf1
    headsUndo := hu1
    prevFlat := hf2
    prevUndo := hu2
    maps := (HintMapsOK.empty (termLen s) _ s.hints.min_id).congr rfl (fun _ _ _ h => h) le_rfl hlu1 hlu2
    baseChains := fun hpos => by simp [hbl] at hpos
  }

theorem HintChainsOK.of_arenas_extend {s s' : scope_backend.Storage}
    (hc : HintChainsOK s) (hw : TermStoreWF s) (hw' : TermStoreWF s') (hx : TermArenasExtend s s')
    (hlen : termLen s ≤ termLen s')
    (hh : s'.hints = s.hints) (hbl : s'.base_len = s.base_len) :
    HintChainsOK s' := by
  have hfp : ∀ id w, id.val < termLen s →
      scope_backend.Storage.fingerprint_packed s id = ok w →
      scope_backend.Storage.fingerprint_packed s' id = ok w :=
    fun _ _ _ hf => fingerprint_packed_mono hw hw' hx hf
  exact {
    headsFlat := hh ▸ hc.headsFlat
    headsUndo := hh ▸ hc.headsUndo
    prevFlat := hh ▸ hc.prevFlat
    prevUndo := hh ▸ hc.prevUndo
    maps := hh ▸ hc.maps.mono hlen hfp le_rfl
    baseChains := fun hpos => by
      rw [hbl] at hpos ⊢
      rw [hh]
      obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
      exact ⟨p1, p2, p3, hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hw hw' hx hf) le_rfl⟩
  }

theorem HintChainsOK.of_insert {s s1 s' : scope_backend.Storage} {tag id : U32} {hash : U64}
    {th : scope_backend.TermHints}
    (hc : HintChainsOK s) (hw : TermStoreWF s) (hw1 : TermStoreWF s1) (hx : TermArenasExtend s s1)
    (hge : termLen s ≤ id.val) (hlt : id.val < termLen s1)
    (hh1 : s1.hints = s.hints) (hbl1 : s1.base_len = s.base_len)
    (hfpNew : scope_backend.Storage.fingerprint_packed s1 id = ok hash)
    (htag : UScalar.cast .U32 hash = tag)
    (hins : scope_backend.TermHints.insert s1.hints tag id = ok th)
    (hs' : s' = { s1 with hints := th }) :
    HintChainsOK s' := by
  subst hs'
  unfold scope_backend.TermHints.insert at hins
  rw [hh1] at hins
  obtain ⟨minId', hmin, hins⟩ := bind_eq_ok hins
  have hminLe : minId'.val ≤ s.hints.min_id.val ∧ minId'.val ≤ id.val := by
    split at hmin
    · cases Result.ok_injective hmin
      have : id.val < s.hints.min_id.val := by assumption
      exact ⟨by omega, le_rfl⟩
    · cases Result.ok_injective hmin
      have : ¬ id.val < s.hints.min_id.val := by assumption
      exact ⟨le_rfl, by omega⟩
  have hgetH : verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads tag =
      ok (internerLookup s.hints.heads tag) := interner_get_eq hc.headsFlat tag
  rw [hgetH, bind_ok] at hins
  have hmax : id.val < U32.max := by
    have := hw1.packedBound
    simp only [termLen] at hlt
    omega
  have hfpMono : ∀ x w, x.val < termLen s →
      scope_backend.Storage.fingerprint_packed s x = ok w →
      scope_backend.Storage.fingerprint_packed { s1 with hints := th } x = ok w :=
    fun x w _ hf => (fingerprint_packed_with_hints_iff s1 th x w).mpr (fingerprint_packed_mono hw hw1 hx hf)
  have hfpNew' : scope_backend.Storage.fingerprint_packed { s1 with hints := th } id = ok hash :=
    (fingerprint_packed_with_hints_iff s1 th id hash).mpr hfpNew
  cases hOld : internerLookup s.hints.heads tag with
  | none =>
    rw [hOld] at hins
    obtain ⟨h1, hh1', hins⟩ := bind_eq_ok hins
    cases Result.ok_injective hins
    obtain ⟨hf1, hu1, hpr1, hlu1, hbase1⟩ := interner_insert_spec hc.headsFlat hc.headsUndo hh1'
    have hmaps := hc.maps.insert hge hlt hmax hfpMono hfpNew' htag hminLe.1 hminLe.2
    simp only [hOld] at hmaps
    exact {
      headsFlat := hf1
      headsUndo := hu1
      prevFlat := hc.prevFlat
      prevUndo := hc.prevUndo
      maps := hmaps.congr rfl (fun _ _ _ hf => hf) le_rfl hlu1 (fun _ => rfl)
      baseChains := fun hpos => by
        rw [hbl1] at hpos
        obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
        refine ⟨p1, by rw [hpr1]; exact p2, p3, ?_⟩
        rw [hbase1 p2, hbl1]
        exact hm.mono le_rfl (fun x w _ hf => by
          rw [← hbl1, fingerprint_packed_with_hints_iff]
          exact fingerprint_packed_mono hw hw1 hx hf) hminLe.1
    }
  | some older =>
    rw [hOld] at hins
    obtain ⟨p1, hp1', hins⟩ := bind_eq_ok hins
    obtain ⟨h1, hh1', hins⟩ := bind_eq_ok hins
    cases Result.ok_injective hins
    obtain ⟨hfp1, hup1, hprp1, hlup1, hbasep1⟩ := interner_insert_spec hc.prevFlat hc.prevUndo hp1'
    obtain ⟨hfh1, huh1, hprh1, hluh1, hbaseh1⟩ := interner_insert_spec hc.headsFlat hc.headsUndo hh1'
    have hmaps := hc.maps.insert hge hlt hmax hfpMono hfpNew' htag hminLe.1 hminLe.2
    simp only [hOld] at hmaps
    exact {
      headsFlat := hfh1
      headsUndo := huh1
      prevFlat := hfp1
      prevUndo := hup1
      maps := hmaps.congr rfl (fun _ _ _ hf => hf) le_rfl hluh1 hlup1
      baseChains := fun hpos => by
        rw [hbl1] at hpos
        obtain ⟨q1, q2, q3, hm⟩ := hc.baseChains hpos
        refine ⟨q1, by rw [hprh1]; exact q2, by rw [hprp1]; exact q3, ?_⟩
        rw [hbaseh1 q2, hbasep1 q3, hbl1]
        exact hm.mono le_rfl (fun x w _ hf => by
          rw [← hbl1, fingerprint_packed_with_hints_iff]
          exact fingerprint_packed_mono hw hw1 hx hf) hminLe.1
    }

theorem HintChainsOK.of_freeze {s s' : scope_backend.Storage}
    (hc : HintChainsOK s) (hw : TermStoreWF s) (hw' : TermStoreWF s')
    (hx : TermArenasExtend s s') (hlen : termLen s' = termLen s)
    (hbl : s'.base_len = s.base_len) (hmin : s'.hints.min_id = s.hints.min_id)
    (hpriv : s'.hints.private = s.hints.private)
    (hfH : verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads = ok (true, s'.hints.heads))
    (hfP : verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.previous = ok (true, s'.hints.previous)) :
    HintChainsOK s' := by
  obtain ⟨hf1, hu1, hpr1, -, hlu1, hEq1⟩ := interner_freeze_spec hc.headsFlat hc.headsUndo hfH
  obtain ⟨hf2, hu2, hpr2, -, hlu2, hEq2⟩ := interner_freeze_spec hc.prevFlat hc.prevUndo hfP
  exact {
    headsFlat := hf1
    headsUndo := hu1
    prevFlat := hf2
    prevUndo := hu2
    maps := hc.maps.congr hlen.symm (fun _ _ _ hf => fingerprint_packed_mono hw hw' hx hf)
      (by rw [hmin]) hlu1 hlu2
    baseChains := fun hpos => by
      rw [hbl] at hpos ⊢
      obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
      rw [hEq1 p2, hEq2 p3, hpriv, hmin]
      exact ⟨p1, p2, p3, hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hw hw' hx hf) le_rfl⟩
  }

theorem HintChainsOK.of_fork_leased {s fork owner : scope_backend.Storage}
    {lease : scope_backend.HintsLease}
    (hc : HintChainsOK s) (hw : TermStoreWF s) (hwF : TermStoreWF fork) (hwO : TermStoreWF owner)
    (hxF : TermArenasExtend s fork) (hlenF : termLen fork = termLen s)
    (hblF : fork.base_len.val = termLen s)
    (hxO : TermArenasExtend s owner) (hlenO : termLen owner = termLen s)
    (hblO : owner.base_len = s.base_len)
    (hfork : scope_backend.TermHints.fork_leased s.hints = ok ((fork.hints, lease), owner.hints)) :
    HintChainsOK fork ∧ HintChainsOK owner := by
  unfold scope_backend.TermHints.fork_leased at hfork
  obtain ⟨⟨⟨hF, _⟩, hO⟩, hh, hfork⟩ := bind_eq_ok hfork
  obtain ⟨⟨⟨pF, _⟩, pO⟩, hp, hfork⟩ := bind_eq_ok hfork
  simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok] at hfork
  obtain ⟨oPk, -, hfork⟩ := bind_eq_ok hfork
  obtain ⟨hpair, hOwnEq⟩ := Prod.mk.inj (Result.ok_injective hfork)
  obtain ⟨hForkEq, -⟩ := Prod.mk.inj hpair
  obtain ⟨htNilH, hprH, hFbH, hFtH, hFprH, hObH, hOtH, hOprH⟩ := interner_fork_leased_spec hh
  obtain ⟨htNilP, hprP, hFbP, hFtP, hFprP, hObP, hOtP, hOprP⟩ := interner_fork_leased_spec hp
  have hFH : fork.hints.heads = hF := congrArg scope_backend.TermHints.heads hForkEq.symm
  have hFP : fork.hints.previous = pF := congrArg scope_backend.TermHints.previous hForkEq.symm
  have hFmin : fork.hints.min_id = s.hints.min_id := by rw [← hForkEq]
  have hFpriv : fork.hints.private = true := by rw [← hForkEq]
  have hOH : owner.hints.heads = hO := congrArg scope_backend.TermHints.heads hOwnEq.symm
  have hOP : owner.hints.previous = pO := congrArg scope_backend.TermHints.previous hOwnEq.symm
  have hOmin : owner.hints.min_id = s.hints.min_id := by rw [← hOwnEq]
  have hOpriv : owner.hints.private = s.hints.private := by rw [← hOwnEq]
  have hluF_H : ∀ k, internerLookup fork.hints.heads k = internerLookup s.hints.heads k := fun k => by
    rw [hFH]
    simp [internerLookup, hFbH, hFtH, htNilH, KernelModel.FiniteMap.lookup]
  have hluF_P : ∀ n, internerLookup fork.hints.previous n = internerLookup s.hints.previous n := fun n => by
    rw [hFP]
    simp [internerLookup, hFbP, hFtP, htNilP, KernelModel.FiniteMap.lookup]
  have hluB_H : ∀ k, fork.hints.heads.base.local.contents.lookup k = internerLookup s.hints.heads k := fun k => by
    rw [hFH, hFbH]
    simp [internerLookup, htNilH, KernelModel.FiniteMap.lookup]
  have hluB_P : ∀ n, fork.hints.previous.base.local.contents.lookup n = internerLookup s.hints.previous n := fun n => by
    rw [hFP, hFbP]
    simp [internerLookup, htNilP, KernelModel.FiniteMap.lookup]
  have hluO_H : ∀ k, internerLookup owner.hints.heads k = internerLookup s.hints.heads k := fun k => by
    rw [hOH]; simp [internerLookup, hObH, hOtH]
  have hluO_P : ∀ n, internerLookup owner.hints.previous n = internerLookup s.hints.previous n := fun n => by
    rw [hOP]; simp [internerLookup, hObP, hOtP]
  refine ⟨?_, ?_⟩
  · exact {
      headsFlat := by rw [hFH, hFbH]; exact hc.headsFlat
      headsUndo := by rw [hFH, hFbH]; exact hc.headsUndo
      prevFlat := by rw [hFP, hFbP]; exact hc.prevFlat
      prevUndo := by rw [hFP, hFbP]; exact hc.prevUndo
      maps := hc.maps.congr hlenF.symm (fun _ _ _ hf => fingerprint_packed_mono hw hwF hxF hf)
        (by rw [hFmin]) hluF_H hluF_P
      baseChains := fun _ => ⟨hFpriv, by rw [hFH]; exact hFprH, by rw [hFP]; exact hFprP,
        hc.maps.congr hblF.symm (fun _ _ _ hf => fingerprint_packed_mono hw hwF hxF hf)
          (by rw [hFmin]) hluB_H hluB_P⟩
    }
  · exact {
      headsFlat := by rw [hOH, hObH]; exact hc.headsFlat
      headsUndo := by rw [hOH, hObH]; exact hc.headsUndo
      prevFlat := by rw [hOP, hObP]; exact hc.prevFlat
      prevUndo := by rw [hOP, hObP]; exact hc.prevUndo
      maps := hc.maps.congr hlenO.symm (fun _ _ _ hf => fingerprint_packed_mono hw hwO hxO hf)
        (by rw [hOmin]) hluO_H hluO_P
      baseChains := fun hpos => by
        rw [hblO] at hpos ⊢
        obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
        refine ⟨hOpriv ▸ p1, by rw [hOH, hOprH]; exact p2, by rw [hOP, hOprP]; exact p3, ?_⟩
        rw [hOH, hObH, hOP, hObP, hOmin]
        exact hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hw hwO hxO hf) le_rfl
    }

theorem HintChainsOK.of_retire {s s' : scope_backend.Storage} {lease : scope_backend.HintsLease}
    (hc : HintChainsOK s) (hw : TermStoreWF s) (hw' : TermStoreWF s')
    (hx : TermArenasExtend s s') (hlen : termLen s' = termLen s)
    (hbl : s'.base_len = s.base_len)
    (hret : scope_backend.TermHints.retire s.hints lease = ok s'.hints) :
    HintChainsOK s' := by
  unfold scope_backend.TermHints.retire at hret
  obtain ⟨h1, hh, hret⟩ := bind_eq_ok hret
  obtain ⟨p1, hp, hret⟩ := bind_eq_ok hret
  have hEq := Result.ok_injective hret
  obtain ⟨hbH, htH, hprH⟩ := interner_retire_spec hh
  obtain ⟨hbP, htP, hprP⟩ := interner_retire_spec hp
  have hH : s'.hints.heads = h1 := congrArg scope_backend.TermHints.heads hEq.symm
  have hP : s'.hints.previous = p1 := congrArg scope_backend.TermHints.previous hEq.symm
  have hmin : s'.hints.min_id = s.hints.min_id := by rw [← hEq]
  have hpriv : s'.hints.private = s.hints.private := by rw [← hEq]
  exact {
    headsFlat := by rw [hH, hbH]; exact hc.headsFlat
    headsUndo := by rw [hH, hbH]; exact hc.headsUndo
    prevFlat := by rw [hP, hbP]; exact hc.prevFlat
    prevUndo := by rw [hP, hbP]; exact hc.prevUndo
    maps := hc.maps.congr hlen.symm (fun _ _ _ hf => fingerprint_packed_mono hw hw' hx hf)
      (by rw [hmin]) (fun k => by rw [hH]; simp [internerLookup, hbH, htH])
      (fun n => by rw [hP]; simp [internerLookup, hbP, htP])
    baseChains := fun hpos => by
      rw [hbl] at hpos ⊢
      obtain ⟨q1, q2, q3, hm⟩ := hc.baseChains hpos
      refine ⟨hpriv ▸ q1, by rw [hH, hprH]; exact q2, by rw [hP, hprP]; exact q3, ?_⟩
      rw [hH, hbH, hP, hbP, hmin]
      exact hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hw hw' hx hf) le_rfl
  }

/-! ### 6. Rewind helpers (`clear_all_if_above`, `pop`, `rewind_loop`) -/

theorem clear_all_if_above_spec {s : scope_backend.Storage} {cp : Usize} {th : scope_backend.TermHints}
    (hc : HintChainsOK s)
    (h : scope_backend.TermHints.clear_all_if_above s.hints cp = ok (true, th)) :
    th.heads.base.flat = none ∧ th.heads.base.undo = none ∧
    th.previous.base.flat = none ∧ th.previous.base.undo = none ∧
    th.private = false ∧ s.base_len.val = 0 ∧
    ∀ k, internerLookup th.heads k = none ∧ internerLookup th.previous k = none := by
  unfold scope_backend.TermHints.clear_all_if_above at h
  by_cases hp : s.hints.private = true
  · simp only [hp, ↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
  · have hpf : s.hints.private = false := Bool.eq_false_iff.mpr hp
    have hbl0 : s.base_len.val = 0 := by
      by_contra hne
      have hpos : s.base_len.val > 0 := Nat.pos_of_ne_zero hne
      have hpr := (hc.baseChains hpos).1
      rw [hpf] at hpr; cases hpr
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    cases b1 with
    | true => cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      cases b2 with
      | true => cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        by_cases hlt : UScalar.cast .Usize s.hints.min_id < cp
        · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
        · simp only [hlt, ↓reduceIte] at h
          by_cases hne : (s.hints.min_id != core.num.U32.MAX) = true
          · simp only [hne, ↓reduceIte] at h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨hf1, hu1, -, -, -, hlu1⟩ := interner_default_spec hi1
            obtain ⟨hf2, hu2, -, -, -, hlu2⟩ := interner_default_spec hi2
            exact ⟨hf1, hu1, hf2, hu2, rfl, hbl0, fun k => ⟨hlu1 k, hlu2 k⟩⟩
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hmax : s.hints.min_id.val = U32.max := by
              have hEq : s.hints.min_id = core.num.U32.MAX := by
                have hf : (s.hints.min_id != core.num.U32.MAX) = false := Bool.eq_false_iff.mpr hne
                simpa [bne] using hf
              rw [hEq]
              simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
            refine ⟨hc.headsFlat, hc.headsUndo, hc.prevFlat, hc.prevUndo, hpf, hbl0, fun k => ⟨?_, ?_⟩⟩
            · cases hk : internerLookup s.hints.heads k with
              | none => rfl
              | some n => have := hc.maps.headsMin k n hk; omega
            · cases hk : internerLookup s.hints.previous k with
              | none => rfl
              | some p => have := hc.maps.prevMin k p hk; omega

theorem termHints_pop_spec {s : scope_backend.Storage} {tag id : U32} {hash : U64}
    {th : scope_backend.TermHints}
    (hflatH : s.hints.heads.base.flat = none) (hundoH : s.hints.heads.base.undo = none)
    (hflatP : s.hints.previous.base.flat = none) (hundoP : s.hints.previous.base.undo = none)
    (hmaps : HintMapsOK (id.val + 1)
      (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
      s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous))
    (hfp : scope_backend.Storage.fingerprint_packed s id = ok hash)
    (htag : UScalar.cast .U32 hash = tag)
    (hpop : scope_backend.TermHints.pop s.hints tag id = ok (true, th)) :
    th.heads.base.flat = none ∧ th.heads.base.undo = none ∧
    th.previous.base.flat = none ∧ th.previous.base.undo = none ∧
    th.min_id = s.hints.min_id ∧ th.private = s.hints.private ∧
    th.heads.private = s.hints.heads.private ∧ th.previous.private = s.hints.previous.private ∧
    (s.hints.heads.private = true → th.heads.base = s.hints.heads.base) ∧
    (s.hints.previous.private = true → th.previous.base = s.hints.previous.base) ∧
    HintMapsOK id.val (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
      th.min_id (internerLookup th.heads) (internerLookup th.previous) := by
  have hDet : ∀ x w1 w2, scope_backend.Storage.fingerprint_packed s x = ok w1 →
      scope_backend.Storage.fingerprint_packed s x = ok w2 → w1 = w2 := fun _ _ _ h1 h2 =>
    Result.ok_injective (h1.symm.trans h2)
  have hpopMaps := hmaps.pop hDet hfp htag
  unfold scope_backend.TermHints.pop at hpop
  have hgetH : verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads tag =
      ok (internerLookup s.hints.heads tag) := interner_get_eq hflatH tag
  rw [hgetH, bind_ok] at hpop
  obtain ⟨b, hb, hpop⟩ := bind_eq_ok hpop
  have hbEq : b = decide (internerLookup s.hints.heads tag ≠ some id) := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      core.option.Option.Insts.CoreCmpPartialEqOption core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.PartialEqShared core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU32 at hb
    cases hlu : internerLookup s.hints.heads tag with
    | none =>
      rw [hlu] at hb
      obtain ⟨r, hr, hb⟩ := bind_eq_ok hb
      cases Result.ok_injective hr
      cases Result.ok_injective hb
      rfl
    | some v =>
      rw [hlu] at hb
      simp only [liftFun2, core.cmp.impls.PartialEqU32.eq] at hb
      obtain ⟨r, hr, hb⟩ := bind_eq_ok hb
      cases Result.ok_injective hr
      cases Result.ok_injective hb
      by_cases hv : v = id <;> simp [hv]
  subst hbEq
  by_cases hHit : internerLookup s.hints.heads tag = some id
  · have hneF : decide (internerLookup s.hints.heads tag ≠ some id) = false := by simp [hHit]
    simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hpop
    have hgetP : verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.previous id =
        ok (internerLookup s.hints.previous id) := interner_get_eq hflatP id
    rw [hgetP, bind_ok] at hpop
    cases hPrev : internerLookup s.hints.previous id with
    | none =>
      rw [hPrev] at hpop
      obtain ⟨⟨b1, h1⟩, hrem, hpop⟩ := bind_eq_ok hpop
      obtain ⟨hb1, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
      subst hb1
      obtain ⟨hf1, hu1, hpr1, hlu1, hbase1⟩ := interner_remove_exact_spec hflatH hundoH hrem
      simp only [hHit, ↓reduceIte, hPrev] at hpopMaps
      exact ⟨hf1, hu1, hflatP, hundoP, rfl, rfl, hpr1, rfl, hbase1, fun _ => rfl,
        hpopMaps.congr rfl (fun _ _ _ hf => hf) le_rfl hlu1 (fun _ => rfl)⟩
    | some older =>
      rw [hPrev] at hpop
      obtain ⟨h1, hins, hpop⟩ := bind_eq_ok hpop
      obtain ⟨⟨b1, p1⟩, hrem, hpop⟩ := bind_eq_ok hpop
      obtain ⟨hb1, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
      subst hb1
      obtain ⟨hfH, huH, hprH, hluH, hbaseH⟩ := interner_insert_spec hflatH hundoH hins
      obtain ⟨hfP, huP, hprP, hluP, hbaseP⟩ := interner_remove_exact_spec hflatP hundoP hrem
      simp only [hHit, ↓reduceIte, hPrev] at hpopMaps
      exact ⟨hfH, huH, hfP, huP, rfl, rfl, hprH, hprP, hbaseH, hbaseP,
        hpopMaps.congr rfl (fun _ _ _ hf => hf) le_rfl hluH hluP⟩
  · have hneT : decide (internerLookup s.hints.heads tag ≠ some id) = true := by simp [hHit]
    simp only [hneT, ↓reduceIte] at hpop
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
    simp only [hHit, ↓reduceIte] at hpopMaps
    exact ⟨hflatH, hundoH, hflatP, hundoP, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hpopMaps⟩

theorem rewind_loop_hints_spec (sc : scope_backend.StorageCheckpoint) (keep : Usize) :
    ∀ (s : scope_backend.Storage) (id : Usize) (s' : scope_backend.Storage),
      id.val ≤ termLen s → termLen s ≤ U32.max →
      s.hints.heads.base.flat = none → s.hints.heads.base.undo = none →
      s.hints.previous.base.flat = none → s.hints.previous.base.undo = none →
      HintMapsOK id.val (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
        s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous) →
      scope_backend.Storage.rewind_loop s sc keep id = ok (Sum.inr s') →
      s'.hints.heads.base.flat = none ∧ s'.hints.heads.base.undo = none ∧
      s'.hints.previous.base.flat = none ∧ s'.hints.previous.base.undo = none ∧
      s'.hints.min_id = s.hints.min_id ∧ s'.hints.private = s.hints.private ∧
      s'.hints.heads.private = s.hints.heads.private ∧ s'.hints.previous.private = s.hints.previous.private ∧
      (s.hints.heads.private = true → s'.hints.heads.base = s.hints.heads.base) ∧
      (s.hints.previous.private = true → s'.hints.previous.base = s.hints.previous.base) ∧
      HintMapsOK (min id.val sc.packed.val)
        (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
        s'.hints.min_id (internerLookup s'.hints.heads) (internerLookup s'.hints.previous) := by
  partial_induct scope_backend.Storage.rewind_loop
  intro loop ih s id s' hidLe hbound hfh huh hfp hup hmaps h
  by_cases hgt : id > sc.packed
  · simp only [hgt, ↓reduceIte, lift, bind_ok] at h
    have hgtv : sc.packed.val < id.val := hgt
    have h1v : (1#usize).val = 1 := rfl
    have hid1v : (id.wrapping_sub 1#usize).val = id.val - 1 := by
      have := Leap.Refinement.Models.uscalar_wrapping_sub_val id 1#usize (by omega)
      simpa [h1v] using this
    have hmax32 : U32.max = 4294967295 := by scalar_tac
    have hcastv : (UScalar.cast .U32 (id.wrapping_sub 1#usize)).val = id.val - 1 := by
      have hlt32 : (id.wrapping_sub 1#usize).val < 2 ^ 32 := by omega
      have hval : (UScalar.cast .U32 (id.wrapping_sub 1#usize)).val =
          (id.wrapping_sub 1#usize).val % 2 ^ 32 := by scalar_tac
      rw [hval, Nat.mod_eq_of_lt hlt32, hid1v]
    obtain ⟨hash, hhash, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, th⟩, hpop, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      cases Result.ok_injective h
    | true =>
      have hmapsSucc : HintMapsOK ((UScalar.cast .U32 (id.wrapping_sub 1#usize)).val + 1)
          (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
          s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous) := by
        rw [hcastv, Nat.sub_add_cancel (by omega)]
        exact hmaps
      obtain ⟨hfH1, huH1, hfP1, huP1, hmin1, hpr1, hprH1, hprP1, hbaseH1, hbaseP1, hmaps1⟩ :=
        termHints_pop_spec hfh huh hfp hup hmapsSucc hhash rfl hpop
      have hmaps1' : HintMapsOK (id.wrapping_sub 1#usize).val
          (fun h w => scope_backend.Storage.fingerprint_packed { s with hints := th } h = ok w)
          th.min_id (internerLookup th.heads) (internerLookup th.previous) := by
        rw [hid1v, ← hcastv]
        exact hmaps1.mono le_rfl (fun x w _ hf => (fingerprint_packed_with_hints_iff s th x w).mpr hf) le_rfl
      obtain ⟨hfH2, huH2, hfP2, huP2, hmin2, hpr2, hprH2, hprP2, hbaseH2, hbaseP2, hmaps2⟩ :=
        ih { s with hints := th } (id.wrapping_sub 1#usize) s'
          (by change (id.wrapping_sub 1#usize).val ≤ termLen s; omega)
          hbound hfH1 huH1 hfP1 huP1 hmaps1' h
      have hminEq : min (id.wrapping_sub 1#usize).val sc.packed.val = min id.val sc.packed.val := by omega
      refine ⟨hfH2, huH2, hfP2, huP2, hmin2.trans hmin1, hpr2.trans hpr1, hprH2.trans hprH1,
        hprP2.trans hprP1, fun hp => (hbaseH2 (hprH1 ▸ hp)).trans (hbaseH1 hp),
        fun hp => (hbaseP2 (hprP1 ▸ hp)).trans (hbaseP1 hp), ?_⟩
      rw [← hminEq]
      exact hmaps2.mono le_rfl (fun x w _ hf => (fingerprint_packed_with_hints_iff s th x w).mp hf) le_rfl
  · simp only [hgt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hle : id.val ≤ sc.packed.val := by
      have : ¬ sc.packed.val < id.val := hgt
      omega
    have hminEq : min id.val sc.packed.val = id.val := Nat.min_eq_left hle
    exact ⟨hfh, huh, hfp, hup, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hminEq.symm ▸ hmaps⟩

/-! ### 5. Preservation of `hints`/`base_len` across push helpers and `Storage::node` -/

/-- A write leaves `hints` and `base_len` untouched. -/
def KeepsHints (s s' : scope_backend.Storage) : Prop :=
  s'.hints = s.hints ∧ s'.base_len = s.base_len

theorem KeepsHints.refl (s : scope_backend.Storage) : KeepsHints s s := ⟨rfl, rfl⟩

theorem KeepsHints.trans {a b c : scope_backend.Storage} (h1 : KeepsHints a b) (h2 : KeepsHints b c) :
    KeepsHints a c := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem record_free_bound_hints {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = ok s') : KeepsHints s s' := by
  unfold scope_backend.Storage.record_free_bound at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact KeepsHints.refl _)
    | (unfold scope_backend.Storage.record_free_bound_grow at h
       unwind h
       all_goals (cases Result.ok_injective h; exact KeepsHints.refl _))

theorem free_variable_hints {s s' : scope_backend.Storage} {var : U32} {o : Option U32}
    (h : scope_backend.Storage.free_variable s var = ok (o, s')) : KeepsHints s s' := by
  unfold scope_backend.Storage.free_variable at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact KeepsHints.refl _)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       have hk := record_free_bound_hints ‹_›
       exact ⟨hk.1, hk.2⟩)

/-- A returning path of a write keeps the hints: it left the store alone, changed only its arenas, or
then recorded a free bound. -/
macro "hints_close" : tactic => `(tactic| first
  | exact KeepsHints.refl _
  | (have hk := record_free_bound_hints ‹_›; exact ⟨hk.1, hk.2⟩))

theorem binWide_hints {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {combined : U64} {p : Option (Option U32) × scope_backend.Storage}
    (h : binWide sc kind binder a b pa pb combined = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold binWide at h
  unwind h <;> cases Result.ok_injective h
  all_goals hints_close

theorem binMask_hints {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {p : Option (Option U32) × scope_backend.Storage}
    (h : binMask sc kind binder a b pa pb = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold binMask at h
  unwind h
  all_goals first
    | exact binWide_hints h
    | cases Result.ok_injective h

theorem binPlan_hints {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {i4 : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : binPlan sc kind binder a b pa pb i4 = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold binPlan at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | exact KeepsHints.refl _ | exact binMask_hints ‹_›

theorem binCommit_hints {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {t : scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {r : Option (Option U32) × scope_backend.Storage}
    (h : binCommit sc kind binder a b t = ok r) : KeepsHints sc r.2 := by
  unfold binCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals hints_close

theorem push_binary_inline_hints {sc s' : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b : U32} {o : Option (Option U32)}
    (h : scope_backend.Storage.push_binary_inline sc kind binder a b = ok (o, s')) : KeepsHints sc s' := by
  rw [push_binary_inline_split] at h
  peel h as ⟨pa, hpa⟩
  peel h as ⟨pb, hpb⟩
  simp only [bind_ok, wide_bit_eq] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with t | p
  · exact binCommit_hints h
  · cases Result.ok_injective h
    exact binPlan_hints hst

theorem tryBound_hints {sc : scope_backend.Storage} {i : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryBound sc i = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryBound at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact KeepsHints.refl _

theorem tryConst_hints {sc : scope_backend.Storage} {leaf : Bool} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryConst sc leaf n us = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryConst at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact KeepsHints.refl _

theorem tryLetPlan_hints {sc : scope_backend.Storage} {pt pv pb : scope_backend.PackedNode} {i6 : U32}
    {p : Option (Option U32) × scope_backend.Storage} (h : tryLetPlan sc pt pv pb i6 = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryLetPlan at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact KeepsHints.refl _

theorem tryLetCommit_hints {sc : scope_backend.Storage} {t v b : U32}
    {q : scope_backend.PackedNode × scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {p : Option (Option U32) × scope_backend.Storage} (h : tryLetCommit sc t v b q = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryLetCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals hints_close

theorem tryLet_hints {sc : scope_backend.Storage} {t v b : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryLet sc t v b = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryLet at h
  unwind h
  all_goals first
    | exact tryLetCommit_hints h
    | (cases Result.ok_injective h; exact tryLetPlan_hints ‹_›)

theorem tryProj_hints {sc : scope_backend.Storage} {n i s : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryProj sc n i s = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryProj at h
  unwind h <;> cases Result.ok_injective h
  all_goals hints_close

theorem tryNat_hints {sc : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint}
    {p : Option (Option U32) × scope_backend.Storage} (h : tryNat sc v = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryNat at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact KeepsHints.refl _

theorem tryStr_hints {sc : scope_backend.Storage} {v : alloc.sync.Arc String}
    {p : Option (Option U32) × scope_backend.Storage} (h : tryStr sc v = ok (.inr p)) : KeepsHints sc p.2 := by
  unfold tryStr at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact KeepsHints.refl _

theorem tryCommit_hints {sc : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {r : Option (Option U32) × scope_backend.Storage}
    (h : tryCommit sc pn = ok r) : KeepsHints sc r.2 := by
  unfold tryCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals exact KeepsHints.refl _

theorem try_push_inline_hints {sc s' : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {o : Option (Option U32)}
    (h : scope_backend.Storage.try_push_inline sc node leaf = ok (o, s')) : KeepsHints sc s' := by
  rw [try_push_inline_split] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with pn | p
  · exact tryCommit_hints h
  · cases Result.ok_injective h
    cases node with
    | Bound i => exact tryBound_hints hst
    | Free _ =>
      cases Result.ok_injective hst
      exact KeepsHints.refl _
    | «Sort» l =>
      unfold trySort at hst
      unwind hst
      cases Result.ok_injective hst
    | Const n us => exact tryConst_hints hst
    | App x y | Lam x y | Pi x y =>
      obtain ⟨⟨o0, s1⟩, hb, hst⟩ := bind_eq_ok hst
      cases Sum.inr.inj (Result.ok_injective hst)
      exact push_binary_inline_hints hb
    | Let t v b => exact tryLet_hints hst
    | Proj n i s => exact tryProj_hints hst
    | Nat v => exact tryNat_hints hst
    | Str v => exact tryStr_hints hst

theorem packPush_hints {sc s' : scope_backend.Storage} {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)} {rng : U16} {u : U32} {pw : Option U64} {i1 : U16}
    {o : Option U32} (h : packPush sc mt index kind a b pe pl pn ps rng (.inl (u, pw, i1)) = ok (o, s')) :
    KeepsHints sc s' := by
  unfold packPush at h
  dsimp only at h
  obtain ⟨a1, -, h⟩ := bind_eq_ok h
  obtain ⟨a2, -, h⟩ := bind_eq_ok h
  obtain ⟨a3, -, h⟩ := bind_eq_ok h
  obtain ⟨a4, -, h⟩ := bind_eq_ok h
  obtain ⟨a5, -, h⟩ := bind_eq_ok h
  obtain ⟨flags, -, h⟩ := bind_eq_ok h
  obtain ⟨a6, -, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨self1, hrec, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hk := record_free_bound_hints hrec
    exact ⟨hk.1, hk.2⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl⟩

theorem pack_and_push_hints {sc s' : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {o : Option U32}
    (h : scope_backend.Storage.pack_and_push sc node mt = ok (o, s')) : KeepsHints sc s' := by
  rw [pack_and_push_split] at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨o0, -, h⟩ := bind_eq_ok h
  rcases o0 with _ | val
  · cases (Prod.mk.inj (Result.ok_injective h)).2
    exact KeepsHints.refl _
  dsimp only at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with ⟨index, kind, a, b, pe, pl, pn, ps⟩ | p
  · dsimp only at h
    obtain ⟨rngv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rcases s1 with ⟨u, pw, i1⟩ | p
    · exact packPush_hints h
    · cases packRange_inr hs1
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact KeepsHints.refl _
  · cases packPlan_inr hst
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact KeepsHints.refl _

theorem push_node_slow_hints {sc s' : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {o : Option U32}
    (h : scope_backend.Storage.push_node_slow sc node leaf = ok (o, s')) : KeepsHints sc s' := by
  unfold scope_backend.Storage.push_node_slow at h
  obtain ⟨om, -, h⟩ := bind_eq_ok h
  cases om with
  | none => cases Result.ok_injective h; exact KeepsHints.refl _
  | some mt => exact pack_and_push_hints h

theorem storage_node_hints {sc s' : scope_backend.Storage} {node : expr_ast.Node}
    {leaf uh : Bool} {i : U32} (hwf : TermStoreWF sc) (hh : HintChainsOK sc)
    (h : scope_backend.Storage.node sc node leaf uh = ok (some i, s')) :
    HintChainsOK s' := by
  unfold scope_backend.Storage.node at h
  split at h
  · obtain ⟨hwf', hx, -, hnew⟩ := free_variable_spec hwf h
    have hk := free_variable_hints h
    have hlen : termLen sc ≤ termLen s' :=
      arenaLen_le_of_extends_wf hwf.packed hwf'.packed hx.packed
    exact hh.of_arenas_extend hwf hwf' hx hlen hk.1 hk.2
  · obtain ⟨len, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, hhash, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        rcases ite_ok hsm with ⟨-, hsm⟩ | ⟨-, hsm⟩
        · obtain ⟨ib, -, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, -, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some id => cases Sum.inr.inj (Result.ok_injective hsm); exact hh
        · cases Result.ok_injective hsm
      | inl _ =>
        dsimp only at h
        obtain ⟨⟨o, self1⟩, hti, h⟩ := bind_eq_ok h
        have hp := try_push_inline_spec hwf hti
        have hkh1 := try_push_inline_hints hti
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        have htail : ∀ {self2 : scope_backend.Storage} {val : U32},
            TermStoreWF self2 → TermArenasExtend sc self2 → Found self2 node val →
            termLen self2 = termLen sc + 1 → val.val = termLen sc → KeepsHints sc self2 →
            (if uh = true then
              do
              let i1 ← lift (UScalar.cast .U32 hash)
              let th ← scope_backend.TermHints.insert self2.hints i1 val
              ok (some val, { self2 with hints := th })
            else ok (some val, self2)) = ok (some i, s') → HintChainsOK s' := by
          intro self2 val hwf2 hx2 hf2 hlen2 hval2 hkh2 ht
          split at ht
          · rename_i huh
            subst huh
            simp only [↓reduceIte] at hhash
            simp only [lift, bind_ok] at ht
            obtain ⟨th, hins, ht⟩ := bind_eq_ok ht
            obtain ⟨hi, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
            cases Option.some.inj hi
            obtain ⟨old, hcell, hsame⟩ := hf2
            have hfpNew := fingerprint_packed_eq_node hwf2 hcell hsame hhash
            exact hh.of_insert hwf hwf2 hx2 (by omega) (by omega) hkh2.1 hkh2.2 hfpNew rfl hins rfl
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
            exact hh.of_arenas_extend hwf hwf2 hx2 (by omega) hkh2.1 hkh2.2
        cases o with
        | none =>
          cases (hp : self1 = sc)
          obtain ⟨⟨o1, self2⟩, hslow, hs1⟩ := bind_eq_ok hs1
          cases o1 with
          | none =>
            cases Result.ok_injective hs1
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | some val =>
            cases Result.ok_injective hs1
            have hkh2 := push_node_slow_hints hslow
            unfold scope_backend.Storage.push_node_slow at hslow
            obtain ⟨om, -, hslow⟩ := bind_eq_ok hslow
            cases om with
            | none => cases (Prod.mk.inj (Result.ok_injective hslow)).1
            | some mt =>
              obtain ⟨hwf2, hx2, hf2, hlen2, hval2, -⟩ := pack_and_push_spec hwf hslow
              exact htail hwf2 hx2 hf2 hlen2 hval2 hkh2 h
        | some res =>
          cases res with
          | none =>
            cases Result.ok_injective hs1
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | some val =>
            cases Result.ok_injective hs1
            obtain ⟨hwf2, hx2, hf2, hlen2, hval2, -⟩ := hp
            exact htail hwf2 hx2 hf2 hlen2 hval2 hkh1 h
    · cases (Prod.mk.inj (Result.ok_injective h)).1

end Layered.Terms
