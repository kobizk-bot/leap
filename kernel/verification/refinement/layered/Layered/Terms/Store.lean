import Layered.Terms.Cache
import Layered.Terms.Meta
import Layered.Terms.Hints

/-!
# The Term Store Invariant (`scope_backend::Storage`)

`StoreOK` extends `TermStoreOK` with the store's caches: `free_names` registers exactly the cells
holding a free variable (so each variable has one cell), and every `abstract_cache` entry is a
correct abstraction. `Storage::node` keeps it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- Abstracting free variable `v` to de Bruijn index `d` (`verified_scope_engine::close_atom`);
existing bound indices are kept. -/
def _root_.Leap.Refinement.Terms.RawTerm.close (v : U32) (d : Nat) : RawTerm → RawTerm
  | .free w => if w = v then .bound d else .free w
  | .app f a => .app (f.close v d) (a.close v d)
  | .lam t b => .lam (t.close v d) (b.close v (d + 1))
  | .pi t b => .pi (t.close v d) (b.close v (d + 1))
  | .letE t x b => .letE (t.close v d) (x.close v d) (b.close v (d + 1))
  | .proj n i s => .proj n i (s.close v d)
  | t => t

theorem cache_get_eq {c : verified_cache.Cache} {a b d : U32} {o : Option U32}
    (h : verified_cache.Cache.get c (a, b, d) = ok o) :
    ∀ k, verified_cache.pack a b d = ok k → o = c.data.contents.lookup k := by
  intro k hk
  unfold verified_cache.Cache.get at h
  obtain ⟨k', hk', h⟩ := bind_eq_ok h
  rw [hk] at hk'
  cases Result.ok_injective hk'
  obtain ⟨o', ho', h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.get at ho'
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u128⟩] at ho'
  simp only [bind_ok] at ho'
  have := Result.ok_injective ho'
  cases o' with
  | none =>
    cases Result.ok_injective h
    simp only [KernelModel.FiniteMap.lookup, id] at this ⊢
    rw [← this]
  | some v' =>
    cases Result.ok_injective h
    simp only [KernelModel.FiniteMap.lookup, id] at this ⊢
    rw [← this]

/-- `free_names` registers exactly the free-variable cells. -/
structure FreeNamesOK (s : scope_backend.Storage) : Prop where
  sound : ∀ v idx, CacheHas s.free_names v 0#u32 0#u32 idx → termCell s idx.val = some (.Free v)
  complete : ∀ (e v : U32), termCell s e.val = some (.Free v) → CacheHas s.free_names v 0#u32 0#u32 e

theorem FreeNamesOK.unique {s : scope_backend.Storage} (h : FreeNamesOK s) {e1 e2 v : U32}
    (h1 : termCell s e1.val = some (.Free v)) (h2 : termCell s e2.val = some (.Free v)) :
    e1 = e2 := by
  obtain ⟨k1, hk1, hl1⟩ := h.complete e1 v h1
  obtain ⟨k2, hk2, hl2⟩ := h.complete e2 v h2
  rw [hk1] at hk2
  cases Result.ok_injective hk2
  rw [hl1] at hl2
  exact Option.some.inj hl2

/-- Every `abstract_cache` entry `(e, target, d) ↦ r` abstracts the variable of cell `target`. -/
def AbstractOK (s : scope_backend.Storage) : Prop :=
  ∀ e t d r, CacheHas s.abstract_cache e t d r → ∃ v raw,
    termCell s t.val = some (.Free v) ∧ RawTermDenotes (termCell s) e raw ∧
    RawTermDenotes (termCell s) r (raw.close v d.val)

/-- Every `subst_cache` entry `(e, v, d) ↦ r` substitutes `v` for the loose variable `d` of `e`. -/
def SubstOK (s : scope_backend.Storage) : Prop :=
  ∀ e v d r, CacheHas s.subst_cache e v d r → ∃ te tv, RawTermDenotes (termCell s) e te ∧
    RawTermDenotes (termCell s) v tv ∧ RawTermDenotes (termCell s) r (te.substOne tv d.val)

/-- Every `block_cache` entry `(e, 0, d) ↦ r` substitutes the current arguments from depth `d`. -/
def BlockOK (s : scope_backend.Storage) : Prop :=
  ∀ e d r, CacheHas s.block_cache e 0#u32 d r → ∃ t args, RawTermDenotes (termCell s) e t ∧
    List.Forall₂ (RawTermDenotes (termCell s)) s.values.val args ∧
    RawTermDenotes (termCell s) r (t.substBlock args d.val)

/-- The substitution arguments are terms of the store. -/
def ValuesOK (s : scope_backend.Storage) : Prop :=
  ∀ h ∈ s.values.val, ∃ r, RawTermDenotes (termCell s) h r

/-- The term store invariant over the level arena `L`. -/
structure StoreOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) : Prop where
  terms : TermStoreOK L s
  freeNames : FreeNamesOK s
  abstracts : AbstractOK s
  substs : SubstOK s
  blocks : BlockOK s
  values : ValuesOK s
  hints : HintChainsOK s

theorem SubstOK.mono {s s' : scope_backend.Storage} (h : SubstOK s) (hx : TermArenasExtend s s')
    (hc : s'.subst_cache = s.subst_cache) : SubstOK s' := fun e v d r hh => by
  rw [hc] at hh
  obtain ⟨te, tv, h1, h2, h3⟩ := h e v d r hh
  exact ⟨te, tv, h1.mono hx.cells, h2.mono hx.cells, h3.mono hx.cells⟩

theorem BlockOK.mono {s s' : scope_backend.Storage} (h : BlockOK s) (hx : TermArenasExtend s s')
    (hc : s'.block_cache = s.block_cache) (hv : s'.values = s.values) : BlockOK s' := fun e d r hh => by
  rw [hc] at hh
  obtain ⟨t, args, h1, h2, h3⟩ := h e d r hh
  exact ⟨t, args, h1.mono hx.cells, by rw [hv]; exact h2.imp (fun _ _ hr => hr.mono hx.cells), h3.mono hx.cells⟩

theorem ValuesOK.mono {s s' : scope_backend.Storage} (h : ValuesOK s) (hx : TermArenasExtend s s')
    (hv : s'.values = s.values) : ValuesOK s' := fun x hx' => by
  rw [hv] at hx'
  obtain ⟨r, hr⟩ := h x hx'
  exact ⟨r, hr.mono hx.cells⟩

theorem AbstractOK.mono {s s' : scope_backend.Storage} (h : AbstractOK s)
    (hx : TermArenasExtend s s') (hc : s'.abstract_cache = s.abstract_cache) :
    AbstractOK s' := fun e t d r hh => by
  rw [hc] at hh
  obtain ⟨v, raw, h1, h2, h3⟩ := h e t d r hh
  exact ⟨v, raw, hx.cells _ _ h1, h2.mono hx.cells, h3.mono hx.cells⟩

private theorem cache_insert_contents {c c' : verified_cache.Cache} {a b d v : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') :
    ∃ k, verified_cache.pack a b d = ok k ∧ c'.data.contents = c.data.contents.put k v := by
  unfold verified_cache.Cache.insert at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, m'⟩, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨k, hk, ?_⟩
  unfold std.collections.hash.map.HashMap.insert at hins
  rw [KernelModel.search_identity _ Leap.Refinement.Models.eqSpec_u128] at hins
  simp only [bind_ok] at hins
  obtain ⟨m2, hm2, hins⟩ := bind_eq_ok hins
  cases Result.ok_injective hins
  unfold KernelModel.withContents at hm2
  split at hm2
  · split at hm2
    · cases Result.ok_injective hm2; rfl
    · simp at hm2
  · rename_i p hp
    have hpk : p.1 = k := by
      have := List.find?_some hp
      simpa using this
    split at hm2
    · cases Result.ok_injective hm2; simp only [hpk]
    · simp at hm2

theorem cache_insert_self {c c' : verified_cache.Cache} {a b d v : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') : CacheHas c' a b d v := by
  obtain ⟨k, hk, hc⟩ := cache_insert_contents h
  exact ⟨k, hk, by rw [hc, KernelModel.FiniteMap.lookup_put_same]⟩

theorem cache_insert_other {c c' : verified_cache.Cache} {a b d v a' b' d' v' : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') (hne : ¬ (a' = a ∧ b' = b ∧ d' = d))
    (hh : CacheHas c a' b' d' v') : CacheHas c' a' b' d' v' := by
  obtain ⟨k, hk, hc⟩ := cache_insert_contents h
  obtain ⟨k', hk', hl⟩ := hh
  refine ⟨k', hk', ?_⟩
  have hkk : k' ≠ k := fun hkk => by
    subst hkk
    exact hne (cache_pack_inj hk' hk)
  rw [hc, KernelModel.FiniteMap.lookup_put_other _ _ _ _ hkk]
  exact hl

private theorem cell_of_denotes {f : Nat → Option expr_ast.Node} {e : U32} {raw : RawTerm}
    (h : RawTermDenotes f e raw) : ∃ n, f e.val = some n := by
  cases h <;> exact ⟨_, by assumption⟩

private theorem packed_of_free_cell {s : scope_backend.Storage} {e : Nat} {var : U32}
    (h : termCell s e = some (.Free var)) :
    ∃ p, arenaCell s.packed e = some p ∧ p.kind = .Free ∧ p.a = var := by
  rw [termCell_eq] at h
  cases hp : arenaCell s.packed e with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp, Option.bind_some] at h
    refine ⟨p, rfl, ?_⟩
    unfold packedTerm at h
    cases hk : p.kind <;> simp only [hk] at h
    case Free => cases h; exact ⟨rfl, rfl⟩
    all_goals simp [Option.bind_eq_some_iff] at h

private theorem packedKind_eq_self {k : scope_backend.PackedKind} {b : Bool}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k = ok b) : b = true := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  simpa using (Result.ok_injective h).symm

/-- On a `free_names` miss, `free_variable` records the new cell under its variable and leaves the
caches and the substitution arguments alone. -/
private theorem free_variable_miss {s s' : scope_backend.Storage} {var i : U32}
    (h : (do
      let o1 ← lift (U32.checked_add var 1#u32)
      match o1 with
      | some val =>
        let i ← verified_arena.Arena.len s.packed
        let o2 ← scope_backend.next_index i
        match o2 with
        | some val1 =>
          let flags ← scope_backend.PackedNode.pack_flags false val
          let a ←
            verified_arena.Arena.push s.packed
              ({ a := var, b := 0#u32, u := 0#u32, kind := scope_backend.PackedKind.Free, flags,
                 rng := 0#u16 } : scope_backend.PackedNode)
          let i1 ← lift (core.convert.num.FromU32U8.from scope_backend.FREE_SAT)
          if val >= i1
          then
            let self1 ← scope_backend.Storage.record_free_bound { s with packed := a } val1 val
            let c ← verified_cache.Cache.insert self1.free_names (var, 0#u32, 0#u32) val1
            ok (o2, { self1 with free_names := c })
          else
            let c ← verified_cache.Cache.insert s.free_names (var, 0#u32, 0#u32) val1
            ok (o2, { s with packed := a, free_names := c })
        | none => ok (none, s)
      | none => ok (none, s)) = ok (some i, s')) :
    verified_cache.Cache.insert s.free_names (var, 0#u32, 0#u32) i = ok s'.free_names ∧
      s'.subst_cache = s.subst_cache ∧ s'.abstract_cache = s.abstract_cache ∧
      s'.block_cache = s.block_cache ∧ s'.values = s.values := by
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨len, -, h⟩ := bind_eq_ok h
    obtain ⟨o2, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨flags, -, h⟩ := bind_eq_ok h
      obtain ⟨a, -, h⟩ := bind_eq_ok h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨self1, hrec, h⟩ := bind_eq_ok h
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        obtain ⟨hi, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases Option.some.inj hi
        obtain ⟨k1, k2, k3, k4, k5⟩ := record_free_bound_caches hrec
        exact ⟨k1 ▸ hc, k2, k3, k4, k5⟩
      · obtain ⟨c, hc, h⟩ := bind_eq_ok h
        obtain ⟨hi, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases Option.some.inj hi
        exact ⟨hc, rfl, rfl, rfl, rfl⟩
    · cases (Prod.mk.inj (Result.ok_injective h)).1
  · cases (Prod.mk.inj (Result.ok_injective h)).1

theorem free_variable_store_ok {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {var i : U32} (hok : StoreOK L s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    StoreOK L s' ∧ TermArenasExtend s s' := by
  have hkh := free_variable_hints h
  obtain ⟨hterms, hx⟩ := free_variable_ok hok.terms h
  obtain ⟨-, -, ⟨old, hold, hsame⟩, hnew⟩ := free_variable_spec hok.terms.store h
  have hcellNew : termCell s' i.val = some (.Free var) := by
    cases old <;> simp only [NodeSame] at hsame
    subst hsame; exact hold
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    have hp : p.2 = s := by
      cases o with
      | none => cases Result.ok_injective hsm
      | some idx =>
        simp only [lift, bind_ok] at hsm
        obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
        obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
        cases o1 with
        | none => cases Result.ok_injective hs1; cases Result.ok_injective hsm
        | some pk =>
          obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          rcases ite_ok hs2 with ⟨-, hs2⟩ | ⟨-, hs2⟩
          · rcases ite_ok hs2 with ⟨-, hs2⟩ | ⟨-, hs2⟩
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm; rfl
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm
          · cases Result.ok_injective hs2; cases Result.ok_injective hs1
            cases Result.ok_injective hsm
    have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
    rw [hs', hp]
    exact ⟨hok, TermArenasExtend.refl _⟩
  | inl _ =>
    -- On a miss no cell holds `Free var`.
    have hnone : ∀ e : U32, termCell s e.val ≠ some (.Free var) := by
      intro e he
      obtain ⟨k, hk, hl⟩ := hok.freeNames.complete e var he
      have hoe := cache_get_eq ho k hk
      rw [hl] at hoe
      subst hoe
      obtain ⟨p, hp, hpk, hpa⟩ := packed_of_free_cell he
      simp only [lift, bind_ok] at hsm
      obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
      have ho1' : o1 = arenaCell s.packed (UScalar.cast .Usize e).val :=
        Result.ok_injective (ho1.symm.trans (hok.terms.store.packed.try_packed_uncached_eq _))
      rw [cast_usize_val, hp] at ho1'
      subst ho1'
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      rw [hpk] at hb
      cases packedKind_eq_self hb
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      simp only [↓reduceIte, hpa] at hs2
      cases Result.ok_injective hs2
      cases Result.ok_injective hs1
      cases Result.ok_injective hsm
    obtain ⟨hc, hsub, habs, hblk, hval⟩ := free_variable_miss h
    have hlenLe : termLen s ≤ termLen s' :=
      arenaLen_le_of_extends_wf hok.terms.store.packed hterms.store.packed hx.packed
    refine ⟨⟨hterms, ⟨?_, ?_⟩, hok.abstracts.mono hx habs, hok.substs.mono hx hsub,
      hok.blocks.mono hx hblk hval, hok.values.mono hx hval,
      hok.hints.of_arenas_extend hok.terms.store hterms.store hx hlenLe hkh.1 hkh.2⟩, hx⟩
    · intro v idx hh
      rcases cache_insert_has hc hh with ⟨rfl, _, _, rfl⟩ | hold
      · exact hcellNew
      · exact hx.cells _ _ (hok.freeNames.sound v idx hold)
    · intro e v he
      by_cases hlt : e.val < termLen s
      · obtain ⟨raw, hr⟩ := hok.terms.decodes e hlt
        obtain ⟨n, hn⟩ := cell_of_denotes hr
        rw [hx.cells _ _ hn] at he
        cases he
        apply cache_insert_other hc _ (hok.freeNames.complete e v hn)
        rintro ⟨rfl, _, _⟩
        exact hnone e hn
      · have hei : e = i := UScalar.eq_of_val_eq
          (hnew e.val (by omega) (termCell_some_lt hterms.store.packed he))
        subst hei
        rw [hcellNew] at he
        cases he
        exact cache_insert_self hc

theorem storage_node_store_ok {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {leaf uh : Bool} {i : U32} (hok : StoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    StoreOK L s' ∧ TermArenasExtend s s' := by
  by_cases hfree : ∃ v, node = .Free v
  · obtain ⟨v, rfl⟩ := hfree
    unfold scope_backend.Storage.node at h
    exact free_variable_store_ok hok h
  have hnf : ∀ v, node ≠ .Free v := fun v hv => hfree ⟨v, hv⟩
  obtain ⟨hterms, hx⟩ := storage_node_ok hok.terms hleaf hin h
  have hk := storage_node_keeps hok.terms.store hnf h
  obtain ⟨-, -, ⟨old, hold, hsame⟩, hnew⟩ := storage_node_spec hok.terms.store h
  refine ⟨⟨hterms, ⟨fun v idx hh => ?_, fun e v he => ?_⟩, hok.abstracts.mono hx hk.2.2.1,
    hok.substs.mono hx hk.2.1, hok.blocks.mono hx hk.2.2.2.1 hk.2.2.2.2,
    hok.values.mono hx hk.2.2.2.2, storage_node_hints hok.terms.store hok.hints h⟩, hx⟩
  · rw [hk.1] at hh
    exact hx.cells _ _ (hok.freeNames.sound v idx hh)
  · rw [hk.1]
    by_cases hlt : e.val < termLen s
    · obtain ⟨raw, hr⟩ := hok.terms.decodes e hlt
      obtain ⟨n, hn⟩ := cell_of_denotes hr
      rw [hx.cells _ _ hn] at he
      cases he
      exact hok.freeNames.complete e v hn
    · have hei : e = i := UScalar.eq_of_val_eq
        (hnew e.val (by omega) (termCell_some_lt hterms.store.packed he))
      subst hei
      rw [hold] at he
      cases he
      exfalso
      cases node with
      | Free w => exact hnf w rfl
      | _ => simp [NodeSame] at hsame


end Layered.Terms
