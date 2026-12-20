import Layered.Terms.Close
import Layered.Check.Unwind
import Layered.Nbe.TableHas

/-!
# The Term Store as a Scope Store (`scope_backend::Storage: scope_store::Store`)

`storeContract L args` instantiates `ScopeStoreContract` for the term store: handles denote the raw
terms they decode to, the invariant is `StoreOK L` together with the substitution arguments decoding
to `args`, and a store extends another when its node arena does and its arguments are the same. The
generic soundness of `verified_scope_engine::{shift, block, subst}` then applies to `Storage`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

theorem RawTerm.maxBound_eq_looseBound (t : RawTerm) : t.maxBound = t.looseBound := by
  induction t <;> simp_all [RawTerm.maxBound, RawTerm.looseBound]

theorem forall2_denotes_functional {nodes : Nat → Option expr_ast.Node} :
    ∀ {hs : List U32} {a b : List RawTerm}, List.Forall₂ (RawTermDenotes nodes) hs a →
      List.Forall₂ (RawTermDenotes nodes) hs b → a = b
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [h1.functional h2, forall2_denotes_functional t1 t2]

theorem cache_clear_empty {c c' : verified_cache.Cache} (h : verified_cache.Cache.clear c = ok c')
    {a b d v : U32} : ¬ CacheHas c' a b d v := by
  unfold verified_cache.Cache.clear std.collections.hash.map.HashMap.clear at h
  simp only [bind_ok] at h
  cases Result.ok_injective h
  rintro ⟨k, _, hl⟩
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-! ### Store operations keep the substitution arguments -/

/-- `Store::intern` of a rigid key returns the store unchanged. -/
theorem intern_rigid_same {s s' : scope_backend.Storage} {k : U32} {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s (.Rigid k) = ok (o, s')) : s' = s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  simp only [lift, bind_ok] at h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  cases o1 with
  | none => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | some p =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h <;> exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- `Store::intern` keeps the substitution arguments. -/
theorem intern_values {s s' : scope_backend.Storage} {sh : scope_store.Shape} {o : Option U32}
    (hok : StoreOK L s) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (o, s')) : s'.values = s.values := by
  cases sh with
  | Rigid k => rw [intern_rigid_same h]
  | Bound i =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    exact (intern_bound_ok hok.terms h).1.2.2.2.2
  | App a b =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    exact (intern_binary_ok (.inl ⟨rfl, rfl⟩) hok.terms h).1.2.2.2.2
  | Bind k a b =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    cases k with
    | true => exact (intern_binary_ok (.inr (.inl ⟨rfl, rfl⟩)) hok.terms h).1.2.2.2.2
    | false => exact (intern_binary_ok (.inr (.inr ⟨rfl, rfl⟩)) hok.terms h).1.2.2.2.2
  | Let a v b =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    simp only [scope_backend.make_node, bind_ok] at h
    exact (storage_node_keeps hok.terms.store (fun _ hv => by cases hv) h).2.2.2.2
  | Proj n x a =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    simp only [scope_backend.make_node, bind_ok] at h
    exact (storage_node_keeps hok.terms.store (fun _ hv => by cases hv) h).2.2.2.2

private theorem store_intern_node {s s' : scope_backend.Storage} {sh : scope_store.Shape} {o : Option U32}
    {node0 : expr_ast.Node} (hok : StoreOK L s) (hmk0 : scope_backend.make_node sh = ok (some node0))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (o, s'))
    (hv : s'.values = s.values) :
    StoreOK L s' ∧ TermArenasExtend s s' ∧ s'.values = s.values ∧
      ∀ r, o = some r → ∀ node, scope_backend.make_node sh = ok (some node) → Found s' node r := by
  obtain ⟨hst, hx, hf⟩ := intern_ok hok hmk0 h
  refine ⟨hst, hx, hv, fun r hr node hmk => ?_⟩
  rw [hmk0] at hmk
  cases Option.some.inj (Result.ok_injective hmk)
  exact hf r hr

/-- `Store::intern` keeps the invariant, grows the arenas, keeps the arguments, and a returned
handle holds the node the shape describes. -/
theorem store_intern {s s' : scope_backend.Storage} {sh : scope_store.Shape} {o : Option U32}
    (hok : StoreOK L s) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (o, s')) :
    StoreOK L s' ∧ TermArenasExtend s s' ∧ s'.values = s.values ∧
      ∀ r, o = some r → ∀ node, scope_backend.make_node sh = ok (some node) → Found s' node r := by
  have hv := intern_values hok h
  cases sh with
  | Rigid k =>
    cases intern_rigid_same h
    exact ⟨hok, .refl _, rfl, fun _ _ _ hmk => by simp [scope_backend.make_node] at hmk⟩
  | Bind k a b => cases k <;> exact store_intern_node hok rfl h hv
  | _ => exact store_intern_node hok rfl h hv

/-! ### Reads -/

theorem store_bound {s : scope_backend.Storage} {e : U32} {t : RawTerm} {b : U64} (hok : StoreOK L s)
    (hd : RawTermDenotes (termCell s) e t) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound s e = ok b) : t.maxBound ≤ b.val := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hc : arenaCell s.packed e.val = some p := by
    have := hok.terms.store.packed.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  have hm := hok.terms.cells e p t hc hd
  rw [RawTerm.maxBound_eq_looseBound]
  unfold scope_backend.Storage.loose_from_packed at h
  obtain ⟨mt, hmt, h⟩ := bind_eq_ok h
  unfold scope_backend.PackedNode.decode_meta_tag at hmt
  simp only [wide_bit_eq, lift, bind_ok, not_wide_mask] at hmt
  split at hmt
  · rename_i hmax
    cases Result.ok_injective hmt
    simp only at h
    obtain ⟨-, w0, hw0, hwv, -⟩ := hm.wideBound hmax
    have hcw := hok.terms.store.wide_masks.arenaCell_of_wide_masks_uncached h
    rw [cast_usize_val, hw0] at hcw
    cases hcw
    omega
  · rename_i hmax
    have hfin : b = core.convert.num.FromU64U16.from p.rng := by
      split at hmt
      · cases Result.ok_injective hmt; simp only at h; exact (Result.ok_injective h).symm
      · split at hmt
        · cases Result.ok_injective hmt; simp only at h; exact (Result.ok_injective h).symm
        · cases Result.ok_injective hmt; simp only at h; exact (Result.ok_injective h).symm
    subst hfin
    rw [u16_to_u64_val, hm.short hmax]

theorem store_argument {s : scope_backend.Storage} {i : Usize} {x : U32} (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument s i = ok x) :
    s.values.val[i.val]? = some x := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument at h
  exact Layered.Nbe.vec_index h

/-! ### Caches -/

theorem cached_subst_some {s : scope_backend.Storage} {e v d r : U32} {te tv : RawTerm}
    (hok : StoreOK L s) (he : RawTermDenotes (termCell s) e te)
    (hv : RawTermDenotes (termCell s) v tv) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_subst s e v d = ok (some r)) :
    RawTermDenotes (termCell s) r (te.substOne tv d.val) := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_subst at h
  obtain ⟨te', tv', h1, h2, h3⟩ := hok.substs e v d r (cache_get_some h)
  rw [he.functional h1, hv.functional h2]
  exact h3

theorem cached_block_some {s : scope_backend.Storage} {e d r : U32} {t : RawTerm} {args : List RawTerm}
    (hok : StoreOK L s) (hargs : List.Forall₂ (RawTermDenotes (termCell s)) s.values.val args)
    (he : RawTermDenotes (termCell s) e t) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_block s e d = ok (some r)) :
    RawTermDenotes (termCell s) r (t.substBlock args d.val) := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_block at h
  obtain ⟨t', args', h1, h2, h3⟩ := hok.blocks e d r (cache_get_some h)
  rw [he.functional h1, forall2_denotes_functional hargs h2]
  exact h3

theorem save_subst_ok {s s' : scope_backend.Storage} {e v d r : U32} {te tv : RawTerm}
    (hok : StoreOK L s) (he : RawTermDenotes (termCell s) e te)
    (hv : RawTermDenotes (termCell s) v tv)
    (hr : RawTermDenotes (termCell s) r (te.substOne tv d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = ok s') : StoreOK L s' ∧ TermArenasExtend s s' ∧ s'.values = s.values := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  have key : ∀ c c1 : verified_cache.Cache,
      (∀ e' v' d' r', CacheHas c e' v' d' r' → CacheHas s.subst_cache e' v' d' r') →
      verified_cache.Cache.insert c (e, v, d) r = ok c1 → StoreOK L { s with subst_cache := c1 } := by
    intro c c1 hc hins
    have hterms' : TermStoreOK L { s with subst_cache := c1 } :=
      hok.terms.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨hterms', ⟨hok.freeNames.sound, hok.freeNames.complete⟩, hok.abstracts, ?_, hok.blocks,
      hok.values, hok.hints.of_arenas_extend hok.terms.store hterms'.store ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩ le_rfl rfl rfl⟩
    intro e' v' d' r' hh
    rcases cache_insert_has hins hh with ⟨rfl, rfl, rfl, rfl⟩ | hold
    · exact ⟨te, tv, he, hv, hr⟩
    · exact hok.substs e' v' d' r' (hc _ _ _ _ hold)
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨key c c1 (fun _ _ _ _ hh => absurd hh (cache_clear_empty hc)) hc1, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, rfl⟩
  · obtain ⟨c, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨key _ c (fun _ _ _ _ hh => hh) hc, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, rfl⟩

theorem save_block_ok {s s' : scope_backend.Storage} {e d r : U32} {t : RawTerm} {args : List RawTerm}
    (hok : StoreOK L s) (hargs : List.Forall₂ (RawTermDenotes (termCell s)) s.values.val args)
    (he : RawTermDenotes (termCell s) e t)
    (hr : RawTermDenotes (termCell s) r (t.substBlock args d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = ok s') : StoreOK L s' ∧ TermArenasExtend s s' ∧ s'.values = s.values := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hterms' : TermStoreOK L { s with block_cache := c } :=
    hok.terms.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨⟨hterms', ⟨hok.freeNames.sound, hok.freeNames.complete⟩, hok.abstracts, hok.substs, ?_,
    hok.values, hok.hints.of_arenas_extend hok.terms.store hterms'.store ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩ le_rfl rfl rfl⟩, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, rfl⟩
  intro e' d' r' hh
  rcases cache_insert_has hc hh with ⟨rfl, -, rfl, rfl⟩ | hold
  · exact ⟨t, args, he, hargs, hr⟩
  · exact hok.blocks e' d' r' hold

/-! ### The contract -/

/-- The term store over the level arena `L` whose substitution arguments decode to `args`. -/
structure ScopeInv (L : verified_arena.Arena level_ast.Univ) (args : List RawTerm)
    (s : scope_backend.Storage) : Prop where
  store : StoreOK L s
  args : List.Forall₂ (RawTermDenotes (termCell s)) s.values.val args

/-- `scope_backend::Storage` satisfies the scope store contract for substitution arguments `args`. -/
def storeContract (L : verified_arena.Arena level_ast.Univ) (args : List RawTerm) :
    ScopeStoreContract SI where
  inv := ScopeInv L args
  extendsSt s s' := TermArenasExtend s s' ∧ s'.values = s.values
  denotes s e t := RawTermDenotes (termCell s) e t
  argsOf _ := args
  ext_refl _ := ⟨TermArenasExtend.refl _, rfl⟩
  ext_trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  denotes_mono h hd := hd.mono h.1.cells
  args_mono _ := rfl
  bound_spec hinv hd h := store_bound hinv.store hd h
  shape_spec := by
    intro s e t sh hinv hd h
    obtain ⟨-, hsh⟩ := shape_at hinv.store.terms.store.packed hinv.store.terms.store.extra h
    cases sh with
    | Rigid k =>
      obtain ⟨-, p, hp, hk⟩ := hsh
      obtain ⟨n, hn⟩ := rawTermDenotes_cell hd
      have hr := raw_inv hn hd
      have hn' := hn
      rw [termCell_eq, hp, Option.bind_some] at hn'
      cases n <;> simp only [RawOfNode] at hr
      all_goals first
        | (subst hr; rfl)
        | (exfalso
           rcases hk with hk | hk | hk | hk | hk <;> simp [packedTerm, hk, Option.bind_eq_some_iff] at hn')
    | Bind k a b =>
      cases k <;> simp only [ShapeAt, ↓reduceIte, Bool.false_eq_true] at hsh <;> exact raw_inv hsh hd
    | Bound i =>
      have hr := raw_inv hsh hd
      simp only [RawOfNode] at hr
      exact hr
    | _ => exact raw_inv hsh hd
  intern_spec := by
    intro s sh o s' hinv h _
    obtain ⟨hst, hx, hv, hf⟩ := store_intern hinv.store h
    refine ⟨⟨hst, by rw [hv]; exact hinv.args.imp (fun _ _ hr => hr.mono hx.cells)⟩, ⟨hx, hv⟩, ?_⟩
    intro r hr
    have hf := hf r hr
    cases sh with
    | Bound i => exact found_raw (hf (.Bound i) rfl) rfl
    | Rigid _ => trivial
    | App a b =>
      intro ta tb ha hb
      exact found_raw (hf (.App a b) rfl) ⟨ta, tb, rfl, ha.mono hx.cells, hb.mono hx.cells⟩
    | Bind k a b =>
      cases k
      · intro ta tb ha hb
        exact found_raw (hf (.Pi a b) rfl) ⟨ta, tb, rfl, ha.mono hx.cells, hb.mono hx.cells⟩
      · intro ta tb ha hb
        exact found_raw (hf (.Lam a b) rfl) ⟨ta, tb, rfl, ha.mono hx.cells, hb.mono hx.cells⟩
    | Let a v b =>
      intro ta tv tb ha hv' hb
      exact found_raw (hf (.Let a v b) rfl) ⟨ta, tv, tb, rfl, ha.mono hx.cells, hv'.mono hx.cells, hb.mono hx.cells⟩
    | Proj n i a =>
      intro ta ha
      exact found_raw (hf (.Proj n i a) rfl) ⟨ta, rfl, ha.mono hx.cells⟩
  argCount_spec := by
    intro s n hinv h
    change scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument_count s = ok n at h
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument_count at h
    cases Result.ok_injective h
    rw [alloc.vec.Vec.len_val]
    exact hinv.args.length_eq
  arg_spec := by
    intro s i x hinv h
    have hx := store_argument h
    have hlt : i.val < s.values.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hx
      cases hx
    have hlen := hinv.args.length_eq
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem hlt] at hx
    cases Option.some.inj hx
    exact (List.forall₂_iff_get.mp hinv.args).2 _ hlt (by omega)
  cachedBlock_spec hinv hd h := cached_block_some hinv.store hinv.args hd h
  saveBlock_spec := by
    intro s e d r s' t hinv he hr h
    obtain ⟨hst, hn, hv⟩ := save_block_ok hinv.store hinv.args he hr h
    exact ⟨⟨hst, by rw [hv]; exact hinv.args.imp (fun _ _ hr => hr.mono hn.cells)⟩, hn, hv⟩
  cachedSubst_spec hinv he hv h := cached_subst_some hinv.store he hv h
  saveSubst_spec := by
    intro s e v d r s' te tv hinv he hv hr h
    obtain ⟨hst, hn, hvs⟩ := save_subst_ok hinv.store he hv hr h
    exact ⟨⟨hst, by rw [hvs]; exact hinv.args.imp (fun _ _ hr => hr.mono hn.cells)⟩, hn, hvs⟩

/-! ### Name handles through substitution -/

/-- `Store::intern` keeps every cell's names below `N` when a `Proj` shape comes from a projection the
store denotes. -/
theorem intern_names {s s' : scope_backend.Storage} {sh : scope_store.Shape} {o : Option U32} {N : Nat}
    (hok : StoreOK L s) (hn : AllCellNames N s)
    (hprov : ShapeFrom (fun s e t => RawTermDenotes (termCell s) e t) s sh)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (o, s')) :
    AllCellNames N s' := by
  cases sh with
  | Rigid k => cases intern_rigid_same h; exact hn
  | Proj n i a =>
    obtain ⟨e, ta, hd⟩ := hprov
    obtain ⟨x, hx⟩ := rawTermDenotes_cell hd
    have hr := raw_inv hx hd
    have hnx := hn _ _ hx
    have hcn : CellNamesIn N (.Proj n i a) := by
      cases x <;> simp [RawOfNode] at hr
      obtain ⟨rfl, rfl, -⟩ := hr
      exact hnx
    exact AllCellNames.write (r := (o, s')) hok (intern_nodeSpec hok rfl h) hn hcn
  | Bind k a b =>
    cases k
    · exact AllCellNames.write (nd := .Pi a b) (r := (o, s')) hok (intern_nodeSpec hok rfl h) hn trivial
    · exact AllCellNames.write (nd := .Lam a b) (r := (o, s')) hok (intern_nodeSpec hok rfl h) hn trivial
  | Bound i => exact AllCellNames.write (nd := .Bound i) (r := (o, s')) hok (intern_nodeSpec hok rfl h) hn trivial
  | App a b => exact AllCellNames.write (nd := .App a b) (r := (o, s')) hok (intern_nodeSpec hok rfl h) hn trivial
  | Let a v b => exact AllCellNames.write (nd := .Let a v b) (r := (o, s')) hok (intern_nodeSpec hok rfl h) hn trivial

theorem save_block_cells {s s' : scope_backend.Storage} {e d r : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = ok s') :
    termCell s' = termCell s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

theorem save_subst_cells {s s' : scope_backend.Storage} {e v d r : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = ok s') :
    termCell s' = termCell s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨c, -, h⟩ := bind_eq_ok h
    obtain ⟨c1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  · obtain ⟨c, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- `storeContract` whose invariant also keeps every cell's names below `N`. -/
def namedContract (L : verified_arena.Arena level_ast.Univ) (args : List RawTerm) (N : Nat) :
    ScopeStoreContract SI :=
  let C := storeContract L args
  { C with
    inv := fun s => ScopeInv L args s ∧ AllCellNames N s
    bound_spec := fun hinv hd h => C.bound_spec hinv.1 hd h
    shape_spec := fun hinv hd h => C.shape_spec hinv.1 hd h
    intern_spec := by
      intro s sh o s' hinv h hprov
      obtain ⟨inv', ext, den⟩ := C.intern_spec hinv.1 h hprov
      exact ⟨⟨inv', intern_names hinv.1.store hinv.2 hprov h⟩, ext, den⟩
    argCount_spec := fun hinv h => C.argCount_spec hinv.1 h
    arg_spec := fun hinv h => C.arg_spec hinv.1 h
    cachedBlock_spec := fun hinv hd h => C.cachedBlock_spec hinv.1 hd h
    saveBlock_spec := by
      intro s e d r s' t hinv he hr h
      obtain ⟨inv', ext⟩ := C.saveBlock_spec hinv.1 he hr h
      exact ⟨⟨inv', hinv.2.congr (save_block_cells h)⟩, ext⟩
    cachedSubst_spec := fun hinv he hv h => C.cachedSubst_spec hinv.1 he hv h
    saveSubst_spec := by
      intro s e v d r s' te tv hinv he hv hr h
      obtain ⟨inv', ext⟩ := C.saveSubst_spec hinv.1 he hv hr h
      exact ⟨⟨inv', hinv.2.congr (save_subst_cells h)⟩, ext⟩ }

end Layered.Terms
