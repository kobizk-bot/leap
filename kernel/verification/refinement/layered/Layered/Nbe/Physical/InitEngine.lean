import Layered.Nbe.Physical.Inv

/-!
# Initial-Engine `Inv` Inhabitants (`Store::default`, `Store::for_context`, `Engine::new`)

Proves that `Inv W G Δ en` is genuinely inhabited on freshly constructed and reused
`nbe.Engine` instances:
- `universes_default_wf`: `term.Universes.default` produces a `LevelArenaWF` arena.
- `StoreInv W G s env`: store-only slice of `Inv` plus scope-table freshness & `last_scope`
  agreement.
- `store_default_inv`: `nbe.Store.default` satisfies `StoreInv W Ghost.init s env`.
- `store_for_context_inv`: `nbe.Store.for_context` preserves `StoreInv` across both the
  same-generation retention branch and the generation-mismatch fresh-store reset branch.
- `store_new_local_context_inv`: `nbe.Store.new_local_context` preserves `StoreInv` while
  bumping `context` by 1 and clearing `insts`.
- `engine_new_of_store_inv`: `nbe.Engine.new` over any `StoreInv W G s env` and static
  `WorldMatches W en` yields `Inv W G' Δ en` and preserves `StoreInv W G' en.s env`.
- `engine_new_default_inv` & `engine_new_for_context_inv`: end-to-end inhabitants starting
  from `Store::default` (and `Store::for_context` + `Store::new_local_context` / `Checker::with_safety`).

Note: stays strictly inside `Layered.Nbe.Physical` (zero Metalean imports).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
  Leap.Refinement.Levels Leap.Refinement.Terms
open Leap.Refinement.Models

namespace Layered.Nbe.Physical

/-! ### 1. Initial Ghost State & Universe Arena Well-Formedness -/

private theorem arena_default_mem {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = ok a) :
    InMemoryArenaWF a ∧ arenaLen a = 0 ∧ ∀ i, arenaCell a i = none := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have hlen : arenaLen {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } = 0 := by
    simp [arenaLen, alloc.sync.Arc.new, alloc.vec.Vec.new]
  have hwf : InMemoryArenaWF {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } :=
    ⟨rfl, by simp [alloc.sync.Arc.new, alloc.vec.Vec.new], by rw [hlen]; omega⟩
  refine ⟨hwf, hlen, fun i => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.sync.Arc.new, alloc.vec.Vec.new]

/-- Canonical initial ghost state for an empty post-`init` store: no locals, no scopes,
every handle independent. -/
def Ghost.init : Ghost where
  locals _ _ := none
  scopes _ := none
  handles :=
    { val := fun _ => .independent
      env := fun _ => .independent
      spine := fun _ => .independent }

private theorem arena_default_wf {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = ok a) :
    ArenaWF a ∧ arenaLen a = 0 ∧ ∀ i, arenaCell a i = none := by
  obtain ⟨hw, hlen, hcell⟩ := arena_default_mem h
  exact ⟨ArenaWF.of_inMemory hw, hlen, hcell⟩

/-- `term.Universes.default` produces a well-formed universe arena of length `1` holding only `.Zero`. -/
theorem universes_default_spec {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = ok u) :
    LevelArenaWF u.levels ∧ (∀ i nd, arenaCell u.levels i = some nd → nd = .Zero) ∧ arenaLen u.levels = 1 := by
  unfold term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, u'⟩, hlv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hwA, hlenA, hcellA⟩ := arena_default_wf ha
  have hmA := (arena_default_mem ha).1
  unfold term.Universes.level at hlv
  obtain ⟨⟨o, a1, m1⟩, hint, hlv⟩ := bind_eq_ok hlv
  obtain ⟨i1, hi1, hlv⟩ := bind_eq_ok hlv
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hlv)
  cases o with
  | none =>
    unfold core.option.Option.expect at hi1
    simp at hi1
  | some idx =>
    unfold verified_level_store.intern at hint
    obtain ⟨length, hlen, hint⟩ := bind_eq_ok hint
    have hlenVal : length.val = 0 := by
      have hsp := arena_len_spec hmA hlen
      omega
    obtain ⟨b, hb, hint⟩ := bind_eq_ok hint
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hint
      obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint)
      cases hno
    | true =>
      simp only [↓reduceIte] at hint
      obtain ⟨o0, _, hint⟩ := bind_eq_ok hint
      obtain ⟨s, hs, hint⟩ := bind_eq_ok hint
      have hsInl : s = .inl () := by
        cases o0 with
        | none =>
          cases Result.ok_injective hs; rfl
        | some j =>
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none =>
            simp only [bind_ok] at hs
            cases Result.ok_injective hs; rfl
          | some old =>
            have hcell := arena_try_get ho1 hmA
            rw [hcellA] at hcell
            cases hcell
      subst hsInl
      dsimp only at hint
      split at hint
      · obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint)
        cases hno
      · simp only [lift, bind_ok] at hint
        split at hint
        · obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint)
          cases hno
        · obtain ⟨a2, hpush, hint⟩ := bind_eq_ok hint
          obtain ⟨m2, _, hint⟩ := bind_eq_ok hint
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hint)
          have hbound : arenaLen a < Usize.max := by rw [hlenA]; scalar_tac
          obtain ⟨hw2, _, hzero, hother⟩ := level_arena_push_spec hwA hbound hpush
          have hlen2 := (arena_push_wf hwA hbound hpush).2.2.1
          refine ⟨⟨hw2, ?_, by simpa [hlenA] using hzero⟩, fun i nd hnd => ?_, by rw [hlen2, hlenA]⟩
          · intro i nd hnd
            rcases hother i nd hnd with ⟨_, rfl⟩ | hprev
            · trivial
            · rw [hcellA] at hprev; cases hprev
          · rcases hother i nd hnd with ⟨_, rfl⟩ | hprev
            · rfl
            · rw [hcellA] at hprev; cases hprev

/-- `term.Universes.default` produces a well-formed universe arena with `.Zero` at slot `0`. -/
theorem universes_default_wf {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = ok u) :
    LevelArenaWF u.levels :=
  (universes_default_spec h).1

theorem store_default_levels_spec {s : nbe.Store}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    LevelArenaWF s.u.levels ∧ ∀ i nd, arenaCell s.u.levels i = some nd → nd = .Zero := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  iterate 51 obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨(universes_default_spec hu).1, (universes_default_spec hu).2.1⟩

theorem store_default_levels {s : nbe.Store}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    LevelArenaWF s.u.levels :=
  (store_default_levels_spec h).1

/-! ### 2. Reusable Store Invariant (`StoreInv`) and Transport -/

/-- Store-level slice of `Inv W G Δ en`, together with scope-table freshness and `last_scope`
consistency needed to construct fresh `nbe.Engine` instances via `Engine::new`. -/
structure StoreInv (W : World) (G : Ghost) (s : nbe.Store) (env : env.Environment) : Prop where
  levels : LevelArenaWF s.u.levels
  clearable : StoreClearable s
  cache : CacheOK W G ⟨s, env⟩
  valsRead : ValsReadOK ⟨s, env⟩
  envsRead : EnvsReadOK ⟨s, env⟩
  envOrigin : EnvOriginOK G ⟨s, env⟩
  valsClass : ValsClassOK W ⟨s, env⟩
  closureOrigin : ClosureOriginOK W G ⟨s, env⟩
  neuOrigin : NeuOriginOK G ⟨s, env⟩
  localHead : LocalHeadOK G ⟨s, env⟩
  spinesPos : ∀ (idx : Nat) (nd : nbe.Spine),
    s.spines.val[idx]? = some nd → nd.len = 0#u32 → idx = 0
  localIds : LocalIdsOK G ⟨s, env⟩
  localsBacked : LocalsBackedOK G ⟨s, env⟩
  native : NativeOK W ⟨s, env⟩
  rules : RulesOK W G ⟨s, env⟩
  valsStr : ValsStrOK W ⟨s, env⟩
  constInfer : ConstInferOK W G ⟨s, env⟩
  closed : ClosedCacheOK ⟨s, env⟩
  unused0 : (Rd.mk s env).slotVal nbe.UNUSED = some .Unused ∧ G.handles.val nbe.UNUSED = .independent
  signatures : SignaturesOK W G ⟨s, env⟩
  scopesValid : ∀ key sc, (key, sc) ∈ s.scopes.contents.entries →
    sc ≠ 0#u32 ∧ sc ≠ nbe.ANY_SCOPE
  scopesBound : ∀ sc info, G.scopes sc = some info → sc ≤ s.scopes.contents.entries.length
  lastScopeValid : s.last_scope.2.2.2 ≠ 0#u32 →
    s.last_scope.2.2.2 ≠ nbe.ANY_SCOPE ∧
    G.scopes s.last_scope.2.2.2.val =
      some ⟨s.last_scope.1.val, s.last_scope.2.1, s.last_scope.2.2.1⟩
  localsContextBound : ∀ c i, s.context.val < c → G.locals c i = none

/-- Generic transport of `StoreInv` when all underlying arenas and value/env/eval/type caches are
unchanged, while `insts`, `context`, `generation`, `scopes`, `last_scope`, and `G.scopes` may
change monotonically, and the environment may change where the interned constant heads stay valid. -/
theorem StoreInv.transport {W : World} {G G' : Ghost} {s s' : nbe.Store}
    {env : env.Environment} {env' : Kernel.env.Environment}
    (hinv : StoreInv W G s env)
    (hcl' : StoreClearable s')
    (hinsts : ∀ k v, LossyHas s'.insts k v → LossyHas s.insts k v)
    (hGloc : G'.locals = G.locals)
    (hGhan : G'.handles = G.handles)
    (hGsc : ∀ sc info, G.scopes sc = some info → G'.scopes sc = some info)
    (hscopes' : ∀ key sc, (key, sc) ∈ s'.scopes.contents.entries →
      G'.scopes sc.val = some ⟨key.1.val, key.2.1, key.2.2⟩)
    (hscopesValid' : ∀ key sc, (key, sc) ∈ s'.scopes.contents.entries →
      sc ≠ 0#u32 ∧ sc ≠ nbe.ANY_SCOPE)
    (hscopesBound' : ∀ sc info, G'.scopes sc = some info → sc ≤ s'.scopes.contents.entries.length)
    (hlastScope' : s'.last_scope.2.2.2 ≠ 0#u32 →
      s'.last_scope.2.2.2 ≠ nbe.ANY_SCOPE ∧
      G'.scopes s'.last_scope.2.2.2.val =
        some ⟨s'.last_scope.1.val, s'.last_scope.2.1, s'.last_scope.2.2.1⟩)
    (hctxLe : s.context.val ≤ s'.context.val := by exact Nat.le_refl _)
    (hu : s'.u = s.u := by rfl)
    (hvals : s'.vals = s.vals := by rfl) (hspines : s'.spines = s.spines := by rfl)
    (hsa : s'.spine_args = s.spine_args := by rfl) (henvs : s'.envs = s.envs := by rfl)
    (hfv : s'.frame_values = s.frame_values := by rfl) (hlists : s'.lists = s.lists := by rfl)
    (hnats : s'.nats = s.nats := by rfl) (hsubsts : s'.substs = s.substs := by rfl)
    (hlocals : s'.locals = s.locals := by rfl)
    (hprop : s'.prop_val = s.prop_val := by rfl) (hprops : s'.props = s.props := by rfl)
    (heval : s'.eval = s.eval := by rfl) (hconsts : s'.consts = s.consts := by rfl)
    (htypes : s'.types = s.types := by rfl) (hchecked : s'.checked = s.checked := by rfl)
    (hinfer : s'.infer = s.infer := by rfl) (hct : s'.const_types = s.const_types := by rfl)
    (hunf : s'.unfolded = s.unfolded := by rfl) (heq : s'.equal = s.equal := by rfl)
    (hsorts : s'.sorts = s.sorts := by rfl) (hvars : s'.vars = s.vars := by rfl)
    (hheads : s'.heads = s.heads := by rfl) (hlits : s'.literals = s.literals := by rfl)
    (hnids : s'.nat_ids = s.nat_ids := by rfl) (hl1 : s'.list1 = s.list1 := by rfl)
    (hl2 : s'.list2 = s.list2 := by rfl) (hlids : s'.list_ids = s.list_ids := by rfl)
    (himp : s'.imported = s.imported := by rfl) (hclists : s'.const_lists = s.const_lists := by rfl)
    (hcsl : s'.const_subst_lists = s.const_subst_lists := by rfl)
    (hslv : s'.subst_levels = s.subst_levels := by rfl)
    (hsli : s'.subst_lists = s.subst_lists := by rfl)
    (hextT : s'.extended = s.extended := by rfl) (hexv : s'.exact_vars = s.exact_vars := by rfl)
    (hfids : s'.frame_ids = s.frame_ids := by rfl) (hpc : s'.pruned_cache = s.pruned_cache := by rfl)
    (hspe : s'.sparse_envs = s.sparse_envs := by rfl)
    (hspk : s'.sparse_keys = s.sparse_keys := by rfl) (hleq : s'.level_eqs = s.level_eqs := by rfl)
    (hsids : s'.subst_ids = s.subst_ids := by rfl) (hlocids : s'.local_ids = s.local_ids := by rfl)
    (hnat : NativeOK W ⟨s', env'⟩ := by exact hinv.native) (hrules : s'.rules = s.rules := by rfl)
    (hcinf : s'.const_infer = s.const_infer := by rfl) (hclosed : s'.closed = s.closed := by rfl)
    (hsig : s'.signatures = s.signatures := by rfl)
    (hheadsEnv : HeadsTableOK ⟨s', env⟩ → HeadsTableOK ⟨s', env'⟩ := by exact id) :
    StoreInv W G' s' env' := by
  let R : Rd := ⟨s, env⟩
  let R' : Rd := ⟨s', env'⟩
  have hslotEq : ∀ v, R'.slotVal v = R.slotVal v := fun v => by simp [R, R', Rd.slotVal, hvals]
  have henvAtEq : ∀ e, R'.envAt e = R.envAt e := fun e => by simp [R, R', Rd.envAt, henvs]
  have hx : StoreExtends R R' := {
    levels := fun _ _ h => hu ▸ h
    vals := fun v _ h => (hslotEq v).symm ▸ h
    spines := fun _ _ h => hspines ▸ h
    spine_args := fun _ _ h => hsa ▸ h
    envs := fun e _ h => (henvAtEq e).symm ▸ h
    frame_values := fun _ _ h => hfv ▸ h
    lists := fun _ _ h => hlists ▸ h
    nats := fun _ _ h => hnats ▸ h
    substs := fun _ _ h => hsubsts ▸ h
    locals := fun _ _ h => hlocals ▸ h
  }
  have hxBack : StoreExtends R' R := {
    levels := fun _ _ h => hu.symm ▸ h
    vals := fun v _ h => hslotEq v ▸ h
    spines := fun _ _ h => hspines.symm ▸ h
    spine_args := fun _ _ h => hsa.symm ▸ h
    envs := fun e _ h => henvAtEq e ▸ h
    frame_values := fun _ _ h => hfv.symm ▸ h
    lists := fun _ _ h => hlists.symm ▸ h
    nats := fun _ _ h => hnats.symm ▸ h
    substs := fun _ _ h => hsubsts.symm ▸ h
    locals := fun _ _ h => hlocals.symm ▸ h
  }
  have hg : GhostExtends G G' R := {
    locals := fun _ _ _ h => hGloc ▸ h
    scopes := hGsc
    vals := fun v _ _ => congrArg (fun h => h.val v) hGhan
    envs := fun e _ _ => congrArg (fun h => h.env e) hGhan
    spines := fun sp _ _ => congrArg (fun h => h.spine sp) hGhan
  }
  have hcache' : CacheOK W G' R' := {
    propVal := fun hne => by
      obtain ⟨hr, ho⟩ := hinv.cache.propVal (hprop ▸ hne)
      exact ⟨hprop.symm ▸ hr.mono hx, by rw [hGhan, hprop]; exact ho⟩
    whnf := fun v slot hv hne => by
      obtain ⟨a, b, ha, hb, hsc, hu0, hev⟩ := hinv.cache.whnf v slot (hvals ▸ hv) hne
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, by rw [hGhan]; exact hu0,
        by rw [hGloc, hGhan]; exact hev⟩
    domain := fun v slot hv hne => by
      obtain ⟨a, D, ha, hD, hsc, hu0, hev⟩ := hinv.cache.domain v slot (hvals ▸ hv) hne
      exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, by rw [hGhan]; exact hu0,
        by rw [hGloc, hGhan]; exact hev⟩
    red := fun v slot hv hne1 hne2 => by
      obtain ⟨a, b, ha, hb, hsc, hu0, hev⟩ := hinv.cache.red v slot (hvals ▸ hv) hne1 hne2
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, by rw [hGhan]; exact hu0,
        by rw [hGloc, hGhan]; exact hev⟩
    props := fun v b hm => by
      obtain ⟨a, ha, hev⟩ := hinv.cache.props v b (hprops ▸ hm)
      exact ⟨a, ha.mono hx, by rw [hGloc, hGhan]; exact hev⟩
    eval := fun k v ht => by
      obtain ⟨e0, ex, σ, a, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.eval k v (heval ▸ ht)
      exact ⟨e0, ex, σ, a, h1, h2.mono hx, h3.mono hx, h4, by rw [hGhan]; exact h5,
        by rw [hGloc, hGhan]; exact h6⟩
    consts := fun k v ht => by
      obtain ⟨sub, ex, f, a, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.consts k v (hconsts ▸ ht)
      exact ⟨sub, ex, f, a, h1, hx.subst h2, h3.mono hx, h4, by rw [hGhan]; exact h5,
        fun σ hσ => hGloc ▸ h6 σ hσ⟩
    types := fun v t hm => by
      obtain ⟨a, τ, ha, hτ, hsc, hu0, hev⟩ := hinv.cache.types v t (htypes ▸ hm)
      exact ⟨a, τ, ha.mono hx, hτ.mono hx, hsc, by rw [hGhan]; exact hu0,
        by rw [hGloc, hGhan]; exact hev⟩
    checked := fun k t ht => by
      obtain ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.checked k t (hchecked ▸ ht)
      exact ⟨sc, v, a, τ, h1, h2.mono hx, h3.mono hx, h4, by rw [hGhan]; exact h5,
        by rw [hGhan]; exact h6.mono (fun _ _ _ h => hGloc ▸ h) hGsc⟩
    infer := fun k e ht => by
      obtain ⟨e0, ex, σ, τ, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.infer k e (hinfer ▸ ht)
      exact ⟨e0, ex, σ, τ, h1, h2.mono hx, h3.mono hx, h4, by rw [hGhan]; exact h5,
        by rw [hGhan]; exact h6.mono (fun _ _ _ h => hGloc ▸ h) hGsc⟩
    constTypes := fun n l t hm => by
      obtain ⟨us, τ, h1, h2, h3, h4, h5⟩ := hinv.cache.constTypes n l t (hct ▸ hm)
      exact ⟨us, τ, hx.lvls h1, h2.mono hx, h3, by rw [hGhan]; exact h4, hGloc ▸ h5⟩
    unfolded := fun n l v hm => by
      obtain ⟨us, d, val, hints, a, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        hinv.cache.unfolded n l v (hunf ▸ hm)
      exact ⟨us, d, val, hints, a, σ₀, hx.lvls h1, h2, h3, h4, h5, h6.mono hx, h7,
        by rw [hGhan]; exact h8, h9, hGloc ▸ h10⟩
    equal := fun idx tbl hget k u ht => by
      obtain ⟨x, y, a, b, h1, h2, h3, h4⟩ := hinv.cache.equal idx tbl (heq ▸ hget) k u ht
      exact ⟨x, y, a, b, h1, h2.mono hx, h3.mono hx, by rw [hGloc, hGhan]; exact h4⟩
    insts := fun k v ht => by
      obtain ⟨p, a, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := hinv.cache.insts k v (hinsts k v ht)
      exact ⟨p, a, vp, va, vr, h1, h2.mono hx, h3.mono hx, h4.mono hx, h5,
        by rw [hGhan]; exact h6, by rw [hGloc, hGhan]; exact h7⟩
    sorts := hinv.cache.sorts.mono hx (fun _ _ h => hsorts ▸ h)
    sortsOrigin := fun k v ht => by rw [hGhan]; exact hinv.cache.sortsOrigin k v (hsorts ▸ ht)
    vars := hinv.cache.vars.mono hx (fun _ _ h => hvars ▸ h)
    varsOrigin := fun k v ht => by
      obtain ⟨l, ty, h1, h2, h3, h4⟩ := hinv.cache.varsOrigin k v (hvars ▸ ht)
      exact ⟨l, ty, h1, by rwa [hslotEq], by rwa [hslotEq], by rw [hGhan]; exact h4⟩
    heads := hheadsEnv (hinv.cache.heads.mono (R' := ⟨s', env⟩) ⟨hx.levels, hx.vals, hx.envs, hx.spines,
      hx.spine_args, hx.frame_values, hx.lists, hx.nats, hx.substs, hx.locals⟩ rfl (fun _ _ h => hheads ▸ h))
    headsOrigin := fun k v ht => by
      obtain ⟨h1, h2⟩ := hinv.cache.headsOrigin k v (hheads ▸ ht)
      exact ⟨by rwa [hslotEq], by rw [hGhan]; exact h2⟩
    literals := hinv.cache.literals.mono hx (fun _ _ h => hlits ▸ h)
    literalsOrigin := fun e v hm => by rw [hGhan]; exact hinv.cache.literalsOrigin e v (hlits ▸ hm)
    natIds := hinv.cache.natIds.mono hx (fun _ _ h => hnids ▸ h)
    natIdsOrigin := fun b v hm => by rw [hGhan]; exact hinv.cache.natIdsOrigin b v (hnids ▸ hm)
    listTables := {
      empty := hlists.symm ▸ hinv.cache.listTables.empty
      list1 := fun k l a hk ht =>
        let ⟨sl, hsl, hv⟩ := hinv.cache.listTables.list1 k l a hk (hl1 ▸ ht)
        ⟨sl, hlists.symm ▸ hsl, hv⟩
      list2 := fun k l a b hk ht =>
        let ⟨sl, hsl, hv⟩ := hinv.cache.listTables.list2 k l a b hk (hl2 ▸ ht)
        ⟨sl, hlists.symm ▸ hsl, hv⟩
      list_ids := fun k l hm =>
        let ⟨sl, hsl, hv⟩ := hinv.cache.listTables.list_ids k l (hlids ▸ hm)
        ⟨sl, hlists.symm ▸ hsl, hv⟩
    }
    imported := hinv.cache.imported.mono hx himp
    constLists := hinv.cache.constLists.mono hx hclists
    constSubstLists := hinv.cache.constSubstLists.mono hx (fun _ _ h => hcsl ▸ h)
    substLevels := hinv.cache.substLevels.mono hx hslv
    substLists := hinv.cache.substLists.mono hx hsli
    extended := hinv.cache.extended.mono hx (fun _ h => hextT ▸ h)
    extendedOrigin := fun e he => by
      obtain ⟨nd, h1, h2, h3, h4⟩ := hinv.cache.extendedOrigin e (hextT ▸ he)
      exact ⟨nd, (henvAtEq e).symm ▸ h1, by rwa [henvAtEq], by rwa [hslotEq],
        by rw [hGhan]; exact h4⟩
    envChain := hinv.cache.envChain.mono_same_envs henvs
    substRoots := hinv.cache.substRoots.mono hx hsubsts
    substRootsOrigin := ⟨by rw [hGhan]; exact hinv.cache.substRootsOrigin.1,
      fun idx sb hsb => by rw [hGhan]; exact hinv.cache.substRootsOrigin.2 idx sb (hsubsts ▸ hsb)⟩
    scopes := hscopes'
    keyEnv := hinv.cache.keyEnv.mono_same hx hg hexv hfids henvs hpc hspe hspk
    levelEqs := hinv.cache.levelEqs.mono hx (fun _ _ _ h => hleq ▸ h)
    substIds := hinv.cache.substIds.mono hx (fun _ _ h => hsids ▸ h)
    lists0 := hlists.symm ▸ hinv.cache.lists0
    spines0 := hspines.symm ▸ hinv.cache.spines0
  }
  refine {
    levels := hu ▸ hinv.levels
    clearable := hcl'
    cache := hcache'
    valsRead := fun v slot hv =>
      let ⟨a, ha⟩ := hinv.valsRead v slot (hvals ▸ hv); ⟨a, ha.mono hx⟩
    envsRead := ⟨fun e nd he =>
        let ⟨σ, hσ⟩ := hinv.envsRead.1 e nd (henvAtEq e ▸ he); ⟨σ, hσ.mono hx⟩,
      henvs ▸ hinv.envsRead.2⟩
    envOrigin := fun e σ i v hrep hcell => by
      rw [hGhan]
      exact hinv.envOrigin e σ i v (hrep.mono hxBack) (hcell.mono hxBack)
    valsClass := fun v h sp n ls c hv hhd => hinv.valsClass v h sp n ls c (hslotEq v ▸ hv) hhd
    closureOrigin := ⟨fun v d e1 b h => by
        rw [hGhan]
        have h' : R.slotVal v = some (.Lam d e1 b) ∨ R.slotVal v = some (.Pi d e1 b) :=
          h.imp (hslotEq v ▸ ·) (hslotEq v ▸ ·)
        exact hinv.closureOrigin.1 v d e1 b h',
      fun v d e1 b h => by
        rw [hGhan]
        exact hinv.closureOrigin.2.1 v d e1 b (hslotEq v ▸ h),
      hinv.closureOrigin.2.2.same_slots hslotEq⟩
    neuOrigin := fun v h sp vs hv hsp => by
      have hsp0 : SpineHandles R sp vs := by
        obtain ⟨nd, hnd, hlen, hargs⟩ := hsp
        exact ⟨nd, hspines ▸ hnd, hlen, fun i hi => hsa ▸ hargs i hi⟩
      obtain ⟨h1, h2, h3⟩ := hinv.neuOrigin v h sp vs (hslotEq v ▸ hv) hsp0
      have hhdEq : headOrigin G' R' h = headOrigin G R h := by
        cases h <;> simp [headOrigin, hGhan, R, R', hlocals]
      have hhcEq : HeadChildrenUsable G' R' h (headOrigin G R h) := by
        cases h with
        | Let _ _ => simp only [HeadChildrenUsable, hGhan] at h3 ⊢; exact h3
        | _ => trivial
      rw [hhdEq, hGhan]
      exact ⟨h1, h2, hhcEq⟩
    localHead := fun lid info hi => by
      obtain ⟨c, ty, hty, hcl, hu0, hhd, hGh, hGl⟩ := hinv.localHead lid info (hlocals ▸ hi)
      exact ⟨c, ty, hty.mono hx, hcl, by rw [hGhan]; exact hu0,
        (hslotEq info.head).symm ▸ hhd, by rw [hGhan]; exact hGh, hGloc ▸ hGl⟩
    spinesPos := fun idx nd hget hlen => hinv.spinesPos idx nd (hspines ▸ hget) hlen
    localIds := fun ctx idx ty val v hm => by
      obtain ⟨lid, info, T, hi, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        hinv.localIds ctx idx ty val v (hlocids ▸ hm)
      exact ⟨lid, info, T, hlocals.symm ▸ hi, h1, h2, h3, (hslotEq v).symm ▸ h4,
        h5.mono hx, h6, hGloc ▸ h7, by rw [hGhan]; exact h8⟩
    localsBacked := fun c i l hgl => by
      obtain ⟨lid, info, h1, h2, h3, h4, h5, h6, h7⟩ := hinv.localsBacked c i l (hGloc ▸ hgl)
      exact ⟨lid, info, h1, hlocals.symm ▸ h2, h3, h4.mono hx, h5,
        (hslotEq info.head).symm ▸ h6, by rw [hGhan]; exact h7⟩
    native := hnat
    rules := fun n rhs l v hm => by
      obtain ⟨d, us, σ₀, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv.rules n rhs l v (hrules ▸ hm)
      exact ⟨d, us, σ₀, a, h1, hx.lvls h2, h3, h4, h5.mono hx, h6,
        by rw [hGhan]; exact h7, hGloc ▸ h8⟩
    valsStr := fun v e hv => hinv.valsStr v e (hslotEq v ▸ hv)
    constInfer := fun k entry ht => by
      obtain ⟨sub, e, n, us, ls, f, d, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        hinv.constInfer k entry (hcinf ▸ ht)
      refine ⟨sub, e, n, us, ls, f, d, τ, h1, h2, h3, hx.subst h4, hx.lvls h5,
        fun hne => (h6 hne).mono hx, h7, h8, h9.mono hx, h10,
        by rw [hGhan]; exact h11, hGloc ▸ h12, ?_⟩
      intro hne0
      obtain ⟨info, hinfo, hs, hall, hsrc⟩ := h13 hne0
      exact ⟨info, hGsc _ _ hinfo, hs, hall, hsrc⟩
    closed := fun v hv =>
      let ⟨a, ha, hcl⟩ := hinv.closed v (hclosed ▸ hv); ⟨a, ha.mono hx, hcl⟩
    unused0 := ⟨(hslotEq nbe.UNUSED).symm ▸ hinv.unused0.1, by rw [hGhan]; exact hinv.unused0.2⟩
    signatures := fun n sig hm => by
      obtain ⟨hp, ha⟩ := hinv.signatures n sig (hsig ▸ hm)
      exact ⟨fun i hi hb => hGloc ▸ hp i hi hb, ha⟩
    scopesValid := hscopesValid'
    scopesBound := hscopesBound'
    lastScopeValid := hlastScope'
    localsContextBound := fun c i hc => by
      rw [hGloc]
      exact hinv.localsContextBound c i (by omega)
  }

private theorem unused_val_zero : nbe.UNUSED.val = 0 := by
  unfold nbe.UNUSED; rfl

private theorem root_val_zero : nbe.ROOT.val = 0 := by
  unfold nbe.ROOT; rfl

private theorem root_frame_start : (Rd.EnvCore.ofNode rootEnvNode).frame_start = nbe.NONE := by
  simp [Rd.EnvCore.ofNode, frameWord, rootEnvNode, root_val_zero]

private theorem none_val_max : nbe.NONE.val = 4294967295 := by
  unfold nbe.NONE; decide

/-- Any `StorePostInit` store with `LevelArenaWF`, `NativeOK`, and `SignaturesOK`
satisfies `StoreInv W Ghost.init s env`. -/
theorem storeInv_of_post_init {W : World} {s : nbe.Store} {env : env.Environment}
    (hpost : StorePostInit s)
    (hpc : ∀ sl ∈ s.pruned_cache.slots.val, sl.pruned = nbe.ROOT ∧ sl.env = nbe.ROOT)
    (hlvl : LevelArenaWF s.u.levels)
    (hnat : NativeOK W ⟨s, env⟩)
    (hsig : SignaturesOK W Ghost.init ⟨s, env⟩) :
    StoreInv W Ghost.init s env := by
  let R : Rd := ⟨s, env⟩
  have hslot0 : R.slotVal 0#u32 = some .Unused := by
    simp [R, Rd.slotVal, hpost.vals]
  have hslotOnly : ∀ (v : nbe.V) (slot : nbe.Slot), s.vals.val[v.val]? = some slot →
      v.val = 0 ∧ slot = { val := .Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE } := by
    intro v slot hv
    rw [hpost.vals] at hv
    cases hv0 : v.val with
    | zero =>
      rw [hv0] at hv
      exact ⟨rfl, (Option.some.inj hv).symm⟩
    | succ k =>
      rw [hv0] at hv; simp at hv
  have hslotValOnly : ∀ (v : nbe.V) (val : nbe.Val), R.slotVal v = some val →
      v.val = 0 ∧ val = .Unused := by
    intro v val hv
    simp only [R, Rd.slotVal, Option.map_eq_some_iff] at hv
    obtain ⟨slot, hslot, rfl⟩ := hv
    obtain ⟨hv0, rfl⟩ := hslotOnly v slot hslot
    exact ⟨hv0, rfl⟩
  have henvOnly : ∀ (e : nbe.EnvId) (nd : nbe.EnvNode), s.envs.val[e.val]? = some nd →
      e.val = 0 ∧ nd = rootEnvNode := by
    intro e nd he
    rw [hpost.envs] at he
    cases he0 : e.val with
    | zero =>
      rw [he0] at he
      exact ⟨rfl, (Option.some.inj he).symm⟩
    | succ k =>
      rw [he0] at he; simp at he
  have henvAtOnly : ∀ (e : nbe.EnvId) (nd : Rd.EnvCore), R.envAt e = some nd →
      e.val = 0 ∧ nd = Rd.EnvCore.ofNode rootEnvNode := by
    intro e nd he
    simp only [R, Rd.envAt, Option.map_eq_some_iff] at he
    obtain ⟨raw, hraw, rfl⟩ := he
    obtain ⟨he0, rfl⟩ := henvOnly e raw hraw
    exact ⟨he0, rfl⟩
  have hcache : CacheOK W Ghost.init R := {
    propVal := fun hne => absurd hpost.empty.prop_val hne
    whnf := fun v slot hv hne => by
      obtain ⟨_, rfl⟩ := hslotOnly v slot hv
      exfalso; apply hne
      simp [nbe.Slot.whnfMemo]
    domain := fun v slot hv hne => by
      obtain ⟨_, rfl⟩ := hslotOnly v slot hv
      exfalso; apply hne
      simp [nbe.Slot.domainMemo]
    red := fun v slot hv hne _ => by
      obtain ⟨_, rfl⟩ := hslotOnly v slot hv
      exact absurd rfl hne
    props := fun v b hm => by rw [hpost.empty.props] at hm; cases hm
    eval := fun k v ht => absurd ht (hpost.empty.eval k v)
    consts := fun k v ht => absurd ht (hpost.empty.consts k v)
    types := fun v t hm => by rw [hpost.empty.types] at hm; cases hm
    checked := fun k t ht => absurd ht (hpost.empty.checked k t)
    infer := fun k e ht => absurd ht (hpost.empty.infer k e)
    constTypes := fun n l t hm => by rw [hpost.empty.const_types] at hm; cases hm
    unfolded := fun n l v hm => by rw [hpost.empty.unfolded] at hm; cases hm
    equal := fun idx tbl hget k u ht => by
      have hlen : s.equal.val.length = 2 := s.equal.property
      have hlt : idx < s.equal.val.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlt2 : idx < 2 := by omega
      have htbl : tbl = s.equal.val[idx]'hlt := by
        rw [List.getElem?_eq_getElem hlt] at hget
        exact (Option.some.inj hget).symm
      subst htbl
      match idx, hlt2 with
      | 0, _ => exact absurd ht (hpost.empty.equal0 k u)
      | 1, _ => exact absurd ht (hpost.empty.equal1 k u)
    insts := fun k v ht => absurd ht (hpost.empty.insts k v)
    sorts := hpost.sortTableOK
    sortsOrigin := fun k v ht => absurd ht (hpost.empty.sorts k v)
    vars := hpost.varsTableOK
    varsOrigin := fun k v ht => absurd ht (hpost.empty.vars k v)
    heads := hpost.headsTableOK
    headsOrigin := fun k v ht => absurd ht (hpost.empty.heads k v)
    literals := fun id v hm => by rw [hpost.empty.literals] at hm; cases hm
    literalsOrigin := fun e v hm => by rw [hpost.empty.literals] at hm; cases hm
    natIds := hpost.natIdsOK
    natIdsOrigin := fun b v hm => by rw [hpost.empty.nat_ids] at hm; cases hm
    listTables := hpost.listTablesOK
    imported := fun k r ht => absurd ht (hpost.empty.imported k r)
    constLists := fun k l ht => absurd ht (hpost.empty.const_lists k l)
    constSubstLists := fun k l ht => absurd ht (hpost.empty.const_subst_lists k l)
    substLevels := fun k r ht => absurd ht (hpost.empty.subst_levels k r)
    substLists := fun k r ht => absurd ht (hpost.empty.subst_lists k r)
    extended := fun e he => absurd he (hpost.empty.extended e)
    extendedOrigin := fun e he => absurd he (hpost.empty.extended e)
    envChain := fun e nd he _ hlen => by
      obtain ⟨_, rfl⟩ := henvAtOnly e nd he
      exact absurd rfl hlen
    substRoots := ⟨⟨Rd.EnvCore.ofNode rootEnvNode, by
        simp [R, Rd.envAt, hpost.envs, root_val_zero], root_frame_start, rfl, rfl⟩,
      fun idx sb hsb => by rw [hpost.substs] at hsb; simp at hsb⟩
    substRootsOrigin := ⟨rfl, fun _ _ _ => rfl⟩
    scopes := fun key sc hm => by rw [hpost.empty.scopes] at hm; cases hm
    keyEnv := {
      exactVars := fun e vars hm => by rw [hpost.empty.exact_vars] at hm; cases hm
      frameIds := fun f hf => absurd hf (hpost.empty.frame_ids f)
      pruned := ⟨fun env1 nd hget hne => by
          obtain ⟨_, rfl⟩ := henvOnly env1 nd hget
          exact absurd rfl hne,
        fun sl hsl => ⟨fun _ => (hpc sl hsl).2, fun hne => absurd (hpc sl hsl).1 hne⟩⟩
      sparseEnvs := fun sub vs c hm => by rw [hpost.empty.sparse_envs] at hm; cases hm
      sparseKeys := fun k e ht => absurd ht (hpost.empty.sparse_keys k e)
      sparseFrameParent := fun e nd he hfs => by
        obtain ⟨_, rfl⟩ := henvAtOnly e nd he
        exact absurd root_frame_start hfs
    }
    levelEqs := fun a b r hm => by rw [hpost.empty.level_eqs] at hm; cases hm
    substIds := fun k s1 ht => absurd ht (hpost.empty.subst_ids k s1)
    lists0 := by simp [R, hpost.lists]
    spines0 := by simp [R, hpost.spines]
  }
  refine {
    levels := hlvl
    clearable := hpost.clearable
    cache := hcache
    valsRead := fun v slot hv => by
      obtain ⟨hv0, rfl⟩ := hslotOnly v slot hv
      refine ⟨.unused, .unused ?_⟩
      simp [Rd.slotVal, hpost.vals, hv0]
    envsRead := ⟨fun e nd he => by
        obtain ⟨he0, rfl⟩ := henvAtOnly e nd he
        have hnd : R.envAt e = some (Rd.EnvCore.ofNode rootEnvNode) := by
          simp [R, Rd.envAt, hpost.envs, he0]
        exact ⟨⟨none, []⟩, .root hnd root_frame_start rfl (.inl ⟨rfl, rfl⟩)⟩,
      by rw [hpost.envs, none_val_max]; rfl⟩
    envOrigin := fun _ _ _ _ _ _ => fun _ _ => trivial
    valsClass := fun v h sp n ls c hv _ => by
      obtain ⟨_, hbad⟩ := hslotValOnly v _ hv; cases hbad
    closureOrigin := ⟨fun v d e1 b h => by
        rcases h with h | h <;> (obtain ⟨_, hbad⟩ := hslotValOnly v _ h; cases hbad),
      fun v d e1 b h => by
        (obtain ⟨_, hbad⟩ := hslotValOnly v _ h; cases hbad),
      ⟨fun v d e1 b h => by
        rcases h with h | h <;> (obtain ⟨_, hbad⟩ := hslotValOnly v _ h; cases hbad),
      fun v d e1 b h => by
        obtain ⟨_, hbad⟩ := hslotValOnly v _ h; cases hbad⟩⟩
    neuOrigin := fun v h sp vs hv _ => by
      obtain ⟨_, hbad⟩ := hslotValOnly v _ hv; cases hbad
    localHead := fun lid info hi => by rw [hpost.locals] at hi; simp at hi
    spinesPos := fun idx nd hget _ => by
      rw [hpost.spines] at hget
      cases idx with
      | zero => rfl
      | succ k => simp at hget
    localIds := fun ctx idx ty val v hm => by rw [hpost.empty.local_ids] at hm; cases hm
    localsBacked := fun c i l hgl => by cases hgl
    native := hnat
    rules := fun n rhs l v hm => by rw [hpost.empty.rules] at hm; cases hm
    valsStr := fun v e hv => by
      obtain ⟨_, hbad⟩ := hslotValOnly v _ hv; cases hbad
    constInfer := fun k e ht => absurd ht (hpost.empty.const_infer k e)
    closed := fun v hv => by rw [hpost.empty.closed] at hv; simp at hv
    unused0 := ⟨by simpa [R, Rd.slotVal, unused_val_zero] using hslot0, rfl⟩
    signatures := hsig
    scopesValid := fun key sc hm => by rw [hpost.empty.scopes] at hm; cases hm
    scopesBound := fun sc info h => by cases h
    lastScopeValid := fun hne => absurd hpost.empty.last_scope_id hne
    localsContextBound := fun _ _ _ => rfl
  }

private theorem store_default_pruned_cache {s : nbe.Store}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) : s.pruned_cache.slots.val = [] := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at h
  iterate 9 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pc, hpc, h⟩ := bind_eq_ok h
  iterate 42 obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.PrunedCache.Insts.CoreDefaultDefault.default at hpc
  obtain ⟨v, hv, hpc⟩ := bind_eq_ok hpc
  cases Result.ok_injective hpc
  simp [alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new] at hv ⊢
  cases hv; rfl

/-- The pruned cache of a default store has no slots pointing away from the root. -/
theorem store_default_pruned_root {s : nbe.Store}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    ∀ sl ∈ s.pruned_cache.slots.val, sl.pruned = nbe.ROOT ∧ sl.env = nbe.ROOT := fun sl hsl => by
  rw [store_default_pruned_cache h] at hsl; cases hsl

/-- `nbe.Store.default` establishes `StoreInv W Ghost.init s env`. -/
theorem store_default_inv {W : World} {s : nbe.Store} {env : env.Environment}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    StoreInv W Ghost.init s env ∧ s.context = 0#u32 ∧
      s.signatures.contents.entries = [] ∧ s.native.contents.entries = [] := by
  obtain ⟨hpost, hsig, hnat, _⟩ := store_default_spec h
  refine ⟨storeInv_of_post_init hpost (store_default_pruned_root h) (store_default_levels h)
    (fun n yes hm => by rw [hnat] at hm; cases hm)
    (fun n sig hm => by rw [hsig] at hm; cases hm),
    hpost.empty.context, hsig, hnat⟩

private theorem keep_verdicts_fields (s : nbe.Store) (k : nbe.Known) {out : nbe.Store}
    (h : nbe.Store.keep_verdicts_for s k = ok out) :
    ∃ vs, out = { s with native := vs, verdict_known := k } ∧
      (vs = s.native ∨ vs.contents.entries = []) := by
  classical
  rw [keep_verdicts_for_spec] at h
  by_cases same : s.verdict_known = k
  · simp only [same, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨s.native, by rw [← same], .inl rfl⟩
  · simp only [same, ↓reduceIte] at h
    obtain ⟨vs, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have clear := KernelModel.map_clear_spec s.native
    rw [hv, WP.spec_ok] at clear
    exact ⟨vs, rfl, .inr clear⟩

/-- A matching generation keeps the value-store ghost. The map entering a matching
head context supplies its guarded invariant regardless of the generation. -/
theorem store_for_context_inv {W : World} {G : Ghost} {s s' : nbe.Store} {env : env.Environment}
    {ctx : synthetic.Context}
    (hinv : (s.generation = none ∨ s.generation = some ctx.generation) →
      ∃ vs, StoreInv W G { s with native := vs } env)
    (hnat : synthetic.Context.impl.known ctx = ok s.verdict_known → NativeOK W ⟨s, env⟩)
    (h : nbe.Store.for_context s ctx = ok s') :
    ∃ G', StoreInv W G' s' env ∧ s'.generation = some ctx.generation ∧
      ((s.generation = none ∨ s.generation = some ctx.generation) →
        G' = G ∧ s'.context = s.context) ∧
      (∀ g, s.generation = some g → g ≠ ctx.generation →
        G' = Ghost.init ∧ s'.context = 0#u32 ∧ s'.signatures.contents.entries = []) := by
  obtain ⟨heads, base, vs, hh, kept, reset, keptMap, clearedMap, rfl⟩ := store_for_context_spec h
  have hn : NativeOK W ⟨{ base with native := vs, generation := some ctx.generation, verdict_known := heads }, env⟩ := by
    by_cases hk : s.verdict_known = heads
    · have hp := hnat (hk.symm ▸ hh)
      rw [keptMap hk]
      exact hp
    · have hc := clearedMap hk
      unfold std.collections.hash.map.HashMap.clear at hc
      cases Result.ok_injective hc
      intro _ _ hm
      cases hm
  by_cases retained : s.generation = none ∨ s.generation = some ctx.generation
  · obtain ⟨old, hs⟩ := hinv retained
    rw [kept retained] at hn ⊢
    refine ⟨G, hs.transport (hnat := hn) (by cases hs.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs.cache.scopes hs.scopesValid hs.scopesBound hs.lastScopeValid,
      rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro g hg hne
    rcases retained with he | he <;> rw [hg] at he
    · cases he
    · exact (hne (Option.some.inj he)).elim
  · cases hg : s.generation with
    | none => exact (retained (.inl hg)).elim
    | some g =>
      have hne : g ≠ ctx.generation := fun e => retained (.inr (e ▸ hg))
      obtain ⟨fresh, hf, rfl⟩ := reset g hg hne
      obtain ⟨hs, hzero, hsig, _⟩ := store_default_inv (W := W) (env := env) hf
      refine ⟨Ghost.init, hs.transport (hnat := hn) (by cases hs.clearable; constructor <;> assumption)
        (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs.cache.scopes hs.scopesValid hs.scopesBound hs.lastScopeValid,
        rfl, fun hc => (retained (hg ▸ hc)).elim, fun _ _ _ => ⟨rfl, hzero, hsig⟩⟩

/-- `nbe.Store.new_local_context` preserves `StoreInv` and `generation` while bumping `context`
by 1 and clearing `insts`. -/
theorem store_new_local_context_inv {W : World} {G : Ghost} {s s' : nbe.Store}
    {env : env.Environment}
    (hinv : StoreInv W G s env)
    (h : nbe.Store.new_local_context s = ok s') :
    StoreInv W G s' env ∧ s'.context.val = s.context.val + 1 ∧ s'.generation = s.generation := by
  obtain ⟨hcl', hinsts', hctx', _, _, _, _⟩ := store_new_local_context_spec hinv.clearable h
  unfold nbe.Store.new_local_context at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨hinv.transport hcl' (fun k v ht => absurd ht (hinsts' k v))
    rfl rfl (fun _ _ h => h) hinv.cache.scopes hinv.scopesValid hinv.scopesBound hinv.lastScopeValid
    (by dsimp only at hctx' ⊢; omega),
    hctx', rfl⟩

/-! ### 3. Scope-Key Equality & `Engine::new` Invariant Preservation -/

private theorem vec_u32_eq_spec (v1 v2 : alloc.vec.Vec U32) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v1 v2 =
      ok (@decide (v1 = v2) (Classical.propDecidable _)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  have hall : ∀ (xs ys : List U32), xs.length = ys.length →
      List.allM (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.eq x0 x1)
        (xs.zip ys) = ok (@decide (xs = ys) (Classical.propDecidable _)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen
      cases ys with
      | nil => simp [Pure.pure]
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro ys hlen
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM_cons]
        change (core.cmp.PartialEqU32.eq x y >>= fun b =>
          if b = true then List.allM (fun p => core.cmp.PartialEqU32.eq p.1 p.2) (xs.zip ys)
          else ok false) = _
        have hu : core.cmp.PartialEqU32.eq x y = ok (decide (x = y)) := rfl
        rw [hu]
        by_cases hxy : x = y
        · subst hxy
          simp only [decide_true]
          trans List.allM (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.eq x0 x1) (xs.zip ys)
          · simp
          · rw [ih ys (by simpa using hlen)]
            by_cases htl : xs = ys <;> simp [htl]
        · simp [hxy]
  by_cases hlen : v1.val.length = v2.val.length
  · simp only [hlen, ↓reduceIte]
    rw [hall v1.val v2.val hlen]
    by_cases hval : v1.val = v2.val
    · have hv : v1 = v2 := by
        cases v1; cases v2; congr 1; exact Slice.ext _ _ hval
      simp [hv]
    · have hv : v1 ≠ v2 := fun h => hval (congrArg (fun x => x.val) h)
      simp [hval, hv]
  · simp only [hlen, ↓reduceIte]
    have hv : v1 ≠ v2 := fun h => hlen (by rw [h])
    simp [hv]

private theorem eq_spec_scope_key :
    KernelModel.EqSpec (TupleVUT.Insts.CoreCmpEq
      (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU32)
      Bool.Insts.CoreCmpEq Bool.Insts.CoreCmpEq) := by
  intro ⟨v1, b1, p1⟩ ⟨v2, b2, p2⟩
  dsimp only [TupleVUT.Insts.CoreCmpEq, TupleVUT.Insts.CoreCmpPartialEqTupleVUT,
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq,
    alloc.vec.Vec.Insts.CoreCmpEq, core.cmp.PartialEqVec,
    Bool.Insts.CoreCmpEq, core.cmp.PartialEqBool]
  rw [vec_u32_eq_spec v1 v2]
  by_cases hv : v1 = v2
  · subst hv
    cases b1 <;> cases b2 <;> cases p1 <;> cases p2 <;>
      simp [core.cmp.impls.PartialEqBool.eq]
  · simp [hv]

private theorem vec_clone_u32_eq {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v') : v' = v := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  cases v; congr 1; exact hsp.symm

private theorem vec_extend_from_slice_u32 {v v' : alloc.vec.Vec U32} {s : Slice U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s = ok v') :
    v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hsEq : s'.val = s.val := by
      have haux : ∀ (xs : List U32) (ys : { l : List U32 // l.length = xs.length }),
          List.clone core.clone.CloneU32.clone xs = ok ys → ys.val = xs := by
        intro xs
        induction xs with
        | nil => intro ys h0; unfold List.clone at h0; cases Result.ok_injective h0; rfl
        | cons x xs ih =>
          intro ys h0
          unfold List.clone at h0
          obtain ⟨⟨l, hl⟩, htl, h0⟩ := bind_eq_ok h0
          obtain ⟨a', ha', h0⟩ := bind_eq_ok h0
          cases Result.ok_injective ha'
          cases Result.ok_injective h0
          exact congrArg (x :: ·) (ih ⟨l, hl⟩ htl)
      exact haux s.val s' hs'
    rw [alloc.vec.Vec.from_val, hsEq]
  · simp at h

private theorem nbe_id_lt_stuck {len : Usize} {i : U32} (h : nbe.id len = ok i) :
    i.val = len.val ∧ i.val < 4294967294 := by
  have hval := (Layered.Nbe.nbe_id_spec h).1
  unfold nbe.id at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp at h
  | Ok j =>
    rw [nbe_stuck_eq] at h
    simp only [bind_ok] at h
    unfold massert at h
    split at h
    · rename_i hlt
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hval, by change i.val < STUCK_VAL.val at hlt; exact hlt⟩
    · simp at h

/-- Updating only `G.scopes` at a fresh scope ID extends `Ghost` monotonically and preserves
all `StoreInv` fields. -/
private theorem storeInv_insert_scope {W : World} {G : Ghost} {s : nbe.Store} {env : env.Environment}
    {hm : std.collections.hash.map.HashMap (alloc.vec.Vec U32 × Bool × Bool) U32
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {v3 : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {next : U32}
    (hinv : StoreInv W G s env)
    (hnextVal : next.val = s.scopes.contents.entries.length + 1)
    (hnextNe0 : next ≠ 0#u32) (hnextNeAny : next ≠ nbe.ANY_SCOPE)
    (hhm : ∀ k sc, (k, sc) ∈ hm.contents.entries →
      (k, sc) ∈ s.scopes.contents.entries ∨
      (k.1.val = v3.val ∧ k.2.1 = unsafe_ ∧ k.2.2 = partial_ ∧ sc = next))
    (hhmLen : s.scopes.contents.entries.length + 1 ≤ hm.contents.entries.length) :
    let G' : Ghost :=
      { G with scopes := fun k => if k = next.val then some ⟨v3.val, unsafe_, partial_⟩ else G.scopes k }
    let s' : nbe.Store := { s with scopes := hm, last_scope := (v3, unsafe_, partial_, next) }
    StoreInv W G' s' env ∧ G'.scopes next.val = some ⟨v3.val, unsafe_, partial_⟩ := by
  intro G' s'
  have hscMono : ∀ sc info, G.scopes sc = some info → G'.scopes sc = some info := by
    intro sc info hsc
    have hle := hinv.scopesBound sc info hsc
    have hne : sc ≠ next.val := by omega
    simp [G', hne, hsc]
  refine ⟨hinv.transport (by cases hinv.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl hscMono
    (fun key sc hmem => by
      rcases hhm key sc hmem with hold | ⟨hv3, hu, hp, rfl⟩
      · exact hscMono sc.val _ (hinv.cache.scopes key sc hold)
      · simp [G', hv3, hu, hp])
    (fun key sc hmem => by
      rcases hhm key sc hmem with hold | ⟨_, _, _, rfl⟩
      · exact hinv.scopesValid key sc hold
      · exact ⟨hnextNe0, hnextNeAny⟩)
    (fun sc info hsc => by
      dsimp only [G'] at hsc
      split at hsc
      · rename_i heq
        change sc ≤ hm.contents.entries.length
        omega
      · have hle := hinv.scopesBound sc info hsc
        change sc ≤ hm.contents.entries.length
        omega)
    (fun _ => ⟨hnextNeAny, by simp [G', s']⟩),
    by simp [G']⟩

private theorem storeInv_scope_entry {W G} {s : nbe.Store} {env : env.Environment}
    {params v3 : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {next scope2 : U32}
    {ent entry_back or_ins_back} (hinv : StoreInv W G s env)
    (hv3Val : v3.val = params.val)
    (hnextVal : next.val = s.scopes.contents.entries.length + 1)
    (hnextNe0 : next ≠ 0#u32) (hnextNeAny : next ≠ nbe.ANY_SCOPE)
    (hent : std.collections.hash.map.HashMap.entry (TupleVUT.Insts.CoreCmpEq
      (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU32)
      Bool.Insts.CoreCmpEq Bool.Insts.CoreCmpEq)
      (TupleTBC.Insts.CoreHashHash (alloc.vec.Vec.Insts.CoreHashHash
      alloc.alloc.Global U32.Insts.CoreHashHash) Bool.Insts.CoreHashHash Bool.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      s.scopes (params, unsafe_, partial_) = ok (ent, entry_back))
    (hor : std.collections.hash.map.Entry.or_insert ent next = ok (scope2, or_ins_back)) :
    ∃ G', StoreInv W G' { s with scopes := entry_back (or_ins_back scope2), last_scope := (v3, unsafe_, partial_, scope2) } env ∧
      G'.locals = G.locals ∧ scope2 ≠ 0#u32 ∧ scope2 ≠ nbe.ANY_SCOPE ∧
      G'.scopes scope2.val = some ⟨params.val, unsafe_, partial_⟩ := by
  unfold std.collections.hash.map.HashMap.entry at hent
  rw [KernelModel.search_identity _ eq_spec_scope_key s.scopes.contents (params, unsafe_, partial_)] at hent
  simp only [bind_ok] at hent
  split at hent
  · rename_i stored sc hfind
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hent)
    unfold std.collections.hash.map.Entry.or_insert at hor
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hor)
    have hpMem : (stored, sc) ∈ s.scopes.contents.entries := List.mem_of_find?_eq_some hfind
    have hpKey : stored = (params, unsafe_, partial_) := by
      have := List.find?_some hfind
      simpa using this
    have hscG := hinv.cache.scopes stored sc hpMem
    rw [hpKey] at hscG
    obtain ⟨hne0, hneAny⟩ := hinv.scopesValid stored sc hpMem
    let hm' : std.collections.hash.map.HashMap (alloc.vec.Vec U32 × Bool × Bool) U32
        rustc_hash.FxBuildHasher alloc.alloc.Global :=
      ⟨KernelModel.updateValue s.scopes.contents stored sc,
        by simpa [KernelModel.updateValue] using s.scopes.sizeBound⟩
    have hhmSub : ∀ key sc', (key, sc') ∈ hm'.contents.entries →
        (key, sc') ∈ s.scopes.contents.entries ∨
        (key = stored ∧ sc' = sc) := by
      intro key sc' hmem
      simp only [hm', KernelModel.updateValue, List.mem_map] at hmem
      obtain ⟨q, hq, hqEq⟩ := hmem
      by_cases hqk : q.1 = stored
      · simp only [hqk, ↓reduceIte] at hqEq
        cases hqEq
        exact .inr ⟨rfl, rfl⟩
      · simp only [hqk, ↓reduceIte] at hqEq
        cases hqEq
        exact .inl hq
    have hhmLen : hm'.contents.entries.length = s.scopes.contents.entries.length := by
      simp [hm', KernelModel.updateValue]
    have hsinv' : StoreInv W G { s with scopes := hm', last_scope := (v3, unsafe_, partial_, sc) } env :=
      hinv.transport (by cases hinv.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl (fun _ _ h => h)
        (fun key sc' hmem => by
          rcases hhmSub key sc' hmem with hold | ⟨rfl, rfl⟩
          · exact hinv.cache.scopes key sc' hold
          · exact hinv.cache.scopes key sc' hpMem)
        (fun key sc' hmem => by
          rcases hhmSub key sc' hmem with hold | ⟨rfl, rfl⟩
          · exact hinv.scopesValid key sc' hold
          · exact ⟨hne0, hneAny⟩)
        (fun sc' info hsc => by
          change sc' ≤ hm'.contents.entries.length
          rw [hhmLen]; exact hinv.scopesBound sc' info hsc)
        (fun _ => ⟨hneAny, by simpa [hv3Val] using hscG⟩)
    exact ⟨G, hsinv', rfl, hne0, hneAny, hscG⟩
  · rename_i hfind
    split at hent
    · rename_i hsz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hent)
      unfold std.collections.hash.map.Entry.or_insert at hor
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hor)
      let hm' : std.collections.hash.map.HashMap (alloc.vec.Vec U32 × Bool × Bool) U32
          rustc_hash.FxBuildHasher alloc.alloc.Global :=
        ⟨s.scopes.contents.put (params, unsafe_, partial_) next,
          Nat.le_trans (KernelModel.FiniteMap.put_length_le _ _ _) hsz⟩
      have hhmMem : ∀ k sc, (k, sc) ∈ hm'.contents.entries →
          (k, sc) ∈ s.scopes.contents.entries ∨
          (k.1.val = v3.val ∧ k.2.1 = unsafe_ ∧ k.2.2 = partial_ ∧ sc = next) := by
        intro k sc hmem
        simp only [hm', KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase,
          List.mem_cons, Prod.mk.injEq, List.mem_filter] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨hq, _⟩
        · exact .inr ⟨hv3Val.symm, rfl, rfl, rfl⟩
        · exact .inl hq
      have hnotMem : ∀ q ∈ s.scopes.contents.entries, q.1 ≠ (params, unsafe_, partial_) := by
        intro q hq heq
        have hsome := List.find?_eq_none.mp hfind q hq
        exact hsome (by simp [heq])
      have hhmLen : s.scopes.contents.entries.length + 1 ≤ hm'.contents.entries.length := by
        simp only [hm', KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.length_cons]
        rw [List.filter_eq_self.mpr (fun q hq => by simp [hnotMem q hq])]
      obtain ⟨hsinv', hsc'⟩ := storeInv_insert_scope hinv hnextVal hnextNe0 hnextNeAny hhmMem hhmLen
      refine ⟨_, hsinv', rfl, hnextNe0, hnextNeAny, ?_⟩
      simp [hv3Val]
    · simp at hent

/-- Constructing an `nbe.Engine` via `Engine::new` over any valid `StoreInv W G s env` yields
`Inv W G' Δ` for the engine and for every engine that replaces its terms and its local context,
given the static `WorldMatches` of that engine and that the store's context has no materialized
locals (and preserves `StoreInv W G' en.s env`). -/
theorem engine_new_of_store_inv_grown {cfg : limits.Config} {W : World} {G : Ghost}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (hinv : StoreInv W G s env)
    (hnew : nbe.Engine.new cfg t frozen env context s params unsafe_ partial_ = ok en) :
    ∃ G',
      let Δ : Ctx :=
        { depth := 0
          context := en.s.context.val
          params := params.val
          scope := en.scope.val
          unsafe_ := unsafe_
          partial_ := partial_
          locals := G.locals en.s.context.val }
      (∀ (t' : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32))
          (lb : alloc.vec.Vec (U32 × U32)),
        (∀ (lid : Nat) (l : LocalCode), G.locals en.s.context.val lid = some l →
          ∃ tyExpr, lv.val[l.index]? = some (tyExpr, l.value) ∧
            Evidence W G.locals (.dependent en.s.context.val) (.eval CEnv.empty tyExpr l.ty)) →
        WorldMatches W { en with t := t', locals := lv, local_binders := lb } →
        Inv W G' Δ { en with t := t', locals := lv, local_binders := lb }) ∧
      StoreInv W G' en.s env ∧
      G'.locals = G.locals ∧
      en.s.context = s.context ∧
      en.d = 0#u32 := by
  unfold nbe.Engine.new at hnew
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at hnew
  dsimp only at hnew
  obtain ⟨s1, hs1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨⟨frozen1, env2, context1, s2, scope1⟩, hs2, hnew⟩ := bind_eq_ok hnew
  obtain ⟨known, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s3, hk, hnew⟩ := bind_eq_ok hnew
  obtain ⟨vs, rfl, hvs⟩ := keep_verdicts_fields s2 known hk
  simp only [lift, bind_ok] at hnew
  obtain ⟨s5, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s7, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨o, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨o1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨adm, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨t1, ht1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, evalTable, hnew⟩ := bind_eq_ok hnew
  obtain ⟨bud, _, hnew⟩ := bind_eq_ok hnew
  iterate 2 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, closures, hnew⟩ := bind_eq_ok hnew
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at closures
  obtain ⟨_, _, closures⟩ := bind_eq_ok closures
  cases Result.ok_injective closures
  cases Result.ok_injective hnew
  -- Analyze the `s1` fast-path check on `last_scope`
  have hs1Spec : ∀ r, s1 = .inr r →
      r = (frozen, env, context, s, scope) ∧
      scope ≠ 0#u32 ∧ b = unsafe_ ∧ b1 = partial_ ∧ v = params := by
    intro r hr
    by_cases hsc0 : scope ≠ 0#u32
    · have hbn : (scope != 0#u32) = true := bne_iff_ne.mpr hsc0
      simp only [hbn, ↓reduceIte] at hs1
      obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
      by_cases hb : b = unsafe_
      · subst hb
        simp only [↓reduceIte] at hs2'
        obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
        by_cases hb1 : b1 = partial_
        · subst hb1
          simp only [↓reduceIte] at hs3'
          obtain ⟨b2, hb2, hs3'⟩ := bind_eq_ok hs3'
          rw [vec_u32_eq_spec v params] at hb2
          have hb2' := Result.ok_injective hb2
          by_cases hv : v = params
          · subst hv
            simp only [decide_true] at hb2'
            subst hb2'
            simp only [↓reduceIte] at hs3'
            cases Result.ok_injective hs3'
            cases Result.ok_injective hs2'
            cases Result.ok_injective hs1
            cases hr
            exact ⟨rfl, hsc0, rfl, rfl, rfl⟩
          · simp only [hv, decide_false] at hb2'
            subst hb2'
            simp only [Bool.false_eq_true, ↓reduceIte] at hs3'
            cases Result.ok_injective hs3'
            cases Result.ok_injective hs2'
            cases Result.ok_injective hs1
            cases hr
        · simp only [hb1, ↓reduceIte] at hs3'
          cases Result.ok_injective hs3'
          cases Result.ok_injective hs2'
          cases Result.ok_injective hs1
          cases hr
      · simp only [hb, ↓reduceIte] at hs2'
        cases Result.ok_injective hs2'
        cases Result.ok_injective hs1
        cases hr
    · have hbn : (scope != 0#u32) = false := by
        simp [Classical.not_not.mp hsc0]
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      cases hr
  -- Establish `(G', StoreInv W G' s2 env, scope1 ≠ 0, scope1 ≠ ANY_SCOPE, G'.scopes scope1, ...)`
  have hStore : ∃ G',
      env2 = env ∧
      s2.context = s.context ∧
      StoreInv W G' s2 env ∧
      G'.locals = G.locals ∧
      scope1 ≠ 0#u32 ∧
      scope1 ≠ nbe.ANY_SCOPE ∧
      G'.scopes scope1.val = some ⟨params.val, unsafe_, partial_⟩ := by
    cases hs1C : s1 with
    | inr r =>
      rw [hs1C] at hs2
      obtain ⟨rfl, hsc0, hb, hb1, hv⟩ := hs1Spec r hs1C
      obtain ⟨_, rfl, _, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      have hlv : s.last_scope.2.2.2 ≠ 0#u32 := by rw [hls]; exact hsc0
      obtain ⟨hneAny, hgs⟩ := hinv.lastScopeValid hlv
      rw [hls] at hneAny hgs
      dsimp only at hneAny hgs
      rw [hv, hb, hb1] at hgs
      exact ⟨G, rfl, rfl, hinv, rfl, hsc0, hneAny, hgs⟩
    | inl u0 =>
      rw [hs1C] at hs2
      obtain ⟨len, hlen, hs2⟩ := bind_eq_ok hs2
      obtain ⟨i1, hi1, hs2⟩ := bind_eq_ok hs2
      obtain ⟨next, hnext, hs2⟩ := bind_eq_ok hs2
      obtain ⟨v1, hv1, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨ent, entry_back⟩, hent, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨scope2, or_ins_back⟩, hor, hs2⟩ := bind_eq_ok hs2
      obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
      obtain ⟨v3, hv3, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, rfl, _, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      have hv1Eq : v1 = params := vec_clone_u32_eq hv1
      subst v1
      have hv2Empty : v2.val = [] := by
        unfold alloc.vec.Vec.clear at hv2
        cases Result.ok_injective hv2
        simp [alloc.vec.Vec.new]
      have hv3Val : v3.val = params.val := by
        have h := vec_extend_from_slice_u32 hv3
        simpa [hv2Empty, alloc.vec.Vec.deref] using h
      have hlenVal : len.val = s.scopes.contents.entries.length := by
        unfold std.collections.hash.map.HashMap.len at hlen
        cases Result.ok_injective hlen; rfl
      obtain ⟨hi1Val, hi1Lt⟩ := nbe_id_lt_stuck hi1
      have hnextVal : next.val = s.scopes.contents.entries.length + 1 := by
        have h := u32_wrapping_add_val i1 1#u32 (by
          change i1.val + 1 < 2 ^ 32
          omega)
        rw [← Result.ok_injective hnext]
        change (i1.wrapping_add 1#u32).val = _
        change (i1.wrapping_add 1#u32).val = i1.val + 1 at h
        omega
      have hnextNe0 : next ≠ 0#u32 := fun hc => by
        have : next.val = 0 := congrArg (fun x => x.val) hc
        omega
      have hnextNeAny : next ≠ nbe.ANY_SCOPE := fun hc => by
        have h1 : next.val = nbe.ANY_SCOPE.val := congrArg (fun x => x.val) hc
        have h2 : nbe.ANY_SCOPE.val = 4294967295 := by unfold nbe.ANY_SCOPE; decide
        omega
      obtain ⟨G', hstore, hrest⟩ :=
        storeInv_scope_entry hinv hv3Val hnextVal hnextNe0 hnextNeAny hent hor
      exact ⟨G', rfl, rfl, hstore, hrest⟩
  obtain ⟨G', rfl, hctxEq, hsinv2, hGloc, hscNe0, hscNeAny, hscEntry⟩ := hStore
  have hnative : NativeOK W ⟨{ s2 with native := vs, verdict_known := known }, env2⟩ := by
    rcases hvs with rfl | empty
    · exact hsinv2.native
    · intro n yes hm
      change (n, yes) ∈ vs.contents.entries at hm
      rw [empty] at hm
      cases hm
  have selected : StoreInv W G' { s2 with native := vs, verdict_known := known } env2 :=
    hsinv2.transport (hnat := hnative) (by cases hsinv2.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) hsinv2.cache.scopes hsinv2.scopesValid
      hsinv2.scopesBound hsinv2.lastScopeValid
  have ht1Clear : TableClearable t1 := TableClearable.default ht1
  have ht1Empty : ∀ k v, ¬ TableHas t1 k v := table_default_empty ht1
  refine ⟨G', fun t' lv lb hfresh hw => ?_, selected, hGloc, hctxEq, rfl⟩
  refine {
    world := hw
    intern := fun _ h => nomatch h
    binders := by intro k v h; change (k, v) ∈ ([] : List (BinderKey × nbe.V)) at h; cases h
    reverseKeys := fun _ h => nomatch h
    levels := selected.levels
    clearable := selected.clearable
    localEvalClearable := TableClearable.default evalTable
    cache := selected.cache
    valsRead := selected.valsRead
    envsRead := selected.envsRead
    envOrigin := selected.envOrigin
    valsClass := selected.valsClass
    closureOrigin := selected.closureOrigin
    neuOrigin := selected.neuOrigin
    localHead := selected.localHead
    frame := {
      context := rfl
      params := rfl
      scope := rfl
      unsafe_ := rfl
      scopeEntry := hscEntry
      scopeNeZero := hscNe0
      scopeNeAny := hscNeAny
    }
    localEval := fun k v ht => absurd ht (table_default_empty evalTable k v)
    trialEvals := fun entry hm => by simp [alloc.vec.Vec.new] at hm
    spinesPos := selected.spinesPos
    extra := {
      localIds := selected.localIds
      localsBacked := selected.localsBacked
      localValues := fun i v hget => by simp [alloc.vec.Vec.new] at hget
      openLocals := fun lid l hgl => by
        rw [hGloc] at hgl ⊢
        exact hfresh lid l hgl
      native := selected.native
      rules := selected.rules
      strSupported := fun h => by cases h
      valsStr := selected.valsStr
      localInferClearable := ht1Clear
      localInfer := fun k v ht => absurd ht (ht1Empty k v)
      constInfer := selected.constInfer
      closed := selected.closed
      unused0 := selected.unused0
      signatures := selected.signatures
      scopeStore := ⟨selected.scopesValid, selected.scopesBound, selected.lastScopeValid,
        selected.localsContextBound⟩
    }
  }

/-- The store slice of the engine invariant. -/
theorem Inv.toStoreInv {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (h : Inv W G Δ en) :
    StoreInv W G en.s en.env where
  levels := h.levels
  clearable := h.clearable
  cache := h.cache
  valsRead := h.valsRead
  envsRead := h.envsRead
  envOrigin := h.envOrigin
  valsClass := h.valsClass
  closureOrigin := h.closureOrigin
  neuOrigin := h.neuOrigin
  localHead := h.localHead
  spinesPos := h.spinesPos
  localIds := h.extra.localIds
  localsBacked := h.extra.localsBacked
  native := h.extra.native
  rules := h.extra.rules
  valsStr := h.extra.valsStr
  constInfer := h.extra.constInfer
  closed := h.extra.closed
  unused0 := h.extra.unused0
  signatures := h.extra.signatures
  scopesValid := h.extra.scopeStore.scopesValid
  scopesBound := h.extra.scopeStore.scopesBound
  lastScopeValid := h.extra.scopeStore.lastScopeValid
  localsContextBound := h.extra.scopeStore.localsContextBound


/-- `nbe.Engine.new` preserves the underlying store's `generation` tag verbatim. -/
theorem engine_new_same_generation {cfg : limits.Config}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (hnew : nbe.Engine.new cfg t frozen env context s params unsafe_ partial_ = ok en) :
    en.s.generation = s.generation := by
  unfold nbe.Engine.new at hnew
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at hnew; dsimp only at hnew
  obtain ⟨s1', hs1', hnew⟩ := bind_eq_ok hnew
  obtain ⟨⟨_, _, _, s2', _⟩, hs2', hnew⟩ := bind_eq_ok hnew
  obtain ⟨known, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, hk, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, rfl, _⟩ := keep_verdicts_fields s2' known hk
  simp only [lift, bind_ok] at hnew
  iterate 11 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  cases hs1C : s1' with
  | inr r =>
    rw [hs1C] at hs2'
    cases Result.ok_injective hs2'
    by_cases hsc0 : scope ≠ 0#u32
    · have hbn : (scope != 0#u32) = true := bne_iff_ne.mpr hsc0
      simp only [hbn, ↓reduceIte] at hs1'
      obtain ⟨s2a, hs2a, hs1'⟩ := bind_eq_ok hs1'
      split at hs2a
      · obtain ⟨s3a, hs3a, hs2a⟩ := bind_eq_ok hs2a
        split at hs3a
        · obtain ⟨b2, _, hs3a⟩ := bind_eq_ok hs3a
          split at hs3a
          · cases Result.ok_injective hs3a; cases Result.ok_injective hs2a
            cases Result.ok_injective hs1'; cases hs1C; rfl
          · cases Result.ok_injective hs3a; cases Result.ok_injective hs2a
            cases Result.ok_injective hs1'; cases hs1C
        · cases Result.ok_injective hs3a; cases Result.ok_injective hs2a
          cases Result.ok_injective hs1'; cases hs1C
      · cases Result.ok_injective hs2a; cases Result.ok_injective hs1'; cases hs1C
    · have hbn : (scope != 0#u32) = false := by simp [Classical.not_not.mp hsc0]
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hs1'
      cases Result.ok_injective hs1'; cases hs1C
  | inl _ =>
    rw [hs1C] at hs2'
    iterate 8 obtain ⟨_, _, hs2'⟩ := bind_eq_ok hs2'
    obtain ⟨_, _, _, _, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hs2')
    rfl

/-- `engine_new_of_store_inv_grown` for the constructed engine itself. -/
theorem engine_new_of_store_inv {cfg : limits.Config} {W : World} {G : Ghost}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (hinv : StoreInv W G s env) (hfresh : ∀ lid, G.locals s.context.val lid = none)
    (hnew : nbe.Engine.new cfg t frozen env context s params unsafe_ partial_ = ok en)
    (hw : WorldMatches W en) :
    ∃ G',
      let Δ : Ctx :=
        { depth := 0
          context := en.s.context.val
          params := params.val
          scope := en.scope.val
          unsafe_ := unsafe_
          partial_ := partial_
          locals := G.locals en.s.context.val }
      Inv W G' Δ en ∧
      StoreInv W G' en.s env ∧
      G'.locals = G.locals ∧
      en.s.context = s.context ∧
      en.d = 0#u32 := by
  obtain ⟨G', hgrown, hsinv, hGloc, hctx, hd⟩ := engine_new_of_store_inv_grown hinv hnew
  exact ⟨G', hgrown en.t en.locals en.local_binders (fun lid l hgl => by rw [hctx, hfresh lid] at hgl; cases hgl) hw,
    hsinv,
    hGloc, hctx, hd⟩

/-! ### 4. Direct Initial-Engine Corollaries (`Store::default` and `Store::for_context`) -/

/-- Fresh `Engine::new` over `Store::default` inhabits `Inv W G Δ en` with `Δ.context = 0`,
empty `Δ.locals`, `FrameCurrent Δ G.locals`, and `en.d = 0`. -/
theorem engine_new_default_inv {cfg : limits.Config} {W : World}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (hdef : nbe.Store.Insts.CoreDefaultDefault.default = ok s)
    (hnew : nbe.Engine.new cfg t frozen env context s params unsafe_ partial_ = ok en)
    (hw : WorldMatches W en) :
    ∃ G Δ,
      Inv W G Δ en ∧
      StoreInv W G en.s env ∧
      FrameCurrent Δ G.locals ∧
      Δ.depth = 0 ∧
      Δ.context = 0 ∧
      Δ.params = params.val ∧
      Δ.scope = en.scope.val ∧
      Δ.unsafe_ = unsafe_ ∧
      Δ.partial_ = partial_ ∧
      Δ.locals = (fun _ => none) ∧
      en.d = 0#u32 := by
  obtain ⟨hsinv, hctx0, _, _⟩ := store_default_inv (W := W) (env := env) hdef
  obtain ⟨G', hinv, hsinv', hGloc, hctxEq, hd0⟩ := engine_new_of_store_inv hsinv (fun _ => rfl) hnew hw
  refine ⟨G', _, hinv, hsinv', fun _ => by rw [hGloc],
    rfl, by rw [hctxEq, hctx0]; rfl, rfl, rfl, rfl, rfl, rfl, hd0⟩

/-- Full `Store::for_context` → `Store::new_local_context` → `Engine::new` pipeline
(matching `parse.rs` + `Checker::with_safety`) inhabits `Inv W G' Δ en` with
`FrameCurrent Δ G'.locals`, preserving `StoreInv W G' en.s env` on retention and resetting
cleanly on generation mismatch without requiring `StoreInv W G s0 env`. -/
theorem engine_new_for_context_inv {cfg : limits.Config} {W : World} {G : Ghost}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s0 s1 s2 : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (hinv0 : (s0.generation = none ∨ s0.generation = some context.generation) →
      ∃ vs, StoreInv W G { s0 with native := vs } env)
    (hnat : synthetic.Context.impl.known context = ok s0.verdict_known → NativeOK W ⟨s0, env⟩)
    (hfc : nbe.Store.for_context s0 context = ok s1)
    (hnlc : nbe.Store.new_local_context s1 = ok s2)
    (hnew : nbe.Engine.new cfg t frozen env context s2 params unsafe_ partial_ = ok en)
    (hw : WorldMatches W en) :
    ∃ G' Δ,
      Inv W G' Δ en ∧
      StoreInv W G' en.s env ∧
      FrameCurrent Δ G'.locals ∧
      en.s.generation = some context.generation ∧
      Δ.depth = 0 ∧
      Δ.params = params.val ∧
      Δ.scope = en.scope.val ∧
      Δ.unsafe_ = unsafe_ ∧
      Δ.partial_ = partial_ ∧
      Δ.locals = (fun _ => none) ∧
      en.d = 0#u32 := by
  obtain ⟨G1, hinv1, hgen1, _, _⟩ := store_for_context_inv hinv0 hnat hfc
  obtain ⟨hinv2, hctx2, hgen2⟩ := store_new_local_context_inv hinv1 hnlc
  rw [hgen1] at hgen2
  obtain ⟨G', hinv, hsinv', hGloc, hctxEq, hd0⟩ := engine_new_of_store_inv hinv2
    (fun i => hinv1.localsContextBound s2.context.val i (by rw [hctx2]; omega)) hnew hw
  have hlocNone : G1.locals en.s.context.val = (fun _ => none) := by
    funext i
    have hgt : s1.context.val < en.s.context.val := by rw [hctxEq]; omega
    exact hinv1.localsContextBound en.s.context.val i hgt
  have hcur : FrameCurrent
      { depth := 0, params := params.val, scope := en.scope.val,
        unsafe_ := unsafe_, partial_ := partial_,
        locals := G1.locals en.s.context.val, context := en.s.context.val } G'.locals :=
    fun _ => by rw [hGloc]
  have hgenEn : en.s.generation = some context.generation :=
    (engine_new_same_generation hnew).trans hgen2
  exact ⟨G', _, hinv, hsinv', hcur, hgenEn, rfl, rfl, rfl, rfl, rfl, hlocNone, hd0⟩


end Layered.Nbe.Physical
