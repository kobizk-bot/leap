import Layered.Check.HasOcc
import Layered.Check.Instantiate
import Layered.Check.QuoteMotive
import Layered.Nbe.Physical.InvBatchD
import LeapRefinement.Models.Host

/-!
# Level Checks of Query Results

`parse::query::check_levels` (`parse/query.rs:90-132`) walks a query's result and checks every `Sort` level
and every constant's universe argument with `Universes::level_allowed` against the checker's parameters. An
accepted walk over a well-formed store certifies `TermLevelsIn` of the result in the checker's world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Leap.Refinement.Models Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Every in-range handle of a well-formed level arena matches itself as a source level of the world
reading that arena. -/
theorem lvlMatchesSrc_self {en : nbe.Engine} (hw : LevelArenaWF en.t.u.levels) :
    ∀ (n : Nat) (l : U32), l.val = n → l.val < arenaLen en.t.u.levels →
      LvlMatchesSrc (engineWorld en) en.t.u.levels l l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hlt
    obtain ⟨node, hnode⟩ : ∃ node, arenaCell en.t.u.levels l.val = some node := by
      exact hw.mem.cells _ (by omega)
    have hsrc : (engineWorld en).srcLevel l = some node := hnode
    have hear := hw.earlier _ _ hnode
    cases node with
    | Zero => exact .zero hnode hsrc
    | Param p => exact .param hnode hsrc
    | Succ a =>
      have ha : a.val < l.val := hear
      exact .succ hnode hsrc (ih a.val (by omega) a rfl (by omega))
    | Max a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      exact .max hnode hsrc (ih a.val (by omega) a rfl (by omega)) (ih b.val (by omega) b rfl (by omega))
    | IMax a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      exact .imax hnode hsrc (ih a.val (by omega) a rfl (by omega)) (ih b.val (by omega) b rfl (by omega))

/-- `Universes::level_allowed` accepting an in-range level certifies that its source tree uses only the
given parameters. -/
theorem level_allowed_usesOnly {en : nbe.Engine} {l : U32} {ps : alloc.vec.Vec U32}
    (hw : LevelArenaWF en.t.u.levels) (hl : l.val < arenaLen en.t.u.levels)
    (h : term.Universes.level_allowed en.t.u l (alloc.vec.Vec.deref ps) = Result.ok true) :
    (engineWorld en).LevelUsesOnly l ps.val := by
  have hps : (alloc.vec.Vec.deref ps).val = ps.val := by simp only [alloc.vec.Vec.deref, Slice.from_val]
  exact hps ▸ (verified_level_scope_allowed_sound (W := engineWorld en) h).2 l (lvlMatchesSrc_self hw _ l rfl hl)

/-- A set of nodes closed under children whose levels use only `ps` holds terms whose levels use only `ps`. -/
theorem closedClean_termLevelsIn {en : nbe.Engine} {ps : List U32} {F : U32 → Prop}
    (hF : ClosedClean (termCell en.t.scope) (NodeLevelsOK (fun l => (engineWorld en).LevelUsesOnly l ps)) F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (termCell en.t.scope) x raw → F x →
      TermLevelsIn (engineWorld en) ps x := by
  intro x raw hr
  induction hr with
  | bound hc => exact fun _ => .bound hc
  | free hc => exact fun _ => .free hc
  | natLit hc => exact fun _ => .natLit hc
  | strLit hc => exact fun _ => .strLit hc
  | sort hc =>
    intro hx
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .sort hc hcl
  | const hc =>
    intro hx
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .const hc hcl
  | app hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .app hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | lam hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .lam hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | pi hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .pi hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .letE hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
      (ih3 (hch _ (by simp [nodeChildren])))
  | proj hc _ ih =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .proj hc (ih (hch _ (by simp [nodeChildren])))

theorem TermLevelsIn.mono_world {W W' : Nbe.World} (hX : WorldExtends W W') {ps : List U32} {e : U32}
    (h : TermLevelsIn W ps e) : TermLevelsIn W' ps e := by
  induction h with
  | bound hc => exact .bound (hX.node _ _ hc)
  | free hc => exact .free (hX.node _ _ hc)
  | natLit hc => exact .natLit (hX.node _ _ hc)
  | strLit hc => exact .strLit (hX.node _ _ hc)
  | sort hc hl => exact .sort (hX.node _ _ hc) (hl.mono_world hX)
  | const hc hl => exact .const (hX.node _ _ hc) fun j hj => (hl j hj).mono_world hX
  | app hc _ _ ih1 ih2 => exact .app (hX.node _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hX.node _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hX.node _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hX.node _ _ hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (hX.node _ _ hc) ih

/-- The universe-argument loop of `check_levels` returning the terms certifies every remaining argument
and returns the terms unchanged. -/
theorem check_levels_args_ok {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known} {cf : limits.Config}
    {o : Option Bool} {b1 : Bool} {native : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool}
    {fl : Option nbe.Failure} {o2 : Option inductive.Gadgets} {root : U32} {t3 : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {expr expr1 i5 : U32} {empty empty1 : Bool}
    {s1 : scope_backend.Storage} {ls : smallvec.SmallVec (Array U32 4#usize) U32} :
    ∀ (i6 : Usize) (t4 : term.Terms),
      parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k cf o b1 native wanted i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o1 b4
        fl o2 root t3 seen todo expr expr1 i5 empty s1 empty1 ls i6 = Result.ok (Sum.inr t4) →
      t4 = t3 ∧ ∀ (j : Nat) (hj : j < ls.data.val.length), i6.val ≤ j →
        term.Universes.level_allowed t3.u ls.data.val[j] (alloc.vec.Vec.deref ck.en.params) = Result.ok true := by
  partial_induct parse.query.check_levels_loop0_loop0
  intro loop ih i6 t4 h
  simp only [smallvec_len_spec, bind_ok] at h
  by_cases hlt : i6 < ls.data.len
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok h
    have hi : i6.val < ls.data.val.length := by simpa [alloc.vec.Vec.len] using hlt
    have hread := KernelModel.smallvec_index_usize_spec (ArrayT4.Insts.SmallvecArray U32) ls i6 hi
    rw [hl, WP.spec_ok] at hread
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · simp only [↓reduceIte, lift, bind_ok] at h
      obtain ⟨ht, hrest⟩ := ih _ _ h
      refine ⟨ht, fun j hj hle => ?_⟩
      by_cases he : j = i6.val
      · subst j
        simpa only [hread] using hb
      · have hs := usize_wrapping_succ_val i6 hi ls.data.property
        exact hrest j hj (by omega)
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    refine ⟨rfl, fun j hj hle => ?_⟩
    have hge : ls.data.val.length ≤ i6.val := by
      exact Nat.le_of_not_gt (by simpa [alloc.vec.Vec.len] using hlt)
    omega

/-- The walk's clean nodes: every `Sort` level and constant argument is allowed. -/
abbrev LevelsAllowed (u : term.Universes) (ps : Slice U32) : expr_ast.Node → Prop :=
  NodeLevelsOK (fun l => term.Universes.level_allowed u l ps = Result.ok true)

private theorem check_levels_loop_ok {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known} {cf : limits.Config}
    {o : Option Bool} {b1 : Bool} {native : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool}
    {fl : Option nbe.Failure} {o2 : Option inductive.Gadgets} {root : U32} :
    ∀ (todo : alloc.vec.Vec U32) (t3 : term.Terms)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k cf o b1 native wanted i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o1 b4
        fl o2 root t3 seen = Result.ok r → r = .Ok () → TermStoreOK t3.u.levels t3.scope →
      WalkOK (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) F := by
  partial_induct parse.query.check_levels_loop0
  intro loop ih todo t3 seen r h hr hw inv
  subst r
  peel h as ⟨popped, hpop⟩
  obtain ⟨head, rest⟩ := popped
  rcases vec_pop_spec hpop with ⟨rfl, htodo⟩ | ⟨expr, rfl, htodo⟩
  · refine ⟨SetMem seen, fun _ hx => hx, ?_, ?_⟩
    · simp [htodo]
    · intro x hx
      obtain ⟨nd, hc, hgood, hchild⟩ := inv x hx
      exact ⟨nd, hc, hgood, fun c hc => (hchild c hc).resolve_right (by simp [htodo])⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨inserted, hins⟩
    obtain ⟨fresh, seen1⟩ := inserted
    have hm := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    have advance {next : alloc.vec.Vec U32} {nd : expr_ast.Node}
        (hcell : termCell t3.scope expr.val = some nd)
        (hgood : LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params) nd)
        (hnext : next.val = rest.val ++ nodeChildren nd)
        (step : loop next t3 seen1 = .ok (.Ok ())) :
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) F := by
      have oldPending (x : U32) (hx : x ∈ todo.val) : SetMem seen1 x ∨ x ∈ next.val := by
        rw [htodo, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun hx => .inr (hnext ▸ List.mem_append_left _ hx)) (fun hx => .inl ((hm.2.2 x).2 (.inl hx)))
      have inv' : WalkOK (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) seen1 next.val := by
        intro x hx
        rcases (hm.2.2 x).1 hx with rfl | hx
        · exact ⟨nd, hcell, hgood, fun c hc => .inr (hnext ▸ List.mem_append_right _ hc)⟩
        · obtain ⟨old, hc, hg, kids⟩ := inv x hx
          exact ⟨old, hc, hg, fun c hc => (kids c hc).elim
            (fun hs => .inl ((hm.2.2 c).2 (.inr hs))) (oldPending c)⟩
      obtain ⟨F, visited, pending, closed⟩ := ih _ _ _ _ step rfl hw inv'
      exact ⟨F, fun x hx => visited x ((hm.2.2 x).2 (.inr hx)),
        fun x hx => (oldPending x hx).elim (visited x) (pending x), closed⟩
    cases fresh
    · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.uncurry_apply_pair] at h
      have mem (x : U32) : SetMem seen1 x ↔ SetMem seen x := by
        rw [hm.2.2]
        exact ⟨fun h => h.elim (fun ht => ht ▸ hm.2.1 rfl) id, Or.inr⟩
      have pending (x : U32) (hx : x ∈ todo.val) : SetMem seen1 x ∨ x ∈ rest.val := by
        rw [htodo, List.mem_append, List.mem_singleton] at hx
        exact hx.elim Or.inr (fun eq => .inl (eq ▸ (mem expr).2 (hm.2.1 rfl)))
      have inv' : WalkOK (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) seen1 rest.val := by
        intro x hx
        obtain ⟨nd, hnd, hgood, kids⟩ := inv x ((mem x).1 hx)
        exact ⟨nd, hnd, hgood, fun c hc => (kids c hc).elim (fun hs => .inl ((mem c).2 hs)) (pending c)⟩
      obtain ⟨F, visit, work, closed⟩ := ih _ _ _ _ h rfl hw inv'
      exact ⟨F, fun x hx => visit x ((mem x).2 hx), fun x hx => (pending x hx).elim (visit x) (work x), closed⟩
    · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      have hex : ∃ nd, termCell t3.scope expr.val = some nd := by
        unfold scope_backend.Storage.view_node at hv
        simp only [lift, bind_ok] at hv
        obtain ⟨p, hp, _⟩ := bind_eq_ok hv
        have hcell := hw.store.packed.arenaCell_of_packed_uncached hp
        rw [Layered.Terms.cast_usize_val] at hcell
        obtain ⟨raw, hraw⟩ := hw.decodes expr (hw.store.packed.some_lt hcell)
        exact rawTermDenotes_cell hraw
      obtain ⟨nd, hcell⟩ := hex
      have viewOK := view_node_cell hw.store.packed hw.store.extra hv hcell
      cases view <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at viewOK h
      case «Sort» l =>
        subst nd
        peel h as ⟨allowed, ha⟩
        cases allowed
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          peel h as ⟨err, herr⟩
          cases Result.ok_injective h
        · simp only [↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at h
          exact advance hcell ha (by simp [nodeChildren]) h
      case Const c isEmpty =>
        obtain ⟨p, levels, us, hp, hlevels, hus, rfl, hemp⟩ := viewOK
        cases isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          peel h as ⟨sv, hsv⟩
          have hsvList : sv.data.val = levels := by
            unfold scope_backend.Storage.const_universe_args at hsv
            simp only [lift, bind_ok] at hsv
            obtain ⟨p', hp', hsv⟩ := bind_eq_ok hsv
            have hpCell := hw.store.packed.arenaCell_of_packed_uncached hp'
            rw [Layered.Terms.cast_usize_val, hp] at hpCell
            cases Option.some.inj hpCell
            exact const_universe_args_spec hw.store.level_args hw.store.levelArgsBound hlevels hsv
          peel h as ⟨argResult, hargs⟩
          cases argResult with
          | inl err =>
            simp only [bind_ok] at h
            cases Result.ok_injective h
          | inr t4 =>
            obtain ⟨ht4, hallowed⟩ := check_levels_args_ok _ _ hargs
            subst t4
            have clean : LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params) (.Const c us) := by
              intro l hm
              rw [universeArgsOfList_toList hus, ← hsvList] at hm
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
              exact hallowed j hj (by simp)
            simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
            exact advance hcell clean (by simp [nodeChildren]) h
        · simp only [↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at h
          apply advance hcell (next := rest) _ (by simp [nodeChildren]) h
          simp [LevelsAllowed, NodeLevelsOK, universeArgsOfList_toList hus, hemp rfl]
      case App | Lam | Pi =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        exact advance hcell trivial (by rw [vec_push_val hv2, vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Let =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        peel h as ⟨v3, hv3⟩
        exact advance hcell trivial (by rw [vec_push_val hv3, vec_push_val hv2, vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Proj =>
        subst nd
        peel h as ⟨v1, hv1⟩
        exact advance hcell trivial (by rw [vec_push_val hv1]; simp [nodeChildren]) h
      case Bound | Free =>
        subst nd
        exact advance hcell trivial (by simp [nodeChildren]) h
      case Nat | Str =>
        obtain ⟨_, rfl⟩ := viewOK
        exact advance hcell trivial (by simp [nodeChildren]) h

/-- `parse::query::check_levels` (`parse/query.rs:90-132`): an accepted walk over a well-formed store
certifies that every level in the decoded `root` uses only the checker's parameters. -/
theorem check_levels_sound {ck : check.Checker} {root : U32}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hlw : LevelArenaWF ck.en.t.u.levels)
    (h : parse.query.check_levels ck root = Result.ok (.Ok ())) :
    TermLevelsIn (engineWorld ck.en) ck.en.params.val root := by
  unfold parse.query.check_levels at h
  peel h as ⟨seen, hseen⟩
  have empty : ∀ x, ¬ SetMem seen x := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
    unwind hseen
    cases Result.ok_injective hseen
    simp [SetMem, KernelModel.FiniteMap.empty]
  obtain ⟨F, _, pending, closed⟩ := check_levels_loop_ok _ _ _ _ h rfl hok.terms
    (fun x hx => absurd hx (empty x))
  have hr := pending root (by change root ∈ [root]; simp)
  have close' : ClosedClean (termCell ck.en.t.scope)
      (NodeLevelsOK (fun l => (engineWorld ck.en).LevelUsesOnly l ck.en.params.val)) F := by
    intro x hx
    obtain ⟨nd, hc, hg, kids⟩ := closed x hx
    have hlt := hok.terms.levelsIn _ _ hc
    refine ⟨nd, hc, ?_, kids⟩
    cases nd <;> simp only [LevelsAllowed, NodeLevelsOK] at hlt hg ⊢
    case «Sort» => exact level_allowed_usesOnly hlw hlt hg
    case Const => exact fun l hm => level_allowed_usesOnly hlw (hlt l hm) (hg l hm)
  obtain ⟨nd, hc, _, _⟩ := closed root hr
  obtain ⟨raw, hraw⟩ := hok.terms.decodes root (termCell_some_lt hok.terms.store.packed hc)
  exact closedClean_termLevelsIn close' hraw hr


end Layered.Check
