import Layered.Check.CheckTyped
import Layered.Check.Instantiate

/-!
# The Term-Level Checker (`check.rs`: `Checker`)

`Checker::with_safety` opens a fresh local context in a store and builds an engine over it;
from `StoreInv` this establishes `Inv` in a root frame with no opened locals. `Checker::infer_sort`
infers a term's type and reads its sort: on success the term infers, in every frame of the
checker's scope, to a type whose weak head is a sort. Exporting that level into the term arena
changes only the engine's terms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Checker::with_safety` (`check.rs:160-177`): from `StoreInv`, every engine that replaces the
checker engine's terms and local context satisfies `Inv`, given its world, in a root frame at
depth `0` with the checker's parameters and safety and no opened locals; the store keeps
`StoreInv`. -/
theorem checker_with_safety_grown_inv {cfg : limits.Config} {W : World} {G : Ghost} {t : term.Terms}
    {env1 : env.Environment} {context : synthetic.Context} {store : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (hstore : StoreInv W G store env1)
    (h : check.Checker.with_safety cfg t env1 context store params unsafe_ = Result.ok ck) :
    ∃ G' Δ, (∀ (t' : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32))
          (lb : alloc.vec.Vec (U32 × U32)),
        WorldMatches W { ck.en with t := t', locals := lv, local_binders := lb } →
        Inv W G' Δ { ck.en with t := t', locals := lv, local_binders := lb }) ∧
      StoreInv W G' ck.en.s env1 ∧ FrameCurrent Δ G'.locals ∧
      Δ.depth = 0 ∧ Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false ∧
      Δ.locals = (fun _ => none) ∧ ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, hnlc, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hinv1, hctx1, _⟩ := store_new_local_context_inv hstore hnlc
  obtain ⟨G', hgrown, hsinv', hGloc, hctxEq, _⟩ := engine_new_of_store_inv_grown hinv1 hnew
  have hlocNone : G.locals en.s.context.val = (fun _ => none) := by
    funext i
    exact hstore.localsContextBound en.s.context.val i (by rw [hctxEq]; omega)
  exact ⟨G', _, fun t' lv lb hw => hgrown t' lv lb (fun lid l hgl => by rw [hlocNone] at hgl; cases hgl) hw, hsinv',
    fun _ => by rw [hGloc], rfl, rfl, rfl, rfl, hlocNone, rfl⟩

/-- `Checker::with_safety` (`check.rs:160-177`): from `StoreInv`, the checker's engine satisfies
`Inv` in a root frame at depth `0` with the checker's parameters and safety, no opened locals, and
keeps `StoreInv`. -/
theorem checker_with_safety_inv {cfg : limits.Config} {W : World} {G : Ghost} {t : term.Terms}
    {env1 : env.Environment} {context : synthetic.Context} {store : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (hstore : StoreInv W G store env1)
    (h : check.Checker.with_safety cfg t env1 context store params unsafe_ = Result.ok ck)
    (hw : WorldMatches W ck.en) :
    ∃ G' Δ, Inv W G' Δ ck.en ∧ StoreInv W G' ck.en.s env1 ∧ FrameCurrent Δ G'.locals ∧
      Δ.depth = 0 ∧ Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false ∧
      Δ.locals = (fun _ => none) ∧ ck.gadgets = none := by
  obtain ⟨G', Δ, hgrown, rest⟩ := checker_with_safety_grown_inv hstore h
  exact ⟨G', Δ, hgrown ck.en.t ck.en.locals ck.en.local_binders hw, rest⟩

/-- `Engine::export_level` (`nbe.rs`) writes only the engine's terms, by interning levels. -/
theorem export_level_frame :
    ∀ (self : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level self l = Result.ok out → ∃ t', out.2 = { self with t := t' } ∧ LevelSteps self.t t' := by
  partial_induct nbe.Engine.export_level
  intro loop ih self l out h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  obtain ⟨u, _, h⟩ := bind_eq_ok h
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨t, rfl, .step .refl hl⟩
  | Param _ =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨t, rfl, .step .refl hl⟩
  | Succ a =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, hs1⟩ := ih _ _ _ h1
    obtain ⟨⟨i2, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simp only at ht1
    subst ht1
    exact ⟨t, rfl, .step hs1 hl⟩
  | Max a b =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, hs1⟩ := ih _ _ _ h1
    obtain ⟨⟨i2, self2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, hs2⟩ := ih _ _ _ h2
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simp only at ht1 ht2
    subst ht1 ht2
    exact ⟨t, rfl, .step (hs1.trans hs2) hl⟩
  | IMax a b =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, hs1⟩ := ih _ _ _ h1
    obtain ⟨⟨i2, self2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, hs2⟩ := ih _ _ _ h2
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simp only at ht1 ht2
    subst ht1 ht2
    exact ⟨t, rfl, .step (hs1.trans hs2) hl⟩

private theorem terms_level_cell {t t' : term.Terms} {n : level_ast.Univ} {r : U32}
    (hw : LevelArenaWF t.u.levels) (h : term.Terms.level t n = Result.ok (r, t')) :
    t' = { t with u := t'.u } ∧ LevelArenaWF t'.u.levels ∧ ArenaExtends t.u.levels t'.u.levels ∧
      arenaCell t'.u.levels r.val = some n := by
  unfold term.Terms.level at h
  obtain ⟨⟨i, u⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hw', hx, hc⟩ := universes_level_spec hw hu
  exact ⟨rfl, hw', hx, hc⟩

/-- `Engine::export_level` (`nbe.rs`) writes a term-store level with the value of the store level it
exports. -/
theorem export_level_eval :
    ∀ (self : nbe.Engine) (l : U32) (out : U32 × nbe.Engine), nbe.Engine.export_level self l = Result.ok out →
      ∀ u, LevelArenaWF self.t.u.levels → ArenaWF self.s.u.levels →
        LvlEval (arenaCell self.s.u.levels) l u →
        out.2 = { self with t := out.2.t } ∧ LevelArenaWF out.2.t.u.levels ∧
          ArenaExtends self.t.u.levels out.2.t.u.levels ∧ LvlEval (arenaCell out.2.t.u.levels) out.1 u := by
  partial_induct nbe.Engine.export_level
  intro loop ih self l out h u hw hsw hu
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨u0, hu0, h⟩ := bind_eq_ok h
  have hcell : arenaCell self.s.u.levels l.val = some u0 := by
    have := arenaCell_of_index (α := level_ast.Univ) hu0
    simp only [lift] at hi
    cases Result.ok_injective hi
    rwa [cast_usize_val] at this
  cases u0 with
  | Zero =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, hw', hx, hc⟩ := terms_level_cell hw hl
    refine ⟨rfl, hw', hx, ?_⟩
    cases hu with
    | zero _ => exact .zero hc
    | param h0 | succ h0 _ | max h0 _ _ | imax h0 _ _ => rw [hcell] at h0; cases h0
  | Param p =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, hw', hx, hc⟩ := terms_level_cell hw hl
    refine ⟨rfl, hw', hx, ?_⟩
    cases hu with
    | param h0 => rw [hcell] at h0; cases h0; exact .param hc
    | zero h0 | succ h0 _ | max h0 _ _ | imax h0 _ _ => rw [hcell] at h0; cases h0
  | Succ a =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨u', hua, rfl⟩ : ∃ u', LvlEval (arenaCell self.s.u.levels) a u' ∧ u = u'.succ := by
      cases hu with
      | succ h0 ha => rw [hcell] at h0; cases h0; exact ⟨_, ha, rfl⟩
      | zero h0 | param h0 | max h0 _ _ | imax h0 _ _ => rw [hcell] at h0; cases h0
    obtain ⟨hfr1, hw1, hx1, he1⟩ := ih self a _ h1 u' hw hsw hua
    simp only at hfr1 hw1 hx1 he1
    obtain ⟨-, hw2, hx2, hc2⟩ := terms_level_cell hw1 hl
    exact ⟨by rw [hfr1], hw2, hx1.trans hx2, .succ hc2 (LvlEval.mono hx2 he1)⟩
  | Max a b =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, self2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ua, ub, hua, hub, rfl⟩ : ∃ ua ub, LvlEval (arenaCell self.s.u.levels) a ua ∧
        LvlEval (arenaCell self.s.u.levels) b ub ∧ u = ua.max ub := by
      cases hu with
      | max h0 ha hb => rw [hcell] at h0; cases h0; exact ⟨_, _, ha, hb, rfl⟩
      | zero h0 | param h0 | succ h0 _ | imax h0 _ _ => rw [hcell] at h0; cases h0
    obtain ⟨hfr1, hw1, hx1, he1⟩ := ih self a _ h1 ua hw hsw hua
    simp only at hfr1 hw1 hx1 he1
    have hs1 : self1.s = self.s := by rw [hfr1]
    obtain ⟨hfr2, hw2, hx2, he2⟩ := ih self1 b _ h2 ub hw1 (by rw [hs1]; exact hsw) (by rw [hs1]; exact hub)
    simp only at hfr2 hw2 hx2 he2
    obtain ⟨-, hw3, hx3, hc3⟩ := terms_level_cell hw2 hl
    exact ⟨by rw [hfr2, hfr1], hw3, (hx1.trans hx2).trans hx3,
      .max hc3 (LvlEval.mono (hx2.trans hx3) he1) (LvlEval.mono hx3 he2)⟩
  | IMax a b =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, self2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ua, ub, hua, hub, rfl⟩ : ∃ ua ub, LvlEval (arenaCell self.s.u.levels) a ua ∧
        LvlEval (arenaCell self.s.u.levels) b ub ∧ u = ua.imax ub := by
      cases hu with
      | imax h0 ha hb => rw [hcell] at h0; cases h0; exact ⟨_, _, ha, hb, rfl⟩
      | zero h0 | param h0 | succ h0 _ | max h0 _ _ => rw [hcell] at h0; cases h0
    obtain ⟨hfr1, hw1, hx1, he1⟩ := ih self a _ h1 ua hw hsw hua
    simp only at hfr1 hw1 hx1 he1
    have hs1 : self1.s = self.s := by rw [hfr1]
    obtain ⟨hfr2, hw2, hx2, he2⟩ := ih self1 b _ h2 ub hw1 (by rw [hs1]; exact hsw) (by rw [hs1]; exact hub)
    simp only at hfr2 hw2 hx2 he2
    obtain ⟨-, hw3, hx3, hc3⟩ := terms_level_cell hw2 hl
    exact ⟨by rw [hfr2, hfr1], hw3, (hx1.trans hx2).trans hx3,
      .imax hc3 (LvlEval.mono (hx2.trans hx3) he1) (LvlEval.mono hx3 he2)⟩

/-- `Checker::infer_sort` (`check.rs:326-337`): a successful call certifies that `e` infers, in
every frame of the checker's scope that the source term's origin allows, to a type whose weak head
is a sort; the checker's engine afterwards is a post-state of `Inv` except for its terms, which
intern levels. -/
theorem infer_sort_sound (W : World)
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv W G Δ ck.en)
    (h : check.Checker.infer_sort ck e true = Result.ok (.Ok l, ck')) :
    ∃ G' en1 t', EnginePost W G Δ ck.en en1 G' ∧ LevelSteps en1.t t' ∧
      ck' = { ck with en := { en1 with t := t' } } ∧ ∃ τ u, LvlEval (arenaCell t'.u.levels) l u ∧
        ∀ Δ', OFrame G'.locals Δ (evalOrigin W Δ G.handles nbe.ROOT e) Δ' →
        Derives W Δ' (.infer .full CEnv.empty e τ) ∧ Derives W Δ' (.whnf τ (.sort u)) := by
  have hInfer : InferSpec W nbe.Engine.infer := engine_infer_sound W
  have hSL : SortLevelSpec W nbe.Engine.sort_level := engine_sort_level_sound W
  have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [hinv.cache.substRootsOrigin.1]; trivial
  unfold check.Checker.infer_sort at h
  obtain ⟨⟨r, en⟩, hit, h⟩ := bind_eq_ok h
  unfold nbe.Engine.infer_term at hit
  obtain ⟨⟨ri, eni⟩, hinf, hit⟩ := bind_eq_ok hit
  obtain ⟨G1, hp1, hinfOut⟩ := hInfer hinv hroot CEnv.Below.root hrootA hinf
  cases ri with
  | Err f =>
    obtain ⟨_, rfl⟩ := verdict_err (f := f) hit
    cases Result.ok_injective h
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hit
    obtain ⟨τ, hvR, hvSc, hvUs, hvEv⟩ := hinfOut
    have hvEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles nbe.ROOT e) Δ.scope
        (.infer .full CEnv.empty e τ) := hvEv
    have heA : (evalOrigin W Δ G.handles nbe.ROOT e).Allows Δ := evalOrigin_allows_of_env hrootA
    obtain ⟨⟨r1, en1⟩, hlos, h⟩ := bind_eq_ok h
    unfold nbe.Engine.level_of_sort at hlos
    obtain ⟨⟨rs, ens⟩, hsl, hlos⟩ := bind_eq_ok hlos
    obtain ⟨G2, hp2, hslOut⟩ := hSL hp1.inv hvR (hvSc _ CEnv.Below.root) (hvUs Δ heA) hsl
    obtain ⟨r2, hme, h⟩ := bind_eq_ok h
    cases rs with
    | Err f =>
      obtain ⟨_, rfl⟩ := verdict_err (f := f) hlos
      unfold core.result.Result.map_err at hme
      obtain ⟨_, _, hme⟩ := bind_eq_ok hme
      cases Result.ok_injective hme
      cases Result.ok_injective h
    | Ok lv =>
      obtain ⟨rfl, rfl⟩ := verdict_ok hlos
      unfold core.result.Result.map_err at hme
      cases Result.ok_injective hme
      obtain ⟨⟨i, e1⟩, hex, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨t', ht', hls⟩ := export_level_frame _ _ _ hex
      simp only at ht'
      obtain ⟨u, hlr, hwh⟩ := hslOut
      have hlv := export_level_eval _ _ _ hex u hp2.inv.world.srcLevelArenaWF hp2.inv.levels.mem hlr
      rw [ht'] at hlv
      refine ⟨G2, en1, t', hp1.trans hp2, hls, by rw [ht'], τ, u, hlv.2.2.2, fun Δ' hf => ⟨?_, ?_⟩⟩
      · exact ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _)
          (fun c i l h => hp2.ghost.locals c i l h) Δ' hf
      · exact Evidence.oreplay hwh hvUs (fun _ _ _ h => h) Δ' hf
private theorem le_sum_of_mem' : ∀ {l : List Nat} {c : Nat}, c ∈ l → c ≤ l.sum
  | x :: xs, c, hc => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := le_sum_of_mem' hc; omega

/-- Some local context has no materialized locals: each materialized local is backed by its own
store slot, whose head records its context. -/
theorem Inv.exists_fresh_context {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) : ∃ c, ∀ lid, G.locals c lid = none := by
  let ctxs := en.s.locals.val.map (fun info =>
    match G.handles.val info.head with
    | .dependent c => c
    | .independent => 0)
  refine ⟨ctxs.sum + 1, fun lid => ?_⟩
  cases h : G.locals (ctxs.sum + 1) lid with
  | none => rfl
  | some l =>
    obtain ⟨_, info, _, hget, _, _, _, _, hhd⟩ := hinv.extra.localsBacked _ lid l h
    change en.s.locals.val[lid]? = some info at hget
    have hmem : ctxs.sum + 1 ∈ ctxs :=
      List.mem_map.mpr ⟨info, List.mem_of_getElem? hget, by simp only [hhd]⟩
    have := le_sum_of_mem' hmem
    omega

/-- `Checker::infer_sort` on a closed term: the certificate holds in a frame of the checker's
scope with no locals at all. -/
theorem infer_sort_closed_sound (W : World)
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv W G Δ ck.en) (hnf : ¬ HasFree W e)
    (h : check.Checker.infer_sort ck e true = Result.ok (.Ok l, ck')) :
    ∃ G' en1 t', EnginePost W G Δ ck.en en1 G' ∧ LevelSteps en1.t t' ∧
      ck' = { ck with en := { en1 with t := t' } } ∧ ∃ τ u, ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = Δ.depth ∧
        Δ0.params = Δ.params ∧ Δ0.scope = Δ.scope ∧ Δ0.unsafe_ = Δ.unsafe_ ∧
        Δ0.partial_ = Δ.partial_ ∧
        Derives W Δ0 (.infer .full CEnv.empty e τ) ∧ Derives W Δ0 (.whnf τ (.sort u)) := by
  obtain ⟨G', en1, t', hp, hls, hck, τ, u, -, hd⟩ := infer_sort_sound W hinv h
  obtain ⟨c, hc⟩ := Inv.exists_fresh_context hp.inv
  have hor : evalOrigin W Δ G.handles nbe.ROOT e = .independent := by
    rw [evalOrigin_no_free hnf, hinv.cache.substRootsOrigin.1]
  let Δ0 : Ctx := { Δ with context := c, locals := fun _ => none }
  have hf : OFrame G'.locals Δ (evalOrigin W Δ G.handles nbe.ROOT e) Δ0 :=
    ⟨fun i => (hc i).symm, rfl, rfl, rfl, rfl, by rw [hor]; trivial⟩
  exact ⟨G', en1, t', hp, hls, hck, τ, u, Δ0, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, hd Δ0 hf⟩


end Layered.Check
