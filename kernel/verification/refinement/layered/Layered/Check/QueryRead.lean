import Layered.Check.CheckLevels
import Layered.Check.QueryReclose
import Layered.Check.QuoteSound

/-!
# Reading Queries (`parse/query.rs`: `whnf_under`, `infer_under`)

`Input::whnf_under` and `Input::infer_under` open the first `n` binders of their operand, reduce or infer
its body, read the result back and close it over the opened locals again. Read-back soundness
(`QuoteSound.lean`) gives the returned term a reading definitionally equal to what the query asks for, and the
query's level check (`CheckLevels.lean`) certifies that the read-back result's levels use only the query's universe
parameters.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms
open Leap.SessionTheory (ctxEquiv_refl)

namespace Layered.Check





/-- A checker over a fresh engine starts at binder depth `0`. -/
theorem with_safety_d {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {ck : check.Checker}
    {ctx : synthetic.Context} (h : check.Checker.with_safety cfg t ev ctx s params unsafe_ = Result.ok ck) : ck.en.d = 0#u32 := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, -, h0⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  exact (engine_new_fields hnew).2.2.2.2.2.2.2.1

/-- The checker of a query pass starts at binder depth `0`. -/
theorem QueryChecker.d {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {ck : check.Checker} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (hq : QueryChecker mask ev params t s ck) : ck.en.d = 0#u32 := by
  obtain ⟨_, v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new at hck
  exact (with_safety_d hck :)

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of a zero-binder `whnf` pass given `QuotePost` and `ReduceMotive` for the `reduce` step. -/
theorem whnf_zero_of_reduce {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {ck ck' : check.Checker} {e w : U32}
    {G' G'' : Ghost} {Δ : Ctx}
    (hd0 : ck.en.d = 0#u32)
    (hlv : parse.query.check_levels ck' w = Result.ok (.Ok ()))
    (ht : ck.en.t = t) (henv : ck.en.env = ev) {ctx : synthetic.Context} (hctx : ck.en.context = ctx)
    (hkn : ck.en.known = kn) (hpar : Δ.params = params.val)
    (hqp : QuotePost rows G' Δ ck.en ck'.en G'')
    (hmot : ∀ g, ReduceMotive g ck'.en G'' Δ ck.en.d.val e w) :
    ck'.en.env = ev ∧ ck'.en.context = ctx ∧ ck'.en.known = kn ∧
    TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
      WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
        CCtxNames (engineWorld ck'.en).node Δfin c) L →
      L.ps = params.val → L.unsafe_ = false →
      ∀ (e₀ T : Expr L.ζ L.ps.length 0),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
        ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
        ∃ w' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
          ExprProjTeleOK L.E L.B L.nodes w w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
          ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w₂ →
            L.E[.nil] ⊢ w' ≡ w₂ : T := by
  have hd : ck.en.d.val = 0 := by rw [hd0]; rfl
  refine ⟨hqp.env.trans henv, hqp.context.trans hctx, hqp.known.trans hkn, ht ▸ hqp.xN, ht ▸ hqp.xL,
    hqp.outer.store, hqp.outer.levels, hqp.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus e₀ T hden hpt hty
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w := by
    rw [← hqp.inv.frame.params]; exact check_levels_sound hqp.outer.store hqp.outer.levels hlv
  have hm := hmot g
  rw [hd] at hm
  let Δ' : Ctx := { Δ with locals := G''.locals Δ.context }
  have hFree0 : FreeMapAgrees (VarMap.empty : VarMap L.ζ L.ps.length 0).loc (fun _ => none) Subst.id :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hPart0 : LocalsPartialOK (engineWorld ck'.en) L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) Δ'.locals :=
    fun _ _ _ _ h => by cases h
  have hβ0 : RigidDomBelow (VarMap.empty : VarMap L.ζ L.ps.length 0).rigid 0 := fun _ h => absurd rfl h
  have hfr : QuoteFrame (engineWorld ck'.en) L Δ' 0
      (.nil : Metalean.Ctx L.ζ L.ps.length 0 0) VarMap.empty .nil (fun _ => none) Subst.id :=
    ⟨.nil, .nil, fun v => v.elim0, hFree0, hPart0, hβ0, ⟨Nat.le_refl 0, fun _ _ hj => absurd hj (by omega)⟩⟩
  obtain ⟨r', hdr, hptr, hEq, huniq⟩ := hm (engineWorld ck'.en) G''.locals Δ' L (WorldExtends.refl _)
    (fun _ _ _ h => h) ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ hL (hps.trans hpar.symm) hus hlvIn
    .nil VarMap.empty .nil (fun _ => none) Subst.id hfr (fun v => v.elim0)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) e₀ hden hpt ⟨T, by rw [Expr.subst_id]; exact hty⟩
  have hty' : L.E[.nil] ⊢ e₀.subst Subst.id : T := by rw [Expr.subst_id]; exact hty
  have hEqT := hEq T hty'
  rw [Expr.subst_id, Expr.subst_id] at hEqT
  refine ⟨r', hdr, hptr, Defeq.right hEqT, hEqT, fun w₂ hw₂ => ?_⟩
  have hu := huniq w₂ hw₂ T hty'
  rwa [Expr.subst_id, Expr.subst_id] at hu



open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of a zero-binder `infer` pass given `QuotePost` and `InferMotive` for the `infer` step. -/
theorem infer_zero_of_infer {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {ck ck' : check.Checker} {e w : U32}
    {G' G'' : Ghost} {Δ : Ctx}
    (hd0 : ck.en.d = 0#u32)
    (hlv : parse.query.check_levels ck' w = Result.ok (.Ok ()))
    (ht : ck.en.t = t) (henv : ck.en.env = ev) {ctx : synthetic.Context} (hctx : ck.en.context = ctx)
    (hkn : ck.en.known = kn) (hloc : ck.en.locals.val = []) (hpar : Δ.params = params.val)
    (hqp : QuotePost rows G' Δ ck.en ck'.en G'') (hlocs : ck'.en.locals = ck.en.locals)
    (hmot : ∀ g, InferMotive g ck'.en G'' Δ ck.en.d.val e w) :
    ck'.en.env = ev ∧ ck'.en.context = ctx ∧ ck'.en.known = kn ∧
    TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
      WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
        CCtxNames (engineWorld ck'.en).node Δfin c) L →
      L.ps = params.val → L.unsafe_ = false →
      ∃ (e₀ T : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ ∧
        ExprProjTeleOK L.E L.B L.nodes e e₀ ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T ∧
        ExprProjTeleOK L.E L.B L.nodes w T ∧
        (L.E[.nil] ⊢ e₀ : T) ∧ (L.E[.nil] ⊢ T : .sort u) ∧
        (∀ e₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
          L.E[.nil] ⊢ e₀ ≡ e₂ : T) ∧
        ∀ T₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T₂ →
          L.E[.nil] ⊢ T ≡ T₂ : .sort u := by
  have hd : ck.en.d.val = 0 := by rw [hd0]; rfl
  refine ⟨hqp.env.trans henv, hqp.context.trans hctx, hqp.known.trans hkn, ht ▸ hqp.xN, ht ▸ hqp.xL,
    hqp.outer.store, hqp.outer.levels, hqp.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w := by
    rw [← hqp.inv.frame.params]; exact check_levels_sound hqp.outer.store hqp.outer.levels hlv
  have hm := hmot g
  rw [hd] at hm
  let Δ' : Ctx := { Δ with locals := G''.locals Δ.context }
  have hFree0 : FreeMapAgrees (VarMap.empty : VarMap L.ζ L.ps.length 0).loc (fun _ => none) Subst.id :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hPart0 : LocalsPartialOK (engineWorld ck'.en) L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) Δ'.locals :=
    fun _ _ _ _ h => by cases h
  have hβ0 : RigidDomBelow (VarMap.empty : VarMap L.ζ L.ps.length 0).rigid 0 := fun _ h => absurd rfl h
  have hfr : QuoteFrame (engineWorld ck'.en) L Δ' 0
      (.nil : Metalean.Ctx L.ζ L.ps.length 0 0) VarMap.empty .nil (fun _ => none) Subst.id :=
    ⟨.nil, .nil, fun v => v.elim0, hFree0, hPart0, hβ0, ⟨Nat.le_refl 0, fun _ _ hj => absurd hj (by omega)⟩⟩
  have hLoc0 : LocalsOK (engineWorld ck'.en) L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) Δ'.locals := by
    refine ⟨fun lid l hl => ?_, hPart0⟩
    obtain ⟨_, hget, -⟩ := hqp.inv.extra.openLocals lid l hl
    rw [hlocs, hloc] at hget
    simp at hget
  obtain ⟨e', T', hde, hpte, hty, hun, r', hdr, hptr, hEq, huniq⟩ := hm (engineWorld ck'.en) G''.locals Δ' L
    (WorldExtends.refl _) (fun _ _ _ h => h) ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ hL (hps.trans hpar.symm) hus
    hlvIn .nil VarMap.empty .nil (fun _ => none) Subst.id hfr hLoc0 (fun v => v.elim0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  rw [Expr.subst_id] at hty
  obtain ⟨u, hTu⟩ := Defeq.regular hty
  have hTr := hEq _ hTu
  rw [Expr.subst_id] at hTr
  refine ⟨e', r', u, hde, hpte, hdr, hptr, Defeq.defeqDF hTr hty, Defeq.right hTr, fun e₂ he₂ => ?_,
    fun T₂ hT₂ => ?_⟩
  · have h1 := hun e₂ he₂
    rw [Expr.subst_id, Expr.subst_id] at h1
    exact Defeq.defeqDF hTr h1
  · have h1 := huniq T₂ hT₂ _ hTu
    rwa [Expr.subst_id, Expr.subst_id] at h1

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of a positive-binder `whnf` pass given `QuotePost` and `ReduceMotive` for the `reduce` step. -/
theorem whnf_pos_of_reduce {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {ck ck1 ck2 ck' : check.Checker}
    {ls bs : alloc.vec.Vec U32} {e r w0 w : U32} {n : Usize}
    {G' G'' : Ghost} {Δ : Ctx}
    (hn : 0 < n.val)
    (hd0 : ck.en.d = 0#u32)
    (hrun : OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs)
    (hbs : bs.val = [r])
    (hlv : parse.query.check_levels ck2 w0 = Result.ok (.Ok ()))
    (hbind' : check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck'))
    (hinv : Inv (engineWorld ck.en) G' Δ ck.en) (ho : OuterOK rows ck.en)
    (ht : ck.en.t = t) (henv : ck.en.env = ev) {ctx : synthetic.Context} (hctx : ck.en.context = ctx)
    (hkn : ck.en.known = kn) (hloc : ck.en.locals.val = []) (hpar : Δ.params = params.val)
    (hev : e.val < termLen t.scope)
    (hqp2 : QuotePost rows G' Δ ck1.en ck2.en G'') (hlocs2 : ck2.en.locals = ck1.en.locals)
    (hwl : w0.val < termLen ck2.en.t.scope)
    (hmot : ∀ g, ReduceMotive g ck2.en G'' Δ ck1.en.d.val r w0) :
    ck'.en.env = ev ∧ ck'.en.context = ctx ∧ ck'.en.known = kn ∧
    TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
      WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
        CCtxNames (engineWorld ck'.en).node Δfin c) ∨
        ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
      L.ps = params.val → L.unsafe_ = false →
      ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
        peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
      ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
      ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
        ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
        ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
          peelWrittenLams L.nodes n.val w = some (lamDoms, resBody) ∧
          (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
            ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
          TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
          ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
          (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T) := by
  have hnil : (alloc.vec.Vec.new U32).val = [] := rfl
  cases hrun with
  | @cons _ _ _ _ _ _ q' c1 ls1 body r1 t1 bs1 _ _ _ hsA hsubA hpushA hq' hrestA =>
  cases hrestA
  have hbs1 : bs.val = [r1] := by rw [Leap.Refinement.Models.vec_push_val hpushA, hnil]; rfl
  rw [hbs1] at hbs
  obtain rfl : r = r1 := (by simpa using hbs : r1 = r).symm
  obtain ⟨ys0, hys0, hlen0⟩ := openSteps_locals hsA
  have hlsn : ls.val.length = n.val := by rw [hys0, hnil, List.nil_append]; exact hlen0 rfl
  obtain ⟨te, hte⟩ := ho.decodes (by rw [ht]; exact hev)
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hloc1, hxs, hob⟩ :=
    openSteps_first hsA hinv ho hte .nil (fun h => absurd rfl h) rfl
  rw [hloc, List.nil_append] at hloc1
  rw [hnil, List.nil_append] at hls1
  obtain ⟨hp1, -, hl1, tbA, fs1, hbA, hfs1⟩ := openSteps_post hsA hinv ho hte .nil (fun h => absurd rfl h)
  have hfsE : fs1 = ids.map .free := freeArgs_eq hxs (by rw [hls1] at hfs1; exact hfs1)
  have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨hqA, hrawA⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer
    (by rw [hdv]; exact hl1) hbA (by rw [hdv]; exact hfs1) hsubA
  rw [hfsE] at hrawA
  rw [hloc] at hob
  have hids : ∀ j (hj : j < ids.length), ids[j].val = 0 + j := hob.ids_val
  have hnodup : ids.Nodup := ids_nodup_of_val hids
  have hidsn : ids.length = n.val := by rw [← hxs.length_eq, ← hls1, hlsn]
  have hzsn : zs.length = n.val := by rw [(hob.length).2, ← (hob.length).1, hidsn]
  obtain ⟨rw0, hrw0⟩ := hqp2.outer.decodes hwl
  have hloc2 : ck2.en.locals.val = zs := by rw [hlocs2]; exact hloc1
  obtain ⟨ys, hys, hfst, hrawz⟩ := opened_varOK (a := ck2.en.t.scope) (locals := ck2.en.locals) (pre := [])
    (hxs.imp fun _ _ h => (hqA.xN.trans hqp2.xN).cells _ _ h)
    (hob.mono (hqA.xN.trans hqp2.xN)) (by rw [hloc2]; rfl) rfl
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
    rw [hdv, hls1]
    exact opened_vars_small hxs hnodup (by rw [← hk]; exact hpeelA)
  obtain ⟨hqp3, hraw'⟩ := checker_bind_post hqp2.inv hqp2.outer
    (by rw [hloc2]; intro h0; rw [h0] at hzsn; simp at hzsn; omega)
    (by rw [hdv, hls1]; exact hys) hsmall hrw0 hbind'
  have hd : c1.en.d.val = 0 := by rw [hp1.d, hd0]; rfl
  refine ⟨hqp3.env.trans (hqp2.env.trans (hqA.env.trans (hp1.env.trans henv))),
    hqp3.context.trans (hqp2.context.trans (hqA.context.trans (hp1.context.trans hctx))),
    hqp3.known.trans (hqp2.known.trans (hqA.known.trans (hp1.known.trans hkn))),
    ht ▸ (hp1.xN.trans (hqA.xN.trans (hqp2.xN.trans hqp3.xN))),
    ht ▸ (hp1.xL.trans (hqA.xL.trans (hqp2.xL.trans hqp3.xL))),
    hqp3.outer.store, hqp3.outer.levels, hqp3.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus bs₁ body₁ hpeel1 m Ξ hP hWF e₁ T hden hpt hty
  have hnd := nodes_eq_of_agrees hL
  have hnd' : ∀ u : U32, termCell ck'.en.t.scope u.val = L.nodes u.val := hnd
  have hx1 := hqA.xN.trans (hqp2.xN.trans hqp3.xN)
  have hx2 := hqp2.xN.trans hqp3.xN
  have hpA := peelWrittenBinders_mono hx1 n.val e hpeelA
  rw [peelWrittenBinders_congr hnd' n.val e, hpeel1] at hpA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpA).symm
  have hlen : ids.length = n.val := hidsn
  have hrA := rawTermDenotes_congr hnd' (hrawA.mono hx2.cells)
  have hbAL := rawTermDenotes_congr hnd' (hbA.mono hx1.cells)
  have hmbA := exprDenotes_maxBound hden hbAL
  have hclA : (tbA.substBlock (ids.map .free) 0).maxBound = 0 :=
    Nat.le_zero.mp (maxBound_substBlock_free ids tbA 0 (by omega))
  obtain ⟨hden', hpt'⟩ := exprDenotes_open hlen hnodup hden hpt hbAL hrA
  have hpre : zs <+: ck'.en.locals.val := by
    obtain ⟨added, hadd⟩ := hqp3.locals
    exact ⟨added, by rw [hadd, hloc2]⟩
  obtain ⟨ρ, hΓ, hEnvT, hrig, hfresh, hfree, hlocOK⟩ := openedTele_sound (T := G''.locals) (Δ := Δ)
    hL.knownMatch hL hnd (zsF := ck'.en.locals.val)
    (fun lid l hl => by
      obtain ⟨tyE, hget, hev⟩ := hqp3.inv.extra.openLocals lid l hl
      exact ⟨tyE, hget, Evidence.replays hev rfl⟩)
    (fun c hc => .inl (.inr hc)) (fun z hz c hc => .inr ⟨z, hz, hc⟩) hP hWF hlen
    ((hob.mono hx1).congr hnd') hpre
  obtain ⟨hagree, -⟩ := freeMapAgrees_of_opened hlen hnodup (fun j hj => by rw [hids j hj]; omega) hfresh hfree
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context } 0 Ξ.toCtx ρ Ξ _
      Ξ.letSubst :=
    ⟨hΓ, ctxEquiv_refl hΓ, fun _ => .inl rfl, hagree, hlocOK, fun lvl hne => absurd (hrig lvl) hne,
      ⟨Nat.zero_le _, fun j x hj _ => absurd hj (by omega)⟩⟩
  have hauth : NativeAuthorizedPersists ck2.en ck'.en := fun nn hnn => by
    rw [hqp3.env, hqp3.context]
    exact (nativeAuthorizedFrame ck2.en.t ck'.en.t ck2.en.env ck2.en.context rows nn hqp2.outer.store hqp2.outer.levels
      hqp2.outer.env hqp3.xN hqp3.xL).2 hnn
  have hWX : WorldExtends (engineWorld ck2.en) (engineWorld ck'.en) :=
    engineWorld_extends hqp3.xN hqp3.xL hqp3.env hqp3.known hauth
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w0 := by
    have h1 := check_levels_sound hqp2.outer.store hqp2.outer.levels hlv
    rw [hqp2.inv.frame.params] at h1
    exact h1.mono_world hWX
  have hm := hmot g
  change ReduceMotive g ck2.en G'' Δ c1.en.d.val r w0 at hm
  rw [hd] at hm
  obtain ⟨r', hdr, hptr, hEq, -⟩ := hm (engineWorld ck'.en) G''.locals { Δ with locals := G''.locals Δ.context } L hWX (fun _ _ _ h => h)
    ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ (hL.of_sub fun c hc => .inl hc) (hps.trans hpar.symm) hus hlvIn
    Ξ.toCtx ρ Ξ _ Ξ.letSubst hfr hEnvT
    (fun i _ => avoids_of_maxBound (nodes := termCell ck'.en.t.scope) (fun _ => rfl) (hrawA.mono hx2.cells) hclA.le (Nat.zero_le i))
    e₁ hden' hpt' ⟨T, hty⟩
  have hEqT := hEq T hty
  have hrw0L := rawTermDenotes_congr hnd' (hrw0.mono hqp3.xN.cells)
  obtain ⟨ds, resBody, hR, hdslen, hds, hbody⟩ :=
    bindRaw_reclosed true ys List.nil (rawTermDenotes_congr hnd' hraw')
  rw [hfst, List.append_nil] at hbody
  obtain ⟨hdenB, hptB⟩ := exprDenotes_reclose hlen hnodup hdr hptr hrw0L hbody
  have hysn : ys.length = n.val := by rw [← hlen, ← hfst, List.length_map]
  have hdsn : ds.length = n.val := by rw [hdslen, hysn]
  have hobL := (hob.mono hx1).congr hnd'
  have hD : DomainsRead L ds Ξ := domainsRead_of_opened hP hobL (by rw [hdsn, ← (hob.length).1, hlen])
    (fun i hdi hzi => by
      have hyi : i < ys.length := by omega
      refine ⟨ys[i].2, rawTermDenotes_congr hnd' ((hrawz i hyi hzi).mono hqp3.xN.cells), ?_⟩
      have h1 := hds i hdi (by omega)
      rwa [List.append_nil, List.map_take, hfst] at h1)
  refine ⟨ds, resBody, r', by rw [← hdsn]; exact hR.peelLams,
    (returnedDomainsMatch_of_domainsRead hD hWF).2, ⟨hdenB, Defeq.right hEqT, fun r₂ h₂ =>
      exprDenotes_unique_defeq hΓ (ctxEquiv_refl hΓ) (fun _ => .inl rfl) hdenB h₂ (Defeq.right hEqT)⟩,
    hptB, hEqT⟩

private theorem maxBound_le_of_substBlock_free (ids : List U32) :
    ∀ (t : RawTerm) (d : Nat), (t.substBlock (ids.map .free) d).maxBound ≤ d →
      t.maxBound ≤ d + ids.length
  | .bound i, d, h => by
    by_cases small : i < d
    · simp only [RawTerm.maxBound]; omega
    · by_cases inside : i - d < ids.length
      · simp only [RawTerm.maxBound]; omega
      · simp only [RawTerm.substBlock, small, ↓reduceIte, List.length_map, inside, ↓reduceDIte, RawTerm.maxBound] at h
        simp only [RawTerm.maxBound]; omega
  | .free _, _, _ | .sort _, _, _ | .const .., _, _ | .natLit _, _, _ | .strLit _, _, _ => by
    exact Nat.zero_le _
  | .app f a, d, h => by
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le] at h ⊢
    exact ⟨maxBound_le_of_substBlock_free ids f d h.1, maxBound_le_of_substBlock_free ids a d h.2⟩
  | .lam t b, d, h | .pi t b, d, h => by
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le] at h ⊢
    refine ⟨maxBound_le_of_substBlock_free ids t d h.1, ?_⟩
    have body := maxBound_le_of_substBlock_free ids b (d + 1) (by omega)
    omega
  | .letE t v b, d, h => by
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le] at h ⊢
    refine ⟨maxBound_le_of_substBlock_free ids t d h.1, maxBound_le_of_substBlock_free ids v d h.2.1, ?_⟩
    have body := maxBound_le_of_substBlock_free ids b (d + 1) (by omega)
    omega
  | .proj _ _ b, d, h => maxBound_le_of_substBlock_free ids b d h

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- Soundness of a positive-binder `infer` pass given `QuotePost`, `InferMotive`, and `Avoids` for the `infer` step. -/
theorem infer_pos_of_infer {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {ck ck1 ck2 ck' : check.Checker}
    {ls bs : alloc.vec.Vec U32} {e r w0 w : U32} {n : Usize}
    {G' G'' : Ghost} {Δ : Ctx}
    (hn : 0 < n.val)
    (hd0 : ck.en.d = 0#u32)
    (hrun : OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs)
    (hbs : bs.val = [r])
    (hlv : parse.query.check_levels ck2 w0 = Result.ok (.Ok ()))
    (hbind' : check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck'))
    (hinv : Inv (engineWorld ck.en) G' Δ ck.en) (ho : OuterOK rows ck.en)
    (ht : ck.en.t = t) (henv : ck.en.env = ev) {ctx : synthetic.Context} (hctx : ck.en.context = ctx)
    (hkn : ck.en.known = kn) (hloc : ck.en.locals.val = []) (hpar : Δ.params = params.val)
    (hev : e.val < termLen t.scope)
    (hqp2 : QuotePost rows G' Δ ck1.en ck2.en G'') (hlocs2 : ck2.en.locals = ck1.en.locals)
    (hwl : w0.val < termLen ck2.en.t.scope)
    (hmot : ∀ g, InferMotive g ck2.en G'' Δ ck1.en.d.val r w0)
    (avoids : ∀ i, Avoids (engineWorld ck1.en) r i) :
    ck'.en.env = ev ∧ ck'.en.context = ctx ∧ ck'.en.known = kn ∧
    TermArenasExtend t.scope ck'.en.t.scope ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
      WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
        CCtxNames (engineWorld ck'.en).node Δfin c) ∨
        ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
      L.ps = params.val → L.unsafe_ = false →
      ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
        peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
        (∀ raw, RawTermDenotes L.nodes body₁ raw → ∀ i, ¬ FreeIn i raw) →
      ∀ (m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalContextWF L.E Ξ →
        ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
          peelWrittenPis L.nodes n.val w = some (piDoms, resBody) ∧
          (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
            ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
          TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
          ExprProjTeleOK L.E L.B L.nodes resBody T ∧
          TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
            (T.subst Ξ.letSubst) ∧
          ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
          (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
          (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst) := by
  have hnil : (alloc.vec.Vec.new U32).val = [] := rfl
  cases hrun with
  | @cons _ _ _ _ _ _ q' c1 ls1 body r1 t1 bs1 _ _ _ hsA hsubA hpushA hq' hrestA =>
  cases hrestA
  have hbs1 : bs.val = [r1] := by rw [Leap.Refinement.Models.vec_push_val hpushA, hnil]; rfl
  rw [hbs1] at hbs
  obtain rfl : r = r1 := (by simpa using hbs : r1 = r).symm
  obtain ⟨ys0, hys0, hlen0⟩ := openSteps_locals hsA
  have hlsn : ls.val.length = n.val := by rw [hys0, hnil, List.nil_append]; exact hlen0 rfl
  obtain ⟨te, hte⟩ := ho.decodes (by rw [ht]; exact hev)
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hloc1, hxs, hob⟩ :=
    openSteps_first hsA hinv ho hte .nil (fun h => absurd rfl h) rfl
  rw [hloc, List.nil_append] at hloc1
  rw [hnil, List.nil_append] at hls1
  obtain ⟨hp1, -, hl1, tbA, fs1, hbA, hfs1⟩ := openSteps_post hsA hinv ho hte .nil (fun h => absurd rfl h)
  have hfsE : fs1 = ids.map .free := freeArgs_eq hxs (by rw [hls1] at hfs1; exact hfs1)
  have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨hqA, hrawA⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer
    (by rw [hdv]; exact hl1) hbA (by rw [hdv]; exact hfs1) hsubA
  rw [hfsE] at hrawA
  rw [hloc] at hob
  have hids : ∀ j (hj : j < ids.length), ids[j].val = 0 + j := hob.ids_val
  have hnodup : ids.Nodup := ids_nodup_of_val hids
  have hidsn : ids.length = n.val := by rw [← hxs.length_eq, ← hls1, hlsn]
  have hzsn : zs.length = n.val := by rw [(hob.length).2, ← (hob.length).1, hidsn]
  obtain ⟨rw0, hrw0⟩ := hqp2.outer.decodes hwl
  have hloc2 : ck2.en.locals.val = zs := by rw [hlocs2]; exact hloc1
  obtain ⟨ys, hys, hfst, hrawz⟩ := opened_varOK (a := ck2.en.t.scope) (locals := ck2.en.locals) (pre := [])
    (hxs.imp fun _ _ h => (hqA.xN.trans hqp2.xN).cells _ _ h)
    (hob.mono (hqA.xN.trans hqp2.xN)) (by rw [hloc2]; rfl) rfl
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
    rw [hdv, hls1]
    exact opened_vars_small hxs hnodup (by rw [← hk]; exact hpeelA)
  obtain ⟨hqp3, hraw'⟩ := checker_bind_post hqp2.inv hqp2.outer
    (by rw [hloc2]; intro h0; rw [h0] at hzsn; simp at hzsn; omega)
    (by rw [hdv, hls1]; exact hys) hsmall hrw0 hbind'
  have hd : c1.en.d.val = 0 := by rw [hp1.d, hd0]; rfl
  refine ⟨hqp3.env.trans (hqp2.env.trans (hqA.env.trans (hp1.env.trans henv))),
    hqp3.context.trans (hqp2.context.trans (hqA.context.trans (hp1.context.trans hctx))),
    hqp3.known.trans (hqp2.known.trans (hqA.known.trans (hp1.known.trans hkn))),
    ht ▸ (hp1.xN.trans (hqA.xN.trans (hqp2.xN.trans hqp3.xN))),
    ht ▸ (hp1.xL.trans (hqA.xL.trans (hqp2.xL.trans hqp3.xL))),
    hqp3.outer.store, hqp3.outer.levels, hqp3.outer.inst, { Δ with locals := G''.locals Δ.context }, ?_⟩
  intro L hL hps hus bs₁ body₁ hpeel1 bodyNoFree m Ξ hP hWF
  have hnd := nodes_eq_of_agrees hL
  have hnd' : ∀ u : U32, termCell ck'.en.t.scope u.val = L.nodes u.val := hnd
  have hx1 := hqA.xN.trans (hqp2.xN.trans hqp3.xN)
  have hx2 := hqp2.xN.trans hqp3.xN
  have hpA := peelWrittenBinders_mono hx1 n.val e hpeelA
  rw [peelWrittenBinders_congr hnd' n.val e, hpeel1] at hpA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpA).symm
  have hlen : ids.length = n.val := hidsn
  have hrA := rawTermDenotes_congr hnd' (hrawA.mono hx2.cells)
  have hbAL := rawTermDenotes_congr hnd' (hbA.mono hx1.cells)
  have hnoFree := bodyNoFree _ hbAL
  have hclA : (tbA.substBlock (ids.map .free) 0).maxBound = 0 :=
    Nat.le_zero.mp (maxBound_le_of_avoids (fun _ => rfl) hrawA (fun i _ => avoids i))
  have hmbA := maxBound_le_of_substBlock_free ids tbA 0 hclA.le
  have heClA : RawTermDenotes L.nodes body (closeStack (tbA.substBlock (ids.map .free) 0) ids.reverse 0) := by
    rw [closeStack_substBlock_free hnodup tbA 0 hnoFree (by omega)]; exact hbAL
  have hpre : zs <+: ck'.en.locals.val := by
    obtain ⟨added, hadd⟩ := hqp3.locals
    exact ⟨added, by rw [hadd, hloc2]⟩
  obtain ⟨ρ, hΓ, hEnvT, hrig, hfresh, hfree, hlocOK⟩ := openedTele_sound (T := G''.locals) (Δ := Δ)
    hL.knownMatch hL hnd (zsF := ck'.en.locals.val)
    (fun lid l hl => by
      obtain ⟨tyE, hget, hev⟩ := hqp3.inv.extra.openLocals lid l hl
      exact ⟨tyE, hget, Evidence.replays hev rfl⟩)
    (fun c hc => .inl (.inr hc)) (fun z hz c hc => .inr ⟨z, hz, hc⟩) hP hWF hlen
    ((hob.mono hx1).congr hnd') hpre
  obtain ⟨hagree, hall⟩ := freeMapAgrees_of_opened hlen hnodup (fun j hj => by rw [hids j hj]; omega) hfresh hfree
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context } 0 Ξ.toCtx ρ Ξ _
      Ξ.letSubst :=
    ⟨hΓ, ctxEquiv_refl hΓ, fun _ => .inl rfl, hagree, hlocOK, fun lvl hne => absurd (hrig lvl) hne,
      ⟨Nat.zero_le _, fun j x hj _ => absurd hj (by omega)⟩⟩
  have hLocOK : LocalsOK (engineWorld ck'.en) L Ξ.toCtx ρ (G''.locals Δ.context) := by
    refine ⟨fun lid l hl => hall l.index ?_, hlocOK⟩
    obtain ⟨_, hget, -⟩ := hqp2.inv.extra.openLocals lid l hl
    rw [hloc2] at hget
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega
  have hauth : NativeAuthorizedPersists ck2.en ck'.en := fun nn hnn => by
    rw [hqp3.env, hqp3.context]
    exact (nativeAuthorizedFrame ck2.en.t ck'.en.t ck2.en.env ck2.en.context rows nn hqp2.outer.store hqp2.outer.levels
      hqp2.outer.env hqp3.xN hqp3.xL).2 hnn
  have hWX : WorldExtends (engineWorld ck2.en) (engineWorld ck'.en) :=
    engineWorld_extends hqp3.xN hqp3.xL hqp3.env hqp3.known hauth
  have hlvIn : TermLevelsIn (engineWorld ck'.en) Δ.params w0 := by
    have h1 := check_levels_sound hqp2.outer.store hqp2.outer.levels hlv
    rw [hqp2.inv.frame.params] at h1
    exact h1.mono_world hWX
  have hm := hmot g
  change InferMotive g ck2.en G'' Δ c1.en.d.val r w0 at hm
  rw [hd] at hm
  obtain ⟨e', T', hde, hpte, hty, -, r', hdr, hptr, hEq, -⟩ := hm (engineWorld ck'.en) G''.locals
    { Δ with locals := G''.locals Δ.context } L hWX (fun _ _ _ h => h)
    ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ (hL.of_sub fun c hc => .inl hc) (hps.trans hpar.symm) hus hlvIn
    Ξ.toCtx ρ Ξ _ Ξ.letSubst hfr hLocOK hEnvT
    (fun i _ => avoids_of_maxBound (nodes := termCell ck'.en.t.scope) (fun _ => rfl) (hrawA.mono hx2.cells) hclA.le (Nat.zero_le i))
  obtain ⟨u, hTu⟩ := Defeq.regular hty
  have hTr := hEq _ hTu
  have htyR := Defeq.defeqDF hTr hty
  obtain ⟨hdenE, hptE⟩ := exprDenotes_reclose hlen hnodup hde hpte hrA heClA
  have hrw0L := rawTermDenotes_congr hnd' (hrw0.mono hqp3.xN.cells)
  obtain ⟨ds, resBody, hR, hdslen, hds, hbody⟩ :=
    bindRaw_reclosed false ys List.nil (rawTermDenotes_congr hnd' hraw')
  rw [hfst, List.append_nil] at hbody
  obtain ⟨hdenB, hptB⟩ := exprDenotes_reclose hlen hnodup hdr hptr hrw0L hbody
  have hysn : ys.length = n.val := by rw [← hlen, ← hfst, List.length_map]
  have hdsn : ds.length = n.val := by rw [hdslen, hysn]
  have hobL := (hob.mono hx1).congr hnd'
  have hD : DomainsRead L ds Ξ := domainsRead_of_opened hP hobL (by rw [hdsn, ← (hob.length).1, hlen])
    (fun i hdi hzi => by
      have hyi : i < ys.length := by omega
      refine ⟨ys[i].2, rawTermDenotes_congr hnd' ((hrawz i hyi hzi).mono hqp3.xN.cells), ?_⟩
      have h1 := hds i hdi (by omega)
      rwa [List.append_nil, List.map_take, hfst] at h1)
  refine ⟨ds, resBody, e', r', u, by rw [← hdsn]; exact hR.peelPis,
    (returnedDomainsMatch_of_domainsRead hD hWF).2, ⟨hdenB, Defeq.right hTr, fun r₂ h₂ =>
      exprDenotes_unique_defeq hΓ (ctxEquiv_refl hΓ) (fun _ => .inl rfl) hdenB h₂ (Defeq.right hTr)⟩,
    hptB, ⟨hdenE, htyR, fun r₂ h₂ =>
      exprDenotes_unique_defeq hΓ (ctxEquiv_refl hΓ) (fun _ => .inl rfl) hdenE h₂ htyR⟩,
    hptE, Defeq.right hTr, htyR⟩

end Layered.Check
