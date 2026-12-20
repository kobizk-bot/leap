import Layered.Check.Unannotate
import Layered.Check.Independent
import Layered.Check.IndApp
import Layered.Check.Local
import Layered.Check.QuotientSteps
import Layered.Check.QuoteInv

/-!
# Positivity of a Field (`inductive::positive`)

`positive` walks a constructor field's type: while the residual mentions the block's families it
contracts the head by source β, ζ or δ, and peels a Π whose domain avoids the block and is
independent of the earlier fields, binding the domain (gadget annotations stripped) to a fresh
checker local. It accepts a residual that avoids the block, or an application of a block member
whose indices avoid it. `PosSteps` records that walk on decoded terms.

The walk keeps the engine invariant in the world of the checker's engine: the checker local of each
peel is typed by `Engine::infer_term` in that world, and each term store write moves the invariant
forward (`Inv.term_step`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem QuotePost.with_budget {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (h : QuotePost rows G Δ en en' G') (b : limits.Budget) : QuotePost rows G Δ en { en' with budget := b } G' := by
  have hW : engineWorld { en' with budget := b } = engineWorld en' := engineWorld_congr rfl rfl rfl rfl
  refine ⟨?_, h.outer.with_budget b, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known, h.locals, h.d, ?_, h.generation, h.native,
    h.verdictKnown⟩
  · rw [hW]; exact h.inv.with_budget b
  · rw [hW]; exact h.wx

theorem ExposeStep.mono {a b : scope_backend.Storage} {la lb : verified_arena.Arena level_ast.Univ}
    {rows : U32 → Option env.Decl} {raw raw' : RawTerm}
    (hn : TermArenasExtend a b) (hl : ArenaExtends la lb)
    (h : ExposeStep (termCell a) (arenaCell la) rows raw raw') :
    ExposeStep (termCell b) (arenaCell lb) rows raw raw' := by
  rcases h with h | h | ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5,
      h6.imp (fun _ _ hv => hv.mono hl), h7, ?_, h9.mono (fun _ _ hs => hs.mono hl), h10⟩)
    exact h8.mono hn.cells

/-- How `positive` walks a field type from `raw` to the residual `raw'`, binding checker locals in
order: head contractions, and Π peels whose domains avoid the block and are independent of the
earlier fields, each binding the next local `x` at the domain `A1` stripped of gadget annotations. -/
inductive PosSteps (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop) :
    RawTerm → List (U32 × RawTerm) → RawTerm → Prop
  | refl {r : RawTerm} : PosSteps nodes levels rows Avoid Indep r ([] : List _) r
  | expose {r r1 r' : RawTerm} {ps : List (U32 × RawTerm)} : ExposeStep nodes levels rows r r1 →
      PosSteps nodes levels rows Avoid Indep r1 ps r' → PosSteps nodes levels rows Avoid Indep r ps r'
  | peel {A A1 B r' : RawTerm} {x : U32} {ps : List (U32 × RawTerm)} : Avoid A → Indep A →
      (∃ unary binary, Unannotates unary binary A A1) →
      PosSteps nodes levels rows Avoid Indep (B.substOne (.free x) 0) ps r' →
      PosSteps nodes levels rows Avoid Indep (.pi A B) ((x, A1) :: ps) r'

/-- A positivity walk over the handles `positive` builds in the term store `t`: each contracted head
and each peeled Π domain, the opened body, and the gadgets that strip the peeled domain's annotation. -/
inductive PosWalk (t : term.Terms) (rows : U32 → Option env.Decl) (gs : Option inductive.Gadgets) (Avoid Indep : RawTerm → Prop) :
    U32 → RawTerm → List (U32 × RawTerm) → U32 → RawTerm → Prop
  | refl {e : U32} {r : RawTerm} : RawTermDenotes (termCell t.scope) e r →
      PosWalk t rows gs Avoid Indep e r ([] : List _) e r
  | expose {e1 e2 ef : U32} {r1 r2 rf : RawTerm} {qs : List (U32 × RawTerm)} :
      RawTermDenotes (termCell t.scope) e1 r1 → RawTermDenotes (termCell t.scope) e2 r2 →
      ExposeStep (termCell t.scope) (arenaCell t.u.levels) rows r1 r2 →
      PosWalk t rows gs Avoid Indep e2 r2 qs ef rf → PosWalk t rows gs Avoid Indep e1 r1 qs ef rf
  | peel {e a b eo ef : U32} {rA rA1 rB rf : RawTerm} {xi : U32} {qs : List (U32 × RawTerm)} :
      termCell t.scope e.val = some (.Pi a b) → RawTermDenotes (termCell t.scope) a rA →
      RawTermDenotes (termCell t.scope) b rB →
      RawTermDenotes (termCell t.scope) eo (rB.substOne (.free xi) 0) → Avoid rA → Indep rA →
      (∃ g, gs = some g ∧ GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val rA rA1) →
      PosWalk t rows gs Avoid Indep eo (rB.substOne (.free xi) 0) qs ef rf →
      PosWalk t rows gs Avoid Indep e (.pi rA rB) ((xi, rA1) :: qs) ef rf

/-- A positivity walk over handles forgets to one over raw terms. -/
theorem PosWalk.toPosSteps {t : term.Terms} {rows : U32 → Option env.Decl} {gs : Option inductive.Gadgets} {Avoid Indep : RawTerm → Prop}
    {e ef : U32} {r rf : RawTerm} {qs : List (U32 × RawTerm)} (h : PosWalk t rows gs Avoid Indep e r qs ef rf) :
    PosSteps (termCell t.scope) (arenaCell t.u.levels) rows Avoid Indep r qs rf ∧
      RawTermDenotes (termCell t.scope) ef rf := by
  induction h with
  | refl hr => exact ⟨.refl, hr⟩
  | expose _ _ hexp _ ih => exact ⟨.expose hexp ih.1, ih.2⟩
  | peel _ _ _ _ hAv hInd hg _ ih =>
    obtain ⟨g, _, _, hUn⟩ := hg
    exact ⟨.peel hAv hInd ⟨_, _, hUn⟩ ih.1, ih.2⟩

theorem PosWalk.mono {t t' : term.Terms} {rows : U32 → Option env.Decl} {gs : Option inductive.Gadgets} {Avoid Indep : RawTerm → Prop}
    (hn : TermArenasExtend t.scope t'.scope) (hl : ArenaExtends t.u.levels t'.u.levels) :
    ∀ {e ef : U32} {r rf : RawTerm} {qs : List (U32 × RawTerm)},
      PosWalk t rows gs Avoid Indep e r qs ef rf → PosWalk t' rows gs Avoid Indep e r qs ef rf := by
  intro e ef r rf qs h
  induction h with
  | refl hr => exact .refl (hr.mono hn.cells)
  | expose h1 h2 hexp _ ih => exact .expose (h1.mono hn.cells) (h2.mono hn.cells) (hexp.mono hn hl) ih
  | peel hc ha hb ho hAv hInd hg _ ih =>
    obtain ⟨g, hgs, hgOK, hUn⟩ := hg
    exact .peel (hn.cells _ _ hc) (ha.mono hn.cells) (hb.mono hn.cells) (ho.mono hn.cells) hAv hInd ⟨g, hgs, hgOK.mono hn hl, hUn⟩ ih

/-- `Checker::checked_local` (`check.rs:240-243`): an accepted call infers the local's type in the
world of the checker's engine and appends the local; the engine invariant moves to the world of the
written engine. -/
theorem checked_local_ok {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {ty r : U32} {binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.checked_local ck ty binder = Result.ok (.Ok r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, none)] ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ScopeOnly ck.en.t ck'.en.t ∧ termCell ck'.en.t.scope r.val = some (.Free x) ∧
      ck'.en.env = ck.en.env ∧ ck'.en.context = ck.en.context ∧ ck'.en.known = ck.en.known ∧
      ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ∃ τ, Replays (engineWorld ck'.en) G'.locals Δ (.infer .full CEnv.empty ty τ) := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨rr, en1⟩, hi, h⟩ := bind_eq_ok h
  cases rr with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    unfold nbe.Engine.infer_term at hi
    obtain ⟨⟨ri, eni⟩, hinf, hi⟩ := bind_eq_ok hi
    have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
    have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
    obtain ⟨G1, hp1, hinfOut⟩ :=
      engine_infer_sound (engineWorld ck.en) hinv hroot CEnv.Below.root hrootA hinf
    cases ri with
    | Err failure =>
      obtain ⟨_, he⟩ := verdict_err (f := failure) hi
      cases he
    | Ok val =>
      obtain ⟨-, rfl⟩ := verdict_ok (v := val) hi
      obtain ⟨τ, -, -, -, hvEv⟩ := hinfOut
      have hvEv' : ScopedEvidence (engineWorld ck.en) G1 (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT ty)
          Δ.scope (.infer .full CEnv.empty ty τ) := hvEv
      have hR : Replays (engineWorld ck.en) G1.locals Δ (.infer .full CEnv.empty ty τ) :=
        Replays.of_frames (fun Δ' hf => ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _)
          (fun _ _ _ h => h) Δ' hf) (evalOrigin_allows_of_env hrootA)
      obtain ⟨ho1, hW1⟩ := ho.of_post hp1
      have hinv1 : Inv (engineWorld en1) G1 Δ en1 := hW1 ▸ hp1.inv
      obtain ⟨⟨i, self1⟩, hloc, h⟩ := bind_eq_ok h
      obtain ⟨hri, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hri
      have hsc := checker_local_scope hloc
      obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ :=
        checker_local_ok (ck := { ck with en := en1 }) ho1.store hloc
      obtain ⟨hinv2, ho2, hX2⟩ := hinv1.term_step ho1 hlv hst (by rw [hu]; exact ho1.levels)
        (ho1.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
      have hq2 : QuotePost rows G1 Δ en1 { en1 with t := t', locals := lv, local_binders := lb } G1 :=
        ⟨hinv2, ho2, .refl _, .refl _ _, hxt, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl, ⟨_, hlv⟩, rfl,
          hX2, rfl, rfl, rfl⟩
      have hq := (QuotePost.of_engine ho hp1).trans hq2
      refine ⟨x, ?_, ?_, hst, ?_, ?_, hcell, hp1.sameEnv, hp1.sameSynContext, hp1.sameKnown, rfl,
        G1, hq, τ, hR.mono hq.wx (fun _ _ _ h => h)⟩
      · rw [hx]; change en1.locals.val.length = _; rw [hp1.sameLocalsVec]
      · change lv.val = _; rw [hlv]; change en1.locals.val ++ _ = _; rw [hp1.sameLocalsVec]
      · change TermArenasExtend ck.en.t.scope t'.scope; rw [← hp1.sameT]; exact hxt
      · change ScopeOnly ck.en.t t'; rw [← hp1.sameT]; exact hsc

/-- What an accepting `positive` started in checker `c` with handles `xs` certifies about the walk
from `raw`, read in the final checker `ck'`: the peeled locals are the next ones after `c`'s, a
clean residual for `none`, and for `some (e', xs')` the handles `xs'` extending `xs` by the peeled
locals and a residual `e'` that applies a block member to the parameters and to indices avoiding the
block. -/
def PosOutcome (c ck' : check.Checker) (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop)
    (inds : Slice inductive.Ind) (params levels : Slice U32) (e : U32) (raw : RawTerm) (xs : alloc.vec.Vec U32)
    (o : Option (U32 × alloc.vec.Vec U32)) : Prop :=
  ∃ raw' ps, PosSteps (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows Avoid Indep raw ps raw' ∧
    (∀ k (hk : k < ps.length), (ps[k]'hk).1.val = c.en.locals.val.length + k) ∧
    (o = none → Avoid raw' ∧ Indep raw') ∧
    (∀ e' xs', o = some (e', xs') → RawTermDenotes (termCell ck'.en.t.scope) e' raw' ∧ Indep raw' ∧
      xs'.val.take xs.val.length = xs.val ∧
      List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) (xs'.val.drop xs.val.length) ps ∧
      ∃ (i : Nat) (ind : inductive.Ind), inds.val[i]? = some ind ∧
        (RawTerm.spine raw').1 = .const ind.d.name levels.val ∧
        (RawTerm.spine raw').2.length = params.val.length + ind.indices.val ∧
        List.Forall₂ (RawTermDenotes (termCell ck'.en.t.scope)) params.val
          ((RawTerm.spine raw').2.take params.val.length) ∧
        ∀ r ∈ (RawTerm.spine raw').2.drop params.val.length, Avoid r) ∧
    (GadgetsInv c.en.t rows c.gadgets → ∃ ef, PosWalk ck'.en.t rows ck'.gadgets Avoid Indep e raw ps ef raw' ∧
      ∀ e' xs', o = some (e', xs') → ef = e')

/-- The checker state `positive` keeps: the term store invariants, the environment, context and known
constants, arenas that only grow, and checker locals that are only appended to. -/
def PosState (c ck' : check.Checker) (rows : U32 → Option env.Decl) : Prop :=
  StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    EnvOK ck'.en.t ck'.en.env ck'.en.context rows ∧
    TermArenasExtend c.en.t.scope ck'.en.t.scope ∧ ArenaExtends c.en.t.u.levels ck'.en.t.u.levels ∧
    ck'.en.env = c.en.env ∧ ck'.en.context = c.en.context ∧ ck'.en.known = c.en.known ∧
    (GadgetsInv c.en.t rows c.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
    GadgetsStep c ck' ∧ ∃ added, ck'.en.locals.val = c.en.locals.val ++ added

macro "pos_err" hs:ident h:ident hro:ident : tactic => `(tactic| (
  unwind $hs:ident
  all_goals (
    cases Result.ok_injective $hs:ident
    simp only at $h:ident
    have hbad := (Prod.mk.inj (Result.ok_injective $h:ident)).1
    first | cases hbad.trans $hro:ident | cases hbad)))

/-- `inductive::positive` loop (`inductive.rs:253-288`). -/
theorem positive_loop_ok (rows : U32 → Option env.Decl)
    (ev : env.Environment) (cx : synthetic.Context) (nodes0 : scope_backend.Storage)
    (inds : Slice inductive.Ind) (params levels earlier : Slice U32) (argument : U32 × Usize)
    (names : alloc.vec.Vec U32) (hnames : names.val = inds.val.map (·.d.name)) :
    ∀ (c : check.Checker) (e : U32) (xs : alloc.vec.Vec U32)
      (r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic))
      (ck' : check.Checker),
      inductive.positive_loop inds params levels earlier c e xs argument names = Result.ok (r, ck') →
      ∀ o, r = .Ok o → c.en.env = ev → c.en.context = cx →
      StoreOK c.en.t.u.levels c.en.t.scope → LevelArenaWF c.en.t.u.levels → InstOK c.en.t →
      EnvOK c.en.t ev cx rows → TermArenasExtend nodes0 c.en.t.scope →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → ∀ raw, RawTermDenotes (termCell c.en.t.scope) e raw →
        (∃ G', QuotePost rows G Δ c.en ck'.en G') ∧
        PosState c ck' rows ∧
        PosOutcome c ck' rows
          (fun a => ¬ Occ (alloc.vec.Vec.deref names).val
            (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref names) = Result.ok true)
            (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref names) = Result.ok true) a)
          (fun a => ∀ x ∈ earlier.val, ∀ i, termCell nodes0 x.val = some (.Free i) → ¬ FreeIn i a)
          inds params levels e raw xs o := by
  partial_induct inductive.positive_loop
  intro loop ih c e xs r ck' h o hro hev hcx hok hlw hinst hE hx0 G Δ hinv ho raw hr
  dsimp only at h
  obtain ⟨occurs, hocc, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr p =>
    simp only at h
    cases Result.ok_injective h
    cases occurs with
    | true =>
      simp only [↓reduceIte] at hs1
      cases Result.ok_injective hs1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨ri, hri, hs1⟩ := bind_eq_ok hs1
      obtain ⟨bb, hbb, hs1⟩ := bind_eq_ok hs1
      cases bb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases hro
        cases ri with
        | Err _ => simp [core.result.Result.is_ok] at hbb
        | Ok u =>
          have havoid := has_occ_false hok.terms.store hr hocc
          rw [hev] at havoid
          have hind := independent_sound hok.terms hr hri
          refine ⟨⟨G, QuotePost.refl hinv ho⟩, ⟨hok, hlw, hinst, by rw [hev, hcx]; exact hE, TermArenasExtend.refl _,
            ArenaExtends.refl _, rfl, rfl,
            rfl, fun hg => hg, .inl rfl, [], by simp⟩, raw, [], .refl, fun k hk => absurd hk (by simp),
            fun _ => ⟨havoid, fun x hx i hi => hind x hx i (hx0.cells _ _ hi)⟩, fun _ _ hs => (by cases hs),
            fun _ => ⟨e, .refl hr, fun _ _ hs => (by cases hs)⟩⟩
  | inl _ =>
    simp only at h
    obtain ⟨⟨o1, ck1⟩, hexp, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hck1, hx1, hl1, hok1, hlw1, hinst1, hexpo⟩ :=
      expose_head_ok (ctx := cx) (rows := rows) hok hlw hinst (by rw [hev]; exact hE) hr hexp
    have henv1 : ck1.en.env = c.en.env := by rw [hck1]
    have hctx1 : ck1.en.context = c.en.context := by rw [hck1]
    have hkn1 : ck1.en.known = c.en.known := by rw [hck1]
    have hloc1 : ck1.en.locals = c.en.locals := by rw [hck1]
    have hgad1 : ck1.gadgets = c.gadgets := by rw [hck1]
    have hE1 : EnvOK ck1.en.t ev cx rows := hE.grow hx1 hlw.mem hlw1.mem hl1
    have hr1 : RawTermDenotes (termCell ck1.en.t.scope) e raw := hr.mono hx1.cells
    have hx01 : TermArenasExtend nodes0 ck1.en.t.scope := hx0.trans hx1
    have hq1 : QuotePost rows G Δ c.en ck1.en G := by
      obtain ⟨hi, hoo, hX⟩ := Layered.Nbe.Physical.Inv.term_step hinv ho (t' := ck1.en.t) (lv := c.en.locals)
        (lb := c.en.local_binders) (xs := []) (by simp) hok1 hlw1 hinst1 hx1 hl1
      have he := congrArg check.Checker.en hck1
      rw [he]
      exact QuotePost.of_terms hi hoo hx1 hl1 hX
    have hinv1 : Inv (engineWorld ck1.en) G Δ ck1.en ∧ OuterOK rows ck1.en := ⟨hq1.inv, hq1.outer⟩
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases o1 with
    | some contractum =>
      obtain ⟨raw1, hraw1, hstep⟩ := hexpo contractum rfl
      obtain ⟨⟨rb, bud⟩, hbeat, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases rb with
      | Err _ =>
        cases Result.ok_injective hs2
        simp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases hro
      | Ok _ =>
        cases Result.ok_injective hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have budgetWorld : engineWorld { ck1.en with budget := bud } = engineWorld ck1.en :=
          engineWorld_congr rfl rfl rfl rfl
        have budgetInv : Inv (engineWorld { ck1.en with budget := bud }) G Δ
            { ck1.en with budget := bud } := by
          rw [budgetWorld]
          exact hinv1.1.with_budget bud
        obtain ⟨⟨GR, hqR⟩, ⟨hsok, hslw, hsinst, hsE, hsx, hsl, hsenv, hsctx, hskn, hsG, cache, added, hadded⟩,
            raw', ps, hsteps, hfresh, hnone, hsome, hwalk⟩ :=
          ih _ _ _ _ _ h o hro (henv1.trans hev) (hctx1.trans hcx) hok1 hlw1 hinst1 hE1 hx01 G Δ
            budgetInv (hinv1.2.with_budget bud) raw1 hraw1
        refine ⟨⟨GR, (hq1.with_budget bud).trans hqR⟩, ⟨hsok, hslw, hsinst, hsE, hx1.trans hsx, hl1.trans hsl, hsenv.trans henv1, hsctx.trans hctx1,
          hskn.trans hkn1, fun hg => hsG (hg.of_eq hgad1 hx1 hl1 : GadgetsInv ck1.en.t rows ck1.gadgets),
          GadgetsStep.trans (.inl hgad1) cache hok1.terms.store hsok.terms.store hsx hsl hsenv hsctx, added,
          by rw [hadded]; change ck1.en.locals.val ++ _ = _; rw [hloc1]⟩,
          raw', ps, .expose (hstep.mono hsx hsl) hsteps, fun k hk => ?_, hnone, hsome, fun hg => ?_⟩
        · rw [hfresh k hk]; change ck1.en.locals.val.length + k = _; rw [hloc1]
        · obtain ⟨ef, hw, hef⟩ := hwalk (hg.of_eq hgad1 hx1 hl1)
          exact ⟨ef, .expose (hr.mono (hx1.trans hsx).cells) (hraw1.mono hsx.cells) (hstep.mono hsx hsl) hw, hef⟩
    | none =>
      simp only at hs2
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
      simp only [lift, bind_ok] at hs2
      obtain ⟨n, hn, hs2⟩ := bind_eq_ok hs2
      obtain ⟨node, hcell⟩ := rawTermDenotes_cell hr1
      split at hs2
      · -- `Π a b`: peel a clean domain
        rename_i a b
        have view := view_node_cell hok1.terms.store.packed hok1.terms.store.extra hn hcell
        subst node
        obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hr1
        obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hs2
          pos_err hs2 h hro
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          obtain ⟨ri, hri, hs2⟩ := bind_eq_ok hs2
          cases ri with
          | Err _ =>
            cases Result.ok_injective hs2
            simp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hro
          | Ok u =>
            simp only at hs2
            obtain ⟨⟨a1, ckg⟩, hun, hs2⟩ := bind_eq_ok hs2
            simp only [Aeneas.Std.uncurry_apply_pair] at hs2
            obtain ⟨g, rfl, hsomeg, hnoneg, hunr⟩ := unannotated_ok hok1.terms.store hun
            obtain ⟨A1, hA1, hUn⟩ := hunr ra hra
            obtain ⟨⟨r1, ck2⟩, hcl, hs2⟩ := bind_eq_ok hs2
            simp only [Aeneas.Std.uncurry_apply_pair] at hs2
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs2
              simp only at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              cases hro
            | Ok val =>
              obtain ⟨x, hxlen, hloc2, hok2, hx2, hsc2, hcellv, henv2, hctx2, hkn2, hgad2, G2, hq2, -, -⟩ :=
                checked_local_ok (ck := { ck1 with gadgets := some g }) hinv1.1 hinv1.2 hcl
              obtain ⟨xs1, hpush, hs2⟩ := bind_eq_ok hs2
              have hxs1 := Layered.Nbe.vec_push hpush
              obtain ⟨⟨e1, t3⟩, hsub, hs2⟩ := bind_eq_ok hs2
              simp only [Aeneas.Std.uncurry_apply_pair] at hs2
              cases Result.ok_injective hs2
              simp only [Aeneas.Std.uncurry_apply_pair] at h
              obtain ⟨hso, hok3, hx3, hsubraw⟩ :=
                terms_subst_ok hok2 (hrb.mono hx2.cells) (.free hcellv) hsub
              have hu3 : t3.u = ck1.en.t.u := by
                rw [hso, hsc2.u]
              have hlw3 : LevelArenaWF t3.u.levels := by rw [hu3]; exact hlw1
              have hinst3 : InstOK t3 :=
                (hinst1.scope_grow hsc2 hx2).scope_grow hso hx3
              have hx13 : TermArenasExtend ck1.en.t.scope t3.scope := hx2.trans hx3
              have hl13 : ArenaExtends ck1.en.t.u.levels t3.u.levels := by rw [hu3]; exact ArenaExtends.refl _
              have hE3 : EnvOK t3 ev cx rows := hE1.grow hx13 hlw1.mem hlw3.mem hl13
              have havoidA := has_occ_false hok1.terms.store hra hb1
              rw [henv1, hev] at havoidA
              have hindA := independent_sound hok1.terms hra hri
              have hinv3 : Inv (engineWorld ({ ck2 with en := { ck2.en with t := t3 } } : check.Checker).en) G2 Δ
                    ({ ck2 with en := { ck2.en with t := t3 } } : check.Checker).en ∧
                  OuterOK rows ({ ck2 with en := { ck2.en with t := t3 } } : check.Checker).en ∧
                  QuotePost rows G2 Δ ck2.en { ck2.en with t := t3 } G2 := by
                obtain ⟨hi, hoo, hX⟩ := hq2.inv.term_step hq2.outer (t' := t3) (lv := ck2.en.locals)
                  (lb := ck2.en.local_binders) (xs := []) (by simp) hok3 hlw3 hinst3 hx3
                  (by rw [hso]; exact ArenaExtends.refl _)
                exact ⟨hi, hoo, QuotePost.of_terms hi hoo hx3 (by rw [hso]; exact ArenaExtends.refl _) hX⟩
              obtain ⟨⟨GR, hqR⟩, ⟨hsok, hslw, hsinst, hsE, hsx, hsl, hsenv, hsctx, hskn, hsG, cache, added, hadded⟩,
                  raw', ps, hsteps, hfresh, hnone, hsome, hwalk⟩ :=
                ih _ _ _ _ _ h o hro (henv2.trans (henv1.trans hev)) (hctx2.trans (hctx1.trans hcx)) hok3 hlw3
                  hinst3 hE3 (hx01.trans hx13) G2 Δ hinv3.1 hinv3.2.1 _ hsubraw
              have hlocs : ck'.en.locals.val = c.en.locals.val ++ ((a1, none) :: added) := by
                rw [hadded]; change ck2.en.locals.val ++ _ = _; rw [hloc2]
                change (ck1.en.locals.val ++ _) ++ _ = _; rw [hloc1]; simp
              have hxv : x.val = c.en.locals.val.length := by rw [hxlen]; change ck1.en.locals.val.length = _; rw [hloc1]
              have hl3 : (({ ck2 with en := { ck2.en with t := t3 } } : check.Checker).en.locals.val.length) =
                  c.en.locals.val.length + 1 := by
                change ck2.en.locals.val.length = _; rw [hloc2]; change (ck1.en.locals.val ++ _).length = _
                rw [hloc1]; simp
              have hxf : TermArenasExtend ck2.en.t.scope ck'.en.t.scope := hx3.trans hsx
              refine ⟨⟨GR, hq1.trans (hq2.trans (hinv3.2.2.trans hqR))⟩,
                ⟨hsok, hslw, hsinst, hsE, hx1.trans (hx13.trans hsx), hl1.trans (hl13.trans hsl),
                hsenv.trans (henv2.trans henv1), hsctx.trans (hctx2.trans hctx1),
                hskn.trans (hkn2.trans hkn1),
                fun hg => hsG ((gadgets_after hok1.terms.store (by rw [henv1, hev]; exact hE1.table)
                  (hg.of_eq hgad1 hx1 hl1) hsomeg hnoneg).of_eq hgad2 hx13 hl13 : GadgetsInv t3 rows ck2.gadgets),
                GadgetsStep.trans (.inl hgad1)
                  (GadgetsStep.of_call hsomeg hnoneg (cache.keep hgad2) hok1.terms.store hsok.terms.store (hx13.trans hsx) (hl13.trans hsl)
                    (hsenv.trans henv2) (hsctx.trans hctx2))
                  hok1.terms.store hsok.terms.store (hx13.trans hsx) (hl13.trans hsl) (hsenv.trans henv2) (hsctx.trans hctx2), _, hlocs⟩,
                raw', (x, A1) :: ps, .peel havoidA (fun y hy i hi => hindA y hy i (hx01.cells _ _ hi)) ⟨_, _, hUn⟩ hsteps,
                fun k hk => ?_, hnone, fun e' xs' hs => ?_, fun hg => ?_⟩
              rotate_left 2
              · have hgI3 : GadgetsInv t3 rows ck2.gadgets :=
                  (gadgets_after hok1.terms.store (by rw [henv1, hev]; exact hE1.table)
                    (hg.of_eq hgad1 hx1 hl1) hsomeg hnoneg).of_eq hgad2 hx13 hl13
                obtain ⟨ef, hw, hef⟩ := hwalk hgI3
                exact ⟨ef, .peel ((hx13.trans hsx).cells _ _ hcell) (hra.mono (hx13.trans hsx).cells) (hrb.mono (hx13.trans hsx).cells)
                  (hsubraw.mono hsx.cells) havoidA (fun y hy i hi => hindA y hy i (hx01.cells _ _ hi))
                  ⟨g, cache.keep hgad2, (hgI3 g hgad2).mono hsx hsl, hUn⟩ hw, hef⟩
              · cases k with
                | zero => exact hxv
                | succ k =>
                  have := hfresh k (by simpa using hk)
                  rw [hl3] at this
                  simp only [List.getElem_cons_succ]
                  omega
              · obtain ⟨h1, h2, htake, hfor, h5⟩ := hsome e' xs' hs
                rw [hxs1] at htake hfor
                have hdecomp : xs'.val = xs.val ++ ([val] ++ xs'.val.drop (xs.val ++ [val]).length) := by
                  conv_lhs => rw [← List.take_append_drop (xs.val ++ [val]).length xs'.val]
                  rw [htake, List.append_assoc]
                refine ⟨h1, h2, ?_, ?_, h5⟩
                · rw [hdecomp, List.take_left]
                · have hsplit : xs'.val.drop xs.val.length = val :: xs'.val.drop (xs.val ++ [val]).length := by
                    conv_lhs => rw [hdecomp]
                    rw [List.drop_left]; rfl
                  rw [hsplit]
                  refine .cons ⟨a1, none, hxf.cells _ _ hcellv, ?_, hA1.mono (hx13.trans hsx).cells⟩ hfor
                  rw [hlocs, hxv]; simp
      · -- any other head: an application of a block member
        obtain ⟨⟨o2, ck3⟩, hia, hs3⟩ := bind_eq_ok hs2
        clear hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at hs3
        split at hs3
        case isFalse => pos_err hs3 h hro
        rename_i hc
        cases o2 with
        | none => cases hc
        | some p =>
          obtain ⟨i, idxs⟩ := p
          obtain ⟨rfl, ind, hind, hhead, hlen, hpar, -, ns, hns, havoid⟩ :=
            ind_app_some hok1.terms.store hr1 hia
          obtain ⟨ri, hri, hs3⟩ := bind_eq_ok hs3
          cases ri with
          | Err _ =>
            cases Result.ok_injective hs3
            simp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hro
          | Ok u =>
            cases Result.ok_injective hs3
            simp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hro
            have hind' := independent_sound hok1.terms hr1 hri
            have hnsEq : ns = alloc.vec.Vec.deref names :=
              Slice.ext _ _ (by rw [hns]; simp [alloc.vec.Vec.deref, hnames])
            rw [hnsEq, henv1, hev] at havoid
            refine ⟨⟨G, hq1⟩, ⟨hok1, hlw1, hinst1, by rw [henv1, hctx1, hev, hcx]; exact hE1,
              hx1, hl1, henv1, hctx1, hkn1, fun hg => hg.of_eq hgad1 hx1 hl1,
              .inl hgad1, [], by rw [hloc1]; simp⟩, raw, [], .refl, fun k hk => absurd hk (by simp), fun hn => by simp at hn,
              fun e' xs' hs => ?_, fun _ => ⟨e, .refl hr1, fun _ _ hs => by cases hs; rfl⟩⟩
            cases hs
            exact ⟨hr1, fun y hy j hj => hind' y hy j (hx01.cells _ _ hj), by simp, by simp, i.val, ind, hind, hhead,
              hlen, hpar, havoid⟩

/-- `inductive::positive` (`inductive.rs:241-289`). -/
theorem positive_ok {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32} {xs : alloc.vec.Vec U32}
    {argument : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {o : Option (U32 × alloc.vec.Vec U32)}
    (h : inductive.positive ck e inds params levels earlier xs argument = Result.ok (r, ck')) (hro : r = .Ok o)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hlw : LevelArenaWF ck.en.t.u.levels) (hinst : InstOK ck.en.t)
    (hE : EnvOK ck.en.t ck.en.env ck.en.context rows) {G : Ghost} {Δ : Ctx}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    {raw : RawTerm} (hr : RawTermDenotes (termCell ck.en.t.scope) e raw) :
    (∃ G', QuotePost rows G Δ ck.en ck'.en G') ∧
    PosState ck ck' rows ∧ ∃ names : alloc.vec.Vec U32, names.val = inds.val.map (·.d.name) ∧
      PosOutcome ck ck' rows
        (fun a => ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ ck.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ ck.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a)
        (fun a => ∀ x ∈ earlier.val, ∀ i, termCell ck.en.t.scope x.val = some (.Free i) → ¬ FreeIn i a)
        inds params levels e raw xs o := by
  unfold inductive.positive at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at h
  obtain ⟨names, hnames, h⟩ := bind_eq_ok h
  have hnv : names.val = inds.val.map (·.d.name) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hnames
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hnames
    obtain ⟨l, hl, hnames⟩ := bind_eq_ok hnames
    have hl' := iterToList_spec (map_pops
      (f := inductive.positive.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (x : inductive.Ind) => x.d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
    split at hnames
    · cases Result.ok_injective hnames
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at hnames
  obtain ⟨hInv, hst, hout⟩ := positive_loop_ok rows ck.en.env ck.en.context ck.en.t.scope inds
    params levels earlier argument names hnv ck e xs r ck' h o hro rfl rfl hok hlw hinst hE (TermArenasExtend.refl _)
    G Δ hinv ho raw hr
  exact ⟨hInv, hst, names, hnv, hout⟩

end Layered.Check
