import Layered.Check.TermStep

/-!
# An engine's world under an authorization mode

The checker's engine reads native arithmetic as its world authorizes it (`engineWorld`); the native verifier's engine
authorizes none (`natFree`). `worldIn A en` is the one or the other. `OuterOKIn A rows en` is what that world needs to
match the engine: the facts of `OuterOK`, with the reserved-safety condition on authorized operations only where
operations are authorized. Term store writes and engine calls keep both in either mode.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A world without native authorization. -/
def natFree (W : World) : World := { W with authorized := fun _ => False }

/-- The world of an engine with native authorization (`true`) or without (`false`). -/
noncomputable def worldIn (A : Bool) (en : nbe.Engine) : World := cond A (engineWorld en) (natFree (engineWorld en))

theorem worldIn_node (A : Bool) (en : nbe.Engine) : (worldIn A en).node = (engineWorld en).node := by
  cases A <;> rfl

theorem worldIn_congr (A : Bool) {en en' : nbe.Engine} (h : engineWorld en' = engineWorld en) :
    worldIn A en' = worldIn A en := by
  cases A <;> simp only [worldIn, cond, h]

/-- The reserved-safety condition on authorized operations, under a mode. -/
def NatIn : Bool → nbe.Engine → Prop
  | true, en => ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en)
  | false, _ => True

/-- What the world of an engine needs to match it under a mode. -/
structure OuterOKIn (A : Bool) (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  nodes : NodeOverlayOK en
  declMeta : DeclMetaAgrees en.decl_meta en.env
  env : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  nat : NatIn A en

theorem OuterOK.toIn {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en) :
    ∀ A, OuterOKIn A rows en
  | true => ⟨h.store, h.levels, h.inst, h.nodes, h.declMeta, h.env, h.known, h.nat⟩
  | false => ⟨h.store, h.levels, h.inst, h.nodes, h.declMeta, h.env, h.known, trivial⟩

theorem OuterOKIn.toOuter {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOKIn true rows en) :
    OuterOK rows en := by
  exact ⟨h.store, h.levels, h.inst, h.nodes, h.declMeta, h.env, h.known, h.nat⟩

theorem OuterOKIn.world {A : Bool} {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOKIn A rows en) :
    WorldMatches (worldIn A en) en := by
  cases A
  · exact engineWorld_matches_with_authorization h.store h.levels h.nodes h.declMeta h.env h.known
      (fun _ => False) (fun _ h => h.elim)
  · exact OuterOK.world h.toOuter

/-- An engine call keeps the engine's world under a mode, and what it needs to match the engine. -/
theorem OuterOKIn.of_post {A : Bool} {rows : U32 → Option env.Decl} {W : World} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} (ho : OuterOKIn A rows en) (hp : EnginePost W G Δ en en' G') :
    OuterOKIn A rows en' ∧ worldIn A en' = worldIn A en := by
  have hW : engineWorld en' = engineWorld en :=
    engineWorld_congr hp.sameT hp.sameEnv hp.sameSynContext hp.sameKnown
  have hnodes : NodeOverlayOK en' :=
    ⟨fun k x h => by rw [hp.samePacked] at h; rw [hp.sameT]; exact ho.nodes.1 k x h,
      fun k x h => by rw [hp.sameExtra] at h; rw [hp.sameT]; exact ho.nodes.2 k x h⟩
  refine ⟨⟨by rw [hp.sameT]; exact ho.store, by rw [hp.sameT]; exact ho.levels, by rw [hp.sameT]; exact ho.inst,
    hnodes, by rw [hp.sameDeclMeta, hp.sameEnv]; exact ho.declMeta,
    by rw [hp.sameT, hp.sameEnv, hp.sameSynContext]; exact ho.env,
    by rw [hp.sameEnv, hp.sameSynContext, hp.sameKnown]; exact ho.known, ?_⟩, worldIn_congr A hW⟩
  cases A
  · trivial
  · change ∀ n, (engineWorld en').authorized n → NatReservedOK (engineWorld en')
    rw [hW]; exact ho.nat

theorem OuterOKIn.with_depths {A : Bool} {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : OuterOKIn A rows en) (d depth : U32) : OuterOKIn A rows { en with d := d, depth := depth } :=
  { h with nat := by cases A <;> exact h.nat }

/-- Without native authorization, the world of an engine whose term arenas extend `M`'s, over the same
environment and known constants, extends the world of `M`. -/
theorem natFree_engineWorld_extends {M F : nbe.Engine}
    (hxN : TermArenasExtend M.t.scope F.t.scope) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (henv : F.env = M.env) (hkn : F.known = M.known) :
    WorldExtends (natFree (engineWorld M)) (natFree (engineWorld F)) := by
  have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) :=
    funext fun _ => view_name_env (show (engineView F).env = (engineView M).env from henv)
  have hnat : (engineWorld F).natOp = (engineWorld M).natOp := by
    unfold engineWorld
    rw [hname]
  refine ⟨fun e n h => hxN.cells _ _ h, fun l u h => hxL _ _ h, fun l u h => ?_, fun n d h => ?_, ?_,
    fun n op h => ?_, fun n h => h.elim⟩
  · change (engineWorld F).level l = some u
    change (engineWorld M).level l = some u at h
    rw [engineWorld_level] at h ⊢
    exact h.mono (fun i x hx => hxL i x hx)
  · change (engineWorld F).decl n = some d
    rw [engineWorld_decl_env henv]
    exact h
  · change (engineWorld F).known = (engineWorld M).known
    unfold engineWorld
    exact hkn
  · change (engineWorld F).natOp n = some op
    rw [hnat]
    exact h

/-- The world of an engine whose term arenas extend `M`'s, over the same environment and known constants,
extends the world of `M` under a mode; with native authorization on, authorization must persist. -/
theorem worldIn_extends {A : Bool} {M F : nbe.Engine}
    (hxN : TermArenasExtend M.t.scope F.t.scope) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (henv : F.env = M.env) (hkn : F.known = M.known) (hauth : A = true → NativeAuthorizedPersists M F) :
    WorldExtends (worldIn A M) (worldIn A F) := by
  cases A
  · exact natFree_engineWorld_extends hxN hxL henv hkn
  · exact engineWorld_extends hxN hxL henv hkn (hauth rfl)

/-- The engine invariant does not read the locals past those its ghost records, nor the local binders:
it carries along a world extension that reflects native operations to an engine with extended terms and
appended locals that the extended world matches. -/
theorem _root_.Layered.Nbe.Physical.Inv.with_terms_locals {W W' : World} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {t' : term.Terms} {lv : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {xs : List (U32 × Option U32)} (h : Inv W G Δ en)
    (hX : WorldExtends W W') (href : ∀ n op, W'.natOp n = some op → W.natOp n = some op)
    (hw : WorldMatches W' { en with t := t', locals := lv, local_binders := lb })
    (hlv : lv.val = en.locals.val ++ xs) :
    Inv W' G Δ { en with t := t', locals := lv, local_binders := lb } := by
  have hex := h.extra.mono_world hX href
  have hopen : OpenLocalsOK W' G Δ { en with t := t', locals := lv, local_binders := lb } := by
    intro lid l hl
    obtain ⟨ty, hget, hev⟩ := hex.openLocals lid l hl
    refine ⟨ty, ?_, hev⟩
    have hlt : l.index < en.locals.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    change lv.val[l.index]? = _
    rw [hlv, List.getElem?_append_left hlt]
    exact hget
  exact { h with
    world := hw
    binders := h.binders.mono_world hX h.closureOrigin.2.2
    intern := fun f active => (h.intern f active).mono_world hX h.closureOrigin.2.2
    reverseKeys := fun m active i key ge live mem =>
      (h.reverseKeys m active i key ge live mem).mono_world hX
    cache := h.cache.mono_world hX
    valsClass := h.valsClass.mono_world hX
    closureOrigin := h.closureOrigin.mono_world hX
    localEval := h.localEval.mono_world hX
    trialEvals := h.trialEvals.mono_world hX
    frame := ⟨h.frame.context, h.frame.params, h.frame.scope, h.frame.unsafe_, h.frame.scopeEntry,
      h.frame.scopeNeZero, h.frame.scopeNeAny⟩
    extra := { hex with openLocals := hopen } }

/-- The recognized native operations of an engine's world read the environment's names, not the term
store, the locals or the local binders. -/
theorem worldIn_natOp_step {A : Bool} {en : nbe.Engine} {t' : term.Terms}
    {lv : alloc.vec.Vec (U32 × Option U32)} {lb : alloc.vec.Vec (U32 × U32)} :
    (worldIn A { en with t := t', locals := lv, local_binders := lb }).natOp = (worldIn A en).natOp := by
  have hname : nbe.View.name (engineView { en with t := t', locals := lv, local_binders := lb }) =
      nbe.View.name (engineView en) :=
    funext fun _ => view_name_env (show (engineView _).env = (engineView en).env from rfl)
  cases A <;>
    (change (engineWorld { en with t := t', locals := lv, local_binders := lb }).natOp = (engineWorld en).natOp
     unfold engineWorld
     rw [hname])

/-- The engine's node and extra slices agree with every term store whose arenas extend its own. -/
theorem NodeOverlayOK.extend {en : nbe.Engine} {t' : term.Terms} {lv : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} (h : NodeOverlayOK en) (hxN : TermArenasExtend en.t.scope t'.scope) :
    NodeOverlayOK { en with t := t', locals := lv, local_binders := lb } := by
  exact ⟨fun k x hk => hxN.packed _ _ (h.1 k x hk), fun k x hk => hxN.extra _ _ (h.2 k x hk)⟩

/-- A term store write that extends the arenas, together with appending checker locals, keeps `OuterOKIn` and
carries `Inv` to the world of the written engine under the same mode, which extends the world of the original one. -/
theorem _root_.Layered.Nbe.Physical.Inv.term_stepIn {A : Bool} (hF : A = true → NativeAuthorizedFrame)
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    {lv : alloc.vec.Vec (U32 × Option U32)} {lb : alloc.vec.Vec (U32 × U32)} {xs : List (U32 × Option U32)}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hlv : lv.val = en.locals.val ++ xs)
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hxN : TermArenasExtend en.t.scope t'.scope) (hxL : ArenaExtends en.t.u.levels t'.u.levels) :
    Inv (worldIn A { en with t := t', locals := lv, local_binders := lb }) G Δ
        { en with t := t', locals := lv, local_binders := lb } ∧
      OuterOKIn A rows { en with t := t', locals := lv, local_binders := lb } ∧
      WorldExtends (worldIn A en) (worldIn A { en with t := t', locals := lv, local_binders := lb }) := by
  have hxw : WorldExtends (worldIn A en) (worldIn A { en with t := t', locals := lv, local_binders := lb }) :=
    worldIn_extends hxN hxL rfl rfl (fun hA n hm =>
      ((hF hA) en.t t' en.env en.context rows n ho.store ho.levels ho.env hxN hxL).mpr hm)
  have hnat : NatIn A { en with t := t', locals := lv, local_binders := lb } := by
    cases A
    · trivial
    · have hold : ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en) := ho.nat
      intro n hauth
      obtain ⟨⟨op, s, hn, hop⟩, hm⟩ := hauth
      have hn' : nbe.View.name (engineView en) n = Result.ok s := by
        rw [← view_name_env (show (engineView { en with t := t', locals := lv, local_binders := lb }).env =
          (engineView en).env from rfl)]
        exact hn
      have hxw' : WorldExtends (engineWorld en)
          (engineWorld { en with t := t', locals := lv, local_binders := lb }) := hxw
      have mono : NatReservedOK (engineWorld en) →
          NatReservedOK (engineWorld { en with t := t', locals := lv, local_binders := lb }) := by
        rintro ⟨hz, hs⟩
        refine ⟨fun z hz' => ?_, fun s hs' => ?_⟩
        · rw [hxw'.known] at hz' ⊢
          obtain ⟨hk, d, hd, hsafe⟩ := hz z hz'
          exact ⟨hk, d, hxw'.decl _ _ hd, hsafe⟩
        · rw [hxw'.known] at hs' ⊢
          obtain ⟨hk, d, hd, hsafe⟩ := hs s hs'
          exact ⟨hk, d, hxw'.decl _ _ hd, hsafe⟩
      exact mono (hold n ⟨⟨op, s, hn', hop⟩,
        ((hF rfl) en.t t' en.env en.context rows n ho.store ho.levels ho.env hxN hxL).mp hm⟩)
  have ho' : OuterOKIn A rows { en with t := t', locals := lv, local_binders := lb } :=
    ⟨hok, hlw, hinst, ho.nodes.extend hxN, ho.declMeta, ho.env.grow hxN ho.levels.mem hlw.mem hxL, ho.known, hnat⟩
  exact ⟨Inv.with_terms_locals hinv hxw (fun n op h => by rwa [worldIn_natOp_step] at h) ho'.world hlv,
    ho', hxw⟩

/-- `Terms::node` on an engine's terms, under a mode. -/
theorem _root_.Layered.Nbe.Physical.Inv.node_stepIn {A : Bool} (hF : A = true → NativeAuthorizedFrame)
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : expr_ast.Node} {i : U32}
    {t' : term.Terms} {r : RawTerm} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hr : RawOfNode (termCell en.t.scope) n r) (h : term.Terms.node en.t n = Result.ok (i, t')) :
    Inv (worldIn A { en with t := t' }) G Δ { en with t := t' } ∧ OuterOKIn A rows { en with t := t' } ∧
      WorldExtends (worldIn A en) (worldIn A { en with t := t' }) ∧
      TermArenasExtend en.t.scope t'.scope ∧ ArenaExtends en.t.u.levels t'.u.levels ∧
      RawTermDenotes (termCell t'.scope) i r := by
  obtain ⟨hok', hxN, hu, hf⟩ := terms_node_store_ok ho.store h
  have hlw' : LevelArenaWF t'.u.levels := by rw [hu]; exact ho.levels
  have hxL : ArenaExtends en.t.u.levels t'.u.levels := fun i x hx => by rw [hu]; exact hx
  have hinst' : InstOK t' := ho.inst.scope_grow (terms_node_scopeOnly h) hxN
  obtain ⟨hinv', ho', hxw⟩ := Inv.term_stepIn (lv := en.locals) (lb := en.local_binders) (xs := [])
    hF hinv ho (List.append_nil _).symm hok' hlw' hinst' hxN hxL
  exact ⟨hinv', ho', hxw, hxN, hxL, found_raw hf (hr.mono hxN.cells)⟩

/-- Interning levels into an engine's terms, under a mode. -/
theorem _root_.Layered.Nbe.Physical.Inv.level_stepIn {A : Bool} (hF : A = true → NativeAuthorizedFrame)
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (h : LevelSteps en.t t') :
    Inv (worldIn A { en with t := t' }) G Δ { en with t := t' } ∧ OuterOKIn A rows { en with t := t' } ∧
      WorldExtends (worldIn A en) (worldIn A { en with t := t' }) ∧
      t'.scope = en.t.scope ∧ ArenaExtends en.t.u.levels t'.u.levels := by
  obtain ⟨hsc, hok', hlw', hinst', hxL⟩ := h.ok ho.store ho.levels ho.inst
  have hxN : TermArenasExtend en.t.scope t'.scope := by rw [hsc]; exact TermArenasExtend.refl _
  obtain ⟨hinv', ho', hxw⟩ := Inv.term_stepIn (lv := en.locals) (lb := en.local_binders) (xs := [])
    hF hinv ho (List.append_nil _).symm hok' hlw' hinst' hxN hxL
  exact ⟨hinv', ho', hxw, hsc, hxL⟩

/-- A term store write that extends the arenas, together with appending checker locals, keeps
`OuterOK` and carries `Inv` to the world of the written engine, which extends the world of the
original one. -/
theorem _root_.Layered.Nbe.Physical.Inv.term_step {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms} {lv : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {xs : List (U32 × Option U32)}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hlv : lv.val = en.locals.val ++ xs)
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hxN : TermArenasExtend en.t.scope t'.scope) (hxL : ArenaExtends en.t.u.levels t'.u.levels) :
    Inv (engineWorld { en with t := t', locals := lv, local_binders := lb }) G Δ
        { en with t := t', locals := lv, local_binders := lb } ∧
      OuterOK rows { en with t := t', locals := lv, local_binders := lb } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t', locals := lv, local_binders := lb }) := by
  obtain ⟨a, b, c⟩ := Inv.term_stepIn (A := true) (fun _ => nativeAuthorizedFrame) hinv (ho.toIn true) hlv hok hlw hinst hxN hxL
  exact ⟨a, b.toOuter, c⟩


/-- `Terms::node` on an engine's terms. -/
theorem _root_.Layered.Nbe.Physical.Inv.node_step {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hr : RawOfNode (termCell en.t.scope) n r)
    (h : term.Terms.node en.t n = Result.ok (i, t')) :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) ∧
      TermArenasExtend en.t.scope t'.scope ∧ ArenaExtends en.t.u.levels t'.u.levels ∧
      RawTermDenotes (termCell t'.scope) i r := by
  obtain ⟨a, b, c, d, e, f⟩ := Inv.node_stepIn (A := true) (fun _ => nativeAuthorizedFrame) hinv (ho.toIn true) hr h
  exact ⟨a, b.toOuter, c, d, e, f⟩

/-- Interning levels into an engine's terms. -/
theorem _root_.Layered.Nbe.Physical.Inv.level_step {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {t' : term.Terms} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (h : LevelSteps en.t t') :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) ∧
      t'.scope = en.t.scope ∧ ArenaExtends en.t.u.levels t'.u.levels := by
  obtain ⟨a, b, c, d, e⟩ := Inv.level_stepIn (A := true) (fun _ => nativeAuthorizedFrame) hinv (ho.toIn true) h
  exact ⟨a, b.toOuter, c, d, e⟩

end Layered.Check
