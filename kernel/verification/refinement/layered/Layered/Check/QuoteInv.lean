import Layered.Check.Scoping
import Layered.Check.LitReplays
import Layered.MutualFixpoint
import Layered.Nbe.Physical.Failure
import Layered.Check.TermsPrivExt
import Layered.Check.WorldIn
import Layered.Check.MapFlat

/-!
# Quoting under the Engine Invariant (`nbe.rs`: `quote`, `quote_body`)

`Engine::quote` reads a value back into the term store. It interleaves engine calls (`lam_domain`,
`fresh`, `apply`, `instantiate`) with term store writes (`Terms::node`, `Terms::app`,
`Terms::constant`, `export_level`). Every engine call runs in the world of the engine at that point,
and every write moves `Inv` forward to the world of the written engine (`Inv.node_step`,
`Inv.level_step`). Quoting a value that reads in the current frame keeps `Inv` in the engine's own
world and `OuterOK`, only grows the store, the ghost state and the term arenas, and returns a term
of the written store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

fixpoint_block Proof.Quote for Kernel.nbe.Engine.quote relative_to Kernel.nbe.Engine

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- What quoting and the checker's steps keep: `Inv` in the engine's own world, `OuterOK`, a store,
ghost state, term arenas, world and checker locals that only grow, and the engine's environment,
context, known constants and binder depth. -/
structure QuotePost (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (G' : Ghost) : Prop where
  inv : Inv (engineWorld en') G' Δ en'
  outer : OuterOK rows en'
  ext : StoreExtends (EngineRd en) (EngineRd en')
  ghost : GhostExtends G G' (EngineRd en)
  xN : TermArenasExtend en.t.scope en'.t.scope
  xL : ArenaExtends en.t.u.levels en'.t.u.levels
  env : en'.env = en.env
  context : en'.context = en.context
  known : en'.known = en.known
  locals : ∃ added, en'.locals.val = en.locals.val ++ added
  d : en'.d = en.d
  wx : WorldExtends (engineWorld en) (engineWorld en')
  generation : en'.s.generation = en.s.generation
  native : en'.s.native = en.s.native
  verdictKnown : en'.s.verdict_known = en.s.verdict_known

theorem QuotePost.refl {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv (engineWorld en) G Δ en)
    (ho : OuterOK rows en) : QuotePost rows G Δ en en G := by
  exact ⟨hinv, ho, .refl _, .refl _ _, .refl _, .refl _,
    rfl, rfl, rfl, ⟨[], by simp⟩, rfl, .refl _, rfl, rfl, rfl⟩

theorem QuotePost.trans {G G1 G2 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine}
    (h1 : QuotePost rows G Δ en en1 G1) (h2 : QuotePost rows G1 Δ en1 en2 G2) :
    QuotePost rows G Δ en en2 G2 := by
  refine ⟨h2.inv, h2.outer, h1.ext.trans h2.ext, h1.ghost.trans h2.ghost h1.ext, h1.xN.trans h2.xN,
    h1.xL.trans h2.xL, h2.env.trans h1.env, h2.context.trans h1.context,
    h2.known.trans h1.known, ?_, h2.d.trans h1.d, h1.wx.trans h2.wx,
    h2.generation.trans h1.generation, h2.native.trans h1.native, h2.verdictKnown.trans h1.verdictKnown⟩
  obtain ⟨a1, h1l⟩ := h1.locals
  obtain ⟨a2, h2l⟩ := h2.locals
  exact ⟨a1 ++ a2, by rw [h2l, h1l, List.append_assoc]⟩

/-- An engine call in the engine's world. -/
theorem QuotePost.of_engine {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (ho : OuterOK rows en)
    (hp : EnginePost (engineWorld en) G Δ en en' G') : QuotePost rows G Δ en en' G' := by
  obtain ⟨ho', hW⟩ := ho.of_post hp
  refine ⟨hW ▸ hp.inv, ho', hp.ext, hp.ghost, ?_, ?_, hp.sameEnv, hp.sameSynContext, hp.sameKnown,
    ⟨[], by rw [hp.sameLocalsVec]; simp⟩, hp.sameD, by rw [hW]; exact .refl _,
    hp.sameGeneration, hp.sameNative, hp.sameVerdictKnown⟩ <;> rw [hp.sameT] <;> exact .refl _

/-- A term store write. -/
theorem QuotePost.of_terms {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (engineWorld { en with t := t' }) G Δ { en with t := t' })
    (ho : OuterOK rows { en with t := t' })
    (hxN : TermArenasExtend en.t.scope t'.scope) (hxL : ArenaExtends en.t.u.levels t'.u.levels)
    (hX : WorldExtends (engineWorld en) (engineWorld { en with t := t' })) :
    QuotePost rows G Δ en { en with t := t' } G := by
  exact ⟨hinv, ho, .refl _, .refl _ _, hxN, hxL, rfl, rfl, rfl, ⟨[], by simp⟩,
    rfl, hX, rfl, rfl, rfl⟩

/-- A run on an engine whose binder and recursion depths were set, followed by setting them again. -/
theorem QuotePost.redepth {G G' : Ghost} {Δ : Ctx} {en e0 en' : nbe.Engine} {x y z w : U32}
    (h : QuotePost rows G Δ e0 en' G') (h0 : e0 = { en with d := x, depth := y }) (hw : w = en.d) :
    QuotePost rows G Δ en { en' with d := w, depth := z } G' := by
  subst h0 hw
  exact ⟨h.inv.with_depths en.d z, h.outer.with_depths en.d z, h.ext, h.ghost, h.xN, h.xL, h.env,
    h.context, h.known, h.locals, rfl, h.wx, h.generation, h.native, h.verdictKnown⟩

/-- Private term writes keep the arena bases and extend the stored terms and levels. -/
def PrivGrow (t t' : term.Terms) : Prop := TermsPrivExt t t'

theorem PrivGrow.trans {a b c : term.Terms} (h1 : PrivGrow a b) (h2 : PrivGrow b c) : PrivGrow a c := by
  exact TermsPrivExt.trans h1 h2

theorem PrivGrow.of_outer {en : nbe.Engine} (ho : OuterOK rows en) : PrivGrow en.t en.t := by
  exact TermsPrivExt.of_base ho.store ho.levels ho.inst

theorem PrivGrow.of_eq {en : nbe.Engine} {t' : term.Terms} (ho : OuterOK rows en) (h : t' = en.t) :
    PrivGrow en.t t' := h ▸ PrivGrow.of_outer ho

/-- Interning levels extends the private level arena. -/
theorem LevelSteps.privExt {t t' : term.Terms} (h : LevelSteps t t') (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) : TermsPrivExt t t' := by
  induction h with
  | refl => exact TermsPrivExt.of_base hok hlw hinst
  | step _ hl ih => exact terms_level_priv_ext ih hl

theorem LevelSteps.privGrow {t t' : term.Terms} (h : LevelSteps t t') (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) : PrivGrow t t' := by
  exact h.privExt hok hlw hinst

/-- `FailureOK` against an engine's terms: source terms are cells of its node arena. -/
abbrev FailureAt (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (_f : nbe.Fail := ()) : Prop :=
  ∀ f, en.failure = some f → FailureOK G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) f

/-- A refusal from inside the engine reads back against the engine's terms: a node of the engine's world is a
cell of its node arena. -/
theorem FailureIn.arena {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f : nbe.Fail}
    (ho : OuterOK rows en) (h : FailureIn (engineWorld en) G Δ en f) : FailureAt G Δ en f := by
  intro payload he
  exact FailureOK.mono (.refl _) (.refl _ _) (fun e he => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
    exact termCell_some_lt ho.store.terms.store.packed hx) (h payload he)

/-- After an engine step that raises no new failure, any failure still recorded has a valid payload. -/
theorem FailureAt.post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (hp : EnginePost W G Δ en en' G') (hkeep : ∀ f', en'.failure = some f' → en.failure = some f')
    (h : FailureAt G Δ en f) : FailureAt G' Δ en' f := by
  intro payload he
  exact FailureOK.mono hp.ext hp.ghost (fun _ he => by rw [hp.sameT]; exact he) (h payload (hkeep payload he))

/-- A refusal made from a message records nothing. -/
theorem into_failure_error {e : error_ast.Error error.Diagnostic} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic e = Result.ok f) :
    ∃ e', f = .Error e' := by
  simp only [core.convert.IntoFrom.into, nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from] at h
  exact ⟨_, (Result.ok_injective h).symm⟩

theorem into_failure_str {m : Str} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str m = Result.ok f) : ∃ e, f = .Error e := by
  simp only [core.convert.IntoFrom.into, nbe.Failure.Insts.CoreConvertFromShared0Str.from] at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

/-- A quoted term lies in the written store. -/
def QuoteOut (r : core.result.Result U32 nbe.Fail) (en' : nbe.Engine) : Prop :=
  ∀ e, r = .Ok e → e.val < termLen en'.t.scope

/-- A quoted term is clean in every clean world and local table extending the written engine's world
and ghost locals in which the quoted inputs `P` are clean. -/
def QuoteClean (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (U32 → Bool) → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T S_new F_ok, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    CleanWorld W T Δ.context S_new F_ok → P W S_new F_ok → ∀ e, r = .Ok e → CleanTerm W S_new F_ok e

/-- The gate of string literals. -/
def strGate : LitGate := ⟨false, true⟩

/-- A quoted term holds no string literal in every world and local table extending the written engine's world and
ghost locals whose rows and locals in `F` hold none, when the quoted inputs `P` hold none. -/
def QuoteLit (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T F, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T → LitWorld W strGate F →
    LitTable W strGate F T Δ.context → P W F → ∀ e, r = .Ok e → LitTerm W strGate F e

/-- `quote` on a value that reads in the current frame. -/
def QuoteSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteClean en' G' Δ (fun W S F => CleanVal W S F a) r ∧ QuoteLit en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      (∀ f, r = .Err f → FailureAt G' Δ en' f) ∧ PrivGrow en.t en'.t

/-! ### Helpers -/

theorem QuotePost.lt {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    (ho : OuterOK rows en) {e : U32} (he : e.val < termLen en.t.scope) :
    e.val < termLen en'.t.scope := by
  exact Nat.lt_of_lt_of_le he
    (arenaLen_le_of_extends ho.store.terms.store.packed h.outer.store.terms.store.packed h.xN.packed)

/-- After a quoting step that raises no new failure, any failure still recorded has a valid payload. -/
theorem FailureAt.quote {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {f : nbe.Fail} (hp : QuotePost rows G Δ en en' G') (ho : OuterOK rows en)
    (hkeep : ∀ f', en'.failure = some f' → en.failure = some f') (h : FailureAt G Δ en f) :
    FailureAt G' Δ en' f := by
  intro payload he
  exact FailureOK.mono hp.ext hp.ghost (fun _ he => hp.lt ho he) (h payload (hkeep payload he))

theorem OuterOK.decodes {en : nbe.Engine} (ho : OuterOK rows en) {e : U32}
    (he : e.val < termLen en.t.scope) : ∃ raw, RawTermDenotes (termCell en.t.scope) e raw :=
  ho.store.terms.decodes e he

/-- A handle below the term arena's length reads a decoded cell. Route: `ho.decodes he`, then the first
step of `RawTermDenotes` reads `termCell` at `e`. -/
theorem OuterOK.cell {en : nbe.Engine} (ho : OuterOK rows en) {e : U32}
    (he : e.val < termLen en.t.scope) : ∃ n, termCell en.t.scope e.val = some n := by
  obtain ⟨raw, hraw⟩ := ho.store.terms.decodes e he
  exact rawTermDenotes_cell hraw

/-- `Terms::node` as a quoting step. -/
theorem QuotePost.node {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hr : RawOfNode (termCell en.t.scope) n r) (_hfree : ∀ v, n = .Free v → en.locals.val ≠ [])
    (h : term.Terms.node en.t n = Result.ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧ i.val < termLen t'.scope ∧
      Found t'.scope n i := by
  obtain ⟨hinv', ho', hX, hxN, hxL, hraw⟩ := hinv.node_step ho hr h
  have hfd := (terms_node_spec ho.store.terms.store h).2.2.2.1
  refine ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, ?_, hfd⟩
  exact rawTermDenotes_lt ho'.store.terms.store hraw

theorem QuotePost.later {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    {W : World} {T : LocalTable} (hX : WorldExtends (engineWorld en') W) (hT : LocalTable.Grows G'.locals T) :
    WorldExtends (engineWorld en) W ∧ LocalTable.Grows G.locals T :=
  ⟨h.wx.trans hX, fun c i l hl => hT c i l (h.ghost.locals c i l hl)⟩

theorem QuotePost.locals_le {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G') :
    en.locals.val.length ≤ en'.locals.val.length := by
  obtain ⟨ad, had⟩ := h.locals
  rw [had, List.length_append]
  omega

theorem QuoteClean.err {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (U32 → Bool) → (Nat → Prop) → Prop}
    {f : nbe.Fail} : QuoteClean en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

theorem QuoteClean.mono {G1 G2 : Ghost} {Δ : Ctx} {en1 en2 : nbe.Engine}
    {P Q : World → (U32 → Bool) → (Nat → Prop) → Prop} {r : core.result.Result U32 nbe.Fail}
    (h : QuoteClean en1 G1 Δ P r) (hp : QuotePost rows G1 Δ en1 en2 G2) (hPQ : ∀ W S F, Q W S F → P W S F) :
    QuoteClean en2 G2 Δ Q r := fun W T S F hX hT hW hQ =>
  h W T S F (hp.later hX hT).1 (hp.later hX hT).2 hW (hPQ W S F hQ)

/-- A node written to an engine's store is clean in a later world when its node is. -/
theorem clean_found {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} (hX : WorldExtends (engineWorld en) W)
    (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok i := by
  obtain ⟨old, hc, hs⟩ := hf
  exact CleanTerm.of_same (hX.node i old hc) hs h

theorem QuoteLit.err {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (Nat → Prop) → Prop}
    {f : nbe.Fail} : QuoteLit en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

theorem QuoteLit.mono {G1 G2 : Ghost} {Δ : Ctx} {en1 en2 : nbe.Engine}
    {P Q : World → (Nat → Prop) → Prop} {r : core.result.Result U32 nbe.Fail}
    (h : QuoteLit en1 G1 Δ P r) (hp : QuotePost rows G1 Δ en1 en2 G2) (hPQ : ∀ W F, Q W F → P W F) :
    QuoteLit en2 G2 Δ Q r := fun W T F hX hT hW hL hQ =>
  h W T F (hp.later hX hT).1 (hp.later hX hT).2 hW hL (hPQ W F hQ)

/-- What a term node needs to hold no string literal given its children. -/
def TermNodeLit (W : World) (F : Nat → Prop) : expr_ast.Node → Prop
  | .Free v => F v.val
  | .Proj _ _ r => LitTerm W strGate F r
  | .App f a => LitTerm W strGate F f ∧ LitTerm W strGate F a
  | .Lam d b => LitTerm W strGate F d ∧ LitTerm W strGate F b
  | .Pi d b => LitTerm W strGate F d ∧ LitTerm W strGate F b
  | .Let t v b => LitTerm W strGate F t ∧ LitTerm W strGate F v ∧ LitTerm W strGate F b
  | .Str _ => False
  | _ => True

theorem LitTerm.of_termNode {W : World} {F : Nat → Prop} {x : U32} {n : expr_ast.Node} (hx : W.node x = some n)
    (h : TermNodeLit W F n) : LitTerm W strGate F x := by
  refine ⟨fun ht => ?_, fun i hi => ?_⟩
  · cases ht with
    | nat hg _ => cases hg
    | str _ h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.1 hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs => rw [hx] at h0; cases h0; exact h.1.1 hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.1 hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.1 hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 hs
  · cases hi with
    | free h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2 _ hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs => rw [hx] at h0; cases h0; exact h.1.2 _ hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2 _ hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.2 _ hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2 _ hs

/-- A node written to an engine's store holds no string literal in a later world when its node holds none. -/
theorem lit_found {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {F : Nat → Prop} (hX : WorldExtends (engineWorld en) W) (h : TermNodeLit W F n) :
    LitTerm W strGate F i := by
  obtain ⟨old, hc, hs⟩ := hf
  refine LitTerm.of_termNode (hX.node i old hc) ?_
  cases old <;> cases n <;> simp_all [NodeSame, TermNodeLit]

theorem knownAgrees_self_str (k : nbe.Known) : KnownAgrees k k strGate := by
  simp [KnownAgrees, strGate]

/-- The outputs of evidence on string-free inputs hold no string literal in a later world whose rows and locals hold
none. -/
theorem lit_out_ev {W₀ W : World} {T₀ T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {F : Nat → Prop} {f : Form}
    (hev : Evidence W₀ T₀ o f) (ho : o.Allows Δ) (hX : WorldExtends W₀ W) (hT : LocalTable.Grows T₀ T)
    (hW : LitWorld W strGate F) (hL : LitTable W strGate F T Δ.context) (hin : LitInputs W strGate F f) :
    LitOutputs W strGate F f :=
  Replays.lit_outputs (knownAgrees_self_str W.known) hW hL ((Evidence.replays hev ho).mono hX hT) hin
    (Δ' := { Δ with locals := T Δ.context }) ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem range_next_cases {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (o, iter')) :
    (iter.«end».val ≤ iter.start.val ∧ o = none ∧ iter = iter') ∨
    (iter.start.val < iter.«end».val ∧ o = some iter.start ∧
      iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end») := by
  have hs := Leap.Refinement.Models.range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨hlt, ho, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, hi'⟩ := hs.2 hge
    exact .inl ⟨hge, ho, hi'.symm⟩

theorem quote_loop0_frame (v : nbe.V) (h : nbe.Head) (sp n : U32) (l : nbe.List) (c : nbe.Class)
    (sp1 n1 : U32) (l1 : nbe.List) (e : env.Environment) (c1 : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en h sp n l c sp1 n1 l1 levels e c1 = Result.ok out →
      ∃ t', out.1 = { en with t := t' } ∧ LevelSteps en.t t' := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out hl
  obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
  cases o with
  | none => cases Result.ok_injective hl; exact ⟨en.t, rfl, .refl⟩
  | some i =>
    obtain ⟨i1, _, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i2, en1⟩, hex, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨_, back⟩, _, hl⟩ := bind_eq_ok hl
    obtain ⟨t1, ht1, hs1⟩ := export_level_frame _ _ _ hex
    obtain ⟨t2, ht2, hs2⟩ := ih _ _ _ _ hl
    simp only at ht1
    subst ht1
    exact ⟨t2, ht2, hs1.trans hs2⟩

/-- A value whose `Local` head is usable in the current frame belongs to the current context, whose
locals all come from the checker's locals. -/
theorem _root_.Layered.Nbe.Physical.Inv.locals_ne_of_local {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv W G Δ en)
    {v : nbe.V} {id sp : U32} {vs : List nbe.V} {li : nbe.LocalInfo}
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Local id) sp)) (hsp : SpineHandles (EngineRd en) sp vs)
    (hli : en.s.locals.val[id.val]? = some li) (ha : (G.handles.val v).Allows Δ) : en.locals.val ≠ [] := by
  obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Local id) sp vs hsv hsp
  rw [hGv] at ha
  have hh := LocalOrigin.join_allows_left ha
  have hhd : headOrigin G (EngineRd en) (.Local id) = G.handles.val li.head := by
    simp only [headOrigin]
    change (match en.s.locals.val[id.val]? with
      | some info => G.handles.val info.head
      | none => .independent) = _
    rw [hli]
  rw [hhd] at hh
  obtain ⟨c, ty, _, _, _, _, hhead, hloc⟩ := hinv.localHead id li hli
  rw [hhead] at hh
  have hc : Δ.context = c := hh
  subst hc
  obtain ⟨tyExpr, hget, _⟩ := hinv.extra.openLocals id.val _ hloc
  intro hnil
  rw [hnil] at hget
  simp at hget

/-- The spine arguments of a quoted neutral read in the current frame after quoting its head. -/
theorem spine_args_pre {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {v : nbe.V} {hd : nbe.Head}
    {sp : U32} {es : List CVal} (hinv : Inv (engineWorld en) G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hspr : Reads (EngineRd en) .spine sp es)
    (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hp : QuotePost rows G Δ en e G1) {s1 : nbe.Spine} (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j, j < s1.len.val → ∃ w a, e.s.spine_args.val[s1.start.val + j]? = some w ∧
      ReadsVal (EngineRd e) w a ∧ a.Below e.d.val ∧ (G1.handles.val w).Allows Δ := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    obtain ⟨_, husable, _⟩ := hinv.neuOrigin v hd sp vs hsv ⟨s1, hnd, hvlen, hargs⟩
    intro j hj
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    refine ⟨vs[j], es[j]'(hlen ▸ hjv), hp.ext.spine_args _ _ (hargs j hjv), (hreads j hjv).mono hp.ext,
      ?_, ?_⟩
    · rw [hp.d]; exact hbel _ (List.getElem_mem _)
    · rw [hp.ghost.valOrigin (hreads j hjv)]
      exact husable _ (List.getElem_mem _) Δ ha

/-- The spine arguments of a quoted neutral read as its spine's values. -/
theorem spine_args_mem {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {sp : U32} {es : List CVal}
    (hspr : Reads (EngineRd en) .spine sp es) (hp : QuotePost rows G Δ en e G1) {s1 : nbe.Spine}
    (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j w a, j < s1.len.val → e.s.spine_args.val[s1.start.val + j]? = some w → ReadsVal (EngineRd e) w a →
      a ∈ es := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    intro j w a hj hw hra
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    have hww := hp.ext.spine_args _ _ (hargs j hjv)
    rw [hw] at hww
    cases hww
    cases Reads.functional ((hreads j hjv).mono hp.ext) hra
    exact List.getElem_mem _

theorem engine_lam_domain_sound (W : World) :
    LamDomainSpec W nbe.Engine.lam_domain :=
  Proof.Core.lam_domain.eq_functions ▸ (core_fixpoint_contract W).lam_domain

theorem engine_instantiate_sound (W : World) :
    InstantiateSpec W nbe.Engine.instantiate :=
  Proof.Core.instantiate.eq_functions ▸ (core_fixpoint_contract W).instantiate

theorem LocalOrigin.join_allows {a b : LocalOrigin} {Δ : Ctx} (ha : a.Allows Δ) (hb : b.Allows Δ) :
    (a.join b).Allows Δ := by
  cases a <;> cases b <;> simp_all [LocalOrigin.join, LocalOrigin.Allows]

/-! ### Quoting under an authorization mode -/

/-- What quoting and reading back keep, in the world of the engine under a mode (`worldIn`): `Inv` there, what that
world needs to match the engine, a store and ghost state that only grow, term arenas that grow privately, and the
engine's checker locals, environment, context, known constants and binder depth. -/
structure ReadbackPostIn (A : Bool) (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (G' : Ghost) : Prop where
  inv : Inv (worldIn A en') G' Δ en'
  outer : OuterOKIn A rows en'
  ext : StoreExtends (EngineRd en) (EngineRd en')
  ghost : GhostExtends G G' (EngineRd en)
  xN : TermArenasExtend en.t.scope en'.t.scope
  xL : ArenaExtends en.t.u.levels en'.t.u.levels
  env : en'.env = en.env
  context : en'.context = en.context
  known : en'.known = en.known
  sameLocals : en'.locals = en.locals
  d : en'.d = en.d
  wx : WorldExtends (worldIn A en) (worldIn A en')
  generation : en'.s.generation = en.s.generation
  native : en'.s.native = en.s.native
  verdictKnown : en'.s.verdict_known = en.s.verdict_known
  grow : PrivGrow en.t en'.t
  map : ArcGetMutLaw → Layered.Session.MapKeep en.t en'.t

namespace ReadbackPostIn

variable {A : Bool}

theorem refl {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) :
    ReadbackPostIn A rows G Δ en en G := by
  exact ⟨hinv, ho, .refl _, .refl _ _, TermArenasExtend.refl _, ArenaExtends.refl _, rfl, rfl, rfl, rfl, rfl,
    WorldExtends.refl _, rfl, rfl, rfl, TermsPrivExt.of_base ho.store ho.levels ho.inst,
    fun _ => Layered.Session.MapKeep.refl _⟩

theorem trans {G G1 G2 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine} (h1 : ReadbackPostIn A rows G Δ en en1 G1)
    (h2 : ReadbackPostIn A rows G1 Δ en1 en2 G2) : ReadbackPostIn A rows G Δ en en2 G2 := by
  exact ⟨h2.inv, h2.outer, h1.ext.trans h2.ext, h1.ghost.trans h2.ghost h1.ext, h1.xN.trans h2.xN, h1.xL.trans h2.xL,
    h2.env.trans h1.env, h2.context.trans h1.context, h2.known.trans h1.known, h2.sameLocals.trans h1.sameLocals,
    h2.d.trans h1.d, h1.wx.trans h2.wx, h2.generation.trans h1.generation,
    h2.native.trans h1.native, h2.verdictKnown.trans h1.verdictKnown, h1.grow.trans h2.grow,
    fun hA => (h1.map hA).trans (h2.map hA)⟩

/-- An engine call in the engine's world under the mode. -/
theorem of_engine {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (ho : OuterOKIn A rows en)
    (hp : EnginePost (worldIn A en) G Δ en en' G') : ReadbackPostIn A rows G Δ en en' G' := by
  obtain ⟨ho', hW⟩ := ho.of_post hp
  have hg : PrivGrow en.t en'.t := by
    rw [hp.sameT]; exact TermsPrivExt.of_base ho.store ho.levels ho.inst
  refine ⟨hW ▸ hp.inv, ho', hp.ext, hp.ghost, ?_, ?_, hp.sameEnv, hp.sameSynContext, hp.sameKnown,
    hp.sameLocalsVec, hp.sameD, by rw [hW]; exact WorldExtends.refl _, hp.sameGeneration,
    hp.sameNative, hp.sameVerdictKnown, hg, fun _ => ?_⟩
  · rw [hp.sameT]; exact .refl _
  · rw [hp.sameT]; exact .refl _
  · unfold Layered.Session.MapKeep; rw [hp.sameT]

/-- A private term write extends the engine world and preserves its readback invariant. -/
theorem of_write {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hg : PrivGrow en.t t')
    (hm : ArcGetMutLaw → Layered.Session.MapKeep en.t t') :
    ReadbackPostIn A rows G Δ en { en with t := t' } G := by
  obtain ⟨hinv', ho', hX⟩ := hinv.term_stepIn (fun _ => nativeAuthorizedFrame) ho (lv := en.locals) (lb := en.local_binders)
    (xs := []) (by simp) hg.1 hg.2.1 hg.2.2.1 (TermsPrivExt.nodesExt hg) (TermsPrivExt.levelsExt hg)
  exact ⟨hinv', ho', .refl _, .refl _ _, TermsPrivExt.nodesExt hg, TermsPrivExt.levelsExt hg,
    rfl, rfl, rfl, rfl, rfl, hX, rfl, rfl, rfl, hg, hm⟩

/-- `Terms::node`. -/
theorem node {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : expr_ast.Node} {i : U32}
    {t' : term.Terms} {r : RawTerm} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hr : RawOfNode (termCell en.t.scope) n r) (_hfree : ∀ v, n = .Free v → en.locals.val ≠ [])
    (h : term.Terms.node en.t n = Result.ok (i, t')) :
    ReadbackPostIn A rows G Δ en { en with t := t' } G ∧ i.val < termLen t'.scope ∧
      Found t'.scope n i := by
  have hfd := (terms_node_spec ho.store.terms.store h).2.2.2.1
  have hg := (terms_node_priv_ext (TermsPrivExt.of_base ho.store ho.levels ho.inst) h hr).1
  have hp := of_write hinv ho hg fun _ => Layered.Session.terms_node_mapKeep h
  exact ⟨hp, termCell_some_lt hp.outer.store.terms.store.packed hfd.choose_spec.1, hfd⟩

/-- Interning levels. -/
theorem of_levels {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hls : LevelSteps en.t t') :
    ReadbackPostIn A rows G Δ en { en with t := t' } G :=
  of_write hinv ho (hls.privGrow ho.store ho.levels ho.inst) fun _ => Layered.Session.LevelSteps.mapKeep hls

/-- A run on an engine whose binder and recursion depths were set, followed by setting them again. -/
theorem redepth {G G' : Ghost} {Δ : Ctx} {en e0 en' : nbe.Engine} {x y z w : U32}
    (h : ReadbackPostIn A rows G Δ e0 en' G') (h0 : e0 = { en with d := x, depth := y }) (hw : w = en.d) :
    ReadbackPostIn A rows G Δ en { en' with d := w, depth := z } G' := by
  subst h0 hw
  exact ⟨h.inv.with_depths en.d z, h.outer.with_depths en.d z, h.ext, h.ghost, h.xN, h.xL, h.env,
    h.context, h.known, h.sameLocals, rfl, h.wx, h.generation, h.native, h.verdictKnown, h.grow, h.map⟩

theorem lt {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : ReadbackPostIn A rows G Δ en en' G')
    (ho : OuterOKIn A rows en) {e : U32} (he : e.val < termLen en.t.scope) :
    e.val < termLen en'.t.scope := by
  exact Nat.lt_of_lt_of_le he
    (arenaLen_le_of_extends ho.store.terms.store.packed h.outer.store.terms.store.packed h.xN.packed)

theorem later {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : ReadbackPostIn A rows G Δ en en' G')
    {W : World} {T : LocalTable} (hX : WorldExtends (worldIn A en') W) (hT : LocalTable.Grows G'.locals T) :
    WorldExtends (worldIn A en) W ∧ LocalTable.Grows G.locals T :=
  ⟨h.wx.trans hX, fun c i l hl => hT c i l (h.ghost.locals c i l hl)⟩

/-- With native authorization, a readback step is a quoting step. -/
theorem toQuotePost {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : ReadbackPostIn true rows G Δ en en' G') :
    QuotePost rows G Δ en en' G' := by
  exact ⟨h.inv, h.outer.toOuter, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known,
    ⟨[], by rw [h.sameLocals]; simp⟩, h.d, h.wx, h.generation, h.native, h.verdictKnown⟩

end ReadbackPostIn

theorem OuterOKIn.decodes {A : Bool} {en : nbe.Engine} (ho : OuterOKIn A rows en) {e : U32}
    (he : e.val < termLen en.t.scope) : ∃ raw, RawTermDenotes (termCell en.t.scope) e raw :=
  ho.store.terms.decodes e he

/-- A quoted term is clean in every clean world and local table extending the written engine's world under the mode
and ghost locals in which the quoted inputs `P` are clean. -/
def QuoteCleanIn (A : Bool) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (U32 → Bool) → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T S_new F_ok, WorldExtends (worldIn A en') W → LocalTable.Grows G'.locals T →
    CleanWorld W T Δ.context S_new F_ok → P W S_new F_ok → ∀ e, r = .Ok e → CleanTerm W S_new F_ok e

theorem QuoteCleanIn.err {A : Bool} {en : nbe.Engine} {G : Ghost} {Δ : Ctx}
    {P : World → (U32 → Bool) → (Nat → Prop) → Prop} {f : nbe.Fail} : QuoteCleanIn A en G Δ P (.Err f) :=
  fun _ _ _ _ _ _ _ _ _ he => by cases he

/-- A node written to an engine's store is clean in a later world, under either mode, when its node is. -/
theorem clean_foundIn {A : Bool} {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} (hX : WorldExtends (worldIn A en) W)
    (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok i := by
  obtain ⟨old, hc, hs⟩ := hf
  exact CleanTerm.of_same (hX.node i old (by rw [worldIn_node]; exact hc)) hs h

/-- A quoted term holds no string literal in every world and local table extending the written engine's world under
the mode and ghost locals whose rows and locals in `F` hold none, when the quoted inputs `P` hold none. -/
def QuoteLitIn (A : Bool) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T F, WorldExtends (worldIn A en') W → LocalTable.Grows G'.locals T → LitWorld W strGate F →
    LitTable W strGate F T Δ.context → P W F → ∀ e, r = .Ok e → LitTerm W strGate F e

theorem QuoteLitIn.err {A : Bool} {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (Nat → Prop) → Prop}
    {f : nbe.Fail} : QuoteLitIn A en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

/-- A node written to an engine's store holds no string literal in a later world, under either mode, when its node
holds none. -/
theorem lit_foundIn {A : Bool} {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {F : Nat → Prop} (hX : WorldExtends (worldIn A en) W) (h : TermNodeLit W F n) :
    LitTerm W strGate F i := by
  obtain ⟨old, hc, hs⟩ := hf
  refine LitTerm.of_termNode (hX.node i old (by rw [worldIn_node]; exact hc)) ?_
  cases old <;> cases n <;> simp_all [NodeSame, TermNodeLit]

/-- A refusal an engine call in the engine's world under the mode returns reads back against the terms it returns. -/
theorem FailureAt.of_engineIn {A : Bool} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (ho : OuterOKIn A rows en) (hp : EnginePost (worldIn A en) G Δ en en' G')
    (h : FailureIn (worldIn A en) G' Δ en' f) : FailureAt G' Δ en' f := by
  intro payload he
  exact FailureOK.mono (.refl _) (.refl _ _) (fun e he => by
    rw [worldIn_node] at he
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
    rw [hp.sameT]
    exact termCell_some_lt ho.store.terms.store.packed hx) (h payload he)

/-- After a readback step that raises no new failure, any failure still recorded has a valid payload. -/
theorem FailureAt.quoteIn {A : Bool} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (hp : ReadbackPostIn A rows G Δ en en' G') (ho : OuterOKIn A rows en)
    (hkeep : ∀ f', en'.failure = some f' → en.failure = some f') (h : FailureAt G Δ en f) :
    FailureAt G' Δ en' f := by
  intro payload he
  exact FailureOK.mono hp.ext hp.ghost (fun _ he => hp.lt ho he) (h payload (hkeep payload he))

/-- The spine arguments of a quoted neutral read in the current frame after quoting its head. -/
theorem spine_args_preIn {A : Bool} {W : World} {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {v : nbe.V}
    {hd : nbe.Head} {sp : U32} {es : List CVal} (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hspr : Reads (EngineRd en) .spine sp es)
    (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hp : ReadbackPostIn A rows G Δ en e G1) {s1 : nbe.Spine} (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j, j < s1.len.val → ∃ w a, e.s.spine_args.val[s1.start.val + j]? = some w ∧
      ReadsVal (EngineRd e) w a ∧ a.Below e.d.val ∧ (G1.handles.val w).Allows Δ := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    obtain ⟨_, husable, _⟩ := hinv.neuOrigin v hd sp vs hsv ⟨s1, hnd, hvlen, hargs⟩
    intro j hj
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    refine ⟨vs[j], es[j]'(hlen ▸ hjv), hp.ext.spine_args _ _ (hargs j hjv), (hreads j hjv).mono hp.ext,
      ?_, ?_⟩
    · rw [hp.d]; exact hbel _ (List.getElem_mem _)
    · rw [hp.ghost.valOrigin (hreads j hjv)]
      exact husable _ (List.getElem_mem _) Δ ha

/-- The spine arguments of a quoted neutral read as its spine's values. -/
theorem spine_args_memIn {A : Bool} {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {sp : U32} {es : List CVal}
    (hspr : Reads (EngineRd en) .spine sp es) (hp : ReadbackPostIn A rows G Δ en e G1) {s1 : nbe.Spine}
    (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j w a, j < s1.len.val → e.s.spine_args.val[s1.start.val + j]? = some w → ReadsVal (EngineRd e) w a →
      a ∈ es := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    intro j w a hj hw hra
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    have hww := hp.ext.spine_args _ _ (hargs j hjv)
    rw [hw] at hww
    cases hww
    cases Reads.functional ((hreads j hjv).mono hp.ext) hra
    exact List.getElem_mem _

/-- `quote` on a value that reads in the current frame, under a mode. -/
def QuoteSpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a) r ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The body of `quote`, under a mode. -/
def QuoteCallSpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = Result.ok (r, en') →
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a) r ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- `quote_body` on a binder value and the fresh variable standing for its bound variable, under a mode. -/
def QuoteBodySpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en →
    ReadsVal (EngineRd en) v a → ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = Result.ok (r, en') →
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a ∧ CleanVal W S F b) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a ∧ LitVal W strGate F b) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The spine arguments of `en` from `start + iter.start` to `start + iter.end` are clean. -/
def ArgsClean (en : nbe.Engine) (iter : core.ops.range.Range Usize) (start : U32) (W : World)
    (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  ∀ j w a, iter.start.val ≤ j → j < iter.«end».val → en.s.spine_args.val[start.val + j]? = some w →
    ReadsVal (EngineRd en) w a → CleanVal W S_new F_ok a

/-- The spine arguments of `en` from `start + iter.start` to `start + iter.end` hold no string literal. -/
def ArgsLit (en : nbe.Engine) (iter : core.ops.range.Range Usize) (start : U32) (W : World) (F : Nat → Prop) : Prop :=
  ∀ j w a, iter.start.val ≤ j → j < iter.«end».val → en.s.spine_args.val[start.val + j]? = some w →
    ReadsVal (EngineRd en) w a → LitVal W strGate F a

/-- The spine loop of `quote`, under a mode: the arguments still to quote read in the current frame. -/
def QuoteLoopSpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine))) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {e start : U32}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine)},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en → e.val < termLen en.t.scope →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧
        (G.handles.val w).Allows Δ) →
    fn iter en e start = Result.ok out →
    match out with
    | .inl (en', e') => ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ e'.val < termLen en'.t.scope ∧
        QuoteCleanIn A en' G' Δ (fun W S F => CleanTerm W S F e ∧ ArgsClean en iter start W S F) (.Ok e') ∧
        QuoteLitIn A en' G' Δ (fun W F => LitTerm W strGate F e ∧ ArgsLit en iter start W F) (.Ok e')
    | .inr (r, en') => ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
        QuoteCleanIn A en' G' Δ (fun W S F => CleanTerm W S F e ∧ ArgsClean en iter start W S F) r ∧
        QuoteLitIn A en' G' Δ (fun W F => LitTerm W strGate F e ∧ ArgsLit en iter start W F) r ∧
        ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The contract of the `quote` block, under a mode. -/
structure QuoteContractIn (A : Bool) (rows : U32 → Option env.Decl) (fs : Proof.Quote.Functions) : Prop where
  quote : QuoteSpecIn A rows (Proof.Quote.quote fs)
  call : QuoteCallSpecIn A rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once fs)
  body : QuoteBodySpecIn A rows (Proof.Quote.quote_body fs)
  loop : QuoteLoopSpecIn A rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1 fs)

private theorem QuoteSpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteSpecIn A rows) := by
  unfold QuoteSpecIn; admissible_call_eq_ok

private theorem QuoteCallSpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteCallSpecIn A rows) := by
  unfold QuoteCallSpecIn; admissible_call_eq_ok

private theorem QuoteBodySpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteBodySpecIn A rows) := by
  unfold QuoteBodySpecIn; admissible_call_eq_ok

private theorem QuoteLoopSpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteLoopSpecIn A rows) := by
  unfold QuoteLoopSpecIn; admissible_call_eq_ok

theorem QuoteContractIn_admissible (A : Bool) : Lean.Order.admissible (QuoteContractIn A rows) := by
  exact fun c hch hmem =>
  { quote := Proof.Quote.quote.admissible _ (QuoteSpecIn_adm A) c hch (fun _ h => (hmem _ h).quote)
    call := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.admissible
      _ (QuoteCallSpecIn_adm A) c hch (fun _ h => (hmem _ h).call)
    body := Proof.Quote.quote_body.admissible _ (QuoteBodySpecIn_adm A) c hch (fun _ h => (hmem _ h).body)
    loop := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.admissible
      _ (QuoteLoopSpecIn_adm A) c hch (fun _ h => (hmem _ h).loop) }

/-! ### Steps -/

variable {A : Bool}

theorem quote_fn_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteSpecIn A rows (Proof.Quote.quote (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  change nbe.Engine.guarded
    ⟨Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once fs⟩
    en v = Result.ok (r, en') at h
  unfold nbe.Engine.guarded at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨fail, next⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, rfl, e, rfl⟩ := fail_depth_limit_engine_eq hfail
    have hp := ReadbackPostIn.of_engine (ho.with_depths en.d i1)
      (EnginePost.of_failure (o := some (.Error e)) (hinv.with_depths en.d i1))
    refine ⟨G, hp.redepth (en := en) (z := i1) rfl rfl, (fun _ he => by cases he),
      QuoteCleanIn.err, QuoteLitIn.err, ?_⟩
    intro _ _ payload hpayload
    cases Option.some.inj hpayload
    trivial
  · obtain ⟨⟨r1, self1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G', hp, hout, hcl, hli, hfa⟩ := hc.call (hinv.with_depths en.d i) (ho.with_depths en.d i) hr hb ha hcall
    exact ⟨G', hp.redepth (en := en) (z := i1) rfl hp.d, hout, hcl, hli, hfa⟩

theorem quote_loop_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteLoopSpecIn A rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1
        (Proof.Quote.body fs)) := by
  intro G Δ iter en e start out hinv ho he hargs h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨_, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective h
    exact ⟨G, ReadbackPostIn.refl hinv ho, he, fun _ _ _ _ _ _ _ hP _ he' => by cases he'; exact hP.1,
      fun _ _ _ _ _ _ _ hP _ he' => by cases he'; exact hP.1⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, en1⟩, hq, h⟩ := bind_eq_ok h
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val start
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hi2v : i2.val = start.val + iter.start.val := by
      have hsum := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
        (by simpa only [hi1v] using hw0)
      simpa only [hi1v] using hsum
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := hc.quote hinv ho hr0 hb0 ha0 hq
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨G1, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, happ, h⟩ := bind_eq_ok h
      unfold term.Terms.app at happ
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2, he2, hfd2⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .App e val) ⟨rf, ra, rfl, hrf, hra⟩
        (fun _ hv => by cases hv) happ
      have hp12 := hp1.trans hp2
      have hrec := hc.loop hp12.inv hp12.outer he2 (G := G1) (iter := iter1) (start := start) ?_ h
      · -- the clean inputs of the rest of the loop follow from those of this step
        have hpre : ∀ (G2 : Ghost) (en3 : nbe.Engine), ReadbackPostIn A rows G1 Δ { en1 with t := t } en3 G2 →
            ∀ W T S F, WorldExtends (worldIn A en3) W → LocalTable.Grows G2.locals T →
            CleanWorld W T Δ.context S F → CleanTerm W S F e ∧ ArgsClean en iter start W S F →
            CleanTerm W S F e2 ∧ ArgsClean { en1 with t := t } iter1 start W S F := by
          intro G2 en3 hp3 W T S F hX hT hW ⟨hce, hargs'⟩
          obtain ⟨hX2, hT2⟩ := hp3.later hX hT
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          have hcv : CleanTerm W S F val :=
            hcl1 W T S F hX1 hT1 hW (hargs' _ _ _ (Nat.le_refl _) hlt hw0 hr0) val rfl
          refine ⟨clean_foundIn hfd2 hX2 (by exact ⟨hce, hcv⟩), ?_⟩
          intro j w' a' hj1 hj2 hw' hr'
          rw [hs1] at hj1
          rw [he1] at hj2
          obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
          have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
          subst hwe
          have hae := Reads.functional (hr''.mono hp12.ext) hr'
          subst hae
          exact hargs' j w'' a'' (by omega) hj2 hw'' hr''
        -- and so do their string literals
        have hpreL : ∀ (G2 : Ghost) (en3 : nbe.Engine), ReadbackPostIn A rows G1 Δ { en1 with t := t } en3 G2 →
            ∀ W T F, WorldExtends (worldIn A en3) W → LocalTable.Grows G2.locals T →
            LitWorld W strGate F → LitTable W strGate F T Δ.context →
            LitTerm W strGate F e ∧ ArgsLit en iter start W F →
            LitTerm W strGate F e2 ∧ ArgsLit { en1 with t := t } iter1 start W F := by
          intro G2 en3 hp3 W T F hX hT hW hL ⟨hce, hargs'⟩
          obtain ⟨hX2, hT2⟩ := hp3.later hX hT
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          have hcv : LitTerm W strGate F val :=
            hli1 W T F hX1 hT1 hW hL (hargs' _ _ _ (Nat.le_refl _) hlt hw0 hr0) val rfl
          refine ⟨lit_foundIn hfd2 hX2 (by exact ⟨hce, hcv⟩), ?_⟩
          intro j w' a' hj1 hj2 hw' hr'
          rw [hs1] at hj1
          rw [he1] at hj2
          obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
          have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
          subst hwe
          have hae := Reads.functional (hr''.mono hp12.ext) hr'
          subst hae
          exact hargs' j w'' a'' (by omega) hj2 hw'' hr''
        cases out with
        | inl p =>
          obtain ⟨G2, hp3, h3, hcl3, hli3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, fun W T S F hX hT hW hP =>
            hcl3 W T S F hX hT hW (hpre G2 _ hp3 W T S F hX hT hW hP), fun W T F hX hT hW hL hP =>
            hli3 W T F hX hT hW hL (hpreL G2 _ hp3 W T F hX hT hW hL hP)⟩
        | inr p =>
          obtain ⟨G2, hp3, h3, hcl3, hli3, hfa3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, fun W T S F hX hT hW hP =>
            hcl3 W T S F hX hT hW (hpre G2 _ hp3 W T S F hX hT hW hP), fun W T F hX hT hW hL hP =>
            hli3 W T F hX hT hW hL (hpreL G2 _ hp3 W T F hX hT hW hL hP), hfa3⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

theorem reads_shape_of_slot {R : Rd} {v : nbe.V} {a : CVal} {x : nbe.Val} (hr : ReadsVal R v a)
    (hsv : R.slotVal v = some x) (hn : ∀ h sp, x ≠ .Neutral h sp) (hs : ∀ l, x ≠ .«Sort» l)
    (hnat : ∀ i, x ≠ .Nat i) (hst : ∀ e, x ≠ .Str e) (hu : x ≠ .Unused) :
    (∃ d σ b, a = .lam d σ b) ∨ IsPi a := by
  cases hr with
  | neutral hv _ _ => rw [hsv] at hv; cases hv; exact absurd rfl (hn _ _)
  | lam _ _ => exact .inl ⟨_, _, _, rfl⟩
  | pi _ _ => exact .inr trivial
  | lamType _ _ _ => exact .inr trivial
  | sort hv _ => rw [hsv] at hv; cases hv; exact absurd rfl (hs _)
  | nat hv _ => rw [hsv] at hv; cases hv; exact absurd rfl (hnat _)
  | str hv => rw [hsv] at hv; cases hv; exact absurd rfl (hst _)
  | unused hv => rw [hsv] at hv; cases hv; exact absurd rfl hu

theorem reads_neutral_inv {R : Rd} {v : nbe.V} {a : CVal} {hd : nbe.Head} {sp : U32} (hr : ReadsVal R v a)
    (hsv : R.slotVal v = some (.Neutral hd sp)) :
    ∃ ch es, a = .neutral ch es ∧ Reads R .head hd ch ∧ Reads R .spine sp es := by
  cases hr with
  | neutral hv hh hs => rw [hsv] at hv; cases hv; exact ⟨_, _, rfl, hh, hs⟩
  | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
    rw [hsv] at hv; cases hv

theorem u32_sub_one_val {x y : U32}
    (h : lift (x.wrapping_sub 1#u32) = Result.ok y) (hx : 1 ≤ x.val) : y.val = x.val - 1 := by
  rw [← Result.ok_injective h]
  exact Leap.Refinement.Models.uscalar_wrapping_sub_val x 1#u32 hx

theorem quote_fail_str_post {A : Bool} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {msg : Str} {f : nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (h : nbe.Engine.fail_str en msg = Result.ok (f, en')) :
    ReadbackPostIn A rows G Δ en en' G ∧ FailureAt G Δ en' f := by
  obtain ⟨payload, hpayload, rfl⟩ := fail_str_engine_eq h
  obtain ⟨e, rfl⟩ := into_failure_str hpayload
  refine ⟨ReadbackPostIn.of_engine ho (EnginePost.of_failure hinv), ?_⟩
  intro payload he
  cases Option.some.inj he
  trivial

/-- Return type of a quotation helper step: a result term handle and updated engine. -/
abbrev QuoteReply := core.result.Result U32 nbe.Fail × nbe.Engine

/-- Read back the head of a neutral value, returning either the head handle and spine index or an early exit. -/
noncomputable def quoteHeadRun (fs : Proof.Quote.Functions) (en : nbe.Engine)
    (v : nbe.V) (hd : nbe.Head) (sp : U32) :
    Result ((nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply) :=
  match hd with
  | nbe.Head.Var level _ =>
    if level >= en.d then do
      let (f, en1) ← nbe.Engine.fail_str en (toStr "read-back of a variable out of scope")
      Result.ok (.inr (.Err f, en1))
    else do
      let i ← lift (Std.U32.wrapping_sub en.d 1#u32)
      let i1 ← lift (Std.U32.wrapping_sub i level)
      let (e, t) ← term.Terms.node en.t (expr_ast.Node.Bound i1)
      Result.ok (.inl ({ en with t }, hd, sp, e))
  | nbe.Head.Local id => do
    let i ← lift (UScalar.cast .Usize id)
    let li ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.LocalInfo) en.s.locals i
    let (e, t) ← term.Terms.node en.t (.Free li.index)
    Result.ok (.inl ({ en with t }, hd, sp, e))
  | nbe.Head.Let val0 _ => do
    let (r, next) ← nbe.Engine.apply_spine en val0 sp
    match r with
    | core.result.Result.Ok applied =>
      let res ← Proof.Quote.quote fs next applied
      Result.ok (Sum.inr res)
    | core.result.Result.Err f =>
      Result.ok (Sum.inr (.Err f, next))
  | nbe.Head.Proj n i s1 => do
    let (r, next) ← Proof.Quote.quote fs en s1
    match r with
    | core.result.Result.Ok val =>
      let (e, t) ← term.Terms.node next.t (expr_ast.Node.Proj n i val)
      Result.ok (Sum.inl ({ next with t }, hd, sp, e))
    | core.result.Result.Err _ =>
      Result.ok (Sum.inr (r, next))
  | nbe.Head.Stuck f => do
    let (r, next) ← Proof.Quote.quote fs en f
    match r with
    | core.result.Result.Ok val =>
      Result.ok (Sum.inl (next, hd, sp, val))
    | core.result.Result.Err _ =>
      Result.ok (Sum.inr (r, next))
  | nbe.Head.Const n l c1 => do
    let v2 ← nbe.Engine.view en
    let s1 ← nbe.View.levels v2 l
    let levels ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    let i := alloc.vec.Vec.len levels
    let (e, levels1) ←
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        { start := 0#usize, «end» := i } v en hd sp n l c1 sp n l
        levels en.env en.context
    let s2 := alloc.vec.Vec.deref levels1
    let (e1, t) ← term.Terms.constant e.t n s2
    Result.ok (Sum.inl ({ e with t }, hd, sp, e1))

private def QuoteHeadPost (A : Bool) (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx)
    (en : nbe.Engine) (ch : CHead) (es : List CVal) (sp : U32) (s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply) : Prop :=
  (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ ReadbackPostIn A rows G Δ en E G1 ∧
    e1.val < termLen E.t.scope ∧ QuoteCleanIn A E G1 Δ (fun W S F => CleanHead W S F ch) (.Ok e1) ∧
    QuoteLitIn A E G1 Δ (fun W F => LitHead W strGate F ch) (.Ok e1)) ∨
  (∃ G1 p, s = .inr p ∧ ReadbackPostIn A rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
    QuoteCleanIn A p.2 G1 Δ (fun W S F => CleanVal W S F (.neutral ch es)) p.1 ∧
    QuoteLitIn A p.2 G1 Δ (fun W F => LitVal W strGate F (.neutral ch es)) p.1 ∧ (∀ f, p.1 = .Err f → FailureAt G1 Δ p.2 f))

private theorem quote_head_var (fs : Proof.Quote.Functions)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {sp : U32}
    {ch : CHead} {es : List CVal} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply} {level : U32} {ty : nbe.V}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hs : quoteHeadRun fs en v (.Var level ty) sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  unfold QuoteHeadPost
  unfold quoteHeadRun at hs
  dsimp only at hs
  split at hs
  · obtain ⟨⟨f, en1⟩, hf, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨hp, hplain⟩ := quote_fail_str_post hinv ho hf
    exact .inr ⟨G, _, rfl, hp, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err,
      (fun _ _ => hplain)⟩
  · obtain ⟨i, _, hs⟩ := bind_eq_ok hs
    obtain ⟨i1, _, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Bound i1) (r := .bound i1.val) rfl
      (fun _ hv => by cases hv) hn
    exact .inl ⟨G, _, _, _, rfl, hp, hlt, (fun W T S F hX _ _ _ e he => by
      cases he; exact clean_foundIn hfd hX (by exact trivial)), fun W T F hX _ _ _ _ e he => by
      cases he; exact lit_foundIn hfd hX (by exact trivial)⟩

private theorem quote_head_local (fs : Proof.Quote.Functions)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {sp : U32}
    {ch : CHead} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply} {id : U32}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    {es : List CVal}
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Local id) sp))
    (hhr : Reads (EngineRd en) .head (.Local id) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (ha : (G.handles.val v).Allows Δ)
    (hs : quoteHeadRun fs en v (.Local id) sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  unfold QuoteHeadPost
  unfold quoteHeadRun at hs
  dsimp only at hs
  obtain ⟨i, hi, hs⟩ := bind_eq_ok hs
  obtain ⟨li, hli, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  have hiv : i.val = id.val := by
    simp only [lift] at hi; cases Result.ok_injective hi; exact cast_usize_val id
  have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
  obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
  have hne := hinv.locals_ne_of_local hsv hsph hli' ha
  obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Free li.index) (r := .free li.index) rfl
    (fun _ _ => hne) hn
  refine .inl ⟨G, _, _, _, rfl, hp, hlt, fun W T S F hX _ _ hP e he => ?_, fun W T F hX _ _ _ hP e he => ?_⟩
  · cases he
    refine clean_foundIn hfd hX ?_
    cases hhr with
    | loc hi _ =>
      have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi)
      subst hli2
      exact hP.1
  · cases he
    refine lit_foundIn hfd hX ?_
    cases hhr with
    | loc hi _ =>
      have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi)
      subst hli2
      exact hP.1

private theorem quote_head_proj (fs : Proof.Quote.Functions)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {sp : U32}
    {ch : CHead} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply} {n i : U32} {s1 : nbe.V}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    {es : List CVal}
    (hc : QuoteContractIn A rows fs) (hsv : (EngineRd en).slotVal v = some (.Neutral (.Proj n i s1) sp))
    (hhr : Reads (EngineRd en) .head (.Proj n i s1) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : quoteHeadRun fs en v (.Proj n i s1) sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  unfold QuoteHeadPost
  unfold quoteHeadRun at hs
  dsimp only at hs
  obtain ⟨⟨r1, en1⟩, hq, hs⟩ := bind_eq_ok hs
  obtain ⟨r0, rfl, hrs⟩ : ∃ r0, ch = .proj n i.val r0 ∧ ReadsVal (EngineRd en) s1 r0 := by
    cases hhr with
    | proj hrs => exact ⟨_, rfl, hrs⟩
  have hbs : r0.Below en.d.val := by
    cases hbh with
    | proj h0 => exact h0
  have has : (G.handles.val s1).Allows Δ := by
    obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
    obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Proj n i s1) sp vs hsv hsph
    rw [hGv] at ha
    exact LocalOrigin.join_allows_left ha
  obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := hc.quote hinv ho hrs hbs has hq
  cases r1 with
  | Err _ =>
    cases Result.ok_injective hs
    exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
  | Ok val =>
    obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨rs, hrs'⟩ := hp1.outer.decodes (hout1 val rfl)
    obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Proj n i val) ⟨rs, rfl, hrs'⟩
      (fun _ hv => by cases hv) hn
    refine .inl ⟨G1, _, _, _, rfl, hp1.trans hp2, hlt, fun W T S F hX hT hW hP e he => ?_,
      fun W T F hX hT hW hL hP e he => ?_⟩
    · cases he
      obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact clean_foundIn hfd hX (by exact ⟨hP.1, hcl1 W T S F hX1 hT1 hW hP.2 val rfl⟩)
    · cases he
      obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact lit_foundIn hfd hX (by exact hli1 W T F hX1 hT1 hW hL hP val rfl)

private theorem quote_head_stuck (fs : Proof.Quote.Functions)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {sp : U32}
    {ch : CHead} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply} {f : nbe.V}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    {es : List CVal}
    (hc : QuoteContractIn A rows fs) (hsv : (EngineRd en).slotVal v = some (.Neutral (.Stuck f) sp))
    (hhr : Reads (EngineRd en) .head (.Stuck f) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : quoteHeadRun fs en v (.Stuck f) sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  unfold QuoteHeadPost
  unfold quoteHeadRun at hs
  dsimp only at hs
  obtain ⟨⟨r1, en1⟩, hq, hs⟩ := bind_eq_ok hs
  obtain ⟨f0, rfl, hrf⟩ : ∃ f0, ch = .stuck f0 ∧ ReadsVal (EngineRd en) f f0 := by
    cases hhr with
    | stuck hrf _ => exact ⟨_, rfl, hrf⟩
  have hbf : f0.Below en.d.val := by
    cases hbh with
    | stuck h0 => exact h0
  have haf : (G.handles.val f).Allows Δ := by
    obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
    obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Stuck f) sp vs hsv hsph
    rw [hGv] at ha
    exact LocalOrigin.join_allows_left ha
  obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := hc.quote hinv ho hrf hbf haf hq
  cases r1 with
  | Err _ =>
    cases Result.ok_injective hs
    exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
  | Ok val =>
    cases Result.ok_injective hs
    exact .inl ⟨G1, en1, _, val, rfl, hp1, hout1 val rfl, hcl1, hli1⟩

private theorem quote_head_const (fs : Proof.Quote.Functions)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {sp : U32}
    {ch : CHead} {es : List CVal} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply} {n : U32} {l : nbe.List} {c1 : nbe.Class}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hhr : Reads (EngineRd en) .head (.Const n l c1) ch)
    (hs : quoteHeadRun fs en v (.Const n l c1) sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  unfold QuoteHeadPost
  unfold quoteHeadRun at hs
  dsimp only at hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  obtain ⟨s1, _, hs⟩ := bind_eq_ok hs
  obtain ⟨levels, _, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨e, levels1⟩, hl0, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨e1, t⟩, hcst, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  obtain ⟨t1, ht1, hls⟩ := quote_loop0_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl0
  simp only at ht1
  subst ht1
  have hp1 : ReadbackPostIn A rows G Δ en { en with t := t1 } G := ReadbackPostIn.of_levels hinv ho hls
  unfold term.Terms.constant at hcst
  obtain ⟨ua, _, hcst⟩ := bind_eq_ok hcst
  obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Const n ua) rfl (fun _ hv => by cases hv) hcst
  refine .inl ⟨G, _, _, _, rfl, hp1.trans hp2, hlt, fun W T S F hX _ _ hP e he => ?_,
    fun W T F hX _ _ _ _ e he => by cases he; exact lit_foundIn hfd hX (by exact trivial)⟩
  cases he
  refine clean_foundIn hfd hX ?_
  cases hhr with
  | const _ => exact hP

private theorem quote_head_let (fs : Proof.Quote.Functions)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {sp : U32}
    {ch : CHead} {es : List CVal} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply} {val0 ty0 : nbe.V}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hc : QuoteContractIn A rows fs) (hsv : (EngineRd en).slotVal v = some (.Neutral (.Let val0 ty0) sp))
    (hhr : Reads (EngineRd en) .head (.Let val0 ty0) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : quoteHeadRun fs en v (.Let val0 ty0) sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  unfold QuoteHeadPost
  unfold quoteHeadRun at hs
  dsimp only at hs
  obtain ⟨⟨r1, en1⟩, hap, hs⟩ := bind_eq_ok hs
  obtain ⟨xv, tv, rfl, hxv, _⟩ : ∃ xv tv, ch = .letVal xv tv ∧ ReadsVal (EngineRd en) val0 xv ∧ ReadsVal (EngineRd en) ty0 tv := by
    cases hhr with | letVal hv ht => exact ⟨_, _, rfl, hv, ht⟩
  have hbx : xv.Below en.d.val := by cases hbh with | letVal hx _ => exact hx
  obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
  obtain ⟨hGv, husable, hheadCh⟩ := hinv.neuOrigin v (.Let val0 ty0) sp vs hsv hsph
  have hheadA : (headOrigin G (EngineRd en) (.Let val0 ty0)).Allows Δ := by
    rw [hGv] at ha; exact LocalOrigin.join_allows_left ha
  have hvalA : (G.handles.val val0).Allows Δ := hheadCh.1 Δ hheadA
  have hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ := fun u hu => husable u hu Δ ha
  have hj : ((G.handles.val val0).join (LocalOrigin.joinList (vs.map G.handles.val))).Allows Δ :=
    (LocalOrigin.joinList_allows_refines hvalA (fun o' ho' => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'; exact hvsA u hu)).1
  obtain ⟨G1, hp1e, hout⟩ := engine_apply_spine_sound (worldIn A en) hinv hxv hspr hsph hbx hbel hvalA hvsA hap
  have hp1 := ReadbackPostIn.of_engine ho hp1e
  cases r1 with
  | Err f =>
    cases Result.ok_injective hs
    exact .inr ⟨G1, _, rfl, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err,
      fun _ hf => by cases hf; exact FailureAt.of_engineIn ho hp1e hout⟩
  | Ok applied =>
    obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
    obtain ⟨p, hq, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := hc.quote hp1.inv hp1.outer hvr
      (by rw [hp1.d]; exact hsc _ ⟨hbx, hbel⟩) (hus Δ hj) hq
    refine .inr ⟨G2, p, rfl, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_,
      fun W T F hX hT hW hL hP => ?_, hfa2⟩
    · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW ⟨hP.1.1, hP.2⟩)
    · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL ⟨hP.1.1, hP.2⟩)

private theorem quote_head_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {es : List CVal} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hhr : Reads (EngineRd en) .head hd ch)
    (hspr : Reads (EngineRd en) .spine sp es) (hbh : ch.Below en.d.val) (hbel : ∀ x ∈ es, x.Below en.d.val)
    (ha : (G.handles.val v).Allows Δ)
    (hs : quoteHeadRun fs en v hd sp = Result.ok s) : QuoteHeadPost A rows G Δ en ch es sp s := by
  cases hd with
  | Var level ty => exact quote_head_var fs hinv ho hs
  | Local id => exact quote_head_local fs hinv ho hsv hhr hspr ha hs
  | Let val0 ty0 => exact quote_head_let fs hinv ho hc hsv hhr hspr hbh hbel ha hs
  | Proj n i s1 => exact quote_head_proj fs hinv ho hc hsv hhr hspr hbh ha hs
  | Stuck f => exact quote_head_stuck fs hinv ho hc hsv hhr hspr hbh ha hs
  | Const n l c1 => exact quote_head_const fs hinv ho hhr hs

/-- Read back a neutral value by reading back its head and folding its spine. -/
noncomputable def quoteNeutralRun (fs : Proof.Quote.Functions) (en : nbe.Engine)
    (v : nbe.V) (hd : nbe.Head) (sp : U32) : Result QuoteReply := do
  let s ← quoteHeadRun fs en v hd sp
  match s with
  | Sum.inl t =>
    let (e, _, sp1, e1) := t
    let i ← lift (UScalar.cast .Usize sp1)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Spine)
        e.s.spines i
    let i1 ← lift (UScalar.cast .Usize s1.len)
    let s2 : (nbe.Engine × U32) ⊕ QuoteReply ←
      Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1 fs
        { start := 0#usize, «end» := i1 } e e1 s1.start
    match s2 with
    | Sum.inl p =>
      let (e2, e3) := p
      Result.ok (core.result.Result.Ok e3, e2)
    | Sum.inr p => Result.ok p
  | Sum.inr p => Result.ok p

private theorem quote_neutral_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {es : List CVal} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hhr : Reads (EngineRd en) .head hd ch)
    (hspr : Reads (EngineRd en) .spine sp es) (hb : (CVal.neutral ch es).Below en.d.val)
    (ha : (G.handles.val v).Allows Δ) (h : quoteNeutralRun fs en v hd sp = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F (.neutral ch es)) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F (.neutral ch es)) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
    cases hb with
    | neutral hh hargs => exact ⟨hh, hargs⟩
  unfold quoteNeutralRun at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hS := quote_head_step fs hc hinv ho hsv hhr hspr hbh hbel ha hs
  rcases hS with ⟨G1, E, hd', e1, rfl, hp1, he1, hcl1, hli1⟩ | ⟨G1, p, rfl, hp1, hout1, hcl1, hli1, hfa1⟩
  · simp only at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨s2, hloop, h⟩ := bind_eq_ok h
    have hiv : i.val = sp.val := by
      simp only [lift] at hi; cases Result.ok_injective hi; exact cast_usize_val sp
    have hs1' : E.s.spines.val[sp.val]? = some s1 := by rw [← hiv]; exact vec_index hs1
    have hi1v : i1.val = s1.len.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val s1.len
    have hpre := spine_args_preIn hinv hsv hspr hbel ha hp1 hs1'
    have hrec := hc.loop hp1.inv hp1.outer he1 (G := G1) (iter := { start := 0#usize, «end» := i1 })
      (start := s1.start) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) hloop
    have hmem := spine_args_memIn hspr hp1 hs1'
    -- the head and the arguments of a clean neutral are clean
    have hpre' : ∀ (G2 : Ghost) (en3 : nbe.Engine), ReadbackPostIn A rows G1 Δ E en3 G2 →
        ∀ W T S F, WorldExtends (worldIn A en3) W → LocalTable.Grows G2.locals T →
        CleanWorld W T Δ.context S F → CleanVal W S F (.neutral ch es) →
        CleanTerm W S F e1 ∧ ArgsClean E { start := 0#usize, «end» := i1 } s1.start W S F := by
      intro G2 en3 hp3 W T S F hX hT hW hP
      obtain ⟨hX1, hT1⟩ := hp3.later hX hT
      refine ⟨hcl1 W T S F hX1 hT1 hW hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
      exact cleanSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)
    have hpreL : ∀ (G2 : Ghost) (en3 : nbe.Engine), ReadbackPostIn A rows G1 Δ E en3 G2 →
        ∀ W T F, WorldExtends (worldIn A en3) W → LocalTable.Grows G2.locals T →
        LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F (.neutral ch es) →
        LitTerm W strGate F e1 ∧ ArgsLit E { start := 0#usize, «end» := i1 } s1.start W F := by
      intro G2 en3 hp3 W T F hX hT hW hL hP
      obtain ⟨hX1, hT1⟩ := hp3.later hX hT
      refine ⟨hli1 W T F hX1 hT1 hW hL hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
      exact litSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)
    cases s2 with
    | inl q =>
      obtain ⟨E2, e3⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G2, hp2, hlt, hcl2, hli2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP =>
        hcl2 W T S F hX hT hW (hpre' G2 _ hp2 W T S F hX hT hW hP), fun W T F hX hT hW hL hP =>
        hli2 W T F hX hT hW hL (hpreL G2 _ hp2 W T F hX hT hW hL hP), (fun _ he => by cases he)⟩
    | inr q =>
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G2, hp2, hout, hcl2, hli2, hfa2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, hout, fun W T S F hX hT hW hP =>
        hcl2 W T S F hX hT hW (hpre' G2 _ hp2 W T S F hX hT hW hP), fun W T F hX hT hW hL hP =>
        hli2 W T F hX hT hW hL (hpreL G2 _ hp2 W T F hX hT hW hL hP), hfa2⟩
  · simp only at h
    cases Result.ok_injective h
    exact ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩

private theorem quote_node_finish {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {a : CVal} {n : expr_ast.Node} {i : U32}
    (hp : ReadbackPostIn A rows G Δ en en' G') (hlt : i.val < termLen en'.t.scope)
    (hfd : Found en'.t.scope n i)
    (hClean : ∀ W T S F, WorldExtends (worldIn A en') W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanVal W S F a → TermNodeClean W S F n)
    (hLit : ∀ W T F, WorldExtends (worldIn A en') W → LocalTable.Grows G'.locals T →
      LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a → TermNodeLit W F n) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut (.Ok i) en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) (.Ok i) ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a) (.Ok i) ∧
      ∀ f, core.result.Result.Ok i = .Err f → FailureAt G' Δ en' f := by
  refine ⟨G', hp, fun _ he => ?_, fun W T S F hX hT hW hP _ he => ?_,
    fun W T F hX hT hW hL hP _ he => ?_, fun _ he => by cases he⟩
  · cases he
    exact hlt
  · cases he
    exact clean_foundIn hfd hX (hClean W T S F hX hT hW hP)
  · cases he
    exact lit_foundIn hfd hX (hLit W T F hX hT hW hL hP)

/-- The binder branch of the generated quote closure, with its recursive calls exposed. -/
noncomputable def quoteBinderRun (fs : Proof.Quote.Functions) (original : nbe.Engine)
    (v : nbe.V) : Result (core.result.Result U32 nbe.Fail × nbe.Engine) := do
  let (r, en) ← nbe.Engine.lam_domain original v
  match r with
  | core.result.Result.Ok val =>
    let (r1, en1) ← Proof.Quote.quote fs en val
    match r1 with
    | core.result.Result.Ok val1 =>
      let (x, en2) ← nbe.Engine.fresh en1 en1.d val
      let i ← lift (Std.U32.wrapping_add en2.d 1#u32)
      let (result, en3) ← Proof.Quote.quote_body fs { en2 with d := i } v x
      let i1 ← lift (Std.U32.wrapping_sub en3.d 1#u32)
      match result with
      | core.result.Result.Ok body =>
        let v2 ← nbe.Engine.view { en3 with d := i1 }
        let v3 ← nbe.View.val v2 v
        let b ←
          match v3 with
          | nbe.Val.Lam _ _ _ => Result.ok true
          | _ => Result.ok false
        if b
        then
          let (i2, t) ← term.Terms.node en3.t (expr_ast.Node.Lam val1 body)
          Result.ok (core.result.Result.Ok i2,
            { en3 with t, d := i1 })
        else
          let (i2, t) ← term.Terms.node en3.t (expr_ast.Node.Pi val1 body)
          Result.ok (core.result.Result.Ok i2,
            { en3 with t, d := i1 })
      | core.result.Result.Err _ =>
        let (f, tupled_args1) ←
          nbe.diagnostic.Engine.binder_failure { en3 with d := i1 } val
        Result.ok (core.result.Result.Err f, tupled_args1)
    | core.result.Result.Err _ => Result.ok (r1, en1)
  | core.result.Result.Err e =>
    Result.ok (core.result.Result.Err e, en)

private theorem quote_binder_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hr : ReadsVal (EngineRd en) v a)
    (hshape : (∃ d σ body, a = .lam d σ body) ∨ IsPi a)
    (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (h : quoteBinderRun fs en v = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  unfold quoteBinderRun at h
  obtain ⟨⟨r0, en1⟩, hld, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1e, hdom⟩ := engine_lam_domain_sound (worldIn A en) hinv hr hshape hb ha hld
  have hp1 := ReadbackPostIn.of_engine ho hp1e
  cases r0 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ hf => by
      cases hf; exact FailureAt.of_engineIn ho hp1e hdom)⟩
  | Ok val =>
    obtain ⟨D, hDr, hDsc, hDus, hDev⟩ := hdom
    obtain ⟨⟨r1, en2⟩, hq, h⟩ := bind_eq_ok h
    have hDb : D.Below en1.d.val := by rw [hp1.d]; exact hDsc _ hb
    have hDa : (G1.handles.val val).Allows Δ := hDus Δ ha
    obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := hc.quote hp1.inv hp1.outer hDr hDb hDa hq
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hout2, QuoteCleanIn.err, QuoteLitIn.err, hfa2⟩
    | Ok val1 =>
      obtain ⟨⟨x, en3⟩, hfr, h⟩ := bind_eq_ok h
      obtain ⟨G3, hp3e, hxr, hGx⟩ := Inv.of_fresh hp2.inv (hDr.mono hp2.ext) hfr
      have hp3 := ReadbackPostIn.of_engine hp2.outer hp3e
      have hp123 := hp12.trans hp3
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, en4⟩, hqb, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hd2 : en2.d = en.d := hp12.d
      have hiv : i.val = en.d.val + 1 := by
        rw [← Result.ok_injective hi]
        change (en3.d.wrapping_add 1#u32).val = _
        rw [hp3.d, Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr), hd2, show (1#u32).val = 1 from rfl]
      have hxb : (CVal.rigidVar en2.d.val D).Below i.val :=
        .neutral (.rigid (by rw [hd2]; omega) (hDsc _ (CVal.Below.mono (by omega) hb))) (fun _ hm => nomatch hm)
      have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
      have hxa : (G3.handles.val x).Allows Δ := by rw [hGx, hp2.ghost.valOrigin hDr]; exact hDa
      obtain ⟨G4, hp4, hout4, hcl4, hli4, hfa4⟩ := hc.body (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
        (hr.mono hp123.ext) hshape hxr (CVal.Below.mono (show en.d.val ≤ i.val by omega) hb) hxb hva hxa hqb
      have hi1v : i1 = en3.d := by
        apply UScalar.eq_of_val_eq
        have h4 : en4.d = i := hp4.d
        rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hp3.d, hd2]
        omega
      have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
      have hp1234 := hp123.trans hseg
      -- the domain and the body of a clean binder are clean
      have hDcl : ∀ W T S F, WorldExtends (worldIn A en4) W → LocalTable.Grows G4.locals T →
          CleanWorld W T Δ.context S F → CleanVal W S F a →
          CleanTerm W S F val1 ∧ ∀ e, res = .Ok e → CleanTerm W S F e := by
        intro W T S F hX hT hW hP
        obtain ⟨hX3, hT3⟩ := hseg.later hX hT
        obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
        obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
        have hD : CleanVal W S F D := clean_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hP
        exact ⟨hcl2 W T S F hX2 hT2 hW hD val1 rfl, hcl4 W T S F hX hT hW
          ⟨hP, by simpa [CVal.rigidVar, CleanVal, CleanHead, CleanSpine] using hD⟩⟩
      have hDclL : ∀ W T F, WorldExtends (worldIn A en4) W → LocalTable.Grows G4.locals T →
          LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a →
          LitTerm W strGate F val1 ∧ ∀ e, res = .Ok e → LitTerm W strGate F e := by
        intro W T F hX hT hW hL hP
        obtain ⟨hX3, hT3⟩ := hseg.later hX hT
        obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
        obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
        have hD : LitVal W strGate F D := lit_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hL hP
        exact ⟨hli2 W T F hX2 hT2 hW hL hD val1 rfl, hli4 W T F hX hT hW hL
          ⟨hP, by simpa [CVal.rigidVar, LitVal, LitHead, LitSpine] using hD⟩⟩
      cases res with
      | Ok body =>
        obtain ⟨vw2, _, h⟩ := bind_eq_ok h
        obtain ⟨xv2, _, h⟩ := bind_eq_ok h
        obtain ⟨bb, _, h⟩ := bind_eq_ok h
        have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
        have hlt2 : body.val < termLen en4.t.scope := hout4 body rfl
        obtain ⟨rd, hrd⟩ := hseg.outer.decodes hlt1
        obtain ⟨rbd, hrbd⟩ := hseg.outer.decodes hlt2
        split at h
        · obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hseg.inv hseg.outer (n := .Lam val1 body)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          apply quote_node_finish (hp1234.trans hp5) hlt hfd
          · intro W T S F hX hT hW hP
            obtain ⟨hX4, hT4⟩ := hp5.later hX hT
            obtain ⟨hd1, hd2⟩ := hDcl W T S F hX4 hT4 hW hP
            exact ⟨hd1, hd2 body rfl⟩
          · intro W T F hX hT hW hL hP
            obtain ⟨hX4, hT4⟩ := hp5.later hX hT
            obtain ⟨hd1, hd2⟩ := hDclL W T F hX4 hT4 hW hL hP
            exact ⟨hd1, hd2 body rfl⟩
        · obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hseg.inv hseg.outer (n := .Pi val1 body)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          apply quote_node_finish (hp1234.trans hp5) hlt hfd
          · intro W T S F hX hT hW hP
            obtain ⟨hX4, hT4⟩ := hp5.later hX hT
            obtain ⟨hd1, hd2⟩ := hDcl W T S F hX4 hT4 hW hP
            exact ⟨hd1, hd2 body rfl⟩
          · intro W T F hX hT hW hL hP
            obtain ⟨hX4, hT4⟩ := hp5.later hX hT
            obtain ⟨hd1, hd2⟩ := hDclL W T F hX4 hT4 hW hL hP
            exact ⟨hd1, hd2 body rfl⟩
      | Err f0 =>
        obtain ⟨⟨f, en5⟩, hbf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hp234 := hp2.trans (hp3.trans hseg)
        have hdom : ValAt G4 Δ (EngineRd { en4 with d := i1 }) i1 val :=
          ⟨D, hDr.mono hp234.ext, by rw [hi1v, hp3.d, hd2, ← hp1.d]; exact hDb,
            by rw [hp234.ghost.valOrigin hDr]; exact hDa⟩
        have hp5 := ReadbackPostIn.of_engine hseg.outer (EnginePost.of_binder_failure hseg.inv hbf)
        refine ⟨G4, hp1234.trans hp5, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, ?_⟩
        intro _ _
        have hscope : en5.t.scope = en4.t.scope := by
          obtain ⟨_, hshape⟩ := binder_failure_engine_eq hbf
          rw [hshape]
        unfold FailureAt
        rw [hscope]
        exact binder_failure_failureOK (en := { en4 with d := i1 }) (hfa4 f0 rfl) hdom hbf

theorem quote_call_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteCallSpecIn A rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once
        (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv hvw
  cases xv
  case Neutral hd sp =>
    obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
    exact quote_neutral_step fs hc hinv ho hsv hhr hspr hb ha h
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, hex, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, t⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨t1, ht1, hls⟩ := export_level_frame _ _ _ hex
    simp only at ht1
    subst ht1
    have hp1 : ReadbackPostIn A rows G Δ en { en with t := t1 } G := ReadbackPostIn.of_levels hinv ho hls
    obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .«Sort» l1) rfl (fun _ hv => by cases hv) hn
    exact quote_node_finish (hp1.trans hp2) hlt hfd (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial)
  case Nat i =>
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨a0, _, h⟩ := bind_eq_ok h
    obtain ⟨a1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Nat a1) rfl (fun _ hv => by cases hv) hn
    exact quote_node_finish hp hlt hfd (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial)
  case Str e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
    refine ⟨G, ReadbackPostIn.refl hinv ho, fun e' he => ?_, fun W T S F hX _ _ hP e' he => ?_,
      fun W T F hX _ _ _ hP e' he => ?_, (fun _ he => by cases he)⟩
    · cases he
      have hs' := hs
      rw [worldIn_node] at hs'
      exact termCell_some_lt ho.store.terms.store.packed hs'
    · cases he
      refine CleanTerm.of_node (hX.node _ _ hs) ?_
      cases hr with
      | str _ => exact hP
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
        rw [hsv] at hv; cases hv
    · exfalso
      cases hr with
      | str _ => simp [LitVal, strGate] at hP
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
        rw [hsv] at hv; cases hv
  case Unused =>
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hplain⟩ := quote_fail_str_post hinv ho hf
    exact ⟨G, hp, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ _ => hplain)⟩
  all_goals
    have hshape := reads_shape_of_slot hr hsv (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    exact quote_binder_step fs hc hinv ho hr hshape hb ha h

theorem quote_body_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteBodySpecIn A rows (Proof.Quote.quote_body (Proof.Quote.body fs)) := by
  intro G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax h
  dsimp only [Proof.Quote.body, Proof.Quote.quote_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  split at h
  · obtain ⟨⟨r0, en1⟩, hap, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ := engine_apply_sound (worldIn A en) hinv hrv hrx hbv hbx hav hax hap
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ hf => by
        cases hf; exact FailureAt.of_engineIn ho hp1e hout)⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := hc.quote hp1.inv hp1.outer hvr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_, fun W T F hX hT hW hL hP => ?_, hfa2⟩
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hP)
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL hP)
  · rename_i hnb
    have hpi : IsPi a := by
      rcases hshape with ⟨d, σ, bd, rfl⟩ | hpi
      · exfalso
        cases hrv with
        | lam hv _ =>
          rw [hsv] at hv
          cases hv
          simp only at hbb
          cases Result.ok_injective hbb
          exact hnb rfl
      · exact hpi
    obtain ⟨⟨r0, en1⟩, hin, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ :=
      engine_instantiate_sound (worldIn A en) hinv hrv hpi hrx hbv hbx hav hax hin
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ hf => by
        cases hf; exact FailureAt.of_engineIn ho hp1e hout)⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := hc.quote hp1.inv hp1.outer hτr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_, fun W T F hX hT hW hL hP => ?_, hfa2⟩
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hP)
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL hP)


/-- The `quote` block satisfies its contract, under either mode. -/
theorem quote_contractIn (A : Bool) : QuoteContractIn A rows Proof.Quote.functions := by
  exact Proof.Quote.induct _ (QuoteContractIn_admissible A) fun fs hc =>
    ⟨quote_fn_step fs hc, quote_call_step fs hc, quote_body_step fs hc, quote_loop_step fs hc⟩

/-- `Engine::quote` on a value that reads in the current frame keeps `Inv` in the engine's world under the mode and
what that world needs to match the engine, grows the term arenas privately, and returns a term of the written store
or a refusal that reads back against it. -/
theorem quote_invIn (A : Bool) : QuoteSpecIn A rows nbe.Engine.quote := by
  exact Proof.Quote.quote.eq_functions ▸ (quote_contractIn A).quote

/-- `Engine::quote` on a value that reads in the current frame keeps `Inv` in the engine's own world and
`OuterOK`, and returns a term of the written store. -/
theorem quote_inv : QuoteSpec rows nbe.Engine.quote := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  obtain ⟨G', hp, hout, hcl, hli, hfa⟩ := quote_invIn true hinv (ho.toIn true) hr hb ha h
  exact ⟨G', hp.toQuotePost, hout, hcl, hli, hfa, hp.grow⟩


theorem eval_term_ok (W : World) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {e : U32} {v : nbe.V} (hinv : Inv W G Δ en)
    (h : nbe.Engine.eval_term en e = Result.ok (.Ok v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧ ReadsVal (EngineRd en') v a ∧ (∀ k, a.Below k) ∧
      (G'.handles.val v).Allows Δ ∧ Replays W G'.locals Δ (.eval CEnv.empty e a) := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r0, en1⟩, hev, h⟩ := bind_eq_ok h
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, hp1, hout⟩ := engine_eval_sound W hinv hroot CEnv.Below.root hrootA hev
  cases r0 with
  | Err err =>
    obtain ⟨_, he⟩ := verdict_err (f := err) h
    cases he
  | Ok val =>
    obtain ⟨hr, rfl⟩ := verdict_ok h
    cases hr
    obtain ⟨a, har, hsc, hus, hevd⟩ := hout
    have heA : (evalOrigin W Δ G1.handles nbe.ROOT e).Allows Δ :=
      evalOrigin_allows_of_env (by rw [hp1.ghost.envOrigin hroot]; exact hrootA)
    exact ⟨G1, a, hp1, har, fun k => hsc k CEnv.Below.root, hus Δ heA, Evidence.replays hevd heA⟩

theorem types_agree_true (W : World) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay) (hbx : ax.Below en.d.val)
    (hby : ay.Below en.d.val) (hax : (G.handles.val x).Allows Δ) (hay : (G.handles.val y).Allows Δ)
    (h : nbe.Engine.types_agree en x y = Result.ok (.Ok true, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvReplays W G'.locals Δ ax ay := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨⟨r0, en1⟩, hcv, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hout⟩ := engine_conv_entry_sound W hinv hx hy hbx hby hax hay hcv
  cases r0 with
  | Err err =>
    obtain ⟨_, he⟩ := verdict_err (f := err) h
    cases he
  | Ok b =>
    obtain ⟨hr, rfl⟩ := verdict_ok h
    cases hr
    exact ⟨G1, hp1, ConversionEvidence.replays (hout rfl) (LocalOrigin.join_allows hax hay)⟩

/-- `Checker::defeq` accepting: both terms evaluate, and their values convert. -/
theorem checker_defeq_true (W : World) {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {a b : U32} (hinv : Inv W G Δ ck.en)
    (h : check.Checker.defeq ck a b = Result.ok (.Ok true, ck')) :
    ∃ G' va vb, EnginePost W G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      Replays W G'.locals Δ (.eval CEnv.empty a va) ∧ Replays W G'.locals Δ (.eval CEnv.empty b vb) ∧
      ConvReplays W G'.locals Δ va vb := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨r0, en1⟩, h0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok va =>
    obtain ⟨G1, a1, hp1, hr1, hb1, ha1, hev1⟩ := eval_term_ok W hinv h0
    obtain ⟨⟨r1, en2⟩, h1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok vb =>
      obtain ⟨G2, b2, hp2, hr2, hb2, ha2, hev2⟩ := eval_term_ok W hp1.inv h1
      obtain ⟨⟨r2, en3⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G3, hp3, hconv⟩ := types_agree_true W hp2.inv (hr1.mono hp2.ext) hr2 (hb1 _) (hb2 _)
        (by rw [hp2.ghost.valOrigin hr1]; exact ha1) ha2 h2
      have hp23 := hp2.trans hp3
      exact ⟨G3, a1, b2, (hp1.trans hp2).trans hp3, rfl,
        hev1.mono (WorldExtends.refl _) hp23.ghost.locals, hev2.mono (WorldExtends.refl _) hp3.ghost.locals,
        hconv⟩

/-- `Checker::infer_sort` as a quoting step: an engine call, then interning the sort's level. -/
theorem infer_sort_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.infer_sort ck e true = Result.ok (.Ok l, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧ ∃ τ u,
      LvlEval (arenaCell ck'.en.t.u.levels) l u ∧
      Replays (engineWorld ck'.en) G'.locals Δ (.infer .full CEnv.empty e τ) ∧
      Replays (engineWorld ck'.en) G'.locals Δ (.whnf τ (.sort u)) ∧
      ck'.en.locals = ck.en.locals := by
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, en1, t1, hp1, hls1, rfl, τ, u, hlv, hce⟩ := infer_sort_sound (engineWorld ck.en) hinv h
  have hq1 := QuotePost.of_engine ho hp1
  obtain ⟨hinv1, ho1, hX1, hsc1, hxL1⟩ := hq1.inv.level_step hq1.outer hls1
  have hq := hq1.trans (QuotePost.of_terms hinv1 ho1 (by rw [hsc1]; exact TermArenasExtend.refl _) hxL1 hX1)
  have heA : (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT e).Allows Δ :=
    evalOrigin_allows_of_env hrootA
  refine ⟨G1, hq, rfl, τ, u, hlv, ?_, ?_, hp1.sameLocalsVec⟩
  · exact (Replays.of_frames (fun Δ' hf => (hce Δ' hf).1) heA).mono hq.wx (fun _ _ _ h => h)
  · exact (Replays.of_frames (fun Δ' hf => (hce Δ' hf).2) heA).mono hq.wx (fun _ _ _ h => h)

/-- `Checker::certify` (`check.rs:398-412`): accepting a reduct `w` of `e` other than `e` certifies
that both are types whose values convert. -/
theorem certify_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.certify ck e w = Result.ok (.Ok (), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      ck'.en.locals = ck.en.locals := by
  unfold check.Checker.certify at h
  split at h
  · rename_i hwe
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, QuotePost.refl hinv ho, rfl, .inl hwe, rfl⟩
  · obtain ⟨⟨r0, ck1⟩, hs1, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok l1 =>
      obtain ⟨G1, hq1, hck1, τe, ue, -, hre1, hre2, hloc1⟩ := infer_sort_post hinv ho hs1
      obtain ⟨⟨r1, ck2⟩, hs2, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this
      | Ok l2 =>
        obtain ⟨G2, hq2, hck2, τw, uw, -, hrw1, hrw2, hloc2⟩ := infer_sort_post hq1.inv hq1.outer hs2
        obtain ⟨⟨r2, ck3⟩, hd, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ =>
          have := (Prod.mk.inj (Result.ok_injective h)).1
          cases this
        | Ok bv =>
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          split at h
          · rename_i hbv
            subst hbv
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G3, va, vb, hp3, hck3, hrva, hrvb, hconv⟩ :=
              checker_defeq_true (engineWorld ck2.en) hq2.inv hd
            have hq3 := QuotePost.of_engine hq2.outer hp3
            have hq23 := hq2.trans hq3
            refine ⟨G3, (hq1.trans hq2).trans hq3, ?_, .inr ⟨τe, ue, τw, uw, va, vb,
              hre1.mono hq23.wx hq23.ghost.locals, hre2.mono hq23.wx hq23.ghost.locals,
              hrw1.mono hq3.wx hq3.ghost.locals, hrw2.mono hq3.wx hq3.ghost.locals,
              hrva.mono hq3.wx (fun _ _ _ h => h), hrvb.mono hq3.wx (fun _ _ _ h => h),
              hconv.mono hq3.wx (fun _ _ _ h => h)⟩,
              hp3.sameLocalsVec.trans (hloc2.trans hloc1)⟩
            rw [hck3, hck2, hck1]
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            have := (Prod.mk.inj (Result.ok_injective h)).1
            cases this

/-- `Checker::reduce` (`check.rs:383-395`): the reduct is a term of the written store, clean in every
clean later world in which the term is. -/
theorem reduce_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.reduce ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      (∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w) ∧
      (∀ W T F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        LitWorld W strGate F → LitTable W strGate F T Δ.context → LitTerm W strGate F e → LitTerm W strGate F w) ∧
      ck'.en.locals = ck.en.locals := by
  unfold check.Checker.reduce at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hr
    exact ⟨G, QuotePost.refl hinv ho, rfl, he, fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h, rfl⟩
  · obtain ⟨⟨r0, en1⟩, hev, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok val =>
      obtain ⟨G1, a, hp1, hr1, hb1, ha1, hre⟩ := eval_term_ok (engineWorld ck.en) hinv hev
      have hq1 := QuotePost.of_engine ho hp1
      obtain ⟨⟨r1, en2⟩, hwh, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this
      | Ok val1 =>
        unfold nbe.Engine.weak_head at hwh
        obtain ⟨⟨r2, en2'⟩, hw2, hwh⟩ := bind_eq_ok hwh
        cases r2 with
        | Err err =>
          obtain ⟨_, hx⟩ := verdict_err (f := err) hwh
          cases hx
        | Ok val2 =>
          obtain ⟨hr, rfl⟩ := verdict_ok hwh
          cases hr
          obtain ⟨G2, hp2, hout2⟩ := engine_whnf_sound (engineWorld en1) hq1.inv hr1 (hb1 _) ha1 hw2
          have hq2 := QuotePost.of_engine hq1.outer hp2
          obtain ⟨⟨r3, en3⟩, hrb, h⟩ := bind_eq_ok h
          obtain ⟨hr3, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          unfold nbe.Engine.read_back at hrb
          obtain ⟨⟨r4, en4⟩, hq, hrb⟩ := bind_eq_ok hrb
          cases r4 with
          | Err err =>
            obtain ⟨_, hx⟩ := verdict_err (f := err) hrb
            rw [hx] at hr3
            cases hr3
          | Ok val4 =>
            obtain ⟨hr4, rfl⟩ := verdict_ok hrb
            rw [hr4] at hr3
            cases hr3
            obtain ⟨bv, hbr, hbsc, hbus, hwev⟩ := hout2
            obtain ⟨G3, hp3, hout3, hcl3, hli3, -⟩ := quote_invIn true hq2.inv (hq2.outer.toIn true) hbr
              (by rw [hp2.sameD]; exact hbsc _ (hb1 _)) (hbus Δ ha1) hq
            have hq3 := hp3.toQuotePost
            refine ⟨G3, (hq1.trans hq2).trans hq3, rfl, hout3 _ rfl, fun W T S F hX hT hW hce => ?_,
              fun W T F hX hT hW hL hle => ?_, hp3.sameLocals.trans (hp2.sameLocalsVec.trans hp1.sameLocalsVec)⟩
            · obtain ⟨hX2, hT2⟩ := hq3.later hX hT
              obtain ⟨hX1, hT1⟩ := hq2.later hX2 hT2
              have ha : CleanVal W S F a :=
                clean_out hW (hre.mono (hq1.later hX1 hT1).1 hT1) ⟨cleanEnvFor_empty W S F e, hce⟩
              exact hcl3 W T S F hX hT hW (clean_out_ev hwev ha1 hX1 hT2 hW ha) _ rfl
            · obtain ⟨hX2, hT2⟩ := hq3.later hX hT
              obtain ⟨hX1, hT1⟩ := hq2.later hX2 hT2
              have ha : LitVal W strGate F a :=
                Replays.lit_outputs (knownAgrees_self_str W.known) hW hL (hre.mono (hq1.later hX1 hT1).1 hT1)
                  ⟨litEnvFor_empty W strGate F e, hle⟩ (Δ' := { Δ with locals := T Δ.context })
                  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact hli3 W T F hX hT hW hL (lit_out_ev hwev ha1 hX1 hT2 hW hL ha) _ rfl

/-- `Checker::whnf` (`check.rs:377-381`): the weak head normal form is a term of the written store,
and either the term itself or a certified reduct. -/
theorem checker_whnf_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧ (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      (∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w) ∧
      (∀ W T F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        LitWorld W strGate F → LitTable W strGate F T Δ.context → LitTerm W strGate F e → LitTerm W strGate F w) ∧
      ck'.en.locals = ck.en.locals := by
  unfold check.Checker.whnf at h
  obtain ⟨⟨r0, ck1⟩, hred, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok val =>
    obtain ⟨G1, hq1, hck1, hlt1, hcl1, hli1, hloc1⟩ := reduce_ok hinv ho he hred
    obtain ⟨⟨r1, ck2⟩, hcert, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok u =>
      obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hr
      obtain ⟨G2, hq2, hck2, hc, hloc2⟩ := certify_ok hq1.inv hq1.outer hcert
      exact ⟨G2, hq1.trans hq2, by rw [hck2, hck1], hq2.lt hq1.outer hlt1, hc, fun W T S F hX hT hW hce =>
        hcl1 W T S F (hq2.later hX hT).1 (hq2.later hX hT).2 hW hce, fun W T F hX hT hW hL hle =>
        hli1 W T F (hq2.later hX hT).1 (hq2.later hX hT).2 hW hL hle, hloc2.trans hloc1⟩


/-- A checker step whose result is clean wherever its input is keeps the scoping of raw terms. -/
theorem QuotePost.scoped {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (hq : QuotePost rows G Δ en en' G')
    {e w : U32} (hcl : ∀ W T S F, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w)
    (hw : w.val < termLen en'.t.scope) {F : Nat → Prop} (hFlt : ∀ i, F i → i < en.locals.val.length)
    (hLS : LocalsScoped en.t.scope en.locals.val F) (hRS : RawScoped en.t.scope e F) :
    RawScoped en'.t.scope w F := by
  obtain ⟨raw, hr⟩ := hq.outer.decodes hw
  exact RawScoped.of_clean hr (hcl _ _ _ F (WorldExtends.refl _) (fun _ _ _ h => h)
    (cleanWorld_of_scoped hq.inv hq.outer (hLS.grow hq.xN hq.locals hFlt))
    (RawScoped.clean (en := en') (hRS.mono hq.xN fun _ h => h)))

end Layered.Check
