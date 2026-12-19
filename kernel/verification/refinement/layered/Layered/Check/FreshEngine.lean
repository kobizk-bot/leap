import Layered.Check.Continuing
import Layered.Check.TermStep

/-!
# Fresh Checkers over an Input

`Checker::with_safety` and `Checker::continuing` build an engine over a term store, an environment and
a synthetic context, with no node or metadata overlays. Such an engine satisfies `OuterOK`
from the store's and the environment's invariants, and its world is the world of every engine over
the same static parts.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `W` is the world of every engine over the terms `t`, the environment `ev`, the context `ctx` and
the known names `kn`. -/
def WorldOf (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (kn : nbe.Known) (W : World) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = ctx → en.known = kn → engineWorld en = W

/-- The static world is the world of every engine over its terms, environment, context and known constants. -/
theorem worldOf_static (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (kn : nbe.Known) :
    WorldOf t ev ctx kn (staticWorld t ev ctx kn) :=
  fun _ ht hev hctx hkn => engineWorld_eq_staticWorld ht hev hctx hkn

/-- An engine over a store, an environment and a context with no overlays satisfies `OuterOK`. -/
theorem fresh_engine_outer {rows : U32 → Option env.Decl} {en : nbe.Engine} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known} {W : World}
    (ht : en.t = t) (hev : en.env = ev) (hctx : en.context = ctx) (hkn : en.known = kn)
    (hn : en.packed.val = []) (hx : en.extra.val = []) (hdm : DeclMetaAgrees en.decl_meta ev)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev ctx rows) (hKO : KnownOK ev ctx kn)
    (hW : WorldOf t ev ctx kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W) :
    OuterOK rows en ∧ engineWorld en = W := by
  have hWe : engineWorld en = W := hW en ht hev hctx hkn
  subst ht hev hkn hctx
  exact ⟨⟨hok, hlw, hinst, ⟨fun k x hp => by simp [hn] at hp, fun k x he => by simp [hx] at he⟩,
    hdm, hE, hKO, by rw [hWe]; exact hNat⟩, hWe⟩
/-- `Checker::with_safety` (`check.rs:160-177`) over an input: the checker's engine satisfies `Inv` in a
root frame and `OuterOK`, its world is the input's, and its store keeps `StoreInv`. -/
theorem checker_with_safety_ok {cfg : limits.Config} {rows : U32 → Option env.Decl} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker} {kn : nbe.Known}
    {ctx : synthetic.Context} {W : World} {G : Ghost}
    (h : check.Checker.with_safety cfg t ev ctx s params unsafe_ = Result.ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev ctx rows) (hK : nbe.Known.new ev ctx = Result.ok kn) (hKO : KnownOK ev ctx kn)
    (hW : WorldOf t ev ctx kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W)
    (hstore : StoreInv W G s ev) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧ engineWorld ck.en = W ∧
      StoreInv W G' ck.en.s ev ∧ ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧
      ck.en.known = kn ∧ ck.en.locals.val = [] ∧ Δ.params = params.val ∧
      Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false ∧ ck.gadgets = none := by
  have run := h
  unfold check.Checker.with_safety at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨en, new, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨ht, hev, hctx, hk, hp, hx, hl, _⟩ := engine_new_fields new
  have hkn := Result.ok_injective (hk.symm.trans hK)
  have agrees := engine_new_declMetaAgrees hE.table hE.quotKind new
  obtain ⟨outer, world⟩ := fresh_engine_outer ht hev hctx hkn hp hx (hev ▸ agrees) hok hlw hinst hE hKO hW hNat
  have worldMatches : WorldMatches W en := world ▸ outer.world
  obtain ⟨G', Δ, inv, store, _, _, hparams, hsafety, hpartial, _, gadgets⟩ :=
    checker_with_safety_inv hstore h worldMatches
  exact ⟨G', Δ, world ▸ inv, outer, world, store, ht, hev, hctx, hkn, hl, hparams, hsafety, hpartial, gadgets⟩

/-- `Checker::continuing` (`check.rs`) over an input: the checker's engine with the saved locals
satisfies `Inv` and `OuterOK`, its world is the input's, and its store keeps `StoreInv`. -/
theorem checker_continuing_ok {cfg : limits.Config} {rows : U32 → Option env.Decl} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker} {kn : nbe.Known}
    {ctx : synthetic.Context} {W : World} {G : Ghost} {locals : alloc.vec.Vec (U32 × Option U32)}
    {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing cfg t ev ctx s params unsafe_ locals lbs = Result.ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev ctx rows) (hK : nbe.Known.new ev ctx = Result.ok kn) (hKO : KnownOK ev ctx kn)
    (hW : WorldOf t ev ctx kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W)
    (hstore : StoreInv W G s ev)
    (hopen : ∀ (lid : Nat) (l : LocalCode), G.locals s.context.val lid = some l →
      ∃ tyExpr, locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence W G.locals (.dependent s.context.val) (.eval CEnv.empty tyExpr l.ty)) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧ engineWorld ck.en = W ∧
      StoreInv W G' ck.en.s ev ∧ G'.locals = G.locals ∧ ck.en.s.context = s.context ∧
      Δ.context = s.context.val ∧ Δ.locals = G.locals s.context.val ∧ ck.en.locals = locals ∧
      ck.en.local_binders = lbs ∧ ck.en.t = t ∧ ck.en.env = ev ∧ ck.gadgets = none ∧
      Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false := by
  have h0 := h
  unfold check.Checker.continuing at h0
  obtain ⟨e, hnew, h0⟩ := bind_eq_ok h0
  obtain ⟨e1, hil, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨ht, hev, hctx, hknew, hn, hm, -⟩ := engine_new_fields hnew
  have hkn : e.known = kn := Result.ok_injective (hknew.symm.trans hK)
  have hdm : DeclMetaAgrees e.decl_meta ev := by
    rw [← hev]
    exact engine_new_declMetaAgrees hE.table hE.quotKind hnew
  obtain ⟨ho, hWe⟩ := fresh_engine_outer (rows := rows) (ev := ev)
    (en := { { e with locals := locals } with local_binders := lbs }) ht hev hctx hkn hn hm hdm hok hlw hinst hE
    hKO hW hNat
  have hwm : WorldMatches W _ := hWe ▸ ho.world
  obtain ⟨G', Δ, hinv, hst, hGl, hctxs, hΔc, hΔl, hloc, hlb, hte, heve, -, -, hpar, huns, hpart⟩ :=
    checker_continuing_inv hstore hopen h hwm
  exact ⟨G', Δ, hWe ▸ hinv, ho, hWe, hst, hGl, hctxs, hΔc, hΔl, hloc, hlb, hte, heve, rfl, hpar, huns, hpart⟩

theorem view_name_grow {vw1 vw2 : nbe.View}
    (hx : ArenaExtends vw1.env.names vw2.env.names) {n : U32} {s : Str}
    (h : nbe.View.name vw1 n = Result.ok s) : nbe.View.name vw2 n = Result.ok s := by
  unfold nbe.View.name env.Environment.impl.names at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  have hg : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord vw2.env.names (UScalar.cast .Usize n) = Result.ok a1 :=
    index_cell_iff.mpr (hx _ _ (index_cell_iff.mp ha1))
  rw [hg]
  simpa using h

theorem nat_op_choose_eq {M F : nbe.Engine} {n : U32}
    (hgrow : ∀ s, nbe.View.name (engineView M) n = Result.ok s → nbe.View.name (engineView F) n = Result.ok s)
    {op : native.Op} (h : (engineWorld M).natOp n = some op) : (engineWorld F).natOp n = some op := by
  classical
  simp only [engineWorld] at h ⊢
  split at h
  · rename_i hM
    cases h
    obtain ⟨s, hs, hop⟩ := hM.choose_spec
    have hF : ∃ op s, nbe.View.name (engineView F) n = Result.ok s ∧ native.Op.of s = Result.ok (some op) :=
      ⟨_, s, hgrow s hs, hop⟩
    split
    · rename_i hF'
      obtain ⟨s', hs', hop'⟩ := hF'.choose_spec
      rw [hgrow s hs] at hs'
      cases Result.ok_injective hs'
      rw [hop] at hop'
      exact congrArg some (Option.some.inj (Result.ok_injective hop')).symm
    · rename_i hnF
      exact absurd hF hnF
  · cases h

/-- The world of an engine over an environment with more rows and an extended names arena extends the
world of an engine over the earlier environment. -/
theorem engineWorld_extends_grow {M F : nbe.Engine} {rows rows' : U32 → Option env.Decl}
    (hxN : TermArenasExtend M.t.scope F.t.scope) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (hE : EnvRows M.env rows) (hE' : EnvRows F.env rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : ArenaExtends M.env.names F.env.names) (hkn : F.known = M.known) (hauth : NativeAuthorizedPersists M F) :
    WorldExtends (engineWorld M) (engineWorld F) := by
  refine {
    node _ _ h := hxN.cells _ _ h
    srcLevel _ _ h := hxL _ _ h
    level _ _ h := engineWorld_level.mpr (LvlEval.mono hxL (engineWorld_level.mp h))
    decl n d h := by
      rw [engineWorld_decl_rows hE] at h
      rw [engineWorld_decl_rows hE']
      obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hsub n d0 h0]
      rfl
    known := hkn
    natOp n op h := nat_op_choose_eq (fun s hs => view_name_grow hnames hs) h
    authorized n h := by
      simp only [engineWorld] at h ⊢
      obtain ⟨⟨op, s, hs, hop⟩, ha⟩ := h
      exact ⟨⟨op, s, view_name_grow hnames hs, hop⟩, hauth n ha⟩
  }

theorem checker_continuing_fields {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing cfg t ev ctx s params unsafe_ locals lbs = Result.ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok ck.en.known := by
  unfold check.Checker.continuing at h
  obtain ⟨e, hnew, h⟩ := bind_eq_ok h
  obtain ⟨e1, hil, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨ht, hev, hctx, hkn, -⟩ := engine_new_fields hnew
  exact ⟨ht, hev, hctx, hkn⟩

/-- `Store::for_context` (`nbe.rs:708-715`) tags the store with the context's generation. -/
theorem for_context_generation {s s' : nbe.Store} {ctx : synthetic.Context}
    (h : nbe.Store.for_context s ctx = Result.ok s') : s'.generation = some ctx.generation := by
  unfold nbe.Store.for_context at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- A local context keeps the store's generation. -/
theorem new_local_context_generation {s s' : nbe.Store} (h : nbe.Store.new_local_context s = Result.ok s') :
    s'.generation = s.generation := by
  unfold nbe.Store.new_local_context at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- A fresh checker's store has the handed store's generation. -/
theorem checker_with_safety_generation {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety cfg t ev ctx s params unsafe_ = Result.ok ck) : ck.en.s.generation = s.generation := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (engine_new_same_generation hnew).trans (new_local_context_generation hs1)

/-- A continuing checker's store has the handed store's generation. -/
theorem checker_continuing_generation {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing cfg t ev ctx s params unsafe_ locals lbs = Result.ok ck) : ck.en.s.generation = s.generation := by
  unfold check.Checker.continuing at h
  obtain ⟨e, hnew, h⟩ := bind_eq_ok h
  obtain ⟨e1, hil, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  have := engine_new_same_generation hnew
  exact this

theorem NatReservedOK.mono_world {W W' : World} (hX : WorldExtends W W') (h : NatReservedOK W) : NatReservedOK W' := by
  obtain ⟨hz, hs⟩ := h
  refine ⟨fun z hz' => ?_, fun s hs' => ?_⟩
  · rw [hX.known] at hz' ⊢
    obtain ⟨hk, d, hd, hsafe⟩ := hz z hz'
    exact ⟨hk, d, hX.decl _ _ hd, hsafe⟩
  · rw [hX.known] at hs' ⊢
    obtain ⟨hk, d, hd, hsafe⟩ := hs s hs'
    exact ⟨hk, d, hX.decl _ _ hd, hsafe⟩

/-- Native authorization over an environment's live engine guards the reserved `Nat` constructors:
whenever some name is authorized, `Nat.zero` and `Nat.succ` resolve to safe rows. -/
def AuthorizedNatReserved : Prop :=
  ∀ (en : nbe.Engine) (rows : U32 → Option env.Decl), EnvOK en.t en.env synthetic.Context.LIVE rows →
    en.context = synthetic.Context.LIVE → nbe.Known.new en.env synthetic.Context.LIVE = Result.ok en.known →
    ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en)

/-- A continuing checker over the earlier checker's terms and a grown environment at the same known
constants has a world extending the earlier checker's. -/
theorem continuing_extends {cfg : limits.Config} {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker}
    {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (ho : OuterOK rows ck.en) (hE' : EnvOK ck.en.t ev' ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : ArenaExtends ck.en.env.names ev'.names) (hkn : nbe.Known.new ev' ctx' = Result.ok ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n → NativeMatch ck.en.t ev' ctx' n)
    (h : check.Checker.continuing cfg ck.en.t ev' ctx' s' params unsafe_ ck.en.locals
      ck.en.local_binders = Result.ok ck2) :
    WorldExtends (engineWorld ck.en) (engineWorld ck2.en) := by
  obtain ⟨ht2, hev2, hctx2, hkn2⟩ := checker_continuing_fields h
  have hkn2' : ck2.en.known = ck.en.known := Result.ok_injective (hkn2.symm.trans hkn)
  exact engineWorld_extends_grow (by rw [ht2]; exact TermArenasExtend.refl _) (by rw [ht2]; exact ArenaExtends.refl _)
    ho.env.table (by rw [hev2]; exact hE'.table) hsub
    (by rw [hev2]; exact hnames) hkn2' (fun n ha => by rw [ht2, hev2, hctx2]; exact hauth n ha)

/-- After a phase of `generate_inner`: the phase's checker is taken apart, the environment gains rows
and names, and a continuing checker with the phase's locals satisfies `Inv` and `OuterOK` in a world
that extends the phase's. -/
theorem phase_continuing {cfg : limits.Config} {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker} {G' : Ghost}
    {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (ho : OuterOK rows ck.en)
    (hE' : EnvOK ck.en.t ev' ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : ArenaExtends ck.en.env.names ev'.names)
    (hkn : nbe.Known.new ev' ctx' = Result.ok ck.en.known) (hKO : KnownOK ev' ctx' ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n → NativeMatch ck.en.t ev' ctx' n)
    (hst : StoreInv (engineWorld ck2.en) G' s' ev')
    (hopen : ∀ (lid : Nat) (l : LocalCode),
      G'.locals s'.context.val lid = some l → ∃ tyExpr, ck.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence (engineWorld ck2.en) G'.locals (.dependent s'.context.val) (.eval CEnv.empty tyExpr l.ty))
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.continuing cfg ck.en.t ev' ctx' s' params unsafe_ ck.en.locals
      ck.en.local_binders = Result.ok ck2) :
    ∃ G'' Δ', Inv (engineWorld ck2.en) G'' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      WorldExtends (engineWorld ck.en) (engineWorld ck2.en) ∧ G''.locals = G'.locals ∧
      ck2.en.locals = ck.en.locals ∧ ck2.en.local_binders = ck.en.local_binders ∧ ck2.en.t = ck.en.t ∧
      ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.gadgets = none ∧
      Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧ Δ'.partial_ = false := by
  obtain ⟨ht2, hev2, hctx2, hkn2⟩ := checker_continuing_fields h
  have hkn2' : ck2.en.known = ck.en.known := Result.ok_injective (hkn2.symm.trans hkn)
  have hW : WorldOf ck.en.t ev' ctx' ck.en.known (engineWorld ck2.en) := fun en ht hev hc hk =>
    engineWorld_congr (ht.trans ht2.symm) (hev.trans hev2.symm) (hc.trans hctx2.symm) (hk.trans hkn2'.symm)
  have hX := continuing_extends ho hE' hsub hnames hkn hauth h
  obtain ⟨G'', Δ', hinv2, ho2, -, -, hGl, -, -, -, hloc, hlb, hte, heve, hgad, hpar, huns, hpart⟩ :=
    checker_continuing_ok (rows := rows') h ho.store ho.levels ho.inst
      hE' hkn hKO hW hNat hst hopen
  exact ⟨G'', Δ', hinv2, ho2, hX, hGl, hloc, hlb, hte, heve, hctx2, hgad, hpar, huns, hpart⟩

/-- The previous checker's opened locals, read in a world extending its own. -/
theorem _root_.Layered.Nbe.Physical.Inv.openLocals_mono {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv W G Δ en) {W' : World}
    (hX : WorldExtends W W') :
    ∀ (lid : Nat) (l : LocalCode), G.locals en.s.context.val lid = some l →
      ∃ tyExpr, en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence W' G.locals (.dependent en.s.context.val) (.eval CEnv.empty tyExpr l.ty) := by
  intro lid l hl
  rw [hinv.frame.context] at hl ⊢
  obtain ⟨tyExpr, h1, h2⟩ := hinv.extra.openLocals lid l hl
  exact ⟨tyExpr, h1, h2.mono_world hX⟩

theorem checker_with_safety_fields {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety cfg t ev ctx s params unsafe_ = Result.ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok ck.en.known ∧
      ck.en.packed.val = [] ∧ ck.en.extra.val = [] ∧ ck.en.locals.val = [] ∧ ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, -, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := engine_new_fields hnew
  exact ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩

/-- `Checker::with_safety` after earlier work on an engine `M`: over terms and an environment that
extend `M`'s, the checker's engine satisfies `Inv` and `OuterOK` in a world extending `M`'s. -/
theorem checker_with_safety_extends {cfg : limits.Config} {rows rows' : U32 → Option env.Decl} {M : nbe.Engine} {G : Ghost}
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {ck : check.Checker}
    (hst : StoreInv (engineWorld M) G s M.env) (hoM : OuterOK rows M)
    (h : check.Checker.with_safety cfg t ev ctx s params unsafe_ = Result.ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev ctx rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hxN : TermArenasExtend M.t.scope t.scope) (hxL : ArenaExtends M.t.u.levels t.u.levels)
    (hnames : ArenaExtends M.env.names ev.names) (hkn : nbe.Known.new ev ctx = Result.ok M.known)
    (hKO : KnownOK ev ctx M.known)
    (hauth : ∀ n, NativeMatch M.t M.env M.context n → NativeMatch t ev ctx n)
    (native : NativeOK (engineWorld ck.en) ⟨s, ev⟩)
    (hNat : ∀ n, (engineWorld ck.en).authorized n → NatReservedOK (engineWorld ck.en)) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows' ck.en ∧
      WorldExtends (engineWorld M) (engineWorld ck.en) ∧ StoreInv (engineWorld ck.en) G' ck.en.s ev ∧
      ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧ ck.en.known = M.known ∧
      ck.en.locals.val = [] ∧ Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧
      Δ.partial_ = false ∧ ck.gadgets = none := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields h
  have hkn' : ck.en.known = M.known := Result.ok_injective (hknew.symm.trans hkn)
  have hW : WorldOf t ev ctx M.known (engineWorld ck.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  have hX : WorldExtends (engineWorld M) (engineWorld ck.en) :=
    engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) hoM.env.table
      (by rw [hev]; exact hE.table) hsub (by rw [hev]; exact hnames)
      hkn' (fun n ha => by rw [ht, hev, hctx]; exact hauth n ha)
  have hst' : StoreInv (engineWorld ck.en) G s ev :=
    (StoreInv.env_grow hst hoM.env hE hsub).mono_world_of_native hX native
  obtain ⟨G', Δ, hinv, ho, -, hst2, ht2, hev2, hctx2, hkn2, hl, hpar, huns, hpart, hgad⟩ :=
    checker_with_safety_ok (rows := rows') h hok hlw hinst hE hkn hKO hW hNat hst'
  exact ⟨G', Δ, hinv, ho, hX, hst2, ht2, hev2, hctx2, hkn2, hl, hpar, huns, hpart, hgad⟩





/-- A fresh checker over a store whose key is the context's known constants keeps its verdict map. -/
theorem checker_with_safety_store {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety cfg t ev ctx s params unsafe_ = Result.ok ck) (hk : nbe.Known.new ev ctx = Result.ok s.verdict_known) :
    ck.en.s.native = s.native ∧ ck.en.s.verdict_known = s.verdict_known := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨-, -, -, hkn, -, -, -, -, hvk, hkeep, -⟩ := engine_new_fields hnew
  have hkk : en.known = s.verdict_known := Result.ok_injective (hkn.symm.trans hk)
  have h1 : store1.verdict_known = s.verdict_known ∧ store1.native = s.native := by
    unfold nbe.Store.new_local_context at hs1
    simp only [lift, bind_ok] at hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    exact ⟨rfl, rfl⟩
  exact ⟨(hkeep (h1.1.trans hkk.symm)).trans h1.2, hvk.trans hkk⟩

end Layered.Check
