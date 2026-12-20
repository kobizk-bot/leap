import Layered.Check.Transaction
import Layered.Check.CheckSoundness
import Layered.Check.QueryLoop
import Layered.Stateful.Reframe

/-!
# Queries (`parse/query.rs`)

`Input::whnf_under`, `Input::infer_under` and `Input::is_def_eq_under` flush, open the first `n` binders
of their operands as locals of a fresh checker and run reduction, inference or conversion on the
bodies. Without binders to open, `open` gives back the operands themselves and leaves the checker as
it is.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check


/-- `Terms::subst_many` with no values returns its term and keeps the terms. -/
theorem subst_many_nil_eq {t t' : term.Terms} {e r : U32} {values : Slice U32} (hvs : values.val = [])
    (h : term.Terms.subst_many t e values = Result.ok (r, t')) : r = e ∧ t' = t := by
  refine ⟨?_, subst_many_nil hvs h⟩
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · rename_i hone
    have hlen : values.val.length = 1 := by simpa [Slice.len] using congrArg UScalar.val hone
    rw [hvs] at hlen
    cases hlen
  · obtain ⟨v, hvv, h⟩ := bind_eq_ok h
    have hvval : v.val = values.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 values (fun _ _ => rfl)
      rw [hvv, WP.spec_ok] at hsp
      rw [hsp]
      rfl
    obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.many at hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hs
    · cases Result.ok_injective hs
      simp only [core.option.Option.expect] at hi
      exact (Result.ok_injective hi).symm
    · rename_i hne
      simp [hvval, hvs] at hne

/-- Opening no binders stops at once with the term itself. -/
theorem open_loop0_loop0_stop (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out → ¬ i.val < n.val →
        out = Sum.inr (c, locals, e) := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h hge
  have hlt : ¬ i < n := hge
  simp only [hlt, ↓reduceIte] at h
  exact (Result.ok_injective h).symm

theorem open_loop0_zero (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out → n.val = 0 → locals.val = [] →
        ∃ bodies' : alloc.vec.Vec U32, out = (.Ok (locals, bodies'), c) ∧
          bodies'.val = bodies.val ++ iter.iter.slice.val.drop iter.iter.i := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h hn hl
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases Layered.Nbe.Physical.enumerate_next_cases hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, -⟩
  · refine ⟨bodies, (Result.ok_injective h).symm, ?_⟩
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases open_loop0_loop0_stop _ _ _ _ _ _ _ hs (by rw [hn]; exact Nat.not_lt_zero _)
    obtain ⟨⟨i0, t1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨hi0, ht1⟩ := subst_many_nil_eq (h := hsub) (by simpa [alloc.vec.Vec.deref] using hl)
    subst hi0
    subst ht1
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨bodies', hout, hval⟩ := ih iter1 c locals b1 out h hn hl
    refine ⟨bodies', hout, ?_⟩
    rw [hval, Leap.Refinement.Models.vec_push_val hb1, hsl, hi, List.append_assoc]
    congr 1
    exact (List.drop_eq_getElem_cons hlt).symm

/-- `open` with no binders to open (`parse/query.rs:105-135`) gives back the operands as bodies, with
no locals, and leaves the checker as it is. -/
theorem open_zero {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hn : n.val = 0) (h : parse.query.open ck es n = Result.ok (r, ck')) :
    ∃ bodies : alloc.vec.Vec U32, r = .Ok (alloc.vec.Vec.new U32, bodies) ∧ bodies.val = es.val ∧ ck' = ck := by
  unfold parse.query.open at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  obtain ⟨bodies', hout, hval⟩ := open_loop0_zero _ _ _ _ _ _ h hn rfl
  obtain ⟨hr, rfl⟩ := Prod.mk.inj hout
  exact ⟨bodies', hr, by simpa [alloc.vec.Vec.new] using hval, rfl⟩


theorem vec_index_usize_val {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

private theorem clone_u32_val {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

open Layered.Nbe Layered.Nbe.Physical in
private theorem inv_on_demand {W : Layered.Nbe.World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv W G Δ en) :
    Inv W G Δ { en with native := .OnDemand } := by
  have hw : WorldMatches W { en with native := .OnDemand } :=
    { hinv.world with
      knownReserved := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields (en1 := { en with native := .OnDemand }) (en2 := en) rfl rfl hk
        exact hinv.world.knownReserved k what n e1 hc he1
      knownDecl := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields (en1 := { en with native := .OnDemand }) (en2 := en) rfl rfl hk
        exact hinv.world.knownDecl k what n e1 hc he1 }
  reframe hinv using [] with [hw]

/-- Visibility changes unfolding, but the live spelling lookups used in native receipts agree. -/
theorem liveContext_world (t : term.Terms) (ev : env.Environment) (kn : nbe.Known)
    (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) :
    staticWorld t ev (liveContext mask) kn = staticWorld t ev synthetic.Context.LIVE kn := by
  have move {ctx ctx' : synthetic.Context}
      (same : ∀ text, synthetic.resolve ev ctx text = synthetic.resolve ev ctx' text) (n : U32)
      (h : NativeMatch t ev ctx n) : NativeMatch t ev ctx' n :=
    .grow (TermArenasExtend.refl _) (.refl _) (.refl _) (.refl _)
      (fun text _ _ hread => (same text).symm.trans hread)
      (fun _ d hd => ⟨d, hd, RowKept.refl d⟩) h
  have eq : NativeMatch t ev (liveContext mask) = NativeMatch t ev synthetic.Context.LIVE := by
    funext n
    exact propext ⟨move (ctx := liveContext mask) (ctx' := synthetic.Context.LIVE) (fun _ => rfl) n,
      move (ctx := synthetic.Context.LIVE) (ctx' := liveContext mask) (fun _ => rfl) n⟩
  unfold staticWorld
  rw [eq]

open Layered.Nbe Layered.Nbe.Physical Leap.Refinement.Levels in
/-- The checker of a query pass starts with the invariants of a fresh checker over the pass's terms, under every store invariant of the store passed to it. -/
theorem query_checker_ok {rows : U32 → Option env.Decl} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {t : term.Terms} {s : nbe.Store} {ck : check.Checker} {kn : nbe.Known} {G : Ghost}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (hq : QueryChecker mask ev params t s ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn)
    (hNat : ∀ m, (staticWorld t ev synthetic.Context.LIVE kn).authorized m →
      NatReservedOK (staticWorld t ev synthetic.Context.LIVE kn))
    (hstore : StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧
      engineWorld ck.en = staticWorld t ev synthetic.Context.LIVE kn ∧
      StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G' ck.en.s ev ∧ ck.en.t = t ∧ ck.en.env = ev ∧
      ck.en.context = liveContext mask ∧ ck.en.known = kn ∧ ck.en.locals.val = [] ∧
      Δ.params = params.val ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
      ck.gadgets = none := by
  have hE : EnvOK t ev (liveContext mask) rows :=
    { hE with reservedNamed := hE.reservedNamed }
  have hK : nbe.Known.new ev (liveContext mask) = Result.ok kn := hK
  obtain ⟨_, v, ck0, hv, hck0, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck0
  obtain ⟨store1, hs1, hck0⟩ := bind_eq_ok hck0
  obtain ⟨en, hnew, hck0⟩ := bind_eq_ok hck0
  cases Result.ok_injective hck0
  obtain ⟨het, heenv, hectx, hekn, hpk, hex, hloc, -, -, -, -, -⟩ := engine_new_fields hnew
  have hkn : en.known = kn := (Result.ok_injective (hekn.symm.trans hK))
  have hvv : v.val = params.val := clone_u32_val hv
  obtain ⟨hsinv1, hctx1, -⟩ := store_new_local_context_inv hstore hs1
  have hfresh1 : ∀ lid, G.locals store1.context.val lid = none := fun lid =>
    hstore.localsContextBound _ lid (by omega)
  have hW : engineWorld en = staticWorld t ev synthetic.Context.LIVE kn :=
    (engineWorld_eq_staticWorld het heenv hectx hkn).trans (liveContext_world _ _ _ _)
  have hWo : engineWorld { en with native := .OnDemand } = staticWorld t ev synthetic.Context.LIVE kn :=
    (engineWorld_eq_staticWorld het heenv hectx hkn).trans (liveContext_world _ _ _ _)
  have hnb : ∀ e' : nbe.Engine, e'.packed = en.packed → e'.extra = en.extra → e'.t = en.t → NodeOverlayOK e' :=
    fun e' hp hx _ => ⟨fun k x h => (by rw [hp, hpk] at h; cases h), fun k x h => (by rw [hx, hex] at h; cases h)⟩
  have hKO : KnownOK ev (liveContext mask) kn :=
    knownOK_of_context (fun h => by simp [liveContext, synthetic.Context.LIVE] at h) hK
  have hw : WorldMatches (engineWorld en) en :=
    engineWorld_matches (rows := rows) (by rw [het]; exact hok) (by rw [het]; exact hlw)
      (hnb en rfl rfl rfl) (engine_new_declMetaAgrees hE.table hE.quotKind hnew)
      (by rw [het, heenv, hectx]; exact hE) (by rw [heenv, hectx, hkn]; exact hKO)
      (fun n hn => by rw [hW] at hn ⊢; exact hNat n hn)
  rw [hW] at hw
  obtain ⟨G', hinv, hsinv', -, -, -⟩ := engine_new_of_store_inv hsinv1 hfresh1 hnew hw
  refine ⟨G', _, by rw [hWo]; exact inv_on_demand hinv, ⟨by rw [het]; exact hok, by rw [het]; exact hlw,
    by rw [het]; exact hinst, hnb _ rfl rfl rfl, (engine_new_declMetaAgrees hE.table hE.quotKind hnew : DeclMetaAgrees en.decl_meta en.env),
    by rw [het, heenv, hectx]; exact hE,
    by rw [heenv, hectx, hkn]; exact hKO, fun n hn => by rw [hWo] at hn ⊢; exact hNat n hn⟩,
    hWo, hsinv', het, heenv, hectx, hkn, hloc, hvv, rfl, rfl, rfl⟩


/-! ### Opening binders -/

/-- The binders `open` peels off a query operand (`parse/query.rs:105-135`): on the first operand
(`q = 0`) every λ or let opens a checker local over its type, and its value for a let, with the earlier
locals substituted for the bound variables; on the others it only steps under the binder. -/
inductive OpenSteps (q : Usize) :
    check.Checker → alloc.vec.Vec U32 → U32 → Nat → check.Checker → alloc.vec.Vec U32 → U32 → Prop
  | done {c ls e} : OpenSteps q c ls e 0 c ls e
  | lamFirst {c ls e ty b ty1 t1 x c1 ls1 k c' ls' body} :
      q = 0#usize →
      (TermStoreWF c.en.t.scope → termCell c.en.t.scope e.val = some (.Lam ty b)) →
      term.Terms.subst_many c.en.t ty (alloc.vec.Vec.deref ls) = Result.ok (ty1, t1) →
      check.Checker.local { c with en := { c.en with t := t1 } } ty1 none none = Result.ok (x, c1) →
      alloc.vec.Vec.push ls x = Result.ok ls1 →
      OpenSteps q c1 ls1 b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | letFirst {c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body} :
      q = 0#usize →
      (TermStoreWF c.en.t.scope → termCell c.en.t.scope e.val = some (.Let ty v b)) →
      term.Terms.subst_many c.en.t ty (alloc.vec.Vec.deref ls) = Result.ok (ty1, t1) →
      term.Terms.subst_many t1 v (alloc.vec.Vec.deref ls) = Result.ok (v1, t2) →
      check.Checker.local { c with en := { c.en with t := t2 } } ty1 (some v1) none = Result.ok (x, c1) →
      alloc.vec.Vec.push ls x = Result.ok ls1 →
      OpenSteps q c1 ls1 b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | lamLater {c ls e ty b k c' ls' body} :
      q ≠ 0#usize →
      (TermStoreWF c.en.t.scope → termCell c.en.t.scope e.val = some (.Lam ty b)) →
      OpenSteps q c ls b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | letLater {c ls e ty v b k c' ls' body} :
      q ≠ 0#usize →
      (TermStoreWF c.en.t.scope → termCell c.en.t.scope e.val = some (.Let ty v b)) →
      OpenSteps q c ls b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body

/-- The binder loop of `open` (`parse/query.rs:111-135`) peels the binders from position `i` to `n`. -/
theorem open_loop0_loop0_ok (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out → i.val ≤ n.val →
        ∀ c' ls' body, out = Sum.inr (c', ls', body) → OpenSteps q c locals e (n.val - i.val) c' ls' body := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h hle c' ls' body hout
  subst hout
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i.val < n.val := by scalar_tac
    obtain ⟨sc, hs, h⟩ := bind_eq_ok h
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs
    cases Result.ok_injective hs
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val i 1#usize (by scalar_tac)
    have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by omega
    have step : ∀ (ck : check.Checker) (ls1 : alloc.vec.Vec U32) (b : U32),
        (do
          let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
          loop ck ls1 b i1) = Result.ok (Sum.inr (c', ls', body)) →
        OpenSteps q ck ls1 b (n.val - (i.val + 1)) c' ls' body := by
      intro ck ls1 b hl
      obtain ⟨i1, hi, hl⟩ := bind_eq_ok hl
      simp only [lift] at hi
      cases Result.ok_injective hi
      have hst := ih _ _ _ _ _ hl (by rw [hi1]; omega) _ _ _ rfl
      rwa [hi1] at hst
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rcases s1 with ⟨ck, ls1, b'⟩ | p
    swap
    · simp at h
    dsimp only at h
    have hst := step _ _ _ h
    rw [hk]
    cases nv with
    | Lam ty b =>
      have hspec : TermStoreWF c.en.t.scope → termCell c.en.t.scope e.val = some (.Lam ty b) :=
        fun hwf => Layered.Terms.view_node_spec hwf.packed hwf.extra hnv
      dsimp only at hs1
      obtain ⟨⟨c1, v1⟩, hin, hs1⟩ := bind_eq_ok hs1
      obtain ⟨rfl, rfl, rfl⟩ : c1 = ck ∧ v1 = ls1 ∧ b = b' := by simpa using hs1
      by_cases hq : q = 0#usize
      · simp only [hq, ↓reduceIte] at hin
        obtain ⟨⟨ty1, t1⟩, hsub, hin⟩ := bind_eq_ok hin
        obtain ⟨⟨x, c2⟩, hloc, hin⟩ := bind_eq_ok hin
        obtain ⟨ls2, hpush, hin⟩ := bind_eq_ok hin
        obtain ⟨rfl, rfl⟩ : c2 = c1 ∧ ls2 = v1 := by simpa using hin
        exact .lamFirst hq hspec hsub hloc hpush hst
      · simp only [hq, ↓reduceIte] at hin
        obtain ⟨rfl, rfl⟩ : c = c1 ∧ locals = v1 := by simpa using hin
        exact .lamLater hq hspec hst
    | Let ty v b =>
      have hspec : TermStoreWF c.en.t.scope → termCell c.en.t.scope e.val = some (.Let ty v b) :=
        fun hwf => Layered.Terms.view_node_spec hwf.packed hwf.extra hnv
      dsimp only at hs1
      obtain ⟨⟨c1, v1⟩, hin, hs1⟩ := bind_eq_ok hs1
      obtain ⟨rfl, rfl, rfl⟩ : c1 = ck ∧ v1 = ls1 ∧ b = b' := by simpa using hs1
      by_cases hq : q = 0#usize
      · simp only [hq, ↓reduceIte] at hin
        obtain ⟨⟨ty1, t1⟩, hsub, hin⟩ := bind_eq_ok hin
        obtain ⟨⟨vv, t2⟩, hsub2, hin⟩ := bind_eq_ok hin
        obtain ⟨⟨x, c2⟩, hloc, hin⟩ := bind_eq_ok hin
        obtain ⟨ls2, hpush, hin⟩ := bind_eq_ok hin
        obtain ⟨rfl, rfl⟩ : c2 = c1 ∧ ls2 = v1 := by simpa using hin
        exact .letFirst hq hspec hsub hsub2 hloc hpush hst
      · simp only [hq, ↓reduceIte] at hin
        obtain ⟨rfl, rfl⟩ : c = c1 ∧ locals = v1 := by simpa using hin
        exact .letLater hq hspec hst
    | _ =>
      exfalso
      dsimp only at hs1
      iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
      have := Result.ok_injective hs1
      simp at this
  · rename_i hge
    cases Result.ok_injective h
    have : n.val - i.val = 0 := by scalar_tac
    rw [this]
    exact .done


/-- `open` over the operands from the `q`-th on (`parse/query.rs:105-135`): each operand's binders are
peeled, its body has the opened locals substituted for its bound variables and is collected. -/
inductive OpenRun (n : Usize) :
    check.Checker → alloc.vec.Vec U32 → alloc.vec.Vec U32 → List U32 → Usize →
      check.Checker → alloc.vec.Vec U32 → alloc.vec.Vec U32 → Prop
  | nil {c ls bs q} : OpenRun n c ls bs List.nil q c ls bs
  | cons {c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs'} :
      OpenSteps q c ls e n.val c1 ls1 body →
      term.Terms.subst_many c1.en.t body (alloc.vec.Vec.deref ls1) = Result.ok (r, t1) →
      alloc.vec.Vec.push bs r = Result.ok bs1 →
      q'.val = q.val + 1 →
      OpenRun n { c1 with en := { c1.en with t := t1 } } ls1 bs1 es q' c' ls' bs' →
      OpenRun n c ls bs (e :: es) q c' ls' bs'

theorem open_loop0_ok (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out →
        ∀ ls' bs' c', out = (.Ok (ls', bs'), c') →
          OpenRun n c locals bodies (iter.iter.slice.val.drop iter.iter.i) iter.count c' ls' bs' := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h ls' bs' c' hout
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  rcases Layered.Nbe.Physical.enumerate_next_cases hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, hc⟩
  · obtain ⟨h1a, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    cases h1a
    rw [List.drop_eq_nil_of_le hge]
    exact .nil
  · obtain ⟨sm, hs, h2⟩ := bind_eq_ok h1
    cases sm with
    | inl p =>
      obtain ⟨e1, c1⟩ := p
      cases (Prod.mk.inj (Result.ok_injective h2)).1
    | inr p =>
      obtain ⟨c1, ls1, body⟩ := p
      have hsteps := open_loop0_loop0_ok n _ _ _ _ _ _ hs (Nat.zero_le _) _ _ _ rfl
      obtain ⟨⟨r, t1⟩, hsub, h3⟩ := bind_eq_ok h2
      obtain ⟨bs1, hpush, h4⟩ := bind_eq_ok h3
      have hrun := ih _ _ _ _ _ h4 _ _ _ rfl
      rw [List.drop_eq_getElem_cons hlt]
      rw [hsl, hi] at hrun
      exact .cons (by simpa using hsteps) hsub hpush hc hrun

/-- `open` (`parse/query.rs:105-135`) peels each operand in turn, opening locals on the first. -/
theorem open_ok {ck ck' : check.Checker} {es : Slice U32} {n : Usize} {ls bs : alloc.vec.Vec U32}
    (h : parse.query.open ck es n = Result.ok (.Ok (ls, bs), ck')) :
    OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) es.val 0#usize ck' ls bs := by
  unfold parse.query.open at h
  obtain ⟨it, hit, h1⟩ := bind_eq_ok h
  obtain ⟨en, hen, h2⟩ := bind_eq_ok h1
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  simpa using open_loop0_ok n _ _ _ _ _ h2 _ _ _ rfl


theorem rtd_lam_of_cell {nodes : Nat → Option expr_ast.Node} {e t b : U32} {te : RawTerm}
    (hc : nodes e.val = some (.Lam t b)) (h : RawTermDenotes nodes e te) :
    ∃ rt rb, te = .lam rt rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes b rb := by
  cases h <;> simp_all

theorem rtd_let_of_cell {nodes : Nat → Option expr_ast.Node} {e t v b : U32} {te : RawTerm}
    (hc : nodes e.val = some (.Let t v b)) (h : RawTermDenotes nodes e te) :
    ∃ rt rv rb, te = .letE rt rv rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes v rv ∧
      RawTermDenotes nodes b rb := by
  cases h <;> simp_all

private theorem forall2_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : List.Forall₂ R l1 l2) (hab : R a b) : List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

open Layered.Nbe Layered.Nbe.Physical in
/-- `open`'s binder steps keep the checker invariants, leave the gadgets alone and give the body and the
opened locals raw readings in the final term store. -/
theorem openSteps_post {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {q : Usize}
    {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → RawTermDenotes (termCell c.en.t.scope) e te →
      List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      QuotePost rows G Δ c.en c'.en G ∧ c'.gadgets = c.gadgets ∧
        (ls'.val ≠ [] → c'.en.locals.val ≠ []) ∧
        ∃ tb fs', RawTermDenotes (termCell c'.en.t.scope) body tb ∧
          List.Forall₂ (RawTermDenotes (termCell c'.en.t.scope)) ls'.val fs' := by
  induction hs with
  | done =>
    intro te fs hinv ho hte hls hloc
    exact ⟨QuotePost.refl hinv ho, rfl, hloc, te, fs, hte, hls⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body hq hcell hsub hloc' hpush _ ih =>
    intro te fs hinv ho hte hls hlne
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have hlne' : (alloc.vec.Vec.deref ls).val ≠ [] → c.en.locals.val ≠ [] := by rw [hdv]; exact hlne
    have hls' : List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) (alloc.vec.Vec.deref ls).val fs := by
      rw [hdv]; exact hls
    obtain ⟨rt, rb, rfl, hty, hb⟩ := rtd_lam_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hq1, -⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hinv ho hlne' hty hls' hsub
    obtain ⟨xv, -, hlv, hxc, hgad, hq2⟩ :=
      checker_local_post (ck := { c with en := { c.en with t := t1 } }) hq1.inv hq1.outer hloc'
    have hx12 := hq1.xN.trans hq2.xN
    have hls1 := Leap.Refinement.Models.vec_push_val hpush
    obtain ⟨hpost, hg, hl', tb, fs', hb', hfs'⟩ := ih (te := rb) (fs := fs ++ [.free xv]) hq2.inv hq2.outer
      (hb.mono hx12.cells)
      (by rw [hls1]; exact forall2_snoc (hls.imp fun _ _ h => h.mono hx12.cells) (.free hxc))
      (fun _ => by rw [hlv]; simp)
    exact ⟨hq1.trans (hq2.trans hpost), by rw [hg, hgad], hl', tb, fs', hb', hfs'⟩
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body hq hcell hsub hsub2 hloc' hpush _ ih =>
    intro te fs hinv ho hte hls hlne
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have hlne' : (alloc.vec.Vec.deref ls).val ≠ [] → c.en.locals.val ≠ [] := by rw [hdv]; exact hlne
    have hls' : List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) (alloc.vec.Vec.deref ls).val fs := by
      rw [hdv]; exact hls
    obtain ⟨rt, rv, rb, rfl, hty, hv, hb⟩ := rtd_let_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hq1, -⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hinv ho hlne' hty hls' hsub
    obtain ⟨hq1b, -⟩ := subst_many_post (en := { c.en with t := t1 }) (values := alloc.vec.Vec.deref ls)
      hq1.inv hq1.outer hlne' (hv.mono hq1.xN.cells) (hls'.imp fun _ _ h => h.mono hq1.xN.cells) hsub2
    obtain ⟨xv, -, hlv, hxc, hgad, hq2⟩ :=
      checker_local_post (ck := { c with en := { c.en with t := t2 } }) hq1b.inv hq1b.outer hloc'
    have hx12 := (hq1.xN.trans hq1b.xN).trans hq2.xN
    have hls1 := Leap.Refinement.Models.vec_push_val hpush
    obtain ⟨hpost, hg, hl', tb, fs', hb', hfs'⟩ := ih (te := rb) (fs := fs ++ [.free xv]) hq2.inv hq2.outer
      (hb.mono hx12.cells)
      (by rw [hls1]; exact forall2_snoc (hls.imp fun _ _ h => h.mono hx12.cells) (.free hxc))
      (fun _ => by rw [hlv]; simp)
    exact ⟨hq1.trans (hq1b.trans (hq2.trans hpost)), by rw [hg, hgad], hl', tb, fs', hb', hfs'⟩
  | lamLater hq hcell _ ih =>
    intro te fs hinv ho hte hls hlne
    obtain ⟨rt, rb, rfl, -, hb⟩ := rtd_lam_of_cell (hcell ho.store.terms.store) hte
    exact ih hinv ho hb hls hlne
  | letLater hq hcell _ ih =>
    intro te fs hinv ho hte hls hlne
    obtain ⟨rt, rv, rb, rfl, -, -, hb⟩ := rtd_let_of_cell (hcell ho.store.terms.store) hte
    exact ih hinv ho hb hls hlne


open Layered.Nbe Layered.Nbe.Physical in
/-- `open` over the operands keeps the checker invariants and gives every collected body and every
opened local a raw reading in the final term store. -/
theorem openRun_post {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {n q : Usize} {c c' : check.Checker} {ls bs ls' bs' : alloc.vec.Vec U32} {es : List U32}
    (hr : OpenRun n c ls bs es q c' ls' bs') :
    ∀ {tes fs gs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) es tes →
      List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) ls.val fs →
      List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) bs.val gs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      QuotePost rows G Δ c.en c'.en G ∧ c'.gadgets = c.gadgets ∧
        ∃ fs' gs', List.Forall₂ (RawTermDenotes (termCell c'.en.t.scope)) ls'.val fs' ∧
          List.Forall₂ (RawTermDenotes (termCell c'.en.t.scope)) bs'.val gs' := by
  induction hr with
  | nil =>
    intro tes fs gs hinv ho _ hls hbs _
    exact ⟨QuotePost.refl hinv ho, rfl, fs, gs, hls, hbs⟩
  | @cons c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs' hs hsub hpush _ _ ih =>
    intro tes fs gs hinv ho hes hls hbs hlne
    obtain _ | ⟨hte, hes'⟩ := hes
    rename_i te tes'
    obtain ⟨hp1, hg1, hl1, tb, fs1, hb1, hfs1⟩ := openSteps_post hs hinv ho hte hls hlne
    have hdv : (alloc.vec.Vec.deref ls1).val = ls1.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    obtain ⟨hq, hr⟩ := subst_many_post (values := alloc.vec.Vec.deref ls1) hp1.inv hp1.outer
      (by rw [hdv]; exact hl1) hb1 (by rw [hdv]; exact hfs1) hsub
    have hx := hp1.xN.trans hq.xN
    have hbs1 := Leap.Refinement.Models.vec_push_val hpush
    obtain ⟨hpost, hg, fs', gs', hfs', hgs'⟩ := ih (tes := tes') (fs := fs1) (gs := gs ++ [tb.substBlock fs1 0])
      hq.inv hq.outer (hes'.imp fun _ _ h => h.mono hx.cells) (hfs1.imp fun _ _ h => h.mono hq.xN.cells)
      (by rw [hbs1]; exact forall2_snoc (hbs.imp fun _ _ h => h.mono hx.cells) hr) hl1
    exact ⟨hp1.trans (hq.trans hpost), by rw [hg, ← hg1], fs', gs', hfs', hgs'⟩


/-- One binder opened by `open`'s first operand: the local's recorded type, and value for a let, is
the binder's type, and value, with the arguments `args` substituted for its bound variables. -/
def OpenedBinder (nodes : Nat → Option expr_ast.Node) (args : List RawTerm) :
    (U32 ⊕ (U32 × U32)) → (U32 × Option U32) → Prop
  | .inl t, z => z.2 = none ∧ ∃ rt, RawTermDenotes nodes t rt ∧ RawTermDenotes nodes z.1 (rt.substBlock args 0)
  | .inr (t, v), z => ∃ rt rv v1, z.2 = some v1 ∧ RawTermDenotes nodes t rt ∧
      RawTermDenotes nodes z.1 (rt.substBlock args 0) ∧ RawTermDenotes nodes v rv ∧
      RawTermDenotes nodes v1 (rv.substBlock args 0)

/-- The binders opened by `open`'s first operand, outermost first: each opens the local slot `p` with
free identity `p`, substituting the free variables opened so far. -/
def OpenedBinders (nodes : Nat → Option expr_ast.Node) :
    List RawTerm → Nat → List (U32 ⊕ (U32 × U32)) → List U32 → List (U32 × Option U32) → Prop
  | _, _, [], [], [] => True
  | args, p, b :: bs, i :: ids, z :: zs =>
    i.val = p ∧ OpenedBinder nodes args b z ∧ OpenedBinders nodes (args ++ [.free i]) (p + 1) bs ids zs
  | _, _, _, _, _ => False

theorem OpenedBinders.mono {a a' : scope_backend.Storage} (hx : TermArenasExtend a a') :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders (termCell a) args p bs ids zs → OpenedBinders (termCell a') args p bs ids zs := by
  have hc : ∀ i x, termCell a i = some x → termCell a' i = some x := fun i x h => hx.cells i x h
  intro args p bs
  induction bs generalizing args p with
  | nil =>
    intro ids zs h
    cases ids <;> cases zs <;> simp_all [OpenedBinders]
  | cons b bs ih =>
    intro ids zs h
    cases ids with
    | nil => cases zs <;> simp [OpenedBinders] at h
    | cons i ids =>
      cases zs with
      | nil => simp [OpenedBinders] at h
      | cons z zs =>
        obtain ⟨hi, hb, hrest⟩ := h
        refine ⟨hi, ?_, ih hrest⟩
        cases b with
        | inl t =>
          obtain ⟨hz, rt, h1, h2⟩ := hb
          exact ⟨hz, rt, h1.mono hc, h2.mono hc⟩
        | inr tv =>
          obtain ⟨rt, rv, v1, hz, h1, h2, h3, h4⟩ := hb
          exact ⟨rt, rv, v1, hz, h1.mono hc, h2.mono hc, h3.mono hc, h4.mono hc⟩

theorem peelWrittenBinders_mono {a a' : scope_backend.Storage} (hx : TermArenasExtend a a') :
    ∀ (k : Nat) (e : U32) {r}, peelWrittenBinders (termCell a) k e = some r →
      peelWrittenBinders (termCell a') k e = some r := by
  intro k
  induction k with
  | zero => intro e r h; simpa [peelWrittenBinders] using h
  | succ k ih =>
    intro e r h
    simp only [peelWrittenBinders] at h ⊢
    cases hn : termCell a e.val with
    | none => simp [hn] at h
    | some nd =>
      rw [hx.cells _ _ hn]
      rw [hn] at h
      cases nd <;> simp only at h ⊢
      all_goals first
        | (obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.mp h; rw [ih _ hx']; rfl)
        | exact h

theorem peelWrittenBinders_lam {nodes : Nat → Option expr_ast.Node} {e t b body : U32} {k : Nat}
    {bs : List (U32 ⊕ (U32 × U32))} (hc : nodes e.val = some (.Lam t b))
    (h : peelWrittenBinders nodes k b = some (bs, body)) :
    peelWrittenBinders nodes (k + 1) e = some (.inl t :: bs, body) := by
  simp [peelWrittenBinders, hc, h]

theorem peelWrittenBinders_let {nodes : Nat → Option expr_ast.Node} {e t v b body : U32} {k : Nat}
    {bs : List (U32 ⊕ (U32 × U32))} (hc : nodes e.val = some (.Let t v b))
    (h : peelWrittenBinders nodes k b = some (bs, body)) :
    peelWrittenBinders nodes (k + 1) e = some (.inr (t, v) :: bs, body) := by
  simp [peelWrittenBinders, hc, h]

/-- On a later operand `open` only steps under the binders. -/
theorem openSteps_later {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32}
    {k : Nat} (hs : OpenSteps q c ls e k c' ls' body) (hq : q ≠ 0#usize)
    (hwf : TermStoreWF c.en.t.scope) :
    c' = c ∧ ls' = ls ∧ ∃ bs, peelWrittenBinders (termCell c.en.t.scope) k e = some (bs, body) := by
  induction hs with
  | done => exact ⟨rfl, rfl, [], by simp [peelWrittenBinders]⟩
  | lamFirst h0 => exact absurd h0 hq
  | letFirst h0 => exact absurd h0 hq
  | lamLater _ hc _ ih =>
    obtain ⟨rfl, rfl, bs, hb⟩ := ih hwf
    exact ⟨rfl, rfl, _, peelWrittenBinders_lam (hc hwf) hb⟩
  | letLater _ hc _ ih =>
    obtain ⟨rfl, rfl, bs, hb⟩ := ih hwf
    exact ⟨rfl, rfl, _, peelWrittenBinders_let (hc hwf) hb⟩


open Layered.Nbe Layered.Nbe.Physical in
/-- On the first operand `open` peels the written binders and opens one local per binder, in order,
over the binder's type, and value, with the locals opened so far substituted. -/
theorem openSteps_first {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → RawTermDenotes (termCell c.en.t.scope) e te →
      List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) → q = 0#usize →
      ∃ bs xs ids zs, peelWrittenBinders (termCell c'.en.t.scope) k e = some (bs, body) ∧
        ls'.val = ls.val ++ xs ∧ c'.en.locals.val = c.en.locals.val ++ zs ∧
        List.Forall₂ (fun (x i : U32) => termCell c'.en.t.scope x.val = some (.Free i)) xs ids ∧
        OpenedBinders (termCell c'.en.t.scope) fs c.en.locals.val.length bs ids zs := by
  induction hs with
  | done =>
    intro te fs _ _ _ _ _ _
    exact ⟨[], [], [], [], by simp [peelWrittenBinders], by simp, by simp, .nil, trivial⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body hq hcell hsub hloc' hpush hrest ih =>
    intro te fs hinv ho hte hls hlne _
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have hlne' : (alloc.vec.Vec.deref ls).val ≠ [] → c.en.locals.val ≠ [] := by rw [hdv]; exact hlne
    have hls' : List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) (alloc.vec.Vec.deref ls).val fs := by
      rw [hdv]; exact hls
    obtain ⟨rt, rb, rfl, hty, hb⟩ := rtd_lam_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hq1, hty1⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hinv ho hlne' hty hls' hsub
    obtain ⟨xv, hxv, hlv, hxc, -, hq2⟩ :=
      checker_local_post (ck := { c with en := { c.en with t := t1 } }) hq1.inv hq1.outer hloc'
    have hx12 := hq1.xN.trans hq2.xN
    have hls1 := Leap.Refinement.Models.vec_push_val hpush
    have hls1d : List.Forall₂ (RawTermDenotes (termCell c1.en.t.scope)) ls1.val (fs ++ [.free xv]) := by
      rw [hls1]; exact forall2_snoc (hls.imp fun _ _ h => h.mono hx12.cells) (.free hxc)
    have hl1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hlv]; simp
    obtain ⟨hpost, -⟩ := openSteps_post hrest hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1
    obtain ⟨bs, xs, ids, zs, hpeel, hls', hloc'', hxs, hob⟩ :=
      ih hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1 hq
    have hx := hx12.trans hpost.xN
    refine ⟨.inl ty :: bs, x :: xs, xv :: ids, (ty1, none) :: zs,
      peelWrittenBinders_lam (hx.cells _ _ (hcell ho.store.terms.store)) hpeel, by rw [hls', hls1]; simp,
      by rw [hloc'', hlv]; simp, .cons (hpost.xN.cells _ _ hxc) hxs, ?_⟩
    refine ⟨hxv, ⟨rfl, rt, hty.mono hx.cells, hty1.mono (hq2.xN.trans hpost.xN).cells⟩, ?_⟩
    have hlen : c1.en.locals.val.length = c.en.locals.val.length + 1 := by rw [hlv]; simp
    rw [← hlen]
    exact hob
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body hq hcell hsub hsub2 hloc' hpush hrest ih =>
    intro te fs hinv ho hte hls hlne _
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have hlne' : (alloc.vec.Vec.deref ls).val ≠ [] → c.en.locals.val ≠ [] := by rw [hdv]; exact hlne
    have hls' : List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) (alloc.vec.Vec.deref ls).val fs := by
      rw [hdv]; exact hls
    obtain ⟨rt, rv, rb, rfl, hty, hv, hb⟩ := rtd_let_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hq1, hty1⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hinv ho hlne' hty hls' hsub
    obtain ⟨hq1b, hv1⟩ := subst_many_post (en := { c.en with t := t1 }) (values := alloc.vec.Vec.deref ls)
      hq1.inv hq1.outer hlne' (hv.mono hq1.xN.cells) (hls'.imp fun _ _ h => h.mono hq1.xN.cells) hsub2
    obtain ⟨xv, hxv, hlv, hxc, -, hq2⟩ :=
      checker_local_post (ck := { c with en := { c.en with t := t2 } }) hq1b.inv hq1b.outer hloc'
    have hx12 := (hq1.xN.trans hq1b.xN).trans hq2.xN
    have hls1 := Leap.Refinement.Models.vec_push_val hpush
    have hls1d : List.Forall₂ (RawTermDenotes (termCell c1.en.t.scope)) ls1.val (fs ++ [.free xv]) := by
      rw [hls1]; exact forall2_snoc (hls.imp fun _ _ h => h.mono hx12.cells) (.free hxc)
    have hl1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hlv]; simp
    obtain ⟨hpost, -⟩ := openSteps_post hrest hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1
    obtain ⟨bs, xs, ids, zs, hpeel, hls', hloc'', hxs, hob⟩ :=
      ih hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1 hq
    have hx := hx12.trans hpost.xN
    have hx1 := (hq1b.xN.trans hq2.xN).trans hpost.xN
    have hx2 := hq2.xN.trans hpost.xN
    refine ⟨.inr (ty, v) :: bs, x :: xs, xv :: ids, (ty1, some v1) :: zs,
      peelWrittenBinders_let (hx.cells _ _ (hcell ho.store.terms.store)) hpeel, by rw [hls', hls1]; simp,
      by rw [hloc'', hlv]; simp, .cons (hpost.xN.cells _ _ hxc) hxs, ?_⟩
    refine ⟨hxv,
      ⟨rt, rv, v1, rfl, hty.mono hx.cells, hty1.mono hx1.cells, hv.mono hx.cells, hv1.mono hx2.cells⟩, ?_⟩
    have hlen : c1.en.locals.val.length = c.en.locals.val.length + 1 := by rw [hlv]; simp
    rw [← hlen]
    exact hob
  | lamLater hq0 => intro _ _ _ _ _ _ _ hq; exact absurd hq hq0
  | letLater hq0 => intro _ _ _ _ _ _ _ hq; exact absurd hq hq0

private theorem nat_nodup_bound : ∀ (M : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < M) → l.length ≤ M
  | 0, [], _, _ => Nat.le_refl _
  | 0, x :: _, _, h => absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | M + 1, l, hnd, h => by
    by_cases hm : M ∈ l
    · have h1 := nat_nodup_bound M (l.erase M) (hnd.erase M) (fun x hx => by
        have hx' := (hnd.mem_erase_iff).mp hx
        have := h x hx'.2
        omega)
      have := List.length_erase_of_mem hm
      omega
    · have h1 := nat_nodup_bound M l hnd (fun x hx => by
        have := h x hx
        have : x ≠ M := fun e => hm (e ▸ hx)
        omega)
      omega

open Layered.Nbe Layered.Nbe.Physical in
/-- The binders `open` steps under form a chain of nodes of the final store whose readings are strictly
nested. -/
private theorem openSteps_chain {rows : U32 → Option env.Decl} {G : Ghost}
    {Δ : Ctx} {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → RawTermDenotes (termCell c.en.t.scope) e te →
      List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      ∃ L : List (U32 × RawTerm), L.length = k ∧
        (∀ x ∈ (e, te) :: L, RawTermDenotes (termCell c'.en.t.scope) x.1 x.2) ∧
        ((e, te) :: L).Pairwise (fun a b => sizeOf b.2 < sizeOf a.2) := by
  induction hs with
  | done =>
    intro te fs _ _ hte _ _
    exact ⟨[], rfl, by simpa using hte, List.pairwise_singleton _ _⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body hq hcell hsub hloc' hpush hrest ih =>
    intro te fs hinv ho hte hls hlne
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have hlne' : (alloc.vec.Vec.deref ls).val ≠ [] → c.en.locals.val ≠ [] := by rw [hdv]; exact hlne
    have hls' : List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) (alloc.vec.Vec.deref ls).val fs := by
      rw [hdv]; exact hls
    obtain ⟨rt, rb, rfl, hty, hb⟩ := rtd_lam_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hq1, -⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hinv ho hlne' hty hls' hsub
    obtain ⟨xv, -, hlv, hxc, -, hq2⟩ :=
      checker_local_post (ck := { c with en := { c.en with t := t1 } }) hq1.inv hq1.outer hloc'
    have hx12 := hq1.xN.trans hq2.xN
    have hls1 := Leap.Refinement.Models.vec_push_val hpush
    have hls1d : List.Forall₂ (RawTermDenotes (termCell c1.en.t.scope)) ls1.val (fs ++ [.free xv]) := by
      rw [hls1]; exact forall2_snoc (hls.imp fun _ _ h => h.mono hx12.cells) (.free hxc)
    have hl1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hlv]; simp
    obtain ⟨hpost, -⟩ := openSteps_post hrest hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1
    obtain ⟨L, hL, hden, hpw⟩ := ih hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1
    refine ⟨(b, rb) :: L, by simp [hL], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (RawTermDenotes.lam (hcell ho.store.terms.store) hty hb).mono (hx12.trans hpost.xN).cells
      · exact hden y hy
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
      have hlt : sizeOf rb < sizeOf (RawTerm.lam rt rb) := by simp only [RawTerm.lam.sizeOf_spec]; omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact Nat.lt_trans ((List.pairwise_cons.mp hpw).1 y hy) hlt
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body hq hcell hsub hsub2 hloc' hpush hrest ih =>
    intro te fs hinv ho hte hls hlne
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have hlne' : (alloc.vec.Vec.deref ls).val ≠ [] → c.en.locals.val ≠ [] := by rw [hdv]; exact hlne
    have hls' : List.Forall₂ (RawTermDenotes (termCell c.en.t.scope)) (alloc.vec.Vec.deref ls).val fs := by
      rw [hdv]; exact hls
    obtain ⟨rt, rv, rb, rfl, hty, hv, hb⟩ := rtd_let_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hq1, -⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hinv ho hlne' hty hls' hsub
    obtain ⟨hq1b, -⟩ := subst_many_post (en := { c.en with t := t1 }) (values := alloc.vec.Vec.deref ls)
      hq1.inv hq1.outer hlne' (hv.mono hq1.xN.cells) (hls'.imp fun _ _ h => h.mono hq1.xN.cells) hsub2
    obtain ⟨xv, -, hlv, hxc, -, hq2⟩ :=
      checker_local_post (ck := { c with en := { c.en with t := t2 } }) hq1b.inv hq1b.outer hloc'
    have hx12 := (hq1.xN.trans hq1b.xN).trans hq2.xN
    have hls1 := Leap.Refinement.Models.vec_push_val hpush
    have hls1d : List.Forall₂ (RawTermDenotes (termCell c1.en.t.scope)) ls1.val (fs ++ [.free xv]) := by
      rw [hls1]; exact forall2_snoc (hls.imp fun _ _ h => h.mono hx12.cells) (.free hxc)
    have hl1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hlv]; simp
    obtain ⟨hpost, -⟩ := openSteps_post hrest hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1
    obtain ⟨L, hL, hden, hpw⟩ := ih hq2.inv hq2.outer (hb.mono hx12.cells) hls1d hl1
    refine ⟨(b, rb) :: L, by simp [hL], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (RawTermDenotes.letE (hcell ho.store.terms.store) hty hv hb).mono (hx12.trans hpost.xN).cells
      · exact hden y hy
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
      have hlt : sizeOf rb < sizeOf (RawTerm.letE rt rv rb) := by simp only [RawTerm.letE.sizeOf_spec]; omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact Nat.lt_trans ((List.pairwise_cons.mp hpw).1 y hy) hlt
  | @lamLater c ls e ty b k c' ls' body hq hcell hrest ih =>
    intro te fs hinv ho hte hls hlne
    obtain ⟨rt, rb, rfl, hty, hb⟩ := rtd_lam_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hpost, -⟩ := openSteps_post hrest hinv ho hb hls hlne
    obtain ⟨L, hL, hden, hpw⟩ := ih hinv ho hb hls hlne
    refine ⟨(b, rb) :: L, by simp [hL], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (RawTermDenotes.lam (hcell ho.store.terms.store) hty hb).mono hpost.xN.cells
      · exact hden y hy
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
      have hlt : sizeOf rb < sizeOf (RawTerm.lam rt rb) := by simp only [RawTerm.lam.sizeOf_spec]; omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact Nat.lt_trans ((List.pairwise_cons.mp hpw).1 y hy) hlt
  | @letLater c ls e ty v b k c' ls' body hq hcell hrest ih =>
    intro te fs hinv ho hte hls hlne
    obtain ⟨rt, rv, rb, rfl, hty, hv, hb⟩ := rtd_let_of_cell (hcell ho.store.terms.store) hte
    obtain ⟨hpost, -⟩ := openSteps_post hrest hinv ho hb hls hlne
    obtain ⟨L, hL, hden, hpw⟩ := ih hinv ho hb hls hlne
    refine ⟨(b, rb) :: L, by simp [hL], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (RawTermDenotes.letE (hcell ho.store.terms.store) hty hv hb).mono hpost.xN.cells
      · exact hden y hy
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
      have hlt : sizeOf rb < sizeOf (RawTerm.letE rt rv rb) := by simp only [RawTerm.letE.sizeOf_spec]; omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact Nat.lt_trans ((List.pairwise_cons.mp hpw).1 y hy) hlt

/-- A strictly nested chain of readings in one store has distinct handles, so fewer than `2 ^ 32` of them follow
its head. -/
private theorem chain_length_lt {nodes : Nat → Option expr_ast.Node} {e : U32} {te : RawTerm}
    {L : List (U32 × RawTerm)} (hden : ∀ x ∈ (e, te) :: L, RawTermDenotes nodes x.1 x.2)
    (hpw : ((e, te) :: L).Pairwise (fun a b => sizeOf b.2 < sizeOf a.2)) : L.length < 2 ^ 32 := by
  have hne : ((e, te) :: L).Pairwise (fun a b => a.1.val ≠ b.1.val) := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab heq => ?_) hpw
    have hh : a.1 = b.1 := UScalar.eq_of_val_eq heq
    have := RawTermDenotes.functional (hden a ha) (hh ▸ hden b hb)
    rw [this] at hab
    exact Nat.lt_irrefl _ hab
  have hnd : (((e, te) :: L).map (fun x => x.1.val)).Nodup := List.pairwise_map.mpr hne
  have hb := nat_nodup_bound (2 ^ 32) _ hnd (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.1.hBounds)
  simp at hb
  omega

open Layered.Nbe Layered.Nbe.Physical in
/-- Opening the binders of a term in a query pass opens fewer than `2 ^ 32` of them: the term denotes a
raw term, so its nested binders have strictly smaller denotations and are distinct nodes of the term
store (kept through the run by the checker invariants), which `U32` handles address, and the term
itself is one more. -/
theorem OpenRun.count_lt {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {n : Usize} {c c' : check.Checker} {bs ls' bs' : alloc.vec.Vec U32}
    {e : U32} {es : List U32} {q : Usize} {ta : RawTerm}
    (hinv : Inv (engineWorld c.en) G Δ c.en) (ho : OuterOK rows c.en)
    (hta : RawTermDenotes (termCell c.en.t.scope) e ta)
    (hrun : OpenRun n c (alloc.vec.Vec.new U32) bs (e :: es) q c' ls' bs') :
    n.val < 2 ^ 32 := by
  cases hrun with
  | cons hs _ _ _ _ =>
    obtain ⟨L, hL, hden, hpw⟩ := openSteps_chain hs hinv ho hta (fs := []) .nil (fun h => absurd rfl h)
    have := chain_length_lt hden hpw
    omega


/-! ### Reading opened bodies -/

section
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Sound

/-- A term read under a telescope of `n` binders has no loose bound variable at or above `n`. -/
theorem exprDenotes_maxBound {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e e') :
    ∀ {rb : RawTerm}, RawTermDenotes nodes e rb → rb.maxBound ≤ n := by
  induction h with
  | @bound n m Ξ φ e idx hlt hc =>
    intro rb hrb
    cases hrb with
    | bound hc' => rw [hc] at hc'; cases hc'; simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | free hc =>
    intro rb hrb
    cases hrb with
    | free _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | sort hc =>
    intro rb hrb
    cases hrb with
    | sort _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | const hc =>
    intro rb hrb
    cases hrb with
    | const _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro rb hrb
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      have h1 := ihf hrf
      have h2 := iha hra
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro rb hrb
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro rb hrb
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro rb hrb
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihv hrv
      have h3 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | natLit hc =>
    intro rb hrb
    cases hrb with
    | natLit _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | strLit hc =>
    intro rb hrb
    cases hrb with
    | strLit _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro rb hrb
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      simpa only [RawTerm.maxBound] using ihs hrs
    | _ => simp_all

theorem OpenedBinders.length {nodes : Nat → Option expr_ast.Node} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders nodes args p bs ids zs → ids.length = bs.length ∧ zs.length = bs.length
  | _, _, [], [], [], _ => ⟨rfl, rfl⟩
  | _, _, _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => by
    obtain ⟨h1, h2⟩ := OpenedBinders.length h
    exact ⟨by simp [h1], by simp [h2]⟩

theorem OpenedBinders.ids_ge {nodes : Nat → Option expr_ast.Node} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders nodes args p bs ids zs → (∀ x ∈ ids, p ≤ x.val) ∧ ids.Nodup
  | _, _, [], [], [], _ => ⟨by simp, .nil⟩
  | _, _, _ :: _, i :: _, _ :: _, ⟨hi, _, h⟩ => by
    obtain ⟨h1, h2⟩ := OpenedBinders.ids_ge h
    refine ⟨fun x hx => ?_, .cons (fun hy => ?_) h2⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := h1 x hx; omega
    · have := h1 i hy; omega

theorem OpenedBinders.of_snoc {nodes : Nat → Option expr_ast.Node} {b : U32 ⊕ (U32 × U32)} {i : U32}
    {z : U32 × Option U32} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)}, ids.length = bs.length → zs.length = bs.length →
      OpenedBinders nodes args p (bs ++ [b]) (ids ++ [i]) (zs ++ [z]) →
      OpenedBinders nodes args p bs ids zs ∧ i.val = p + bs.length ∧
        OpenedBinder nodes (args ++ ids.map .free) b z
  | _, _, [], [], [], _, _, ⟨hi, hb, _⟩ => ⟨trivial, by simpa using hi, by simpa using hb⟩
  | _, _, _ :: _, _ :: _, _ :: _, h1, h2, ⟨hi, hb, h⟩ => by
    obtain ⟨h', hi', hb'⟩ := OpenedBinders.of_snoc (by simpa using h1) (by simpa using h2) h
    refine ⟨⟨hi, hb, h'⟩, by simp only [List.length_cons] at hi' ⊢; omega, by simpa using hb'⟩

theorem extendFreeStack_none_some {ids : List U32} (hnd : ids.Nodup) {fv : U32}
    {v : Var (0 + ids.reverse.length)}
    (h : extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv = some v) :
    ∃ p, ∃ hp : p < ids.length, ids[p] = fv ∧ v.val = p := by
  by_cases hm : fv ∈ ids.reverse
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    rw [extendFreeStack_getElem _ ids.reverse (List.nodup_reverse.mpr hnd) j hj] at h
    obtain rfl := Option.some.inj h
    have hj' : j < ids.length := by simpa using hj
    refine ⟨ids.length - 1 - j, by omega, by rw [List.getElem_reverse], by simp⟩
  · rw [extendFreeStack_not_mem _ _ _ hm] at h
    simp at h

theorem extendFreeStack_none_getElem {ids : List U32} (hnd : ids.Nodup) (p : Nat) (hp : p < ids.length) :
    ∃ v, extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse ids[p] = some v ∧ v.val = p := by
  have hj : ids.length - 1 - p < ids.reverse.length := by simp; omega
  have h := extendFreeStack_getElem (fun _ => (none : Option (Var 0))) ids.reverse (List.nodup_reverse.mpr hnd) _ hj
  have e : ids.reverse[ids.length - 1 - p] = ids[p] := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [e] at h
  exact ⟨_, h, by simp; omega⟩

/-- The binders `open` peels, read as a telescope: each entry's type, and value for a let, with
well-formed projections. -/
inductive PeelTeleReads (L : LogicalWorld) :
    List (U32 ⊕ (U32 × U32)) → {k m : Nat} → Leap.EndStatement.LocalContext L.ζ L.ps.length k m → Prop
  | nil : PeelTeleReads L List.nil .nil
  | snocVar {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m} {t : U32}
      {A : Expr L.ζ L.ps.length k} :
      PeelTeleReads L bs Ξ →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) t A →
      ExprProjTeleOK L.E L.B L.nodes t A →
      PeelTeleReads L (bs ++ [.inl t]) (Ξ.snocVar A)
  | snocLet {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m} {t v : U32}
      {A V : Expr L.ζ L.ps.length k} :
      PeelTeleReads L bs Ξ →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) t A →
      ExprProjTeleOK L.E L.B L.nodes t A →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) v V →
      ExprProjTeleOK L.E L.B L.nodes v V →
      PeelTeleReads L (bs ++ [.inr (t, v)]) (Ξ.snocLet A V)

theorem rawTermDenotes_congr {n₁ n₂ : Nat → Option expr_ast.Node} (h : ∀ u : U32, n₁ u.val = n₂ u.val)
    {e : U32} {r : RawTerm} (hr : RawTermDenotes n₁ e r) : RawTermDenotes n₂ e r := by
  induction hr with
  | bound hc => exact .bound (by rw [← h]; exact hc)
  | free hc => exact .free (by rw [← h]; exact hc)
  | sort hc => exact .sort (by rw [← h]; exact hc)
  | const hc => exact .const (by rw [← h]; exact hc)
  | app hc _ _ ih1 ih2 => exact .app (by rw [← h]; exact hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (by rw [← h]; exact hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (by rw [← h]; exact hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (by rw [← h]; exact hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (by rw [← h]; exact hc) ih
  | natLit hc => exact .natLit (by rw [← h]; exact hc)
  | strLit hc => exact .strLit (by rw [← h]; exact hc)

theorem OpenedBinders.congr {n₁ n₂ : Nat → Option expr_ast.Node} (h : ∀ u : U32, n₁ u.val = n₂ u.val) :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders n₁ args p bs ids zs → OpenedBinders n₂ args p bs ids zs
  | _, _, [], [], [], _ => trivial
  | _, _, .inl _ :: _, _ :: _, _ :: _, ⟨hi, ⟨hz, rt, h1, h2⟩, hr⟩ =>
    ⟨hi, ⟨hz, rt, rawTermDenotes_congr h h1, rawTermDenotes_congr h h2⟩, OpenedBinders.congr h hr⟩
  | _, _, .inr _ :: _, _ :: _, _ :: _, ⟨hi, ⟨rt, rv, v1, hz, h1, h2, h3, h4⟩, hr⟩ =>
    ⟨hi, ⟨rt, rv, v1, hz, rawTermDenotes_congr h h1, rawTermDenotes_congr h h2, rawTermDenotes_congr h h3, rawTermDenotes_congr h h4⟩, OpenedBinders.congr h hr⟩

theorem peelWrittenBinders_congr {n₁ n₂ : Nat → Option expr_ast.Node} (h : ∀ u : U32, n₁ u.val = n₂ u.val) :
    ∀ (k : Nat) (e : U32), peelWrittenBinders n₁ k e = peelWrittenBinders n₂ k e
  | 0, _ => rfl
  | k + 1, e => by
    unfold peelWrittenBinders
    rw [h e]
    cases n₂ e.val with
    | none => rfl
    | some nd => cases nd <;> simp [peelWrittenBinders_congr h k]

theorem peelWrittenBinders_raw {nodes : Nat → Option expr_ast.Node} :
    ∀ (k : Nat) {e body : U32} {bs : List (U32 ⊕ (U32 × U32))} {te : RawTerm},
      peelWrittenBinders nodes k e = some (bs, body) → RawTermDenotes nodes e te →
      ∃ tb, RawTermDenotes nodes body tb
  | 0, _, _, _, te, h, he => by
    simp only [peelWrittenBinders, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨te, he⟩
  | k + 1, e, body, bs, te, h, he => by
    unfold peelWrittenBinders at h
    cases hc : nodes e.val with
    | none => rw [hc] at h; cases h
    | some nd =>
      rw [hc] at h
      cases nd with
      | Lam t b =>
        obtain ⟨⟨q1, q2⟩, hq, hqe⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_, _, -, -, hrb⟩ := rtd_lam_of_cell hc he
        simp only [Prod.mk.injEq] at hqe
        obtain ⟨-, rfl⟩ := hqe
        exact peelWrittenBinders_raw k hq hrb
      | Let t v b =>
        obtain ⟨⟨q1, q2⟩, hq, hqe⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_, _, _, -, -, -, hrb⟩ := rtd_let_of_cell hc he
        simp only [Prod.mk.injEq] at hqe
        obtain ⟨-, rfl⟩ := hqe
        exact peelWrittenBinders_raw k hq hrb
      | _ => cases h

theorem PeelTeleReads.length {L : LogicalWorld} {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m} (h : PeelTeleReads L bs Ξ) : bs.length = k := by
  induction h with
  | nil => rfl
  | snocVar _ _ _ ih => simp [ih]
  | snocLet _ _ _ _ _ ih => simp [ih]

theorem freeArgs_eq {nodes : Nat → Option expr_ast.Node} :
    ∀ {xs ids : List U32} {fs : List RawTerm},
      List.Forall₂ (fun (x i : U32) => nodes x.val = some (.Free i)) xs ids →
      List.Forall₂ (RawTermDenotes nodes) xs fs → fs = ids.map .free
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons hx hxs, .cons hf hfs => by
    rw [freeArgs_eq hxs hfs, RawTermDenotes.functional hf (.free hx)]
    rfl

open Layered.Nbe.Physical in
/-- The locals `open` creates for a well-formed telescope are valid in the telescope's context: each
local slot `p` stands for the telescope's variable `p`, a λ entry as a context variable and a let entry
as its substituted value, and every materialized checker local over these slots has a type
representing the entry's type, and a value reading as the entry's value. -/
theorem openedTele_sound {W : Nbe.World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {L : LogicalWorld}
    {K : U32 → Prop} (hkm : GenKnownMatch W g) (hL : WorldAgreesC W g K L)
    (hnd : ∀ u : U32, W.node u = L.nodes u.val) {zsF : List (U32 × Option U32)}
    (hOL : ∀ lid l, T Δ.context lid = some l → ∃ tyExpr, zsF[l.index]? = some (tyExpr, l.value) ∧
      Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    (hKctx : ∀ c, CCtxNames W.node { Δ with locals := T Δ.context } c → K c)
    (hKz : ∀ z ∈ zsF, ∀ c, CTermNames W.node z.1 c → K c)
    {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m}
    (hP : PeelTeleReads L bs Ξ) :
    LocalContextWF L.E Ξ →
    ∀ {ids : List U32} {zs : List (U32 × Option U32)} (hlen : ids.length = k),
      OpenedBinders L.nodes List.nil 0 bs ids zs → zs <+: zsF →
      ∃ ρ : VarMap L.ζ L.ps.length m,
        (L.E[Ξ.toCtx] ⊢ ok) ∧ Metalean.Checker.Value.EnvTyped L.E Ξ.toCtx Ξ.letSubst ∧
        (∀ i, ρ.rigid i = none) ∧ (∀ i, k ≤ i → ρ.loc i = none) ∧
        FreeMapSound ρ.loc (fun fv => (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv).map
          (fun v => (⟨v.val, by have := v.isLt; have := revLen ids; omega⟩ : Var k))) Ξ.letSubst ∧
        LocalsPartialOK W L Ξ.toCtx ρ (T Δ.context) := by
  induction hP with
  | nil =>
    intro _ ids zs hlen _ _
    have hids : ids = [] := List.eq_nil_of_length_eq_zero hlen
    subst hids
    refine ⟨VarMap.empty, .nil, fun v => v.elim0, fun _ => rfl, fun _ _ => rfl, fun fv v h => ?_,
      fun _ _ _ _ h => by cases h⟩
    simp [extendFreeStack] at h
  | @snocVar bs k m Ξ t A hP' hden hpt ih =>
    intro hwf ids zs hlen hob hpre
    cases hwf with
    | snocVar hwf' hA =>
    rename_i u
    obtain ⟨hlb, hlz⟩ := hob.length
    have hidsne : ids ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨ids', i, rfl⟩ : ∃ ids' i, ids = ids' ++ [i] :=
      ⟨ids.dropLast, ids.getLast hidsne, (List.dropLast_append_getLast hidsne).symm⟩
    have hzsne : zs ≠ [] := by intro h; simp [h] at hlz
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
      ⟨zs.dropLast, zs.getLast hzsne, (List.dropLast_append_getLast hzsne).symm⟩
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨hob', hi, hb⟩ := OpenedBinders.of_snoc (by omega) (by omega) hob
    simp only [OpenedBinder, List.nil_append] at hb
    obtain ⟨hz2, rt, hrt, hz1⟩ := hb
    have hpre' : zs' <+: zsF := (List.prefix_append _ _).trans hpre
    obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := ih hwf' (by omega) hob' hpre'
    have hzF : zsF[k]? = some z := by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [show k - zs'.length = 0 by omega]
    have hnd' := (OpenedBinders.ids_ge hob').2
    have hΓ' : L.E[Ξ.toCtx.snoc (A.subst Ξ.letSubst)] ⊢ ok := hΓ.snoc ⟨u, hA⟩
    simp only [LocalContext.toCtx, LocalContext.letSubst]
    refine ⟨ρ.wk.extendLoc k (.var (Fin.last m)), hΓ', ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      cases v using Fin.lastCases with
      | last => exact ⟨(A.subst Ξ.letSubst).wk, by simpa [Subst.lift] using hΓ'.var (Fin.last m)⟩
      | cast w =>
        obtain ⟨Tw, hTw⟩ := hEnv w
        exact ⟨Tw.wk, by rw [Subst.lift_castSucc]; exact Defeq.wk _ hTw⟩
    · intro j; simp [VarMap.extendLoc, VarMap.wk, hrig]
    · intro j hj
      simp [VarMap.extendLoc, VarMap.wk, show j ≠ k by omega, hfresh j (by omega)]
    · intro fv v hv
      beta_reduce at hv
      have hndF := (OpenedBinders.ids_ge hob).2
      obtain ⟨w0, hw0, hvw⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨p, hp, hfv, hpv⟩ := extendFreeStack_none_some hndF hw0
      simp only [List.length_append, List.length_singleton] at hp
      by_cases hpk : p = ids'.length
      · have hfi : fv = i := by rw [← hfv]; simp [hpk]
        have hv' : v = Fin.last k := by rw [← hvw]; exact Fin.ext (show w0.val = k by omega)
        have hk : fv.val = k := by rw [hfi]; omega
        subst hv'
        simp [VarMap.extendLoc, hk, Subst.lift]
      · have hp' : p < ids'.length := by omega
        have hfv' : ids'[p] = fv := by rw [← hfv, List.getElem_append_left hp']
        obtain ⟨w1, hw1, hw1v⟩ := extendFreeStack_none_getElem hnd' p hp'
        rw [hfv'] at hw1
        have hold := hFree fv ⟨p, by omega⟩
          (by beta_reduce; rw [hw1]; simp only [Option.map_some, Option.some.injEq]; exact Fin.ext hw1v)
        have hfk : fv.val ≠ k := by
          intro h; rw [hfresh fv.val (by omega)] at hold; cases hold
        have hv' : v = Fin.castSucc ⟨p, by omega⟩ := by rw [← hvw]; exact Fin.ext (show w0.val = p by omega)
        subst hv'
        rw [Subst.lift_castSucc]
        simp [VarMap.extendLoc, VarMap.wk, hfk, hold]
    · refine LocalsPartialOK.snocVar (idx := k) hΓ' (hfresh k le_rfl) hLoc ?_
      intro lid l hl hidx
      obtain ⟨tyExpr, hget, hrep⟩ := hOL lid l hl
      rw [hidx, hzF] at hget
      obtain rfl := Option.some.inj hget
      have hmb := exprDenotes_maxBound hden hrt
      obtain ⟨hdenT, hptT⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids' (fun _ _ => rfl) hnd'
        hden hpt 0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrt (by omega) hz1
      have hav : ∀ j, j < k → Avoids W tyExpr j := fun j _ =>
        avoids_of_maxBound hnd hz1 (d := 0) (by simpa using maxBound_substBlock_free ids' rt 0 (by omega))
          (Nat.zero_le j)
      have hMEv := derives_sound hkm hrep.derives_current
      have hL_ev : WorldAgreesC W g
          (Form.inputNames W { Δ with locals := T Δ.context } (.eval CEnv.empty tyExpr l.ty)) L :=
        hL.of_sub fun c hc => by
          rcases hc with h1 | h2 | h3
          · exact hKctx c h1
          · exact (CEnvNames.empty_cells h2).elim
          · exact hKz _ (List.mem_of_getElem? hzF) c h3
      obtain ⟨hb0, r, hRep, hEqr⟩ := hMEv.2 L hL_ev 0 Ξ.toCtx ρ L.ps L.hnodup k Ξ _ Level.param
        Ξ.letSubst A hΓ (fun lvl h => absurd (hrig lvl) h) hLoc (CEnv.Below.mk (fun _ h => by cases h))
        hFree (cenvRepOn_empty_of_avoids hEnv hav) hdenT hptT ⟨.sort u, by simpa using hA⟩
      have hEqD : L.E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst ≡ r : .sort u := by
        simpa using hEqr (.sort u) (by simpa using hA)
      refine ⟨hb0, by simpa using hz2, r.wk, ?_, TypeEq.ofDefEq (Defeq.wk _ hEqD)⟩
      refine repC_mono_loc (ρ₁ := ρ.wk) (ρ₂ := ρ.wk.extendLoc k (.var (Fin.last m))) rfl (fun j e hj => ?_)
        (repC_wk L Ξ.toCtx (A.subst Ξ.letSubst) ρ l.ty r hRep)
      by_cases hjk : j = k
      · subst hjk; simp [VarMap.wk, hfresh j le_rfl] at hj
      · simp [VarMap.extendLoc, hjk, hj]
  | @snocLet bs k m Ξ t v A V hP' hdenA hptA hdenV hptV ih =>
    intro hwf ids zs hlen hob hpre
    cases hwf with
    | snocLet hwf' hA hV =>
    rename_i u
    obtain ⟨hlb, hlz⟩ := hob.length
    have hidsne : ids ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨ids', i, rfl⟩ : ∃ ids' i, ids = ids' ++ [i] :=
      ⟨ids.dropLast, ids.getLast hidsne, (List.dropLast_append_getLast hidsne).symm⟩
    have hzsne : zs ≠ [] := by intro h; simp [h] at hlz
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
      ⟨zs.dropLast, zs.getLast hzsne, (List.dropLast_append_getLast hzsne).symm⟩
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨hob', hi, hb⟩ := OpenedBinders.of_snoc (by omega) (by omega) hob
    simp only [OpenedBinder, List.nil_append] at hb
    obtain ⟨rt, rv, v1, hz2, hrt, hz1, hrv, hv1⟩ := hb
    have hpre' : zs' <+: zsF := (List.prefix_append _ _).trans hpre
    obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := ih hwf' (by omega) hob' hpre'
    have hzF : zsF[k]? = some z := by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [show k - zs'.length = 0 by omega]
    have hnd' := (OpenedBinders.ids_ge hob').2
    simp only [LocalContext.toCtx, LocalContext.letSubst]
    refine ⟨ρ.extendLoc k (V.subst Ξ.letSubst), hΓ, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      cases w using Fin.lastCases with
      | last => exact ⟨A.subst Ξ.letSubst, by simpa [Subst.extend] using hV⟩
      | cast w => rw [Subst.extend_castSucc]; exact hEnv w
    · intro j; simp [VarMap.extendLoc, hrig]
    · intro j hj
      simp [VarMap.extendLoc, show j ≠ k by omega, hfresh j (by omega)]
    · intro fv v hv
      beta_reduce at hv
      have hndF := (OpenedBinders.ids_ge hob).2
      obtain ⟨w0, hw0, hvw⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨p, hp, hfv, hpv⟩ := extendFreeStack_none_some hndF hw0
      simp only [List.length_append, List.length_singleton] at hp
      by_cases hpk : p = ids'.length
      · have hfi : fv = i := by rw [← hfv]; simp [hpk]
        have hv' : v = Fin.last k := by rw [← hvw]; exact Fin.ext (show w0.val = k by omega)
        have hk : fv.val = k := by rw [hfi]; omega
        subst hv'
        simp [VarMap.extendLoc, hk, Subst.extend]
      · have hp' : p < ids'.length := by omega
        have hfv' : ids'[p] = fv := by rw [← hfv, List.getElem_append_left hp']
        obtain ⟨w1, hw1, hw1v⟩ := extendFreeStack_none_getElem hnd' p hp'
        rw [hfv'] at hw1
        have hold := hFree fv ⟨p, by omega⟩
          (by beta_reduce; rw [hw1]; simp only [Option.map_some, Option.some.injEq]; exact Fin.ext hw1v)
        have hfk : fv.val ≠ k := by
          intro h; rw [hfresh fv.val (by omega)] at hold; cases hold
        have hv' : v = Fin.castSucc ⟨p, by omega⟩ := by rw [← hvw]; exact Fin.ext (show w0.val = p by omega)
        subst hv'
        rw [Subst.extend_castSucc]
        simp [VarMap.extendLoc, hfk, hold]
    · refine LocalsPartialOK.snocLet (idx := k) (hfresh k le_rfl) hLoc ?_
      intro lid l hl hidx
      obtain ⟨tyExpr, hget, hrep⟩ := hOL lid l hl
      rw [hidx, hzF] at hget
      obtain rfl := Option.some.inj hget
      obtain ⟨hdenT, hptT⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids' (fun _ _ => rfl) hnd'
        hdenA hptA 0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrt
        (by have := exprDenotes_maxBound hdenA hrt; omega) hz1
      obtain ⟨hdenV', hptV'⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids' (fun _ _ => rfl) hnd'
        hdenV hptV 0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrv
        (by have := exprDenotes_maxBound hdenV hrv; omega) hv1
      have hav : ∀ j, j < k → Avoids W tyExpr j := fun j _ =>
        avoids_of_maxBound hnd hz1 (d := 0)
          (by simpa using maxBound_substBlock_free ids' rt 0 (by have := exprDenotes_maxBound hdenA hrt; omega))
          (Nat.zero_le j)
      have hMEv := derives_sound hkm hrep.derives_current
      have hL_ev : WorldAgreesC W g
          (Form.inputNames W { Δ with locals := T Δ.context } (.eval CEnv.empty tyExpr l.ty)) L :=
        hL.of_sub fun c hc => by
          rcases hc with h1 | h2 | h3
          · exact hKctx c h1
          · exact (CEnvNames.empty_cells h2).elim
          · exact hKz _ (List.mem_of_getElem? hzF) c h3
      obtain ⟨hb0, r, hRep, hEqr⟩ := hMEv.2 L hL_ev 0 Ξ.toCtx ρ L.ps L.hnodup k Ξ _ Level.param
        Ξ.letSubst A hΓ (fun lvl h => absurd (hrig lvl) h) hLoc (CEnv.Below.mk (fun _ h => by cases h))
        hFree (cenvRepOn_empty_of_avoids hEnv hav) hdenT hptT ⟨.sort u, by simpa using hA⟩
      have hEqD : L.E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst ≡ r : .sort u := by
        simpa using hEqr (.sort u) (by simpa using hA)
      have hmono : ∀ j e, ρ.loc j = some e → (ρ.extendLoc k (V.subst Ξ.letSubst)).loc j = some e := by
        intro j e hj
        by_cases hjk : j = k
        · subst hjk; rw [hfresh j le_rfl] at hj; cases hj
        · simp [VarMap.extendLoc, hjk, hj]
      refine ⟨hb0, ⟨r, repC_mono_loc (ρ₁ := ρ) (ρ₂ := ρ.extendLoc k (V.subst Ξ.letSubst)) rfl hmono hRep, (TypeEq.ofDefEq hEqD).conv hV⟩, fun eVal hev => ?_⟩
      have hz2' : l.value = some v1 := hz2
      rw [hz2'] at hev
      obtain rfl := Option.some.inj hev
      refine ⟨fun j => avoids_of_maxBound hnd hv1 (d := 0)
          (by simpa using maxBound_substBlock_free ids' rv 0 (by have := exprDenotes_maxBound hdenV hrv; omega))
          (Nat.zero_le j), k, m, Ξ, _, Ξ.letSubst, V, A.subst Ξ.letSubst, hEnv, hFree, hdenV', hptV', hV⟩



end

end Layered.Check
