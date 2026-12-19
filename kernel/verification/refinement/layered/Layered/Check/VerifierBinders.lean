import Layered.Check.TermsPrivExt
import Layered.Check.VerifierTermStep
import Layered.Check.SchemaCert

/-! Framing the reverse binder loop of a native verifier schema. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

def InNodes (t : term.Terms) (e : U32) : Prop := e.val < termLen t.scope

theorem nodes_mono {t u : term.Terms} (wf : StoreOK t.u.levels t.scope) (ext : TermsPrivExt t u)
    {e : U32} (h : InNodes t e) : InNodes u e := by
  obtain ⟨raw, hr⟩ := wf.terms.decodes e h
  exact rawTermDenotes_lt ext.1.terms.store (hr.mono ext.nodesExt.cells)

private theorem verifier_binder {v w : native.Verifier} {p dom b i : U32}
    (call : native.Verifier.pi v p dom b = Result.ok (i, w) ∨ native.Verifier.lam v p dom b = Result.ok (i, w))
    (base : TermsPrivExt v.en.t v.en.t) (hd : InNodes v.en.t dom) (hb : InNodes v.en.t b) :
    w = { v with en := { v.en with t := w.en.t } } ∧ TermsPrivExt v.en.t w.en.t ∧ InNodes w.en.t i ∧
      w.en.t.u = v.en.t.u := by
  rcases call with call | call <;>
  · first | unfold native.Verifier.pi at call | unfold native.Verifier.lam at call
    obtain ⟨⟨body1, t⟩, hab, call⟩ := bind_eq_ok call
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    obtain ⟨⟨i', t1⟩, hnode, call⟩ := bind_eq_ok call
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    obtain ⟨e1, hb1⟩ := terms_abstract_free_priv_ext base hb hab
    obtain ⟨-, -, hu1, -⟩ := abstract_free_ok base.1 hab
    obtain ⟨rd, hrd⟩ := e1.1.terms.decodes dom (nodes_mono base.1 e1 hd)
    obtain ⟨rb, hrb⟩ := e1.1.terms.decodes body1 hb1
    obtain ⟨e2, hi⟩ := terms_node_priv_ext e1 hnode ⟨rd, rb, rfl, hrd, hrb⟩
    obtain ⟨-, -, hu2, -⟩ := terms_node_store_ok e1.1 hnode
    exact ⟨rfl, e2, hi, hu2.trans hu1⟩

theorem holds_loop_frame (ctx : Slice (U32 × U32)) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
    TermsPrivExt v.en.t v.en.t → InNodes v.en.t pi → InNodes v.en.t l → InNodes v.en.t r →
    (∀ pair ∈ ctx.val, InNodes v.en.t pair.2) →
    out.1 = { v with en := { v.en with t := out.1.en.t } } ∧ TermsPrivExt v.en.t out.1.en.t ∧
    out.1.en.t.u = v.en.t.u := by
  partial_induct native.Verifier.holds_loop
  intro loop ih v pi l r i out h base hpi hl hr hctx
  dsimp only at h
  split at h
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨p, x⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨y, dom⟩, hd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨pi1, v1⟩, c1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨l1, v2⟩, c2, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r1, v3⟩, c3, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hdm : InNodes v.en.t dom :=
      hctx (y, dom) (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hd))
    obtain ⟨w1, x1, n1, u1⟩ := verifier_binder (.inl c1) base hdm hpi
    have b1 : TermsPrivExt v1.en.t v1.en.t := TermsPrivExt.of_base x1.1 x1.2.1 x1.2.2.1
    obtain ⟨w2, x2, n2, u2⟩ := verifier_binder (.inr c2) b1 (nodes_mono base.1 x1 hdm) (nodes_mono base.1 x1 hl)
    have b2 : TermsPrivExt v2.en.t v2.en.t := TermsPrivExt.of_base x2.1 x2.2.1 x2.2.2.1
    have x12 := x1.trans x2
    obtain ⟨w3, x3, n3, u3⟩ := verifier_binder (.inr c3) b2 (nodes_mono base.1 x12 hdm) (nodes_mono base.1 x12 hr)
    have b3 : TermsPrivExt v3.en.t v3.en.t := TermsPrivExt.of_base x3.1 x3.2.1 x3.2.2.1
    have x123 := x12.trans x3
    obtain ⟨wo, xo, uo⟩ := ih _ _ _ _ _ _ h b3 (nodes_mono b1.1 (x2.trans x3) n1) (nodes_mono b2.1 x3 n2) n3
      (fun pr hp => nodes_mono base.1 x123 (hctx pr hp))
    refine ⟨?_, x123.trans xo, uo.trans (u3.trans (u2.trans u1))⟩
    conv_lhs => rw [wo, w3, w2, w1]
  · cases Result.ok_injective h
    exact ⟨rfl, base, rfl⟩

/-- Physical state shared by consecutive schemas in one verifier engine. -/
structure VerifierState (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop where
  inv : Inv (natFree (engineWorld en)) G Δ en
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  envOK : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  declMeta : DeclMetaAgrees en.decl_meta en.env
  noNodes : en.packed.val = [] ∧ en.extra.val = []
  noLocals : en.locals.val = []

/-- The checker used by the verifier starts over the recorded store, in a closed checking frame. -/
theorem verifier_state_new {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {kn hb depth en}
    {rows : U32 → Option env.Decl} (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (inst : InstOK t) (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn) (call : nbe.Engine.without_native t ev ctx hb depth = Result.ok en) :
    ∃ G Δ, VerifierState rows G Δ en ∧ Δ.params = [] ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ en.known = kn := by
  obtain ⟨G, Δ, inv, hp, hu, hpa, -, -, -, hdep, hctx0, -, -⟩ :=
    verifier_engine_inv store levels inst envOK known resolutions call
  unfold nbe.Engine.without_native at call
  obtain ⟨s, -, call⟩ := bind_eq_ok call
  obtain ⟨_, -, call⟩ := bind_eq_ok call
  obtain ⟨en1, hnew, call⟩ := bind_eq_ok call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  obtain ⟨_, started, call⟩ := bind_eq_ok call
  obtain ⟨threshold, rfl⟩ := attempt_fields started
  cases Result.ok_injective call
  obtain ⟨het, heenv, hectx, hkn, hpk, hex, hloc, -⟩ := engine_new_fields hnew
  have hkn' : en1.known = kn := Result.ok_injective (hkn.symm.trans known)
  refine ⟨G, Δ, ⟨inv, ?_, ?_, ?_, ?_, ?_,
    (engine_new_declMetaAgrees envOK.table envOK.quotKind hnew : DeclMetaAgrees en1.decl_meta en1.env), ⟨hpk, hex⟩, hloc⟩, hp, hu, hpa, hdep, hctx0, het, heenv, hectx, hkn'⟩
  · change StoreOK en1.t.u.levels en1.t.scope
    rw [het]; exact store
  · change LevelArenaWF en1.t.u.levels
    rw [het]; exact levels
  · change InstOK en1.t
    rw [het]; exact inst
  · change EnvOK en1.t en1.env en1.context rows
    rw [het, heenv, hectx]; exact envOK
  · change KnownOK en1.env en1.context en1.known
    rw [heenv, hectx, hkn']; exact resolutions.knownOK

theorem VerifierState.empty_table {rows G Δ en} (state : VerifierState rows G Δ en) :
    ∀ lid, G.locals Δ.context lid = none := by
  intro lid
  cases h : G.locals Δ.context lid with
  | none => rfl
  | some l =>
    obtain ⟨_, found, _⟩ := state.inv.extra.openLocals lid l h
    rw [state.noLocals] at found
    cases found

/-- A returning schema keeps the verifier ready for the next one and yields its certificate in the returned world. -/
theorem holds_verifier_state {v out : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {rows G Δ} (state : VerifierState rows G Δ v.en)
    (ht : ty.val < termLen v.en.t.scope) (hl : lhs.val < termLen v.en.t.scope)
    (hr : rhs.val < termLen v.en.t.scope)
    (domains : ∀ pair ∈ ctx.val, pair.2.val < termLen v.en.t.scope)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out)) :
    ∃ built pi l r G', native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (built, pi, l, r) ∧
      out.en.t = built.en.t ∧ TermsPrivExt v.en.t out.en.t ∧
      out.en.t.u = v.en.t.u ∧ VerifierState rows G' Δ out.en ∧
      WorldExtends (natFree (engineWorld v.en)) (natFree (engineWorld out.en)) ∧
      SchemaCert (natFree (engineWorld out.en)) G'.locals Δ pi l r := by
  obtain ⟨built, pi, l, r, wrap, cert⟩ := holds_certificate call
  have base : TermsPrivExt v.en.t v.en.t := TermsPrivExt.of_base state.store state.levels state.inst
  obtain ⟨hb, ext, hu⟩ := holds_loop_frame ctx v ty lhs rhs _ _ wrap base ht hl hr domains
  have hen : built.en = { v.en with t := built.en.t } := congrArg (·.en) hb
  have nodes : NodeOverlayOK v.en :=
    ⟨fun k x h => (by rw [state.noNodes.1] at h; cases h), fun k x h => (by rw [state.noNodes.2] at h; cases h)⟩
  obtain ⟨inv1, wx⟩ := verifier_term_step state.inv state.store state.levels state.envOK state.known nodes state.declMeta
    ext.1 ext.2.1 ext.nodesExt ext.levelsExt state.inst ext.2.2.1
  have st1 : VerifierState rows G Δ { v.en with t := built.en.t } :=
    ⟨inv1, ext.1, ext.2.1, ext.2.2.1, state.envOK.grow ext.nodesExt state.levels.mem ext.2.1.mem ext.levelsExt,
      state.known, state.declMeta, state.noNodes, state.noLocals⟩
  rw [← hen] at st1 wx
  obtain ⟨G', post, sc⟩ := cert _ G Δ st1.inv
  have hW : engineWorld out.en = engineWorld built.en := by
    rw [engineWorld_eq_staticWorld post.sameT post.sameEnv post.sameSynContext post.sameKnown,
      engineWorld_eq_staticWorld rfl rfl rfl rfl]
  have st2 : VerifierState rows G' Δ out.en := by
    refine ⟨by rw [hW]; exact post.inv, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [post.sameT]; exact st1.store
    · rw [post.sameT]; exact st1.levels
    · rw [post.sameT]; exact st1.inst
    · rw [post.sameT, post.sameEnv, post.sameSynContext]; exact st1.envOK
    · rw [post.sameEnv, post.sameSynContext, post.sameKnown]; exact st1.known
    · rw [post.sameDeclMeta, post.sameEnv]; exact st1.declMeta
    · rw [post.samePacked]; exact st1.noNodes.1
    · rw [post.sameExtra]; exact st1.noNodes.2
    · rw [post.sameLocalsVec]; exact st1.noLocals
  refine ⟨built, pi, l, r, G', wrap, post.sameT, by rw [post.sameT]; exact ext, by rw [post.sameT]; exact hu, st2,
    by rw [hW]; exact wx, by rw [hW]; exact sc⟩

end Layered.Check
