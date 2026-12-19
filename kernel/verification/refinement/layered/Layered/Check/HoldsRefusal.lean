import Layered.Check.VerifierBinders
import Layered.Check.CheckTyped
import Layered.Session.Readback

/-!
# A refusal of the native verifier's schema check

`Verifier::holds` (`native.rs:513-532`) builds its wrapped type and both sides, then runs the engine's public checks
in order: the type, the left side's value, the right side's value when it differs, both evaluations and the
agreement of their types. It returns `none` on the first check that does not accept. A check either returns
`Ok(false)`, which `diagnostic::verdict` passes on without writing the terms, or a refusal `Err`, which `verdict`
reads back into a diagnostic. Each check runs in the verifier engine's world, where no native operation is authorized
(`worldIn false`), so the readback frames hold without any condition on reserved rows. Every exit keeps the
verifier's term arenas private and grows its metadata arena.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {A : Bool} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

/-- `verdict` on a check's result: an accepted result is returned as it is, and a refusal is read back. -/
theorem read_verdictIn {α : Type} {inner : core.result.Result α nbe.Fail}
    {result : core.result.Result α (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (failure : ∀ f, inner = .Err f → FailureAt G Δ en f)
    (call : nbe.diagnostic.verdict en inner = Result.ok (result, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ (∀ a, result = .Ok a → inner = .Ok a ∧ out = en ∧ G' = G) := by
  cases inner with
  | Ok a =>
    obtain ⟨rfl, rfl⟩ := verdict_ok call
    exact ⟨G, .refl inv outer, fun _ eq => by cases eq; exact ⟨rfl, rfl, rfl⟩⟩
  | Err f =>
    obtain ⟨G', post⟩ := verdict_frameIn inv outer (failure f rfl) call
    obtain ⟨_, rfl⟩ := verdict_err call
    exact ⟨G', post, fun _ eq => by cases eq⟩

/-- An engine operation followed by `verdict` on its result. -/
theorem read_engine_verdictIn {α : Type} {G1 : Ghost} {mid : nbe.Engine}
    {inner : core.result.Result α nbe.Fail} {result : core.result.Result α (error_ast.Error error.Diagnostic)}
    (outer : OuterOKIn A rows en) (pre : EnginePost (worldIn A en) G Δ en mid G1)
    (failure : ∀ f, inner = .Err f → FailureIn (worldIn A en) G1 Δ mid f)
    (call : nbe.diagnostic.verdict mid inner = Result.ok (result, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ (∀ a, result = .Ok a → inner = .Ok a ∧ out = mid ∧ G' = G1) := by
  have pm := ReadbackPostIn.of_engine outer pre
  obtain ⟨G', post, okCase⟩ := read_verdictIn pm.inv pm.outer
    (fun f hf => FailureAt.of_engineIn outer pre (failure f hf)) call
  exact ⟨G', pm.trans post, okCase⟩

/-! ### The engine's public checks -/

theorem check_decl_type_frameIn {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.check_decl_type en ty = Result.ok (r, out)) : ∃ G', ReadbackPostIn A rows G Δ en out G' := by
  unfold nbe.Engine.check_decl_type at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, pre, _, failure⟩ := check_telescope_sound _ inv run
  obtain ⟨G', post, _⟩ := read_engine_verdictIn outer pre failure diag
  exact ⟨G', post⟩

theorem check_decl_value_frameIn {v ty : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.check_decl_value en v ty = Result.ok (r, out)) : ∃ G', ReadbackPostIn A rows G Δ en out G' := by
  unfold nbe.Engine.check_decl_value at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, pre, _, failure⟩ := check_value_sound _ inv run
  obtain ⟨G', post, _⟩ := read_engine_verdictIn outer pre failure diag
  exact ⟨G', post⟩

theorem eval_term_frameIn {e : U32} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.eval_term en e = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.eval_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_eval_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env (pre.ghost.envOrigin root ▸ allows))⟩

theorem types_agree_frameIn {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (vx : ValAt G Δ (EngineRd en) en.d x) (vy : ValAt G Δ (EngineRd en) en.d y)
    (call : nbe.Engine.types_agree en x y = Result.ok (r, out)) : ∃ G', ReadbackPostIn A rows G Δ en out G' := by
  unfold nbe.Engine.types_agree at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, rx, bx, ax⟩ := vx
  obtain ⟨_, ry, by', ay⟩ := vy
  obtain ⟨_, pre, result⟩ := engine_conv_entry_sound _ inv rx ry bx by' ax ay run
  obtain ⟨G', post, _⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  exact ⟨G', post⟩

/-! ### The schema check -/

/-- Closes a refusal exit of `holds` at the readback step reached so far. -/
local macro "refusal_exit " fin:term:max dn:term:max p:term:max c:ident : tactic =>
  `(tactic| (simp [native.yes, core.result.Result.ok] at $c:ident; first
    | exact $fin $p ($c).symm | exact $fin $p $c | exact $fin $p ($dn $c)))

/-- A schema check that does not hold privately extends the verifier's term store and extends its metadata arena,
whether a check returned `Ok(false)` or a refusal was read back. -/
theorem holds_refusal_frame {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    (state : VerifierState rows G Δ v.en)
    (ht : ty.val < termLen v.en.t.scope) (hl : lhs.val < termLen v.en.t.scope)
    (hr : rhs.val < termLen v.en.t.scope)
    (domains : ∀ pair ∈ ctx.val, pair.2.val < termLen v.en.t.scope)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (none, w)) :
    TermsPrivExt v.en.t w.en.t ∧ (ArcGetMutLaw → w.en.t.u.map.base.flat = v.en.t.u.map.base.flat) := by
  unfold native.Verifier.holds at call
  obtain ⟨⟨built, pi, l, r⟩, wrap, call⟩ := bind_eq_ok call
  obtain ⟨same, ext, sameU⟩ := holds_loop_frame ctx v ty lhs rhs _ (built, pi, l, r) wrap
    (TermsPrivExt.of_base state.store state.levels state.inst) ht hl hr domains
  change built = { v with en := { v.en with t := built.en.t } } at same
  have enEq : built.en = { v.en with t := built.en.t } := congrArg native.Verifier.en same
  have nodes : NodeOverlayOK v.en :=
    ⟨fun k x h => by simp [state.noNodes.1] at h, fun k x h => by simp [state.noNodes.2] at h⟩
  obtain ⟨inv, -⟩ := verifier_term_step state.inv state.store state.levels state.envOK state.known
    nodes state.declMeta ext.1 ext.2.1 ext.nodesExt ext.levelsExt state.inst ext.2.2.1
  rw [← enEq] at inv
  have inv : Inv (worldIn false built.en) G Δ built.en := inv
  have outer : OuterOKIn false rows built.en := by
    rw [enEq]
    exact ⟨ext.1, ext.2.1, ext.2.2.1,
      ⟨fun k x h => by simp [state.noNodes.1] at h, fun k x h => by simp [state.noNodes.2] at h⟩, state.declMeta,
      state.envOK.grow ext.nodesExt state.levels.mem ext.2.1.mem ext.levelsExt, state.known, trivial⟩
  have finish : ∀ {G' : Ghost} {e : nbe.Engine}, ReadbackPostIn false rows G Δ built.en e G' →
      w = { built with en := e } →
      TermsPrivExt v.en.t w.en.t ∧ (ArcGetMutLaw → w.en.t.u.map.base.flat = v.en.t.u.map.base.flat) := by
    rintro G' e p rfl
    exact ⟨ext.trans p.grow,
      fun hArc => Eq.trans (p.map hArc) (congrArg (fun u : term.Universes => u.map.base.flat) sameU)⟩
  have done : ∀ {e : nbe.Engine}, Result.ok ((none : Option Unit), { built with en := e }) = Result.ok (none, w) →
      w = { built with en := e } := fun h => (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨⟨r1, e⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1⟩ := check_decl_type_frameIn inv outer h1
  cases r1 with
  | Err _ => refusal_exit finish done p1 call
  | Ok _ =>
  simp only [uncurry_apply_pair, core.result.Result.ok, bind_ok] at call
  obtain ⟨⟨r2, e1⟩, h2, call⟩ := bind_eq_ok call
  obtain ⟨G2, p2⟩ := check_decl_value_frameIn p1.inv p1.outer h2
  have p12 := p1.trans p2
  cases r2 with
  | Err _ => refusal_exit finish done p12 call
  | Ok good =>
  cases good with
  | false => refusal_exit finish done p12 call
  | true =>
  simp only [uncurry_apply_pair, native.yes, ↓reduceIte, bind_ok] at call
  by_cases same : r = l
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  have ne : (r != l) = true := by simpa using same
  rw [ite_eq_left_of_eq_true _ _ (eq_true ne)] at call
  obtain ⟨⟨r3, e2⟩, h3, call⟩ := bind_eq_ok call
  obtain ⟨G3, p3⟩ := check_decl_value_frameIn p2.inv p2.outer h3
  have p13 := p12.trans p3
  cases r3 with
  | Err _ => refusal_exit finish done p13 call
  | Ok good =>
  cases good with
  | false => refusal_exit finish done p13 call
  | true =>
  simp only [uncurry_apply_pair, ↓reduceIte, bind_ok] at call
  obtain ⟨⟨ra, e3⟩, h4, call⟩ := bind_eq_ok call
  obtain ⟨G4, p4, va⟩ := eval_term_frameIn p3.inv p3.outer h4
  have p14 := p13.trans p4
  cases ra with
  | Err _ => refusal_exit finish done p14 call
  | Ok a =>
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨rb, e4⟩, h5, call⟩ := bind_eq_ok call
  obtain ⟨G5, p5, vb⟩ := eval_term_frameIn p4.inv p4.outer h5
  have p15 := p14.trans p5
  cases rb with
  | Err _ => refusal_exit finish done p15 call
  | Ok b =>
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨rc, e5⟩, h6, call⟩ := bind_eq_ok call
  obtain ⟨G6, p6⟩ := types_agree_frameIn p5.inv p5.outer (valAt_post p5 (va a rfl)) (vb b rfl) h6
  have p16 := p15.trans p6
  cases rc with
  | Err _ => refusal_exit finish done p16 call
  | Ok good =>
  cases good with
  | false => refusal_exit finish done p16 call
  | true =>
  simp at call

end Layered.Check
