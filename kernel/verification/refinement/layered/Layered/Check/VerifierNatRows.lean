import Layered.Check.FreshEngine
import Layered.Check.VerifierCalls
import Layered.Check.VerifierFrameOperations
import Layered.Check.VerifierLoopDecompP
import Layered.Check.VerifierOpFrameP
import Layered.Check.VerifierSchemaP
import Layered.Stateful.WorkerTypedP

/-! Native verdicts guarantee the presence of the resolved constructors that arithmetic reads. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement

namespace Layered.Check

/-- A constant reached through application nodes and lambda bodies of a checked schema. -/
private inductive SchemaUse (nodes : U32 → Option expr_ast.Node) (n : U32) : U32 → Prop where
  | const {e us} : nodes e = some (.Const n us) → SchemaUse nodes n e
  | fn {e f a} : nodes e = some (.App f a) → SchemaUse nodes n f → SchemaUse nodes n e
  | arg {e f a} : nodes e = some (.App f a) → SchemaUse nodes n a → SchemaUse nodes n e
  | body {e a b} : nodes e = some (.Lam a b) → SchemaUse nodes n b → SchemaUse nodes n e
  | piDom {e a b} : nodes e = some (.Pi a b) → SchemaUse nodes n a → SchemaUse nodes n e
  | piBody {e a b} : nodes e = some (.Pi a b) → SchemaUse nodes n b → SchemaUse nodes n e

private theorem schemaUse_lam_body {node n f a b}
    (lam : node f = some (.Lam a b)) (used : SchemaUse node n f) : SchemaUse node n b := by
  cases used <;> simp_all

private def SchemaDecl (W : Nbe.World) (n : U32) : Form → Prop
  | .infer .full _ e _ => SchemaUse W.node n e → ∃ d, W.decl n = some d
  | .checkValue _ _ e _ => SchemaUse W.node n e → ∃ d, W.decl n = some d
  | _ => True

private theorem schemaUse_const_decl {W : Nbe.World} {n e c us d}
    (hnode : W.node e = some (.Const c us)) (hdecl : W.decl c = some d) (used : SchemaUse W.node n e) :
    ∃ d', W.decl n = some d' := by
  cases used with
  | const h => rw [hnode] at h; cases Option.some.inj h; exact ⟨d, hdecl⟩
  | fn h _ | arg h _ | body h _ | piDom h _ | piBody h _ => rw [hnode] at h; cases h

private theorem schemaUse_app_elim {node : U32 → Option expr_ast.Node} {n e f a}
    (hnode : node e = some (.App f a)) (used : SchemaUse node n e) :
    SchemaUse node n f ∨ SchemaUse node n a := by
  cases used with
  | fn h u => rw [hnode] at h; cases Option.some.inj h; exact .inl u
  | arg h u => rw [hnode] at h; cases Option.some.inj h; exact .inr u
  | const h | body h _ | piDom h _ | piBody h _ => rw [hnode] at h; cases h

private theorem schemaUse_pi_elim {node : U32 → Option expr_ast.Node} {n e a b}
    (hnode : node e = some (.Pi a b)) (used : SchemaUse node n e) :
    SchemaUse node n a ∨ SchemaUse node n b := by
  cases used with
  | piDom h u => rw [hnode] at h; cases Option.some.inj h; exact .inl u
  | piBody h u => rw [hnode] at h; cases Option.some.inj h; exact .inr u
  | const h | fn h _ | arg h _ | body h _ => rw [hnode] at h; cases h

private theorem schemaUse_none_elim {node : U32 → Option expr_ast.Node} {n e nd}
    (hnode : node e = some nd)
    (hnot : (∀ c us, nd ≠ .Const c us) ∧ (∀ f a, nd ≠ .App f a) ∧ (∀ a b, nd ≠ .Lam a b) ∧ (∀ a b, nd ≠ .Pi a b))
    (used : SchemaUse node n e) : False := by
  cases used with
  | const h => rw [hnode] at h; exact hnot.1 _ _ (Option.some.inj h)
  | fn h _ | arg h _ => rw [hnode] at h; exact hnot.2.1 _ _ (Option.some.inj h)
  | body h _ => rw [hnode] at h; exact hnot.2.2.1 _ _ (Option.some.inj h)
  | piDom h _ | piBody h _ => rw [hnode] at h; exact hnot.2.2.2 _ _ (Option.some.inj h)

private theorem schema_decl {W Δ form n} (derivation : Derives W Δ form) :
    SchemaDecl W n form := by
  induction derivation with
  | inferBound h _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | inferFree h _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | inferSort h _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | inferConst h _ hd _ _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact schemaUse_const_decl h hd
  | inferNat h _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | inferStr h _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | letFull h _ _ _ _ _ _ _ _ =>
    exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | inferProj h _ _ _ =>
    cases ‹Grade› with
    | io => trivial
    | full => exact fun u => (schemaUse_none_elim h ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩ u).elim
  | appFullUses h _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 _ _ _ _ =>
    intro u; rcases schemaUse_app_elim h u with uf | ua
    · exact ih1 uf
    · exact ih4 ua
  | appFullAvoids h _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 _ _ _ =>
    intro u; rcases schemaUse_app_elim h u with uf | ua
    · exact ih1 uf
    · exact ih4 ua
  | appFullLamClosed h hlam _ _ _ _ _ _ _ _ _ _ _ _ _ ih4 ih5 _ _ =>
    intro u; rcases schemaUse_app_elim h u with uf | ua
    · exact ih4 (schemaUse_lam_body hlam uf)
    · exact ih5 ua
  | inferAgree _ _ _ ih =>
    cases ‹Grade› with
    | io => trivial
    | full => exact ih
  | lamFull h _ _ _ _ _ _ _ _ _ _ _ ih4 =>
    intro u; exact ih4 (schemaUse_lam_body h u)
  | inferPi h _ _ _ _ _ _ _ ih1 _ _ ih4 _ =>
    cases ‹Grade› with
    | io => trivial
    | full =>
      intro u; rcases schemaUse_pi_elim h u with ua | ub
      · exact ih1 ua
      · exact ih4 ub
  | checkValueBase _ _ _ _ ih1 _ _ _ => exact ih1
  | checkValueLamSame h _ _ _ _ _ _ ih2 => intro u; exact ih2 (schemaUse_lam_body h u)
  | checkValueLamDiff h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => intro u; exact ih (schemaUse_lam_body h u)
  | _ => trivial

private def ResolvedDecl (ev : env.Environment) (ctx : synthetic.Context) (text : String) : Prop :=
  ∃ n d, synthetic.resolve ev ctx (toStr text) = Result.ok (some n) ∧
    lookupDeclInMap ev.decls n = Result.ok (some d)

private theorem reserved_of_resolved {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl} {text : String}
    {k : Option U32} (envOK : EnvOK t ev ctx rows) (resolve : synthetic.resolve ev ctx (toStr text) = Result.ok k)
    (mem : toStr text ∈ reservedTexts) (present : ResolvedDecl ev ctx text) :
    ∀ n, k = some n → (staticWorld t ev ctx kn).ReservedSafe k n := by
  intro n key
  obtain ⟨m, d, head, row⟩ := present
  rw [key] at resolve
  have same := Option.some.inj (Result.ok_injective (head.symm.trans resolve))
  subst m
  have logicalRow : rows n = some d := Result.ok_injective ((envOK.table.map n).symm.trans row)
  have read : ev.get_opt n = .ok (some d) := by rw [env_get_opt_rows envOK.table n, logicalRow]
  refine ⟨key, declInfo d, ?_, envOK.reservedResolved mem head logicalRow⟩
  classical
  unfold staticWorld
  dsimp only
  split
  · rename_i witness
    have same := Option.some.inj (Result.ok_injective (witness.choose_spec.symm.trans read))
    rw [same]
  · rename_i missing
    exact (missing ⟨d, read⟩).elim

private def RawSchemaUse (n : U32) : RawTerm → Prop
  | .const c _ => c = n
  | .app f a => RawSchemaUse n f ∨ RawSchemaUse n a
  | .lam _ b => RawSchemaUse n b
  | .pi a b => RawSchemaUse n a ∨ RawSchemaUse n b
  | _ => False

private theorem rawSchemaUse_of_close {n p : U32} {body : RawTerm} {depth : Nat}
    (used : RawSchemaUse n body) : RawSchemaUse n (body.close p depth) := by
  induction body generalizing depth <;> simp only [RawSchemaUse, RawTerm.close] at *
  case app _ _ ihf iha => exact used.imp (fun h => ihf h) (fun h => iha h)
  case lam _ _ _ ih => exact ih used
  case pi _ _ iha ihb => exact used.imp (fun h => iha h) (fun h => ihb h)
  assumption

private theorem schemaUse_of_raw {nodes : Nat → Option expr_ast.Node} {n e : U32} {r : RawTerm}
    (read : RawTermDenotes nodes e r) (used : RawSchemaUse n r) :
    SchemaUse (fun x => nodes x.val) n e := by
  induction read <;> simp only [RawSchemaUse] at used
  case const cell => cases used; exact .const cell
  case app cell _ _ ihf iha => exact used.elim (fun h => .fn cell (ihf h)) (fun h => .arg cell (iha h))
  case lam cell _ _ _ ihb => exact .body cell (ihb used)
  case pi cell _ _ iha ihb => exact used.elim (fun h => .piDom cell (iha h)) (fun h => .piBody cell (ihb h))

private theorem holds_loop_schema_use (ctx : Slice (U32 × U32)) (n : U32) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
    TermsPrivExt v.en.t v.en.t → InNodes v.en.t pi → InNodes v.en.t r →
    (∀ pair ∈ ctx.val, InNodes v.en.t pair.2) →
    (∃ lhs, RawTermDenotes (termCell v.en.t.scope) l lhs ∧ RawSchemaUse n lhs) →
    ∃ lhs, RawTermDenotes (termCell out.1.en.t.scope) out.2.2.1 lhs ∧ RawSchemaUse n lhs := by
  partial_induct native.Verifier.holds_loop
  intro loop ih v pi l r i out h base hpi hr hctx ⟨lhs, read, used⟩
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
    obtain ⟨domain, hdomain⟩ := base.1.terms.decodes dom hdm
    obtain ⟨typeRaw, typRead⟩ := base.1.terms.decodes pi hpi
    obtain ⟨rhs, rhsRead⟩ := base.1.terms.decodes r hr
    obtain ⟨_, piBuilt⟩ := verifier_pi_term base hdomain typRead c1
    have x1 := piBuilt.growth
    have b1 : TermsPrivExt v1.en.t v1.en.t := TermsPrivExt.of_base x1.1 x1.2.1 x1.2.2.1
    obtain ⟨_, lhsBuilt⟩ := verifier_lam_term b1 (hdomain.mono x1.nodesExt.cells) (read.mono x1.nodesExt.cells) c2
    have x2 := lhsBuilt.growth
    have b2 : TermsPrivExt v2.en.t v2.en.t := TermsPrivExt.of_base x2.1 x2.2.1 x2.2.2.1
    have x12 := x1.trans x2
    obtain ⟨_, rhsBuilt⟩ := verifier_lam_term b2
      (hdomain.mono x12.nodesExt.cells) (rhsRead.mono x12.nodesExt.cells) c3
    have x3 := rhsBuilt.growth
    have b3 : TermsPrivExt v3.en.t v3.en.t := TermsPrivExt.of_base x3.1 x3.2.1 x3.2.2.1
    exact ih _ _ _ _ _ _ h b3 (nodes_mono b1.1 (x2.trans x3) piBuilt.bound) rhsBuilt.bound
      (fun pr hp => nodes_mono base.1 (x12.trans x3) (hctx pr hp))
      ⟨_, lhsBuilt.reads.mono x3.nodesExt.cells, rawSchemaUse_of_close used⟩
  · cases Result.ok_injective h
    exact ⟨lhs, read, used⟩


private theorem holds_schema_row {rows Δ v out ctx ty lhs rhs n}
    (hv : VS rows Δ v) (ht : Live v ty) (hr : Live v rhs)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2)
    (used : ∃ raw, RawTermDenotes (termCell v.en.t.scope) lhs raw ∧ RawSchemaUse n raw) :
    ∃ d, rows n = some d := by
  obtain ⟨raw, read, huse⟩ := used
  have base := hv.base
  have hl := rawTermDenotes_lt base.1.terms.store read
  obtain ⟨built, p, l, r, wrap, cert⟩ := holds_certificate call
  obtain ⟨hb, ext, _⟩ := holds_loop_frame ctx v ty lhs rhs _ _ wrap base ht hl hr domains
  have hen : built.en = {v.en with t := built.en.t} := congrArg (·.en) hb
  obtain ⟨G, state⟩ := hv
  obtain ⟨st, _⟩ := state.terms ext
  rw [← hen] at st
  obtain ⟨G', _, schema⟩ := cert _ _ _ st.inv
  obtain ⟨_, wrapped, wrappedUse⟩ := holds_loop_schema_use ctx n _ _ _ _ _ _ wrap base ht hr domains
    ⟨raw, read, huse⟩
  have checked := schema.2.1 {Δ with locals := G'.locals Δ.context} ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have schemaUse := schemaUse_of_raw wrapped wrappedUse
  obtain ⟨d, row⟩ := schema_decl checked schemaUse
  change (engineWorld built.en).decl n = some d at row
  rw [engineWorld_decl_rows st.envOK.table] at row
  cases hrow : rows n with
  | none => simp [hrow] at row
  | some d' => exact ⟨d', rfl⟩


private def ResolvedNatRows (ev : env.Environment) (ctx : synthetic.Context) : Prop :=
  ResolvedDecl ev ctx "Nat" ∧ ResolvedDecl ev ctx "Nat.zero" ∧ ResolvedDecl ev ctx "Nat.succ"

private def SameNatSlots (v w : native.Verifier) : Prop :=
  w.zero = v.zero ∧ w.succ = v.succ

private theorem SameNatSlots.trans {u v w : native.Verifier}
    (uv : SameNatSlots u v) (vw : SameNatSlots v w) : SameNatSlots u w :=
  ⟨vw.1.trans uv.1, vw.2.trans uv.2⟩

private def SchemaStep (rows : U32 → Option env.Decl) (Δ : Ctx) (v w : native.Verifier) : Prop :=
  Step v w ∧ VS rows Δ w ∧ SameNatSlots v w

private theorem SchemaStep.trans {rows Δ v w u}
    (one : SchemaStep rows Δ v w) (two : SchemaStep rows Δ w u) : SchemaStep rows Δ v u :=
  ⟨one.1.trans two.1, two.2.1, one.2.2.trans two.2.2⟩

private theorem SchemaStep.read {rows Δ v w e raw} (step : SchemaStep rows Δ v w)
    (read : RawTermDenotes (termCell v.en.t.scope) e raw) : RawTermDenotes (termCell w.en.t.scope) e raw :=
  read.mono step.1.ext.nodesExt.cells

private theorem SchemaStep.live {rows Δ v w e} (step : SchemaStep rows Δ v w) (bound : Live v e) :
    Live w e := bound.lift step.1

private theorem schema_c {rows Δ v w n e} (state : VS rows Δ v)
    (call : native.Verifier.c v n = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.const n List.nil) := by
  obtain ⟨eq, built⟩ := verifier_c_term state.base call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.reads⟩

private theorem schema_hole {rows Δ v w p e} (state : VS rows Δ v)
    (call : native.Verifier.hole v = Result.ok ((p, e), w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.free p) := by
  obtain ⟨_, eq, built⟩ := verifier_hole_term state.base call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.reads⟩

private theorem schema_bool {rows Δ v w b e} (state : VS rows Δ v)
    (call : native.Verifier.bool_lit v b = Result.ok (some e, w)) :
    SchemaStep rows Δ v w ∧ Live w e := by
  obtain ⟨_, _, _, _, eq, built⟩ := verifier_bool_lit_term state.base call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.bound⟩

private theorem schema_app {rows Δ v w fn e args fnRaw argsRaw} (state : VS rows Δ v)
    (fnRead : RawTermDenotes (termCell v.en.t.scope) fn fnRaw)
    (argsRead : List.Forall₂ (RawTermDenotes (termCell v.en.t.scope)) args.val argsRaw)
    (call : native.Verifier.app v fn args = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (argsRaw.foldl .app fnRaw) := by
  obtain ⟨eq, built⟩ := verifier_app_term state.base fnRead argsRead call
  obtain ⟨step, good⟩ := built_frame state (congrArg (·.en) eq) built.growth built.u
  exact ⟨⟨step, good, by rw [eq]; exact ⟨rfl, rfl⟩⟩, built.reads⟩

private theorem schema_succ {rows Δ v w arg e argRaw} (state : VS rows Δ v)
    (read : RawTermDenotes (termCell v.en.t.scope) arg argRaw)
    (call : native.Verifier.impl.succ v arg = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.app (.const v.succ List.nil) argRaw) := by
  unfold native.Verifier.impl.succ at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨head, w1⟩, constant, call⟩ := bind_eq_ok call
  obtain ⟨step1, fnRead⟩ := schema_c state constant
  obtain ⟨step2, result⟩ := schema_app step1.2.1 fnRead
    (by exact List.Forall₂.cons (step1.read read) List.Forall₂.nil) call
  exact ⟨step1.trans step2, result⟩

private theorem schema_app2 {rows Δ v w f a b e rawA rawB} (state : VS rows Δ v)
    (ha : RawTermDenotes (termCell v.en.t.scope) a rawA) (hb : RawTermDenotes (termCell v.en.t.scope) b rawB)
    (call : native.Verifier.app2 v f a b = Result.ok (e, w)) :
    SchemaStep rows Δ v w ∧
      RawTermDenotes (termCell w.en.t.scope) e (.app (.app (.const f List.nil) rawA) rawB) := by
  unfold native.Verifier.app2 at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨head, w1⟩, constant, call⟩ := bind_eq_ok call
  obtain ⟨step1, fnRead⟩ := schema_c state constant
  obtain ⟨step2, result⟩ := schema_app step1.2.1 fnRead
    (by exact List.Forall₂.cons (step1.read ha) (List.Forall₂.cons (step1.read hb) List.Forall₂.nil)) call
  exact ⟨step1.trans step2, result⟩

private theorem schema_hold {rows Δ v w ctx ty lhs rhs} (state : VS rows Δ v)
    (ht : Live v ty) (hl : Live v lhs) (hr : Live v rhs)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), w))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2) :
    SchemaStep rows Δ v w := by
  have base := state.base
  obtain ⟨G, st⟩ := state
  obtain ⟨built, p, l, r, G', wrapped, _, growth, hu, next, _, _⟩ :=
    holds_verifier_state st ht hl hr domains call
  obtain ⟨_, _, _, _, _, _, _, hWrap, _, _, tail⟩ := holds_calls call
  have eq : built = {v with en := {v.en with t := built.en.t}} :=
    (holds_loop_frame ctx v ty lhs rhs _ _ wrapped base ht hl hr domains).1
  refine ⟨⟨st.store, st.levels, growth, fun _ => by rw [hu]⟩, ⟨G', next⟩, ?_⟩
  rw [wrapped] at hWrap
  cases Result.ok_injective hWrap
  rcases tail with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rw [eq] <;> exact ⟨rfl, rfl⟩

private theorem schema_read_live {rows Δ v e raw} (state : VS rows Δ v)
    (read : RawTermDenotes (termCell v.en.t.scope) e raw) : Live v e :=
  rawTermDenotes_lt state.store.terms.store read


private theorem schema_base {rows Δ v w op} (state : VS rows Δ v)
    (call : native.Verifier.base v op none = Result.ok (some (), w)) :
    SchemaStep rows Δ v w ∧ ∃ d, rows v.zero = some d := by
  unfold native.Verifier.base native.Verifier.impl.nat native.Verifier.impl.zero at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
  obtain ⟨⟨⟨px, x⟩, w2⟩, hole, call⟩ := bind_eq_ok call
  obtain ⟨⟨zero, w3⟩, buildZero, call⟩ := bind_eq_ok call
  obtain ⟨⟨lhs, w4⟩, buildLhs, call⟩ := bind_eq_ok call
  obtain ⟨p1, natRead⟩ := schema_c state buildNat
  obtain ⟨p2, xRead⟩ := schema_hole p1.2.1 hole
  obtain ⟨p3, zeroRead⟩ := schema_c p2.2.1 buildZero
  obtain ⟨p4, lhsRead⟩ := schema_app2 p3.2.1 (p3.read xRead) zeroRead buildLhs
  have throughApp := p2.trans (p3.trans p4)
  have natLive := schema_read_live p4.2.1 (throughApp.read natRead)
  have xLive := schema_read_live p4.2.1 ((p3.trans p4).read xRead)
  have lhsLive := schema_read_live p4.2.1 lhsRead
  have p5 := schema_hold p4.2.1 natLive lhsLive xLive call (by vlive_slice)
  have zero_ := holds_schema_row p4.2.1 natLive xLive call (by vlive_slice)
    ⟨_, lhsRead, show RawSchemaUse w2.zero (.app (.app (.const op List.nil) (.free px)) (.const w2.zero List.nil))
      from .inr rfl⟩
  exact ⟨(p1.trans throughApp).trans p5, (p1.trans p2).2.2.1 ▸ zero_⟩

private theorem schema_add {rows Δ v w op} (state : VS rows Δ v)
    (call : native.Verifier.add v op = Result.ok (some (), w)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  unfold native.Verifier.add native.Verifier.impl.nat at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
  obtain ⟨⟨o, w2⟩, base, call⟩ := bind_eq_ok call
  cases o with
  | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
  | some yes =>
    obtain ⟨⟨⟨px, x⟩, w3⟩, holeX, call⟩ := bind_eq_ok call
    obtain ⟨⟨⟨py, y⟩, w4⟩, holeY, call⟩ := bind_eq_ok call
    obtain ⟨⟨sy, w5⟩, buildSy, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, w6⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨xy, w7⟩, buildXy, call⟩ := bind_eq_ok call
    obtain ⟨⟨rhs, w8⟩, buildRhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨o1, w9⟩, check, call⟩ := bind_eq_ok call
    cases o1 with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some yes1 =>
      cases yes
      cases yes1
      obtain ⟨p1, natRead⟩ := schema_c state buildNat
      obtain ⟨p2, zero_⟩ := schema_base p1.2.1 base
      obtain ⟨p3, xRead⟩ := schema_hole p2.2.1 holeX
      obtain ⟨p4, yRead⟩ := schema_hole p3.2.1 holeY
      obtain ⟨p5, syRead⟩ := schema_succ p4.2.1 yRead buildSy
      obtain ⟨p6, lhsRead⟩ := schema_app2 p5.2.1 ((p4.trans p5).read xRead) syRead buildLhs
      obtain ⟨p7, xyRead⟩ := schema_app2 p6.2.1 ((p4.trans (p5.trans p6)).read xRead)
        ((p5.trans p6).read yRead) buildXy
      obtain ⟨p8, rhsRead⟩ := schema_succ p7.2.1 xyRead buildRhs
      have throughHoles := p2.trans (p3.trans p4)
      have throughApps := p5.trans (p6.trans (p7.trans p8))
      have natLive := schema_read_live p8.2.1 ((throughHoles.trans throughApps).read natRead)
      have rhsLive := schema_read_live p8.2.1 rhsRead
      have succ_ := holds_schema_row p8.2.1 natLive rhsLive check (by vlive_slice)
        ⟨_, (p7.trans p8).read lhsRead, show RawSchemaUse w4.succ
          (.app (.app (.const op List.nil) (.free px)) (.app (.const w4.succ List.nil) (.free py))) from .inr (.inl rfl)⟩
      exact ⟨p1.2.2.1 ▸ zero_, (p1.trans throughHoles).2.2.2 ▸ succ_⟩


private theorem schema_sub {rows Δ v w op closure} (state : VS rows Δ v)
    (call : native.Verifier.sub v op closure = Result.ok (some (), w)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  unfold native.Verifier.sub native.Verifier.impl.nat native.Verifier.impl.zero at call
  simp only [lift, bind_ok] at call
  obtain ⟨pred, _, call⟩ := bind_eq_ok call
  cases pred with
  | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
  | some pred =>
    obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
    obtain ⟨⟨zero, w2⟩, buildZero, call⟩ := bind_eq_ok call
    obtain ⟨⟨p, w3⟩, buildPred, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, w4⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨o, w5⟩, checkZero, call⟩ := bind_eq_ok call
    cases o with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some yes =>
      obtain ⟨⟨⟨py, y⟩, w6⟩, holeY, call⟩ := bind_eq_ok call
      obtain ⟨⟨sy, w7⟩, buildSy, call⟩ := bind_eq_ok call
      obtain ⟨⟨lhs', w8⟩, buildLhs', call⟩ := bind_eq_ok call
      obtain ⟨⟨o1, w9⟩, checkSucc, call⟩ := bind_eq_ok call
      cases o1 with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
      | some yes1 =>
        cases yes
        cases yes1
        obtain ⟨p1, natRead⟩ := schema_c state buildNat
        obtain ⟨p2, zeroRead⟩ := schema_c p1.2.1 buildZero
        obtain ⟨p3, predRead⟩ := schema_c p2.2.1 buildPred
        obtain ⟨p4, lhsRead⟩ := schema_app p3.2.1 predRead
          (by exact List.Forall₂.cons (p3.read zeroRead) List.Forall₂.nil) buildLhs
        have natLive := schema_read_live p4.2.1 ((p2.trans (p3.trans p4)).read natRead)
        have lhsLive := schema_read_live p4.2.1 lhsRead
        have zeroLive := schema_read_live p4.2.1 ((p3.trans p4).read zeroRead)
        have zero_ := holds_schema_row p4.2.1 natLive zeroLive checkZero (by vlive_slice)
          ⟨_, lhsRead, show RawSchemaUse w1.zero (.app (.const pred List.nil) (.const w1.zero List.nil)) from .inr rfl⟩
        have p5 := schema_hold p4.2.1 natLive lhsLive zeroLive checkZero (by vlive_slice)
        obtain ⟨p6, yRead⟩ := schema_hole p5.2.1 holeY
        obtain ⟨p7, syRead⟩ := schema_succ p6.2.1 yRead buildSy
        have throughSucc := p4.trans (p5.trans (p6.trans p7))
        obtain ⟨p8, lhsRead'⟩ := schema_app p7.2.1 (throughSucc.read predRead)
          (by exact List.Forall₂.cons syRead List.Forall₂.nil) buildLhs'
        have natLive' := (p5.trans (p6.trans (p7.trans p8))).live natLive
        have yLive := schema_read_live p8.2.1 ((p7.trans p8).read yRead)
        have succ_ := holds_schema_row p8.2.1 natLive' yLive checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w6.succ
            (.app (.const pred List.nil) (.app (.const w6.succ List.nil) (.free py))) from .inr (.inl rfl)⟩
        have throughHole := (p1.trans (p2.trans p3)).trans (p4.trans (p5.trans p6))
        exact ⟨p1.2.2.1 ▸ zero_, throughHole.2.2.2 ▸ succ_⟩


private theorem bool_prefix {rows Δ v w1 w2 w3 w4 w5 nat ty yes no zero b} (state : VS rows Δ v)
    (buildNat : native.Verifier.impl.nat v = Result.ok (nat, w1))
    (buildType : native.Verifier.c w1 b = Result.ok (ty, w2))
    (buildYes : native.Verifier.bool_lit w2 true = Result.ok (some yes, w3))
    (buildNo : native.Verifier.bool_lit w3 false = Result.ok (some no, w4))
    (buildZero : native.Verifier.impl.zero w4 = Result.ok (zero, w5)) :
    SchemaStep rows Δ v w5 ∧ Live w5 nat ∧ Live w5 ty ∧ Live w5 yes ∧ Live w5 no ∧
      RawTermDenotes (termCell w5.en.t.scope) zero (.const v.zero List.nil) := by
  obtain ⟨p1, natRead⟩ := schema_c state buildNat
  obtain ⟨p2, tyRead⟩ := schema_c p1.2.1 buildType
  obtain ⟨p3, yesLive⟩ := schema_bool p2.2.1 buildYes
  obtain ⟨p4, noLive⟩ := schema_bool p3.2.1 buildNo
  obtain ⟨p5, zeroRead⟩ := schema_c p4.2.1 buildZero
  have p345 := p3.trans (p4.trans p5)
  have throughBooleans := p1.trans (p2.trans (p3.trans p4))
  exact ⟨throughBooleans.trans p5, schema_read_live p5.2.1 ((p2.trans p345).read natRead),
    schema_read_live p5.2.1 (p345.read tyRead), (p4.trans p5).live yesLive, p5.live noLive,
    throughBooleans.2.2.1 ▸ zeroRead⟩

private theorem schema_beq_or_ble {rows Δ v w op} (state : VS rows Δ v)
    (call : native.Verifier.beq v op = Result.ok (some (), w) ∨
      native.Verifier.ble v op = Result.ok (some (), w)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rcases call with call | call <;>
    (first | unfold native.Verifier.beq at call | unfold native.Verifier.ble at call) <;>
    simp only [lift, bind_ok] at call
  all_goals
    obtain ⟨⟨nat, w1⟩, buildNat, call⟩ := bind_eq_ok call
    obtain ⟨b, _, call⟩ := bind_eq_ok call
    cases b
    · exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    rename_i b
    obtain ⟨⟨ty, w2⟩, buildType, call⟩ := bind_eq_ok call
    obtain ⟨⟨yes, w3⟩, buildYes, call⟩ := bind_eq_ok call
    cases yes
    · exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨no, w4⟩, buildNo, call⟩ := bind_eq_ok call
    cases no
    · exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    obtain ⟨⟨zero, w5⟩, buildZero, call⟩ := bind_eq_ok call
    obtain ⟨start, natLive, tyLive, yesLive, noLive, zeroRead⟩ :=
      bool_prefix state buildNat buildType buildYes buildNo buildZero
  · obtain ⟨⟨lhs, w6⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨okZero, w7⟩, checkZero, call⟩ := bind_eq_ok call
    cases okZero with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some good =>
      obtain ⟨⟨⟨py, y⟩, w8⟩, holeY, call⟩ := bind_eq_ok call
      obtain ⟨⟨sy, w9⟩, buildSy, call⟩ := bind_eq_ok call
      obtain ⟨⟨lhs', w10⟩, buildLhs', call⟩ := bind_eq_ok call
      obtain ⟨⟨okSucc, w11⟩, checkSucc, call⟩ := bind_eq_ok call
      cases okSucc with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
      | some good' =>
        cases good
        cases good'
        obtain ⟨p6, lhsRead⟩ := schema_app2 start.2.1 zeroRead zeroRead buildLhs
        have lhsLive := schema_read_live p6.2.1 lhsRead
        have p7 := schema_hold p6.2.1 (p6.live tyLive) lhsLive (p6.live yesLive) checkZero (by vlive_slice)
        obtain ⟨p8, yRead⟩ := schema_hole p7.2.1 holeY
        obtain ⟨p9, syRead⟩ := schema_succ p8.2.1 yRead buildSy
        have throughHole := p6.trans (p7.trans p8)
        have throughSucc := throughHole.trans p9
        obtain ⟨p10, lhsRead'⟩ := schema_app2 p9.2.1 (throughSucc.read zeroRead) syRead buildLhs'
        have steps := throughSucc.trans p10
        have natLive' := steps.live natLive
        have tyLive' := steps.live tyLive
        have noLive' := steps.live noLive
        refine ⟨holds_schema_row p10.2.1 tyLive' noLive' checkSucc (by vlive_slice)
          ⟨_, lhsRead', .inl (.inr rfl)⟩, ?_⟩
        have succ_ := holds_schema_row p10.2.1 tyLive' noLive' checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w8.succ
            (.app (.app (.const op List.nil) (.const v.zero List.nil)) (.app (.const w8.succ List.nil) (.free py)))
            from .inr (.inl rfl)⟩
        exact (start.trans throughHole).2.2.2 ▸ succ_
  · obtain ⟨⟨⟨py, y⟩, w6⟩, holeY, call⟩ := bind_eq_ok call
    obtain ⟨⟨lhs, w7⟩, buildLhs, call⟩ := bind_eq_ok call
    obtain ⟨⟨okZero, w8⟩, checkZero, call⟩ := bind_eq_ok call
    cases okZero with
    | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
    | some good =>
      obtain ⟨⟨⟨px, x⟩, w9⟩, holeX, call⟩ := bind_eq_ok call
      obtain ⟨⟨sx, w10⟩, buildSx, call⟩ := bind_eq_ok call
      obtain ⟨⟨lhs', w11⟩, buildLhs', call⟩ := bind_eq_ok call
      obtain ⟨⟨okSucc, w12⟩, checkSucc, call⟩ := bind_eq_ok call
      cases okSucc with
      | none => exact nomatch (Prod.mk.inj (Result.ok_injective call)).1
      | some good' =>
        cases good
        cases good'
        obtain ⟨p6, yRead⟩ := schema_hole start.2.1 holeY
        obtain ⟨p7, lhsRead⟩ := schema_app2 p6.2.1 (p6.read zeroRead) yRead buildLhs
        have throughLhs := p6.trans p7
        have natLive' := throughLhs.live natLive
        have lhsLive := schema_read_live p7.2.1 lhsRead
        have p8 := schema_hold p7.2.1 (throughLhs.live tyLive) lhsLive (throughLhs.live yesLive) checkZero (by vlive_slice)
        obtain ⟨p9, xRead⟩ := schema_hole p8.2.1 holeX
        obtain ⟨p10, sxRead⟩ := schema_succ p9.2.1 xRead buildSx
        have throughHole := throughLhs.trans (p8.trans p9)
        have throughSucc := throughHole.trans p10
        obtain ⟨p11, lhsRead'⟩ := schema_app2 p10.2.1 sxRead (throughSucc.read zeroRead) buildLhs'
        have steps := throughSucc.trans p11
        have natLive'' := steps.live natLive
        have tyLive' := steps.live tyLive
        have noLive' := steps.live noLive
        refine ⟨holds_schema_row p11.2.1 tyLive' noLive' checkSucc (by vlive_slice) ⟨_, lhsRead', .inr rfl⟩, ?_⟩
        have succ_ := holds_schema_row p11.2.1 tyLive' noLive' checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w9.succ
            (.app (.app (.const op List.nil) (.app (.const w9.succ List.nil) (.free px))) (.const v.zero List.nil))
            from .inl (.inr (.inl rfl))⟩
        exact (start.trans throughHole).2.2.2 ▸ succ_


private theorem base_checks_nat_rows {rows Δ v out opName ev closure op deps} (state : VS rows Δ v)
    (depsCall : native.Op.dependencies op = Result.ok deps) (empty : ¬ (0#usize : Usize) < Slice.len deps)
    (call : native.Verifier.op v op opName ev closure = Result.ok (some (), out)) :
    (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  cases op with
  | Add => exact schema_add state call
  | Sub => exact schema_sub state call
  | Beq => exact schema_beq_or_ble state (.inl call)
  | Ble => exact schema_beq_or_ble state (.inr call)
  | _ =>
    cases Result.ok_injective depsCall
    exact (empty (by decide)).elim

private theorem verdictLookup_mem_true {vs : NativeVerdicts} {n : U32}
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 vs n = .ok (some true)) :
    (n, true) ∈ vs.contents.entries := by
  have hget := hashmap_get (B := core.borrow.Borrow.Blanket U32) (f := id)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    core.cmp.EqU32 U32.Insts.CoreHashHash (fun _ => rfl) U32.Insts.CoreHashHash
    lawfulEq_u32 vs n
  have hopt := Result.ok_injective (hget.symm.trans h)
  rw [Option.map_eq_some_iff] at hopt
  obtain ⟨⟨k, v⟩, hf, hv⟩ := hopt
  have hmem := List.mem_of_find?_eq_some hf
  have hk : k = n := by simpa using List.find?_some hf
  subst hk hv
  exact hmem

private theorem rawTermDenotes_det {nodes : Nat → Option expr_ast.Node} {e : U32} {r₁ r₂ : RawTerm}
    (h1 : RawTermDenotes nodes e r₁) (h2 : RawTermDenotes nodes e r₂) : r₁ = r₂ := by
  induction h1 generalizing r₂ with
  | bound hc => cases h2 with | bound hc' => rw [hc] at hc'; cases hc'; rfl | _ => simp_all
  | free hc => cases h2 with | free hc' => rw [hc] at hc'; cases hc'; rfl | _ => simp_all
  | sort hc => cases h2 with | sort hc' => rw [hc] at hc'; cases hc'; rfl | _ => simp_all
  | const hc => cases h2 with | const hc' => rw [hc] at hc'; cases hc'; rfl | _ => simp_all
  | natLit hc => cases h2 with | natLit hc' => rw [hc] at hc'; cases hc'; rfl | _ => simp_all
  | strLit hc => cases h2 with | strLit hc' => rw [hc] at hc'; cases hc'; rfl | _ => simp_all
  | app hc _ _ ih1 ih2 => cases h2 with | app hc' a b => rw [hc] at hc'; cases hc'; rw [ih1 a, ih2 b] | _ => simp_all
  | lam hc _ _ ih1 ih2 => cases h2 with | lam hc' a b => rw [hc] at hc'; cases hc'; rw [ih1 a, ih2 b] | _ => simp_all
  | pi hc _ _ ih1 ih2 => cases h2 with | pi hc' a b => rw [hc] at hc'; cases hc'; rw [ih1 a, ih2 b] | _ => simp_all
  | letE hc _ _ _ ih1 ih2 ih3 => cases h2 with | letE hc' a b c => rw [hc] at hc'; cases hc'; rw [ih1 a, ih2 b, ih3 c] | _ => simp_all
  | proj hc _ ih => cases h2 with | proj hc' a => rw [hc] at hc'; cases hc'; rw [ih a] | _ => simp_all

private theorem holds_loop_pi_schema_use (ctx : Slice (U32 × U32)) (n : U32) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
    TermsPrivExt v.en.t v.en.t → InNodes v.en.t l → InNodes v.en.t r →
    (∀ pair ∈ ctx.val, InNodes v.en.t pair.2) →
    ((∃ raw, RawTermDenotes (termCell v.en.t.scope) pi raw ∧ RawSchemaUse n raw) ∨
      (InNodes v.en.t pi ∧ ∃ j, j < i.val ∧ ∃ pr, ctx.val[j]? = some pr ∧
        ∃ dom, RawTermDenotes (termCell v.en.t.scope) pr.2 dom ∧ RawSchemaUse n dom)) →
    ∃ raw, RawTermDenotes (termCell out.1.en.t.scope) out.2.1 raw ∧ RawSchemaUse n raw := by
  partial_induct native.Verifier.holds_loop
  intro loop ih v pi l r i out h base hl hr hctx hstart
  dsimp only at h
  split at h
  · rename_i hpos
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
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
    obtain ⟨domain, hdomain⟩ := base.1.terms.decodes dom hdm
    have hpi : InNodes v.en.t pi := by
      rcases hstart with ⟨raw, hread, _⟩ | ⟨hpi, _⟩
      · exact rawTermDenotes_lt base.1.terms.store hread
      · exact hpi
    obtain ⟨typeRaw, typRead⟩ := base.1.terms.decodes pi hpi
    obtain ⟨lhsRaw, lhsRead⟩ := base.1.terms.decodes l hl
    obtain ⟨rhsRaw, rhsRead⟩ := base.1.terms.decodes r hr
    obtain ⟨_, piBuilt⟩ := verifier_pi_term base hdomain typRead c1
    have x1 := piBuilt.growth
    have b1 : TermsPrivExt v1.en.t v1.en.t := TermsPrivExt.of_base x1.1 x1.2.1 x1.2.2.1
    obtain ⟨_, lhsBuilt⟩ := verifier_lam_term b1 (hdomain.mono x1.nodesExt.cells) (lhsRead.mono x1.nodesExt.cells) c2
    have x2 := lhsBuilt.growth
    have b2 : TermsPrivExt v2.en.t v2.en.t := TermsPrivExt.of_base x2.1 x2.2.1 x2.2.2.1
    have x12 := x1.trans x2
    obtain ⟨_, rhsBuilt⟩ := verifier_lam_term b2
      (hdomain.mono x12.nodesExt.cells) (rhsRead.mono x12.nodesExt.cells) c3
    have x3 := rhsBuilt.growth
    have b3 : TermsPrivExt v3.en.t v3.en.t := TermsPrivExt.of_base x3.1 x3.2.1 x3.2.2.1
    have x23 := x2.trans x3
    have x123 := x12.trans x3
    have hi1Val : i1.val + 1 = i.val := by
      have hi1Eq : i1 = Usize.wrapping_sub i 1#usize := (Result.ok_injective hi1).symm
      have hiPos : (1#usize).bv ≤ i.bv := by
        change 1 ≤ i.val
        have : 0 < i.val := hpos
        omega
      have hval : i1.val = i.val - 1 := by
        rw [hi1Eq]
        simp only [Usize.wrapping_sub, UScalar.wrapping_sub, UScalar.val]
        exact BitVec.toNat_sub_of_le hiPos
      have : 0 < i.val := hpos
      omega
    have hnext : (∃ raw, RawTermDenotes (termCell v3.en.t.scope) pi1 raw ∧ RawSchemaUse n raw) ∨
        (InNodes v3.en.t pi1 ∧ ∃ j, j < i1.val ∧ ∃ pr, ctx.val[j]? = some pr ∧
          ∃ dom', RawTermDenotes (termCell v3.en.t.scope) pr.2 dom' ∧ RawSchemaUse n dom') := by
      rcases hstart with ⟨raw, hread, huse⟩ | ⟨_, j, hj, pr, hget, dom', hdomRead, hdomUse⟩
      · have heq := rawTermDenotes_det hread typRead; subst heq
        exact .inl ⟨_, piBuilt.reads.mono x23.nodesExt.cells, .inr (rawSchemaUse_of_close huse)⟩
      · by_cases hjEq : j = i1.val
        · subst hjEq
          have hpairEq : pr = (y, dom) := Option.some.inj (hget.symm.trans (Layered.Terms.slice_index_usize_val hd))
          subst hpairEq
          have heq := rawTermDenotes_det hdomRead hdomain; subst heq
          exact .inl ⟨_, piBuilt.reads.mono x23.nodesExt.cells, .inl hdomUse⟩
        · exact .inr ⟨nodes_mono b1.1 x23 piBuilt.bound, j, by omega, pr, hget, dom',
            hdomRead.mono x123.nodesExt.cells, hdomUse⟩
    exact ih _ _ _ _ _ _ h b3 (nodes_mono b2.1 x3 lhsBuilt.bound) rhsBuilt.bound
      (fun pr hp => nodes_mono base.1 x123 (hctx pr hp)) hnext
  · rename_i hneg
    cases Result.ok_injective h
    rcases hstart with h1 | ⟨_, j, hj, _⟩
    · exact h1
    · exfalso; have : ¬ (0 < i.val) := hneg; omega

private theorem holds_schema_ty_rowP {rows Δ v out ctx ty lhs rhs n} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (hl : Live v lhs) (hr : Live v rhs)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = Result.ok ((some (), out), rest))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2)
    (used : (∃ raw, RawTermDenotes (termCell v.en.t.scope) ty raw ∧ RawSchemaUse n raw) ∨
      (Live v ty ∧ ∃ j, j < ctx.val.length ∧ ∃ pr, ctx.val[j]? = some pr ∧
        ∃ dom, RawTermDenotes (termCell v.en.t.scope) pr.2 dom ∧ RawSchemaUse n dom)) :
    ∃ d, rows n = some d := by
  have base := hv.base
  have ht : Live v ty := by
    rcases used with ⟨raw, read, _⟩ | ⟨ht, _⟩
    · exact rawTermDenotes_lt base.1.terms.store read
    · exact ht
  obtain ⟨entered, p, l, r, level, checkedType, checkedLhs, afterWrap, afterType, afterLhs,
    wrapRun, typedRun, _, _, _⟩ := nativeHolds_positive_callsP call
  have wrap := verifier_holds_loop_srcP hv.store hv.levels legal wrapRun
  obtain ⟨_, cutWrap⟩ := body_prefix _ _ wrapRun
  have legalWrap := allReplies_suffix (cutWrap ▸ legal)
  obtain ⟨hb, ext, _⟩ := holds_loop_frame ctx v ty lhs rhs _ _ wrap base ht hl hr domains
  have hen : entered.en = {v.en with t := entered.en.t} := congrArg (·.en) hb
  obtain ⟨G, state⟩ := hv
  obtain ⟨st, _⟩ := state.terms ext
  rw [← hen] at st
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at typedRun
  obtain ⟨⟨rt, ent⟩, _, telRun, verdictRun⟩ := body_bind_ok typedRun
  obtain ⟨G₁, hp1, htelOut, -⟩ := Layered.Stateful.workerTelescope_soundP st.inv legalWrap telRun
  have hrt : rt = .Ok level := by
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_0.eq_body] at verdictRun
    cases rt with
    | Ok b =>
      obtain ⟨finish, _⟩ := body_lift_ok verdictRun
      obtain ⟨eq1, _⟩ := Prod.mk.inj (Result.ok_injective finish)
      cases eq1; rfl
    | Err _ =>
      obtain ⟨_, _, verdictRun⟩ := body_bind_lift_ok verdictRun
      obtain ⟨wanted, _, verdictRun⟩ := body_bind_lift_ok verdictRun
      by_cases hw : core.option.Option.is_some wanted = true
      · replace verdictRun := (body_dite_pos hw).symm.trans verdictRun
        obtain ⟨finish, _⟩ := body_lift_ok verdictRun
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
      · replace verdictRun := (body_dite_neg hw).symm.trans verdictRun
        obtain ⟨_, _, _, verdictRun⟩ := body_bind_ok verdictRun
        obtain ⟨localCtx, _, verdictRun⟩ := body_bind_lift_ok verdictRun
        rcases localCtx with ⟨none | val, back⟩
        · obtain ⟨_, _, _, verdictRun⟩ := body_bind_ok verdictRun
          obtain ⟨finish, _⟩ := body_lift_ok verdictRun
          cases Result.ok_injective finish
        · obtain ⟨_, _, verdictRun⟩ := body_bind_lift_ok verdictRun
          obtain ⟨_, _, _, verdictRun⟩ := body_bind_ok verdictRun
          obtain ⟨finish, _⟩ := body_lift_ok verdictRun
          cases Result.ok_injective finish
  obtain ⟨τ, _, _, hinfEv, _⟩ := htelOut level hrt
  have hallow := evalOrigin_allows_of_env (W := natFree (engineWorld entered.en)) (Δ := Δ)
    (H := G.handles) (e := p) (by rw [st.inv.cache.substRootsOrigin.1]; trivial)
  have hinf := ScopedEvidence.replay hp1.inv.frame.scopeEntry hinfEv hallow
    {Δ with locals := G₁.locals Δ.context} ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlenEq : (Slice.len ctx).val = ctx.val.length := by simp [Slice.len]
  obtain ⟨_, wrapped, wrappedUse⟩ := holds_loop_pi_schema_use ctx n _ _ _ _ _ _ wrap base hl hr domains
    (by simpa [Live, InNodes, hlenEq] using used)
  have schemaUse := schemaUse_of_raw wrapped wrappedUse
  obtain ⟨d, row⟩ := schema_decl hinf schemaUse
  change (engineWorld entered.en).decl n = some d at row
  rw [engineWorld_decl_rows st.envOK.table] at row
  cases hrow : rows n with
  | none => simp [hrow] at row
  | some d' => exact ⟨d', rfl⟩

private theorem holds_schema_rowP {rows Δ v out ctx ty lhs rhs n} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (ht : Live v ty) (hr : Live v rhs)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = Result.ok ((some (), out), rest))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2)
    (used : ∃ raw, RawTermDenotes (termCell v.en.t.scope) lhs raw ∧ RawSchemaUse n raw) :
    ∃ d, rows n = some d := by
  obtain ⟨raw, read, huse⟩ := used
  have base := hv.base
  have hl := rawTermDenotes_lt base.1.terms.store read
  obtain ⟨entered, p, l, r, level, checkedType, checkedLhs, afterWrap, afterType, afterLhs,
    wrapRun, typedRun, lhsRun, _, _⟩ := nativeHolds_positive_callsP call
  have wrap := verifier_holds_loop_srcP hv.store hv.levels legal wrapRun
  obtain ⟨_, cutWrap⟩ := body_prefix _ _ wrapRun
  have legalWrap := allReplies_suffix (cutWrap ▸ legal)
  obtain ⟨hb, ext, _⟩ := holds_loop_frame ctx v ty lhs rhs _ _ wrap base ht hl hr domains
  have hen : entered.en = {v.en with t := entered.en.t} := congrArg (·.en) hb
  obtain ⟨G, state⟩ := hv
  obtain ⟨st, _⟩ := state.terms ext
  rw [← hen] at st
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at typedRun
  obtain ⟨⟨rt, ent⟩, _, telRun, verdictRun⟩ := body_bind_ok typedRun
  obtain ⟨G₁, hp1, -, -⟩ := Layered.Stateful.workerTelescope_soundP st.inv legalWrap telRun
  have hrt : rt = .Ok level ∧ checkedType = ent := by
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_0.eq_body] at verdictRun
    cases rt with
    | Ok b =>
      obtain ⟨finish, _⟩ := body_lift_ok verdictRun
      obtain ⟨eq1, eq2⟩ := Prod.mk.inj (Result.ok_injective finish)
      cases eq1
      exact ⟨rfl, eq2.symm⟩
    | Err _ =>
      obtain ⟨_, _, verdictRun⟩ := body_bind_lift_ok verdictRun
      obtain ⟨wanted, _, verdictRun⟩ := body_bind_lift_ok verdictRun
      by_cases hw : core.option.Option.is_some wanted = true
      · replace verdictRun := (body_dite_pos hw).symm.trans verdictRun
        obtain ⟨finish, _⟩ := body_lift_ok verdictRun
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
      · replace verdictRun := (body_dite_neg hw).symm.trans verdictRun
        obtain ⟨_, _, _, verdictRun⟩ := body_bind_ok verdictRun
        obtain ⟨localCtx, _, verdictRun⟩ := body_bind_lift_ok verdictRun
        rcases localCtx with ⟨none | val, back⟩
        · obtain ⟨_, _, _, verdictRun⟩ := body_bind_ok verdictRun
          obtain ⟨finish, _⟩ := body_lift_ok verdictRun
          cases Result.ok_injective finish
        · obtain ⟨_, _, verdictRun⟩ := body_bind_lift_ok verdictRun
          obtain ⟨_, _, _, verdictRun⟩ := body_bind_ok verdictRun
          obtain ⟨finish, _⟩ := body_lift_ok verdictRun
          cases Result.ok_injective finish
  obtain ⟨rfl, rfl⟩ := hrt
  obtain ⟨_, cutTy⟩ := body_prefix _ _ typedRun
  have legalTy := allReplies_suffix (cutTy ▸ legalWrap)
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at lhsRun
  obtain ⟨⟨rv, env3⟩, _, cvRun, valVerdict⟩ := body_bind_ok lhsRun
  obtain ⟨G₂, hp2, hcvOut, -⟩ := Layered.Stateful.workerCheckValue_soundP hp1.inv legalTy cvRun
  have hrv : rv = .Ok true ∧ checkedLhs = env3 := by
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L021_0.eq_body] at valVerdict
    cases rv with
    | Ok b =>
      obtain ⟨finish, _⟩ := body_lift_ok valVerdict
      obtain ⟨eq1, eq2⟩ := Prod.mk.inj (Result.ok_injective finish)
      cases eq1
      exact ⟨rfl, eq2.symm⟩
    | Err _ =>
      obtain ⟨_, _, valVerdict⟩ := body_bind_lift_ok valVerdict
      obtain ⟨wanted, _, valVerdict⟩ := body_bind_lift_ok valVerdict
      by_cases hw : core.option.Option.is_some wanted = true
      · replace valVerdict := (body_dite_pos hw).symm.trans valVerdict
        obtain ⟨finish, _⟩ := body_lift_ok valVerdict
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
      · replace valVerdict := (body_dite_neg hw).symm.trans valVerdict
        obtain ⟨_, _, _, valVerdict⟩ := body_bind_ok valVerdict
        obtain ⟨localCtx, _, valVerdict⟩ := body_bind_lift_ok valVerdict
        rcases localCtx with ⟨none | val, back⟩
        · obtain ⟨_, _, _, valVerdict⟩ := body_bind_ok valVerdict
          obtain ⟨finish, _⟩ := body_lift_ok valVerdict
          cases Result.ok_injective finish
        · obtain ⟨_, _, valVerdict⟩ := body_bind_lift_ok valVerdict
          obtain ⟨_, _, _, valVerdict⟩ := body_bind_ok valVerdict
          obtain ⟨finish, _⟩ := body_lift_ok valVerdict
          cases Result.ok_injective finish
  obtain ⟨rfl, rfl⟩ := hrv
  have checked := ScopedEvidence.replay hp2.inv.frame.scopeEntry (hcvOut rfl) rfl
    {Δ with locals := G₂.locals Δ.context} ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, wrapped, wrappedUse⟩ := holds_loop_schema_use ctx n _ _ _ _ _ _ wrap base ht hr domains
    ⟨raw, read, huse⟩
  have schemaUse := schemaUse_of_raw wrapped wrappedUse
  obtain ⟨d, row⟩ := schema_decl checked schemaUse
  change (engineWorld entered.en).decl n = some d at row
  rw [engineWorld_decl_rows st.envOK.table] at row
  cases hrow : rows n with
  | none => simp [hrow] at row
  | some d' => exact ⟨d', rfl⟩

private theorem schema_holdP {rows Δ v w ctx ty lhs rhs} {o : Option InputId}
    {q rest : Cursor pureSignature} (state : VS rows Δ v)
    (ht : Live v ty) (hl : Live v lhs) (hr : Live v rhs)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = Result.ok ((some (), w), rest))
    (domains : ∀ pair ∈ ctx.val, Live v pair.2) :
    SchemaStep rows Δ v w := by
  obtain ⟨step, hvs⟩ := verifier_holds_frameP state ht hl hr domains legal call
  obtain ⟨entered, _, _, _, _, _, _, _, _, _, wrapRun, _, _, hwEq, _⟩ :=
    nativeHolds_positive_callsP call
  have wrap := verifier_holds_loop_srcP state.store state.levels legal wrapRun
  obtain ⟨hb, _, _⟩ := holds_loop_frame ctx v ty lhs rhs _ _ wrap state.base ht hl hr domains
  dsimp only at hb
  exact ⟨step, hvs rfl, by rw [hwEq, hb]; exact ⟨rfl, rfl⟩⟩

private theorem schema_cP {rows Δ v w n e} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.c v n).eval
      (Twin.Body.Kernel.native.Verifier.c v n).entry q = Result.ok ((e, w), rest)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.const n List.nil) := by
  rw [Twin.Body.Kernel.native.Verifier.c.eq_body] at call
  have src : native.Verifier.c v n = Result.ok (e, w) := by
    unfold native.Verifier.c
    obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
    obtain ⟨⟨i, t⟩, _, hc, call⟩ := body_bind_ok call
    have hcEq := Leap.Host.Transfer.term.Terms.constant_src state.store.terms.store state.levels.mem
      legal hc
    rw [hs, bind_ok, hcEq, bind_ok]
    exact (body_lift_ok call).1
  exact schema_c state src

private theorem schema_natP {rows Δ v w e} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.impl.nat v).eval
      (Twin.Body.Kernel.native.Verifier.impl.nat v).entry q = Result.ok ((e, w), rest)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.const v.nat List.nil) := by
  rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at call
  exact schema_cP state legal call

private theorem schema_zeroP {rows Δ v w e} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.impl.zero v).eval
      (Twin.Body.Kernel.native.Verifier.impl.zero v).entry q = Result.ok ((e, w), rest)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.const v.zero List.nil) := by
  rw [Twin.Body.Kernel.native.Verifier.impl.zero.eq_body] at call
  exact schema_cP state legal call

private theorem schema_holeP {rows Δ v w p e} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = Result.ok (((p, e), w), rest)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.free p) := by
  rw [Twin.Body.Kernel.native.Verifier.hole.eq_body] at call
  have src : native.Verifier.hole v = Result.ok ((p, e), w) := by
    unfold native.Verifier.hole
    obtain ⟨i, hi, call⟩ := body_bind_lift_ok call
    obtain ⟨⟨i1, t⟩, _, hn, call⟩ := body_bind_ok call
    have hnEq := Leap.Host.Transfer.term.Terms.node_src state.store.terms.store state.levels.mem
      legal hn
    rw [hi, bind_ok, hnEq, bind_ok]
    exact (body_lift_ok call).1
  exact schema_hole state src

private theorem schema_boolP {rows Δ v w b e} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.bool_lit v b).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v b).entry q = Result.ok ((some e, w), rest)) :
    SchemaStep rows Δ v w ∧ Live w e := by
  rw [Twin.Body.Kernel.native.Verifier.bool_lit.eq_body] at call
  generalize hopt : v.boolean = bopt at call
  cases bopt with
  | none =>
    obtain ⟨fin, _⟩ := body_lift_ok call
    exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some val =>
    obtain ⟨b0, no, yes⟩ := val
    cases b with
    | true =>
      replace call := (body_dite_pos rfl).symm.trans call
      obtain ⟨⟨i, w1⟩, _, hc, call⟩ := body_bind_ok call
      obtain ⟨fin, _⟩ := body_lift_ok call
      obtain ⟨hie, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      cases hie
      obtain ⟨step, read⟩ := schema_cP state legal hc
      exact ⟨step, schema_read_live step.2.1 read⟩
    | false =>
      replace call := (body_dite_neg (by decide)).symm.trans call
      obtain ⟨⟨i, w1⟩, _, hc, call⟩ := body_bind_ok call
      obtain ⟨fin, _⟩ := body_lift_ok call
      obtain ⟨hie, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      cases hie
      obtain ⟨step, read⟩ := schema_cP state legal hc
      exact ⟨step, schema_read_live step.2.1 read⟩

private theorem schema_appP {rows Δ v w fn e args fnRaw argsRaw}
    {o : Option InputId} {q rest : Cursor pureSignature} (state : VS rows Δ v)
    (fnRead : RawTermDenotes (termCell v.en.t.scope) fn fnRaw)
    (argsRead : List.Forall₂ (RawTermDenotes (termCell v.en.t.scope)) args.val argsRaw)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.app v fn args).eval
      (Twin.Body.Kernel.native.Verifier.app v fn args).entry q = Result.ok ((e, w), rest)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (argsRaw.foldl .app fnRaw) := by
  rw [Twin.Body.Kernel.native.Verifier.app.eq_body] at call
  have src : native.Verifier.app v fn args = Result.ok (e, w) := by
    unfold native.Verifier.app
    obtain ⟨⟨i, t⟩, _, ha, call⟩ := body_bind_ok call
    have haEq := Leap.Host.Transfer.term.Terms.apps_src state.store.terms.store state.levels.mem legal ha
    rw [haEq, bind_ok]
    exact (body_lift_ok call).1
  exact schema_app state fnRead argsRead src

private theorem schema_succP {rows Δ v w arg e argRaw}
    {o : Option InputId} {q rest : Cursor pureSignature} (state : VS rows Δ v)
    (read : RawTermDenotes (termCell v.en.t.scope) arg argRaw)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.impl.succ v arg).eval
      (Twin.Body.Kernel.native.Verifier.impl.succ v arg).entry q = Result.ok ((e, w), rest)) :
    SchemaStep rows Δ v w ∧ RawTermDenotes (termCell w.en.t.scope) e (.app (.const v.succ List.nil) argRaw) := by
  rw [Twin.Body.Kernel.native.Verifier.impl.succ.eq_body] at call
  obtain ⟨⟨head, w1⟩, _, constant, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ constant
  have legal1 := allReplies_suffix (cut ▸ legal)
  obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
  simp only [lift] at hs
  obtain ⟨step1, fnRead⟩ := schema_cP state legal constant
  have hsVal : s.val = [arg] := by
    have hEq := Result.ok_injective hs
    subst hEq
    rfl
  obtain ⟨step2, result⟩ := schema_appP step1.2.1 fnRead
    (by rw [hsVal]; exact List.Forall₂.cons (step1.read read) List.Forall₂.nil) legal1 call
  exact ⟨step1.trans step2, result⟩

private theorem schema_app2P {rows Δ v w f a b e rawA rawB}
    {o : Option InputId} {q rest : Cursor pureSignature} (state : VS rows Δ v)
    (ha : RawTermDenotes (termCell v.en.t.scope) a rawA)
    (hb : RawTermDenotes (termCell v.en.t.scope) b rawB)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.app2 v f a b).eval
      (Twin.Body.Kernel.native.Verifier.app2 v f a b).entry q = Result.ok ((e, w), rest)) :
    SchemaStep rows Δ v w ∧
      RawTermDenotes (termCell w.en.t.scope) e (.app (.app (.const f List.nil) rawA) rawB) := by
  rw [Twin.Body.Kernel.native.Verifier.app2.eq_body] at call
  obtain ⟨⟨head, w1⟩, _, constant, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ constant
  have legal1 := allReplies_suffix (cut ▸ legal)
  obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
  simp only [lift] at hs
  obtain ⟨step1, fnRead⟩ := schema_cP state legal constant
  have hsVal : s.val = [a, b] := by
    have hEq := Result.ok_injective hs
    subst hEq
    rfl
  obtain ⟨step2, result⟩ := schema_appP step1.2.1 fnRead
    (by rw [hsVal]; exact List.Forall₂.cons (step1.read ha) (List.Forall₂.cons (step1.read hb) List.Forall₂.nil))
    legal1 call
  exact ⟨step1.trans step2, result⟩

private theorem schema_baseP {rows Δ v w op} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.base v op none).eval
      (Twin.Body.Kernel.native.Verifier.base v op none).entry q = Result.ok ((some (), w), rest)) :
    SchemaStep rows Δ v w ∧ ∃ d, rows v.zero = some d := by
  rw [Twin.Body.Kernel.native.Verifier.base.eq_body] at call
  obtain ⟨⟨nat, w1⟩, _, buildNat, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ buildNat; have legal1 := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨⟨px, x⟩, w2⟩, _, hole, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ hole; have legal2 := allReplies_suffix (cut ▸ legal1)
  obtain ⟨⟨zero, w3⟩, _, buildZero, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ buildZero; have legal3 := allReplies_suffix (cut ▸ legal2)
  obtain ⟨⟨lhs, w4⟩, _, buildLhs, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs; have legal4 := allReplies_suffix (cut ▸ legal3)
  obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
  simp only [lift] at hs
  have hsEq := Result.ok_injective hs
  subst hsEq
  obtain ⟨p1, natRead⟩ := schema_natP state legal buildNat
  obtain ⟨p2, xRead⟩ := schema_holeP p1.2.1 legal1 hole
  obtain ⟨p3, zeroRead⟩ := schema_zeroP p2.2.1 legal2 buildZero
  obtain ⟨p4, lhsRead⟩ := schema_app2P p3.2.1 (p3.read xRead) zeroRead legal3 buildLhs
  have throughApp := p2.trans (p3.trans p4)
  have natLive := schema_read_live p4.2.1 (throughApp.read natRead)
  have xLive := schema_read_live p4.2.1 ((p3.trans p4).read xRead)
  have lhsLive := schema_read_live p4.2.1 lhsRead
  have p5 := schema_holdP p4.2.1 natLive lhsLive xLive legal4 call (by vlive_slice)
  have zero_ := holds_schema_rowP p4.2.1 natLive xLive legal4 call (by vlive_slice)
    ⟨_, lhsRead, show RawSchemaUse w2.zero (.app (.app (.const op List.nil) (.free px)) (.const w2.zero List.nil))
      from .inr rfl⟩
  exact ⟨(p1.trans throughApp).trans p5, (p1.trans p2).2.2.1 ▸ zero_⟩

private theorem schema_addP {rows Δ v w op} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.add v op).eval
      (Twin.Body.Kernel.native.Verifier.add v op).entry q = Result.ok ((some (), w), rest)) :
    (∃ d, rows v.nat = some d) ∧ (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rw [Twin.Body.Kernel.native.Verifier.add.eq_body] at call
  obtain ⟨⟨nat, w1⟩, _, buildNat, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ buildNat; have legal1 := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨opt0, w2⟩, _, base, call⟩ := body_bind_ok call
  obtain ⟨_, cut⟩ := body_prefix _ _ base; have legal2 := allReplies_suffix (cut ▸ legal1)
  cases opt0 with
  | none =>
    obtain ⟨fin, _⟩ := body_lift_ok call
    exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some yes =>
    cases yes
    obtain ⟨⟨⟨px, x⟩, w3⟩, _, holeX, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ holeX; have legal3 := allReplies_suffix (cut ▸ legal2)
    obtain ⟨⟨⟨py, y⟩, w4⟩, _, holeY, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ holeY; have legal4 := allReplies_suffix (cut ▸ legal3)
    obtain ⟨⟨sy, w5⟩, _, buildSy, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildSy; have legal5 := allReplies_suffix (cut ▸ legal4)
    obtain ⟨⟨lhs, w6⟩, _, buildLhs, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs; have legal6 := allReplies_suffix (cut ▸ legal5)
    obtain ⟨⟨xy, w7⟩, _, buildXy, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildXy; have legal7 := allReplies_suffix (cut ▸ legal6)
    obtain ⟨⟨rhs, w8⟩, _, buildRhs, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildRhs; have legal8 := allReplies_suffix (cut ▸ legal7)
    obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
    simp only [lift] at hs
    have hsEq := Result.ok_injective hs
    subst hsEq
    obtain ⟨⟨opt1, w9⟩, _, check, call⟩ := body_bind_ok call
    cases opt1 with
    | none =>
      obtain ⟨fin, _⟩ := body_lift_ok call
      exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
    | some yes1 =>
      cases yes1
      obtain ⟨p1, natRead⟩ := schema_natP state legal buildNat
      obtain ⟨p2, zero_⟩ := schema_baseP p1.2.1 legal1 base
      obtain ⟨p3, xRead⟩ := schema_holeP p2.2.1 legal2 holeX
      obtain ⟨p4, yRead⟩ := schema_holeP p3.2.1 legal3 holeY
      obtain ⟨p5, syRead⟩ := schema_succP p4.2.1 yRead legal4 buildSy
      obtain ⟨p6, lhsRead⟩ := schema_app2P p5.2.1 ((p4.trans p5).read xRead) syRead legal5 buildLhs
      obtain ⟨p7, xyRead⟩ := schema_app2P p6.2.1 ((p4.trans (p5.trans p6)).read xRead)
        ((p5.trans p6).read yRead) legal6 buildXy
      obtain ⟨p8, rhsRead⟩ := schema_succP p7.2.1 xyRead legal7 buildRhs
      have throughHoles := p2.trans (p3.trans p4)
      have throughApps := p5.trans (p6.trans (p7.trans p8))
      have natLive := schema_read_live p8.2.1 ((throughHoles.trans throughApps).read natRead)
      have rhsLive := schema_read_live p8.2.1 rhsRead
      have lhsLive := schema_read_live p8.2.1 ((p7.trans p8).read lhsRead)
      have nat_ := holds_schema_ty_rowP p8.2.1 lhsLive rhsLive legal8 check (by vlive_slice)
        (.inl ⟨_, (throughHoles.trans throughApps).read natRead, rfl⟩)
      have succ_ := holds_schema_rowP p8.2.1 natLive rhsLive legal8 check (by vlive_slice)
        ⟨_, (p7.trans p8).read lhsRead, show RawSchemaUse w4.succ
          (.app (.app (.const op List.nil) (.free px)) (.app (.const w4.succ List.nil) (.free py))) from .inr (.inl rfl)⟩
      exact ⟨nat_, p1.2.2.1 ▸ zero_, (p1.trans throughHoles).2.2.2 ▸ succ_⟩

private theorem schema_subP {rows Δ v w op closure} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.sub v op closure).eval
      (Twin.Body.Kernel.native.Verifier.sub v op closure).entry q = Result.ok ((some (), w), rest)) :
    (∃ d, rows v.nat = some d) ∧ (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rw [Twin.Body.Kernel.native.Verifier.sub.eq_body] at call
  obtain ⟨pred, _, call⟩ := body_bind_lift_ok call
  cases pred with
  | none =>
    obtain ⟨fin, _⟩ := body_lift_ok call
    exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some pred =>
    obtain ⟨⟨nat, w1⟩, _, buildNat, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildNat; have legal1 := allReplies_suffix (cut ▸ legal)
    obtain ⟨⟨zero, w2⟩, _, buildZero, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildZero; have legal2 := allReplies_suffix (cut ▸ legal1)
    obtain ⟨⟨p, w3⟩, _, buildPred, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildPred; have legal3 := allReplies_suffix (cut ▸ legal2)
    obtain ⟨s0, hs0, call⟩ := body_bind_lift_ok call
    simp only [lift] at hs0; have hs0Eq := Result.ok_injective hs0; subst hs0Eq
    obtain ⟨⟨lhs, w4⟩, _, buildLhs, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs; have legal4 := allReplies_suffix (cut ▸ legal3)
    obtain ⟨s1, hs1, call⟩ := body_bind_lift_ok call
    simp only [lift] at hs1; have hs1Eq := Result.ok_injective hs1; subst hs1Eq
    obtain ⟨⟨opt0, w5⟩, _, checkZero, call⟩ := body_bind_ok call
    obtain ⟨_, cut⟩ := body_prefix _ _ checkZero; have legal5 := allReplies_suffix (cut ▸ legal4)
    cases opt0 with
    | none =>
      obtain ⟨fin, _⟩ := body_lift_ok call
      exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
    | some yes =>
      cases yes
      obtain ⟨⟨⟨py, y⟩, w6⟩, _, holeY, call⟩ := body_bind_ok call
      obtain ⟨_, cut⟩ := body_prefix _ _ holeY; have legal6 := allReplies_suffix (cut ▸ legal5)
      obtain ⟨⟨sy, w7⟩, _, buildSy, call⟩ := body_bind_ok call
      obtain ⟨_, cut⟩ := body_prefix _ _ buildSy; have legal7 := allReplies_suffix (cut ▸ legal6)
      obtain ⟨s2, hs2, call⟩ := body_bind_lift_ok call
      simp only [lift] at hs2; have hs2Eq := Result.ok_injective hs2; subst hs2Eq
      obtain ⟨⟨lhs', w8⟩, _, buildLhs', call⟩ := body_bind_ok call
      obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs'; have legal8 := allReplies_suffix (cut ▸ legal7)
      obtain ⟨s3, hs3, call⟩ := body_bind_lift_ok call
      simp only [lift] at hs3; have hs3Eq := Result.ok_injective hs3; subst hs3Eq
      obtain ⟨⟨opt1, w9⟩, _, checkSucc, call⟩ := body_bind_ok call
      cases opt1 with
      | none =>
        obtain ⟨fin, _⟩ := body_lift_ok call
        exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
      | some yes1 =>
        cases yes1
        obtain ⟨p1, natRead⟩ := schema_natP state legal buildNat
        obtain ⟨p2, zeroRead⟩ := schema_zeroP p1.2.1 legal1 buildZero
        obtain ⟨p3, predRead⟩ := schema_cP p2.2.1 legal2 buildPred
        obtain ⟨p4, lhsRead⟩ := schema_appP p3.2.1 predRead
          (by exact List.Forall₂.cons (p3.read zeroRead) List.Forall₂.nil) legal3 buildLhs
        have natLive := schema_read_live p4.2.1 ((p2.trans (p3.trans p4)).read natRead)
        have lhsLive := schema_read_live p4.2.1 lhsRead
        have zeroLive := schema_read_live p4.2.1 ((p3.trans p4).read zeroRead)
        have nat_ := holds_schema_ty_rowP p4.2.1 lhsLive zeroLive legal4 checkZero (by vlive_slice)
          (.inl ⟨_, (p2.trans (p3.trans p4)).read natRead, rfl⟩)
        have zero_ := holds_schema_rowP p4.2.1 natLive zeroLive legal4 checkZero (by vlive_slice)
          ⟨_, lhsRead, show RawSchemaUse w1.zero (.app (.const pred List.nil) (.const w1.zero List.nil)) from .inr rfl⟩
        have p5 := schema_holdP p4.2.1 natLive lhsLive zeroLive legal4 checkZero (by vlive_slice)
        obtain ⟨p6, yRead⟩ := schema_holeP p5.2.1 legal5 holeY
        obtain ⟨p7, syRead⟩ := schema_succP p6.2.1 yRead legal6 buildSy
        have throughSucc := p4.trans (p5.trans (p6.trans p7))
        obtain ⟨p8, lhsRead'⟩ := schema_appP p7.2.1 (throughSucc.read predRead)
          (by exact List.Forall₂.cons syRead List.Forall₂.nil) legal7 buildLhs'
        have natLive' := (p5.trans (p6.trans (p7.trans p8))).live natLive
        have yLive := schema_read_live p8.2.1 ((p7.trans p8).read yRead)
        have succ_ := holds_schema_rowP p8.2.1 natLive' yLive legal8 checkSucc (by vlive_slice)
          ⟨_, lhsRead', show RawSchemaUse w6.succ
            (.app (.const pred List.nil) (.app (.const w6.succ List.nil) (.free py))) from .inr (.inl rfl)⟩
        have throughHole := (p1.trans (p2.trans p3)).trans (p4.trans (p5.trans p6))
        exact ⟨nat_, p1.2.2.1 ▸ zero_, throughHole.2.2.2 ▸ succ_⟩

private theorem bool_prefixP {rows Δ v w1 w2 w3 w4 w5 nat ty yes no zero b}
    {o : Option InputId} {q q1 q2 q3 q4 q5 : Cursor pureSignature} (state : VS rows Δ v)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (buildNat : (Twin.Body.Kernel.native.Verifier.impl.nat v).eval
      (Twin.Body.Kernel.native.Verifier.impl.nat v).entry q = Result.ok ((nat, w1), q1))
    (buildType : (Twin.Body.Kernel.native.Verifier.c w1 b).eval
      (Twin.Body.Kernel.native.Verifier.c w1 b).entry q1 = Result.ok ((ty, w2), q2))
    (buildYes : (Twin.Body.Kernel.native.Verifier.bool_lit w2 true).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit w2 true).entry q2 = Result.ok ((some yes, w3), q3))
    (buildNo : (Twin.Body.Kernel.native.Verifier.bool_lit w3 false).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit w3 false).entry q3 = Result.ok ((some no, w4), q4))
    (buildZero : (Twin.Body.Kernel.native.Verifier.impl.zero w4).eval
      (Twin.Body.Kernel.native.Verifier.impl.zero w4).entry q4 = Result.ok ((zero, w5), q5)) :
    SchemaStep rows Δ v w5 ∧ Live w5 nat ∧ Live w5 ty ∧ Live w5 yes ∧ Live w5 no ∧
      RawTermDenotes (termCell w5.en.t.scope) nat (.const v.nat List.nil) ∧
      RawTermDenotes (termCell w5.en.t.scope) zero (.const v.zero List.nil) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) q5 := by
  obtain ⟨_, cut1⟩ := body_prefix _ _ buildNat; have legal1 := allReplies_suffix (cut1 ▸ legal)
  obtain ⟨_, cut2⟩ := body_prefix _ _ buildType; have legal2 := allReplies_suffix (cut2 ▸ legal1)
  obtain ⟨_, cut3⟩ := body_prefix _ _ buildYes; have legal3 := allReplies_suffix (cut3 ▸ legal2)
  obtain ⟨_, cut4⟩ := body_prefix _ _ buildNo; have legal4 := allReplies_suffix (cut4 ▸ legal3)
  obtain ⟨_, cut5⟩ := body_prefix _ _ buildZero; have legal5 := allReplies_suffix (cut5 ▸ legal4)
  obtain ⟨p1, natRead⟩ := schema_natP state legal buildNat
  obtain ⟨p2, tyRead⟩ := schema_cP p1.2.1 legal1 buildType
  obtain ⟨p3, yesLive⟩ := schema_boolP p2.2.1 legal2 buildYes
  obtain ⟨p4, noLive⟩ := schema_boolP p3.2.1 legal3 buildNo
  obtain ⟨p5, zeroRead⟩ := schema_zeroP p4.2.1 legal4 buildZero
  have p345 := p3.trans (p4.trans p5)
  have throughBooleans := p1.trans (p2.trans (p3.trans p4))
  exact ⟨throughBooleans.trans p5, schema_read_live p5.2.1 ((p2.trans p345).read natRead),
    schema_read_live p5.2.1 (p345.read tyRead), (p4.trans p5).live yesLive, p5.live noLive,
    (p2.trans p345).read natRead, throughBooleans.2.2.1 ▸ zeroRead, legal5⟩

private theorem schema_beqP {rows Δ v w op} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.beq v op).eval
        (Twin.Body.Kernel.native.Verifier.beq v op).entry q = Result.ok ((some (), w), rest)) :
    (∃ d, rows v.nat = some d) ∧ (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rw [Twin.Body.Kernel.native.Verifier.beq.eq_body] at call
  obtain ⟨⟨nat, w1⟩, _, buildNat, call⟩ := body_bind_ok call
  obtain ⟨b, _, call⟩ := body_bind_lift_ok call
  cases b with
  | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some b =>
    obtain ⟨⟨ty, w2⟩, _, buildType, call⟩ := body_bind_ok call
    obtain ⟨⟨yes, w3⟩, _, buildYes, call⟩ := body_bind_ok call
    cases yes with
    | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
    | some yes =>
      obtain ⟨⟨no, w4⟩, _, buildNo, call⟩ := body_bind_ok call
      cases no with
      | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
      | some no =>
        obtain ⟨⟨zero, w5⟩, _, buildZero, call⟩ := body_bind_ok call
        obtain ⟨start, natLive, tyLive, yesLive, noLive, natRead, zeroRead, legal5⟩ :=
          bool_prefixP state legal buildNat buildType buildYes buildNo buildZero
        obtain ⟨⟨lhs, w6⟩, _, buildLhs, call⟩ := body_bind_ok call
        obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs; have legal6 := allReplies_suffix (cut ▸ legal5)
        obtain ⟨s0, hs0, call⟩ := body_bind_lift_ok call
        simp only [lift] at hs0; have hs0Eq := Result.ok_injective hs0; subst hs0Eq
        obtain ⟨⟨okZero, w7⟩, _, checkZero, call⟩ := body_bind_ok call
        obtain ⟨_, cut⟩ := body_prefix _ _ checkZero; have legal7 := allReplies_suffix (cut ▸ legal6)
        cases okZero with
        | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
        | some good =>
          cases good
          obtain ⟨⟨⟨py, y⟩, w8⟩, _, holeY, call⟩ := body_bind_ok call
          obtain ⟨_, cut⟩ := body_prefix _ _ holeY; have legal8 := allReplies_suffix (cut ▸ legal7)
          obtain ⟨⟨sy, w9⟩, _, buildSy, call⟩ := body_bind_ok call
          obtain ⟨_, cut⟩ := body_prefix _ _ buildSy; have legal9 := allReplies_suffix (cut ▸ legal8)
          obtain ⟨⟨lhs', w10⟩, _, buildLhs', call⟩ := body_bind_ok call
          obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs'; have legal10 := allReplies_suffix (cut ▸ legal9)
          obtain ⟨s1, hs1, call⟩ := body_bind_lift_ok call
          simp only [lift] at hs1; have hs1Eq := Result.ok_injective hs1; subst hs1Eq
          obtain ⟨⟨okSucc, w11⟩, _, checkSucc, call⟩ := body_bind_ok call
          cases okSucc with
          | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
          | some good' =>
            cases good'
            obtain ⟨p6, lhsRead⟩ := schema_app2P start.2.1 zeroRead zeroRead legal5 buildLhs
            have lhsLive := schema_read_live p6.2.1 lhsRead
            have p7 := schema_holdP p6.2.1 (p6.live tyLive) lhsLive (p6.live yesLive) legal6 checkZero (by vlive_slice)
            obtain ⟨p8, yRead⟩ := schema_holeP p7.2.1 legal7 holeY
            obtain ⟨p9, syRead⟩ := schema_succP p8.2.1 yRead legal8 buildSy
            have throughHole := p6.trans (p7.trans p8)
            have throughSucc := throughHole.trans p9
            obtain ⟨p10, lhsRead'⟩ := schema_app2P p9.2.1 (throughSucc.read zeroRead) syRead legal9 buildLhs'
            have steps := throughSucc.trans p10
            have natLive' := steps.live natLive
            have tyLive' := steps.live tyLive
            have noLive' := steps.live noLive
            have lhsLive' := schema_read_live p10.2.1 lhsRead'
            have nat_ := holds_schema_ty_rowP p10.2.1 lhsLive' noLive' legal10 checkSucc (by vlive_slice)
              (.inr ⟨tyLive', 0, by simp [Std.Array.to_slice, Array.make], (py, nat),
                by simp [Std.Array.to_slice, Array.make], _, steps.read natRead, rfl⟩)
            refine ⟨nat_, holds_schema_rowP p10.2.1 tyLive' noLive' legal10 checkSucc (by vlive_slice)
              ⟨_, lhsRead', .inl (.inr rfl)⟩, ?_⟩
            have succ_ := holds_schema_rowP p10.2.1 tyLive' noLive' legal10 checkSucc (by vlive_slice)
              ⟨_, lhsRead', show RawSchemaUse w8.succ
                (.app (.app (.const op List.nil) (.const v.zero List.nil)) (.app (.const w8.succ List.nil) (.free py)))
                from .inr (.inl rfl)⟩
            exact (start.trans throughHole).2.2.2 ▸ succ_

private theorem schema_bleP {rows Δ v w op} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.ble v op).eval
        (Twin.Body.Kernel.native.Verifier.ble v op).entry q = Result.ok ((some (), w), rest)) :
    (∃ d, rows v.nat = some d) ∧ (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rw [Twin.Body.Kernel.native.Verifier.ble.eq_body] at call
  obtain ⟨⟨nat, w1⟩, _, buildNat, call⟩ := body_bind_ok call
  obtain ⟨b, _, call⟩ := body_bind_lift_ok call
  cases b with
  | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some b =>
    obtain ⟨⟨ty, w2⟩, _, buildType, call⟩ := body_bind_ok call
    obtain ⟨⟨yes, w3⟩, _, buildYes, call⟩ := body_bind_ok call
    cases yes with
    | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
    | some yes =>
      obtain ⟨⟨no, w4⟩, _, buildNo, call⟩ := body_bind_ok call
      cases no with
      | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
      | some no =>
        obtain ⟨⟨zero, w5⟩, _, buildZero, call⟩ := body_bind_ok call
        obtain ⟨start, natLive, tyLive, yesLive, noLive, natRead, zeroRead, legal5⟩ :=
          bool_prefixP state legal buildNat buildType buildYes buildNo buildZero
        obtain ⟨⟨⟨py, y⟩, w6⟩, _, holeY, call⟩ := body_bind_ok call
        obtain ⟨_, cut⟩ := body_prefix _ _ holeY; have legal6 := allReplies_suffix (cut ▸ legal5)
        obtain ⟨⟨lhs, w7⟩, _, buildLhs, call⟩ := body_bind_ok call
        obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs; have legal7 := allReplies_suffix (cut ▸ legal6)
        obtain ⟨s0, hs0, call⟩ := body_bind_lift_ok call
        simp only [lift] at hs0; have hs0Eq := Result.ok_injective hs0; subst hs0Eq
        obtain ⟨⟨okZero, w8⟩, _, checkZero, call⟩ := body_bind_ok call
        obtain ⟨_, cut⟩ := body_prefix _ _ checkZero; have legal8 := allReplies_suffix (cut ▸ legal7)
        cases okZero with
        | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
        | some good =>
          cases good
          obtain ⟨⟨⟨px, x⟩, w9⟩, _, holeX, call⟩ := body_bind_ok call
          obtain ⟨_, cut⟩ := body_prefix _ _ holeX; have legal9 := allReplies_suffix (cut ▸ legal8)
          obtain ⟨⟨sx, w10⟩, _, buildSx, call⟩ := body_bind_ok call
          obtain ⟨_, cut⟩ := body_prefix _ _ buildSx; have legal10 := allReplies_suffix (cut ▸ legal9)
          obtain ⟨⟨lhs', w11⟩, _, buildLhs', call⟩ := body_bind_ok call
          obtain ⟨_, cut⟩ := body_prefix _ _ buildLhs'; have legal11 := allReplies_suffix (cut ▸ legal10)
          obtain ⟨s1, hs1, call⟩ := body_bind_lift_ok call
          simp only [lift] at hs1; have hs1Eq := Result.ok_injective hs1; subst hs1Eq
          obtain ⟨⟨okSucc, w12⟩, _, checkSucc, call⟩ := body_bind_ok call
          cases okSucc with
          | none => obtain ⟨fin, _⟩ := body_lift_ok call; exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
          | some good' =>
            cases good'
            obtain ⟨p6, yRead⟩ := schema_holeP start.2.1 legal5 holeY
            obtain ⟨p7, lhsRead⟩ := schema_app2P p6.2.1 (p6.read zeroRead) yRead legal6 buildLhs
            have throughLhs := p6.trans p7
            have natLive' := throughLhs.live natLive
            have lhsLive := schema_read_live p7.2.1 lhsRead
            have p8 := schema_holdP p7.2.1 (throughLhs.live tyLive) lhsLive (throughLhs.live yesLive) legal7 checkZero (by vlive_slice)
            obtain ⟨p9, xRead⟩ := schema_holeP p8.2.1 legal8 holeX
            obtain ⟨p10, sxRead⟩ := schema_succP p9.2.1 xRead legal9 buildSx
            have throughHole := throughLhs.trans (p8.trans p9)
            have throughSucc := throughHole.trans p10
            obtain ⟨p11, lhsRead'⟩ := schema_app2P p10.2.1 sxRead (throughSucc.read zeroRead) legal10 buildLhs'
            have steps := throughSucc.trans p11
            have natLive'' := steps.live natLive
            have tyLive' := steps.live tyLive
            have noLive' := steps.live noLive
            have lhsLive' := schema_read_live p11.2.1 lhsRead'
            have nat_ := holds_schema_ty_rowP p11.2.1 lhsLive' noLive' legal11 checkSucc (by vlive_slice)
              (.inr ⟨tyLive', 0, by simp [Std.Array.to_slice, Array.make], (px, nat),
                by simp [Std.Array.to_slice, Array.make], _, steps.read natRead, rfl⟩)
            refine ⟨nat_, holds_schema_rowP p11.2.1 tyLive' noLive' legal11 checkSucc (by vlive_slice) ⟨_, lhsRead', .inr rfl⟩, ?_⟩
            have succ_ := holds_schema_rowP p11.2.1 tyLive' noLive' legal11 checkSucc (by vlive_slice)
              ⟨_, lhsRead', show RawSchemaUse w9.succ
                (.app (.app (.const op List.nil) (.app (.const w9.succ List.nil) (.free px))) (.const v.zero List.nil))
                from .inl (.inr (.inl rfl))⟩
            exact (start.trans throughHole).2.2.2 ▸ succ_

private theorem base_checks_nat_rowsP {rows Δ v out opName ev closure op deps}
    {o : Option InputId} {q rest : Cursor pureSignature} (state : VS rows Δ v)
    (depsCall : native.Op.dependencies op = Result.ok deps) (empty : ¬ (0#usize : Usize) < Slice.len deps)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.op v op opName ev closure).eval
      (Twin.Body.Kernel.native.Verifier.op v op opName ev closure).entry q = Result.ok ((some (), out), rest)) :
    (∃ d, rows v.nat = some d) ∧ (∃ d, rows v.zero = some d) ∧ (∃ d, rows v.succ = some d) := by
  rw [Twin.Body.Kernel.native.Verifier.op.eq_body] at call
  cases op with
  | Add => exact schema_addP state legal call
  | Sub => exact schema_subP state legal call
  | Beq => exact schema_beqP state legal call
  | Ble => exact schema_bleP state legal call
  | _ =>
    cases Result.ok_injective depsCall
    exact (empty (by decide)).elim

private abbrev NatVerifierIn := Twin.Body.Kernel.native.authorized.In
private abbrev NatVerifierOut := Twin.Body.Kernel.native.authorized.Out

private def natRowsSpec (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (owner : Option InputId) :
    ∀ i, NatVerifierIn i → Cursor pureSignature → NatVerifierOut i → Cursor pureSignature → Prop
  | ⟨0, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    StoreOK p.1.u.levels p.1.scope → LevelArenaWF p.1.u.levels → InstOK p.1 →
    EnvOK p.1 ev ctx rows →
    (∀ m, (m, true) ∈ p.2.2.2.1.contents.entries → ResolvedNatRows ev ctx) →
    AllReplies (LegalReply pureClosures owner) q → out.1 = true →
    ResolvedNatRows ev ctx
  | ⟨1, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    StoreOK p.1.u.levels p.1.scope → LevelArenaWF p.1.u.levels → InstOK p.1 →
    EnvOK p.1 ev ctx rows →
    (∀ m, (m, true) ∈ p.2.2.2.1.contents.entries → ResolvedNatRows ev ctx) →
    AllReplies (LegalReply pureClosures owner) q → out.1 = true →
    ResolvedNatRows ev ctx
  | ⟨2, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx → p.2.2.2.2.2.2.2.2 = 0#usize →
    native.Op.dependencies p.2.2.2.2.2.1 = .ok p.2.2.2.2.2.2.2.1 →
    StoreOK p.1.u.levels p.1.scope → LevelArenaWF p.1.u.levels → InstOK p.1 →
    EnvOK p.1 ev ctx rows →
    (∀ m, (m, true) ∈ p.2.2.2.1.contents.entries → ResolvedNatRows ev ctx) →
    AllReplies (LegalReply pureClosures owner) q →
    (∃ t' vs', out = .inr (true, t', vs')) →
    ResolvedNatRows ev ctx
  | ⟨_ + 3, h⟩, _, _, _, _ => absurd h (by omega)

private theorem natRowsSpec_arm0 {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {owner : Option InputId}
    (x : NatVerifierIn ⟨0, by decide⟩)
    (calls : ∀ j : Fin 3, NatVerifierIn j → Cursor pureSignature → Result (NatVerifierOut j × Cursor pureSignature))
    (ih : ∀ (j : Fin 3) (y : NatVerifierIn j) (q₁ : Cursor pureSignature) (o₁ : NatVerifierOut j) (r₁ : Cursor pureSignature),
      calls j y q₁ = Result.ok (o₁, r₁) → natRowsSpec ev ctx rows owner j y q₁ o₁ r₁)
    (q : Cursor pureSignature) (out : NatVerifierOut ⟨0, by decide⟩) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.native.authorized.members ⟨0, by decide⟩ x).evalWith calls
      (Twin.Body.Kernel.native.authorized.members ⟨0, by decide⟩ x).entry q = Result.ok (out, rest)) :
    natRowsSpec ev ctx rows owner ⟨0, by decide⟩ x q out rest := by
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at x
  rcases x with ⟨t, ev', ctx', vs, n⟩
  intro hev hctx store levels inst envOK prior legal yes
  dsimp only at hev hctx store levels inst envOK prior yes ⊢
  subst ev' ctx'
  change (Twin.Body.Kernel.native.authorized.member (t, ev, ctx, vs, n)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.native.authorized.member at run
  dsimp only at run
  obtain ⟨cached, found, run⟩ := bind_lift_ok run
  cases cached with
  | some b =>
    obtain ⟨returned, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective returned
    dsimp only at yes
    subst b
    exact prior n (verdictLookup_mem_true found)
  | none =>
    dsimp only at run
    obtain ⟨⟨b, t₁, vs₁⟩, mid, checked, ins⟩ := MBody.evalWith_bind_ok run
    obtain ⟨insRes, _⟩ := MBody.evalWith_lift_ok ins
    obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok insRes
    cases Result.ok_injective done
    dsimp only at yes
    exact (ih (1 : Fin 3) (t, ev, ctx, vs, n) q (b, t₁, vs₁) mid
      (MBody.evalWith_call_ok checked)) rfl rfl store levels inst envOK prior legal yes

private theorem natRowsSpec_arm1 {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {owner : Option InputId}
    (x : NatVerifierIn ⟨1, by decide⟩)
    (calls : ∀ j : Fin 3, NatVerifierIn j → Cursor pureSignature → Result (NatVerifierOut j × Cursor pureSignature))
    (ih : ∀ (j : Fin 3) (y : NatVerifierIn j) (q₁ : Cursor pureSignature) (o₁ : NatVerifierOut j) (r₁ : Cursor pureSignature),
      calls j y q₁ = Result.ok (o₁, r₁) → natRowsSpec ev ctx rows owner j y q₁ o₁ r₁)
    (q : Cursor pureSignature) (out : NatVerifierOut ⟨1, by decide⟩) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.native.authorized.members ⟨1, by decide⟩ x).evalWith calls
      (Twin.Body.Kernel.native.authorized.members ⟨1, by decide⟩ x).entry q = Result.ok (out, rest)) :
    natRowsSpec ev ctx rows owner ⟨1, by decide⟩ x q out rest := by
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at x
  rcases x with ⟨t, ev', ctx', vs, n⟩
  intro hev hctx store levels inst envOK prior legal yes
  dsimp only at hev hctx store levels inst envOK prior yes ⊢
  subst ev' ctx'
  change (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.native.verify.member at run
  dsimp only at run
  have refuse {q₀ : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (false, t, vs))).evalWith calls
        (MBody.lift (Result.ok (false, t, vs))).entry q₀ = .ok (out, rest)) : False := by
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
    cases Result.ok_injective eq
    exact Bool.false_ne_true yes
  obtain ⟨spelling, afterName, nameRun, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ nameRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨text, _, run⟩ := bind_lift_ok run
  obtain ⟨op, _, run⟩ := bind_lift_ok run
  cases op with
  | none => exact (refuse run).elim
  | some op =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨row, afterRow, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    cases row with
    | none => exact (refuse run).elim
    | some row =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨empty, _, run⟩ := bind_lift_ok run
      by_cases params : empty = true
      · replace run := (evalWith_dite_pos params).symm.trans run
        obtain ⟨d, _, run⟩ := bind_lift_ok run
        by_cases isUnsafe : d.unsafe_ = true
        · exact (refuse ((evalWith_dite_pos isUnsafe).symm.trans run)).elim
        · replace run := (evalWith_dite_neg isUnsafe).symm.trans run
          obtain ⟨d, _, run⟩ := bind_lift_ok run
          by_cases isPartial : d.partial = true
          · exact (refuse ((evalWith_dite_pos isPartial).symm.trans run)).elim
          · replace run := (evalWith_dite_neg isPartial).symm.trans run
            obtain ⟨_, _, run⟩ := bind_lift_ok run
            obtain ⟨isDefinition, _, run⟩ := bind_lift_ok run
            by_cases definition : isDefinition = true
            · replace run := (evalWith_dite_pos definition).symm.trans run
              obtain ⟨closure, beforeLoop, closed, run⟩ := bind_body_ok run
              obtain ⟨_, cut⟩ := body_prefix _ _ closed
              have legal := allReplies_suffix (cut ▸ legal)
              cases closure with
              | none => exact (refuse run).elim
              | some closure =>
                obtain ⟨deps, depsCall, run⟩ := bind_lift_ok run
                obtain ⟨loop, mid, loopRun, finish⟩ := MBody.evalWith_bind_ok run
                obtain ⟨done, _⟩ := MBody.evalWith_lift_ok finish
                rcases loop with ⟨t₁, vs₁⟩ | ⟨b₁, t₁, vs₁⟩
                · cases Result.ok_injective done
                  exact (Bool.false_ne_true yes).elim
                · cases Result.ok_injective done
                  dsimp only at yes
                  subst b₁
                  exact (ih (2 : Fin 3) (t, ev, ctx, vs, n, op, closure, deps, 0#usize)
                    beforeLoop (.inr (true, t₁, vs₁)) mid (MBody.evalWith_call_ok loopRun))
                    rfl rfl rfl depsCall store levels inst envOK prior legal ⟨t₁, vs₁, rfl⟩
            · exact (refuse ((evalWith_dite_neg definition).symm.trans run)).elim
      · exact (refuse ((evalWith_dite_neg params).symm.trans run)).elim

private theorem natRowsSpec_arm2_base {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl} {owner : Option InputId}
    {t out' : term.Terms} {vs after' : NativeVerdicts} {n : U32} {op : native.Op}
    {closure : native.Closure} {deps : Slice native.Op}
    (x : NatVerifierIn 2)
    (calls : ∀ j : Fin 3, NatVerifierIn j → Cursor pureSignature → Result (NatVerifierOut j × Cursor pureSignature))
    {q rest : Cursor pureSignature} (out : NatVerifierOut 2)
    (hx : HEq x (t, ev, ctx, vs, n, op, closure, deps, 0#usize))
    (hout : HEq out (Sum.inr (true, out', after') : (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)))
    (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolved : KnownResolutions ev ctx kn)
    (depsCall : native.Op.dependencies op = .ok deps)
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (more : ¬ (0#usize : Usize) < deps.len)
    (run : (Twin.Body.Kernel.native.authorized.members 2 x).evalWith calls
      (Twin.Body.Kernel.native.authorized.members 2 x).entry q = Result.ok (out, rest)) :
    ResolvedNatRows ev ctx := by
  change (Twin.Body.Kernel.native.verify_loop.member x).evalWith calls
    (Twin.Body.Kernel.native.verify_loop.member x).entry q = .ok (out, rest) at run
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 × native.Op × native.Closure × Slice native.Op × Usize at x
  change (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts) at out
  cases hx; cases hout
  unfold Twin.Body.Kernel.native.verify_loop.member at run
  dsimp only at run
  have refuse {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (.inl (t₀, vs₀) : (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)))).evalWith calls
        (MBody.lift (Result.ok (.inl (t₀, vs₀) : (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)))).entry q₀ =
        .ok (.inr (true, out', after'), rest)) : False := by
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
    cases Result.ok_injective eq
  replace run := (evalWith_dite_neg more).symm.trans run
  obtain ⟨kn', afterKnown, knownRun, run⟩ := bind_body_ok run
  have hknEq : kn' = kn :=
    Result.ok_injective ((Leap.Host.Transfer.nbe.Known.new_src envOK.nameMapFlat legal knownRun).symm.trans known)
  subst hknEq
  cases hn : kn'.nat with
  | none => rw [hn] at run; exact (refuse run).elim
  | some nat =>
    rw [hn] at run
    cases hz : kn'.nat_zero with
    | none => rw [hz] at run; exact (refuse run).elim
    | some zero =>
      rw [hz] at run
      cases hs : kn'.nat_succ with
      | none => rw [hs] at run; exact (refuse run).elim
      | some succ =>
        rw [hs] at run
        obtain ⟨mark, _, run⟩ := bind_lift_ok run
        obtain ⟨unmasked, hmask, run⟩ := bind_lift_ok run
        obtain rfl := Result.ok_injective hmask
        obtain ⟨⟨input, _⟩, beforeEngine, init, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨blank, _, blankRun, init⟩ := bind_body_ok init
        obtain ⟨inputEq, sameBefore⟩ := MBody.evalWith_lift_ok init
        obtain ⟨inputSame, _⟩ := Prod.mk.inj (Result.ok_injective inputEq)
        subst input
        obtain ⟨hb, _, run⟩ := bind_lift_ok run
        obtain ⟨en, afterEngine, engineRun, run⟩ := bind_body_ok run
        obtain ⟨⟨one, built⟩, afterOne, oneRun, run⟩ := bind_body_ok run
        obtain ⟨boolean, afterBool, boolRun, run⟩ := bind_body_ok run
        obtain ⟨⟨verdict, checked⟩, afterOp, opRun, run⟩ := bind_body_ok run
        obtain ⟨⟨rewindTerms, st_⟩, _, run⟩ := bind_lift_ok run
        obtain ⟨rewound, _, _, finish⟩ := bind_body_ok run
        obtain ⟨done, _⟩ := MBody.evalWith_lift_ok finish
        have hacc : verdict.isSome = true :=
          (Prod.mk.inj (Sum.inr.inj (Result.ok_injective done))).1
        have hverdict : verdict = some () := by
          cases verdict with
          | none => exact nomatch hacc
          | some u => cases u; rfl
        subst verdict
        obtain ⟨_, cut0⟩ := body_prefix _ _ knownRun; have legal1 := allReplies_suffix (cut0 ▸ legal)
        obtain ⟨_, cut1⟩ := body_prefix _ _ (sameBefore.symm ▸ blankRun); have legal2 := allReplies_suffix (cut1 ▸ legal1)
        obtain ⟨_, cut2⟩ := body_prefix _ _ engineRun; have legal3 := allReplies_suffix (cut2 ▸ legal2)
        obtain ⟨_, cut3⟩ := body_prefix _ _ oneRun; have legal4 := allReplies_suffix (cut3 ▸ legal3)
        obtain ⟨_, cut4⟩ := body_prefix _ _ boolRun; have legal5 := allReplies_suffix (cut4 ▸ legal4)
        obtain ⟨G, Δ, st, -, -, -, -, -, -, -, -, -⟩ :=
          verifier_state_newP store levels inst envOK known resolved legal2 engineRun
        obtain ⟨st1, -, -, -, -, -, -⟩ := verifier_oneP st legal3 oneRun
        have hvs : VS rows Δ ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := ⟨G, st1⟩
        obtain ⟨⟨dn, hdn⟩, ⟨dz, hdz⟩, ⟨ds, hds⟩⟩ := base_checks_nat_rowsP hvs depsCall more legal5 opRun
        have hnRes : synthetic.resolve ev ctx (toStr "Nat") = Result.ok (some nat) :=
          resolved 0 (toStr "Nat") (some nat) rfl (by simp [knownOptions, hn])
        have hzRes : synthetic.resolve ev ctx (toStr "Nat.zero") = Result.ok (some zero) :=
          resolved 1 (toStr "Nat.zero") (some zero) rfl (by simp [knownOptions, hz])
        have hsRes : synthetic.resolve ev ctx (toStr "Nat.succ") = Result.ok (some succ) :=
          resolved 2 (toStr "Nat.succ") (some succ) rfl (by simp [knownOptions, hs])
        exact ⟨⟨nat, dn, hnRes, by rw [envOK.table.map nat, hdn]⟩,
          ⟨zero, dz, hzRes, by rw [envOK.table.map zero, hdz]⟩,
          ⟨succ, ds, hsRes, by rw [envOK.table.map succ, hds]⟩⟩

private theorem natRowsSpec_arm2_step {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {owner : Option InputId}
    {t out' : term.Terms} {vs after' : NativeVerdicts} {n : U32} {op : native.Op}
    {closure : native.Closure} {deps : Slice native.Op}
    (x : NatVerifierIn 2)
    (calls : ∀ j : Fin 3, NatVerifierIn j → Cursor pureSignature → Result (NatVerifierOut j × Cursor pureSignature))
    (ih : ∀ (j : Fin 3) (y : NatVerifierIn j) (q₁ : Cursor pureSignature) (o₁ : NatVerifierOut j) (r₁ : Cursor pureSignature),
      calls j y q₁ = Result.ok (o₁, r₁) → natRowsSpec ev ctx rows owner j y q₁ o₁ r₁)
    {q rest : Cursor pureSignature} (out : NatVerifierOut 2)
    (hx : HEq x (t, ev, ctx, vs, n, op, closure, deps, 0#usize))
    (hout : HEq out (Sum.inr (true, out', after') : (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)))
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows)
    (prior : ∀ m, (m, true) ∈ vs.contents.entries → ResolvedNatRows ev ctx)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (more : (0#usize : Usize) < deps.len)
    (run : (Twin.Body.Kernel.native.authorized.members 2 x).evalWith calls
      (Twin.Body.Kernel.native.authorized.members 2 x).entry q = Result.ok (out, rest)) :
    ResolvedNatRows ev ctx := by
  change (Twin.Body.Kernel.native.verify_loop.member x).evalWith calls
    (Twin.Body.Kernel.native.verify_loop.member x).entry q = .ok (out, rest) at run
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 × native.Op × native.Closure × Slice native.Op × Usize at x
  change (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts) at out
  cases hx; cases hout
  unfold Twin.Body.Kernel.native.verify_loop.member at run
  dsimp only at run
  have refuse {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (.inl (t₀, vs₀) : (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)))).evalWith calls
        (MBody.lift (Result.ok (.inl (t₀, vs₀) : (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)))).entry q₀ =
        .ok (.inr (true, out', after'), rest)) : False := by
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
    cases Result.ok_injective eq
  replace run := (evalWith_dite_pos more).symm.trans run
  obtain ⟨dep, _, run⟩ := bind_lift_ok run
  obtain ⟨text, _, run⟩ := bind_lift_ok run
  obtain ⟨target, _, run⟩ := bind_lift_ok run
  cases target with
  | none => exact (refuse run).elim
  | some target =>
    obtain ⟨⟨b, t₁, vs₁⟩, q₁, launched, run⟩ := MBody.evalWith_bind_ok run
    cases b with
    | false =>
      replace run := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans run
      exact (refuse run).elim
    | true =>
      exact (ih (0 : Fin 3) (t, ev, ctx, vs, target) q (true, t₁, vs₁) q₁
        (MBody.evalWith_call_ok launched)) rfl rfl store levels inst envOK prior legal rfl

private theorem natRowsSpec_arm2 {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl} {owner : Option InputId}
    (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolved : KnownResolutions ev ctx kn)
    (x : NatVerifierIn 2)
    (calls : ∀ j : Fin 3, NatVerifierIn j → Cursor pureSignature → Result (NatVerifierOut j × Cursor pureSignature))
    (ih : ∀ (j : Fin 3) (y : NatVerifierIn j) (q₁ : Cursor pureSignature) (o₁ : NatVerifierOut j) (r₁ : Cursor pureSignature),
      calls j y q₁ = Result.ok (o₁, r₁) → natRowsSpec ev ctx rows owner j y q₁ o₁ r₁)
    (q : Cursor pureSignature) (out : NatVerifierOut 2) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.native.authorized.members 2 x).evalWith calls
      (Twin.Body.Kernel.native.authorized.members 2 x).entry q = Result.ok (out, rest)) :
    natRowsSpec ev ctx rows owner 2 x q out rest := by
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 × native.Op ×
    native.Closure × Slice native.Op × Usize at x
  rcases x with ⟨t, ev', ctx', vs, n, op, closure, deps, idx⟩
  intro hev hctx hidx depsCall store levels inst envOK prior legal hpos
  dsimp only at hev hctx hidx depsCall store levels inst envOK prior hpos ⊢
  subst ev' ctx' idx
  obtain ⟨out', after', rfl⟩ := hpos
  by_cases more : (0#usize : Usize) < deps.len
  · exact natRowsSpec_arm2_step _ calls ih _ HEq.rfl HEq.rfl store levels inst envOK prior legal more run
  · exact natRowsSpec_arm2_base _ calls _ HEq.rfl HEq.rfl known resolved depsCall store levels inst envOK legal more run

-- Unfolding the three mutual verifier members across every refusal and positive branch.
/-- The selected native schemas read both reserved Nat constructor rows on a positive run. -/
theorem nativeVerify_nat_rowsP {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {vs after : NativeVerdicts} {n : U32} {owner : Option InputId} {used : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolved : KnownResolutions ev ctx kn)
    (prior : ∀ m, (m, true) ∈ vs.contents.entries → ResolvedNatRows ev ctx)
    (run : NativeVerifierRun t ev ctx vs n out after owner used) :
    ResolvedNatRows ev ctx := by
  have hrun := run.returns
  dsimp only at hrun
  rw [Twin.Body.Kernel.native.verify.eq_body] at hrun
  refine Body.mutual_spec_of_runs (spec := natRowsSpec ev ctx rows owner) _ ?_
    1 (t, ev, ctx, vs, n) used (true, out, after) List.nil hrun rfl rfl store levels inst envOK prior run.legal rfl
  rintro i x
  match i with
  | ⟨0, _⟩ => exact fun calls ih q out rest run => natRowsSpec_arm0 x calls (fun j y q₁ o₁ r₁ h => (ih j y q₁ o₁ r₁ h).2) q out rest run
  | ⟨1, _⟩ => exact fun calls ih q out rest run => natRowsSpec_arm1 x calls (fun j y q₁ o₁ r₁ h => (ih j y q₁ o₁ r₁ h).2) q out rest run
  | ⟨2, _⟩ => exact fun calls ih q out rest run => natRowsSpec_arm2 known resolved x calls (fun j y q₁ o₁ r₁ h => (ih j y q₁ o₁ r₁ h).2) q out rest run
  | ⟨_ + 3, h⟩ => exact absurd h (by omega)

/-- The two positive resolutions and their declaration rows survive the transports of a receipt. -/
private theorem receipt_nat_rows {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ResolvedNatRows ev ctx := by
  induction receipt with
  | run store levels inst envOK _ known resolved _ _ call ih =>
    exact nativeVerify_nat_rowsP store levels inst envOK known resolved ih call
  | grow =>
    rename_i heads rows receipt ih
    rcases ih with ⟨⟨na, dn, nHead, nRow⟩, ⟨z, dz, zHead, zRow⟩, ⟨s, ds, sHead, sRow⟩⟩
    obtain ⟨dn', nRow', _⟩ := rows na dn nRow
    obtain ⟨dz', zRow', _⟩ := rows z dz zRow
    obtain ⟨ds', sRow', _⟩ := rows s ds sRow
    exact ⟨⟨na, dn', heads _ (by simp [knownTexts]) _ nHead, nRow'⟩,
      ⟨z, dz', heads _ (by simp [knownTexts]) _ zHead, zRow'⟩,
      ⟨s, ds', heads _ (by simp [knownTexts]) _ sHead, sRow'⟩⟩
  | shrink => assumption

/-- A positive native receipt supplies a declaration row for `Nat` in its current context. -/
theorem NativeMatch.natDecl {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {n : U32} (receipt : NativeMatch t ev ctx n) :
    ∃ nat d, synthetic.resolve ev ctx (toStr "Nat") = Result.ok (some nat) ∧
      lookupDeclInMap ev.decls nat = Result.ok (some d) :=
  (receipt_nat_rows receipt).1

/-- A positive native receipt supplies the two safe Nat constructor rows in its current context. -/
theorem NativeMatch.natReservedOK {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl} {n : U32}
    (receipt : NativeMatch t ev ctx n) (envOK : EnvOK t ev ctx rows) (known : KnownOK ev ctx kn) :
    NatReservedOK (staticWorld t ev ctx kn) := by
  obtain ⟨_, zero, succ⟩ := receipt_nat_rows receipt
  exact ⟨reserved_of_resolved envOK (known kn.nat_zero _ (by simp [knownSlots])) (by simp [reservedTexts]) zero,
    reserved_of_resolved envOK (known kn.nat_succ _ (by simp [knownSlots])) (by simp [reservedTexts]) succ⟩

theorem authorizedNatReserved : AuthorizedNatReserved := by
  intro en rows envOK ctx known n authorized
  have E : EnvOK en.t en.env en.context rows := ctx.symm ▸ envOK
  have K : KnownOK en.env en.context en.known := ctx.symm ▸ knownOK_live known
  rw [engineWorld_eq_staticWorld rfl rfl rfl rfl]
  exact authorized.2.natReservedOK E K

end Layered.Check
