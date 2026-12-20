import Layered.Check.VerifierHoldsP
import Layered.Check.VerifierFramePrim
import LeapRefinement.Transfer.Twin.FixedInputReplay
import LeapRefinement.Transfer.Twin.Native
import LeapRefinement.Host.Twin.Bodies.L029_0

/-!
# Run-level primitive frames and `vrunP` automation for `Twin.Body.Kernel.native.Verifier.*`

Provides:
1. Source-replay + frame wrappers (`VFP.*`) for the 11 primitive builders, `holds`, `lam_node`,
   `fix_functional_live`, and `bitwise_function_live`, without `LevelMapBaseOK` or `HoldsRefusalFrame`.
2. The `vstartP` / `vrunP` / `vrunLoopP` tactics walking `Body.eval` and `MBody.evalWith` trees for
   all remaining `Twin.Body.Kernel.native.Verifier.*` methods and loops up to `VFP.op`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check

/-! ### Source replay for `Terms.spine`, `bitwise_function`, `fix_functional` -/

theorem term_spine_srcP {t : term.Terms} {e : U32}
    {out : U32 × small_args.Arguments} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.spine t e).eval
      (Twin.Body.Kernel.term.Terms.spine t e).entry q = Result.ok (out, rest)) :
    t.spine e = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.spine.eq_body] at run
  unfold term.Terms.spine
  exact Leap.Host.Transfer.verified_structural.spine_src wf.packed.base wf.extra.base legal run

theorem native_fix_functional_srcP {rows : U32 → Option env.Decl}
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {u : U32} {over : Bool}
    {out : Option (Option U32 × U32)} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (envOK : EnvOK t ev ctx rows)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.native.fix_functional t ev u over).eval
      (Twin.Body.Kernel.native.fix_functional t ev u over).entry q = Result.ok (out, rest)) :
    native.fix_functional t ev u over = Result.ok out := by
  rw [Twin.Body.Kernel.native.fix_functional.eq_body] at run
  unfold native.fix_functional
  obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
  rw [hm, bind_ok]
  simp only [env.Environment.impl.decls] at hm
  cases Result.ok_injective hm
  obtain ⟨opt, mid, hget, run⟩ := body_bind_ok run
  have hgetEq := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl envOK.declsFlat legal hget
  rw [hgetEq, bind_ok]
  obtain ⟨_, cut⟩ := body_prefix _ _ hget
  replace legal := allReplies_suffix (cut ▸ legal)
  cases opt with
  | none => exact (body_lift_ok run).1
  | some val =>
    dsimp only
    obtain ⟨d, hd, run⟩ := body_bind_lift_ok run
    rw [hd, bind_ok]
    generalize d.kind = dk at run ⊢
    cases dk with
    | Definition value hints =>
      dsimp only
      obtain ⟨sel, midSel, selRun, run⟩ := body_bind_ok run
      have selEq : (if over then do
            let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
            let nv ← scope_backend.Storage.view_node s1 value
            match nv with
            | scope_backend.NodeView.Lam d1 b => Result.ok (Sum.inl (some d1, b))
            | _ => Result.ok (Sum.inr none)
          else Result.ok (Sum.inl (none, value))) = Result.ok sel := by
        cases over with
        | false =>
          exact (body_lift_ok ((body_dite_neg (by decide)).symm.trans selRun)).1
        | true =>
          replace selRun := (body_dite_pos rfl).symm.trans selRun
          obtain ⟨s1, hs1, selRun⟩ := body_bind_lift_ok selRun
          change Result.ok t.scope = Result.ok s1 at hs1
          cases Result.ok_injective hs1
          simp only [↓reduceIte, show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
          obtain ⟨nv, _, hnv, selRun⟩ := body_bind_ok selRun
          have hnvEq := Leap.Host.Transfer.scope_backend.Storage.view_node_src wf.packed wf.extra legal hnv
          rw [hnvEq, bind_ok]
          cases nv <;> exact (body_lift_ok selRun).1
      erw [selEq, bind_ok]
      obtain ⟨_, cutSel⟩ := body_prefix _ _ selRun
      replace legal := allReplies_suffix (cutSel ▸ legal)
      cases sel with
      | inr ret => dsimp only; exact (body_lift_ok run).1
      | inl p =>
        dsimp only
        obtain ⟨domain, body⟩ := p
        simp only [uncurry_apply_pair] at run ⊢
        obtain ⟨⟨hd0, args⟩, midSp, spRun, run⟩ := body_bind_ok run
        have spEq := term_spine_srcP wf legal spRun
        rw [spEq, bind_ok]
        exact (body_lift_ok run).1
    | Axiom | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _ | Constructor _ _ _ | Recursor _ _ _ _ _ _ _ =>
      exact (body_lift_ok run).1

/-! ### Primitive `VFP` frames -/

namespace VFP

theorem c {rows Δ} {v w : native.Verifier} {n r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.c v n).eval
      (Twin.Body.Kernel.native.Verifier.c v n).entry q = Result.ok ((r, w), rest)) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.c.eq_body] at call
  have src : native.Verifier.c v n = Result.ok (r, w) := by
    unfold native.Verifier.c
    obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
    obtain ⟨⟨i, t⟩, _, hc, call⟩ := body_bind_ok call
    have hcEq := Leap.Host.Transfer.term.Terms.constant_src hv.store.terms.store hv.levels.mem
      legal hc
    rw [hs, bind_ok, hcEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.c hv src

theorem lit {rows Δ} {v w : native.Verifier} {k r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.lit v k).eval
      (Twin.Body.Kernel.native.Verifier.lit v k).entry q = Result.ok ((r, w), rest)) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.lit.eq_body] at call
  have src : native.Verifier.lit v k = Result.ok (r, w) := by
    unfold native.Verifier.lit
    obtain ⟨bu, hbu, call⟩ := body_bind_lift_ok call
    obtain ⟨a, ha, call⟩ := body_bind_lift_ok call
    obtain ⟨⟨i, t⟩, _, hn, call⟩ := body_bind_ok call
    have hnEq := Leap.Host.Transfer.term.Terms.node_src hv.store.terms.store hv.levels.mem
      legal hn
    rw [hbu, bind_ok, ha, bind_ok, hnEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.lit hv src

theorem prop {rows Δ} {v w : native.Verifier} {r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.prop v).eval
      (Twin.Body.Kernel.native.Verifier.prop v).entry q = Result.ok ((r, w), rest)) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.prop.eq_body] at call
  have src : native.Verifier.prop v = Result.ok (r, w) := by
    unfold native.Verifier.prop
    obtain ⟨⟨i, t⟩, _, hn, call⟩ := body_bind_ok call
    have hnEq := Leap.Host.Transfer.term.Terms.node_src hv.store.terms.store hv.levels.mem
      legal hn
    rw [hnEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.prop hv src

theorem c1 {rows Δ} {v w : native.Verifier} {n r : U32} {k : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.c1 v n k).eval
      (Twin.Body.Kernel.native.Verifier.c1 v n k).entry q = Result.ok ((r, w), rest)) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.c1.eq_body] at call
  have src : native.Verifier.c1 v n k = Result.ok (r, w) := by
    unfold native.Verifier.c1
    obtain ⟨lv, hlv, call⟩ := body_bind_lift_ok call
    obtain ⟨⟨i, t⟩, _, hc, call⟩ := body_bind_ok call
    have hcEq := Leap.Host.Transfer.term.Terms.constant_src hv.store.terms.store hv.levels.mem
      legal hc
    rw [hlv, bind_ok]
    simp only [hcEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.c1 hv src

theorem hole {rows Δ} {v w : native.Verifier} {r : U32 × U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = Result.ok ((r, w), rest)) :
    Step v w ∧ VS rows Δ w ∧ Live w r.2 := by
  rw [Twin.Body.Kernel.native.Verifier.hole.eq_body] at call
  have src : native.Verifier.hole v = Result.ok (r, w) := by
    unfold native.Verifier.hole
    obtain ⟨i, hi, call⟩ := body_bind_lift_ok call
    obtain ⟨⟨i1, t⟩, _, hn, call⟩ := body_bind_ok call
    have hnEq := Leap.Host.Transfer.term.Terms.node_src hv.store.terms.store hv.levels.mem
      legal hn
    rw [hi, bind_ok, hnEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.hole hv src

theorem app {rows Δ} {v w : native.Verifier} {f r : U32} {args : Slice U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.app v f args).eval
      (Twin.Body.Kernel.native.Verifier.app v f args).entry q = Result.ok ((r, w), rest))
    (hf : Live v f := by vlive) (hargs : ∀ a ∈ args.val, Live v a := by vlive_slice) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.app.eq_body] at call
  have src : native.Verifier.app v f args = Result.ok (r, w) := by
    unfold native.Verifier.app
    obtain ⟨⟨i, t⟩, _, ha, call⟩ := body_bind_ok call
    have haEq := Leap.Host.Transfer.term.Terms.apps_src hv.store.terms.store hv.levels.mem legal ha
    rw [haEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.app hv src hf hargs

theorem arrow {rows Δ} {v w : native.Verifier} {dom body r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.arrow v dom body).eval
      (Twin.Body.Kernel.native.Verifier.arrow v dom body).entry q = Result.ok ((r, w), rest))
    (hd : Live v dom := by vlive) (hb : Live v body := by vlive) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.arrow.eq_body] at call
  have src : native.Verifier.arrow v dom body = Result.ok (r, w) := by
    unfold native.Verifier.arrow
    obtain ⟨⟨i, t⟩, _, hn, call⟩ := body_bind_ok call
    have hnEq := Leap.Host.Transfer.term.Terms.node_src hv.store.terms.store hv.levels.mem
      legal hn
    rw [hnEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.arrow hv src hd hb

theorem konst {rows Δ} {v w : native.Verifier} {dom body r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.konst v dom body).eval
      (Twin.Body.Kernel.native.Verifier.konst v dom body).entry q = Result.ok ((r, w), rest))
    (hd : Live v dom := by vlive) (hb : Live v body := by vlive) :
    Step v w ∧ VS rows Δ w ∧ Live w r := by
  rw [Twin.Body.Kernel.native.Verifier.konst.eq_body] at call
  have src : native.Verifier.konst v dom body = Result.ok (r, w) := by
    unfold native.Verifier.konst
    obtain ⟨⟨i, t⟩, _, hn, call⟩ := body_bind_ok call
    have hnEq := Leap.Host.Transfer.term.Terms.node_src hv.store.terms.store hv.levels.mem
      legal hn
    rw [hnEq, bind_ok]
    exact (body_lift_ok call).1
  exact VF.konst hv src hd hb

theorem pi {rows Δ} {v w : native.Verifier} {p dom body r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.pi v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.pi v p dom body).entry q = Result.ok ((r, w), rest))
    (hd : Live v dom := by vlive) (hb : Live v body := by vlive) :
    Step v w ∧ VS rows Δ w ∧ Live w r :=
  VF.pi hv (verifier_pi_srcP hv.store hv.levels legal call).1 hd hb

theorem lam {rows Δ} {v w : native.Verifier} {p dom body r : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.lam v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.lam v p dom body).entry q = Result.ok ((r, w), rest))
    (hd : Live v dom := by vlive) (hb : Live v body := by vlive) :
    Step v w ∧ VS rows Δ w ∧ Live w r :=
  VF.lam hv (verifier_lam_srcP hv.store hv.levels legal call).1 hd hb

theorem bool_lit {rows Δ} {v w : native.Verifier} {bit : Bool} {r : Option U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bool_lit v bit).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v bit).entry q = Result.ok ((r, w), rest)) :
    Step v w ∧ VS rows Δ w ∧ ∀ i, r = some i → Live w i := by
  rw [Twin.Body.Kernel.native.Verifier.bool_lit.eq_body] at call
  generalize v.boolean = bopt at call
  cases bopt with
  | none =>
    obtain ⟨fin, _⟩ := body_lift_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨Step.refl hv, hv, fun _ h => by cases h⟩
  | some val =>
    obtain ⟨b, no, yes⟩ := val
    cases bit with
    | true =>
      replace call := (body_dite_pos rfl).symm.trans call
      obtain ⟨⟨i, w1⟩, _, hc, call⟩ := body_bind_ok call
      obtain ⟨fin, _⟩ := body_lift_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain ⟨st, vs, li⟩ := VFP.c hv legal hc
      exact ⟨st, vs, fun _ h => by cases h; exact li⟩
    | false =>
      replace call := (body_dite_neg (by decide)).symm.trans call
      obtain ⟨⟨i, w1⟩, _, hc, call⟩ := body_bind_ok call
      obtain ⟨fin, _⟩ := body_lift_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain ⟨st, vs, li⟩ := VFP.c hv legal hc
      exact ⟨st, vs, fun _ h => by cases h; exact li⟩

theorem holds {rows Δ} {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {r : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = Result.ok ((r, w), rest))
    (ht : Live v ty := by vlive) (hl : Live v lhs := by vlive) (hr : Live v rhs := by vlive)
    (hctx : ∀ p ∈ ctx.val, Live v p.2 := by vlive_slice) :
    Step v w ∧ (r = some () → VS rows Δ w) :=
  verifier_holds_frameP hv ht hl hr hctx legal call

theorem lam_node {rows Δ} {v : native.Verifier} {d b i : U32} {t : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.term.Terms.node v.en.t (expr_ast.Node.Lam d b)).eval
      (Twin.Body.Kernel.term.Terms.node v.en.t (expr_ast.Node.Lam d b)).entry q = Result.ok ((i, t), rest))
    (hd : Live v d := by vlive) (hb : Live v b := by vlive) :
    Step v { v with en := { v.en with t } } ∧ VS rows Δ { v with en := { v.en with t } } ∧
      Live { v with en := { v.en with t } } i :=
  VF.lam_node hv (Leap.Host.Transfer.term.Terms.node_src hv.store.terms.store hv.levels.mem
    legal call) hd hb

theorem fix_functional_live {rows Δ ev} {v : native.Verifier} {u : U32} {over : Bool}
    {res : Option (Option U32 × U32)} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (he : EnvAt rows ev v)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.fix_functional v.en.t ev u over).eval
      (Twin.Body.Kernel.native.fix_functional v.en.t ev u over).entry q = Result.ok (res, rest)) :
    ∀ x, res = some x → Live v x.2 ∧ ∀ y, x.1 = some y → Live v y := by
  obtain ⟨ctx, hE⟩ := he
  exact VF.fix_functional_live hv ⟨ctx, hE⟩ (native_fix_functional_srcP hv.store.terms.store hE legal call)

theorem bitwise_function_live {rows Δ ev} {v : native.Verifier} {op b : U32}
    {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v) (he : EnvAt rows ev v)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.bitwise_function v.en.t ev op b).eval
      (Twin.Body.Kernel.native.bitwise_function v.en.t ev op b).entry q = Result.ok (res, rest)) :
    ∀ i, res = some i → Live v i := by
  obtain ⟨ctx, hE⟩ := he
  exact VF.bitwise_function_live hv ⟨ctx, hE⟩
    (Leap.Host.Transfer.native.bitwise_function_src hv.store.terms.store.packed hv.store.terms.store.extra
      hE.declsFlat legal call)

end VFP

/-! ### `vrunP` and `vrunLoopP` tactics for `Body.eval` and `MBody.evalWith` -/

set_option hygiene false

section
open Lean Meta Elab Tactic

/-- The run-level frame lemma of a Twin verifier method. -/
def vframeLemmaP (fn : Name) : Option Name :=
  if (`Leap.Host.Twin.Body.Kernel.native.Verifier).isPrefixOf fn then
    some (fn.replacePrefix `Leap.Host.Twin.Body.Kernel.native.Verifier `Layered.Check.VFP)
  else none

/-- Congruence for `Body.eval b b.entry` when `b` simplifies to `b'`. -/
theorem body_eval_congr {α : Type} {b₁ b₂ : Body pureSignature α}
    (heq : b₁ = b₂) {q rest : Cursor pureSignature} {r : α} :
    b₁.eval b₁.entry q = Result.ok (r, rest) →
    b₂.eval b₂.entry q = Result.ok (r, rest) := by
  subst heq; exact id

/-- Associativity of `Body.bind` on a returning `Body.eval`. -/
theorem body_eval_bind_assoc {α β γ : Type}
    {a : Body pureSignature α} {b : α → Body pureSignature β} {c : β → Body pureSignature γ}
    {q rest : Cursor pureSignature} {r : γ}
    (h : ((a.bind b).bind c).eval ((a.bind b).bind c).entry q = Result.ok (r, rest)) :
    (a.bind fun x => (b x).bind c).eval (a.bind fun x => (b x).bind c).entry q = Result.ok (r, rest) := by
  obtain ⟨y, q1, hab, hc⟩ := body_bind_ok h
  obtain ⟨x, q0, ha, hb⟩ := body_bind_ok hab
  rw [Body.bind_eval_ok_iff]
  show bindCore (a.eval a.entry) (fun x => ((b x).bind c).eval ((b x).bind c).entry) q = _
  unfold bindCore; rw [ha, bind_ok]; change ((b x).bind c).eval ((b x).bind c).entry q0 = _
  rw [Body.bind_eval_ok_iff]; unfold bindCore; rw [hb, bind_ok]; exact hc

/-- Congruence for `MBody.evalWith cc m m.entry` when `m` simplifies to `m'`. -/
theorem mbody_evalWith_congr {I : Type} {In Out : I → Type} {α : Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {m₁ m₂ : MBody pureSignature I In Out α}
    (heq : m₁ = m₂) {q rest : Cursor pureSignature} {r : α} :
    MBody.evalWith cc m₁ m₁.entry q = Result.ok (r, rest) →
    MBody.evalWith cc m₂ m₂.entry q = Result.ok (r, rest) := by
  subst heq; exact id

/-- Extract the active `Body` from `b.eval b.entry q = .ok (r, rest)`. -/
def getEvalBody? (ty : Expr) : Option Expr := do
  let (_, lhs, _) ← ty.eq?
  guard (lhs.isAppOfArity ``Leap.Host.Occurrence.Body.eval 5)
  pure lhs.getAppArgs[2]!

/-- Extract the active `MBody` from `MBody.evalWith calls m m.entry q = .ok (r, rest)`. -/
def getEvalMBody? (ty : Expr) : Option Expr := do
  let (_, lhs, _) ← ty.eq?
  guard (lhs.isAppOfArity ``Leap.Host.Occurrence.MBody.evalWith 9)
  pure lhs.getAppArgs[6]!

/-- Find the discriminant of a `*.casesOn`, `*.rec`, or matcher application. -/
def getCaseDiscr? (e : Expr) : MetaM (Option Expr) := do
  let some fn := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  if let some info ← getMatcherInfo? fn then
    if info.getFirstDiscrPos < args.size then
      return some args[info.getFirstDiscrPos]!
  if isCasesOnRecursor (← getEnv) fn then
    let indName := fn.getPrefix
    if let some (.inductInfo ind) := (← getEnv).find? indName then
      let idx := ind.numParams + 1 + ind.numIndices
      if idx < args.size then return some args[idx]!
  if let some (.recInfo rec) := (← getEnv).find? fn then
    let idx := rec.getMajorIdx
    if idx < args.size then return some args[idx]!
  return none

/-- Reduce only the `Body` / `MBody` expression inside `h` via `body_eval_congr` / `mbody_evalWith_congr`,
avoiding dependent-motive `dsimp` failures on `b.eval b.entry`. -/
def vreduceH : TacticM Unit := do
  let gs ← getGoals
  let mut out := []
  for gl in gs do
    setGoals [gl]
    withMainContext do
      let some hd := (← getLCtx).findFromUserName? `h | pure ()
      let ty ← instantiateMVars hd.type
      if let some b := getEvalBody? ty then
        let ctx ← Simp.mkContext (config := { zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
          (simpTheorems := #[← ({} : SimpTheorems).addConst ``Aeneas.Std.uncurry_apply_pair])
        let (r, _) ← Simp.main b ctx
        if r.expr != b then
          let pf ← match r.proof? with
            | some p => pure p
            | none => mkExpectedTypeHint (← mkEqRefl r.expr) (← mkEq b r.expr)
          let hNew ← mkAppM ``Layered.Check.body_eval_congr #[pf, hd.toExpr]
          let hNewTy ← inferType hNew
          let gl' ← (← getMainGoal).assert `h hNewTy hNew
          let (_, gl') ← gl'.intro1P
          let gl' ← gl'.clear hd.fvarId
          setGoals [gl']
      else if let some m := getEvalMBody? ty then
        let ctx ← Simp.mkContext (config := { zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
          (simpTheorems := #[← ({} : SimpTheorems).addConst ``Aeneas.Std.uncurry_apply_pair])
        let (r, _) ← Simp.main m ctx
        if r.expr != m then
          let pf ← match r.proof? with
            | some p => pure p
            | none => mkExpectedTypeHint (← mkEqRefl r.expr) (← mkEq m r.expr)
          let hNew ← mkAppM ``Layered.Check.mbody_evalWith_congr #[pf, hd.toExpr]
          let hNewTy ← inferType hNew
          let gl' ← (← getMainGoal).assert `h hNewTy hNew
          let (_, gl') ← gl'.intro1P
          let gl' ← gl'.clear hd.fvarId
          setGoals [gl']
    out := out ++ (← getGoals)
  setGoals out

/-- Case-split on a non-fvar or fvar discriminant of `e` inside `h`. -/
def vsplitBodyDiscrP (e : Expr) : TacticM Bool := withMainContext do
  let some fn := e.getAppFn.constName? | return false
  if fn.getString! == "uncurry" then
    vreduceH
    return true
  let some discr ← getCaseDiscr? e | return false
  let discr ← instantiateMVars discr
  if let .fvar fv := discr then
    let gs ← (← getMainGoal).cases fv
    replaceMainGoal (gs.map (·.mvarId)).toList
    vreduceH
    return true
  else if let .proj ``Prod _ (.fvar fv) := discr then
    let gs ← (← getMainGoal).cases fv
    replaceMainGoal (gs.map (·.mvarId)).toList
    vreduceH
    return true
  else
    let discrStx ← Term.exprToSyntax discr
    evalTactic (← `(tactic| (
      generalize $discrStx = _x_discr at h
      cases _x_discr)))
    vreduceH
    return true

/-- Dispatch a pure `Body.lift` / `MBody.lift` call in `call : e = .ok _x`. -/
partial def vcallLiftP : TacticM Unit := withMainContext do
  let some cd := (← getLCtx).findFromUserName? `call | throwError "vcallLiftP: no call"
  let cty ← instantiateMVars cd.type
  let some (_, lhs, _) := cty.eq? | throwError "vcallLiftP: not eq"
  let fn? := lhs.getAppFn.constName?
  if fn? == some ``Aeneas.Std.lift then
    evalTactic (← `(tactic| (simp only [lift] at call; cases Result.ok_injective call))); vreduceH
    return
  if lhs.isAppOf ``ite || lhs.isAppOf ``dite then
    evalTactic (← `(tactic| (split at call <;> first | (cases Result.ok_injective call) | skip)))
    vreduceH
    return
  -- A pattern let can permute a returned pair before the next verifier call.
  if fn? == some ``Aeneas.Std.uncurry then
    evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair] at call))
    vcallLiftP
    return
  if fn? == some ``Aeneas.Std.Result.ok then
    evalTactic (← `(tactic| (cases Result.ok_injective call)))
    vreduceH
    return
  if fn? == some ``Aeneas.Std.Array.index_usize then
    evalTactic (← `(tactic| first
      | have hix := LiveArr.index (by assumption) call
      | have hix := LiveCtx.index (by assumption) call
      | skip))
  withMainContext do
    let some xd := (← getLCtx).findFromUserName? `_x | return
    let ty ← whnfR (← instantiateMVars xd.type)
    if ty.isAppOf ``Prod then
      evalTactic (← `(tactic| (
        rcases _x with ⟨_a, _b⟩
        try dsimp only at hix
))); vreduceH
  evalTactic (← `(tactic| clear call))

/-- Apply the frame lemma for a sub-body call in `call : b.eval b.entry _ = .ok (_x, _mid)` and advance `legal`. -/
def vcallBodyP : TacticM Unit := withMainContext do
  let some cd := (← getLCtx).findFromUserName? `call | throwError "vcallBodyP: no call"
  let cty ← instantiateMVars cd.type
  let some b := getEvalBody? cty | throwError "vcallBodyP: not Body.eval: {cty}"
  let some fn := b.getAppFn.constName? | throwError "vcallBodyP: head not const: {b}"
  evalTactic (← `(tactic| (
    obtain ⟨_, _cut⟩ := Leap.Host.PureRun.body_prefix _ _ call
    have _legal_next := Leap.Host.PureRun.allReplies_suffix (_cut ▸ legal))))
  if let some lem := vframeLemmaP fn then
    unless (← getEnv).contains lem do throwError "vcallBodyP: no frame lemma {lem}"
    let lemId := mkIdent lem
    let some xd := (← getLCtx).findFromUserName? `_x | throwError "vcallBodyP: no _x"
    if (← whnfR (← instantiateMVars xd.type)).isAppOf ``Sum then
      evalTactic (← `(tactic| (
        have P := $lemId hv legal call
        clear call _cut legal
        have legal := _legal_next
        clear _legal_next
        rcases _x with ⟨_r, _w⟩ | _w <;> first
          | (obtain ⟨g, P⟩ := P.1 _ rfl
             dsimp only at g P
             vlift g
             have g0 := g0.trans g
             clear g)
          | (obtain ⟨g, hv⟩ := P.2 _ rfl
             vlift g
             have g0 := g0.trans g
             clear g P))))
      vreduceH
      return
    evalTactic (← `(tactic| (
      rcases _x with ⟨_r, _w⟩
      obtain ⟨g, P⟩ := $lemId hv legal call
      vlift g
      have g0 := g0.trans g
      clear call g _cut legal
      have legal := _legal_next
      clear _legal_next))); vreduceH
    withMainContext do
      let some pd := (← getLCtx).findFromUserName? `P | return
      let pty ← instantiateMVars pd.type
      if pty.isAppOf ``And then
        evalTactic (← `(tactic| obtain ⟨hv, P⟩ := P))
      else
        evalTactic (← `(tactic| have hvs := P; clear P))
  else if fn == ``Leap.Host.Twin.Body.Kernel.term.Terms.node then
    evalTactic (← `(tactic| (
      rcases _x with ⟨_r, _t⟩
      obtain ⟨g, hv, P⟩ := Layered.Check.VFP.lam_node hv legal call
      vlift g
      have g0 := g0.trans g
      clear call g _cut legal
      have legal := _legal_next
      clear _legal_next))); vreduceH
  else if fn == ``Leap.Host.Twin.Body.Kernel.native.fix_functional then
    evalTactic (← `(tactic| (
      have P := Layered.Check.VFP.fix_functional_live hv (by assumption) legal call
      clear call _cut legal
      have legal := _legal_next
      clear _legal_next))); vreduceH
  else if fn == ``Leap.Host.Twin.Body.Kernel.native.bitwise_function then
    evalTactic (← `(tactic| (
      have P := Layered.Check.VFP.bitwise_function_live hv (by assumption) legal call
      clear call _cut legal
      have legal := _legal_next
      clear _legal_next))); vreduceH
  else
    throwError "vcallBodyP: unhandled body {fn}"

/-- Close a tail `Body.eval` call. -/
def vtailBodyP (fn : Name) : TacticM Unit := do
  let some lem := vframeLemmaP fn | throwError "vtailBodyP: no frame for {fn}"
  unless (← getEnv).contains lem do throwError "vtailBodyP: no frame lemma {lem}"
  let lemId := mkIdent lem
  evalTactic (← `(tactic| (
    obtain ⟨g, P⟩ := $lemId hv legal h
    exact ⟨g0.trans g, P⟩)))

/-- Close a returning `Body.lift` in a method body. -/
macro "vfinishP" : tactic => `(tactic| (
  obtain ⟨h, _⟩ := Leap.Host.PureRun.body_lift_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  vrun))

/-- Close a returning `MBody.lift` in a loop body. -/
macro "vloopfinishP" : tactic => `(tactic| (
  obtain ⟨h, _⟩ := Leap.Host.Occurrence.MBody.evalWith_lift_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  vrun))

/-- One step of `vrunP` on `h : b.eval b.entry _ = .ok (_, _)`. -/
def vrunPCore (fuel : Nat) (advance : TacticM Bool := pure true) : TacticM Unit :=
  match fuel with
  | 0 => throwError "vrunP: out of fuel"
  | fuel + 1 => do
  unless ← advance do return
  let done ← withMainContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "vrunP: no h"
    let ty ← instantiateMVars hd.type
    let some b := getEvalBody? ty | throwError "vrunP: h is not Body.eval: {ty}"
    let b ← instantiateMVars b
    if b.isAppOf ``Leap.Host.Occurrence.Body.lift then
      evalTactic (← `(tactic| vfinishP))
      return true
    if b.isAppOfArity ``Leap.Host.Occurrence.Body.bind 5 then
      let lhs := b.getAppArgs[3]!
      if lhs.isAppOf ``Leap.Host.Occurrence.Body.lift then
        evalTactic (← `(tactic| obtain ⟨_x, call, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h))
        vcallLiftP
        return false
      if lhs.isAppOfArity ``Leap.Host.Occurrence.Body.bind 5 then
        evalTactic (← `(tactic| replace h := Layered.Check.body_eval_bind_assoc h))
        return false
      if lhs.isAppOf ``dite then
        let cond := lhs.getAppArgs[1]!
        let condStx ← Term.exprToSyntax cond
        evalTactic (← `(tactic| (
          by_cases _hc : $condStx <;> first
          | replace h := Layered.Check.body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (dite_eq_left _hc)) _) h
          | replace h := Layered.Check.body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (dite_eq_right _hc)) _) h)))
        return false
      if lhs.isAppOf ``ite then
        let cond := lhs.getAppArgs[1]!
        let condStx ← Term.exprToSyntax cond
        evalTactic (← `(tactic| (
          by_cases _hc : $condStx <;> first
          | replace h := Layered.Check.body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (ite_eq_left _hc)) _) h
          | replace h := Layered.Check.body_eval_congr (congrFun (congrArg Leap.Host.Occurrence.Body.bind (ite_eq_right _hc)) _) h)))
        return false
      if ← vsplitBodyDiscrP lhs then return false
      evalTactic (← `(tactic| obtain ⟨_x, _mid, call, h⟩ := Leap.Host.PureRun.body_bind_ok h))
      vcallBodyP
      return false
    if b.isAppOf ``dite then
      let cond := b.getAppArgs[1]!
      let condStx ← Term.exprToSyntax cond
      evalTactic (← `(tactic| (
        by_cases _hc : $condStx <;> first
        | replace h := Layered.Check.body_eval_congr (dite_eq_left _hc) h
        | replace h := Layered.Check.body_eval_congr (dite_eq_right _hc) h)))
      return false
    if b.isAppOf ``ite then
      let cond := b.getAppArgs[1]!
      let condStx ← Term.exprToSyntax cond
      evalTactic (← `(tactic| (
        by_cases _hc : $condStx <;> first
        | replace h := Layered.Check.body_eval_congr (ite_eq_left _hc) h
        | replace h := Layered.Check.body_eval_congr (ite_eq_right _hc) h)))
      return false
    if ← vsplitBodyDiscrP b then return false
    if let some fn := b.getAppFn.constName? then
      if (vframeLemmaP fn).isSome then
        vtailBodyP fn
        return true
    throwError "vrunP: unhandled body {b}"
  unless done do
    let gs ← getGoals
    let mut rest := []
    for gl in gs do
      setGoals [gl]
      evalTactic (← `(tactic| vsome))
      vrunPCore fuel advance
      rest := rest ++ (← getGoals)
    setGoals rest

/-- Prove a `Twin.Body.Kernel.native.Verifier.*` method frame from `hv`, `legal`, `g0`, `h`. -/
elab "vrunP" : tactic => vrunPCore 200

/-- Start a run-level frame proof on `Twin.Body.Kernel.native.Verifier.*`. -/
macro "vstartP " f:ident : tactic => `(tactic| (
  rw [$f:ident] at call
  have g0 := Step.refl hv
  have h := call
  clear call))

/-- Unwind a pure `Result` computation in `h : e = .ok _y` (when popping an `MBody.bind` continuation stack),
substituting `_y` and restoring `_htail` as the active `h`. -/
def vstepPureCont : Nat → TacticM Unit
  | 0 => withMainContext do
      let some hd := (← getLCtx).findFromUserName? `h | throwError "vstepPureCont: out of fuel (no h)"
      throwError "vstepPureCont: out of fuel on {← instantiateMVars hd.type}"
  | fuel + 1 => do
    let gs ← getGoals
    let mut out := []
    for gl in gs do
      setGoals [gl]
      let stepped ← withMainContext do
        let some hd := (← getLCtx).findFromUserName? `h | throwError "vstepPureCont: no h"
        let ty ← instantiateMVars hd.type
        let some (_, lhs, _) := ty.eq? | throwError "vstepPureCont: h not eq: {ty}"
        let lhs ← instantiateMVars lhs
        if lhs.isAppOf ``Aeneas.Std.Result.ok then
          evalTactic (← `(tactic| (
            cases Result.ok_injective h
            clear h
            have h := _htail
            clear _htail)))
          vreduceH
          return true
        if lhs.isAppOfArity ``Bind.bind 6 || lhs.isAppOfArity ``Aeneas.Std.bind 4 then
          let x := if lhs.isAppOfArity ``Bind.bind 6 then lhs.getAppArgs[4]! else lhs.getAppArgs[2]!
          evalTactic (← `(tactic| (obtain ⟨_px, _pcall, _hnext⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h; clear h; have h := _hnext; clear _hnext)))
          if x.isAppOf ``Aeneas.Std.lift then
            evalTactic (← `(tactic| (simp only [Aeneas.Std.lift] at _pcall; cases Result.ok_injective _pcall)))
          else if x.isAppOf ``Aeneas.Std.Array.index_usize then
            evalTactic (← `(tactic| (
              first
              | have hix := LiveArr.index (by assumption) _pcall
              | have hix := LiveCtx.index (by assumption) _pcall
              | skip
              clear _pcall)))
          else
            evalTactic (← `(tactic| clear _pcall))
          evalTactic (← `(tactic| (try dsimp at h)))
          return false
        evalTactic (← `(tactic| (
          first
          | (dsimp only [Aeneas.Std.uncurry_apply_pair] at h; split at h <;> try dsimp at h)
          | (split at h <;> try dsimp at h)
          | (dsimp at h))))
        return false
      if !stepped then
        evalTactic (← `(tactic| all_goals vsome))
        vstepPureCont fuel
      out := out ++ (← getGoals)
    setGoals out

/-- One step of `vrunLoopP` on `h : MBody.evalWith calls m m.entry _ = .ok (_, _)`. -/
def vrunLoopPCore (fuel : Nat) (advance : TacticM Bool := pure true) : TacticM Unit :=
  match fuel with
  | 0 => throwError "vrunLoopP: out of fuel"
  | fuel + 1 => do
  unless ← advance do return
  let done ← withMainContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "vrunLoopP: no h"
    let ty ← instantiateMVars hd.type
    let some m := getEvalMBody? ty | throwError "vrunLoopP: h is not MBody.evalWith: {ty}"
    let m ← instantiateMVars m
    if m.isAppOf ``Leap.Host.Occurrence.MBody.lift then
      if ((← getLCtx).findFromUserName? `_htail).isSome then
        evalTactic (← `(tactic| (
          obtain ⟨_hlift, _hr⟩ := Leap.Host.Occurrence.MBody.evalWith_lift_ok h
          clear h
          subst _hr
          have h := _hlift
          clear _hlift
          try simp only [Aeneas.Std.uncurry_apply_pair] at h
          try dsimp only at h)))
        vstepPureCont 50
        return false
      evalTactic (← `(tactic| vloopfinishP))
      return true
    if m.isAppOf ``Leap.Host.Occurrence.MBody.call then
      let some ihd := (← getLCtx).findFromUserName? `ih | throwError "vrunLoopP: no ih"
      let nLives ← forallTelescopeReducing (← instantiateMVars ihd.type) fun xs _ => do
        -- xs: i, p, q, out, rest, call, hv, legal, live_1 .. live_k
        return xs.size - 8
      let lives ← (List.replicate nLives 0).toArray.mapM fun _ =>
        `(by first | vlive | vlive_arr | vlive_slice)
      evalTactic (← `(tactic|
        exact LoopPost.pre g0 (ih () _ _ _ _ (Leap.Host.Occurrence.MBody.evalWith_call_ok h) hv legal $lives*)))
      return true
    if m.isAppOf ``Leap.Host.Occurrence.MBody.ofBody then
      evalTactic (← `(tactic| replace h := Leap.Host.Occurrence.MBody.evalWith_ofBody_ok h))
      vrunPCore 200 advance
      return true
    if m.isAppOfArity ``Leap.Host.Occurrence.MBody.bind 8 then
      let lhs := m.getAppArgs[6]!
      if lhs.isAppOf ``Leap.Host.Occurrence.MBody.lift then
        evalTactic (← `(tactic| obtain ⟨_x, call, h⟩ := Leap.Host.PureRun.bind_lift_ok h))
        vcallLiftP
        return false
      if lhs.isAppOf ``Leap.Host.Occurrence.MBody.ofBody then
        evalTactic (← `(tactic| obtain ⟨_x, _mid, call, h⟩ := Leap.Host.PureRun.bind_body_ok h))
        vcallBodyP
        return false
      if lhs.isAppOfArity ``Leap.Host.Occurrence.MBody.bind 8 then
        evalTactic (← `(tactic| (
          obtain ⟨_y, _mid0, _h1, _htail⟩ := Leap.Host.Occurrence.MBody.evalWith_bind_ok h
          clear h
          have h := _h1
          clear _h1)))
        return false
      if lhs.isAppOf ``dite then
        let cond := lhs.getAppArgs[1]!
        let condStx ← Term.exprToSyntax cond
        evalTactic (← `(tactic| (
          by_cases _hc : $condStx <;> first
          | replace h := Layered.Check.mbody_evalWith_congr (congrFun (congrArg Leap.Host.Occurrence.MBody.bind (dite_eq_left _hc)) _) h
          | replace h := Layered.Check.mbody_evalWith_congr (congrFun (congrArg Leap.Host.Occurrence.MBody.bind (dite_eq_right _hc)) _) h)))
        return false
      if lhs.isAppOf ``ite then
        let cond := lhs.getAppArgs[1]!
        let condStx ← Term.exprToSyntax cond
        evalTactic (← `(tactic| (
          by_cases _hc : $condStx <;> first
          | replace h := Layered.Check.mbody_evalWith_congr (congrFun (congrArg Leap.Host.Occurrence.MBody.bind (ite_eq_left _hc)) _) h
          | replace h := Layered.Check.mbody_evalWith_congr (congrFun (congrArg Leap.Host.Occurrence.MBody.bind (ite_eq_right _hc)) _) h)))
        return false
      if ← vsplitBodyDiscrP lhs then return false
      throwError "vrunLoopP: unhandled MBody.bind lhs {lhs}"
    if m.isAppOf ``dite then
      let cond := m.getAppArgs[1]!
      let condStx ← Term.exprToSyntax cond
      evalTactic (← `(tactic| (
        by_cases _hc : $condStx <;> first
        | replace h := Layered.Check.mbody_evalWith_congr (dite_eq_left _hc) h
        | replace h := Layered.Check.mbody_evalWith_congr (dite_eq_right _hc) h)))
      return false
    if m.isAppOf ``ite then
      let cond := m.getAppArgs[1]!
      let condStx ← Term.exprToSyntax cond
      evalTactic (← `(tactic| (
        by_cases _hc : $condStx <;> first
        | replace h := Layered.Check.mbody_evalWith_congr (ite_eq_left _hc) h
        | replace h := Layered.Check.mbody_evalWith_congr (ite_eq_right _hc) h)))
      return false
    if ← vsplitBodyDiscrP m then return false
    throwError "vrunLoopP: unhandled mbody {m}"
  unless done do
    let gs ← getGoals
    let mut rest := []
    for gl in gs do
      setGoals [gl]
      evalTactic (← `(tactic| vsome))
      vrunLoopPCore fuel advance
      rest := rest ++ (← getGoals)
    setGoals rest

/-- Prove a `Twin.Body.Kernel.native.Verifier.*_loop` body inside `Body.mutual_spec`. -/
elab "vrunLoopP" : tactic => vrunLoopPCore 200

private def runVerifierFrameP (advance : TacticM Bool) : TacticM Unit := withMainContext do
  let some h := (← getLCtx).findFromUserName? `h | throwError "verifier frame: no h"
  let ty ← instantiateMVars h.type
  if (getEvalBody? ty).isSome then
    vrunPCore 200 advance
  else
    vrunLoopPCore 200 advance

/-- Check the initial segment of a run-level verifier method or loop frame. -/
elab "begin_verifier_frameP " decl:ident steps:num " : " ty:term " => " setup:tacticSeq : command =>
  Command.liftTermElabM <| addVerifierFramePart runVerifierFrameP decl.getId steps.getNat
    (some (ty, fun _ => evalTactic setup))

/-- Check the next segment of a run-level verifier frame. -/
elab "split_verifier_frameP " decl:ident steps:num : command =>
  Command.liftTermElabM <| addVerifierFramePart runVerifierFrameP decl.getId steps.getNat none

/-- Close a run-level frame with its saved proof and any remaining steps. -/
elab "finish_verifier_frameP " decl:ident : tactic =>
  finishVerifierFrame runVerifierFrameP decl.getId

end

set_option hygiene true

end Layered.Check
