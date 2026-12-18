module

public import Model.Step
public import SessionTheory.QuotSig
public import Metalean.SetSemantics.Consistency.RelativeSoundness

/-!
# Consistency under the standard axioms

`StandardAxioms` and `K_consistent`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Leap.SessionTheory (block_map saturate pi_conv apps_two apps_three quotTySpec quotMkSpec
  quotHeadSpec_type quotHeadSpec_mk ctx_alpha_rel_ok qApp qApp_conv tyArgs_typed mkArgs_typed
  rel_app2 var0_alpha)

/-! ### Seed model and `StandardAxioms` -/

/-- Standard set-theoretic model of the initial `PUnit` seed environment. -/
noncomputable def punitModel : Env.Model.{0} punitEnv :=
  Env.Model.nil.addInductive .nil (PUnit.wf Env.nil) punit_setSmall

/-- Every safe axiom row of `P` is one of the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) at its canonical statement. -/
def StandardAxioms (P : Pred) : Prop :=
  ∀ r ∈ P.rows, r.kind = .axiom →
    (r.name = `propext ∧ r.params = List.nil ∧ r.type = expectedType `propext List.nil) ∨
    (∃ u, r.name = `Classical.choice ∧ r.params = ([u]) ∧
      r.type = expectedType `Classical.choice ([u])) ∨
    (∃ u, r.name = `Quot.sound ∧ r.params = ([u]) ∧
      r.type = expectedType `Quot.sound ([u]))

/-! ### Syntactic inversion of `Expr.map` and canonical builtin blocks -/

private theorem expr_map_eq_sort {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {l : Level ℓ} (h : e.map pre = .sort l) : e = .sort l := by
  cases e with
  | sort l' => cases h; rfl
  | _ => cases h

private theorem expr_map_eq_var {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {v : Var n} (h : e.map pre = .var v) : e = .var v := by
  cases e with
  | var v' => cases h; rfl
  | _ => cases h

private theorem expr_map_eq_forallE {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {A : Expr ζ₂ ℓ n} {B : Expr ζ₂ ℓ (n + 1)}
    (h : e.map pre = .forallE A B) :
    ∃ A₀ B₀, e = .forallE A₀ B₀ ∧ A₀.map pre = A ∧ B₀.map pre = B := by
  cases e with
  | forallE A₀ B₀ => cases h; exact ⟨A₀, B₀, rfl, rfl, rfl⟩
  | _ => cases h

private theorem expr_map_eq_lam {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {A : Expr ζ₂ ℓ n} {b : Expr ζ₂ ℓ (n + 1)}
    (h : e.map pre = .lam A b) :
    ∃ A₀ b₀, e = .lam A₀ b₀ ∧ A₀.map pre = A ∧ b₀.map pre = b := by
  cases e with
  | lam A₀ b₀ => cases h; exact ⟨A₀, b₀, rfl, rfl, rfl⟩
  | _ => cases h

private theorem expr_map_eq_app {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {f a : Expr ζ₂ ℓ n}
    (h : e.map pre = .app f a) :
    ∃ f₀ a₀, e = .app f₀ a₀ ∧ f₀.map pre = f ∧ a₀.map pre = a := by
  cases e with
  | app f₀ a₀ => cases h; exact ⟨f₀, a₀, rfl, rfl, rfl⟩
  | _ => cases h

private theorem expr_map_eq_ind {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {ι : IndSig} {η : Head ζ₂ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ₂ ℓ n}
    (h : e.map pre = .ind η s ls ps is) :
    ∃ (η₀ : Head ζ₁ (.inductive ι)) (ps₀ : Fin ι.nparams → Expr ζ₁ ℓ n)
      (is₀ : Fin (ι.nindices s) → Expr ζ₁ ℓ n),
      e = .ind η₀ s ls ps₀ is₀ ∧ η₀.map pre = η ∧
      (∀ p, (ps₀ p).map pre = ps p) ∧ (∀ i, (is₀ i).map pre = is i) := by
  cases e with
  | ind η₀ s₀ ls₀ ps₀ is₀ =>
    cases h
    exact ⟨η₀, ps₀, is₀, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _ => cases h

private theorem expr_map_eq_quot {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {η : Head ζ₂ .quot} {u : Level ℓ} {α r : Expr ζ₂ ℓ n}
    (h : e.map pre = .quot η u α r) :
    ∃ (η₀ : Head ζ₁ .quot) (α₀ r₀ : Expr ζ₁ ℓ n),
      e = .quot η₀ u α₀ r₀ ∧ η₀.map pre = η ∧ α₀.map pre = α ∧ r₀.map pre = r := by
  cases e with
  | quot η₀ u₀ α₀ r₀ => cases h; exact ⟨η₀, α₀, r₀, rfl, rfl, rfl, rfl⟩
  | _ => cases h

private theorem expr_map_eq_quotMk {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {η : Head ζ₂ .quot} {u : Level ℓ} {α r a : Expr ζ₂ ℓ n}
    (h : e.map pre = .quotMk η u α r a) :
    ∃ (η₀ : Head ζ₁ .quot) (α₀ r₀ a₀ : Expr ζ₁ ℓ n),
      e = .quotMk η₀ u α₀ r₀ a₀ ∧ η₀.map pre = η ∧ α₀.map pre = α ∧ r₀.map pre = r ∧ a₀.map pre = a := by
  cases e with
  | quotMk η₀ u₀ α₀ r₀ a₀ => cases h; exact ⟨η₀, α₀, r₀, a₀, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases h

private theorem tele_eq_nil {α : Nat → Type*} {a : Nat} (t : Tele α a a) : t = .nil := by
  cases t with
  | nil => rfl
  | snoc t' _ => exact absurd t'.le (by omega)

private theorem eq_block_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂}
    {B : Inductive ζ₁ Eq.sig} (h : B.map pre = Eq.block) : B = Eq.block := by
  rcases B with ⟨params, indices, level, ctors, auxSorts⟩
  simp only [Inductive.map, Eq.block, Inductive.mk.injEq] at h
  obtain ⟨hp, hi, hl, hc, _⟩ := h
  subst hl
  have hparams : params = #t[.sort (.param ⟨0, by decide⟩), #0] := by
    cases params with | snoc p₀ t₁ =>
    cases p₀ with | snoc p₁ t₀ =>
    cases p₁
    simp only [Ctx.map, Tele.map, Tele.snoc.injEq, true_and] at hp
    have ht₀ := expr_map_eq_sort hp.1
    have ht₁ := expr_map_eq_var hp.2
    subst ht₀; subst ht₁; rfl
  have hindices : indices = fun _ => #t[#0] := by
    funext s
    match s with
    | ⟨0, _⟩ =>
      have hi0 := congrFun hi ⟨0, by decide⟩
      cases hidx : indices ⟨0, by decide⟩ with | snoc p₀ t₀ =>
      have hp0 := tele_eq_nil p₀
      subst hp0
      rw [hidx] at hi0
      simp only [Ctx.map, Tele.map, Tele.snoc.injEq, true_and] at hi0
      have ht₀ := expr_map_eq_var hi0
      subst ht₀; rfl
  have hctors : ctors = fun | ⟨0, _⟩, ⟨0, _⟩ => Eq.ctorDecl := by
    funext s c
    match s, c with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have hc0 := congrFun (congrFun hc ⟨0, by decide⟩) ⟨0, by decide⟩
      cases hcc : ctors ⟨0, by decide⟩ ⟨0, by decide⟩ with | mk ord rec tgt =>
      rw [hcc] at hc0
      simp only [Ctor.map, Eq.ctorDecl, Ctor.mk.injEq] at hc0
      congr 1
      · funext f; exact Fin.elim0 f
      · funext f; exact Fin.elim0 f
      · funext i
        match i with
        | ⟨0, _⟩ => exact expr_map_eq_var (congrFun hc0.2.2 ⟨0, by decide⟩)
  have haux : auxSorts = fun a => Fin.elim0 a := by funext a; exact Fin.elim0 a
  subst hparams; subst hindices; subst hctors; subst haux; rfl

private theorem iff_block_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂}
    {B : Inductive ζ₁ Iff.sig} (h : B.map pre = Iff.block) : B = Iff.block := by
  rcases B with ⟨params, indices, level, ctors, auxSorts⟩
  simp only [Inductive.map, Iff.block, Inductive.mk.injEq] at h
  obtain ⟨hp, hi, hl, hc, _⟩ := h
  subst hl
  have hparams : params = #t[.prop, .prop] := by
    cases params with | snoc p₀ t₁ =>
    cases p₀ with | snoc p₁ t₀ =>
    cases p₁
    simp only [Ctx.map, Tele.map, Tele.snoc.injEq, true_and] at hp
    have ht₀ := expr_map_eq_sort hp.1
    have ht₁ := expr_map_eq_sort hp.2
    subst ht₀; subst ht₁; rfl
  have hindices : indices = fun _ => .nil := by
    funext s
    match s with | ⟨0, _⟩ => exact tele_eq_nil (indices ⟨0, by decide⟩)
  have hctors : ctors = Iff.block.ctors := by
    funext s c
    match s, c with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have hc0 := congrFun (congrFun hc ⟨0, by decide⟩) ⟨0, by decide⟩
      cases hcc : ctors ⟨0, by decide⟩ ⟨0, by decide⟩ with | mk ord rec tgt =>
      rw [hcc] at hc0
      simp only [Ctor.map, Ctor.mk.injEq] at hc0
      congr 1
      · funext f
        match f with
        | ⟨0, _⟩ =>
          have hf0 := congrFun hc0.1 ⟨0, by decide⟩
          cases hof : ord ⟨0, by decide⟩ with | mk ty lv =>
          rw [hof] at hf0
          simp only [Field.map, Field.mk.injEq] at hf0
          obtain ⟨A₀, B₀, rfl, hA, hB⟩ := expr_map_eq_forallE hf0.1
          have hA' := expr_map_eq_var hA; have hB' := expr_map_eq_var hB
          subst hA'; subst hB'; rw [hf0.2]
        | ⟨1, _⟩ =>
          have hf1 := congrFun hc0.1 ⟨1, by decide⟩
          cases hof : ord ⟨1, by decide⟩ with | mk ty lv =>
          rw [hof] at hf1
          simp only [Field.map, Field.mk.injEq] at hf1
          obtain ⟨A₀, B₀, rfl, hA, hB⟩ := expr_map_eq_forallE hf1.1
          have hA' := expr_map_eq_var hA; have hB' := expr_map_eq_var hB
          subst hA'; subst hB'; rw [hf1.2]
      · funext f; exact Fin.elim0 f
      · funext i; exact Fin.elim0 i
  have haux : auxSorts = fun a => Fin.elim0 a := by funext a; exact Fin.elim0 a
  subst hparams; subst hindices; subst hctors; subst haux; rfl

private theorem nonempty_block_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂}
    {B : Inductive ζ₁ Nonempty.sig} (h : B.map pre = Nonempty.block) : B = Nonempty.block := by
  rcases B with ⟨params, indices, level, ctors, auxSorts⟩
  simp only [Inductive.map, Nonempty.block, Inductive.mk.injEq] at h
  obtain ⟨hp, hi, hl, hc, _⟩ := h
  subst hl
  have hparams : params = #t[.sort (.param ⟨0, by decide⟩)] := by
    cases params with | snoc p₀ t₀ =>
    cases p₀
    simp only [Ctx.map, Tele.map, Tele.snoc.injEq, true_and] at hp
    have ht₀ := expr_map_eq_sort hp
    subst ht₀; rfl
  have hindices : indices = fun _ => .nil := by
    funext s
    match s with | ⟨0, _⟩ => exact tele_eq_nil (indices ⟨0, by decide⟩)
  have hctors : ctors = Nonempty.block.ctors := by
    funext s c
    match s, c with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have hc0 := congrFun (congrFun hc ⟨0, by decide⟩) ⟨0, by decide⟩
      cases hcc : ctors ⟨0, by decide⟩ ⟨0, by decide⟩ with | mk ord rec tgt =>
      rw [hcc] at hc0
      simp only [Ctor.map, Ctor.mk.injEq] at hc0
      congr 1
      · funext f
        match f with
        | ⟨0, _⟩ =>
          have hf0 := congrFun hc0.1 ⟨0, by decide⟩
          cases hof : ord ⟨0, by decide⟩ with | mk ty lv =>
          rw [hof] at hf0
          simp only [Field.map, Field.mk.injEq] at hf0
          have hty := expr_map_eq_var hf0.1
          subst hty; rw [hf0.2]
      · funext f; exact Fin.elim0 f
      · funext i; exact Fin.elim0 i
  have haux : auxSorts = fun a => Fin.elim0 a := by funext a; exact Fin.elim0 a
  subst hparams; subst hindices; subst hctors; subst haux; rfl

/-! ### Explicit head terms and read-form expressions of the three standard axioms -/

private def iffHeadExpr {ζ : Sigs} (ηiff : Head ζ (.inductive Iff.sig)) : Expr ζ 0 0 :=
  .lam .prop (.lam .prop (.ind ηiff ⟨0, by decide⟩ ![] ![#0, #1] ![]))

private def eqHeadExpr {ζ : Sigs} {ℓ : Nat} (ηeq : Head ζ (.inductive Eq.sig)) (l : Level ℓ) :
    Expr ζ ℓ 0 :=
  .lam (.sort l) (.lam #0 (.lam #0 (.ind ηeq ⟨0, by decide⟩ (fun _ => l) ![#0, #1] ![#2])))

private def nonemptyHeadExpr {ζ : Sigs} (ηne : Head ζ (.inductive Nonempty.sig)) : Expr ζ 1 0 :=
  .lam (.sort (.param 0)) (.ind ηne ⟨0, by decide⟩ (fun _ => .param 0) ![#0] ![])

private theorem indHeadSpec_iff_eq {ζ : Sigs} {E : Env ζ} {ηiff : Head ζ (.inductive Iff.sig)}
    (hiff : (E.get ηiff).block = Iff.block) :
    (indHeadSpec E ηiff ⟨0, by decide⟩ ![]).term = iffHeadExpr ηiff := by
  dsimp only [HeadSpec.term, indHeadSpec, Inductive.argTele]
  rw [hiff]
  dsimp [Iff.block, Ctx.lam, Tele.foldr, iffHeadExpr]
  congr 1; congr 1; congr 1
  · funext p; match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · funext i; exact Fin.elim0 i

private theorem indHeadSpec_eq_eq {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {ηeq : Head ζ (.inductive Eq.sig)} (l : Level ℓ) (heq : (E.get ηeq).block = Eq.block) :
    (indHeadSpec E ηeq ⟨0, by decide⟩ (fun _ => l)).term = eqHeadExpr ηeq l := by
  dsimp only [HeadSpec.term, indHeadSpec, Inductive.argTele]
  rw [heq]
  dsimp [Eq.block, Ctx.lam, Tele.foldr, eqHeadExpr]
  congr 1; congr 1; congr 1; congr 1
  · funext p; match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · funext i; match i with | ⟨0, _⟩ => rfl

private theorem indHeadSpec_nonempty_eq {ζ : Sigs} {E : Env ζ}
    {ηne : Head ζ (.inductive Nonempty.sig)} (hne : (E.get ηne).block = Nonempty.block) :
    (indHeadSpec E ηne ⟨0, by decide⟩ (fun _ => .param 0)).term = nonemptyHeadExpr ηne := by
  dsimp only [HeadSpec.term, indHeadSpec, Inductive.argTele]
  rw [hne]
  dsimp [Nonempty.block, Ctx.lam, Tele.foldr, nonemptyHeadExpr]
  congr 1; congr 1
  · funext p; match p with | ⟨0, _⟩ => rfl
  · funext i; exact Fin.elim0 i

private def propextReadExpr {ζ : Sigs} (ηeq : Head ζ (.inductive Eq.sig))
    (ηiff : Head ζ (.inductive Iff.sig)) : Expr ζ 0 0 :=
  .forallE .prop
    (.forallE .prop
      (.forallE (.app (.app (iffHeadExpr ηiff).wkClosed #0) #1)
        (.app (.app (.app (eqHeadExpr ηeq (.succ .zero)).wkClosed .prop) #0) #1)))

private def choiceReadExpr {ζ : Sigs} (ηne : Head ζ (.inductive Nonempty.sig)) : Expr ζ 1 0 :=
  .forallE (.sort (.param 0))
    (.forallE (.app (nonemptyHeadExpr ηne).wkClosed #0) #0)

private def quotSoundReadExpr {ζ : Sigs} (ηeq : Head ζ (.inductive Eq.sig))
    (ηquot : Head ζ .quot) : Expr ζ 1 0 :=
  let u : Level 1 := .param ⟨0, by decide⟩
  .forallE (.sort u)
    (.forallE (Quot.relType #0)
      (.forallE #0
        (.forallE #0
          (.forallE (.app (.app #1 #2) #3)
            (.app
              (.app
                (.app (eqHeadExpr ηeq u).wkClosed
                  (.app (.app (quotTySpec ηquot u).term.wkClosed #0) #1))
                (.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2))
              (.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #3))))))

/-! ### Inverting `Expr.map` on `wkClosed` and the three read-form expressions -/

private def SimpleHeadExpr {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | _, .var _ | _, .sort _ => True
  | _, .lam A b | _, .forallE A b => SimpleHeadExpr A ∧ SimpleHeadExpr b
  | _, .ind _ _ _ ps is => (∀ p, SimpleHeadExpr (ps p)) ∧ (∀ i, SimpleHeadExpr (is i))
  | _, .quot _ _ α r => SimpleHeadExpr α ∧ SimpleHeadExpr r
  | _, .quotMk _ _ α r a => SimpleHeadExpr α ∧ SimpleHeadExpr r ∧ SimpleHeadExpr a
  | _, _ => False

private theorem SimpleHeadExpr.rename {ζ : Sigs} {ℓ m k : Nat} (r : Ren m k)
    {t : Expr ζ ℓ m} (hs : SimpleHeadExpr t) : SimpleHeadExpr (t.rename r) := by
  induction t generalizing k with
  | var _ | sort _ => trivial
  | lam _ _ ihA ihb => exact ⟨ihA r hs.1, ihb r.lift hs.2⟩
  | forallE _ _ ihA ihb => exact ⟨ihA r hs.1, ihb r.lift hs.2⟩
  | ind _ _ _ _ _ ihp ihi => exact ⟨fun p => ihp p r (hs.1 p), fun i => ihi i r (hs.2 i)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα r hs.1, ihr r hs.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα r hs.1, ihr r hs.2.1, iha r hs.2.2⟩
  | app _ _ | const _ _ | ctor _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
  | quotLift _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ | letE _ _ _ => cases hs

private theorem expr_rename_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ : Nat}
    {m k : Nat} (r : Ren m k) {t : Expr ζ₂ ℓ m} (hs : SimpleHeadExpr t)
    {e : Expr ζ₁ ℓ k} (h : e.map pre = t.rename r) :
    ∃ e₀ : Expr ζ₁ ℓ m, e = e₀.rename r ∧ e₀.map pre = t := by
  induction t generalizing k with
  | var v =>
    obtain rfl := expr_map_eq_var h
    exact ⟨.var v, rfl, rfl⟩
  | sort l =>
    obtain rfl := expr_map_eq_sort h
    exact ⟨.sort l, rfl, rfl⟩
  | lam A b ihA ihb =>
    obtain ⟨A₀, b₀, rfl, hA, hb⟩ := expr_map_eq_lam h
    obtain ⟨A₁, rfl, hA₁⟩ := ihA r hs.1 hA
    obtain ⟨b₁, rfl, hb₁⟩ := ihb r.lift hs.2 hb
    exact ⟨.lam A₁ b₁, rfl, by change Expr.lam (A₁.map pre) (b₁.map pre) = _; rw [hA₁, hb₁]⟩
  | forallE A B ihA ihB =>
    obtain ⟨A₀, B₀, rfl, hA, hB⟩ := expr_map_eq_forallE h
    obtain ⟨A₁, rfl, hA₁⟩ := ihA r hs.1 hA
    obtain ⟨B₁, rfl, hB₁⟩ := ihB r.lift hs.2 hB
    exact ⟨.forallE A₁ B₁, rfl, by change Expr.forallE (A₁.map pre) (B₁.map pre) = _; rw [hA₁, hB₁]⟩
  | ind η s ls ps is ihp ihi =>
    obtain ⟨η₀, ps₀, is₀, rfl, hη, hps, his⟩ := expr_map_eq_ind h
    have hp := fun p => ihp p r (hs.1 p) (hps p)
    have hi := fun i => ihi i r (hs.2 i) (his i)
    choose ps₁ hpsR hpsM using hp
    choose is₁ hisR hisM using hi
    refine ⟨.ind η₀ s ls ps₁ is₁, ?_, ?_⟩
    · change Expr.ind η₀ s ls ps₀ is₀ = Expr.ind η₀ s ls (fun p => (ps₁ p).rename r) (fun i => (is₁ i).rename r)
      congr 1
      · funext p; exact hpsR p
      · funext i; exact hisR i
    · change Expr.ind (η₀.map pre) s ls (fun p => (ps₁ p).map pre) (fun i => (is₁ i).map pre) = Expr.ind η s ls ps is
      rw [hη]; congr 1
      · funext p; exact hpsM p
      · funext i; exact hisM i
  | quot η u α r' ihα ihr =>
    obtain ⟨η₀, α₀, r₀, rfl, hη, hα, hr⟩ := expr_map_eq_quot h
    obtain ⟨α₁, rfl, hα₁⟩ := ihα r hs.1 hα
    obtain ⟨r₁, rfl, hr₁⟩ := ihr r hs.2 hr
    exact ⟨.quot η₀ u α₁ r₁, rfl, by change Expr.quot (η₀.map pre) u (α₁.map pre) (r₁.map pre) = _; rw [hη, hα₁, hr₁]⟩
  | quotMk η u α r' a ihα ihr iha =>
    obtain ⟨η₀, α₀, r₀, a₀, rfl, hη, hα, hr, ha⟩ := expr_map_eq_quotMk h
    obtain ⟨α₁, rfl, hα₁⟩ := ihα r hs.1 hα
    obtain ⟨r₁, rfl, hr₁⟩ := ihr r hs.2.1 hr
    obtain ⟨a₁, rfl, ha₁⟩ := iha r hs.2.2 ha
    exact ⟨.quotMk η₀ u α₁ r₁ a₁, rfl, by change Expr.quotMk (η₀.map pre) u (α₁.map pre) (r₁.map pre) (a₁.map pre) = _; rw [hη, hα₁, hr₁, ha₁]⟩
  | app _ _ | const _ _ | ctor _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
  | quotLift _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ | letE _ _ _ => cases hs

private theorem SimpleHeadExpr.wkClosed {ζ : Sigs} {ℓ : Nat} {t : Expr ζ ℓ 0}
    (hs : SimpleHeadExpr t) : ∀ {n : Nat}, SimpleHeadExpr (t.wkClosed (n := n))
  | 0 => hs
  | n + 1 => SimpleHeadExpr.rename (Ren.wkFrom n) (SimpleHeadExpr.wkClosed hs)

private theorem expr_wkClosed_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ : Nat}
    {t : Expr ζ₂ ℓ 0} (hs : SimpleHeadExpr t) :
    ∀ {n : Nat} {e : Expr ζ₁ ℓ n}, e.map pre = t.wkClosed →
      ∃ e₀ : Expr ζ₁ ℓ 0, e = e₀.wkClosed ∧ e₀.map pre = t
  | 0, e, h => ⟨e, rfl, h⟩
  | n + 1, e, h => by
    have h' : e.map pre = (t.wkClosed (n := n)).rename (Ren.wkFrom n) := h
    obtain ⟨e', rfl, he'⟩ := expr_rename_of_map (Ren.wkFrom n) (SimpleHeadExpr.wkClosed hs) h'
    obtain ⟨e₀, rfl, he₀⟩ := expr_wkClosed_of_map hs he'
    exact ⟨e₀, rfl, he₀⟩

private theorem iffHeadExpr_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {n : Nat}
    {e : Expr ζ₁ 0 n} {ηiff : Head ζ₂ (.inductive Iff.sig)}
    (h : e.map pre = (iffHeadExpr ηiff).wkClosed) :
    ∃ ηiff₀ : Head ζ₁ (.inductive Iff.sig),
      ηiff₀.map pre = ηiff ∧ e = (iffHeadExpr ηiff₀).wkClosed := by
  have hs : SimpleHeadExpr (iffHeadExpr ηiff) := by
    refine ⟨trivial, trivial, fun p => ?_, fun i => Fin.elim0 i⟩
    match p with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial
  obtain ⟨e₀, rfl, h0⟩ := expr_wkClosed_of_map hs h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_lam h0
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_lam hb₁
  obtain rfl := expr_map_eq_sort hA₂
  obtain ⟨η₀, ps₀, is₀, rfl, hη, hps, his⟩ := expr_map_eq_ind hb₂
  have hps' : ps₀ = ![#0, #1] := by
    funext p
    match p with
    | ⟨0, _⟩ => exact expr_map_eq_var (hps ⟨0, by decide⟩)
    | ⟨1, _⟩ => exact expr_map_eq_var (hps ⟨1, by decide⟩)
  have his' : is₀ = ![] := by funext i; exact Fin.elim0 i
  subst hps'; subst his'
  exact ⟨η₀, hη, rfl⟩

private theorem eqHeadExpr_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {ℓ n : Nat}
    {e : Expr ζ₁ ℓ n} {ηeq : Head ζ₂ (.inductive Eq.sig)} {l : Level ℓ}
    (h : e.map pre = (eqHeadExpr ηeq l).wkClosed) :
    ∃ ηeq₀ : Head ζ₁ (.inductive Eq.sig),
      ηeq₀.map pre = ηeq ∧ e = (eqHeadExpr ηeq₀ l).wkClosed := by
  have hs : SimpleHeadExpr (eqHeadExpr ηeq l) := by
    refine ⟨trivial, trivial, trivial, fun p => ?_, fun i => ?_⟩
    · match p with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial
    · match i with | ⟨0, _⟩ => trivial
  obtain ⟨e₀, rfl, h0⟩ := expr_wkClosed_of_map hs h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_lam h0
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_lam hb₁
  obtain rfl := expr_map_eq_var hA₂
  obtain ⟨A₃, b₃, rfl, hA₃, hb₃⟩ := expr_map_eq_lam hb₂
  obtain rfl := expr_map_eq_var hA₃
  obtain ⟨η₀, ps₀, is₀, rfl, hη, hps, his⟩ := expr_map_eq_ind hb₃
  have hps' : ps₀ = ![#0, #1] := by
    funext p
    match p with
    | ⟨0, _⟩ => exact expr_map_eq_var (hps ⟨0, by decide⟩)
    | ⟨1, _⟩ => exact expr_map_eq_var (hps ⟨1, by decide⟩)
  have his' : is₀ = ![#2] := by
    funext i
    match i with
    | ⟨0, _⟩ => exact expr_map_eq_var (his ⟨0, by decide⟩)
  subst hps'; subst his'
  exact ⟨η₀, hη, rfl⟩

private theorem nonemptyHeadExpr_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {n : Nat}
    {e : Expr ζ₁ 1 n} {ηne : Head ζ₂ (.inductive Nonempty.sig)}
    (h : e.map pre = (nonemptyHeadExpr ηne).wkClosed) :
    ∃ ηne₀ : Head ζ₁ (.inductive Nonempty.sig),
      ηne₀.map pre = ηne ∧ e = (nonemptyHeadExpr ηne₀).wkClosed := by
  have hs : SimpleHeadExpr (nonemptyHeadExpr ηne) := by
    refine ⟨trivial, fun p => ?_, fun i => Fin.elim0 i⟩
    match p with | ⟨0, _⟩ => trivial
  obtain ⟨e₀, rfl, h0⟩ := expr_wkClosed_of_map hs h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_lam h0
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨η₀, ps₀, is₀, rfl, hη, hps, his⟩ := expr_map_eq_ind hb₁
  have hps' : ps₀ = ![#0] := by
    funext p
    match p with | ⟨0, _⟩ => exact expr_map_eq_var (hps ⟨0, by decide⟩)
  have his' : is₀ = ![] := by funext i; exact Fin.elim0 i
  subst hps'; subst his'
  exact ⟨η₀, hη, rfl⟩

private theorem quotTySpec_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {n : Nat}
    {e : Expr ζ₁ 1 n} {ηq : Head ζ₂ .quot} {u : Level 1}
    (h : e.map pre = (quotTySpec ηq u).term.wkClosed) :
    ∃ ηq₀ : Head ζ₁ .quot,
      ηq₀.map pre = ηq ∧ e = (quotTySpec ηq₀ u).term.wkClosed := by
  have hs : SimpleHeadExpr (quotTySpec ηq u).term := by
    exact ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  obtain ⟨e₀, rfl, h0⟩ := expr_wkClosed_of_map hs h
  dsimp only [quotTySpec, HeadSpec.term, Ctx.lam, Tele.foldr, Quot.relType] at h0
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_lam h0
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_lam hb₁
  obtain ⟨R₁, Rb₁, rfl, hR₁, hRb₁⟩ := expr_map_eq_forallE hA₂
  obtain rfl := expr_map_eq_var hR₁
  obtain ⟨R₂, Rb₂, rfl, hR₂, hRb₂⟩ := expr_map_eq_forallE hRb₁
  obtain rfl := expr_map_eq_var hR₂
  obtain rfl := expr_map_eq_sort hRb₂
  obtain ⟨η₀, α₀, r₀, rfl, hη, hα, hr⟩ := expr_map_eq_quot hb₂
  obtain rfl := expr_map_eq_var hα
  obtain rfl := expr_map_eq_var hr
  exact ⟨η₀, hη, rfl⟩

private theorem quotMkSpec_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {n : Nat}
    {e : Expr ζ₁ 1 n} {ηq : Head ζ₂ .quot} {u : Level 1}
    (h : e.map pre = (quotMkSpec ηq u).term.wkClosed) :
    ∃ ηq₀ : Head ζ₁ .quot,
      ηq₀.map pre = ηq ∧ e = (quotMkSpec ηq₀ u).term.wkClosed := by
  have hs : SimpleHeadExpr (quotMkSpec ηq u).term := by
    exact ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
  obtain ⟨e₀, rfl, h0⟩ := expr_wkClosed_of_map hs h
  dsimp only [quotMkSpec, HeadSpec.term, Ctx.lam, Tele.foldr, Quot.relType] at h0
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_lam h0
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_lam hb₁
  obtain ⟨R₁, Rb₁, rfl, hR₁, hRb₁⟩ := expr_map_eq_forallE hA₂
  obtain rfl := expr_map_eq_var hR₁
  obtain ⟨R₂, Rb₂, rfl, hR₂, hRb₂⟩ := expr_map_eq_forallE hRb₁
  obtain rfl := expr_map_eq_var hR₂
  obtain rfl := expr_map_eq_sort hRb₂
  obtain ⟨A₃, b₃, rfl, hA₃, hb₃⟩ := expr_map_eq_lam hb₂
  obtain rfl := expr_map_eq_var hA₃
  obtain ⟨η₀, α₀, r₀, a₀, rfl, hη, hα, hr, ha⟩ := expr_map_eq_quotMk hb₃
  obtain rfl := expr_map_eq_var hα
  obtain rfl := expr_map_eq_var hr
  obtain rfl := expr_map_eq_var ha
  exact ⟨η₀, hη, rfl⟩

private theorem head_map_inj {ζ₁ ζ₂ : Sigs} {sig : Sig} (pre : ζ₁ ⟶ ζ₂) :
    Function.Injective (Head.map pre : Head ζ₁ sig → Head ζ₂ sig) := by
  induction pre with
  | refl => intro a b h; exact h
  | step _ ih =>
    intro a b h
    exact ih (Head.there.inj h)

private theorem propextReadExpr_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂}
    {ty : Expr ζ₁ 0 0} {ηeq : Head ζ₂ (.inductive Eq.sig)}
    {ηiff : Head ζ₂ (.inductive Iff.sig)}
    (h : ty.map pre = propextReadExpr ηeq ηiff) :
    ∃ (ηeq₀ : Head ζ₁ (.inductive Eq.sig)) (ηiff₀ : Head ζ₁ (.inductive Iff.sig)),
      ηeq₀.map pre = ηeq ∧ ηiff₀.map pre = ηiff ∧ ty = propextReadExpr ηeq₀ ηiff₀ := by
  simp only [propextReadExpr] at h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_forallE h
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_forallE hb₁
  obtain rfl := expr_map_eq_sort hA₂
  obtain ⟨A₃, b₃, rfl, hA₃, hb₃⟩ := expr_map_eq_forallE hb₂
  obtain ⟨f₁, a₁, rfl, hf₁, ha₁⟩ := expr_map_eq_app hA₃
  obtain ⟨f₂, a₂, rfl, hf₂, ha₂⟩ := expr_map_eq_app hf₁
  obtain ⟨ηiff₀, hηiff, rfl⟩ := iffHeadExpr_of_map hf₂
  obtain rfl := expr_map_eq_var ha₂
  obtain rfl := expr_map_eq_var ha₁
  obtain ⟨g₁, x₁, rfl, hg₁, hx₁⟩ := expr_map_eq_app hb₃
  obtain ⟨g₂, x₂, rfl, hg₂, hx₂⟩ := expr_map_eq_app hg₁
  obtain ⟨g₃, x₃, rfl, hg₃, hx₃⟩ := expr_map_eq_app hg₂
  obtain ⟨ηeq₀, hηeq, rfl⟩ := eqHeadExpr_of_map hg₃
  obtain rfl := expr_map_eq_sort hx₃
  obtain rfl := expr_map_eq_var hx₂
  obtain rfl := expr_map_eq_var hx₁
  exact ⟨ηeq₀, ηiff₀, hηeq, hηiff, rfl⟩

private theorem choiceReadExpr_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂}
    {ty : Expr ζ₁ 1 0} {ηne : Head ζ₂ (.inductive Nonempty.sig)}
    (h : ty.map pre = choiceReadExpr ηne) :
    ∃ ηne₀ : Head ζ₁ (.inductive Nonempty.sig),
      ηne₀.map pre = ηne ∧ ty = choiceReadExpr ηne₀ := by
  simp only [choiceReadExpr] at h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_forallE h
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_forallE hb₁
  obtain ⟨f₁, a₁, rfl, hf₁, ha₁⟩ := expr_map_eq_app hA₂
  obtain ⟨ηne₀, hηne, rfl⟩ := nonemptyHeadExpr_of_map hf₁
  obtain rfl := expr_map_eq_var ha₁
  obtain rfl := expr_map_eq_var hb₂
  exact ⟨ηne₀, hηne, rfl⟩

private theorem quotSoundReadExpr_of_map {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂}
    {ty : Expr ζ₁ 1 0} {ηeq : Head ζ₂ (.inductive Eq.sig)} {ηquot : Head ζ₂ .quot}
    (h : ty.map pre = quotSoundReadExpr ηeq ηquot) :
    ∃ (ηeq₀ : Head ζ₁ (.inductive Eq.sig)) (ηquot₀ : Head ζ₁ .quot),
      ηeq₀.map pre = ηeq ∧ ηquot₀.map pre = ηquot ∧ ty = quotSoundReadExpr ηeq₀ ηquot₀ := by
  simp only [quotSoundReadExpr, Quot.relType] at h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := expr_map_eq_forallE h
  obtain rfl := expr_map_eq_sort hA₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := expr_map_eq_forallE hb₁
  obtain ⟨R₁, Rb₁, rfl, hR₁, hRb₁⟩ := expr_map_eq_forallE hA₂
  obtain rfl := expr_map_eq_var hR₁
  obtain ⟨R₂, Rb₂, rfl, hR₂, hRb₂⟩ := expr_map_eq_forallE hRb₁
  obtain rfl := expr_map_eq_var hR₂
  obtain rfl := expr_map_eq_sort hRb₂
  obtain ⟨A₃, b₃, rfl, hA₃, hb₃⟩ := expr_map_eq_forallE hb₂
  obtain rfl := expr_map_eq_var hA₃
  obtain ⟨A₄, b₄, rfl, hA₄, hb₄⟩ := expr_map_eq_forallE hb₃
  obtain rfl := expr_map_eq_var hA₄
  obtain ⟨A₅, b₅, rfl, hA₅, hb₅⟩ := expr_map_eq_forallE hb₄
  obtain ⟨r₁, ra₁, rfl, hr₁, hra₁⟩ := expr_map_eq_app hA₅
  obtain ⟨r₂, ra₂, rfl, hr₂, hra₂⟩ := expr_map_eq_app hr₁
  obtain rfl := expr_map_eq_var hr₂
  obtain rfl := expr_map_eq_var hra₂
  obtain rfl := expr_map_eq_var hra₁
  obtain ⟨e₁, y₁, rfl, he₁, hy₁⟩ := expr_map_eq_app hb₅
  obtain ⟨e₂, x₁, rfl, he₂, hx₁⟩ := expr_map_eq_app he₁
  obtain ⟨e₃, q₁, rfl, he₃, hq₁⟩ := expr_map_eq_app he₂
  obtain ⟨ηeq₀, hηeq, rfl⟩ := eqHeadExpr_of_map he₃
  obtain ⟨qf₁, qa₁, rfl, hqf₁, hqa₁⟩ := expr_map_eq_app hq₁
  obtain ⟨qf₂, qa₂, rfl, hqf₂, hqa₂⟩ := expr_map_eq_app hqf₁
  obtain ⟨ηq₀, hηq₀, rfl⟩ := quotTySpec_of_map hqf₂
  obtain rfl := expr_map_eq_var hqa₂
  obtain rfl := expr_map_eq_var hqa₁
  obtain ⟨mf₁, ma₁, rfl, hmf₁, hma₁⟩ := expr_map_eq_app hx₁
  obtain ⟨mf₂, ma₂, rfl, hmf₂, hma₂⟩ := expr_map_eq_app hmf₁
  obtain ⟨mf₃, ma₃, rfl, hmf₃, hma₃⟩ := expr_map_eq_app hmf₂
  obtain ⟨ηq₁, hηq₁, rfl⟩ := quotMkSpec_of_map hmf₃
  obtain rfl := expr_map_eq_var hma₃
  obtain rfl := expr_map_eq_var hma₂
  obtain rfl := expr_map_eq_var hma₁
  obtain ⟨nf₁, na₁, rfl, hnf₁, hna₁⟩ := expr_map_eq_app hy₁
  obtain ⟨nf₂, na₂, rfl, hnf₂, hna₂⟩ := expr_map_eq_app hnf₁
  obtain ⟨nf₃, na₃, rfl, hnf₃, hna₃⟩ := expr_map_eq_app hnf₂
  obtain ⟨ηq₂, hηq₂, rfl⟩ := quotMkSpec_of_map hnf₃
  obtain rfl := expr_map_eq_var hna₃
  obtain rfl := expr_map_eq_var hna₂
  obtain rfl := expr_map_eq_var hna₁
  have h1 : ηq₁ = ηq₀ := head_map_inj pre (hηq₁.trans hηq₀.symm)
  have h2 : ηq₂ = ηq₀ := head_map_inj pre (hηq₂.trans hηq₀.symm)
  cases h1; cases h2
  exact ⟨ηeq₀, ηq₀, hηeq, hηq₀, rfl⟩

/-! ### Converting the three read-form expressions to `ClassicalEnv`'s canonical types -/

private theorem eqHeadExpr_conv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {ηeq : Head ζ (.inductive Eq.sig)} (l : Level ℓ)
    (heq : (E.get ηeq).block = Eq.block) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {β x y : Expr ζ ℓ n} (hβ : E[Γ] ⊢ β : .sort l) (hx : E[Γ] ⊢ x : β) (hy : E[Γ] ⊢ y : β) :
    E[Γ] ⊢ .app (.app (.app (eqHeadExpr ηeq l).wkClosed β) x) y ≡
      Quot.eqApp ηeq l β x y : .sort .zero := by
  let ls : Fin 1 → Level ℓ := fun _ => l
  obtain ⟨hTele, hBody⟩ := indHeadSpec_wf (E := E) (η := ηeq) (s := ⟨0, by decide⟩) (ls := ls) hE
  have hxs : E[Γ] ⊢ ![β, x, y] ⊣ (indHeadSpec E ηeq ⟨0, by decide⟩ ls).tele := by
    change E[Γ] ⊢ ![β, x, y] ⊣ ((E.get ηeq).block.argTele ⟨0, by decide⟩){ls}
    rw [heq]
    intro v
    match v with
    | ⟨0, _⟩ => exact hβ
    | ⟨1, _⟩ => exact hx
    | ⟨2, _⟩ => exact hy
  have h := saturate hE hΓ (indHeadSpec E ηeq ⟨0, by decide⟩ ls) hTele hBody hxs
  have h' : E[Γ] ⊢ .app (.app (.app (eqHeadExpr ηeq l).wkClosed β) x) y ≡
      (indHeadSpec E ηeq ⟨0, by decide⟩ ls).body.subst ![β, x, y] :
      (indHeadSpec E ηeq ⟨0, by decide⟩ ls).ret.subst ![β, x, y] := by
    rw [← indHeadSpec_eq_eq l heq]
    exact h
  have hret : (indHeadSpec E ηeq ⟨0, by decide⟩ ls).ret.subst ![β, x, y] = .sort .zero := by
    simp [indHeadSpec, heq, Eq.block]
  rw [hret] at h'
  have hbody : (indHeadSpec E ηeq ⟨0, by decide⟩ ls).body.subst ![β, x, y] = Quot.eqApp ηeq l β x y := by
    change Expr.ind ηeq ⟨0, by decide⟩ ls _ _ = Expr.ind ηeq ⟨0, by decide⟩ ![l] ![β, x] ![y]
    congr 1
    · funext i; match i with | ⟨0, _⟩ => rfl
    · funext p; match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · funext i; match i with | ⟨0, _⟩ => rfl
  rwa [hbody] at h'

private theorem iffHeadExpr_conv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {n : Nat}
    {ηiff : Head ζ (.inductive Iff.sig)} (hiff : (E.get ηiff).block = Iff.block)
    {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {a b : Expr ζ 0 n}
    (ha : E[Γ] ⊢ a : .prop) (hb : E[Γ] ⊢ b : .prop) :
    E[Γ] ⊢ .app (.app (iffHeadExpr ηiff).wkClosed a) b ≡
      .ind ηiff ⟨0, by decide⟩ ![] ![a, b] ![] : .sort .zero := by
  obtain ⟨hTele, hBody⟩ := indHeadSpec_wf (E := E) (η := ηiff) (s := ⟨0, by decide⟩) (ls := ![]) hE
  have hxs : E[Γ] ⊢ ![a, b] ⊣ (indHeadSpec E ηiff ⟨0, by decide⟩ ![]).tele := by
    change E[Γ] ⊢ ![a, b] ⊣ ((E.get ηiff).block.argTele ⟨0, by decide⟩){![]}
    rw [hiff]
    intro v
    match v with
    | ⟨0, _⟩ => exact ha
    | ⟨1, _⟩ => exact hb
  have h := saturate hE hΓ (indHeadSpec E ηiff ⟨0, by decide⟩ ![]) hTele hBody hxs
  have h' : E[Γ] ⊢ .app (.app (iffHeadExpr ηiff).wkClosed a) b ≡
      (indHeadSpec E ηiff ⟨0, by decide⟩ ![]).body.subst ![a, b] :
      (indHeadSpec E ηiff ⟨0, by decide⟩ ![]).ret.subst ![a, b] := by
    rw [← indHeadSpec_iff_eq hiff]
    exact h
  have hret : (indHeadSpec E ηiff ⟨0, by decide⟩ ![]).ret.subst ![a, b] = .sort .zero := by
    simp [indHeadSpec, hiff, Iff.block]
  rw [hret] at h'
  have hbody : (indHeadSpec E ηiff ⟨0, by decide⟩ ![]).body.subst ![a, b] =
      .ind ηiff ⟨0, by decide⟩ ![] ![a, b] ![] := by
    change Expr.ind ηiff ⟨0, by decide⟩ ![] _ _ = Expr.ind ηiff ⟨0, by decide⟩ ![] ![a, b] ![]
    congr 1
    · funext p; match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rwa [hbody] at h'

private theorem nonemptyHeadExpr_conv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {n : Nat}
    {ηne : Head ζ (.inductive Nonempty.sig)} (hne : (E.get ηne).block = Nonempty.block)
    {Γ : Ctx ζ 1 0 n} (hΓ : E[Γ] ⊢ ok) {α : Expr ζ 1 n}
    (hα : E[Γ] ⊢ α : .sort (.param 0)) :
    E[Γ] ⊢ .app (nonemptyHeadExpr ηne).wkClosed α ≡
      .ind ηne ⟨0, by decide⟩ (fun _ => .param 0) ![α] ![] : .sort .zero := by
  let ls : Fin 1 → Level 1 := fun _ => .param 0
  obtain ⟨hTele, hBody⟩ := indHeadSpec_wf (E := E) (η := ηne) (s := ⟨0, by decide⟩) (ls := ls) hE
  have hxs : E[Γ] ⊢ ![α] ⊣ (indHeadSpec E ηne ⟨0, by decide⟩ ls).tele := by
    change E[Γ] ⊢ ![α] ⊣ ((E.get ηne).block.argTele ⟨0, by decide⟩){ls}
    rw [hne]
    intro v
    match v with
    | ⟨0, _⟩ => exact hα
  have h := saturate hE hΓ (indHeadSpec E ηne ⟨0, by decide⟩ ls) hTele hBody hxs
  have h' : E[Γ] ⊢ .app (nonemptyHeadExpr ηne).wkClosed α ≡
      (indHeadSpec E ηne ⟨0, by decide⟩ ls).body.subst ![α] :
      (indHeadSpec E ηne ⟨0, by decide⟩ ls).ret.subst ![α] := by
    rw [← indHeadSpec_nonempty_eq hne]
    exact h
  have hret : (indHeadSpec E ηne ⟨0, by decide⟩ ls).ret.subst ![α] = .sort .zero := by
    simp [indHeadSpec, hne, Nonempty.block]
  rw [hret] at h'
  have hbody : (indHeadSpec E ηne ⟨0, by decide⟩ ls).body.subst ![α] =
      .ind ηne ⟨0, by decide⟩ (fun _ => .param 0) ![α] ![] := by
    change Expr.ind ηne ⟨0, by decide⟩ (fun _ => .param 0) _ _ = Expr.ind ηne ⟨0, by decide⟩ (fun _ => .param 0) ![α] ![]
    congr 1
    · funext p; match p with | ⟨0, _⟩ => rfl
  rwa [hbody] at h'

private theorem propextReadExpr_conv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
    (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block) :
    E[.nil] ⊢ propextReadExpr ηeq ηiff ≡ ClassicalEnv.propextType ηeq ηiff typ := by
  let Γ1 : Ctx ζ 0 0 1 := #t[.prop]
  let Γ2 : Ctx ζ 0 0 2 := #t[.prop, .prop]
  have hΓ1 : E[Γ1] ⊢ ok := (.nil : E[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩
  have hΓ2 : E[Γ2] ⊢ ok := hΓ1.snoc ⟨_, .sortDF⟩
  have ha2 : E[Γ2] ⊢ (#0 : Expr ζ 0 2) : .prop := by
    have h := hΓ2.var ⟨0, by decide⟩
    exact h
  have hb2 : E[Γ2] ⊢ (#1 : Expr ζ 0 2) : .prop := by
    have h := hΓ2.var ⟨1, by decide⟩
    exact h
  have hIff := iffHeadExpr_conv hE hiff hΓ2 ha2 hb2
  let Γ3 := Γ2.snoc (.app (.app (iffHeadExpr ηiff).wkClosed #0) #1)
  have hΓ3 : E[Γ3] ⊢ ok := hΓ2.snoc ⟨_, hIff.left⟩
  have ha3 : E[Γ3] ⊢ (#0 : Expr ζ 0 3) : .prop := by
    have h := hΓ3.var ⟨0, by decide⟩
    exact h
  have hb3 : E[Γ3] ⊢ (#1 : Expr ζ 0 3) : .prop := by
    have h := hΓ3.var ⟨1, by decide⟩
    exact h
  have hEq : E[Γ3] ⊢ .app (.app (.app (eqHeadExpr ηeq (.succ .zero)).wkClosed .prop) #0) #1 ≡
      .ind ηeq ⟨0, by decide⟩ (fun _ => .succ .zero) ![.prop, #0] ![#1] : .sort .zero := by
    have h := eqHeadExpr_conv hE (.succ .zero) heq hΓ3 .sortDF ha3 hb3
    have hls : (![Level.succ Level.zero] : Fin 1 → Level 0) = fun _ => .succ .zero := by
      funext i; match i with | ⟨0, _⟩ => rfl
    simpa [Quot.eqApp, hls] using h
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  exact pi_conv hIff.left (TypeEq.ofDefEq hIff) (TypeEq.ofDefEq hEq)

private theorem choiceReadExpr_conv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ηne : Head ζ (.inductive Nonempty.sig)} (hne : (E.get ηne).block = Nonempty.block) :
    E[.nil] ⊢ choiceReadExpr ηne ≡ ClassicalEnv.classicalChoiceType ηne typ := by
  let u : Level 1 := .param 0
  let Γ1 : Ctx ζ 1 0 1 := #t[.sort u]
  have hΓ1 : E[Γ1] ⊢ ok := (.nil : E[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩
  have hα1 : E[Γ1] ⊢ (#0 : Expr ζ 1 1) : .sort u := var0_alpha u
  have hNe := nonemptyHeadExpr_conv hE hne hΓ1 hα1
  let Γ2 := Γ1.snoc (.app (nonemptyHeadExpr ηne).wkClosed #0)
  have hΓ2 : E[Γ2] ⊢ ok := hΓ1.snoc ⟨_, hNe.left⟩
  have hα2 : E[Γ2] ⊢ (#0 : Expr ζ 1 2) : .sort u := by
    have h := hΓ2.var ⟨0, by decide⟩
    exact h
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  exact pi_conv hNe.left (TypeEq.ofDefEq hNe) (IsType.typeEq ⟨_, hα2⟩)

private theorem quotSoundReadExpr_conv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}
    (heq : (E.get ηeq).block = Eq.block) :
    E[.nil] ⊢ quotSoundReadExpr ηeq ηquot ≡ ClassicalEnv.quotSoundType ηeq ηquot typ := by
  let u : Level 1 := .param ⟨0, by decide⟩
  let Γ2 : Ctx ζ 1 0 2 := #t[.sort u, Quot.relType #0]
  have hΓ2 : E[Γ2] ⊢ ok := ctx_alpha_rel_ok u
  have hα2 : E[Γ2] ⊢ (#0 : Expr ζ 1 2) : .sort u := by
    have h := hΓ2.var ⟨0, by decide⟩
    exact h
  let Γ3 := Γ2.snoc #0
  have hΓ3 : E[Γ3] ⊢ ok := hΓ2.snoc ⟨_, hα2⟩
  have hα3 : E[Γ3] ⊢ (#0 : Expr ζ 1 3) : .sort u := by
    have h := hΓ3.var ⟨0, by decide⟩
    exact h
  let Γ4 := Γ3.snoc #0
  have hΓ4 : E[Γ4] ⊢ ok := hΓ3.snoc ⟨_, hα3⟩
  have hα4 : E[Γ4] ⊢ (#0 : Expr ζ 1 4) : .sort u := by
    have h := hΓ4.var ⟨0, by decide⟩
    exact h
  have hr4 : E[Γ4] ⊢ (#1 : Expr ζ 1 4) : Quot.relType #0 := by
    have h := hΓ4.var ⟨1, by decide⟩
    exact h
  have hx4 : E[Γ4] ⊢ (#2 : Expr ζ 1 4) : #0 := by
    have h := hΓ4.var ⟨2, by decide⟩
    exact h
  have hy4 : E[Γ4] ⊢ (#3 : Expr ζ 1 4) : #0 := by
    have h := hΓ4.var ⟨3, by decide⟩
    exact h
  have hrel4 : E[Γ4] ⊢ .app (.app #1 #2) #3 : .sort .zero := rel_app2 hα4 hr4 hx4 hy4
  let Γ5 := Γ4.snoc (.app (.app #1 #2) #3)
  have hΓ5 : E[Γ5] ⊢ ok := hΓ4.snoc ⟨_, hrel4⟩
  have hg50 : Γ5.get ⟨0, by decide⟩ = .sort u := rfl
  have hg51 : Γ5.get ⟨1, by decide⟩ = Quot.relType #0 := rfl
  have hg52 : Γ5.get ⟨2, by decide⟩ = #0 := rfl
  have hg53 : Γ5.get ⟨3, by decide⟩ = #0 := rfl
  have hQ5 := qApp_conv hE ηquot u (by omega) hΓ5 (tyArgs_typed ηquot u (by omega) hΓ5 hg50 hg51)
  obtain ⟨hTeleM, hBodyM⟩ := quotHeadSpec_wf hE (quotHeadSpec_mk E ηquot u)
  have hMkX := saturate hE hΓ5 (quotMkSpec ηquot u) hTeleM hBodyM
    (mkArgs_typed ηquot u ⟨2, by decide⟩ (by omega) hΓ5 hg50 hg51 hg52)
  rw [apps_three] at hMkX
  have hMkX' : E[Γ5] ⊢ .app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2 ≡
      .quotMk ηquot u #0 #1 #2 : .quot ηquot u #0 #1 := by
    simpa using hMkX
  have hMkY := saturate hE hΓ5 (quotMkSpec ηquot u) hTeleM hBodyM
    (mkArgs_typed ηquot u ⟨3, by decide⟩ (by omega) hΓ5 hg50 hg51 hg53)
  rw [apps_three] at hMkY
  have hMkY' : E[Γ5] ⊢ .app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #3 ≡
      .quotMk ηquot u #0 #1 #3 : .quot ηquot u #0 #1 := by
    simpa using hMkY
  have hMkX_q : E[Γ5] ⊢ .app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2 :
      qApp ηquot u 5 (by omega) := Defeq.defeqDF hQ5.symm hMkX'.left
  have hMkY_q : E[Γ5] ⊢ .app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #3 :
      qApp ηquot u 5 (by omega) := Defeq.defeqDF hQ5.symm hMkY'.left
  have hEqL := eqHeadExpr_conv hE u heq hΓ5 hQ5.left hMkX_q hMkY_q
  have hEqCong : E[Γ5] ⊢ Quot.eqApp ηeq u (qApp ηquot u 5 (by omega))
        (.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2)
        (.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #3) ≡
      Quot.eqApp ηeq u (.quot ηquot u #0 #1)
        (.quotMk ηquot u #0 #1 #2) (.quotMk ηquot u #0 #1 #3) : .sort .zero := by
    suffices h : E[Γ5] ⊢ .ind ηeq ⟨0, by decide⟩ ![u]
          ![qApp ηquot u 5 (by omega), .app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2]
          ![.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #3] ≡
        .ind ηeq ⟨0, by decide⟩ ![u]
          ![.quot ηquot u #0 #1, .quotMk ηquot u #0 #1 #2]
          ![.quotMk ηquot u #0 #1 #3] :
        .sort (E.get ηeq).block.level{![u]} by
      simpa [heq, Eq.block, Quot.eqApp] using h
    apply Defeq.indDF
    · intro p
      match p with
      | ⟨0, _⟩ => simpa [heq, Eq.block, Inductive.paramType] using hQ5
      | ⟨1, _⟩ =>
        have h' : E[Γ5] ⊢ .app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2 ≡
            .quotMk ηquot u #0 #1 #2 : qApp ηquot u 5 (by omega) :=
          Defeq.defeqDF hQ5.symm hMkX'
        simpa [heq, Eq.block, Inductive.paramType] using h'
    · intro i
      match i with
      | ⟨0, _⟩ =>
        rw [heq]
        exact Defeq.defeqDF hQ5.symm hMkY'
  have hBodyConv : E[Γ5] ⊢
      .app (.app (.app (eqHeadExpr ηeq u).wkClosed (qApp ηquot u 5 (by omega)))
        (.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #2))
        (.app (.app (.app (quotMkSpec ηquot u).term.wkClosed #0) #1) #3) ≡
      Quot.eqApp ηeq u (.quot ηquot u #0 #1)
        (.quotMk ηquot u #0 #1 #2) (.quotMk ηquot u #0 #1 #3) : .sort .zero :=
    hEqL.trans hEqCong
  have hrel1 : E[(#t[.sort u] : Ctx ζ 1 0 1)] ⊢ Quot.relType #0 : .sort (.imax u (.imax u .one)) :=
    Quot.relType_congr (var0_alpha u)
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  refine pi_conv hrel1 (IsType.typeEq ⟨_, hrel1⟩) ?_
  refine pi_conv hα2 (IsType.typeEq ⟨_, hα2⟩) ?_
  refine pi_conv hα3 (IsType.typeEq ⟨_, hα3⟩) ?_
  exact pi_conv hrel4 (IsType.typeEq ⟨_, hrel4⟩) (TypeEq.ofDefEq hBodyConv)

/-! ### Inverting `Reads` on the three standard axiom trees -/

private theorem read_bound_c {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)} {i : Nat} {v : Var n}
    (hlt : i < n) (hv : v.val = n - 1 - i) :
    Reads E R ρ ps hnd Ξ φ (.bound i) (.var v) := by
  have : v = ⟨n - 1 - i, by omega⟩ := Fin.ext hv
  rw [this]
  exact .bound hlt

private theorem reads_const_coord {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {c : Name} {us : List ULevel} {e : Expr ζ ps.length n}
    (h : Reads E R ρ ps hnd Ξ φ (.const c us) e) :
    ∃ rc, ρ.coord c = some rc := by
  cases h with | const _ hhd =>
  simp only [Roles.head, Bind.bind, Option.bind_eq_some_iff] at hhd
  obtain ⟨rc, hrc, _⟩ := hhd
  exact ⟨rc, hrc⟩

private theorem expectedType_propext_eq :
    expectedType `propext List.nil =
    .pi (.sort .zero)
      (.pi (.sort .zero)
        (.pi (.app (.app (.const `Iff List.nil) (.bound 1)) (.bound 0))
          (.app (.app (.app (.const `Eq ([.succ .zero])) (.sort .zero)) (.bound 2)) (.bound 1)))) :=
  rfl

private theorem expectedType_choice_eq (u : Name) :
    expectedType `Classical.choice ([u]) =
    .pi (.sort (.param u))
      (.pi (.app (.const `Nonempty ([.param u])) (.bound 0)) (.bound 1)) :=
  rfl

private theorem expectedType_quotSound_eq (u : Name) :
    expectedType `Quot.sound ([u]) =
    .pi (.sort (.param u))
      (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))
        (.pi (.bound 1)
          (.pi (.bound 2)
            (.pi (.app (.app (.bound 2) (.bound 1)) (.bound 0))
              (.app
                (.app
                  (.app (.const `Eq ([.param u]))
                    (.app (.app (.const `Quot ([.param u])) (.bound 4)) (.bound 3)))
                  (.app (.app (.app (.const `Quot.mk ([.param u])) (.bound 4)) (.bound 3)) (.bound 2)))
                (.app (.app (.app (.const `Quot.mk ([.param u])) (.bound 4)) (.bound 3)) (.bound 1))))))) :=
  rfl

private theorem reads_propext_eq (P : Pred) {ty : Expr P.ζ 0 0}
    (hR : Reads P.E .all P.ρ List.nil List.nodup_nil .nil (fun _ => none)
      (expectedType `propext List.nil) ty) :
    ∃ (ηeq : Head P.ζ (.inductive Eq.sig)) (ηiff : Head P.ζ (.inductive Iff.sig)),
      (P.E.get ηeq).block = Eq.block ∧ (P.E.get ηiff).block = Iff.block ∧
      ty = propextReadExpr ηeq ηiff := by
  have hco : (∃ rcIff, P.ρ.coord `Iff = some rcIff) ∧ (∃ rcEq, P.ρ.coord `Eq = some rcEq) := by
    rw [expectedType_propext_eq] at hR
    cases hR with | pi _ hR =>
    cases hR with | pi _ hR =>
    cases hR with | pi hIffR hEqR =>
    cases hIffR with | app hIff1 _ =>
    cases hIff1 with | app hIffC _ =>
    cases hEqR with | app hEq1 _ =>
    cases hEq1 with | app hEq2 _ =>
    cases hEq2 with | app hEqC _ =>
    exact ⟨reads_const_coord hIffC, reads_const_coord hEqC⟩
  obtain ⟨⟨rcIff, hcoIff⟩, ⟨rcEq, hcoEq⟩⟩ := hco
  obtain ⟨ηiff, rfl, hblkIff⟩ := P.denotes.reserved.iff rcIff hcoIff
  obtain ⟨ηeq, rfl, hblkEq⟩ := P.denotes.reserved.eq rcEq hcoEq
  have hhdIff : P.ρ.head `Iff (List.nil : List (Level 0)) = some (iffHeadExpr ηiff) := by
    simp only [Roles.head, hcoIff, Bind.bind, Option.bind_some, Roles.denote, listToFinFun,
      List.length_nil, Iff.sig, ↓reduceDIte, Option.map_some, Option.some.injEq]
    rw [← indHeadSpec_iff_eq hblkIff]
    congr 1; congr 1; funext i; exact Fin.elim0 i
  have hhdEq : P.ρ.head `Eq ([Level.succ Level.zero] : List (Level 0)) =
      some (eqHeadExpr ηeq (.succ .zero)) := by
    simp only [Roles.head, hcoEq, Bind.bind, Option.bind_some, Roles.denote, listToFinFun,
      List.length_cons, List.length_nil, Eq.sig, ↓reduceDIte, Option.map_some, Option.some.injEq]
    rw [← indHeadSpec_eq_eq (.succ .zero) hblkEq]
    congr 1; congr 1; funext i; match i with | ⟨0, _⟩ => rfl
  have hFwd : Reads P.E .all P.ρ List.nil List.nodup_nil .nil (fun _ => none)
      (expectedType `propext List.nil) (propextReadExpr ηeq ηiff) := by
    rw [expectedType_propext_eq]; simp only [propextReadExpr]
    exact .pi (.sort .zero) (.pi (.sort .zero)
      (.pi (.app (.app (.const .nil hhdIff) (read_bound_c (by decide) (by decide)))
          (read_bound_c (by decide) (by decide)))
        (.app (.app (.app (.const (.cons (.succ .zero) .nil) hhdEq) (.sort .zero))
          (read_bound_c (by decide) (by decide)))
          (read_bound_c (by decide) (by decide)))))
  have hnp : Term.NoProj (expectedType `propext List.nil) := by
    rw [expectedType_propext_eq]; simp [Term.NoProj]
  exact ⟨ηeq, ηiff, hblkEq, hblkIff, Reads.det_noProj hnp hR hFwd⟩

private theorem reads_choice_eq (P : Pred) {u : Name} {ty : Expr P.ζ 1 0}
    (hR : Reads P.E .all P.ρ ([u]) (List.nodup_singleton u) .nil (fun _ => none)
      (expectedType `Classical.choice ([u])) ty) :
    ∃ ηne : Head P.ζ (.inductive Nonempty.sig),
      (P.E.get ηne).block = Nonempty.block ∧ ty = choiceReadExpr ηne := by
  have hco : ∃ rcNe, P.ρ.coord `Nonempty = some rcNe := by
    rw [expectedType_choice_eq] at hR
    cases hR with | pi _ hR =>
    cases hR with | pi hNeR _ =>
    cases hNeR with | app hNeC _ =>
    exact reads_const_coord hNeC
  obtain ⟨rcNe, hcoNe⟩ := hco
  obtain ⟨ηne, rfl, hblkNe⟩ := P.denotes.reserved.nonempty rcNe hcoNe
  have hhdNe : P.ρ.head `Nonempty ([Level.param (0 : Param 1)]) = some (nonemptyHeadExpr ηne) := by
    simp only [Roles.head, hcoNe, Bind.bind, Option.bind_some, Roles.denote, listToFinFun,
      List.length_cons, List.length_nil, Nonempty.sig, ↓reduceDIte, Option.map_some, Option.some.injEq]
    rw [← indHeadSpec_nonempty_eq hblkNe]
    congr 1; congr 1; funext i; match i with | ⟨0, _⟩ => rfl
  have hFwd : Reads P.E .all P.ρ ([u]) (List.nodup_singleton u) .nil (fun _ => none)
      (expectedType `Classical.choice ([u])) (choiceReadExpr ηne) := by
    rw [expectedType_choice_eq]; simp only [choiceReadExpr]
    exact .pi (.sort (.param ⟨0, by simp⟩))
      (.pi (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdNe) (read_bound_c (by decide) (by decide)))
        (read_bound_c (by decide) (by decide)))
  have hnp : Term.NoProj (expectedType `Classical.choice ([u])) := by
    rw [expectedType_choice_eq]; simp [Term.NoProj]
  exact ⟨ηne, hblkNe, Reads.det_noProj hnp hR hFwd⟩

private theorem reads_quotSound_eq (P : Pred) {u : Name} {ty : Expr P.ζ 1 0}
    (hR : Reads P.E .all P.ρ ([u]) (List.nodup_singleton u) .nil (fun _ => none)
      (expectedType `Quot.sound ([u])) ty) :
    ∃ (ηeq : Head P.ζ (.inductive Eq.sig)) (ηquot : Head P.ζ .quot),
      (P.E.get ηeq).block = Eq.block ∧ ty = quotSoundReadExpr ηeq ηquot := by
  have hco : (∃ rcEq, P.ρ.coord `Eq = some rcEq) ∧
      (∃ rcQ, P.ρ.coord `Quot = some rcQ) ∧
      (∃ rcMk, P.ρ.coord `Quot.mk = some rcMk) := by
    rw [expectedType_quotSound_eq] at hR
    cases hR with | pi _ hR =>
    cases hR with | pi _ hR =>
    cases hR with | pi _ hR =>
    cases hR with | pi _ hR =>
    cases hR with | pi _ hEqR =>
    cases hEqR with | app hEq1 _ =>
    cases hEq1 with | app hEq2 hMkX =>
    cases hEq2 with | app hEqC hQuot =>
    cases hQuot with | app hQ1 _ =>
    cases hQ1 with | app hQC _ =>
    cases hMkX with | app hMX1 _ =>
    cases hMX1 with | app hMX2 _ =>
    cases hMX2 with | app hMXC _ =>
    exact ⟨reads_const_coord hEqC, reads_const_coord hQC, reads_const_coord hMXC⟩
  obtain ⟨⟨rcEq, hcoEq⟩, ⟨rcQ, hcoQ⟩, ⟨rcMk, hcoMk⟩⟩ := hco
  obtain ⟨ηeq, rfl, hblkEq⟩ := P.denotes.reserved.eq rcEq hcoEq
  obtain ⟨ηquot, rfl⟩ := P.denotes.reserved.quot rcQ hcoQ
  obtain ⟨ηq', rfl, hq'⟩ := P.denotes.reserved.quotMk rcMk hcoMk
  rw [hcoQ] at hq'; injection hq' with hq'; injection hq' with hq'; subst hq'
  have hhdEq : P.ρ.head `Eq ([Level.param (0 : Param 1)]) = some (eqHeadExpr ηeq (.param 0)) := by
    simp only [Roles.head, hcoEq, Bind.bind, Option.bind_some, Roles.denote, listToFinFun,
      List.length_cons, List.length_nil, Eq.sig, ↓reduceDIte, Option.map_some, Option.some.injEq]
    rw [← indHeadSpec_eq_eq (.param 0) hblkEq]
    congr 1; congr 1; funext i; match i with | ⟨0, _⟩ => rfl
  have hhdQ : P.ρ.head `Quot ([Level.param (0 : Param 1)]) =
      some (quotTySpec ηquot (.param 0)).term := by
    simp [Roles.head, hcoQ, Roles.denote, quotHeadSpec_type]
  have hhdMk : P.ρ.head `Quot.mk ([Level.param (0 : Param 1)]) =
      some (quotMkSpec ηquot (.param 0)).term := by
    simp [Roles.head, hcoMk, Roles.denote, quotHeadSpec_mk]
  have hFwd : Reads P.E .all P.ρ ([u]) (List.nodup_singleton u) .nil (fun _ => none)
      (expectedType `Quot.sound ([u])) (quotSoundReadExpr ηeq ηquot) := by
    rw [expectedType_quotSound_eq]; simp only [quotSoundReadExpr, Quot.relType]
    exact .pi (.sort (.param ⟨0, by simp⟩))
      (.pi (.pi (read_bound_c (by decide) (by decide))
          (.pi (read_bound_c (by decide) (by decide)) (.sort .zero)))
        (.pi (read_bound_c (by decide) (by decide))
          (.pi (read_bound_c (by decide) (by decide))
            (.pi (.app (.app (read_bound_c (by decide) (by decide))
                (read_bound_c (by decide) (by decide))) (read_bound_c (by decide) (by decide)))
              (.app
                (.app
                  (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdEq)
                    (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdQ)
                      (read_bound_c (by decide) (by decide))) (read_bound_c (by decide) (by decide))))
                  (.app (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdMk)
                    (read_bound_c (by decide) (by decide))) (read_bound_c (by decide) (by decide)))
                    (read_bound_c (by decide) (by decide))))
                (.app (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdMk)
                  (read_bound_c (by decide) (by decide))) (read_bound_c (by decide) (by decide)))
                  (read_bound_c (by decide) (by decide))))))))
  have hnp : Term.NoProj (expectedType `Quot.sound ([u])) := by
    rw [expectedType_quotSound_eq]; simp [Term.NoProj]
  exact ⟨ηeq, ηquot, hblkEq, Reads.det_noProj hnp hR hFwd⟩

/-! ### Discharging `StepOK Entry.SetSupported` along `P.pre` and `K_consistent` -/

private theorem envPrefix_get_axiom {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ℓ : Nat} (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.const .axiom ℓ)) :
    (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
  induction pre with
  | refl => exact ((Expr.functor ℓ 0).map_id_apply ζ₁ _).symm
  | step pre ih =>
    rename_i E_src E' entry
    have hget : ((E'.snoc entry).get (Head.there (η.map pre.sigs))).constType =
        (E'.get (η.map pre.sigs)).constType.map (Sigs.Prefix.step .refl) := by
      cases hg : E'.get (η.map pre.sigs) with
      | «axiom» t => simp [Env.get, hg, Metalean.Entry.map, Metalean.Entry.constType]
    change ((E'.snoc entry).get (Head.there (η.map pre.sigs))).constType = _
    rw [hget, ih]
    have hcomp := (ConcreteCategory.congr_hom
      ((Expr.functor ℓ 0).map_comp pre.sigs (Env.Prefix.step (E₁ := E') (entry := entry) .refl).sigs)
      (E_src.get η).constType).symm
    have hs : (Env.Prefix.step (entry := entry) pre).sigs =
        pre.sigs ≫ (Env.Prefix.step (E₁ := E') (entry := entry) .refl).sigs :=
      Leap.SessionTheory.sigsPrefix_eq _ _
    rw [hs]; exact hcomp

private theorem envPrefix_get_axiom_here {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ℓ : Nat} {ty : Expr ζ₁ ℓ 0} (suf : (E₁.snoc (.axiom ty)).as ⟶ E₂.as) :
    let suf₀ : E₁.as ⟶ E₂.as := (Env.Prefix.step .refl : E₁.as ⟶ (E₁.snoc (.axiom ty)).as) ≫ suf
    (E₂.get (Head.here.map suf.sigs)).constType = ty.map suf₀.sigs := by
  intro suf₀
  rw [envPrefix_get_axiom suf .here]
  have hhere : ((E₁.snoc (.axiom ty)).get .here).constType = ty.map (Sigs.Prefix.step .refl) := rfl
  rw [hhere]
  let f : ζ₁ ⟶ ζ₁.snoc (.const .axiom ℓ) := Sigs.Prefix.step .refl
  let g : ζ₁.snoc (.const .axiom ℓ) ⟶ ζ₂ := suf.sigs
  have hcomp := (ConcreteCategory.congr_hom ((Expr.functor ℓ 0).map_comp f g) ty).symm
  have hs : f ≫ g = suf₀.sigs := by
    have := Env.forget.map_comp (X := E₁.as) (Y := (E₁.snoc (.axiom ty)).as) (Z := E₂.as)
      (Env.Prefix.step .refl) suf
    exact this.symm
  rw [← hs]
  exact hcomp

private theorem stepOK_of_standardAxioms (P : Pred) (hax : StandardAxioms P) :
    ∀ {ζ_b ζ₁ : Sigs} {E_b : Env ζ_b} {E₁ : Env ζ₁} (pre₀ : E_b.as ⟶ E₁.as),
      (E₁.as ⟶ P.E.as) →
      Env.Prefix.ForallEnv (fun E e => e.SetSupported E) pre₀ →
      EnvWF E₁ →
      Env.Prefix.ForallEnv (StepOK Entry.SetSupported) pre₀ := by
  intro ζ_b ζ₁ E_b E₁ pre₀
  induction pre₀ with
  | refl => intro _ _ _; exact .refl
  | step pre₀ ih =>
    rename_i ζ₀ sig E₀ entry
    intro suf hsupp hwf
    have .snoc hE₀ hentWF := hwf
    have .step hsupp₀ hsuppEntry := hsupp
    refine .step (ih ((Env.Prefix.step .refl : E₀.as ⟶ (E₀.snoc entry).as) ≫ suf) hsupp₀ hE₀) ?_
    cases entry with
    | «opaque» _ | «def» _ _ | «inductive» _ | quot _ =>
      exact hsuppEntry
    | @«axiom» ℓ ty =>
      let ηAx : Head P.ζ (.const .axiom ℓ) := Head.here.map suf.sigs
      let suf₀ : E₀.as ⟶ P.E.as := (Env.Prefix.step .refl : E₀.as ⟶ (E₀.snoc (.axiom ty)).as) ≫ suf
      obtain ⟨r, hr, hk, _, hnd, hlen, hRead⟩ := P.denotes.axioms ηAx
      have htyMap : (P.E.get ηAx).constType = ty.map suf₀.sigs :=
        envPrefix_get_axiom_here suf
      rcases hax r hr hk with ⟨_, hps, htyTree⟩ | ⟨u, _, hps, htyTree⟩ | ⟨u, _, hps, htyTree⟩
      · have hℓ : ℓ = 0 := by rw [← hlen, hps]; rfl
        subst hℓ
        have hRead' : Reads P.E .all P.ρ List.nil List.nodup_nil .nil (fun _ => none)
            (expectedType `propext List.nil) (ty.map suf₀.sigs) := by
          rcases r with ⟨rn, rp, rt, rk, ru, rpa⟩
          dsimp only at hps htyTree hRead hnd hlen
          subst hps; subst htyTree
          simpa [htyMap] using hRead
        obtain ⟨ηeq, ηiff, hblkEq, hblkIff, htyEq⟩ := reads_propext_eq P hRead'
        obtain ⟨ηeq₀, ηiff₀, hηeq, hηiff, rfl⟩ := propextReadExpr_of_map htyEq
        have hblkEq₀ : (E₀.get ηeq₀).block = Eq.block := by
          have hbm := block_map suf₀ ηeq₀
          rw [hηeq, hblkEq] at hbm
          exact eq_block_of_map hbm.symm
        have hblkIff₀ : (E₀.get ηiff₀).block = Iff.block := by
          have hbm := block_map suf₀ ηiff₀
          rw [hηiff, hblkIff] at hbm
          exact iff_block_of_map hbm.symm
        exact .propext ηeq₀ ηiff₀ hblkEq₀ hblkIff₀ (propextReadExpr_conv hE₀ hblkEq₀ hblkIff₀)
      · have hℓ : ℓ = 1 := by rw [← hlen, hps]; rfl
        subst hℓ
        have hRead' : Reads P.E .all P.ρ ([u]) (List.nodup_singleton u) .nil (fun _ => none)
            (expectedType `Classical.choice ([u])) (ty.map suf₀.sigs) := by
          rcases r with ⟨rn, rp, rt, rk, ru, rpa⟩
          dsimp only at hps htyTree hRead hnd hlen
          subst hps; subst htyTree
          simpa [htyMap] using hRead
        obtain ⟨ηne, hblkNe, htyEq⟩ := reads_choice_eq P hRead'
        obtain ⟨ηne₀, hηne, rfl⟩ := choiceReadExpr_of_map htyEq
        have hblkNe₀ : (E₀.get ηne₀).block = Nonempty.block := by
          have hbm := block_map suf₀ ηne₀
          rw [hηne, hblkNe] at hbm
          exact nonempty_block_of_map hbm.symm
        exact .choice ηne₀ hblkNe₀ (choiceReadExpr_conv hE₀ hblkNe₀)
      · have hℓ : ℓ = 1 := by rw [← hlen, hps]; rfl
        subst hℓ
        have hRead' : Reads P.E .all P.ρ ([u]) (List.nodup_singleton u) .nil (fun _ => none)
            (expectedType `Quot.sound ([u])) (ty.map suf₀.sigs) := by
          rcases r with ⟨rn, rp, rt, rk, ru, rpa⟩
          dsimp only at hps htyTree hRead hnd hlen
          subst hps; subst htyTree
          simpa [htyMap] using hRead
        obtain ⟨ηeq, ηquot, hblkEq, htyEq⟩ := reads_quotSound_eq P hRead'
        obtain ⟨ηeq₀, ηquot₀, hηeq, _, rfl⟩ := quotSoundReadExpr_of_map htyEq
        have hblkEq₀ : (E₀.get ηeq₀).block = Eq.block := by
          have hbm := block_map suf₀ ηeq₀
          rw [hηeq, hblkEq] at hbm
          exact eq_block_of_map hbm.symm
        exact .quotSound ηeq₀ ηquot₀ hblkEq₀ (quotSoundReadExpr_conv hE₀ hblkEq₀)

/-- If every safe axiom row of the checked prefix is one of the three standard axioms at its
canonical statement, the environment `P.E` has a Metalean set-theoretic model (`Env.Model.{0} P.E`). -/
theorem K_model {k : K} (_h : Inv k) (P : Pred)
    (_hP : P.rows = logical (checkedPrefix k.entries))
    (hax : StandardAxioms P) :
    Nonempty (Env.Model.{0} P.E) := by
  have hStepOK : Env.Prefix.ForallEnv (StepOK Entry.SetSupported) P.pre :=
    stepOK_of_standardAxioms P hax P.pre .refl P.supported P.wf
  obtain ⟨⟨m, _⟩⟩ := classical_model_exists_setSupported punitModel P.pre P.wf hStepOK
  exact ⟨m⟩

/-- If every safe axiom row of the checked prefix is one of the three standard axioms at its
canonical statement, no closed term of the environment has type `∀ P : Prop, P` (which implies
`P.E.Con`). -/
theorem K_consistent {k : K} (h : Inv k) (P : Pred)
    (hP : P.rows = logical (checkedPrefix k.entries))
    (hax : StandardAxioms P) :
    ¬ ∃ e : Expr P.ζ 0 0, P.E[.nil] ⊢ e : .falseTy := by
  obtain ⟨m⟩ := K_model h P hP hax
  exact (model_sound P.wf m).2.1

end Model
