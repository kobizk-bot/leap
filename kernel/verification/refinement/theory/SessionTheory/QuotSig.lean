module

public import SessionTheory.Lift
public import SessionTheory.PropProj
public import SessionTheory.Rows

/-!
# Canonical quotient signatures

Readings of canonical raw trees are unique saturating a head term
β-reduces to its body (Q2); the canonical quotient signatures read as the calculus's quotient
types (Q3) and convert to them (Q4).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### Q2 -/

/-- Q2: a saturated head term converts to its body. -/
theorem saturate {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (S : HeadSpec ζ ℓ) (hTele : E[S.tele] ⊢ ok) (hBody : E[S.tele] ⊢ S.body : S.ret)
    {xs : Fin S.arity → Expr ζ ℓ n} (hxs : E[Γ] ⊢ xs ⊣ S.tele) :
    E[Γ] ⊢ S.term.wkClosed.apps xs ≡ S.body.subst xs : S.ret.subst xs :=
  S.term_saturate_defeq hE hΓ (S.term_apps_hasType hTele hBody hxs)

/-! ### Q3, Q4 -/

section QuotTypeSig

variable {ζ : Sigs} {ℓ : Nat}

/-- The calculus type of `Quot`, `Π α : Sort u, (α → α → Prop) → Sort u`. -/
abbrev quotTypeA (pu : Level ℓ) : Expr ζ ℓ 0 :=
  .forallE (.sort pu) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort pu))

theorem quotTypeA_typed {E : Env ζ} (pu : Level ℓ) :
    E[.nil] ⊢ quotTypeA (ζ := ζ) pu : .sort (.imax (.succ pu) (.imax (.imax pu (.imax pu .one)) (.succ pu))) := by
  have h0 : E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ ok :=
    (Tele.Forall.nil : E[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩
  have hvar0 : E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort pu :=
    h0.var ⟨0, by omega⟩
  have hrel : E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ Quot.relType (.var ⟨0, by omega⟩) :
      .sort (.imax pu (.imax pu .one)) := Quot.relType_congr hvar0
  exact .forallEDF .sortDF (.forallEDF hrel .sortDF .sortDF) (.forallEDF hrel .sortDF .sortDF)

end QuotTypeSig

section QuotMember

variable {ζ : Sigs} {ℓ : Nat}

/-- The head specification of `Quot` at level `pu`. -/
abbrev quotTySpec (η : Head ζ .quot) (pu : Level ℓ) : HeadSpec ζ ℓ where
  arity := 2
  tele := #t[.sort pu, Quot.relType (.var ⟨0, by omega⟩)]
  body := .quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
  ret := .sort pu

theorem quotHeadSpec_type (E : Env ζ) (η : Head ζ .quot) (pu : Level ℓ) :
    quotHeadSpec E η .type ([pu]) = some (quotTySpec η pu) := rfl

theorem apps_two {n : Nat} (f : Expr ζ ℓ n) (xs : Fin 2 → Expr ζ ℓ n) :
    f.apps xs = .app (.app f (xs 0)) (xs 1) := by
  rw [Expr.apps_last, Expr.apps_last, Expr.apps_zero]; rfl

/-- The calculus reading of `Quot.mk`'s canonical signature. -/
abbrev quotMkA (η : Head ζ .quot) (pu : Level ℓ) : Expr ζ ℓ 0 :=
  .forallE (.sort pu) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.forallE (.var ⟨0, by omega⟩)
    (.app (.app (quotTySpec η pu).term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))))

/-- The contexts `[α : Sort u]` and `[α : Sort u, r : α → α → Prop]` are well formed. -/
theorem ctx_alpha_ok {E : Env ζ} (pu : Level ℓ) : E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ ok :=
  (Tele.Forall.nil : E[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩

theorem var0_alpha {E : Env ζ} (pu : Level ℓ) :
    E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort pu :=
  (ctx_alpha_ok (E := E) pu).var ⟨0, by omega⟩

theorem ctx_alpha_rel_ok {E : Env ζ} (pu : Level ℓ) :
    E[(#t[.sort pu, Quot.relType (.var ⟨0, by omega⟩)] : Ctx ζ ℓ 0 2)] ⊢ ok :=
  (ctx_alpha_ok pu).snoc ⟨_, Quot.relType_congr (var0_alpha pu)⟩

/-- Q4 for `Quot.mk`. -/
theorem quotMk_converts {E : Env ζ} (hE : EnvWF E) (η : Head ζ .quot) (pu : Level ℓ) :
    ∃ Hs, quotHeadSpec E η .mk ([pu]) = some Hs ∧ E[.nil] ⊢ quotMkA η pu ≡ Hs.type typ := by
  refine ⟨_, rfl, ?_⟩
  let Γ2 : Ctx ζ ℓ 0 2 := #t[.sort pu, Quot.relType (.var ⟨0, by omega⟩)]
  have hΓ2 : E[Γ2] ⊢ ok := ctx_alpha_rel_ok pu
  have hv0 : E[Γ2] ⊢ (.var ⟨0, by omega⟩ : Expr ζ ℓ 2) : .sort pu := by
    have h : Γ2.get ⟨0, by omega⟩ = .sort pu := rfl
    exact h ▸ hΓ2.var ⟨0, by omega⟩
  have hΓ3 : E[Γ2.snoc (.var ⟨0, by omega⟩)] ⊢ ok := hΓ2.snoc ⟨_, hv0⟩
  obtain ⟨hTele, hBody⟩ := quotHeadSpec_wf hE (quotHeadSpec_type E η pu)
  have hxs : E[Γ2.snoc (.var ⟨0, by omega⟩)] ⊢ Subst.wk ⊣ (quotTySpec η pu).tele :=
    SubstWF.wk (Γ := Γ2) _ hΓ2
  have hQ := saturate hE hΓ3 (quotTySpec η pu) hTele hBody hxs
  rw [apps_two] at hQ
  have hQ' : E[Γ2.snoc (.var ⟨0, by omega⟩)] ⊢
      .app (.app (quotTySpec η pu).term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩) ≡
      .quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) : .sort pu := by
    simpa [Subst.wk] using hQ
  have hrel : E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ Quot.relType (.var ⟨0, by omega⟩) :
      .sort (.imax pu (.imax pu .one)) := Quot.relType_congr (var0_alpha pu)
  change E[.nil] ⊢ quotMkA η pu ≡ .forallE (.sort pu) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
    (.forallE (.var ⟨0, by omega⟩) (.quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)))) typ
  exact TypeEq.ofDefEq (.forallEDF .sortDF
    (.forallEDF hrel (.forallEDF hv0 hQ' hQ') (.forallEDF hv0 hQ' hQ'))
    (.forallEDF hrel (.forallEDF hv0 hQ' hQ') (.forallEDF hv0 hQ' hQ')))

end QuotMember

section QuotInd

variable {ζ : Sigs} {ℓ : Nat}

/-- Π-congruence from a convertible domain and a codomain conversion under the left domain. -/
theorem pi_conv {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A₁ A₂ : Expr ζ ℓ n} {B₁ B₂ : Expr ζ ℓ (n + 1)}
    {u : Level ℓ} (hA : E[Γ] ⊢ A₁ : .sort u) (hD : E[Γ] ⊢ A₁ ≡ A₂ typ)
    (hB : E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) : E[Γ] ⊢ .forallE A₁ B₁ ≡ .forallE A₂ B₂ typ := by
  obtain ⟨v, hv⟩ := hB.right
  exact (TypeEq.forallE_cod hA hB).trans (TypeEq.forallE_dom hD hv)

/-- The head specification of `Quot.mk` at level `pu`. -/
abbrev quotMkSpec (η : Head ζ .quot) (pu : Level ℓ) : HeadSpec ζ ℓ where
  arity := 3
  tele := #t[.sort pu, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩]
  body := .quotMk η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
  ret := .quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)

theorem quotHeadSpec_mk (E : Env ζ) (η : Head ζ .quot) (pu : Level ℓ) :
    quotHeadSpec E η .mk ([pu]) = some (quotMkSpec η pu) := rfl

theorem apps_three {n : Nat} (f : Expr ζ ℓ n) (xs : Fin 3 → Expr ζ ℓ n) :
    f.apps xs = .app (.app (.app f (xs 0)) (xs 1)) (xs 2) := by
  rw [Expr.apps_last, Expr.apps_last, Expr.apps_last, Expr.apps_zero]; rfl

/-- `Q° · var 0 · var 1` at depth `n ≥ 2`. -/
abbrev qApp (η : Head ζ .quot) (pu : Level ℓ) (n : Nat) (h : 2 ≤ n) : Expr ζ ℓ n :=
  .app (.app (quotTySpec η pu).term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)

/-- The calculus reading of `Quot.ind`'s canonical signature. -/
abbrev quotIndA (η : Head ζ .quot) (pu : Level ℓ) : Expr ζ ℓ 0 :=
  .forallE (.sort pu) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
    (.forallE (.forallE (qApp η pu 2 (by omega)) (.sort .zero))
      (.forallE (.forallE (.var ⟨0, by omega⟩) (.app (.var ⟨2, by omega⟩)
          (.app (.app (.app (quotMkSpec η pu).term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))
            (.var ⟨3, by omega⟩))))
        (.forallE (qApp η pu 4 (by omega)) (.app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩))))))

/-- In any context whose first two entries are `Sort u` and `α → α → Prop`, `Q° · var 0 · var 1`
converts to `Quot α r`. -/
theorem qApp_conv {E : Env ζ} (hE : EnvWF E) (η : Head ζ .quot) (pu : Level ℓ) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (h : 2 ≤ n) (hΓ : E[Γ] ⊢ ok)
    (hxs : E[Γ] ⊢ (fun v : Fin 2 => (.var ⟨v.val, by omega⟩ : Expr ζ ℓ n)) ⊣ (quotTySpec η pu).tele) :
    E[Γ] ⊢ qApp η pu n h ≡ .quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) : .sort pu := by
  obtain ⟨hTele, hBody⟩ := quotHeadSpec_wf hE (quotHeadSpec_type E η pu)
  have hQ := saturate hE hΓ (quotTySpec η pu) hTele hBody hxs
  rw [apps_two] at hQ
  simpa using hQ

end QuotInd

section QuotIndConv

variable {ζ : Sigs} {ℓ : Nat}

/-- The parameter variables `α, r` of a context starting `Sort u, α → α → Prop` are well-typed
arguments for `Quot`'s telescope. -/
theorem tyArgs_typed {E : Env ζ} (η : Head ζ .quot) (pu : Level ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (h : 2 ≤ n) (hΓ : E[Γ] ⊢ ok) (h0 : Γ.get ⟨0, by omega⟩ = .sort pu)
    (h1 : Γ.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩)) :
    E[Γ] ⊢ (fun v : Fin 2 => (.var ⟨v.val, by omega⟩ : Expr ζ ℓ n)) ⊣ (quotTySpec η pu).tele := by
  intro v
  match v with
  | ⟨0, _⟩ =>
    have hv := hΓ.var ⟨0, by omega⟩
    rw [h0] at hv
    exact hv
  | ⟨1, _⟩ =>
    have hv := hΓ.var ⟨1, by omega⟩
    rw [h1] at hv
    convert hv using 2
    have hn : n ≠ 0 := by omega
    simp [Ctx.get, Expr.wk, Expr.wkFrom, Ren.wkFrom, Ren.lift, Quot.relType, hn]

end QuotIndConv

section QuotIndConv2

variable {ζ : Sigs} {ℓ : Nat}

/-- `α, r, a` of a context whose entry `k` has type `α` are well-typed arguments for
`Quot.mk`'s telescope. -/
theorem mkArgs_typed {E : Env ζ} (η : Head ζ .quot) (pu : Level ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (k : Fin n) (h : 2 ≤ n) (hΓ : E[Γ] ⊢ ok) (h0 : Γ.get ⟨0, by omega⟩ = .sort pu)
    (h1 : Γ.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩))
    (hk : Γ.get k = .var ⟨0, by omega⟩) :
    E[Γ] ⊢ ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩, .var k] ⊣ (quotMkSpec η pu).tele := by
  have hn : n ≠ 0 := by omega
  intro v
  match v with
  | ⟨0, _⟩ =>
    have hv := hΓ.var ⟨0, by omega⟩
    rw [h0] at hv
    exact hv
  | ⟨1, _⟩ =>
    have hv := hΓ.var ⟨1, by omega⟩
    rw [h1] at hv
    convert hv using 2 <;> rfl
  | ⟨2, _⟩ =>
    have hv := hΓ.var k
    rw [hk] at hv
    exact hv

end QuotIndConv2

section QuotIndConv3

variable {ζ : Sigs} {ℓ : Nat}

theorem quotHeadSpec_ind (E : Env ζ) (η : Head ζ .quot) (pu : Level ℓ) :
    ∃ Hs, quotHeadSpec E η .ind ([pu]) = some Hs ∧ Hs.type =
      .forallE (.sort pu) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
        (.forallE (Quot.motiveType η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
          (.forallE (Quot.minorType η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))
            (.forallE (.quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
              (.app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩)))))) :=
  ⟨_, rfl, rfl⟩

/-- Q4 for `Quot.ind`. -/
theorem quotInd_converts {E : Env ζ} (hE : EnvWF E) (η : Head ζ .quot) (pu : Level ℓ) :
    ∃ Hs, quotHeadSpec E η .ind ([pu]) = some Hs ∧ E[.nil] ⊢ quotIndA η pu ≡ Hs.type typ := by
  obtain ⟨Hs, hHs, hty⟩ := quotHeadSpec_ind E η pu
  refine ⟨Hs, hHs, ?_⟩
  rw [hty]
  -- contexts along the left-hand side
  let Γ2 : Ctx ζ ℓ 0 2 := #t[.sort pu, Quot.relType (.var ⟨0, by omega⟩)]
  let T3 : Expr ζ ℓ 2 := .forallE (qApp η pu 2 (by omega)) (.sort .zero)
  let T4 : Expr ζ ℓ 3 := .forallE (.var ⟨0, by omega⟩) (.app (.var ⟨2, by omega⟩)
    (.app (.app (.app (quotMkSpec η pu).term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))
      (.var ⟨3, by omega⟩)))
  have hΓ2 : E[Γ2] ⊢ ok := ctx_alpha_rel_ok pu
  have hq2 := qApp_conv hE η pu (le_refl 2) hΓ2 (tyArgs_typed η pu (le_refl 2) hΓ2 rfl rfl)
  have hT3 : E[Γ2] ⊢ T3 : .sort (.imax pu (.succ .zero)) :=
    .forallEDF hq2.left .sortDF .sortDF
  have hΓ3 : E[Γ2.snoc T3] ⊢ ok := hΓ2.snoc ⟨_, hT3⟩
  have hv03 : E[Γ2.snoc T3] ⊢ (.var ⟨0, by omega⟩ : Expr ζ ℓ 3) : .sort pu := by
    have h : (Γ2.snoc T3).get ⟨0, by omega⟩ = .sort pu := rfl
    exact h ▸ hΓ3.var ⟨0, by omega⟩
  let Γ3a := (Γ2.snoc T3).snoc (.var ⟨0, by omega⟩)
  have hΓ3a : E[Γ3a] ⊢ ok := hΓ3.snoc ⟨_, hv03⟩
  have hget0 : Γ3a.get ⟨0, by omega⟩ = .sort pu := rfl
  have hget1 : Γ3a.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩) := by
    simp [Γ3a, Γ2, Ctx.get, Expr.wk, Quot.relType]
  have hget3 : Γ3a.get ⟨3, by omega⟩ = .var ⟨0, by omega⟩ := rfl
  have hq4 := qApp_conv hE η pu (by omega) hΓ3a (tyArgs_typed η pu (by omega) hΓ3a hget0 hget1)
  obtain ⟨hTeleM, hBodyM⟩ := quotHeadSpec_wf hE (quotHeadSpec_mk E η pu)
  have hM := saturate hE hΓ3a (quotMkSpec η pu) hTeleM hBodyM
    (mkArgs_typed η pu ⟨3, by omega⟩ (by omega) hΓ3a hget0 hget1 hget3)
  rw [apps_three] at hM
  have hM' : E[Γ3a] ⊢ .app (.app (.app (quotMkSpec η pu).term.wkClosed (.var ⟨0, by omega⟩))
      (.var ⟨1, by omega⟩)) (.var ⟨3, by omega⟩) ≡
      .quotMk η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨3, by omega⟩) :
      qApp η pu 4 (by omega) := by
    have := Defeq.defeqDF hq4.symm (by simpa using hM)
    exact this
  have hg32 : Γ3a.get ⟨2, by omega⟩ = .forallE (qApp η pu 4 (by omega)) (.sort .zero) := by
    simp [Γ3a, T3, Ctx.get, Expr.wk, Expr.wkFrom, Expr.wkClosed_rename]
  have hf3 : E[Γ3a] ⊢ (.var ⟨2, by omega⟩ : Expr ζ ℓ 4) : .forallE (qApp η pu 4 (by omega)) (.sort .zero) := by
    have h := hΓ3a.var ⟨2, by omega⟩; rw [hg32] at h; exact h
  have hbodyB : E[Γ3a] ⊢ .app (.var ⟨2, by omega⟩)
      (.app (.app (.app (quotMkSpec η pu).term.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩))
        (.var ⟨3, by omega⟩)) ≡
      .app (.var ⟨2, by omega⟩) (.quotMk η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨3, by omega⟩)) :
      .sort .zero :=
    Defeq.appDF hq4.left .sortDF hf3 hM' .sortDF
  have hT4 : E[Γ2.snoc T3] ⊢ T4 : .sort (.imax pu .zero) :=
    .forallEDF hv03 hbodyB.left hbodyB.left
  have hD4 : E[Γ2.snoc T3] ⊢ T4 ≡
      Quot.minorType η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) typ :=
    pi_conv hv03 (IsType.typeEq ⟨_, hv03⟩) (TypeEq.ofDefEq hbodyB)
  let Γ4 := (Γ2.snoc T3).snoc T4
  have hΓ4 : E[Γ4] ⊢ ok := hΓ3.snoc ⟨_, hT4⟩
  have hg40 : Γ4.get ⟨0, by omega⟩ = .sort pu := rfl
  have hg41 : Γ4.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩) := by
    simp [Γ4, Γ2, Ctx.get, Expr.wk, Quot.relType]
  have hq4' := qApp_conv hE η pu (by omega) hΓ4 (tyArgs_typed η pu (by omega) hΓ4 hg40 hg41)
  let Γ5 := Γ4.snoc (qApp η pu 4 (by omega))
  have hΓ5 : E[Γ5] ⊢ ok := hΓ4.snoc ⟨_, hq4'.left⟩
  have hg52 : Γ5.get ⟨2, by omega⟩ = .forallE (qApp η pu 5 (by omega)) (.sort .zero) := by
    simp [Γ5, Γ4, T3, Ctx.get, Expr.wk, Expr.wkFrom, Expr.wkClosed_rename]
  have hf5 : E[Γ5] ⊢ (.var ⟨2, by omega⟩ : Expr ζ ℓ 5) : .forallE (qApp η pu 5 (by omega)) (.sort .zero) := by
    have h := hΓ5.var ⟨2, by omega⟩; rw [hg52] at h; exact h
  have ha5 : E[Γ5] ⊢ (.var ⟨4, by omega⟩ : Expr ζ ℓ 5) : qApp η pu 5 (by omega) :=
    hΓ5.var ⟨4, by omega⟩
  have hq5 : E[Γ5] ⊢ qApp η pu 5 (by omega) : .sort pu := by
    have hg50 : Γ5.get ⟨0, by omega⟩ = .sort pu := rfl
    have hg51 : Γ5.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩) := by
      simp [Γ5, Γ4, Γ2, Ctx.get, Expr.wk, Quot.relType]
    exact (qApp_conv hE η pu (by omega) hΓ5 (tyArgs_typed η pu (by omega) hΓ5 hg50 hg51)).left
  have hbody : E[Γ5] ⊢ .app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩) : .sort .zero :=
    Defeq.appDF hq5 .sortDF hf5 ha5 .sortDF
  have hrel : E[(#t[.sort pu] : Ctx ζ ℓ 0 1)] ⊢ Quot.relType (.var ⟨0, by omega⟩) :
      .sort (.imax pu (.imax pu .one)) := Quot.relType_congr (var0_alpha pu)
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  refine pi_conv hrel (IsType.typeEq ⟨_, hrel⟩) ?_
  refine pi_conv hT3 (pi_conv hq2.left (TypeEq.ofDefEq hq2) (IsType.typeEq ⟨_, .sortDF⟩)) ?_
  refine pi_conv hT4 hD4 ?_
  exact pi_conv hq4'.left (TypeEq.ofDefEq hq4') (IsType.typeEq ⟨_, hbody⟩)

end QuotIndConv3

section QuotLift

variable {ζ : Sigs}

/-- `Eq`'s head term at the second universe parameter, as a constant node `eq [v]` reads. -/
abbrev eqHeadT (E : Env ζ) (ηEq : Head ζ (.inductive Eq.sig)) : Expr ζ 2 0 :=
  (indHeadSpec E ηEq ⟨0, by decide⟩
    (fun i : Fin 1 => ([Level.param ⟨1, by omega⟩] : List (Level 2))[i.val]'(by simp))).term

/-- The calculus reading of `Quot.lift`'s canonical signature. -/
abbrev quotLiftA (E : Env ζ) (η : Head ζ .quot) (ηEq : Head ζ (.inductive Eq.sig)) : Expr ζ 2 0 :=
  .forallE (.sort (.param ⟨0, by omega⟩)) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
    (.forallE (.sort (.param ⟨1, by omega⟩)) (.forallE (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
      (.forallE (.forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩)
          (.forallE (.app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩))
            (.app (.app (.app (eqHeadT E ηEq).wkClosed (.var ⟨2, by omega⟩))
              (.app (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)))
              (.app (.var ⟨3, by omega⟩) (.var ⟨5, by omega⟩))))))
        (.forallE (qApp η (.param ⟨0, by omega⟩) 5 (by omega)) (.var ⟨2, by omega⟩))))))

end QuotLift

section QuotLiftConv

variable {ζ : Sigs}

/-- The head specification of `Quot.lift` at levels `pu, pv`. -/
theorem quotHeadSpec_lift (E : Env ζ) (η : Head ζ .quot) (pu pv : Level 2) :
    ∃ Hs, quotHeadSpec E η .lift ([pu, pv]) = some Hs ∧ Hs.type =
      .forallE (.sort pu) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
        (.forallE (.sort pv) (.forallE (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
          (.forallE (Quot.compatType (E.get η).eqHead pv (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
              (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩))
            (.forallE (.quot η pu (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩)))))) :=
  ⟨_, rfl, rfl⟩

/-- `Eq`'s head term saturated at `β, f a, f b` converts to `Eq β (f a) (f b)`. -/
theorem eqHead_conv {E : Env ζ} (hE : EnvWF E) (ηEq : Head ζ (.inductive Eq.sig))
    (hblk : (E.get ηEq).block = Eq.block) {n : Nat} {Γ : Ctx ζ 2 0 n} (hΓ : E[Γ] ⊢ ok)
    {β x y : Expr ζ 2 n} (hβ : E[Γ] ⊢ β : .sort (.param ⟨1, by omega⟩)) (hx : E[Γ] ⊢ x : β)
    (hy : E[Γ] ⊢ y : β) :
    E[Γ] ⊢ .app (.app (.app (eqHeadT E ηEq).wkClosed β) x) y ≡
      Quot.eqApp ηEq (.param ⟨1, by omega⟩) β x y : .sort .zero := by
  let ls : Fin 1 → Level 2 := fun i => ([Level.param ⟨1, by omega⟩] : List (Level 2))[i.val]'(by simp)
  have hls : ls = ![Level.param ⟨1, by omega⟩] := by
    funext i; match i with | ⟨0, _⟩ => rfl
  obtain ⟨hTele, hBody⟩ := indHeadSpec_wf (E := E) (η := ηEq) (s := ⟨0, by decide⟩) (ls := ls) hE
  have hxs : E[Γ] ⊢ ![β, x, y] ⊣ (indHeadSpec E ηEq ⟨0, by decide⟩ ls).tele := by
    change E[Γ] ⊢ ![β, x, y] ⊣ ((E.get ηEq).block.argTele ⟨0, by decide⟩){ls}
    rw [hblk]
    intro v
    match v with
    | ⟨0, _⟩ => exact hβ
    | ⟨1, _⟩ => exact hx
    | ⟨2, _⟩ => exact hy
  have h := saturate hE hΓ (indHeadSpec E ηEq ⟨0, by decide⟩ ls) hTele hBody hxs
  have h' : E[Γ] ⊢ .app (.app (.app (eqHeadT E ηEq).wkClosed β) x) y ≡
      (indHeadSpec E ηEq ⟨0, by decide⟩ ls).body.subst ![β, x, y] :
      (indHeadSpec E ηEq ⟨0, by decide⟩ ls).ret.subst ![β, x, y] := h
  have hret : (indHeadSpec E ηEq ⟨0, by decide⟩ ls).ret.subst ![β, x, y] = .sort .zero := by
    simp [indHeadSpec, hblk, Eq.block]
  rw [hret] at h'
  convert h' using 1
  simp only [indHeadSpec, Quot.eqApp, hls, Expr.subst_ind, Expr.subst_var]
  congr 1 <;> funext i <;> match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

end QuotLiftConv

section QuotLiftConv2

variable {ζ : Sigs} {ℓ : Nat}

/-- `r a b : Prop` for `r : α → α → Prop` and `a b : α`. -/
theorem rel_app2 {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {α r a b : Expr ζ ℓ n} {u : Level ℓ}
    (hα : E[Γ] ⊢ α : .sort u) (hr : E[Γ] ⊢ r : Quot.relType α) (ha : E[Γ] ⊢ a : α)
    (hb : E[Γ] ⊢ b : α) : E[Γ] ⊢ .app (.app r a) b : .sort .zero := by
  have hαw : E[Γ.snoc α] ⊢ α.wk : .sort u := hα.wk α
  have hT' : E[Γ.snoc α] ⊢ .forallE α.wk .prop : .sort (.imax u (.succ .zero)) :=
    .forallEDF hαw .sortDF .sortDF
  have e : (Expr.forallE α.wk Expr.prop).inst a = .forallE α .prop := by
    change Expr.forallE (α.wk.inst a) (Expr.prop.subst _) = _
    rw [Expr.inst_wk]; rfl
  have h1 : E[Γ] ⊢ .app r a : .forallE α .prop := by
    have := Defeq.appDF hα hT' hr ha (by rw [e]; exact .forallEDF hα .sortDF .sortDF)
    rwa [e] at this
  exact Defeq.appDF hα (.sortDF (l := .zero)) h1 hb .sortDF

end QuotLiftConv2

section QuotLiftConv3

variable {ζ : Sigs}

theorem var_get {ℓ : Nat} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (v : Var n)
    {T : Expr ζ ℓ n} (h : Γ.get v = T) : E[Γ] ⊢ .var v : T := h ▸ hΓ.var v

macro "get_tac" : tactic => `(tactic| first
  | rfl
  | simp [Ctx.get, Expr.wk, Expr.wkFrom, Ren.wkFrom, Ren.lift, Quot.relType])

private theorem quotLift_compat_conv {E : Env ζ} (hE : EnvWF E)
    (ηEq : Head ζ (.inductive Eq.sig)) (hblk : (E.get ηEq).block = Eq.block) :
    let p0 : Level 2 := .param ⟨0, by omega⟩
    let p1 : Level 2 := .param ⟨1, by omega⟩
    let Γ2 : Ctx ζ 2 0 2 := #t[.sort p0, Quot.relType (.var ⟨0, by omega⟩)]
    let Γ3 := Γ2.snoc (.sort p1)
    let F : Expr ζ 2 3 := .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩)
    let Γ4 := Γ3.snoc F
    E[Γ4] ⊢ .forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩)
      (.forallE (.app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩))
        (.app (.app (.app (eqHeadT E ηEq).wkClosed (.var ⟨2, by omega⟩))
          (.app (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)))
          (.app (.var ⟨3, by omega⟩) (.var ⟨5, by omega⟩))))) ≡
      Quot.compatType ηEq p1 (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
        (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩) typ := by
  let p0 : Level 2 := .param ⟨0, by omega⟩
  let p1 : Level 2 := .param ⟨1, by omega⟩
  let Γ2 : Ctx ζ 2 0 2 := #t[.sort p0, Quot.relType (.var ⟨0, by omega⟩)]
  have hΓ2 : E[Γ2] ⊢ ok := ctx_alpha_rel_ok p0
  let Γ3 := Γ2.snoc (.sort p1)
  have hΓ3 : E[Γ3] ⊢ ok := hΓ2.snoc ⟨_, .sortDF⟩
  have hv0_3 : E[Γ3] ⊢ (.var ⟨0, by omega⟩ : Expr ζ 2 3) : .sort p0 := var_get hΓ3 ⟨0, by omega⟩ (by get_tac)
  let Γ3a := Γ3.snoc (.var ⟨0, by omega⟩)
  have hΓ3a : E[Γ3a] ⊢ ok := hΓ3.snoc ⟨_, hv0_3⟩
  have hv2_3a : E[Γ3a] ⊢ (.var ⟨2, by omega⟩ : Expr ζ 2 4) : .sort p1 := var_get hΓ3a ⟨2, by omega⟩ (by get_tac)
  let F : Expr ζ 2 3 := .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩)
  have hF : E[Γ3] ⊢ F : .sort (.imax p0 p1) := .forallEDF hv0_3 hv2_3a hv2_3a
  let Γ4 := Γ3.snoc F
  have hΓ4 : E[Γ4] ⊢ ok := hΓ3.snoc ⟨_, hF⟩
  have hv0_4 : E[Γ4] ⊢ (.var ⟨0, by omega⟩ : Expr ζ 2 4) : .sort p0 := var_get hΓ4 ⟨0, by omega⟩ (by get_tac)
  let Γ5a := Γ4.snoc (.var ⟨0, by omega⟩)
  have hΓ5a : E[Γ5a] ⊢ ok := hΓ4.snoc ⟨_, hv0_4⟩
  have hv0_5a : E[Γ5a] ⊢ (.var ⟨0, by omega⟩ : Expr ζ 2 5) : .sort p0 := var_get hΓ5a ⟨0, by omega⟩ (by get_tac)
  let Γ5b := Γ5a.snoc (.var ⟨0, by omega⟩)
  have hΓ5b : E[Γ5b] ⊢ ok := hΓ5a.snoc ⟨_, hv0_5a⟩
  have hrab : E[Γ5b] ⊢ .app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩) :
      .sort .zero :=
    rel_app2 (var_get hΓ5b ⟨0, by omega⟩ (by get_tac)) (var_get hΓ5b ⟨1, by omega⟩ (by get_tac))
      (var_get hΓ5b ⟨4, by omega⟩ (by get_tac)) (var_get hΓ5b ⟨5, by omega⟩ (by get_tac))
  let Γ6 := Γ5b.snoc (.app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩))
  have hΓ6 : E[Γ6] ⊢ ok := hΓ5b.snoc ⟨_, hrab⟩
  have hv2_6 : E[Γ6] ⊢ (.var ⟨2, by omega⟩ : Expr ζ 2 7) : .sort p1 := var_get hΓ6 ⟨2, by omega⟩ (by get_tac)
  have hv0_6 : E[Γ6] ⊢ (.var ⟨0, by omega⟩ : Expr ζ 2 7) : .sort p0 := var_get hΓ6 ⟨0, by omega⟩ (by get_tac)
  have hv2_6a : E[Γ6.snoc (.var ⟨0, by omega⟩)] ⊢ (.var ⟨2, by omega⟩ : Expr ζ 2 8) : .sort p1 :=
    var_get (hΓ6.snoc ⟨_, hv0_6⟩) ⟨2, by omega⟩ (by get_tac)
  have hfa : E[Γ6] ⊢ .app (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩) : (.var ⟨2, by omega⟩ : Expr ζ 2 7) :=
    Defeq.appDF hv0_6 hv2_6a (var_get hΓ6 ⟨3, by omega⟩ (by get_tac)) (var_get hΓ6 ⟨4, by omega⟩ (by get_tac)) hv2_6
  have hfb : E[Γ6] ⊢ .app (.var ⟨3, by omega⟩) (.var ⟨5, by omega⟩) : (.var ⟨2, by omega⟩ : Expr ζ 2 7) :=
    Defeq.appDF hv0_6 hv2_6a (var_get hΓ6 ⟨3, by omega⟩ (by get_tac)) (var_get hΓ6 ⟨5, by omega⟩ (by get_tac)) hv2_6
  have hEq7 := eqHead_conv hE ηEq hblk hΓ6 hv2_6 hfa hfb
  exact pi_conv hv0_4 (IsType.typeEq ⟨_, hv0_4⟩)
    (pi_conv hv0_5a (IsType.typeEq ⟨_, hv0_5a⟩)
      (pi_conv hrab (IsType.typeEq ⟨_, hrab⟩) (TypeEq.ofDefEq hEq7)))

/-- Q4 for `Quot.lift`. -/
theorem quotLift_converts {E : Env ζ} (hE : EnvWF E) (η : Head ζ .quot)
    (ηEq : Head ζ (.inductive Eq.sig)) (hblk : (E.get ηEq).block = Eq.block)
    (heq : (E.get η).eqHead = ηEq) :
    ∃ Hs, quotHeadSpec E η .lift ([.param ⟨0, by omega⟩, .param ⟨1, by omega⟩]) = some Hs ∧
      E[.nil] ⊢ quotLiftA E η ηEq ≡ Hs.type typ := by
  let p0 : Level 2 := .param ⟨0, by omega⟩
  let p1 : Level 2 := .param ⟨1, by omega⟩
  obtain ⟨Hs, hHs, hty⟩ := quotHeadSpec_lift E η p0 p1
  refine ⟨Hs, hHs, ?_⟩
  rw [hty, heq]
  let Γ2 : Ctx ζ 2 0 2 := #t[.sort p0, Quot.relType (.var ⟨0, by omega⟩)]
  have hΓ2 : E[Γ2] ⊢ ok := ctx_alpha_rel_ok p0
  let Γ3 := Γ2.snoc (.sort p1)
  have hΓ3 : E[Γ3] ⊢ ok := hΓ2.snoc ⟨_, .sortDF⟩
  have hv0_3 : E[Γ3] ⊢ (.var ⟨0, by omega⟩ : Expr ζ 2 3) : .sort p0 := var_get hΓ3 ⟨0, by omega⟩ (by get_tac)
  let Γ3a := Γ3.snoc (.var ⟨0, by omega⟩)
  have hΓ3a : E[Γ3a] ⊢ ok := hΓ3.snoc ⟨_, hv0_3⟩
  have hv2_3a : E[Γ3a] ⊢ (.var ⟨2, by omega⟩ : Expr ζ 2 4) : .sort p1 := var_get hΓ3a ⟨2, by omega⟩ (by get_tac)
  let F : Expr ζ 2 3 := .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩)
  have hF : E[Γ3] ⊢ F : .sort (.imax p0 p1) := .forallEDF hv0_3 hv2_3a hv2_3a
  let Γ4 := Γ3.snoc F
  have hΓ4 : E[Γ4] ⊢ ok := hΓ3.snoc ⟨_, hF⟩
  have hcompat := quotLift_compat_conv hE ηEq hblk
  obtain ⟨uC, hC⟩ := hcompat.left
  let Γ5 := Γ4.snoc (.forallE (.var ⟨0, by omega⟩) (.forallE (.var ⟨0, by omega⟩)
      (.forallE (.app (.app (.var ⟨1, by omega⟩) (.var ⟨4, by omega⟩)) (.var ⟨5, by omega⟩))
        (.app (.app (.app (eqHeadT E ηEq).wkClosed (.var ⟨2, by omega⟩))
          (.app (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)))
          (.app (.var ⟨3, by omega⟩) (.var ⟨5, by omega⟩))))))
  have hΓ5 : E[Γ5] ⊢ ok := hΓ4.snoc ⟨_, hC⟩
  have hg50 : Γ5.get ⟨0, by omega⟩ = .sort p0 := rfl
  have hg41 : Γ4.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩) := by
    simp [Γ4, Γ3, Γ2, Ctx.get, Expr.wk, Quot.relType]
  have hg51 : Γ5.get ⟨1, by omega⟩ = Quot.relType (.var ⟨0, by omega⟩) := by
    change (Γ4.get ⟨1, by omega⟩).wk = _
    rw [hg41]
    simp [Expr.wk, Quot.relType]
  have hq5 := qApp_conv hE η p0 (by omega) hΓ5 (tyArgs_typed η p0 (by omega) hΓ5 hg50 hg51)
  let Γ6q := Γ5.snoc (qApp η p0 5 (by omega))
  have hΓ6q : E[Γ6q] ⊢ ok := hΓ5.snoc ⟨_, hq5.left⟩
  have hbody : E[Γ6q] ⊢ (.var ⟨2, by omega⟩ : Expr ζ 2 6) : .sort p1 := var_get hΓ6q ⟨2, by omega⟩ (by get_tac)
  have hrel : E[(#t[.sort p0] : Ctx ζ 2 0 1)] ⊢ Quot.relType (.var ⟨0, by omega⟩) :
      .sort (.imax p0 (.imax p0 .one)) := Quot.relType_congr (var0_alpha p0)
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  refine pi_conv hrel (IsType.typeEq ⟨_, hrel⟩) ?_
  refine pi_conv .sortDF (IsType.typeEq ⟨_, .sortDF⟩) ?_
  refine pi_conv hF (IsType.typeEq ⟨_, hF⟩) ?_
  refine pi_conv hC hcompat ?_
  exact pi_conv hq5.left (TypeEq.ofDefEq hq5) (IsType.typeEq ⟨_, hbody⟩)

end QuotLiftConv3

end Leap.SessionTheory
