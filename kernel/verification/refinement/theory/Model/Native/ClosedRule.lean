module

public import Model.Native.Basic
public import Metalean.Typing.Telescope
public import Metalean.Checker.Value.PartialHead

/-!
# Closed checks to open rules, Peano typing, and substitution instantiation helpers

`pi_wkClosed_apps_congr`, `rule_of_closed`, `inst_of_closed`,
`peano_of_typing`, `ReservedNatBool.peano`/`bools`, `opEq_lift_nat`/`bool`, and `inst0`..`inst6`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-! ### `pi_wkClosed_apps_congr`, `rule_of_closed`, and `inst_of_closed` -/

private theorem pi_wkClosed_apps_congr_aux {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} (Δ : Ctx ζ ℓ 0 (0 + k)) (ret : Expr ζ ℓ (0 + k))
    {f₁ f₂ : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) ⊣ Δ) :
    E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hsub : (fun v : Var 0 => xs ⟨v.val, by omega⟩) = Fin.elim0 := funext fun v => v.elim0
    rw [hsub, Expr.subst_closed]
    simpa [Ctx.pi, Tele.foldr, Expr.apps] using hf
  | snoc m Δ₀ t ih =>
    rw [Expr.apps_last, Expr.apps_last]
    have ⟨hΔ₀, ⟨u, ht⟩⟩ : E[Δ₀] ⊢ ok ∧ E[Δ₀] ⊢ t typ := by
      cases hTele with | snoc h1 h2 => exact ⟨h1, h2⟩
    have ⟨v, hret⟩ := hRet
    have hPiRet : E[Δ₀] ⊢ .forallE t ret typ := ⟨_, .forallEDF ht hret hret⟩
    have hxs0 : E[Γ] ⊢ (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) ⊣ Δ₀ := by
      intro w
      have hw := hxs w.castSucc
      have hget : Ctx.get w.castSucc (Δ₀.snoc t) = (Ctx.get w Δ₀).wk := by
        simp [Ctx.get]; omega
      rw [hget, Expr.wk_subst] at hw
      exact hw
    have hfn := ih (.forallE t ret) (fun p : Fin m => xs p.castSucc) hΔ₀ hPiRet hf hxs0
    rw [Expr.subst_forallE] at hfn
    have hlast : E[Γ] ⊢ xs (Fin.last m) :
        t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) := by
      have hw := hxs (Fin.last (0 + m))
      rw [Ctx.get_last, Expr.wk_subst] at hw
      dsimp only at hw
      have h1 : xs ⟨(Fin.last (0 + m)).val, by omega⟩ = xs (Fin.last m) :=
        congrArg xs (Fin.ext (by simp))
      rw [h1] at hw
      exact hw
    have ht_sub : E[Γ] ⊢ t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) : .sort u :=
      ht.substitution hxs0
    have hret_sub : E[Γ.snoc (t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))] ⊢
        ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc)) : .sort v :=
      hret.substitution (hxs0.lift ⟨u, ht⟩)
    have happ := Defeq.appDF ht_sub hret_sub hfn hlast (hret_sub.inst_congr hlast)
    have hinst : (ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))).inst
        (xs (Fin.last m)) = ret.subst (fun v : Var (0 + m + 1) => xs ⟨v.val, by omega⟩) := by
      rw [Expr.inst_subst_lift]
      congr 1; funext w
      cases w using Fin.lastCases with
      | last => simp only [Subst.extend_last]; congr 1; apply Fin.ext; simp
      | cast w => simp only [Subst.extend_castSucc]; congr 1
    rwa [hinst] at happ

theorem pi_wkClosed_apps_congr {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} (Δ : Ctx ζ ℓ 0 k) (ret : Expr ζ ℓ k)
    {f₁ f₂ : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ xs ⊣ Δ) :
    E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst xs := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Ctx ζ ℓ 0 m) (ret : Expr ζ ℓ m),
      E[Δ] ⊢ ok → E[Δ] ⊢ ret typ → E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed →
      (E[Γ] ⊢ (fun v : Var m => xs ⟨v.val, by omega⟩) ⊣ Δ) →
      E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst (fun v : Var m => xs ⟨v.val, by omega⟩) := by
    rintro _ rfl Δ ret hT hR hf' hxs'
    exact pi_wkClosed_apps_congr_aux Δ ret xs hT hR hf' hxs'
  exact hgen k (Nat.zero_add k).symm Δ ret hTele hRet hf hxs

theorem rule_of_closed {ζ : Sigs} {E : Env ζ} {k : Nat}
    {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (h : ClosedCheck E Γ₀ T lhs rhs) :
    Metalean.Checker.Acceleration.Rule E Γ₀ lhs rhs T := by
  obtain ⟨u, hPi⟩ := h.type
  have ⟨hΓ₀, hT⟩ := Ctx.pi_isType_invR (Γ := (.nil : Ctx ζ 0 0 0)) Γ₀ .nil hPi
  have hΓ₀' : E[Γ₀] ⊢ ok := by simpa using hΓ₀
  have hT' : E[Γ₀] ⊢ T typ := by simpa using hT
  have hWk : E[Γ₀] ⊢ (Γ₀.lam lhs).wkClosed ≡ (Γ₀.lam rhs).wkClosed : (Γ₀.pi T).wkClosed :=
    h.conv.wkClosed (Γ := Γ₀)
  have hApps : E[Γ₀] ⊢ (Γ₀.lam lhs).wkClosed.apps Subst.id ≡
      (Γ₀.lam rhs).wkClosed.apps Subst.id : T := by
    have ha := pi_wkClosed_apps_congr Γ₀ T Subst.id hΓ₀' hT' hWk (SubstWF.id hΓ₀')
    simpa [Expr.subst_id] using ha
  have hβL : E[Γ₀] ⊢ (Γ₀.lam lhs).wkClosed.apps Subst.id ≡ lhs : T := by
    have hb := Metalean.Checker.Value.Ctx.lam_wkClosed_apps_beta Γ₀ lhs Subst.id hE hΓ₀' hApps.left
    simpa [Expr.subst_id] using hb
  have hβR : E[Γ₀] ⊢ (Γ₀.lam rhs).wkClosed.apps Subst.id ≡ rhs : T := by
    have hb := Metalean.Checker.Value.Ctx.lam_wkClosed_apps_beta Γ₀ rhs Subst.id hE hΓ₀' hApps.symm.left
    simpa [Expr.subst_id] using hb
  exact ⟨hΓ₀', hβL.symm.trans (hApps.trans hβR)⟩

theorem inst_of_closed {ζ : Sigs} {E : Env ζ} {k : Nat}
    {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (h : ClosedCheck E Γ₀ T lhs rhs) :
    Inst E Γ₀ T lhs rhs :=
  fun _ _ hσ => (rule_of_closed hE h).inst hσ

/-! ### `peano_of_typing`, `ReservedNatBool.peano`/`bools`, and context lifting -/

theorem peano_of_typing {ζ : Sigs} {E : Env ζ} (_hE : EnvWF E)
    {nat zero succ : Expr ζ 0 0}
    (hZ : E[(.nil : Ctx ζ 0 0 0)] ⊢ zero : nat)
    (hS : E[(.nil : Ctx ζ 0 0 0)] ⊢ succ : .forallE nat nat.wk) :
    ∀ k : Nat, E[(.nil : Ctx ζ 0 0 0)] ⊢ numeral zero succ k : nat := by
  have ⟨u, hPi⟩ := hS.regular
  have ⟨⟨v₁, hNat⟩, ⟨v₂, hNatWk⟩⟩ := hPi.forallE_inv
  intro k
  induction k with
  | zero => exact hZ
  | succ k ih =>
    have happ := Defeq.appDF hNat hNatWk hS ih (hNatWk.inst_congr ih)
    simpa [numeral, Expr.inst_wk] using happ

/-- Extract `Peano P.E` from `ReservedNatBool P`. -/
noncomputable def ReservedNatBool.peano {P : Model.Pred} (R : ReservedNatBool P) : Peano P.E :=
  let h := R.natTyped
  let nat := Classical.choose h
  let zero := Classical.choose (Classical.choose_spec h)
  let succ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨nat, zero, succ, peano_of_typing P.wf hspec.2.2.2.1 hspec.2.2.2.2⟩

/-- Extract `Option (Bools P.E)` from `ReservedNatBool P`. -/
noncomputable def ReservedNatBool.bools {P : Model.Pred} (R : ReservedNatBool P) :
    Option (Bools P.E) :=
  match hb : R.boolRows with
  | none => none
  | some (rB, rF, rT) =>
    let h := R.boolHeads rB rF rT hb
    let bool := Classical.choose h
    let ff := Classical.choose (Classical.choose_spec h)
    let tt := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    some ⟨bool, ff, tt⟩

theorem opEq_lift_nat {ζ : Sigs} {E : Env ζ} {P : Peano E} {op : Expr ζ 0 0}
    {f : Nat → Nat → Nat} (h : NatEq P op f) :
    ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx ζ ℓ 0 n) (a b : Nat),
      E[Γ] ⊢ ((ap₂ op (P.lit a) (P.lit b)).instL Fin.elim0).wkClosed ≡
        ((P.lit (f a b)).instL Fin.elim0).wkClosed :
        (P.nat.instL Fin.elim0).wkClosed :=
  fun _ _ Γ a b => ((h a b).instLevel Fin.elim0).wkClosed (Γ := Γ)

theorem opEq_lift_bool {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {op : Expr ζ 0 0}
    {f : Nat → Nat → Bool} (h : BoolEq P Bl op f) :
    ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx ζ ℓ 0 n) (a b : Nat),
      E[Γ] ⊢ ((ap₂ op (P.lit a) (P.lit b)).instL Fin.elim0).wkClosed ≡
        ((Bl.lit (f a b)).instL Fin.elim0).wkClosed :
        (Bl.bool.instL Fin.elim0).wkClosed :=
  fun _ _ Γ a b => ((h a b).instLevel Fin.elim0).wkClosed (Γ := Γ)

/-! ### Closed-substitution instantiation helpers (`inst0`..`inst6`) -/

section InstHelpers
variable {ζ : Sigs} {E : Env ζ}

abbrev σ0 : Subst ζ 0 0 0 := Fin.elim0
abbrev σ1 (a0 : Expr ζ 0 0) : Subst ζ 0 1 0 := Subst.extend σ0 a0
abbrev σ2 (a0 a1 : Expr ζ 0 0) : Subst ζ 0 2 0 := Subst.extend (σ1 a0) a1
abbrev σ3 (a0 a1 a2 : Expr ζ 0 0) : Subst ζ 0 3 0 := Subst.extend (σ2 a0 a1) a2
abbrev σ4 (a0 a1 a2 a3 : Expr ζ 0 0) : Subst ζ 0 4 0 := Subst.extend (σ3 a0 a1 a2) a3
abbrev σ5 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : Subst ζ 0 5 0 := Subst.extend (σ4 a0 a1 a2 a3) a4
abbrev σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : Subst ζ 0 6 0 := Subst.extend (σ5 a0 a1 a2 a3 a4) a5

theorem inst0 {T lhs rhs : Expr ζ 0 0} (h : Inst E tele0 T lhs rhs) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs ≡ rhs : T := by
  have h' := h σ0 σ0 SubstEq.nil
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  simpa [hid, Expr.subst_id] using h'

theorem inst1 {t0 : Expr ζ 0 0} {T lhs rhs : Expr ζ 0 1}
    (h : Inst E (tele1 t0) T lhs rhs)
    {a0 b0 : Expr ζ 0 0} (h0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a0 ≡ b0 : t0) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst (σ1 a0) ≡ rhs.subst (σ1 b0) : T.subst (σ1 a0) := by
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  exact h (σ1 a0) (σ1 b0)
    (SubstEq.extend (by simpa [hid, Expr.subst_id] using h0) SubstEq.nil)

theorem inst2 {t0 : Expr ζ 0 0} {t1 : Expr ζ 0 1} {T lhs rhs : Expr ζ 0 2}
    (h : Inst E (tele2 t0 t1) T lhs rhs)
    {a0 b0 a1 b1 t1' : Expr ζ 0 0}
    (h0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a0 ≡ b0 : t0)
    (h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a1 ≡ b1 : t1')
    (ht1 : t1.subst (σ1 a0) = t1' := by simp <;> rfl) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst (σ2 a0 a1) ≡ rhs.subst (σ2 b0 b1) : T.subst (σ2 a0 a1) := by
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  exact h (σ2 a0 a1) (σ2 b0 b1)
    (SubstEq.extend (ht1 ▸ h1) (SubstEq.extend (by simpa [hid, Expr.subst_id] using h0) SubstEq.nil))

theorem inst3 {t0 : Expr ζ 0 0} {t1 : Expr ζ 0 1} {t2 : Expr ζ 0 2} {T lhs rhs : Expr ζ 0 3}
    (h : Inst E (tele3 t0 t1 t2) T lhs rhs)
    {a0 b0 a1 b1 a2 b2 t1' t2' : Expr ζ 0 0}
    (h0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a0 ≡ b0 : t0)
    (h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a1 ≡ b1 : t1')
    (h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a2 ≡ b2 : t2')
    (ht1 : t1.subst (σ1 a0) = t1' := by simp <;> rfl)
    (ht2 : t2.subst (σ2 a0 a1) = t2' := by simp <;> rfl) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst (σ3 a0 a1 a2) ≡ rhs.subst (σ3 b0 b1 b2) :
      T.subst (σ3 a0 a1 a2) := by
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  exact h (σ3 a0 a1 a2) (σ3 b0 b1 b2)
    (SubstEq.extend (ht2 ▸ h2) (SubstEq.extend (ht1 ▸ h1)
      (SubstEq.extend (by simpa [hid, Expr.subst_id] using h0) SubstEq.nil)))

theorem inst4 {t0 : Expr ζ 0 0} {t1 : Expr ζ 0 1} {t2 : Expr ζ 0 2} {t3 : Expr ζ 0 3}
    {T lhs rhs : Expr ζ 0 4}
    (h : Inst E (tele4 t0 t1 t2 t3) T lhs rhs)
    {a0 b0 a1 b1 a2 b2 a3 b3 t1' t2' t3' : Expr ζ 0 0}
    (h0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a0 ≡ b0 : t0)
    (h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a1 ≡ b1 : t1')
    (h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a2 ≡ b2 : t2')
    (h3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a3 ≡ b3 : t3')
    (ht1 : t1.subst (σ1 a0) = t1' := by simp <;> rfl)
    (ht2 : t2.subst (σ2 a0 a1) = t2' := by simp <;> rfl)
    (ht3 : t3.subst (σ3 a0 a1 a2) = t3' := by simp <;> rfl) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst (σ4 a0 a1 a2 a3) ≡ rhs.subst (σ4 b0 b1 b2 b3) :
      T.subst (σ4 a0 a1 a2 a3) := by
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  exact h (σ4 a0 a1 a2 a3) (σ4 b0 b1 b2 b3)
    (SubstEq.extend (ht3 ▸ h3) (SubstEq.extend (ht2 ▸ h2) (SubstEq.extend (ht1 ▸ h1)
      (SubstEq.extend (by simpa [hid, Expr.subst_id] using h0) SubstEq.nil))))

theorem inst5 {t0 : Expr ζ 0 0} {t1 : Expr ζ 0 1} {t2 : Expr ζ 0 2} {t3 : Expr ζ 0 3}
    {t4 : Expr ζ 0 4} {T lhs rhs : Expr ζ 0 5}
    (h : Inst E (tele5 t0 t1 t2 t3 t4) T lhs rhs)
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 t1' t2' t3' t4' : Expr ζ 0 0}
    (h0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a0 ≡ b0 : t0)
    (h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a1 ≡ b1 : t1')
    (h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a2 ≡ b2 : t2')
    (h3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a3 ≡ b3 : t3')
    (h4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a4 ≡ b4 : t4')
    (ht1 : t1.subst (σ1 a0) = t1' := by simp <;> rfl)
    (ht2 : t2.subst (σ2 a0 a1) = t2' := by simp <;> rfl)
    (ht3 : t3.subst (σ3 a0 a1 a2) = t3' := by simp <;> rfl)
    (ht4 : t4.subst (σ4 a0 a1 a2 a3) = t4' := by simp <;> rfl) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst (σ5 a0 a1 a2 a3 a4) ≡ rhs.subst (σ5 b0 b1 b2 b3 b4) :
      T.subst (σ5 a0 a1 a2 a3 a4) := by
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  exact h (σ5 a0 a1 a2 a3 a4) (σ5 b0 b1 b2 b3 b4)
    (SubstEq.extend (ht4 ▸ h4) (SubstEq.extend (ht3 ▸ h3) (SubstEq.extend (ht2 ▸ h2) (SubstEq.extend (ht1 ▸ h1)
      (SubstEq.extend (by simpa [hid, Expr.subst_id] using h0) SubstEq.nil)))))

theorem inst6 {t0 : Expr ζ 0 0} {t1 : Expr ζ 0 1} {t2 : Expr ζ 0 2} {t3 : Expr ζ 0 3}
    {t4 : Expr ζ 0 4} {t5 : Expr ζ 0 5} {T lhs rhs : Expr ζ 0 6}
    (h : Inst E (tele6 t0 t1 t2 t3 t4 t5) T lhs rhs)
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 t1' t2' t3' t4' t5' : Expr ζ 0 0}
    (h0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a0 ≡ b0 : t0)
    (h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a1 ≡ b1 : t1')
    (h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a2 ≡ b2 : t2')
    (h3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a3 ≡ b3 : t3')
    (h4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a4 ≡ b4 : t4')
    (h5 : E[(.nil : Ctx ζ 0 0 0)] ⊢ a5 ≡ b5 : t5')
    (ht1 : t1.subst (σ1 a0) = t1' := by simp <;> rfl)
    (ht2 : t2.subst (σ2 a0 a1) = t2' := by simp <;> rfl)
    (ht3 : t3.subst (σ3 a0 a1 a2) = t3' := by simp <;> rfl)
    (ht4 : t4.subst (σ4 a0 a1 a2 a3) = t4' := by simp <;> rfl)
    (ht5 : t5.subst (σ5 a0 a1 a2 a3 a4) = t5' := by simp <;> rfl) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst (σ6 a0 a1 a2 a3 a4 a5) ≡
      rhs.subst (σ6 b0 b1 b2 b3 b4 b5) : T.subst (σ6 a0 a1 a2 a3 a4 a5) := by
  have hid : (σ0 : Subst ζ 0 0 0) = Subst.id := funext fun i => Fin.elim0 i
  exact h (σ6 a0 a1 a2 a3 a4 a5) (σ6 b0 b1 b2 b3 b4 b5)
    (SubstEq.extend (ht5 ▸ h5) (SubstEq.extend (ht4 ▸ h4) (SubstEq.extend (ht3 ▸ h3)
      (SubstEq.extend (ht2 ▸ h2) (SubstEq.extend (ht1 ▸ h1)
        (SubstEq.extend (by simpa [hid, Expr.subst_id] using h0) SubstEq.nil))))))

-- `@[simp]` evaluation of `σ1`..`σ6` at concrete indices
@[simp] theorem σ1_0 (a0 : Expr ζ 0 0) : σ1 a0 (0 : Var 1) = a0 := rfl

@[simp] theorem σ2_0 (a0 a1 : Expr ζ 0 0) : σ2 a0 a1 (0 : Var 2) = a0 := rfl
@[simp] theorem σ2_1 (a0 a1 : Expr ζ 0 0) : σ2 a0 a1 (1 : Var 2) = a1 := rfl

@[simp] theorem σ3_0 (a0 a1 a2 : Expr ζ 0 0) : σ3 a0 a1 a2 (0 : Var 3) = a0 := rfl
@[simp] theorem σ3_1 (a0 a1 a2 : Expr ζ 0 0) : σ3 a0 a1 a2 (1 : Var 3) = a1 := rfl
@[simp] theorem σ3_2 (a0 a1 a2 : Expr ζ 0 0) : σ3 a0 a1 a2 (2 : Var 3) = a2 := rfl

@[simp] theorem σ4_0 (a0 a1 a2 a3 : Expr ζ 0 0) : σ4 a0 a1 a2 a3 (0 : Var 4) = a0 := rfl
@[simp] theorem σ4_1 (a0 a1 a2 a3 : Expr ζ 0 0) : σ4 a0 a1 a2 a3 (1 : Var 4) = a1 := rfl
@[simp] theorem σ4_2 (a0 a1 a2 a3 : Expr ζ 0 0) : σ4 a0 a1 a2 a3 (2 : Var 4) = a2 := rfl
@[simp] theorem σ4_3 (a0 a1 a2 a3 : Expr ζ 0 0) : σ4 a0 a1 a2 a3 (3 : Var 4) = a3 := rfl

@[simp] theorem σ5_0 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : σ5 a0 a1 a2 a3 a4 (0 : Var 5) = a0 := rfl
@[simp] theorem σ5_1 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : σ5 a0 a1 a2 a3 a4 (1 : Var 5) = a1 := rfl
@[simp] theorem σ5_2 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : σ5 a0 a1 a2 a3 a4 (2 : Var 5) = a2 := rfl
@[simp] theorem σ5_3 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : σ5 a0 a1 a2 a3 a4 (3 : Var 5) = a3 := rfl
@[simp] theorem σ5_4 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : σ5 a0 a1 a2 a3 a4 (4 : Var 5) = a4 := rfl

@[simp] theorem σ6_0 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : σ6 a0 a1 a2 a3 a4 a5 (0 : Var 6) = a0 := rfl
@[simp] theorem σ6_1 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : σ6 a0 a1 a2 a3 a4 a5 (1 : Var 6) = a1 := rfl
@[simp] theorem σ6_2 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : σ6 a0 a1 a2 a3 a4 a5 (2 : Var 6) = a2 := rfl
@[simp] theorem σ6_3 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : σ6 a0 a1 a2 a3 a4 a5 (3 : Var 6) = a3 := rfl
@[simp] theorem σ6_4 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : σ6 a0 a1 a2 a3 a4 a5 (4 : Var 6) = a4 := rfl
@[simp] theorem σ6_5 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : σ6 a0 a1 a2 a3 a4 a5 (5 : Var 6) = a5 := rfl

-- `@[simp]` evaluation of `v i` under `σ1`..`σ6`
@[simp] theorem v0_σ1 (a0 : Expr ζ 0 0) : (v (k := 1) 0).subst (σ1 a0) = a0 := rfl

@[simp] theorem v0_σ2 (a0 a1 : Expr ζ 0 0) : (v (k := 2) 0).subst (σ2 a0 a1) = a0 := rfl
@[simp] theorem v1_σ2 (a0 a1 : Expr ζ 0 0) : (v (k := 2) 1).subst (σ2 a0 a1) = a1 := rfl

@[simp] theorem v0_σ3 (a0 a1 a2 : Expr ζ 0 0) : (v (k := 3) 0).subst (σ3 a0 a1 a2) = a0 := rfl
@[simp] theorem v1_σ3 (a0 a1 a2 : Expr ζ 0 0) : (v (k := 3) 1).subst (σ3 a0 a1 a2) = a1 := rfl
@[simp] theorem v2_σ3 (a0 a1 a2 : Expr ζ 0 0) : (v (k := 3) 2).subst (σ3 a0 a1 a2) = a2 := rfl

@[simp] theorem v0_σ4 (a0 a1 a2 a3 : Expr ζ 0 0) : (v (k := 4) 0).subst (σ4 a0 a1 a2 a3) = a0 := rfl
@[simp] theorem v1_σ4 (a0 a1 a2 a3 : Expr ζ 0 0) : (v (k := 4) 1).subst (σ4 a0 a1 a2 a3) = a1 := rfl
@[simp] theorem v2_σ4 (a0 a1 a2 a3 : Expr ζ 0 0) : (v (k := 4) 2).subst (σ4 a0 a1 a2 a3) = a2 := rfl
@[simp] theorem v3_σ4 (a0 a1 a2 a3 : Expr ζ 0 0) : (v (k := 4) 3).subst (σ4 a0 a1 a2 a3) = a3 := rfl

@[simp] theorem v0_σ5 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : (v (k := 5) 0).subst (σ5 a0 a1 a2 a3 a4) = a0 := rfl
@[simp] theorem v1_σ5 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : (v (k := 5) 1).subst (σ5 a0 a1 a2 a3 a4) = a1 := rfl
@[simp] theorem v2_σ5 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : (v (k := 5) 2).subst (σ5 a0 a1 a2 a3 a4) = a2 := rfl
@[simp] theorem v3_σ5 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : (v (k := 5) 3).subst (σ5 a0 a1 a2 a3 a4) = a3 := rfl
@[simp] theorem v4_σ5 (a0 a1 a2 a3 a4 : Expr ζ 0 0) : (v (k := 5) 4).subst (σ5 a0 a1 a2 a3 a4) = a4 := rfl

@[simp] theorem v0_σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : (v (k := 6) 0).subst (σ6 a0 a1 a2 a3 a4 a5) = a0 := rfl
@[simp] theorem v1_σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : (v (k := 6) 1).subst (σ6 a0 a1 a2 a3 a4 a5) = a1 := rfl
@[simp] theorem v2_σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : (v (k := 6) 2).subst (σ6 a0 a1 a2 a3 a4 a5) = a2 := rfl
@[simp] theorem v3_σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : (v (k := 6) 3).subst (σ6 a0 a1 a2 a3 a4 a5) = a3 := rfl
@[simp] theorem v4_σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : (v (k := 6) 4).subst (σ6 a0 a1 a2 a3 a4 a5) = a4 := rfl
@[simp] theorem v5_σ6 (a0 a1 a2 a3 a4 a5 : Expr ζ 0 0) : (v (k := 6) 5).subst (σ6 a0 a1 a2 a3 a4 a5) = a5 := rfl

end InstHelpers

end Model.Native
