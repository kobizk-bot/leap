module

public import Model.Native.Decide

/-!
# Fuel recursion (`div`, `modCore`, `mod`)

`FuelHeads`, `RecHeads`, `FuelSch`/`FuelSchC`, `RecSch`/`RecSchC`,
`RecComputes`, `ModHeads`, `ModSch`/`ModSchC`, `fuel_go_eval`, `fuel_entry_eval`,
`div_computes`, `div_eval`, `mod_computes`, `modCore_eval`, `mod_eval`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-- Five closed heads of a fuel recursion (`native.rs:899-907`). -/
structure FuelHeads {ζ : Sigs} (E : Env ζ) where
  le : Expr ζ 0 0
  decLe : Expr ζ 0 0
  sub : Expr ζ 0 0
  ltSuccSelf : Expr ζ 0 0
  «lemma» : Expr ζ 0 0

/-- Parameterization of one fuel recursion (`native.rs:374-378, 966-975`). -/
structure RecHeads {ζ : Sigs} (E : Env ζ) where
  go : Expr ζ 0 0
  entry : Expr ζ 0 0
  division : Bool

namespace RecHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (R : RecHeads E)

def goApp {n : Nat} (y hy fuel x h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w R.go) ([y, hy, fuel, x, h])
def stepApp {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 n :=
  if R.division then P.S e else e
def baseApp {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n :=
  if R.division then P.Z else x

@[simp] theorem goApp_subst {k m : Nat} (y hy fuel x h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (R.goApp y hy fuel x h).subst σ =
      R.goApp (y.subst σ) (hy.subst σ) (fuel.subst σ) (x.subst σ) (h.subst σ) := by
  simp [goApp]

@[simp] theorem stepApp_subst {k m : Nat} (e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (R.stepApp P e).subst σ = R.stepApp P (e.subst σ) := by
  cases h : R.division <;> simp [stepApp, h, Expr.subst_app]

@[simp] theorem baseApp_subst {k m : Nat} (x : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (R.baseApp P x).subst σ = R.baseApp P (x.subst σ) := by
  cases h : R.division <;> simp [baseApp, h]

end RecHeads

namespace FuelHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E) (R : RecHeads E)

def leApp {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w F.le) a b
def ltApp {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := F.leApp (P.S a) b
def ltSuccApp {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n := .app (w F.ltSuccSelf) x
def lemmaApp {n : Nat} (x y fuel hy hle h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w F.«lemma») ([x, y, fuel, hy, hle, h])

/-- `fun p : 1 ≤ y => go y p (succ x) x (lt_succ_self x)` (`native.rs:978-986`). -/
def onPositive {n : Nat} (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (F.leApp (P.L 1) y)
    (R.goApp y.wk (.var (Fin.last n)) (P.S x.wk) x.wk (F.ltSuccApp x.wk))

/-- `fun _ : ¬(1 ≤ y) => base x` (`native.rs:988-994`). -/
def onZero {n : Nat} (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  konst (L.not (F.leApp (P.L 1) y)) (R.baseApp P x)

/-- `fun p : y ≤ x => step (go y hy fuel (x - y) (lemma x y fuel hy p h))` (`native.rs:996-1005`). -/
def onFits {n : Nat} (y hy fuel x h : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (F.leApp y x)
    (R.stepApp P
      (R.goApp y.wk hy.wk fuel.wk (ap₂ (w F.sub) x.wk y.wk)
        (F.lemmaApp x.wk y.wk fuel.wk hy.wk (.var (Fin.last n)) h.wk)))

/-- `fun _ : ¬(y ≤ x) => base x` (`native.rs:1007-1012`). -/
def onShort {n : Nat} (y x : Expr ζ 0 n) : Expr ζ 0 n :=
  konst (L.not (F.leApp y x)) (R.baseApp P x)

/-- Step telescope `(y : Nat) (hy : 1 ≤ y) (fuel : Nat) (x : Nat) (h : succ x ≤ succ fuel)`. -/
abbrev stepTele : Ctx ζ 0 0 5 :=
  tele5 P.N (F.leApp (P.L 1) (v 0)) P.N P.N (F.ltApp P (v 3) (P.S (v 2)))

@[simp] theorem leApp_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.leApp a b).subst σ = F.leApp (a.subst σ) (b.subst σ) := by
  simp [leApp]

@[simp] theorem ltApp_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.ltApp P a b).subst σ = F.ltApp P (a.subst σ) (b.subst σ) := by
  simp [ltApp, Expr.subst_app]

@[simp] theorem ltSuccApp_subst {k m : Nat} (x : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.ltSuccApp x).subst σ = F.ltSuccApp (x.subst σ) := by
  simp [ltSuccApp, Expr.subst_app]

@[simp] theorem lemmaApp_subst {k m : Nat} (x y fuel hy hle h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.lemmaApp x y fuel hy hle h).subst σ =
      F.lemmaApp (x.subst σ) (y.subst σ) (fuel.subst σ) (hy.subst σ) (hle.subst σ) (h.subst σ) := by
  simp [lemmaApp]

@[simp] theorem onPositive_subst {k m : Nat} (x y : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.onPositive P R x y).subst σ = F.onPositive P R (x.subst σ) (y.subst σ) := by
  simp [onPositive, Expr.subst_app, Expr.subst_lam, Expr.subst_var]

@[simp] theorem onZero_subst {k m : Nat} (x y : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.onZero P L R x y).subst σ = F.onZero P L R (x.subst σ) (y.subst σ) := by
  simp [onZero]

@[simp] theorem onFits_subst {k m : Nat} (y hy fuel x h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.onFits P R y hy fuel x h).subst σ =
      F.onFits P R (y.subst σ) (hy.subst σ) (fuel.subst σ) (x.subst σ) (h.subst σ) := by
  simp [onFits, Expr.subst_lam, Expr.subst_var]

@[simp] theorem onShort_subst {k m : Nat} (y x : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (F.onShort P L R y x).subst σ = F.onShort P L R (y.subst σ) (x.subst σ) := by
  simp [onShort]

end FuelHeads

/-- `fuel_schemas` (`native.rs:926-957`; 3 schemas), parameterized by `S`. -/
structure FuelSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (F : FuelHeads E) :
    Prop where
  ltCongr : S (tele2 P.N P.N) prop (F.ltApp P (v 0) (v 1)) (F.ltApp P (v 0) (v 1))
  ltSuccSelfType : S (tele1 P.N) (F.leApp (P.S (v 0)) (P.S (v 0)))
    (F.ltSuccApp (v 0)) (F.ltSuccApp (v 0))
  fuelLemmaType : S ((F.stepTele P).snoc (F.leApp (v 0) (v 3)))
    (F.ltApp P (ap₂ (w F.sub) (v 3) (v 0)) (v 2))
    (F.lemmaApp (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))
    (F.lemmaApp (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))

abbrev FuelSch {ζ : Sigs} {E : Env ζ} := FuelSchS (E := E) (Inst E)
abbrev FuelSchC {ζ : Sigs} {E : Env ζ} := FuelSchS (E := E) (ClosedCheck E)

theorem FuelSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {F : FuelHeads E} (h : FuelSchS S₁ P F) : FuelSchS S₂ P F where
  ltCongr := f h.ltCongr
  ltSuccSelfType := f h.ltSuccSelfType
  fuelLemmaType := f h.fuelLemmaType

/-- `fuel_entry_schemas`..`fuel_step_branch_schemas` (`native.rs:1030-1159`; 12 schemas). -/
structure RecSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (L : LogicHeads E)
    (F : FuelHeads E) (R : RecHeads E) : Prop where
  unfold        : S (tele2 P.N P.N) P.N (ap₂ (w R.entry) (v 0) (v 1))
                    (L.diteNat P (F.leApp (P.L 1) (v 1)) (ap₂ (w F.decLe) (P.L 1) (v 1))
                      (F.onPositive P R (v 0) (v 1)) (F.onZero P L R (v 0) (v 1)))
  onTrueType    : S (tele2 P.N P.N) (arrow (F.leApp (P.L 1) (v 1)) P.N)
                    (F.onPositive P R (v 0) (v 1)) (F.onPositive P R (v 0) (v 1))
  onFalseType   : S (tele2 P.N P.N) (arrow (L.not (F.leApp (P.L 1) (v 1))) P.N)
                    (F.onZero P L R (v 0) (v 1)) (F.onZero P L R (v 0) (v 1))
  onTrueBeta    : S (tele3 P.N P.N (F.leApp (P.L 1) (v 1))) P.N
                    (.app (F.onPositive P R (v 0) (v 1)) (v 2))
                    (R.goApp (v 1) (v 2) (P.S (v 0)) (v 0) (F.ltSuccApp (v 0)))
  onFalseBeta   : S (tele3 P.N P.N (L.not (F.leApp (P.L 1) (v 1)))) P.N
                    (.app (F.onZero P L R (v 0) (v 1)) (v 2)) (R.baseApp P (v 0))
  step          : S (F.stepTele P) P.N
                    (R.goApp (v 0) (v 1) (P.S (v 2)) (v 3) (v 4))
                    (L.diteNat P (F.leApp (v 0) (v 3)) (ap₂ (w F.decLe) (v 0) (v 3))
                      (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4))
                      (F.onShort P L R (v 0) (v 3)))
  stepTrueType  : S (F.stepTele P) (arrow (F.leApp (v 0) (v 3)) P.N)
                    (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4))
                    (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4))
  stepFalseType : S (tele2 P.N P.N) (arrow (L.not (F.leApp (v 0) (v 1))) P.N)
                    (F.onShort P L R (v 0) (v 1)) (F.onShort P L R (v 0) (v 1))
  stepTrueBeta  : S ((F.stepTele P).snoc (F.leApp (v 0) (v 3))) P.N
                    (.app (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5))
                    (R.stepApp P
                      (R.goApp (v 0) (v 1) (v 2) (ap₂ (w F.sub) (v 3) (v 0))
                        (F.lemmaApp (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))))
  stepFalseBeta : S (tele3 P.N P.N (L.not (F.leApp (v 0) (v 1)))) P.N
                    (.app (F.onShort P L R (v 0) (v 1)) (v 2)) (R.baseApp P (v 1))
  goCongr       : S (tele5 P.N (F.leApp (P.L 1) (v 0)) P.N P.N (F.ltApp P (v 3) (v 2))) P.N
                    (R.goApp (v 0) (v 1) (v 2) (v 3) (v 4))
                    (R.goApp (v 0) (v 1) (v 2) (v 3) (v 4))
  stepCongr     : S (tele1 P.N) P.N (R.stepApp P (v 0)) (R.stepApp P (v 0))

abbrev RecSch {ζ : Sigs} {E : Env ζ} := RecSchS (E := E) (Inst E)
abbrev RecSchC {ζ : Sigs} {E : Env ζ} := RecSchS (E := E) (ClosedCheck E)

theorem RecSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {L : LogicHeads E} {F : FuelHeads E} {R : RecHeads E}
    (h : RecSchS S₁ P L F R) : RecSchS S₂ P L F R where
  unfold := f h.unfold
  onTrueType := f h.onTrueType
  onFalseType := f h.onFalseType
  onTrueBeta := f h.onTrueBeta
  onFalseBeta := f h.onFalseBeta
  step := f h.step
  stepTrueType := f h.stepTrueType
  stepFalseType := f h.stepFalseType
  stepTrueBeta := f h.stepTrueBeta
  stepFalseBeta := f h.stepFalseBeta
  goCongr := f h.goCongr
  stepCongr := f h.stepCongr

/-- Arithmetic specification satisfied by `R.division = true` (`Nat.div`) or `false` (`Nat.mod`). -/
structure RecComputes {ζ : Sigs} {E : Env ζ} (P : Peano E) (R : RecHeads E)
    (f : Nat → Nat → Nat) : Prop where
  step : ∀ a b, 0 < b → b ≤ a →
    E[(.nil : Ctx ζ 0 0 0)] ⊢ R.stepApp P (P.lit (f (a - b) b)) ≡ P.lit (f a b) : P.nat
  base : ∀ a b, b = 0 ∨ a < b →
    E[(.nil : Ctx ζ 0 0 0)] ⊢ R.baseApp P (P.lit a) ≡ P.lit (f a b) : P.nat

theorem fuel_go_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {L : LogicHeads E}
    {F : FuelHeads E} {R : RecHeads E} {f : Nat → Nat → Nat}
    (hDec : ∀ b a, Reduces P L (F.leApp (P.lit b) (P.lit a))
      (ap₂ F.decLe (P.lit b) (P.lit a)) (decide (b ≤ a)))
    (hFuel : FuelSch P F) (hRec : RecSch P L F R)
    (hsub : NatEq P F.sub Nat.sub) (hComp : RecComputes P R f)
    {b : Nat} (hb : 0 < b) {hy : Expr ζ 0 0}
    (hhy : E[(.nil : Ctx ζ 0 0 0)] ⊢ hy : F.leApp (P.lit 1) (P.lit b)) :
    ∀ {k a : Nat}, a < k → ∀ {hfuel : Expr ζ 0 0},
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ hfuel : F.ltApp P (P.lit a) (P.lit k)) →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ R.goApp (P.lit b) hy (P.lit k) (P.lit a) hfuel ≡
        P.lit (f a b) : P.nat := by
  intro k
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha hfuel hhfuel
    have hfuel' : E[(.nil : Ctx ζ 0 0 0)] ⊢ hfuel :
        (F.ltApp P (v (k := 5) 3) (P.S (v 2))).subst (σ5 (P.lit b) hy (P.lit k) (P.lit a) hfuel) := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hhfuel
    have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ R.goApp (P.lit b) hy (P.lit (k + 1)) (P.lit a) hfuel ≡
        L.diteNat P (F.leApp (P.lit b) (P.lit a)) (ap₂ F.decLe (P.lit b) (P.lit a))
          (F.onFits P R (P.lit b) hy (P.lit k) (P.lit a) hfuel)
          (F.onShort P L R (P.lit b) (P.lit a)) : P.nat := by
      have h := inst5 hRec.step (P.litTy b) (by simpa using hhy)
        (P.litTy k) (P.litTy a) (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hhfuel)
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
    have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.onFits P R (P.lit b) hy (P.lit k) (P.lit a) hfuel :
        arrow (F.leApp (P.lit b) (P.lit a)) P.nat := by
      have h := inst5 hRec.stepTrueType (P.litTy b) (by simpa using hhy)
        (P.litTy k) (P.litTy a) (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hhfuel)
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
    have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.onShort P L R (P.lit b) (P.lit a) :
        arrow (L.not (F.leApp (P.lit b) (P.lit a))) P.nat := by
      simpa using inst2 hRec.stepFalseType (P.litTy b) (P.litTy a)
    obtain ⟨p, hp, c2⟩ := hDec b a ht he
    by_cases hba : b ≤ a
    · have hdec_true : decide (b ≤ a) = true := decide_eq_true hba
      rw [hdec_true] at hp c2
      simp only [ite_true] at hp c2
      have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          .app (F.onFits P R (P.lit b) hy (P.lit k) (P.lit a) hfuel) p ≡
          R.stepApp P (R.goApp (P.lit b) hy (P.lit k) (ap₂ F.sub (P.lit a) (P.lit b))
            (F.lemmaApp (P.lit a) (P.lit b) (P.lit k) hy p hfuel)) : P.nat := by
        have h := inst6 hRec.stepTrueBeta (P.litTy b) (by simpa using hhy)
          (P.litTy k) (P.litTy a) (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hhfuel)
          (by simpa using hp)
        simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
      have hp' : E[(.nil : Ctx ζ 0 0 0)] ⊢
          F.lemmaApp (P.lit a) (P.lit b) (P.lit k) hy p hfuel :
          F.ltApp P (ap₂ F.sub (P.lit a) (P.lit b)) (P.lit k) := by
        have h := inst6 hFuel.fuelLemmaType (P.litTy b) (by simpa using hhy)
          (P.litTy k) (P.litTy a) (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hhfuel)
          (by simpa using hp)
        simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
      have hs : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ F.sub (P.lit a) (P.lit b) ≡
          P.lit (a - b) : P.nat := hsub a b
      have hlt2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          F.ltApp P (ap₂ F.sub (P.lit a) (P.lit b)) (P.lit k) ≡
          F.ltApp P (P.lit (a - b)) (P.lit k) : prop := by
        simpa using inst2 hFuel.ltCongr hs (P.litTy k)
      have c5 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          R.goApp (P.lit b) hy (P.lit k) (ap₂ F.sub (P.lit a) (P.lit b))
            (F.lemmaApp (P.lit a) (P.lit b) (P.lit k) hy p hfuel) ≡
          R.goApp (P.lit b) hy (P.lit k) (P.lit (a - b))
            (F.lemmaApp (P.lit a) (P.lit b) (P.lit k) hy p hfuel) : P.nat := by
        simpa using inst5 hRec.goCongr (P.litTy b) (by simpa using hhy)
          (P.litTy k) hs (by simpa using hp')
      have c6 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          R.goApp (P.lit b) hy (P.lit k) (P.lit (a - b))
            (F.lemmaApp (P.lit a) (P.lit b) (P.lit k) hy p hfuel) ≡
          P.lit (f (a - b) b) : P.nat :=
        ih (by omega) (Defeq.defeqDF hlt2 hp')
      have c7 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          R.stepApp P (R.goApp (P.lit b) hy (P.lit k) (ap₂ F.sub (P.lit a) (P.lit b))
            (F.lemmaApp (P.lit a) (P.lit b) (P.lit k) hy p hfuel)) ≡
          R.stepApp P (P.lit (f (a - b) b)) : P.nat := by
        simpa using inst1 hRec.stepCongr (c5.trans c6)
      exact c1.trans (c2.trans (c3.trans (c7.trans (hComp.step a b hb hba))))
    · have hdec_false : decide (b ≤ a) = false := decide_eq_false hba
      rw [hdec_false] at hp c2
      simp only [Bool.false_eq_true, ↓reduceIte] at hp c2
      have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (F.onShort P L R (P.lit b) (P.lit a)) p ≡
          R.baseApp P (P.lit a) : P.nat := by
        simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hRec.stepFalseBeta (P.litTy b) (P.litTy a) (by simpa using hp)
      exact c1.trans (c2.trans (c3.trans (hComp.base a b (.inr (Nat.lt_of_not_le hba)))))

theorem fuel_entry_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {L : LogicHeads E}
    {F : FuelHeads E} {R : RecHeads E} {f : Nat → Nat → Nat}
    (hDec : ∀ b a, Reduces P L (F.leApp (P.lit b) (P.lit a))
      (ap₂ F.decLe (P.lit b) (P.lit a)) (decide (b ≤ a)))
    (hFuel : FuelSch P F) (hRec : RecSch P L F R)
    (hsub : NatEq P F.sub Nat.sub) (hComp : RecComputes P R f) :
    NatEq P R.entry f := by
  intro a b
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ R.entry (P.lit a) (P.lit b) ≡
      L.diteNat P (F.leApp (P.lit 1) (P.lit b)) (ap₂ F.decLe (P.lit 1) (P.lit b))
        (F.onPositive P R (P.lit a) (P.lit b)) (F.onZero P L R (P.lit a) (P.lit b)) : P.nat := by
    simpa using inst2 hRec.unfold (P.litTy a) (P.litTy b)
  have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.onPositive P R (P.lit a) (P.lit b) :
      arrow (F.leApp (P.lit 1) (P.lit b)) P.nat := by
    simpa using inst2 hRec.onTrueType (P.litTy a) (P.litTy b)
  have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.onZero P L R (P.lit a) (P.lit b) :
      arrow (L.not (F.leApp (P.lit 1) (P.lit b))) P.nat := by
    simpa using inst2 hRec.onFalseType (P.litTy a) (P.litTy b)
  obtain ⟨p, hp, c2⟩ := hDec 1 b ht he
  by_cases hb : 1 ≤ b
  · have hdec_true : decide (1 ≤ b) = true := decide_eq_true hb
    rw [hdec_true] at hp c2
    simp only [ite_true] at hp c2
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (F.onPositive P R (P.lit a) (P.lit b)) p ≡
        R.goApp (P.lit b) p (P.lit (a + 1)) (P.lit a) (F.ltSuccApp (P.lit a)) : P.nat := by
      have h := inst3 hRec.onTrueBeta (P.litTy a) (P.litTy b) (by simpa using hp)
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
    have hlt : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltSuccApp (P.lit a) :
        F.ltApp P (P.lit a) (P.lit (a + 1)) := by
      have h := inst1 hFuel.ltSuccSelfType (P.litTy a)
      simpa [FuelHeads.ltApp, Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
    have c4 := fuel_go_eval hDec hFuel hRec hsub hComp hb hp (Nat.lt_succ_self a) hlt
    exact c1.trans (c2.trans (c3.trans c4))
  · have hdec_false : decide (1 ≤ b) = false := decide_eq_false hb
    rw [hdec_false] at hp c2
    simp only [Bool.false_eq_true, ↓reduceIte] at hp c2
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (F.onZero P L R (P.lit a) (P.lit b)) p ≡
        R.baseApp P (P.lit a) : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hRec.onFalseBeta (P.litTy a) (P.litTy b) (by simpa using hp)
    exact c1.trans (c2.trans (c3.trans (hComp.base a b (.inl (by omega)))))

/-! ### `div`, `modCore`, and `mod` -/

theorem div_computes {ζ : Sigs} {E : Env ζ} (P : Peano E) (go div : Expr ζ 0 0) :
    RecComputes P ⟨go, div, true⟩ Nat.div where
  step a b hb hba := by
    have h : Nat.div a b = Nat.div (a - b) b + 1 := Nat.div_eq_sub_div hb hba
    rw [h]
    simpa [RecHeads.stepApp, Peano.lit, numeral] using P.litTy (Nat.div (a - b) b + 1)
  base a b h := by
    have h0 : Nat.div a b = 0 := Nat.div_eq_zero_iff.mpr h
    rw [h0]
    simpa [RecHeads.baseApp, Peano.lit, numeral] using P.litTy 0

theorem div_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {go div ble : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hDite : DiteSch P Bl L)
    (hDec : DecSch P L (fun a b => F.leApp a b) F.decLe ble)
    (hRec : RecSch P L F ⟨go, div, true⟩)
    (hsub : NatEq P F.sub Nat.sub)
    (hble : BoolEq P Bl ble (fun a b => decide (a ≤ b))) :
    NatEq P div Nat.div :=
  fuel_entry_eval (decLe_reduces hDite hDec hble) hFuel hRec hsub (div_computes P go div)

theorem mod_computes {ζ : Sigs} {E : Env ζ} (P : Peano E) (go core : Expr ζ 0 0) :
    RecComputes P ⟨go, core, false⟩ Nat.mod where
  step a b _ hba := by
    have h : Nat.mod a b = Nat.mod (a - b) b := Nat.mod_eq_sub_mod hba
    rw [h]
    simpa [RecHeads.stepApp] using P.litTy (Nat.mod (a - b) b)
  base a b h := by
    have h0 : Nat.mod a b = a := by
      rcases h with rfl | hlt
      · exact Nat.mod_zero a
      · exact Nat.mod_eq_of_lt hlt
    rw [h0]
    simpa [RecHeads.baseApp] using P.litTy a

theorem modCore_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {go core ble : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hDite : DiteSch P Bl L)
    (hDec : DecSch P L (fun a b => F.leApp a b) F.decLe ble)
    (hRec : RecSch P L F ⟨go, core, false⟩)
    (hsub : NatEq P F.sub Nat.sub)
    (hble : BoolEq P Bl ble (fun a b => decide (a ≤ b))) :
    NatEq P core Nat.mod :=
  fuel_entry_eval (decLe_reduces hDite hDec hble) hFuel hRec hsub (mod_computes P go core)

namespace ModHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E)
  (core : Expr ζ 0 0)

def modFits {n : Nat} (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  konst (F.leApp y x) (ap₂ (w core) x y)
def modShort {n : Nat} (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  konst (L.not (F.leApp y x)) x
def modBranch {n : Nat} (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  L.diteNat P (F.leApp y x) (ap₂ (w F.decLe) y x) (modFits F core x y) (modShort L F x y)

@[simp] theorem modFits_subst {k m : Nat} (x y : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (modFits F core x y).subst σ = modFits F core (x.subst σ) (y.subst σ) := by
  simp [modFits]

@[simp] theorem modShort_subst {k m : Nat} (x y : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (modShort L F x y).subst σ = modShort L F (x.subst σ) (y.subst σ) := by
  simp [modShort]

@[simp] theorem modBranch_subst {k m : Nat} (x y : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (modBranch P L F core x y).subst σ = modBranch P L F core (x.subst σ) (y.subst σ) := by
  simp [modBranch]

end ModHeads

/-- `native.rs:1196-1265` (8 schemas), parameterized by `S`. -/
structure ModSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (L : LogicHeads E)
    (F : FuelHeads E) (mod core : Expr ζ 0 0) : Prop where
  modCongr    : S (tele2 P.N P.N) P.N (ap₂ (w mod) (v 0) (v 1)) (ap₂ (w mod) (v 0) (v 1))
  zeroUnfold  : S (tele1 P.N) P.N (ap₂ (w mod) P.Z (v 0)) P.Z
  succUnfold  : S (tele2 P.N P.N) P.N (ap₂ (w mod) (P.S (v 0)) (v 1))
                  (ModHeads.modBranch P L F core (P.S (v 0)) (v 1))
  diteCongr   : S (tele2 P.N P.N) P.N
                  (ModHeads.modBranch P L F core (v 0) (v 1))
                  (ModHeads.modBranch P L F core (v 0) (v 1))
  onTrueType  : S (tele2 P.N P.N) (arrow (F.leApp (v 1) (v 0)) P.N)
                  (ModHeads.modFits F core (v 0) (v 1)) (ModHeads.modFits F core (v 0) (v 1))
  onFalseType : S (tele2 P.N P.N) (arrow (L.not (F.leApp (v 1) (v 0))) P.N)
                  (ModHeads.modShort L F (v 0) (v 1)) (ModHeads.modShort L F (v 0) (v 1))
  onTrueBeta  : S (tele3 P.N P.N (F.leApp (v 1) (v 0))) P.N
                  (.app (ModHeads.modFits F core (v 0) (v 1)) (v 2)) (ap₂ (w core) (v 0) (v 1))
  onFalseBeta : S (tele3 P.N P.N (L.not (F.leApp (v 1) (v 0)))) P.N
                  (.app (ModHeads.modShort L F (v 0) (v 1)) (v 2)) (v 0)

abbrev ModSch {ζ : Sigs} {E : Env ζ} := ModSchS (E := E) (Inst E)
abbrev ModSchC {ζ : Sigs} {E : Env ζ} := ModSchS (E := E) (ClosedCheck E)

theorem ModSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {L : LogicHeads E} {F : FuelHeads E} {mod core : Expr ζ 0 0}
    (h : ModSchS S₁ P L F mod core) : ModSchS S₂ P L F mod core where
  modCongr := f h.modCongr
  zeroUnfold := f h.zeroUnfold
  succUnfold := f h.succUnfold
  diteCongr := f h.diteCongr
  onTrueType := f h.onTrueType
  onFalseType := f h.onFalseType
  onTrueBeta := f h.onTrueBeta
  onFalseBeta := f h.onFalseBeta

theorem mod_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {go core mod ble : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hDite : DiteSch P Bl L)
    (hDec : DecSch P L (fun a b => F.leApp a b) F.decLe ble)
    (hRec : RecSch P L F ⟨go, core, false⟩)
    (hMod : ModSch P L F mod core)
    (hsub : NatEq P F.sub Nat.sub)
    (hble : BoolEq P Bl ble (fun a b => decide (a ≤ b))) :
    NatEq P mod Nat.mod := by
  have hCore := modCore_eval hFuel hDite hDec hRec hsub hble
  have hDecLe := decLe_reduces hDite hDec hble
  intro a b
  cases a with
  | zero =>
    have h0 : Nat.mod 0 b = 0 := Nat.zero_mod b
    rw [h0]
    simpa [Peano.lit, numeral] using inst1 hMod.zeroUnfold (P.litTy b)
  | succ a =>
    have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ mod (P.lit (a + 1)) (P.lit b) ≡
        ModHeads.modBranch P L F core (P.lit (a + 1)) (P.lit b) : P.nat := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst2 hMod.succUnfold (P.litTy a) (P.litTy b)
    have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ ModHeads.modFits F core (P.lit (a + 1)) (P.lit b) :
        arrow (F.leApp (P.lit b) (P.lit (a + 1))) P.nat := by
      simpa using inst2 hMod.onTrueType (P.litTy (a + 1)) (P.litTy b)
    have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ ModHeads.modShort L F (P.lit (a + 1)) (P.lit b) :
        arrow (L.not (F.leApp (P.lit b) (P.lit (a + 1)))) P.nat := by
      simpa using inst2 hMod.onFalseType (P.litTy (a + 1)) (P.litTy b)
    obtain ⟨p, hp, c2⟩ := hDecLe b (a + 1) ht he
    by_cases hba : b ≤ a + 1
    · have hdec_true : decide (b ≤ a + 1) = true := decide_eq_true hba
      rw [hdec_true] at hp c2
      simp only [ite_true] at hp c2
      have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          .app (ModHeads.modFits F core (P.lit (a + 1)) (P.lit b)) p ≡
          ap₂ core (P.lit (a + 1)) (P.lit b) : P.nat := by
        simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hMod.onTrueBeta (P.litTy (a + 1)) (P.litTy b)
          (by simpa using hp)
      exact c1.trans (c2.trans (c3.trans (hCore (a + 1) b)))
    · have hdec_false : decide (b ≤ a + 1) = false := decide_eq_false hba
      rw [hdec_false] at hp c2
      simp only [Bool.false_eq_true, ↓reduceIte] at hp c2
      have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
          .app (ModHeads.modShort L F (P.lit (a + 1)) (P.lit b)) p ≡
          P.lit (a + 1) : P.nat := by
        simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hMod.onFalseBeta (P.litTy (a + 1)) (P.litTy b)
          (by simpa using hp)
      have hmod_lt : Nat.mod (a + 1) b = a + 1 := Nat.mod_eq_of_lt (Nat.lt_of_not_le hba)
      rw [hmod_lt]
      exact c1.trans (c2.trans c3)

end Model.Native
