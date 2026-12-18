module

public import Model.Native.ClosedRule

/-!
# Decidability schemas and `dite` reduction

`LogicHeads`, `DiteSch`/`DiteSchC`, `DecSch`/`DecSchC`,
`DecBoolSch`/`DecBoolSchC`, `Reduces`, `dite_reduces`, `decLe_reduces`,
`decEqNat_reduces`, `decEqBool_reduces`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-- Six closed heads for Lean 4.35 structure `Decidable` (`native.rs:723-732`).
`dite` is already instantiated at universe level `1`. -/
structure LogicHeads {ζ : Sigs} (E : Env ζ) where
  dite : Expr ζ 0 0
  decidable : Expr ζ 0 0
  intro : Expr ζ 0 0
  false_ : Expr ζ 0 0
  reflects : Expr ζ 0 0
  reflectsDecide : Expr ζ 0 0

namespace LogicHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E)

def not {n : Nat} (p : Expr ζ 0 n) : Expr ζ 0 n := arrow p (w L.false_)
def dec {n : Nat} (p : Expr ζ 0 n) : Expr ζ 0 n := .app (w L.decidable) p
def diteNat {n : Nat} (p d t e : Expr ζ 0 n) : Expr ζ 0 n := ap (w L.dite) ([w P.nat, p, d, t, e])
def cditeNat {n : Nat} (p d x y : Expr ζ 0 n) : Expr ζ 0 n :=
  diteNat P L p d (konst p x) (konst (L.not p) y)
def introApp {n : Nat} (p b r : Expr ζ 0 n) : Expr ζ 0 n := ap (w L.intro) ([p, b, r])
def reflApp {n : Nat} (b p : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w L.reflects) b p
def reflDecApp {n : Nat} (p d : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w L.reflectsDecide) p d

@[simp] theorem not_subst {k m : Nat} (p : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.not p).subst σ = L.not (p.subst σ) := by
  simp [not]

@[simp] theorem dec_subst {k m : Nat} (p : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.dec p).subst σ = L.dec (p.subst σ) := by
  simp [dec, Expr.subst_app]

@[simp] theorem diteNat_subst {k m : Nat} (p d t e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.diteNat P p d t e).subst σ = L.diteNat P (p.subst σ) (d.subst σ) (t.subst σ) (e.subst σ) := by
  simp [diteNat]

@[simp] theorem cditeNat_subst {k m : Nat} (p d x y : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.cditeNat P p d x y).subst σ =
      L.cditeNat P (p.subst σ) (d.subst σ) (x.subst σ) (y.subst σ) := by
  simp [cditeNat]

@[simp] theorem introApp_subst {k m : Nat} (p b r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.introApp p b r).subst σ = L.introApp (p.subst σ) (b.subst σ) (r.subst σ) := by
  simp [introApp]

@[simp] theorem reflApp_subst {k m : Nat} (b p : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.reflApp b p).subst σ = L.reflApp (b.subst σ) (p.subst σ) := by
  simp [reflApp]

@[simp] theorem reflDecApp_subst {k m : Nat} (p d : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (L.reflDecApp p d).subst σ = L.reflDecApp (p.subst σ) (d.subst σ) := by
  simp [reflDecApp]

end LogicHeads

/-- `dite_schemas` (`native.rs:766-825`; 7 schemas = 3 + 2×2), parameterized by `S`. -/
structure DiteSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ)
    (P : Peano E) (Bl : Bools E) (L : LogicHeads E) : Prop where
  congr : S (tele4 prop (L.dec (v 0)) (arrow (v 0) P.N) (arrow (L.not (v 0)) P.N))
    P.N (L.diteNat P (v 0) (v 1) (v 2) (v 3)) (L.diteNat P (v 0) (v 1) (v 2) (v 3))
  intro : S (tele5 prop Bl.B (L.reflApp (v 1) (v 0)) (arrow (v 0) P.N) (arrow (L.not (v 0)) P.N))
    P.N (L.diteNat P (v 0) (L.introApp (v 0) (v 1) (v 2)) (v 3) (v 4))
      (L.diteNat P (v 0) (L.introApp (v 0) (v 1) (v 2)) (v 3) (v 4))
  reflectsCongr : S (tele2 prop Bl.B) prop (L.reflApp (v 1) (v 0)) (L.reflApp (v 1) (v 0))
  lit : ∀ val : Bool,
    S (tele4 prop (L.reflApp (Bl.BL val) (v 0)) (arrow (v 0) P.N) (arrow (L.not (v 0)) P.N))
      P.N (L.diteNat P (v 0) (L.introApp (v 0) (Bl.BL val) (v 1)) (v 2) (v 3))
        (.app (if val then v 2 else v 3) (v 1))
  reflectsLit : ∀ val : Bool,
    S (tele1 prop) prop (L.reflApp (Bl.BL val) (v 0)) (if val then v 0 else L.not (v 0))

abbrev DiteSch {ζ : Sigs} {E : Env ζ} := DiteSchS (E := E) (Inst E)
abbrev DiteSchC {ζ : Sigs} {E : Env ζ} := DiteSchS (E := E) (ClosedCheck E)

theorem DiteSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    (h : DiteSchS S₁ P Bl L) : DiteSchS S₂ P Bl L where
  congr := f h.congr
  intro := f h.intro
  reflectsCongr := f h.reflectsCongr
  lit val := f (h.lit val)
  reflectsLit val := f (h.reflectsLit val)

/-- `decides` (`native.rs:829-853`; 3 schemas), parameterized by `S`. -/
structure DecSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (L : LogicHeads E)
    (rel : ∀ {n}, Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n)
    (decInst boolOp : Expr ζ 0 0) : Prop where
  propType : S (tele2 P.N P.N) prop (rel (v 0) (v 1)) (rel (v 0) (v 1))
  unfold : S (tele2 P.N P.N) (L.dec (rel (v 0) (v 1)))
    (ap₂ (w decInst) (v 0) (v 1))
    (L.introApp (rel (v 0) (v 1)) (ap₂ (w boolOp) (v 0) (v 1))
      (L.reflDecApp (rel (v 0) (v 1)) (ap₂ (w decInst) (v 0) (v 1))))
  reflects : S (tele2 P.N P.N) (L.reflApp (ap₂ (w boolOp) (v 0) (v 1)) (rel (v 0) (v 1)))
    (L.reflDecApp (rel (v 0) (v 1)) (ap₂ (w decInst) (v 0) (v 1)))
    (L.reflDecApp (rel (v 0) (v 1)) (ap₂ (w decInst) (v 0) (v 1)))

abbrev DecSch {ζ : Sigs} {E : Env ζ} := DecSchS (E := E) (Inst E)
abbrev DecSchC {ζ : Sigs} {E : Env ζ} := DecSchS (E := E) (ClosedCheck E)

theorem DecSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {L : LogicHeads E} {rel} {decInst boolOp : Expr ζ 0 0}
    (h : DecSchS S₁ P L rel decInst boolOp) : DecSchS S₂ P L rel decInst boolOp where
  propType := f h.propType
  unfold := f h.unfold
  reflects := f h.reflects

/-- `decides_bool` (`native.rs:869-895`; 14 schemas = 4×3 + 2), parameterized by `S`. -/
structure DecBoolSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (Bl : Bools E) (L : LogicHeads E)
    (eqHead decEqBool : Expr ζ 0 0) : Prop where
  propType : ∀ u v : Bool,
    S tele0 prop (ap eqHead ([Bl.bool, Bl.lit u, Bl.lit v]))
      (ap eqHead ([Bl.bool, Bl.lit u, Bl.lit v]))
  unfold : ∀ u v : Bool,
    let p := ap eqHead ([Bl.bool, Bl.lit u, Bl.lit v])
    let d := ap₂ decEqBool (Bl.lit u) (Bl.lit v)
    S tele0 (L.dec p) d (L.introApp p (Bl.lit (u == v)) (L.reflDecApp p d))
  reflects : ∀ u v : Bool,
    let p := ap eqHead ([Bl.bool, Bl.lit u, Bl.lit v])
    let d := ap₂ decEqBool (Bl.lit u) (Bl.lit v)
    S tele0 (L.reflApp (Bl.lit (u == v)) p) (L.reflDecApp p d) (L.reflDecApp p d)
  boolLitType : ∀ v : Bool, S tele0 Bl.bool (Bl.lit v) (Bl.lit v)

abbrev DecBoolSch {ζ : Sigs} {E : Env ζ} := DecBoolSchS (E := E) (Inst E)
abbrev DecBoolSchC {ζ : Sigs} {E : Env ζ} := DecBoolSchS (E := E) (ClosedCheck E)

theorem DecBoolSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {Bl : Bools E} {L : LogicHeads E} {eqHead decEqBool : Expr ζ 0 0}
    (h : DecBoolSchS S₁ Bl L eqHead decEqBool) : DecBoolSchS S₂ Bl L eqHead decEqBool where
  propType u v := f (h.propType u v)
  unfold u v := f (h.unfold u v)
  reflects u v := f (h.reflects u v)
  boolLitType v := f (h.boolLitType v)

/-- Representation-independent `dite` reduction predicate (`FA/Decide/Basic.lean:119`). -/
def Reduces {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E)
    (propE d : Expr ζ 0 0) (val : Bool) : Prop :=
  ∀ {t e : Expr ζ 0 0},
    (E[(.nil : Ctx ζ 0 0 0)] ⊢ t : arrow propE P.nat) →
    (E[(.nil : Ctx ζ 0 0 0)] ⊢ e : arrow (L.not propE) P.nat) →
    ∃ h : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ h : if val then propE else L.not propE) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ L.diteNat P propE d t e ≡ .app (if val then t else e) h : P.nat)

theorem dite_reduces {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    (hdite : DiteSch P Bl L) {p d β t e : Expr ζ 0 0} {val : Bool}
    (hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ p : prop)
    (ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ t : arrow p P.nat)
    (he : E[(.nil : Ctx ζ 0 0 0)] ⊢ e : arrow (L.not p) P.nat)
    (hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ d ≡ L.introApp p β (L.reflDecApp p d) : L.dec p)
    (hr : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.reflDecApp p d : L.reflApp β p)
    (hβ : E[(.nil : Ctx ζ 0 0 0)] ⊢ β ≡ Bl.lit val : Bl.bool) :
    ∃ h : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ h : if val then p else L.not p) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ L.diteNat P p d t e ≡ .app (if val then t else e) h : P.nat) := by
  let r := L.reflDecApp p d
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.diteNat P p d t e ≡
      L.diteNat P p (L.introApp p β r) t e : P.nat := by
    simpa [r] using inst4 hdite.congr hp hd (by simpa using ht) (by simpa using he)
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.diteNat P p (L.introApp p β r) t e ≡
      L.diteNat P p (L.introApp p (Bl.lit val) r) t e : P.nat := by
    simpa [r] using inst5 hdite.intro hp hβ (by simpa [r] using hr)
      (by simpa using ht) (by simpa using he)
  have hty : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.reflApp β p ≡ L.reflApp (Bl.lit val) p : prop := by
    simpa using inst2 hdite.reflectsCongr hp hβ
  have hr' : E[(.nil : Ctx ζ 0 0 0)] ⊢ r : L.reflApp (Bl.lit val) p :=
    Defeq.defeqDF hty hr
  have hty' : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.reflApp (Bl.lit val) p ≡
      (if val then p else L.not p) : prop := by
    have h := inst1 (hdite.reflectsLit val) hp
    cases val <;> simpa using h
  have hr'' : E[(.nil : Ctx ζ 0 0 0)] ⊢ r : if val then p else L.not p :=
    Defeq.defeqDF hty' hr'
  have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.diteNat P p (L.introApp p (Bl.lit val) r) t e ≡
      .app (if val then t else e) r : P.nat := by
    have h := inst4 (hdite.lit val) hp (by simpa [r] using hr')
      (by simpa using ht) (by simpa using he)
    cases val <;> simpa [r] using h
  exact ⟨r, hr'', c1.trans (c2.trans c3)⟩

theorem decLe_reduces {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {le decLe ble : Expr ζ 0 0}
    (hdite : DiteSch P Bl L)
    (hdec : DecSch P L (fun a b => ap₂ (w le) a b) decLe ble)
    (hble : BoolEq P Bl ble (fun a b => decide (a ≤ b))) :
    ∀ b a : Nat, Reduces P L (ap₂ le (P.lit b) (P.lit a))
      (ap₂ decLe (P.lit b) (P.lit a)) (decide (b ≤ a)) := by
  intro b a t e ht he
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ le (P.lit b) (P.lit a) : prop := by
    simpa using inst2 hdec.propType (P.litTy b) (P.litTy a)
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ decLe (P.lit b) (P.lit a) ≡
      L.introApp (ap₂ le (P.lit b) (P.lit a)) (ap₂ ble (P.lit b) (P.lit a))
        (L.reflDecApp (ap₂ le (P.lit b) (P.lit a)) (ap₂ decLe (P.lit b) (P.lit a))) :
      L.dec (ap₂ le (P.lit b) (P.lit a)) := by
    simpa using inst2 hdec.unfold (P.litTy b) (P.litTy a)
  have hr : E[(.nil : Ctx ζ 0 0 0)] ⊢
      L.reflDecApp (ap₂ le (P.lit b) (P.lit a)) (ap₂ decLe (P.lit b) (P.lit a)) :
      L.reflApp (ap₂ ble (P.lit b) (P.lit a)) (ap₂ le (P.lit b) (P.lit a)) := by
    simpa using inst2 hdec.reflects (P.litTy b) (P.litTy a)
  exact dite_reduces hdite hp ht he hd hr (hble b a)

theorem decEqNat_reduces {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {eq decEqNat beq : Expr ζ 0 0}
    (hdite : DiteSch P Bl L)
    (hdec : DecSch P L (fun a b => ap (w eq) ([P.N, a, b])) decEqNat beq)
    (hbeq : BoolEq P Bl beq (· == ·)) :
    ∀ a b : Nat, Reduces P L (ap eq ([P.nat, P.lit a, P.lit b]))
      (ap₂ decEqNat (P.lit a) (P.lit b)) (a == b) := by
  intro a b t e ht he
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap eq ([P.nat, P.lit a, P.lit b]) : prop := by
    simpa using inst2 hdec.propType (P.litTy a) (P.litTy b)
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ decEqNat (P.lit a) (P.lit b) ≡
      L.introApp (ap eq ([P.nat, P.lit a, P.lit b])) (ap₂ beq (P.lit a) (P.lit b))
        (L.reflDecApp (ap eq ([P.nat, P.lit a, P.lit b])) (ap₂ decEqNat (P.lit a) (P.lit b))) :
      L.dec (ap eq ([P.nat, P.lit a, P.lit b])) := by
    simpa using inst2 hdec.unfold (P.litTy a) (P.litTy b)
  have hr : E[(.nil : Ctx ζ 0 0 0)] ⊢
      L.reflDecApp (ap eq ([P.nat, P.lit a, P.lit b])) (ap₂ decEqNat (P.lit a) (P.lit b)) :
      L.reflApp (ap₂ beq (P.lit a) (P.lit b)) (ap eq ([P.nat, P.lit a, P.lit b])) := by
    simpa using inst2 hdec.reflects (P.litTy a) (P.litTy b)
  exact dite_reduces hdite hp ht he hd hr (hbeq a b)

theorem decEqBool_reduces {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {eqHead decEqBool : Expr ζ 0 0}
    (hdite : DiteSch P Bl L)
    (hdec : DecBoolSch Bl L eqHead decEqBool) :
    ∀ u v : Bool, Reduces P L (ap eqHead ([Bl.bool, Bl.lit u, Bl.lit v]))
      (ap₂ decEqBool (Bl.lit u) (Bl.lit v)) (u == v) := by
  intro u v t e ht he
  exact dite_reduces hdite
    (inst0 (hdec.propType u v)) ht he
    (inst0 (hdec.unfold u v))
    (inst0 (hdec.reflects u v))
    (inst0 (hdec.boolLitType (u == v)))

end Model.Native
