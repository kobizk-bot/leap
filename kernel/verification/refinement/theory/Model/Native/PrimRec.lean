module

public import Model.Native.ClosedRule

/-!
# Primitive-recursive native `Nat` operations

`AddSch`, `SubSch`, `BeqSch`, `BleSch`, `PowerSch`, `ShlSch`, `ShrSch`
(and their `ClosedCheck` counterparts) and evaluation lemmas `add_eval`, `pred_eval`, `sub_eval`,
`beq_eval`, `ble_eval`, `power_eval`, `mul_eval`, `pow_eval`, `shl_eval`, `shr_eval`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-! ### Schema structures (parameterized by `SchemaPred`) -/

/-- `native.rs:581-595` (4 schemas). -/
structure AddSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (add : Expr ζ 0 0) :
    Prop where
  base      : S (tele1 P.N) P.N (ap₂ (w add) (v 0) P.Z) (v 0)
  step      : S (tele2 P.N P.N) P.N (ap₂ (w add) (v 0) (P.S (v 1)))
                (P.S (ap₂ (w add) (v 0) (v 1)))
  opCongr   : S (tele2 P.N P.N) P.N (ap₂ (w add) (v 0) (v 1)) (ap₂ (w add) (v 0) (v 1))
  succCongr : S (tele1 P.N) P.N (P.S (v 0)) (P.S (v 0))

abbrev AddSch {ζ : Sigs} {E : Env ζ} := AddSchS (E := E) (Inst E)
abbrev AddSchC {ζ : Sigs} {E : Env ζ} := AddSchS (E := E) (ClosedCheck E)

theorem AddSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {add : Expr ζ 0 0} (h : AddSchS S₁ P add) : AddSchS S₂ P add where
  base := f h.base
  step := f h.step
  opCongr := f h.opCongr
  succCongr := f h.succCongr

/-- `native.rs:598-621` (6 schemas). -/
structure SubSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (sub pred : Expr ζ 0 0) :
    Prop where
  predBase  : S tele0 P.nat (.app pred P.zero) P.zero
  predStep  : S (tele1 P.N) P.N (.app (w pred) (P.S (v 0))) (v 0)
  predCongr : S (tele1 P.N) P.N (.app (w pred) (v 0)) (.app (w pred) (v 0))
  base      : S (tele1 P.N) P.N (ap₂ (w sub) (v 0) P.Z) (v 0)
  step      : S (tele2 P.N P.N) P.N (ap₂ (w sub) (v 0) (P.S (v 1)))
                (.app (w pred) (ap₂ (w sub) (v 0) (v 1)))
  opCongr   : S (tele2 P.N P.N) P.N (ap₂ (w sub) (v 0) (v 1)) (ap₂ (w sub) (v 0) (v 1))

abbrev SubSch {ζ : Sigs} {E : Env ζ} := SubSchS (E := E) (Inst E)
abbrev SubSchC {ζ : Sigs} {E : Env ζ} := SubSchS (E := E) (ClosedCheck E)

theorem SubSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {sub pred : Expr ζ 0 0} (h : SubSchS S₁ P sub pred) : SubSchS S₂ P sub pred where
  predBase := f h.predBase
  predStep := f h.predStep
  predCongr := f h.predCongr
  base := f h.base
  step := f h.step
  opCongr := f h.opCongr

/-- `native.rs:671-689` (5 schemas). -/
structure BeqSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (Bl : Bools E)
    (beq : Expr ζ 0 0) : Prop where
  zeroZero : S tele0 Bl.bool (ap₂ beq P.zero P.zero) Bl.tt
  zeroSucc : S (tele1 P.N) Bl.B (ap₂ (w beq) P.Z (P.S (v 0))) (Bl.BL false)
  succZero : S (tele1 P.N) Bl.B (ap₂ (w beq) (P.S (v 0)) P.Z) (Bl.BL false)
  succSucc : S (tele2 P.N P.N) Bl.B (ap₂ (w beq) (P.S (v 0)) (P.S (v 1)))
               (ap₂ (w beq) (v 0) (v 1))
  opCongr  : S (tele2 P.N P.N) Bl.B (ap₂ (w beq) (v 0) (v 1)) (ap₂ (w beq) (v 0) (v 1))

abbrev BeqSch {ζ : Sigs} {E : Env ζ} := BeqSchS (E := E) (Inst E)
abbrev BeqSchC {ζ : Sigs} {E : Env ζ} := BeqSchS (E := E) (ClosedCheck E)

theorem BeqSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {Bl : Bools E} {beq : Expr ζ 0 0}
    (h : BeqSchS S₁ P Bl beq) : BeqSchS S₂ P Bl beq where
  zeroZero := f h.zeroZero
  zeroSucc := f h.zeroSucc
  succZero := f h.succZero
  succSucc := f h.succSucc
  opCongr := f h.opCongr

/-- `native.rs:692-707` (4 schemas). -/
structure BleSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (Bl : Bools E)
    (ble : Expr ζ 0 0) : Prop where
  zero     : S (tele1 P.N) Bl.B (ap₂ (w ble) P.Z (v 0)) (Bl.BL true)
  succZero : S (tele1 P.N) Bl.B (ap₂ (w ble) (P.S (v 0)) P.Z) (Bl.BL false)
  succSucc : S (tele2 P.N P.N) Bl.B (ap₂ (w ble) (P.S (v 0)) (P.S (v 1)))
               (ap₂ (w ble) (v 0) (v 1))
  opCongr  : S (tele2 P.N P.N) Bl.B (ap₂ (w ble) (v 0) (v 1)) (ap₂ (w ble) (v 0) (v 1))

abbrev BleSch {ζ : Sigs} {E : Env ζ} := BleSchS (E := E) (Inst E)
abbrev BleSchC {ζ : Sigs} {E : Env ζ} := BleSchS (E := E) (ClosedCheck E)

theorem BleSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {Bl : Bools E} {ble : Expr ζ 0 0}
    (h : BleSchS S₁ P Bl ble) : BleSchS S₂ P Bl ble where
  zero := f h.zero
  succZero := f h.succZero
  succSucc := f h.succSucc
  opCongr := f h.opCongr

/-- `native.rs:625-637` (4 schemas). `unit = 0` for `Mul` over `Add`, `unit = 1` for `Pow` over `Mul`. -/
structure PowerSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E)
    (op stepOp : Expr ζ 0 0) (unit : Nat) : Prop where
  base      : S (tele1 P.N) P.N (ap₂ (w op) (v 0) P.Z) (P.L unit)
  step      : S (tele2 P.N P.N) P.N (ap₂ (w op) (v 0) (P.S (v 1)))
                (ap₂ (w stepOp) (ap₂ (w op) (v 0) (v 1)) (v 0))
  opCongr   : S (tele2 P.N P.N) P.N (ap₂ (w op) (v 0) (v 1)) (ap₂ (w op) (v 0) (v 1))
  stepCongr : S (tele2 P.N P.N) P.N (ap₂ (w stepOp) (v 0) (v 1)) (ap₂ (w stepOp) (v 0) (v 1))

abbrev PowerSch {ζ : Sigs} {E : Env ζ} := PowerSchS (E := E) (Inst E)
abbrev PowerSchC {ζ : Sigs} {E : Env ζ} := PowerSchS (E := E) (ClosedCheck E)

theorem PowerSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {op stepOp : Expr ζ 0 0} {unit : Nat}
    (h : PowerSchS S₁ P op stepOp unit) : PowerSchS S₂ P op stepOp unit where
  base := f h.base
  step := f h.step
  opCongr := f h.opCongr
  stepCongr := f h.stepCongr

/-- `native.rs:640-652` (3 schemas). -/
structure ShlSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E)
    (shl mul : Expr ζ 0 0) : Prop where
  base    : S (tele1 P.N) P.N (ap₂ (w shl) (v 0) P.Z) (v 0)
  step    : S (tele2 P.N P.N) P.N (ap₂ (w shl) (v 0) (P.S (v 1)))
              (ap₂ (w shl) (ap₂ (w mul) (P.L 2) (v 0)) (v 1))
  opCongr : S (tele2 P.N P.N) P.N (ap₂ (w shl) (v 0) (v 1)) (ap₂ (w shl) (v 0) (v 1))

abbrev ShlSch {ζ : Sigs} {E : Env ζ} := ShlSchS (E := E) (Inst E)
abbrev ShlSchC {ζ : Sigs} {E : Env ζ} := ShlSchS (E := E) (ClosedCheck E)

theorem ShlSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {shl mul : Expr ζ 0 0}
    (h : ShlSchS S₁ P shl mul) : ShlSchS S₂ P shl mul where
  base := f h.base
  step := f h.step
  opCongr := f h.opCongr

/-- `native.rs:655-668` (4 schemas). -/
structure ShrSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E)
    (shr div : Expr ζ 0 0) : Prop where
  base     : S (tele1 P.N) P.N (ap₂ (w shr) (v 0) P.Z) (v 0)
  step     : S (tele2 P.N P.N) P.N (ap₂ (w shr) (v 0) (P.S (v 1)))
               (ap₂ (w div) (ap₂ (w shr) (v 0) (v 1)) (P.L 2))
  opCongr  : S (tele2 P.N P.N) P.N (ap₂ (w shr) (v 0) (v 1)) (ap₂ (w shr) (v 0) (v 1))
  divCongr : S (tele2 P.N P.N) P.N (ap₂ (w div) (v 0) (v 1)) (ap₂ (w div) (v 0) (v 1))

abbrev ShrSch {ζ : Sigs} {E : Env ζ} := ShrSchS (E := E) (Inst E)
abbrev ShrSchC {ζ : Sigs} {E : Env ζ} := ShrSchS (E := E) (ClosedCheck E)

theorem ShrSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {shr div : Expr ζ 0 0}
    (h : ShrSchS S₁ P shr div) : ShrSchS S₂ P shr div where
  base := f h.base
  step := f h.step
  opCongr := f h.opCongr
  divCongr := f h.divCongr

/-! ### Evaluation lemmas -/

theorem add_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {add : Expr ζ 0 0}
    (h : AddSch P add) : NatEq P add Nat.add := by
  intro a b
  induction b with
  | zero =>
    simpa [Peano.lit, numeral] using inst1 h.base (P.lit_ty a)
  | succ b ih =>
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ add (P.lit a) (P.lit (b + 1)) ≡
        .app P.succ (ap₂ add (P.lit a) (P.lit b)) : P.nat := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.step (P.lit_ty a) (P.lit_ty b)
    have hsucc : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app P.succ (ap₂ add (P.lit a) (P.lit b)) ≡
        .app P.succ (P.lit (a + b)) : P.nat := by
      simpa [Expr.subst_app, Expr.subst_var] using inst1 h.succCongr ih
    exact hstep.trans hsucc

theorem pred_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {sub pred : Expr ζ 0 0}
    (h : SubSch P sub pred) {x : Expr ζ 0 0} {a : Nat}
    (hx : E[(.nil : Ctx ζ 0 0 0)] ⊢ x ≡ P.lit a : P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app pred x ≡ P.lit (Nat.pred a) : P.nat := by
  have hcongr : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app pred x ≡ .app pred (P.lit a) : P.nat := by
    simpa [Expr.subst_app, Expr.subst_var] using inst1 h.predCongr hx
  cases a with
  | zero =>
    exact hcongr.trans (by simpa [Peano.lit, numeral] using inst0 h.predBase)
  | succ a =>
    exact hcongr.trans (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst1 h.predStep (P.lit_ty a))

theorem sub_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {sub pred : Expr ζ 0 0}
    (h : SubSch P sub pred) : NatEq P sub Nat.sub := by
  intro a b
  induction b with
  | zero =>
    simpa [Peano.lit, numeral] using inst1 h.base (P.lit_ty a)
  | succ b ih =>
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ sub (P.lit a) (P.lit (b + 1)) ≡
        .app pred (ap₂ sub (P.lit a) (P.lit b)) : P.nat := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.step (P.lit_ty a) (P.lit_ty b)
    exact hstep.trans (pred_eval h ih)

theorem beq_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {beq : Expr ζ 0 0}
    (h : BeqSch P Bl beq) : BoolEq P Bl beq (· == ·) := by
  intro a
  induction a with
  | zero =>
    intro b
    cases b with
    | zero =>
      simpa [Peano.lit, numeral, Bools.lit] using inst0 h.zeroZero
    | succ b =>
      simpa [Peano.lit, numeral, Bools.lit, Expr.subst_app, Expr.subst_var] using inst1 h.zeroSucc (P.lit_ty b)
  | succ a ih =>
    intro b
    cases b with
    | zero =>
      simpa [Peano.lit, numeral, Bools.lit, Expr.subst_app, Expr.subst_var] using inst1 h.succZero (P.lit_ty a)
    | succ b =>
      have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ beq (P.lit (a + 1)) (P.lit (b + 1)) ≡
          ap₂ beq (P.lit a) (P.lit b) : Bl.bool := by
        simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.succSucc (P.lit_ty a) (P.lit_ty b)
      have heq : ((a + 1) == (b + 1)) = (a == b) := by simp
      dsimp only
      rw [heq]
      exact hstep.trans (ih b)

theorem ble_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {ble : Expr ζ 0 0}
    (h : BleSch P Bl ble) : BoolEq P Bl ble (fun a b => decide (a ≤ b)) := by
  intro a
  induction a with
  | zero =>
    intro b
    simpa [Peano.lit, numeral, Bools.lit] using inst1 h.zero (P.lit_ty b)
  | succ a ih =>
    intro b
    cases b with
    | zero =>
      simpa [Peano.lit, numeral, Bools.lit, Expr.subst_app, Expr.subst_var] using inst1 h.succZero (P.lit_ty a)
    | succ b =>
      have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ ble (P.lit (a + 1)) (P.lit (b + 1)) ≡
          ap₂ ble (P.lit a) (P.lit b) : Bl.bool := by
        simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.succSucc (P.lit_ty a) (P.lit_ty b)
      have hle : decide (a + 1 ≤ b + 1) = decide (a ≤ b) := by simp
      dsimp only
      rw [hle]
      exact hstep.trans (ih b)

theorem power_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {op stepOp : Expr ζ 0 0} {unit : Nat}
    {f g : Nat → Nat → Nat}
    (h : PowerSch P op stepOp unit) (hStep : NatEq P stepOp g)
    (hBase : ∀ a, f a 0 = unit) (hSucc : ∀ a b, f a (b + 1) = g (f a b) a) :
    NatEq P op f := by
  intro a b
  induction b with
  | zero =>
    rw [hBase]
    simpa [Peano.lit, numeral] using inst1 h.base (P.lit_ty a)
  | succ b ih =>
    rw [hSucc]
    have h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ op (P.lit a) (P.lit (b + 1)) ≡
        ap₂ stepOp (ap₂ op (P.lit a) (P.lit b)) (P.lit a) : P.nat := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.step (P.lit_ty a) (P.lit_ty b)
    have h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ stepOp (ap₂ op (P.lit a) (P.lit b)) (P.lit a) ≡
        ap₂ stepOp (P.lit (f a b)) (P.lit a) : P.nat := by
      simpa using inst2 h.stepCongr ih (P.litTy a)
    exact h1.trans (h2.trans (hStep (f a b) a))

theorem mul_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {mul add : Expr ζ 0 0}
    (h : PowerSch P mul add 0) (hadd : NatEq P add Nat.add) : NatEq P mul Nat.mul :=
  power_eval h hadd Nat.mul_zero Nat.mul_succ

theorem pow_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {pow mul : Expr ζ 0 0}
    (h : PowerSch P pow mul 1) (hmul : NatEq P mul Nat.mul) : NatEq P pow Nat.pow :=
  power_eval h hmul Nat.pow_zero Nat.pow_succ

theorem shl_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {shl mul : Expr ζ 0 0}
    (h : ShlSch P shl mul) (hmul : NatEq P mul Nat.mul) : NatEq P shl Nat.shiftLeft := by
  intro a b
  induction b generalizing a with
  | zero =>
    simpa [Peano.lit, numeral, Nat.shiftLeft] using inst1 h.base (P.lit_ty a)
  | succ b ih =>
    have h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ shl (P.lit a) (P.lit (b + 1)) ≡
        ap₂ shl (ap₂ mul (P.lit 2) (P.lit a)) (P.lit b) : P.nat := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.step (P.lit_ty a) (P.lit_ty b)
    have h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ shl (ap₂ mul (P.lit 2) (P.lit a)) (P.lit b) ≡
        ap₂ shl (P.lit (2 * a)) (P.lit b) : P.nat := by
      simpa using inst2 h.opCongr (hmul 2 a) (P.litTy b)
    exact h1.trans (h2.trans (ih (2 * a)))

theorem shr_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {shr div : Expr ζ 0 0}
    (h : ShrSch P shr div) (hdiv : NatEq P div Nat.div) : NatEq P shr Nat.shiftRight := by
  intro a b
  induction b with
  | zero =>
    simpa [Peano.lit, numeral, Nat.shiftRight] using inst1 h.base (P.lit_ty a)
  | succ b ih =>
    have h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ shr (P.lit a) (P.lit (b + 1)) ≡
        ap₂ div (ap₂ shr (P.lit a) (P.lit b)) (P.lit 2) : P.nat := by
      simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_var] using inst2 h.step (P.lit_ty a) (P.lit_ty b)
    have h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ div (ap₂ shr (P.lit a) (P.lit b)) (P.lit 2) ≡
        ap₂ div (P.lit (Nat.shiftRight a b)) (P.lit 2) : P.nat := by
      simpa using inst2 h.divCongr ih (P.litTy 2)
    exact h1.trans (h2.trans (hdiv (Nat.shiftRight a b) 2))

end Model.Native
