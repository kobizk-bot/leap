module

public import Model.Native.PrimRec
public import Model.Native.NatFix
import all Init.Data.Nat.Bitwise.Basic

/-!
# `gcd`, bitwise operations (`land`, `lor`, `xor`), `Verified`, and `native_row_sound`

`EuclidHeads`, `EuclidSch`/`EuclidSchC`, `euclid_body_eval`,
`gcd_eval`, `BitsHeads`, `BitsSch`/`BitsSchC`, `bits_decide_eq_nat`, `bits_decide_odd_eval`,
`bits_add_eval`, `bits_body_eval`, `bitwise_eval`, `land_eval`, `lor_eval`, `xor_eval`,
`Verified`, `VerifiedClosed`, `verified_of_closed`, `verified_eq`, `native_row_sound`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-! ### `gcd` (`EuclidHeads`, `EuclidSch`, `euclid_body_eval`, `gcd_eval`) -/

namespace EuclidHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E)
  (X : FixHeads E) (mod prf : Expr ζ 0 0)

def call {n : Nat} (m k r h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap r ([X.pair P (ap₂ (w mod) k m) m, ap (w prf) ([m, k, h])])
def onFalse {n : Nat} (m k r : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (L.not (X.eqNat P m (P.L 0))) (call P X mod prf m.wk k.wk r.wk (.var (Fin.last n)))
def body {n : Nat} (m k r : Expr ζ 0 n) : Expr ζ 0 n :=
  L.diteNat P (X.eqNat P m (P.L 0)) (ap₂ (w X.decEqNat) m (P.L 0))
    (konst (X.eqNat P m (P.L 0)) k) (onFalse P L X mod prf m k r)
def lam {n : Nat} : Expr ζ 0 n :=
  .lam P.N (.lam P.N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (body P L X mod prf (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc)
      (.var (Fin.last (n + 2))))))

@[simp] theorem call_subst {k m : Nat} (a b r h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (call P X mod prf a b r h).subst σ =
      call P X mod prf (a.subst σ) (b.subst σ) (r.subst σ) (h.subst σ) := by
  simp [call]

@[simp] theorem onFalse_subst {k m : Nat} (a b r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (onFalse P L X mod prf a b r).subst σ =
      onFalse P L X mod prf (a.subst σ) (b.subst σ) (r.subst σ) := by
  simp [onFalse, Expr.subst_lam, Expr.subst_var]

@[simp] theorem body_subst {k m : Nat} (a b r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (body P L X mod prf a b r).subst σ =
      body P L X mod prf (a.subst σ) (b.subst σ) (r.subst σ) := by
  simp [body]

@[simp] theorem lam_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (lam P L F X mod prf).subst σ = lam P L F X mod prf := by
  simp [lam, Expr.subst_lam, Expr.subst_var]

end EuclidHeads

/-- `euclid_schemas` (`native.rs:1758-1800`; 4 schemas), parameterized by `S`. -/
structure EuclidSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (L : LogicHeads E)
    (F : FuelHeads E) (X : FixHeads E) (mod prf : Expr ζ 0 0) : Prop where
  bodyBeta     : S (X.stepCtx P F) P.N
                   (ap (EuclidHeads.lam P L F X mod prf) ([v 0, v 1, v 2]))
                   (EuclidHeads.body P L X mod prf (v 0) (v 1) (v 2))
  onFalseType  : S (X.stepCtx P F) (arrow (L.not (X.eqNat P (v 0) (P.L 0))) P.N)
                   (EuclidHeads.onFalse P L X mod prf (v 0) (v 1) (v 2))
                   (EuclidHeads.onFalse P L X mod prf (v 0) (v 1) (v 2))
  onFalseBeta  : S ((X.stepCtx P F).snoc (L.not (X.eqNat P (v 0) (P.L 0)))) P.N
                   (.app (EuclidHeads.onFalse P L X mod prf (v 0) (v 1) (v 2)) (v 3))
                   (EuclidHeads.call P X mod prf (v 0) (v 1) (v 2) (v 3))
  recLemmaType : S (tele3 P.N P.N (L.not (X.eqNat P (v 0) (P.L 0))))
                   (F.ltApp P (X.mu P (X.pair P (ap₂ (w mod) (v 1) (v 0)) (v 0)))
                     (X.mu P (X.pair P (v 0) (v 1))))
                   (ap (w prf) ([v 0, v 1, v 2])) (ap (w prf) ([v 0, v 1, v 2]))

abbrev EuclidSch {ζ : Sigs} {E : Env ζ} := EuclidSchS (E := E) (Inst E)
abbrev EuclidSchC {ζ : Sigs} {E : Env ζ} := EuclidSchS (E := E) (ClosedCheck E)

theorem EuclidSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {L : LogicHeads E} {F : FuelHeads E} {X : FixHeads E} {mod prf : Expr ζ 0 0}
    (h : EuclidSchS S₁ P L F X mod prf) : EuclidSchS S₂ P L F X mod prf where
  bodyBeta := f h.bodyBeta
  onFalseType := f h.onFalseType
  onFalseBeta := f h.onFalseBeta
  recLemmaType := f h.recLemmaType

theorem euclid_body_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {mod prf : Expr ζ 0 0}
    (hFix : FixSch P Bl L F X) (hEuc : EuclidSch P L F X mod prf)
    (hDecEq : ∀ a b, Reduces P L (X.eqNat P (P.lit a) (P.lit b))
      (ap₂ X.decEqNat (P.lit a) (P.lit b)) (a == b))
    (hmod : NatEq P mod Nat.mod) :
    BodyEval P F X (EuclidHeads.lam P L F X mod prf) Nat.gcd := by
  intro a b R hR hrec
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (EuclidHeads.lam P L F X mod prf) ([P.lit a, P.lit b, R]) ≡
      EuclidHeads.body P L X mod prf (P.lit a) (P.lit b) R : P.nat := by
    simpa using inst3 hEuc.bodyBeta (P.litTy a) (P.litTy b) (by simpa using hR)
  have heq : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eqNat P (P.lit a) (P.lit 0) : prop := by
    simpa using inst2 hFix.eqNatType (P.litTy a) (P.litTy 0)
  have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ konst (X.eqNat P (P.lit a) (P.lit 0)) (P.lit b) :
      arrow (X.eqNat P (P.lit a) (P.lit 0)) P.nat := by
    simpa using inst2 hFix.constLamType heq (P.litTy b)
  have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ EuclidHeads.onFalse P L X mod prf (P.lit a) (P.lit b) R :
      arrow (L.not (X.eqNat P (P.lit a) (P.lit 0))) P.nat := by
    simpa using inst3 hEuc.onFalseType (P.litTy a) (P.litTy b) (by simpa using hR)
  obtain ⟨p, hp, c2⟩ := hDecEq a 0 ht he
  cases a with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at hp c2
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app (konst (X.eqNat P (P.lit 0) (P.lit 0)) (P.lit b)) p ≡ P.lit b : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hFix.constBeta heq (P.litTy b) (by simpa using hp)
    rw [Nat.gcd_zero_left]
    exact c1.trans (c2.trans c3)
  | succ a =>
    have hneq : ((a + 1) == 0) = false := by simp
    rw [hneq] at hp c2
    simp only [Bool.false_eq_true, ↓reduceIte] at hp c2
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app (EuclidHeads.onFalse P L X mod prf (P.lit (a + 1)) (P.lit b) R) p ≡
        EuclidHeads.call P X mod prf (P.lit (a + 1)) (P.lit b) R p : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst4 hEuc.onFalseBeta (P.litTy (a + 1)) (P.litTy b)
        (by simpa using hR) (by simpa using hp)
    have hy : E[(.nil : Ctx ζ 0 0 0)] ⊢
        X.pair P (ap₂ mod (P.lit b) (P.lit (a + 1))) (P.lit (a + 1)) ≡
        X.pair P (P.lit (b % (a + 1))) (P.lit (a + 1)) : X.sig P := by
      have h := inst2 hFix.pairCongr (hmod b (a + 1)) (P.litTy (a + 1))
      simpa [HMod.hMod, Mod.mod] using h
    have hq : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap prf ([P.lit (a + 1), P.lit b, p]) :
        F.ltApp P (X.mu P (X.pair P (ap₂ mod (P.lit b) (P.lit (a + 1))) (P.lit (a + 1))))
          (X.mu P (X.pair P (P.lit (a + 1)) (P.lit b))) := by
      simpa using inst3 hEuc.recLemmaType (P.litTy (a + 1)) (P.litTy b) (by simpa using hp)
    have c4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ EuclidHeads.call P X mod prf (P.lit (a + 1)) (P.lit b) R p ≡
        P.lit (Nat.gcd (b % (a + 1)) (a + 1)) : P.nat :=
      hrec (Nat.mod_lt b (Nat.succ_pos a)) hy hq
    rw [Nat.gcd_rec (a + 1) b]
    exact c1.trans (c2.trans (c3.trans c4))

theorem gcd_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {gcd G mod prf : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hFix : FixSch P Bl L F X)
    (hDecEq : DecSch P L (fun a b => X.eqNat P a b) X.decEqNat X.beq)
    (hDite : DiteSch P Bl L) (hDecBool : DecBoolSch Bl L X.eq X.decEqBool)
    (hUnf : UnfoldSch P F X gcd G (EuclidHeads.lam P L F X mod prf))
    (hEuc : EuclidSch P L F X mod prf)
    (hmod : NatEq P mod Nat.mod) (hbeq : BoolEq P Bl X.beq (· == ·)) :
    NatEq P gcd Nat.gcd :=
  fix_eval hFuel hFix (decEqBool_reduces hDite hDecBool) hbeq hUnf
    (euclid_body_eval hFix hEuc (decEqNat_reduces hDite hDecEq hbeq) hmod)

/-! ### Bitwise (`BitsHeads`, `BitsSch`, `bits_body_eval`, `land`/`lor`/`xor`) -/

/-- The five extra closed heads of `Nat.bitwise` and the arity of its recursion lemma. -/
structure BitsHeads {ζ : Sigs} (E : Env ζ) where
  mod : Expr ζ 0 0
  div : Expr ζ 0 0
  add : Expr ζ 0 0
  decide : Expr ζ 0 0
  proof : Expr ζ 0 0
  proofTakesM : Bool

namespace BitsHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E)
  (F : FuelHeads E) (X : FixHeads E) (Bh : BitsHeads E)

def boolArrow2 {n : Nat} : Expr ζ 0 n := arrow Bl.B (arrow Bl.B Bl.B)
def odd {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 n :=
  let em := ap₂ (w Bh.mod) e (P.L 2)
  ap₂ (w Bh.decide) (X.eqNat P em (P.L 1)) (ap₂ (w X.decEqNat) em (P.L 1))
def proofApp {n : Nat} (x y h : Expr ζ 0 n) : Expr ζ 0 n :=
  if Bh.proofTakesM then ap (w Bh.proof) ([x, y, h]) else ap (w Bh.proof) ([x, h])
def step {n : Nat} (g x y r h : Expr ζ 0 n) : Expr ζ 0 n :=
  let call := ap r ([X.pair P (ap₂ (w Bh.div) x (P.L 2)) (ap₂ (w Bh.div) y (P.L 2)),
                    Bh.proofApp x y h])
  let twice := ap₂ (w Bh.add) call call
  X.ifTrue P Bl L (ap g ([Bh.odd P X x, Bh.odd P X y])) (ap₂ (w Bh.add) twice (P.L 1)) twice
def right {n : Nat} (g x y r h : Expr ζ 0 n) : Expr ζ 0 n :=
  L.cditeNat P (X.eqNat P y (P.L 0)) (ap₂ (w X.decEqNat) y (P.L 0))
    (X.ifTrue P Bl L (ap g ([Bl.BL true, Bl.BL false])) x (P.L 0))
    (Bh.step P Bl L X g x y r h)
def onFalse {n : Nat} (g x y r : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (L.not (X.eqNat P x (P.L 0)))
    (Bh.right P Bl L X g.wk x.wk y.wk r.wk (.var (Fin.last n)))
def body {n : Nat} (g x y r : Expr ζ 0 n) : Expr ζ 0 n :=
  L.diteNat P (X.eqNat P x (P.L 0)) (ap₂ (w X.decEqNat) x (P.L 0))
    (konst (X.eqNat P x (P.L 0)) (X.ifTrue P Bl L (ap g ([Bl.BL false, Bl.BL true])) y (P.L 0)))
    (Bh.onFalse P Bl L X g x y r)
def lam {n : Nat} (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam P.N (.lam P.N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (Bh.body P Bl L X g.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)
      (.var (Fin.last (n + 1)).castSucc) (.var (Fin.last (n + 2))))))

/-- Context `(g : Bool → Bool → Bool) (n m : Nat) (R : recTy ⟨n, m⟩)` (`:1875-1880`). -/
abbrev bitsCtx : Ctx ζ 0 0 4 :=
  tele4 (BitsHeads.boolArrow2 Bl) P.N P.N (X.recTy P F (X.pair P (v 1) (v 2)))

@[simp] theorem boolArrow2_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (BitsHeads.boolArrow2 Bl).subst σ = BitsHeads.boolArrow2 Bl := by
  simp [boolArrow2]

@[simp] theorem odd_subst {k m : Nat} (e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.odd P X e).subst σ = Bh.odd P X (e.subst σ) := by
  simp [odd]

@[simp] theorem proofApp_subst {k m : Nat} (x y h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.proofApp x y h).subst σ = Bh.proofApp (x.subst σ) (y.subst σ) (h.subst σ) := by
  cases hpt : Bh.proofTakesM <;> simp [proofApp, hpt]

@[simp] theorem step_subst {k m : Nat} (g x y r h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.step P Bl L X g x y r h).subst σ =
      Bh.step P Bl L X (g.subst σ) (x.subst σ) (y.subst σ) (r.subst σ) (h.subst σ) := by
  simp [step]

@[simp] theorem right_subst {k m : Nat} (g x y r h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.right P Bl L X g x y r h).subst σ =
      Bh.right P Bl L X (g.subst σ) (x.subst σ) (y.subst σ) (r.subst σ) (h.subst σ) := by
  simp [right]

@[simp] theorem onFalse_subst {k m : Nat} (g x y r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.onFalse P Bl L X g x y r).subst σ =
      Bh.onFalse P Bl L X (g.subst σ) (x.subst σ) (y.subst σ) (r.subst σ) := by
  simp [onFalse, Expr.subst_lam, Expr.subst_var]

@[simp] theorem body_subst {k m : Nat} (g x y r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.body P Bl L X g x y r).subst σ =
      Bh.body P Bl L X (g.subst σ) (x.subst σ) (y.subst σ) (r.subst σ) := by
  simp [body]

@[simp] theorem lam_subst {k m : Nat} (g : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (Bh.lam P Bl L F X g).subst σ = Bh.lam P Bl L F X (g.subst σ) := by
  simp [lam, Expr.subst_lam, Expr.subst_var]

end BitsHeads

/-- `bits_schemas` + `bits_function_schemas` (`native.rs:1890-1975`; 13 schemas), parameterized by `S`. -/
structure BitsSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (Bl : Bools E)
    (L : LogicHeads E) (F : FuelHeads E) (X : FixHeads E) (Bh : BitsHeads E)
    (fn : Expr ζ 0 0) (tbl : Bool → Bool → Bool) : Prop where
  -- `bits_schemas` (`:1890-1933`, 4 schemas)
  bodyBeta     : S (BitsHeads.bitsCtx P Bl F X) P.N
                   (ap (Bh.lam P Bl L F X (v 0)) ([v 1, v 2, v 3]))
                   (Bh.body P Bl L X (v 0) (v 1) (v 2) (v 3))
  onFalseType  : S (BitsHeads.bitsCtx P Bl F X) (arrow (L.not (X.eqNat P (v 1) (P.L 0))) P.N)
                   (Bh.onFalse P Bl L X (v 0) (v 1) (v 2) (v 3))
                   (Bh.onFalse P Bl L X (v 0) (v 1) (v 2) (v 3))
  onFalseBeta  : S ((BitsHeads.bitsCtx P Bl F X).snoc (L.not (X.eqNat P (v 1) (P.L 0)))) P.N
                   (.app (Bh.onFalse P Bl L X (v 0) (v 1) (v 2) (v 3)) (v 4))
                   (Bh.right P Bl L X (v 0) (v 1) (v 2) (v 3) (v 4))
  recLemmaType : S (tele3 P.N P.N (L.not (X.eqNat P (v 0) (P.L 0))))
                   (F.ltApp P
                     (X.mu P (X.pair P (ap₂ (w Bh.div) (v 0) (P.L 2)) (ap₂ (w Bh.div) (v 1) (P.L 2))))
                     (X.mu P (X.pair P (v 0) (v 1))))
                   (Bh.proofApp (v 0) (v 1) (v 2)) (Bh.proofApp (v 0) (v 1) (v 2))
  -- `bits_function_schemas` (`:1936-1975`, 9 schemas = 5 + 4 truth-table equations)
  fApp         : S (tele3 (BitsHeads.boolArrow2 Bl) Bl.B Bl.B) Bl.B
                   (ap (v 0) ([v 1, v 2])) (ap (v 0) ([v 1, v 2]))
  decideCongr  : S (tele2 P.N P.N) Bl.B
                   (ap₂ (w Bh.decide) (X.eqNat P (v 0) (v 1)) (ap₂ (w X.decEqNat) (v 0) (v 1)))
                   (ap₂ (w Bh.decide) (X.eqNat P (v 0) (v 1)) (ap₂ (w X.decEqNat) (v 0) (v 1)))
  decideUnfold : S (tele2 P.N P.N) Bl.B
                   (ap₂ (w Bh.decide) (X.eqNat P (v 0) (v 1)) (ap₂ (w X.decEqNat) (v 0) (v 1)))
                   (ap₂ (w X.beq) (v 0) (v 1))
  addCongr     : S (tele2 P.N P.N) P.N (ap₂ (w Bh.add) (v 0) (v 1)) (ap₂ (w Bh.add) (v 0) (v 1))
  fType        : S tele0 (BitsHeads.boolArrow2 Bl) fn fn
  fEval        : ∀ u v : Bool,
                   S tele0 Bl.bool (ap fn ([Bl.lit u, Bl.lit v])) (Bl.lit (tbl u v))

abbrev BitsSch {ζ : Sigs} {E : Env ζ} := BitsSchS (E := E) (Inst E)
abbrev BitsSchC {ζ : Sigs} {E : Env ζ} := BitsSchS (E := E) (ClosedCheck E)

theorem BitsSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {Bl : Bools E} {L : LogicHeads E} {F : FuelHeads E} {X : FixHeads E}
    {Bh : BitsHeads E} {fn : Expr ζ 0 0} {tbl : Bool → Bool → Bool}
    (h : BitsSchS S₁ P Bl L F X Bh fn tbl) : BitsSchS S₂ P Bl L F X Bh fn tbl where
  bodyBeta := f h.bodyBeta
  onFalseType := f h.onFalseType
  onFalseBeta := f h.onFalseBeta
  recLemmaType := f h.recLemmaType
  fApp := f h.fApp
  decideCongr := f h.decideCongr
  decideUnfold := f h.decideUnfold
  addCongr := f h.addCongr
  fType := f h.fType
  fEval u v := f (h.fEval u v)

theorem bits_decide_eq_nat {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {fn : Expr ζ 0 0}
    {tbl : Bool → Bool → Bool}
    (hBits : BitsSch P Bl L F X Bh fn tbl) (hbeq : BoolEq P Bl X.beq (· == ·)) :
    ∀ a c : Nat,
      E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ Bh.decide (X.eqNat P (P.lit a) (P.lit c)) (ap₂ X.decEqNat (P.lit a) (P.lit c)) ≡
        Bl.lit (a == c) : Bl.bool := by
  intro a c
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ Bh.decide (X.eqNat P (P.lit a) (P.lit c)) (ap₂ X.decEqNat (P.lit a) (P.lit c)) ≡
      ap₂ X.beq (P.lit a) (P.lit c) : Bl.bool := by
    simpa using inst2 hBits.decideUnfold (P.litTy a) (P.litTy c)
  exact c1.trans (hbeq a c)

theorem bits_decide_odd_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {fn : Expr ζ 0 0}
    {tbl : Bool → Bool → Bool}
    (hBits : BitsSch P Bl L F X Bh fn tbl) (hbeq : BoolEq P Bl X.beq (· == ·))
    (hmod : NatEq P Bh.mod Nat.mod) :
    ∀ a : Nat,
      E[(.nil : Ctx ζ 0 0 0)] ⊢ Bh.odd P X (P.lit a) ≡ Bl.lit (a % 2 == 1) : Bl.bool := by
  intro a
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bh.odd P X (P.lit a) ≡
      ap₂ Bh.decide (X.eqNat P (P.lit (a % 2)) (P.lit 1))
        (ap₂ X.decEqNat (P.lit (a % 2)) (P.lit 1)) : Bl.bool := by
    have h := inst2 hBits.decideCongr (hmod a 2) (P.litTy 1)
    simpa [BitsHeads.odd, HMod.hMod, Mod.mod] using h
  exact c1.trans (bits_decide_eq_nat hBits hbeq (a % 2) 1)

theorem bits_add_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {fn : Expr ζ 0 0}
    {tbl : Bool → Bool → Bool}
    (hBits : BitsSch P Bl L F X Bh fn tbl) (hadd : NatEq P Bh.add Nat.add)
    {x y : Expr ζ 0 0} {m n : Nat}
    (hx : E[(.nil : Ctx ζ 0 0 0)] ⊢ x ≡ P.lit m : P.nat)
    (hy : E[(.nil : Ctx ζ 0 0 0)] ⊢ y ≡ P.lit n : P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ Bh.add x y ≡ P.lit (m + n) : P.nat := by
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ Bh.add x y ≡ ap₂ Bh.add (P.lit m) (P.lit n) : P.nat := by
    simpa using inst2 hBits.addCongr hx hy
  exact c1.trans (hadd m n)

theorem bits_body_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {fn : Expr ζ 0 0}
    {tbl : Bool → Bool → Bool}
    (hFix : FixSch P Bl L F X) (hBits : BitsSch P Bl L F X Bh fn tbl)
    (hDecEq : ∀ a b, Reduces P L (X.eqNat P (P.lit a) (P.lit b))
      (ap₂ X.decEqNat (P.lit a) (P.lit b)) (a == b))
    (hDecBool : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    (hbeq : BoolEq P Bl X.beq (· == ·)) (hmod : NatEq P Bh.mod Nat.mod)
    (hdiv : NatEq P Bh.div Nat.div) (hadd : NatEq P Bh.add Nat.add) :
    BodyEval P F X (Bh.lam P Bl L F X fn) (Nat.bitwise tbl) := by
  intro a b R hR hrec
  have hf : E[(.nil : Ctx ζ 0 0 0)] ⊢ fn : BitsHeads.boolArrow2 Bl := inst0 hBits.fType
  have hfl : ∀ u v, E[(.nil : Ctx ζ 0 0 0)] ⊢ ap fn ([Bl.lit u, Bl.lit v]) ≡
      Bl.lit (tbl u v) : Bl.bool := fun u v => inst0 (hBits.fEval u v)
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (Bh.lam P Bl L F X fn) ([P.lit a, P.lit b, R]) ≡
      Bh.body P Bl L X fn (P.lit a) (P.lit b) R : P.nat := by
    simpa using inst4 hBits.bodyBeta hf (P.litTy a) (P.litTy b) (by simpa using hR)
  have heq : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eqNat P (P.lit a) (P.lit 0) : prop := by
    simpa using inst2 hFix.eqNatType (P.litTy a) (P.litTy 0)
  have hx : E[(.nil : Ctx ζ 0 0 0)] ⊢
      X.ifTrue P Bl L (ap fn ([Bl.lit false, Bl.lit true])) (P.lit b) (P.lit 0) ≡
      P.lit (if tbl false true then b else 0) : P.nat :=
    fix_ifTrue_eval hFix hDecBool (hfl false true) (P.litTy b) (P.litTy 0)
  have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢
      konst (X.eqNat P (P.lit a) (P.lit 0))
        (X.ifTrue P Bl L (ap fn ([Bl.lit false, Bl.lit true])) (P.lit b) (P.lit 0)) :
      arrow (X.eqNat P (P.lit a) (P.lit 0)) P.nat := by
    simpa using inst2 hFix.constLamType heq hx.left
  have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bh.onFalse P Bl L X fn (P.lit a) (P.lit b) R :
      arrow (L.not (X.eqNat P (P.lit a) (P.lit 0))) P.nat := by
    simpa using inst4 hBits.onFalseType hf (P.litTy a) (P.litTy b) (by simpa using hR)
  obtain ⟨p, hp, c2⟩ := hDecEq a 0 ht he
  cases a with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at hp c2
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app (konst (X.eqNat P (P.lit 0) (P.lit 0))
          (X.ifTrue P Bl L (ap fn ([Bl.lit false, Bl.lit true])) (P.lit b) (P.lit 0))) p ≡
        X.ifTrue P Bl L (ap fn ([Bl.lit false, Bl.lit true])) (P.lit b) (P.lit 0) : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hFix.constBeta heq hx.left (by simpa using hp)
    rw [Nat.bitwise.eq_def]
    simp only [ite_true]
    exact c1.trans (c2.trans (c3.trans hx))
  | succ a =>
    have hneq : ((a + 1) == 0) = false := by simp
    rw [hneq] at hp c2
    simp only [Bool.false_eq_true, ↓reduceIte] at hp c2
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app (Bh.onFalse P Bl L X fn (P.lit (a + 1)) (P.lit b) R) p ≡
        Bh.right P Bl L X fn (P.lit (a + 1)) (P.lit b) R p : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst5 hBits.onFalseBeta hf (P.litTy (a + 1)) (P.litTy b)
        (by simpa using hR) (by simpa using hp)
    have hy : E[(.nil : Ctx ζ 0 0 0)] ⊢
        X.pair P (ap₂ Bh.div (P.lit (a + 1)) (P.lit 2)) (ap₂ Bh.div (P.lit b) (P.lit 2)) ≡
        X.pair P (P.lit ((a + 1) / 2)) (P.lit (b / 2)) : X.sig P := by
      have h := inst2 hFix.pairCongr (hdiv (a + 1) 2) (hdiv b 2)
      simpa [HDiv.hDiv, Div.div] using h
    have hq : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bh.proofApp (P.lit (a + 1)) (P.lit b) p :
        F.ltApp P
          (X.mu P (X.pair P (ap₂ Bh.div (P.lit (a + 1)) (P.lit 2)) (ap₂ Bh.div (P.lit b) (P.lit 2))))
          (X.mu P (X.pair P (P.lit (a + 1)) (P.lit b))) := by
      simpa using inst3 hBits.recLemmaType (P.litTy (a + 1)) (P.litTy b) (by simpa using hp)
    have hcall : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap R ([X.pair P (ap₂ Bh.div (P.lit (a + 1)) (P.lit 2)) (ap₂ Bh.div (P.lit b) (P.lit 2)),
               Bh.proofApp (P.lit (a + 1)) (P.lit b) p]) ≡
        P.lit (Nat.bitwise tbl ((a + 1) / 2) (b / 2)) : P.nat :=
      hrec (Nat.div_lt_self (Nat.succ_pos a) (by decide)) hy hq
    have hdbl := bits_add_eval hBits hadd hcall hcall
    have hdbl1 := bits_add_eval hBits hadd hdbl (P.litTy 1)
    have hbits : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap fn ([Bh.odd P X (P.lit (a + 1)), Bh.odd P X (P.lit b)]) ≡
        ap fn ([Bl.lit ((a + 1) % 2 == 1), Bl.lit (b % 2 == 1)]) : Bl.bool := by
      simpa using inst3 hBits.fApp hf
        (bits_decide_odd_eval hBits hbeq hmod (a + 1))
        (bits_decide_odd_eval hBits hbeq hmod b)
    have hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bh.step P Bl L X fn (P.lit (a + 1)) (P.lit b) R p ≡
        P.lit (if tbl ((a + 1) % 2 == 1) (b % 2 == 1)
               then (Nat.bitwise tbl ((a + 1) / 2) (b / 2) + Nat.bitwise tbl ((a + 1) / 2) (b / 2)) + 1
               else Nat.bitwise tbl ((a + 1) / 2) (b / 2) + Nat.bitwise tbl ((a + 1) / 2) (b / 2)) :
        P.nat :=
      fix_ifTrue_eval hFix hDecBool (hbits.trans (hfl _ _)) hdbl1 hdbl
    have hy0 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        X.ifTrue P Bl L (ap fn ([Bl.lit true, Bl.lit false])) (P.lit (a + 1)) (P.lit 0) ≡
        P.lit (if tbl true false then a + 1 else 0) : P.nat :=
      fix_ifTrue_eval hFix hDecBool (hfl true false) (P.litTy (a + 1)) (P.litTy 0)
    have heq' : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eqNat P (P.lit b) (P.lit 0) : prop := by
      simpa using inst2 hFix.eqNatType (P.litTy b) (P.litTy 0)
    have c4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bh.right P Bl L X fn (P.lit (a + 1)) (P.lit b) R p ≡
        (if (b == 0)
         then X.ifTrue P Bl L (ap fn ([Bl.lit true, Bl.lit false])) (P.lit (a + 1)) (P.lit 0)
         else Bh.step P Bl L X fn (P.lit (a + 1)) (P.lit b) R p) : P.nat :=
      fix_cdite_reduce hFix (hDecEq b 0) heq' hy0.left hl.left
    cases b with
    | zero =>
      simp only [beq_self_eq_true, ite_true] at c4
      rw [Nat.bitwise.eq_def]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      exact c1.trans (c2.trans (c3.trans (c4.trans hy0)))
    | succ b =>
      have hneqb : ((b + 1) == 0) = false := by simp
      rw [hneqb] at c4
      simp only [Bool.false_eq_true, ↓reduceIte] at c4
      rw [Nat.bitwise.eq_def]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      exact c1.trans (c2.trans (c3.trans (c4.trans hl)))

theorem bitwise_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {op G fn : Expr ζ 0 0}
    {tbl : Bool → Bool → Bool}
    (hFuel : FuelSch P F) (hFix : FixSch P Bl L F X)
    (hDecEq : DecSch P L (fun a b => X.eqNat P a b) X.decEqNat X.beq)
    (hDite : DiteSch P Bl L) (hDecBool : DecBoolSch Bl L X.eq X.decEqBool)
    (hUnf : UnfoldSch P F X op G (Bh.lam P Bl L F X fn))
    (hBits : BitsSch P Bl L F X Bh fn tbl)
    (hbeq : BoolEq P Bl X.beq (· == ·)) (hmod : NatEq P Bh.mod Nat.mod)
    (hdiv : NatEq P Bh.div Nat.div) (hadd : NatEq P Bh.add Nat.add) :
    NatEq P op (Nat.bitwise tbl) :=
  fix_eval hFuel hFix (decEqBool_reduces hDite hDecBool) hbeq hUnf
    (bits_body_eval hFix hBits (decEqNat_reduces hDite hDecEq hbeq)
      (decEqBool_reduces hDite hDecBool) hbeq hmod hdiv hadd)

theorem land_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {op G fn : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hFix : FixSch P Bl L F X)
    (hDecEq : DecSch P L (fun a b => X.eqNat P a b) X.decEqNat X.beq)
    (hDite : DiteSch P Bl L) (hDecBool : DecBoolSch Bl L X.eq X.decEqBool)
    (hUnf : UnfoldSch P F X op G (Bh.lam P Bl L F X fn))
    (hBits : BitsSch P Bl L F X Bh fn and)
    (hbeq : BoolEq P Bl X.beq (· == ·)) (hmod : NatEq P Bh.mod Nat.mod)
    (hdiv : NatEq P Bh.div Nat.div) (hadd : NatEq P Bh.add Nat.add) :
    NatEq P op Nat.land :=
  bitwise_eval hFuel hFix hDecEq hDite hDecBool hUnf hBits hbeq hmod hdiv hadd

theorem lor_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {op G fn : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hFix : FixSch P Bl L F X)
    (hDecEq : DecSch P L (fun a b => X.eqNat P a b) X.decEqNat X.beq)
    (hDite : DiteSch P Bl L) (hDecBool : DecBoolSch Bl L X.eq X.decEqBool)
    (hUnf : UnfoldSch P F X op G (Bh.lam P Bl L F X fn))
    (hBits : BitsSch P Bl L F X Bh fn or)
    (hbeq : BoolEq P Bl X.beq (· == ·)) (hmod : NatEq P Bh.mod Nat.mod)
    (hdiv : NatEq P Bh.div Nat.div) (hadd : NatEq P Bh.add Nat.add) :
    NatEq P op Nat.lor :=
  bitwise_eval hFuel hFix hDecEq hDite hDecBool hUnf hBits hbeq hmod hdiv hadd

theorem xor_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {Bh : BitsHeads E} {op G fn : Expr ζ 0 0}
    (hFuel : FuelSch P F) (hFix : FixSch P Bl L F X)
    (hDecEq : DecSch P L (fun a b => X.eqNat P a b) X.decEqNat X.beq)
    (hDite : DiteSch P Bl L) (hDecBool : DecBoolSch Bl L X.eq X.decEqBool)
    (hUnf : UnfoldSch P F X op G (Bh.lam P Bl L F X fn))
    (hBits : BitsSch P Bl L F X Bh fn bne)
    (hbeq : BoolEq P Bl X.beq (· == ·)) (hmod : NatEq P Bh.mod Nat.mod)
    (hdiv : NatEq P Bh.div Nat.div) (hadd : NatEq P Bh.add Nat.add) :
    NatEq P op Nat.xor :=
  bitwise_eval hFuel hFix hDecEq hDite hDecBool hUnf hBits hbeq hmod hdiv hadd

/-! ### `Verified`, `VerifiedClosed`, `verified_of_closed`, `verified_eq`, `native_row_sound` -/

/-- Schema-verified binary `Nat` operation at arbitrary closed head `h : Expr ζ 0 0`,
parameterized by `S : SchemaPred ζ` (`Inst E` or `ClosedCheck E`). -/
inductive VerifiedS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ)
    (P : Peano E) (Bl : Option (Bools E)) : NatBinOp → Expr ζ 0 0 → Prop
  | add {h} : AddSchS S P h → VerifiedS S P Bl .add h
  | sub {h pred} : SubSchS S P h pred → VerifiedS S P Bl .sub h
  | mul {h add} : VerifiedS S P Bl .add add → PowerSchS S P h add 0 → VerifiedS S P Bl .mul h
  | pow {h mul} : VerifiedS S P Bl .mul mul → PowerSchS S P h mul 1 → VerifiedS S P Bl .pow h
  | shl {h mul} : VerifiedS S P Bl .mul mul → ShlSchS S P h mul → VerifiedS S P Bl .shiftLeft h
  | shr {h div} : VerifiedS S P Bl .div div → ShrSchS S P h div → VerifiedS S P Bl .shiftRight h
  | beq {h B} : Bl = some B → BeqSchS S P B h → VerifiedS S P Bl .beq h
  | ble {h B} : Bl = some B → BleSchS S P B h → VerifiedS S P Bl .ble h
  | div {h B L F go ble} :
      Bl = some B → VerifiedS S P Bl .sub F.sub → VerifiedS S P Bl .ble ble →
      FuelSchS S P F → DiteSchS S P B L → DecSchS S P L (fun a b => F.leApp a b) F.decLe ble →
      RecSchS S P L F ⟨go, h, true⟩ → VerifiedS S P Bl .div h
  | mod {h B L F go core ble} :
      Bl = some B → VerifiedS S P Bl .sub F.sub → VerifiedS S P Bl .ble ble →
      FuelSchS S P F → DiteSchS S P B L → DecSchS S P L (fun a b => F.leApp a b) F.decLe ble →
      RecSchS S P L F ⟨go, core, false⟩ → ModSchS S P L F h core → VerifiedS S P Bl .mod h
  | gcd {h B L F X mod prf g} :
      Bl = some B → VerifiedS S P Bl .mod mod → VerifiedS S P Bl .beq X.beq →
      FuelSchS S P F → FixSchS S P B L F X → DecSchS S P L (fun a b => X.eqNat P a b) X.decEqNat X.beq →
      DiteSchS S P B L → DecBoolSchS S B L X.eq X.decEqBool →
      UnfoldSchS S P F X h g (EuclidHeads.lam P L F X mod prf) →
      EuclidSchS S P L F X mod prf → VerifiedS S P Bl .gcd h
  | bits {op h B L F X Bh fn g} :
      op = .land ∨ op = .lor ∨ op = .xor →
      Bl = some B → VerifiedS S P Bl .beq X.beq → VerifiedS S P Bl .mod Bh.mod →
      VerifiedS S P Bl .div Bh.div → VerifiedS S P Bl .add Bh.add →
      FuelSchS S P F → FixSchS S P B L F X → DecSchS S P L (fun a b => X.eqNat P a b) X.decEqNat X.beq →
      DiteSchS S P B L → DecBoolSchS S B L X.eq X.decEqBool →
      UnfoldSchS S P F X h g (Bh.lam P B L F X fn) →
      BitsSchS S P B L F X Bh fn op.bitsTable → VerifiedS S P Bl op h

abbrev Verified {ζ : Sigs} {E : Env ζ} := VerifiedS (E := E) (Inst E)
abbrev VerifiedClosed {ζ : Sigs} {E : Env ζ} := VerifiedS (E := E) (ClosedCheck E)

theorem verified_of_closed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {P : Peano E} {Bl : Option (Bools E)} {op : NatBinOp} {h : Expr ζ 0 0}
    (hv : VerifiedClosed P Bl op h) : Verified P Bl op h := by
  let f : ∀ {k Γ T l r}, ClosedCheck E (k := k) Γ T l r → Inst E Γ T l r :=
    fun hc => inst_of_closed hE hc
  induction hv with
  | add hs => exact .add (hs.map f)
  | sub hs => exact .sub (hs.map f)
  | mul _ hs ih => exact .mul ih (hs.map f)
  | pow _ hs ih => exact .pow ih (hs.map f)
  | shl _ hs ih => exact .shl ih (hs.map f)
  | shr _ hs ih => exact .shr ih (hs.map f)
  | beq hB hs => exact .beq hB (hs.map f)
  | ble hB hs => exact .ble hB (hs.map f)
  | div hB _ _ hF hD hDec hRec ihSub ihBle =>
    exact .div hB ihSub ihBle (hF.map f) (hD.map f) (hDec.map f) (hRec.map f)
  | mod hB _ _ hF hD hDec hRec hMod ihSub ihBle =>
    exact .mod hB ihSub ihBle (hF.map f) (hD.map f) (hDec.map f) (hRec.map f) (hMod.map f)
  | gcd hB _ _ hF hFix hDec hD hDB hUnf hEuc ihMod ihBeq =>
    exact .gcd hB ihMod ihBeq (hF.map f) (hFix.map f) (hDec.map f) (hD.map f) (hDB.map f)
      (hUnf.map f) (hEuc.map f)
  | bits hop hB _ _ _ _ hF hFix hDec hD hDB hUnf hBits ihBeq ihMod ihDiv ihAdd =>
    exact .bits hop hB ihBeq ihMod ihDiv ihAdd (hF.map f) (hFix.map f) (hDec.map f) (hD.map f)
      (hDB.map f) (hUnf.map f) (hBits.map f)

theorem verified_eq {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Option (Bools E)}
    {op : NatBinOp} {h : Expr ζ 0 0} (hv : Verified P Bl op h) :
    OpEq P Bl op h := by
  induction hv with
  | add hs => exact add_eval hs
  | sub hs => exact sub_eval hs
  | mul _ hs ih => exact mul_eval hs ih
  | pow _ hs ih => exact pow_eval hs ih
  | shl _ hs ih => exact shl_eval hs ih
  | shr _ hs ih => exact shr_eval hs ih
  | beq hB hs => exact ⟨_, hB, beq_eval hs⟩
  | ble hB hs => exact ⟨_, hB, ble_eval hs⟩
  | div hB _ _ hF hD hDec hRec ihSub ihBle =>
    rcases ihBle with ⟨B', hB', hble⟩
    rw [hB] at hB'; cases hB'
    exact div_eval hF hD hDec hRec ihSub hble
  | mod hB _ _ hF hD hDec hRec hMod ihSub ihBle =>
    rcases ihBle with ⟨B', hB', hble⟩
    rw [hB] at hB'; cases hB'
    exact mod_eval hF hD hDec hRec hMod ihSub hble
  | gcd hB _ _ hF hFix hDec hD hDB hUnf hEuc ihMod ihBeq =>
    rcases ihBeq with ⟨B', hB', hbeq⟩
    rw [hB] at hB'; cases hB'
    exact gcd_eval hF hFix hDec hD hDB hUnf hEuc ihMod hbeq
  | bits hop hB _ _ _ _ hF hFix hDec hD hDB hUnf hBits ihBeq ihMod ihDiv ihAdd =>
    rcases ihBeq with ⟨B', hB', hbeq⟩
    rw [hB] at hB'; cases hB'
    rcases hop with rfl | rfl | rfl
    · exact land_eval hF hFix hDec hD hDB hUnf hBits hbeq ihMod ihDiv ihAdd
    · exact lor_eval hF hFix hDec hD hDB hUnf hBits hbeq ihMod ihDiv ihAdd
    · exact xor_eval hF hFix hDec hD hDB hUnf hBits hbeq ihMod ihDiv ihAdd

/-- **Milestone 1b headline theorem (abstract row-list interface).** -/
theorem native_row_sound (P : Model.Pred) (R : ReservedNatBool P)
    {rOp : Model.Row} {op : NatBinOp} {hOp : Expr P.ζ 0 0}
    (_hMem : rOp ∈ P.rows) (_hHead : Model.roleHead P.E P.ρ rOp List.nil = some hOp)
    (hVer : VerifiedClosed R.peano R.bools op hOp) :
    OpEq R.peano R.bools op hOp ∧
    (∀ f, op.natFn = some f →
      ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx P.ζ ℓ 0 n) (a b : Nat),
        P.E[Γ] ⊢ ((ap₂ hOp (R.peano.lit a) (R.peano.lit b)).instL Fin.elim0).wkClosed ≡
          ((R.peano.lit (f a b)).instL Fin.elim0).wkClosed :
          (R.peano.nat.instL Fin.elim0).wkClosed) ∧
    (∀ f, op.boolFn = some f →
      ∃ Bl, R.bools = some Bl ∧
        ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx P.ζ ℓ 0 n) (a b : Nat),
          P.E[Γ] ⊢ ((ap₂ hOp (R.peano.lit a) (R.peano.lit b)).instL Fin.elim0).wkClosed ≡
            ((Bl.lit (f a b)).instL Fin.elim0).wkClosed :
            (Bl.bool.instL Fin.elim0).wkClosed) := by
  have hEq : OpEq R.peano R.bools op hOp := verified_eq (verified_of_closed P.wf hVer)
  refine ⟨hEq, ?_, ?_⟩
  · intro f hf
    have hNat : NatEq R.peano hOp f := by
      unfold OpEq at hEq
      rw [hf] at hEq
      exact hEq
    exact opEq_lift_nat hNat
  · intro f hf
    have hNone : op.natFn = none := by
      cases op <;> simp [NatBinOp.boolFn, NatBinOp.natFn] at hf ⊢
    have hBool : ∃ B, R.bools = some B ∧ BoolEq R.peano B hOp f := by
      unfold OpEq at hEq
      rw [hNone, hf] at hEq
      exact hEq
    rcases hBool with ⟨Bl, hBl, hB⟩
    exact ⟨Bl, hBl, opEq_lift_bool hB⟩

end Model.Native
