module

public import Model.Native.FuelRec

/-!
# Well-founded recursion (`WellFounded.Nat.fix`)

`FixHeads`, `FixSch`/`FixSchC`, `UnfoldSch`/`UnfoldSchC`, `BodyEval`,
`fix_cdite_reduce`, `fix_ifTrue_eval`, `fix_go_succ`, `fix_go_eval`, `fix_eager_lit`, `fix_eval`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-- Ten closed heads of `WellFounded.Nat.fix` over `(_ : Nat) ×' Nat` (`native.rs:1270-1283`). -/
structure FixHeads {ζ : Sigs} (E : Env ζ) where
  build ::
  sigma : Expr ζ 0 0
  mk : Expr ζ 0 0
  cases : Expr ζ 0 0
  go : Expr ζ 0 0
  eager : Expr ζ 0 0
  descent : Expr ζ 0 0
  eq : Expr ζ 0 0
  decEqNat : Expr ζ 0 0
  decEqBool : Expr ζ 0 0
  beq : Expr ζ 0 0

namespace FixHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E)
  (F : FuelHeads E) (X : FixHeads E)

def family {n : Nat} : Expr ζ 0 n := konst P.N P.N
def sig {n : Nat} : Expr ζ 0 n := ap (w X.sigma) ([P.N, FixHeads.family P])
def pair {n : Nat} (m k : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.mk) ([P.N, FixHeads.family P, m, k])
/-- `fun s => PSigma.casesOn s fun m _ => m` (`:1303-1315`). -/
def measure {n : Nat} : Expr ζ 0 n :=
  .lam (X.sig P) (ap (w X.cases) ([P.N, FixHeads.family P, konst (X.sig P) P.N, .var (Fin.last n),
    .lam P.N (konst P.N (.var (Fin.last (n + 1))))]))
def mu {n : Nat} (s : Expr ζ 0 n) : Expr ζ 0 n := .app (X.measure P) s
/-- `(y : sig) → μ y < μ s → Nat` (`:1321-1330`). -/
def recTy {n : Nat} (s : Expr ζ 0 n) : Expr ζ 0 n :=
  .forallE (X.sig P) (arrow (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk)) P.N)
/-- `(s : sig) → recTy s → Nat` (`:1332-1339`). -/
def funTy {n : Nat} : Expr ζ 0 n :=
  .forallE (X.sig P) (arrow (X.recTy P F (.var (Fin.last n))) P.N)
def fixGo {n : Nat} (g fuel s h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.go) ([X.sig P, konst (X.sig P) P.N, X.measure P, g, fuel, s, h])
def descentApp {n : Nat} (k s hs y hy : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.descent) ([X.sig P, X.measure P, k, s, hs, y, hy])
/-- `fun (y : sig) (hy : μ y < μ s) => go g k y (descent k s hs y hy)` (`:1357-1368`). -/
def recursion {n : Nat} (g k s hs : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (X.sig P) (.lam (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk))
    (X.fixGo P g.wk.wk k.wk.wk (.var (Fin.last n).castSucc)
      (X.descentApp P k.wk.wk s.wk.wk hs.wk.wk (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))))
def eagerApp {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 n := .app (w X.eager) e
def eqApp {n : Nat} (α a b : Expr ζ 0 n) : Expr ζ 0 n := ap (w X.eq) ([α, a, b])
def eqNat {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := X.eqApp P.N a b
def ifTrue {n : Nat} (t a b : Expr ζ 0 n) : Expr ζ 0 n :=
  L.cditeNat P (X.eqApp Bl.B t (Bl.BL true)) (ap₂ (w X.decEqBool) t (Bl.BL true)) a b
def start {n : Nat} (m : Expr ζ 0 n) : Expr ζ 0 n := F.ltApp P m (X.eagerApp (P.S m))
/-- `fun m n (R : recTy ⟨m, n⟩) => g ⟨m, n⟩ R` (`:1394-1405`). -/
def stepLam {n : Nat} (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam P.N (.lam P.N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (ap g.wk.wk.wk ([X.pair P (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc),
      .var (Fin.last (n + 2))]))))
/-- `(m n : Nat) → recTy ⟨m, n⟩ → Nat` (`:1407-1416`). -/
def stepTy {n : Nat} : Expr ζ 0 n :=
  .forallE P.N (.forallE P.N
    (arrow (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))) P.N))
/-- `(m n : Nat) → m < eager (succ m) → Nat` (`:1418-1426`). -/
def fuelTy {n : Nat} : Expr ζ 0 n :=
  .forallE P.N (.forallE P.N (arrow (X.start P F (.var (Fin.last n).castSucc)) P.N))
/-- `fun m n (_ : m < eager (succ m)) => op m n` (`:1428-1437`). -/
def opLam {n : Nat} (op : Expr ζ 0 0) : Expr ζ 0 n :=
  .lam P.N (.lam P.N (konst (X.start P F (.var (Fin.last n).castSucc))
    (ap₂ (w op) (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))))
/-- `fun m n (π : m < eager (succ m)) => go g (eager (succ m)) ⟨m, n⟩ π` (`:1439-1452`). -/
def goLam {n : Nat} (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam P.N (.lam P.N (.lam (X.start P F (.var (Fin.last n).castSucc))
    (X.fixGo P g.wk.wk.wk (X.eagerApp (P.S (.var (Fin.last n).castSucc.castSucc)))
      (X.pair P (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc))
      (.var (Fin.last (n + 2))))))

/-- Step telescope `(G : funTy) (k : Nat) (s : sig) (hs : μ s < succ k)` (`:1455-1467`). -/
abbrev fixTele : Ctx ζ 0 0 4 :=
  tele4 (X.funTy P F) P.N (X.sig P) (F.ltApp P (X.mu P (v 2)) (P.S (v 1)))
/-- Step-body telescope `(m n : Nat) (R : recTy ⟨m, n⟩)` (`:1708-1716`). -/
abbrev stepCtx : Ctx ζ 0 0 3 :=
  tele3 P.N P.N (X.recTy P F (X.pair P (v 0) (v 1)))

@[simp] theorem family_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (FixHeads.family P).subst σ = FixHeads.family P := by
  simp [family]

@[simp] theorem sig_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.sig P).subst σ = X.sig P := by
  simp [sig]

@[simp] theorem pair_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.pair P a b).subst σ = X.pair P (a.subst σ) (b.subst σ) := by
  simp [pair]

@[simp] theorem measure_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.measure P).subst σ = X.measure P := by
  simp [measure, Expr.subst_app, Expr.subst_lam, Expr.subst_var]

@[simp] theorem mu_subst {k m : Nat} (s : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.mu P s).subst σ = X.mu P (s.subst σ) := by
  simp [mu, Expr.subst_app]

@[simp] theorem recTy_subst {k m : Nat} (s : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.recTy P F s).subst σ = X.recTy P F (s.subst σ) := by
  simp [recTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem funTy_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.funTy P F).subst σ = X.funTy P F := by
  simp [funTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem fixGo_subst {k m : Nat} (g fuel s h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.fixGo P g fuel s h).subst σ =
      X.fixGo P (g.subst σ) (fuel.subst σ) (s.subst σ) (h.subst σ) := by
  simp [fixGo]

@[simp] theorem descentApp_subst {k m : Nat} (kv s hs y hy : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.descentApp P kv s hs y hy).subst σ =
      X.descentApp P (kv.subst σ) (s.subst σ) (hs.subst σ) (y.subst σ) (hy.subst σ) := by
  simp [descentApp]

@[simp] theorem recursion_subst {k m : Nat} (g kv s hs : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.recursion P F g kv s hs).subst σ =
      X.recursion P F (g.subst σ) (kv.subst σ) (s.subst σ) (hs.subst σ) := by
  simp [recursion, Expr.subst_lam, Expr.subst_var]

@[simp] theorem eagerApp_subst {k m : Nat} (e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.eagerApp e).subst σ = X.eagerApp (e.subst σ) := by
  simp [eagerApp, Expr.subst_app]

@[simp] theorem eqApp_subst {k m : Nat} (α a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.eqApp α a b).subst σ = X.eqApp (α.subst σ) (a.subst σ) (b.subst σ) := by
  simp [eqApp]

@[simp] theorem eqNat_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.eqNat P a b).subst σ = X.eqNat P (a.subst σ) (b.subst σ) := by
  simp [eqNat]

@[simp] theorem ifTrue_subst {k m : Nat} (t a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.ifTrue P Bl L t a b).subst σ =
      X.ifTrue P Bl L (t.subst σ) (a.subst σ) (b.subst σ) := by
  simp [ifTrue]

@[simp] theorem start_subst {k m : Nat} (e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.start P F e).subst σ = X.start P F (e.subst σ) := by
  simp [start, Expr.subst_app]

@[simp] theorem stepLam_subst {k m : Nat} (g : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.stepLam P F g).subst σ = X.stepLam P F (g.subst σ) := by
  simp [stepLam, Expr.subst_app, Expr.subst_lam, Expr.subst_var]

@[simp] theorem stepTy_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.stepTy P F).subst σ = X.stepTy P F := by
  simp [stepTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem fuelTy_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.fuelTy P F).subst σ = X.fuelTy P F := by
  simp [fuelTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem opLam_subst {k m : Nat} (op : Expr ζ 0 0) (σ : Subst ζ 0 k m) :
    (X.opLam P F op).subst σ = X.opLam P F op := by
  simp [opLam, Expr.subst_lam, Expr.subst_var]

@[simp] theorem goLam_subst {k m : Nat} (g : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.goLam P F g).subst σ = X.goLam P F (g.subst σ) := by
  simp [goLam, Expr.subst_app, Expr.subst_lam, Expr.subst_var]

end FixHeads

/-- `fix_schemas` (`native.rs:1470-1660`; all 22 schemas), parameterized by `S`. -/
structure FixSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (Bl : Bools E)
    (L : LogicHeads E) (F : FuelHeads E) (X : FixHeads E) : Prop where
  -- `fix_recursion_schemas` (`:1470-1519`, 5 schemas)
  goStep        : S (X.fixTele P F) P.N
                    (X.fixGo P (v 0) (P.S (v 1)) (v 2) (v 3))
                    (ap (v 0) ([v 2, X.recursion P F (v 0) (v 1) (v 2) (v 3)]))
  recursionType : S (X.fixTele P F) (X.recTy P F (v 2))
                    (X.recursion P F (v 0) (v 1) (v 2) (v 3))
                    (X.recursion P F (v 0) (v 1) (v 2) (v 3))
  recursionBeta : S (((X.fixTele P F).snoc (X.sig P)).snoc
                    (F.ltApp P (X.mu P (v 4)) (X.mu P (v 2)))) P.N
                    (ap (X.recursion P F (v 0) (v 1) (v 2) (v 3)) ([v 4, v 5]))
                    (X.fixGo P (v 0) (v 1) (v 4) (X.descentApp P (v 1) (v 2) (v 3) (v 4) (v 5)))
  recProofType  : S (tele5 P.N (X.sig P) (F.ltApp P (X.mu P (v 1)) (P.S (v 0)))
                    (X.sig P) (F.ltApp P (X.mu P (v 3)) (X.mu P (v 1))))
                    (F.ltApp P (X.mu P (v 3)) (v 0))
                    (X.descentApp P (v 0) (v 1) (v 2) (v 3) (v 4))
                    (X.descentApp P (v 0) (v 1) (v 2) (v 3) (v 4))
  goCongr       : S (tele4 (X.funTy P F) P.N (X.sig P) (F.ltApp P (X.mu P (v 2)) (v 1))) P.N
                    (X.fixGo P (v 0) (v 1) (v 2) (v 3)) (X.fixGo P (v 0) (v 1) (v 2) (v 3))
  -- `fix_measure_schemas` (`:1522-1557`, 5 schemas)
  pairCongr     : S (tele2 P.N P.N) (X.sig P) (X.pair P (v 0) (v 1)) (X.pair P (v 0) (v 1))
  ltCongr       : S (tele2 (X.sig P) P.N) prop
                    (F.ltApp P (X.mu P (v 0)) (v 1)) (F.ltApp P (X.mu P (v 0)) (v 1))
  ltMeasure     : S (tele3 P.N P.N P.N) prop
                    (F.ltApp P (X.mu P (X.pair P (v 0) (v 1))) (v 2)) (F.ltApp P (v 0) (v 2))
  eagerUnfold   : S (tele1 P.N) P.N
                    (X.eagerApp (v 0)) (X.ifTrue P Bl L (ap₂ (w X.beq) (v 0) (v 0)) (v 0) (v 0))
  eagerCongr    : S (tele1 P.N) P.N (X.eagerApp (v 0)) (X.eagerApp (v 0))
  -- `fix_logic_schemas` (`:1560-1610`, 8 schemas)
  cditeCongr    : S (tele4 prop (L.dec (v 0)) P.N P.N) P.N
                    (L.cditeNat P (v 0) (v 1) (v 2) (v 3)) (L.cditeNat P (v 0) (v 1) (v 2) (v 3))
  constLamType  : S (tele2 prop P.N) (arrow (v 0) P.N)
                    (konst (v 0) (v 1)) (konst (v 0) (v 1))
  constBeta     : S (tele3 prop P.N (v 0)) P.N (.app (konst (v 0) (v 1)) (v 2)) (v 1)
  notType       : S (tele1 prop) prop (L.not (v 0)) (L.not (v 0))
  eqNatType     : S (tele2 P.N P.N) prop (X.eqNat P (v 0) (v 1)) (X.eqNat P (v 0) (v 1))
  eqBoolType    : S (tele2 Bl.B Bl.B) prop (X.eqApp Bl.B (v 0) (v 1)) (X.eqApp Bl.B (v 0) (v 1))
  decEqBoolType : S (tele2 Bl.B Bl.B) (L.dec (X.eqApp Bl.B (v 0) (v 1)))
                    (ap₂ (w X.decEqBool) (v 0) (v 1)) (ap₂ (w X.decEqBool) (v 0) (v 1))
  trueType      : S tele0 Bl.bool Bl.tt Bl.tt
  -- `fix_step_schemas` (`:1613-1660`, 4 schemas)
  stepBeta      : S (tele4 (X.funTy P F) P.N P.N (X.recTy P F (X.pair P (v 1) (v 2)))) P.N
                    (ap (X.stepLam P F (v 0)) ([v 1, v 2, v 3]))
                    (ap (v 0) ([X.pair P (v 1) (v 2), v 3]))
  stepCongr     : S (tele4 (X.stepTy P F) P.N P.N (X.recTy P F (X.pair P (v 1) (v 2)))) P.N
                    (ap (v 0) ([v 1, v 2, v 3])) (ap (v 0) ([v 1, v 2, v 3]))
  goLamBeta     : S (tele4 (X.funTy P F) P.N P.N (X.start P F (v 1))) P.N
                    (ap (X.goLam P F (v 0)) ([v 1, v 2, v 3]))
                    (X.fixGo P (v 0) (X.eagerApp (P.S (v 1))) (X.pair P (v 1) (v 2)) (v 3))
  fuelCongr     : S (tele4 (X.fuelTy P F) P.N P.N (X.start P F (v 1))) P.N
                    (ap (v 0) ([v 1, v 2, v 3])) (ap (v 0) ([v 1, v 2, v 3]))

abbrev FixSch {ζ : Sigs} {E : Env ζ} := FixSchS (E := E) (Inst E)
abbrev FixSchC {ζ : Sigs} {E : Env ζ} := FixSchS (E := E) (ClosedCheck E)

theorem FixSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {Bl : Bools E} {L : LogicHeads E} {F : FuelHeads E} {X : FixHeads E}
    (h : FixSchS S₁ P Bl L F X) : FixSchS S₂ P Bl L F X where
  goStep := f h.goStep
  recursionType := f h.recursionType
  recursionBeta := f h.recursionBeta
  recProofType := f h.recProofType
  goCongr := f h.goCongr
  pairCongr := f h.pairCongr
  ltCongr := f h.ltCongr
  ltMeasure := f h.ltMeasure
  eagerUnfold := f h.eagerUnfold
  eagerCongr := f h.eagerCongr
  cditeCongr := f h.cditeCongr
  constLamType := f h.constLamType
  constBeta := f h.constBeta
  notType := f h.notType
  eqNatType := f h.eqNatType
  eqBoolType := f h.eqBoolType
  decEqBoolType := f h.decEqBoolType
  trueType := f h.trueType
  stepBeta := f h.stepBeta
  stepCongr := f h.stepCongr
  goLamBeta := f h.goLamBeta
  fuelCongr := f h.fuelCongr

/-- `unfolds_to_fix` (`native.rs:1671-1690`; all 4 schemas), parameterized by `S`. -/
structure UnfoldSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (F : FuelHeads E)
    (X : FixHeads E) (op g body : Expr ζ 0 0) : Prop where
  funType   : S tele0 (X.funTy P F) g g
  unfold    : S tele0 (X.fuelTy P F) (X.opLam P F op) (X.goLam P F g)
  opLamBeta : S (tele3 P.N P.N (X.start P F (v 0))) P.N
                (ap (X.opLam P F op) ([v 0, v 1, v 2])) (ap₂ (w op) (v 0) (v 1))
  step      : S tele0 (X.stepTy P F) (X.stepLam P F g) body

abbrev UnfoldSch {ζ : Sigs} {E : Env ζ} := UnfoldSchS (E := E) (Inst E)
abbrev UnfoldSchC {ζ : Sigs} {E : Env ζ} := UnfoldSchS (E := E) (ClosedCheck E)

theorem UnfoldSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {F : FuelHeads E} {X : FixHeads E} {op g body : Expr ζ 0 0}
    (h : UnfoldSchS S₁ P F X op g body) : UnfoldSchS S₂ P F X op g body where
  funType := f h.funType
  unfold := f h.unfold
  opLamBeta := f h.opLamBeta
  step := f h.step

/-- Step-body contract for `WellFounded.Nat.fix` (`FA/NatFix.lean:358-365`). -/
def BodyEval {ζ : Sigs} {E : Env ζ} (P : Peano E) (F : FuelHeads E) (X : FixHeads E)
    (body : Expr ζ 0 0) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b R,
    (E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F (X.pair P (P.lit a) (P.lit b))) →
    (∀ {y hy : Expr ζ 0 0} {a' b' : Nat}, a' < a →
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ y ≡ X.pair P (P.lit a') (P.lit b') : X.sig P) →
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ hy : F.ltApp P (X.mu P y) (X.mu P (X.pair P (P.lit a) (P.lit b)))) →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y, hy]) ≡ P.lit (f a' b') : P.nat) →
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap body ([P.lit a, P.lit b, R]) ≡ P.lit (f a b) : P.nat

/-! ### Evaluation lemmas -/

theorem fix_cdite_reduce {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X) {p d x y : Expr ζ 0 0} {val : Bool}
    (hRed : Reduces P L p d val)
    (hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ p : prop)
    (hx : E[(.nil : Ctx ζ 0 0 0)] ⊢ x : P.nat)
    (hy : E[(.nil : Ctx ζ 0 0 0)] ⊢ y : P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ L.cditeNat P p d x y ≡ (if val then x else y) : P.nat := by
  have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ konst p x : arrow p P.nat := by
    simpa using inst2 hFix.constLamType hp hx
  have hnotp : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.not p : prop := by
    simpa using inst1 hFix.notType hp
  have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ konst (L.not p) y : arrow (L.not p) P.nat := by
    simpa using inst2 hFix.constLamType hnotp hy
  obtain ⟨w0, hw0, c1⟩ := hRed ht he
  cases val with
  | true =>
    simp only [ite_true] at hw0 c1 ⊢
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (konst p x) w0 ≡ x : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hFix.constBeta hp hx (by simpa using hw0)
    exact c1.trans c2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hw0 c1 ⊢
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (konst (L.not p) y) w0 ≡ y : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hFix.constBeta hnotp hy (by simpa using hw0)
    exact c1.trans c2

theorem fix_ifTrue_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X)
    (hdb : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    {t x y : Expr ζ 0 0} {val : Bool} {m n : Nat}
    (ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ t ≡ Bl.lit val : Bl.bool)
    (hx : E[(.nil : Ctx ζ 0 0 0)] ⊢ x ≡ P.lit m : P.nat)
    (hy : E[(.nil : Ctx ζ 0 0 0)] ⊢ y ≡ P.lit n : P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ X.ifTrue P Bl L t x y ≡ P.lit (if val then m else n) : P.nat := by
  have htrue : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bl.lit true : Bl.bool := by
    simpa [Bools.lit] using inst0 hFix.trueType
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eqApp Bl.bool t (Bl.lit true) ≡
      X.eqApp Bl.bool (Bl.lit val) (Bl.lit true) : prop := by
    simpa using inst2 hFix.eqBoolType ht htrue
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ X.decEqBool t (Bl.lit true) ≡
      ap₂ X.decEqBool (Bl.lit val) (Bl.lit true) : L.dec (X.eqApp Bl.bool t (Bl.lit true)) := by
    simpa using inst2 hFix.decEqBoolType ht htrue
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.ifTrue P Bl L t x y ≡
      X.ifTrue P Bl L (Bl.lit val) x y : P.nat := by
    simpa [FixHeads.ifTrue] using inst4 hFix.cditeCongr hp (by simpa using hd) hx.left hy.left
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.ifTrue P Bl L (Bl.lit val) x y ≡
      (if (val == true) then x else y) : P.nat :=
    fix_cdite_reduce hFix (hdb val true) hp.symm.left hx.left hy.left
  cases val with
  | true =>
    simp only [beq_self_eq_true, ite_true] at c2 ⊢
    exact c1.trans (c2.trans hx)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at c2 ⊢
    exact c1.trans (c2.trans hy)

theorem fix_go_succ {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X) {G s : Expr ζ 0 0}
    (hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F)
    (hs : E[(.nil : Ctx ζ 0 0 0)] ⊢ s : X.sig P)
    (k : Nat) {q : Expr ζ 0 0}
    (hq : E[(.nil : Ctx ζ 0 0 0)] ⊢ q : F.ltApp P (X.mu P s) (P.lit (k + 1))) :
    ∃ R : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F s) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ X.fixGo P G (P.lit (k + 1)) s q ≡ ap G ([s, R]) : P.nat) ∧
      ∀ {y1 y2 r : Expr ζ 0 0},
        (E[(.nil : Ctx ζ 0 0 0)] ⊢ y1 ≡ y2 : X.sig P) →
        (E[(.nil : Ctx ζ 0 0 0)] ⊢ r : F.ltApp P (X.mu P y1) (X.mu P s)) →
        ∃ q' : Expr ζ 0 0,
          (E[(.nil : Ctx ζ 0 0 0)] ⊢ q' : F.ltApp P (X.mu P y2) (P.lit k)) ∧
          (E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y1, r]) ≡ X.fixGo P G (P.lit k) y2 q' : P.nat) := by
  have hq' : E[(.nil : Ctx ζ 0 0 0)] ⊢ q :
      (F.ltApp P (X.mu P (v (k := 3) 2)) (P.S (v 1))).subst (σ3 G (P.lit k) s) := by
    simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hq
  let R := X.recursion P F G (P.lit k) s q
  have hR : E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F s := by
    simpa [R] using inst4 hFix.recursionType hG (P.litTy k) hs hq'
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.fixGo P G (P.lit (k + 1)) s q ≡ ap G ([s, R]) : P.nat := by
    have h := inst4 hFix.goStep hG (P.litTy k) hs hq'
    simpa [R, Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
  refine ⟨R, hR, c1, ?_⟩
  intro y1 y2 r hy hr
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.descentApp P (P.lit k) s q y1 r :
      F.ltApp P (X.mu P y1) (P.lit k) := by
    have h := inst5 hFix.recProofType (P.litTy k) hs
      (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hq) hy.left (by simpa using hr)
    simpa using h
  have hlt' : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltApp P (X.mu P y1) (P.lit k) ≡
      F.ltApp P (X.mu P y2) (P.lit k) : prop := by
    simpa using inst2 hFix.ltCongr hy (P.litTy k)
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y1, r]) ≡
      X.fixGo P G (P.lit k) y1 (X.descentApp P (P.lit k) s q y1 r) : P.nat := by
    have h := inst6 hFix.recursionBeta hG (P.litTy k) hs hq' hy.left (by simpa using hr)
    simpa [R] using h
  have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      X.fixGo P G (P.lit k) y1 (X.descentApp P (P.lit k) s q y1 r) ≡
      X.fixGo P G (P.lit k) y2 (X.descentApp P (P.lit k) s q y1 r) : P.nat := by
    simpa using inst4 hFix.goCongr hG (P.litTy k) hy (by simpa using hd)
  exact ⟨X.descentApp P (P.lit k) s q y1 r, Defeq.defeqDF hlt' hd, c2.trans c3⟩

theorem fix_go_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {G body : Expr ζ 0 0} {f : Nat → Nat → Nat}
    (hFix : FixSch P Bl L F X)
    (hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F)
    (hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.stepLam P F G ≡ body : X.stepTy P F)
    (hbody : BodyEval P F X body f) :
    ∀ k a b (q : Expr ζ 0 0), a < k →
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ q : F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (P.lit k)) →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ X.fixGo P G (P.lit k) (X.pair P (P.lit a) (P.lit b)) q ≡
        P.lit (f a b) : P.nat := by
  intro k
  induction k with
  | zero => intro a _ _ ha; omega
  | succ k ih =>
    intro a b q ha hq
    have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.pair P (P.lit a) (P.lit b) : X.sig P := by
      simpa using inst2 hFix.pairCongr (P.litTy a) (P.litTy b)
    obtain ⟨R, hR, c1, hrec⟩ := fix_go_succ hFix hG hp k hq
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.stepLam P F G) ([P.lit a, P.lit b, R]) ≡
        ap G ([X.pair P (P.lit a) (P.lit b), R]) : P.nat := by
      simpa using inst4 hFix.stepBeta hG (P.litTy a) (P.litTy b) (by simpa using hR)
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.stepLam P F G) ([P.lit a, P.lit b, R]) ≡
        ap body ([P.lit a, P.lit b, R]) : P.nat := by
      simpa using inst4 hFix.stepCongr hstep (P.litTy a) (P.litTy b) (by simpa using hR)
    have c4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap body ([P.lit a, P.lit b, R]) ≡ P.lit (f a b) : P.nat :=
      hbody a b R hR fun ha' hy hr =>
        let ⟨q', hq', c⟩ := hrec hy hr
        c.trans (ih _ _ q' (by omega) hq')
    exact c1.trans (c2.symm.trans (c3.trans c4))

theorem fix_eager_lit {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X)
    (hdb : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    (hbeq : BoolEq P Bl X.beq (· == ·)) :
    ∀ k : Nat, E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eagerApp (P.lit k) ≡ P.lit k : P.nat := by
  intro k
  have hβ : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ X.beq (P.lit k) (P.lit k) ≡ Bl.lit true : Bl.bool := by
    simpa using hbeq k k
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eagerApp (P.lit k) ≡
      X.ifTrue P Bl L (ap₂ X.beq (P.lit k) (P.lit k)) (P.lit k) (P.lit k) : P.nat := by
    simpa using inst1 hFix.eagerUnfold (P.litTy k)
  have c2 := fix_ifTrue_eval hFix hdb hβ (P.litTy k) (P.litTy k)
  simp only [ite_true] at c2
  exact c1.trans c2

theorem fix_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {op G body : Expr ζ 0 0} {f : Nat → Nat → Nat}
    (hFuel : FuelSch P F) (hFix : FixSch P Bl L F X)
    (hdb : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    (hbeq : BoolEq P Bl X.beq (· == ·))
    (hUnf : UnfoldSch P F X op G body)
    (hbody : BodyEval P F X body f) :
    NatEq P op f := by
  intro a b
  have hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F := inst0 hUnf.funType
  have hs : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eagerApp (P.lit (a + 1)) ≡ P.lit (a + 1) : P.nat :=
    fix_eager_lit hFix hdb hbeq (a + 1)
  have hπ0 : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltSuccApp (P.lit a) :
      F.ltApp P (P.lit a) (P.lit (a + 1)) := by
    simpa [FuelHeads.ltApp, Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using
      inst1 hFuel.ltSuccSelfType (P.litTy a)
  have hlt1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltApp P (P.lit a) (P.lit (a + 1)) ≡
      X.start P F (P.lit a) : prop := by
    simpa [FixHeads.start, Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using
      inst2 hFuel.ltCongr (P.litTy a) hs.symm
  have hπ : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltSuccApp (P.lit a) : X.start P F (P.lit a) :=
    Defeq.defeqDF hlt1 hπ0
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.pair P (P.lit a) (P.lit b) : X.sig P := by
    simpa using inst2 hFix.pairCongr (P.litTy a) (P.litTy b)
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.opLam P F op) ([P.lit a, P.lit b, F.ltSuccApp (P.lit a)]) ≡
      ap₂ op (P.lit a) (P.lit b) : P.nat := by
    simpa using inst3 hUnf.opLamBeta (P.litTy a) (P.litTy b) (by simpa using hπ)
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.opLam P F op) ([P.lit a, P.lit b, F.ltSuccApp (P.lit a)]) ≡
      ap (X.goLam P F G) ([P.lit a, P.lit b, F.ltSuccApp (P.lit a)]) : P.nat := by
    simpa using inst4 hFix.fuelCongr (inst0 hUnf.unfold) (P.litTy a) (P.litTy b)
      (by simpa using hπ)
  have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.goLam P F G) ([P.lit a, P.lit b, F.ltSuccApp (P.lit a)]) ≡
      X.fixGo P G (X.eagerApp (P.lit (a + 1))) (X.pair P (P.lit a) (P.lit b)) (F.ltSuccApp (P.lit a)) :
      P.nat := by
    have h := inst4 hFix.goLamBeta hG (P.litTy a) (P.litTy b) (by simpa using hπ)
    simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
  have hm : E[(.nil : Ctx ζ 0 0 0)] ⊢
      F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (X.eagerApp (P.lit (a + 1))) ≡
      X.start P F (P.lit a) : prop := by
    have h := inst3 hFix.ltMeasure (P.litTy a) (P.litTy b) hs.left
    simpa [FixHeads.start, Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
  have hπ' : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltSuccApp (P.lit a) :
      F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (X.eagerApp (P.lit (a + 1))) :=
    Defeq.defeqDF hm.symm hπ
  have c4 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      X.fixGo P G (X.eagerApp (P.lit (a + 1))) (X.pair P (P.lit a) (P.lit b)) (F.ltSuccApp (P.lit a)) ≡
      X.fixGo P G (P.lit (a + 1)) (X.pair P (P.lit a) (P.lit b)) (F.ltSuccApp (P.lit a)) : P.nat := by
    simpa using inst4 hFix.goCongr hG hs hp (by simpa using hπ')
  have hlt2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (X.eagerApp (P.lit (a + 1))) ≡
      F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (P.lit (a + 1)) : prop := by
    simpa using inst2 hFix.ltCongr hp hs
  have c5 := fix_go_eval hFix hG (inst0 hUnf.step) hbody (a + 1) a b
    (F.ltSuccApp (P.lit a)) (Nat.lt_succ_self a) (Defeq.defeqDF hlt2 hπ')
  exact c1.symm.trans (c2.trans (c3.trans (c4.trans c5)))

end Model.Native
